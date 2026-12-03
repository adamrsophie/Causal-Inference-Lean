/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ThresholdBayesDesign

/-!
# A rank deficient design with a normal prior

Two parameters `d = (d₁, d₂)` with prior `N(0, I)` and two observations of the same sum,
`y₁ = d₁ + d₂ + ε₁`, `y₂ = d₁ + d₂ + ε₂`, with `ε ~ N(0, I)`: the design `X = [[1, 1], [1, 1]]`
has rank one, so `Xᵀ X` is singular and the generalized least squares estimate does not exist.
The posterior exists: its precision is `Xᵀ X + I = [[3, 2], [2, 3]]`, its covariance
`[[3/5, -2/5], [-2/5, 3/5]]`, and its mean is `((y₁ + y₂) / 5, (y₁ + y₂) / 5)`.

## Main results

* `rankDeficientDesign_det_gram`: `det (Xᵀ X) = 0`.
* `rankDeficientDesign_precision`, `rankDeficientDesign_precision_inv`,
  `rankDeficientDesign_posteriorMean`: the numbers above.
* `rankDeficientDesign_isNormalLinearModel`, `rankDeficientDesign_condDistrib`: on the product
  of two standard Gaussian laws the model holds, and the conditional distribution of `d` given
  `y` is `N(((y₁ + y₂) / 5, (y₁ + y₂) / 5), [[3/5, -2/5], [-2/5, 3/5]])`.
* `rankDeficientDesign_isBest`: moving the first observation by `β` keeps the two posterior
  means equal, so neither treatment is ever strictly best.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory

/-- The rank one design `[[1, 1], [1, 1]]`. -/
def rankDeficientDesign : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]

theorem rankDeficientDesign_det_gram : (rankDeficientDesign ᵀ * rankDeficientDesign).det = 0 := by
  simp [rankDeficientDesign, det_fin_two]

theorem rankDeficientDesign_precision :
    designPrecision rankDeficientDesign 1 1 = !![3, 2; 2, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [designPrecision, rankDeficientDesign, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem rankDeficientDesign_precision_inv :
    (designPrecision rankDeficientDesign 1 1)⁻¹ = !![3 / 5, -2 / 5; -2 / 5, 3 / 5] := by
  rw [rankDeficientDesign_precision]
  refine inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem rankDeficientDesign_posteriorMean (y : Fin 2 → ℝ) :
    penalizedEstimate rankDeficientDesign 1 (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 y =
      ![(y 0 + y 1) / 5, (y 0 + y 1) / 5] := by
  have h := rankDeficientDesign_precision_inv
  simp only [designPrecision, inv_one] at h
  simp only [penalizedEstimate, inv_one]
  rw [h]
  ext i
  fin_cases i <;>
    simp [rankDeficientDesign, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The product of two standard Gaussian laws on `ℝ² × ℝ²`. -/
noncomputable abbrev rankDeficientDesignLaw :
    Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  (multivariateGaussian 0 1).prod (multivariateGaussian 0 1)

theorem rankDeficientDesign_isNormalLinearModel :
    IsNormalLinearModel rankDeficientDesignLaw rankDeficientDesign 1 1 0
      (fun ω => WithLp.ofLp ω.1) (fun ω => WithLp.ofLp ω.2) := by
  refine isNormalLinearModel_of_hasLaw ⟨by fun_prop, ?_⟩ ⟨by fun_prop, ?_⟩
    (indepFun_prod (by fun_prop) (by fun_prop)) PosDef.one PosDef.one
  · change Measure.map Prod.fst _ = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    rfl
  · change Measure.map Prod.snd _ = _
    rw [Measure.map_snd_prod, measure_univ, one_smul]

/-- **The posterior of the rank deficient design.** For almost every `y`, the conditional
distribution of `d` given `y` is the normal law with mean `((y₁ + y₂)/5, (y₁ + y₂)/5)` and
covariance `[[3/5, -2/5], [-2/5, 3/5]]`. -/
theorem rankDeficientDesign_condDistrib :
    condDistrib (fun ω => WithLp.ofLp ω.1)
        (fun ω => rankDeficientDesign *ᵥ WithLp.ofLp ω.1 + WithLp.ofLp ω.2)
        rankDeficientDesignLaw =ᵐ[rankDeficientDesignLaw.map
          (fun ω => rankDeficientDesign *ᵥ WithLp.ofLp ω.1 + WithLp.ofLp ω.2)]
      fun y => (multivariateGaussian (WithLp.toLp 2 ![(y 0 + y 1) / 5, (y 0 + y 1) / 5])
        !![3 / 5, -2 / 5; -2 / 5, 3 / 5]).map WithLp.ofLp := by
  filter_upwards [rankDeficientDesign_isNormalLinearModel.condDistrib_param_data] with y hy
  rw [hy, posteriorKernel_eq_multivariateGaussian, rankDeficientDesign_posteriorMean,
    rankDeficientDesign_precision_inv]

/-- **The threshold analysis with a tie.** Both posterior means equal `(y₁ + y₂) / 5` whatever the
data, so after moving the first observation by `β` neither treatment is strictly best. -/
theorem rankDeficientDesign_isBest (y : Fin 2 → ℝ) (β : ℝ) (k : Fin 2) :
    ¬ IsBest (∫ u, u ∂posteriorKernel rankDeficientDesign 1 1 0 (y + β • Pi.single 0 1)) k := by
  rw [integral_posteriorKernel, rankDeficientDesign_posteriorMean]
  intro h
  fin_cases k
  · exact lt_irrefl _ (h 1 (by decide))
  · exact lt_irrefl _ (h 0 (by decide))

end NetworkMetaAnalysis

end CausalInference
