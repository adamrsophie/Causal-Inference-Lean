/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ThresholdBayesDesignConditioning

/-!
# Exact normal linear model posteriors

## Main definitions

* `heteroskedasticScalarLaw`: a scalar prior and two independent errors of unequal variances.
* `twoParameterLaw`: a bivariate prior and independent scalar noise when observing a sum.

## Main results

* `heteroskedastic_scalar_condDistrib`: the posterior with covariance `1/2` and unequal
  observation weights `1/2` and `1/4`.
* `two_parameter_condDistrib`: the posterior for two parameters with covariance off the
  diagonal equal to `-1/3`.

## References

* D. V. Lindley and A. F. M. Smith (1972), *Bayes Estimates for the Linear Model*,
  Journal of the Royal Statistical Society: Series B (Methodological), 34(1), 1 to 41.
-/

@[expose] public section

namespace CausalInference.NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ProbabilityTheory

local notation "GMat[" m ", " n "]" => Matrix (Fin m) (Fin n) ℝ
local notation "GVec[" n "]" => EuclideanSpace ℝ (Fin n)

private theorem conditioning_product_model
    {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
    (X : Matrix n p ℝ) {V : Matrix n n ℝ} {S0 : Matrix p p ℝ} (m : p → ℝ)
    (hV : V.PosDef) (hS : S0.PosDef) :
    IsNormalLinearModel ((multivariateGaussian (WithLp.toLp 2 m) S0).prod
      (multivariateGaussian 0 V)) X V S0 m
      (fun q => WithLp.ofLp q.1) (fun q => WithLp.ofLp q.2) := by
  refine isNormalLinearModel_of_hasLaw ⟨by fun_prop, ?_⟩ ⟨by fun_prop, ?_⟩
    (indepFun_prod (by fun_prop) (by fun_prop)) hS hV
  · change Measure.map Prod.fst _ = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  · change Measure.map Prod.snd _ = _
    rw [Measure.map_snd_prod, measure_univ, one_smul]

/-- The design for two observations of a common scalar parameter. -/
def heteroskedasticScalarDesign : GMat[2, 1] := !![1; 1]

/-- The parameter has law `N(2, 2)`, independently of the two errors with variances `1` and
`2`. -/
noncomputable abbrev heteroskedasticScalarLaw : Measure (GVec[1] × GVec[2]) :=
  (multivariateGaussian (WithLp.toLp 2 ![2]) !![2]).prod
    (multivariateGaussian 0 !![1, 0; 0, 2])

private theorem heteroskedastic_scalar_model :
    IsNormalLinearModel heteroskedasticScalarLaw heteroskedasticScalarDesign
      !![1, 0; 0, 2] !![2] ![2] (fun q => q.1.ofLp) (fun q => q.2.ofLp) := by
  apply conditioning_product_model
  · have he : (!![1, 0; 0, 2] : GMat[2, 2]) = diagonal ![1, 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [diagonal]
    rw [he]
    exact PosDef.diagonal fun i => by fin_cases i <;> norm_num
  · have he : (!![2] : GMat[1, 1]) = diagonal ![2] := by
      ext i j
      fin_cases i
      fin_cases j
      norm_num [diagonal]
    rw [he]
    exact PosDef.diagonal fun i => by
      fin_cases i
      norm_num

private theorem heteroskedastic_scalar_inverses :
    (!![1, 0; 0, 2] : GMat[2, 2])⁻¹ = !![1, 0; 0, 1 / 2] ∧
    (!![2] : GMat[1, 1])⁻¹ = !![1 / 2] := by
  constructor <;> apply inv_eq_right_inv <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private theorem heteroskedastic_scalar_covariance :
    (designPrecision heteroskedasticScalarDesign !![1, 0; 0, 2] !![2])⁻¹ = !![1 / 2] := by
  apply inv_eq_right_inv
  ext i j
  fin_cases i
  fin_cases j
  rw [designPrecision, heteroskedastic_scalar_inverses.1, heteroskedastic_scalar_inverses.2]
  norm_num [heteroskedasticScalarDesign, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private theorem heteroskedastic_scalar_mean (y : Fin 2 → ℝ) :
    penalizedEstimate heteroskedasticScalarDesign !![1, 0; 0, 2]
      (!![2] : GMat[1, 1])⁻¹ ![2] y = ![1 / 2 + y 0 / 2 + y 1 / 4] := by
  change (designPrecision heteroskedasticScalarDesign !![1, 0; 0, 2] !![2])⁻¹ *ᵥ _ = _
  rw [heteroskedastic_scalar_covariance, heteroskedastic_scalar_inverses.1,
    heteroskedastic_scalar_inverses.2]
  ext i
  fin_cases i
  simp [heteroskedasticScalarDesign, mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- The scalar posterior has mean `1/2 + y₀/2 + y₁/4` and variance `1/2`. -/
theorem heteroskedastic_scalar_condDistrib :
    condDistrib (fun q => q.1.ofLp)
      (fun q => heteroskedasticScalarDesign *ᵥ q.1.ofLp + q.2.ofLp) heteroskedasticScalarLaw
      =ᵐ[heteroskedasticScalarLaw.map
        (fun q => heteroskedasticScalarDesign *ᵥ q.1.ofLp + q.2.ofLp)] fun y =>
          (multivariateGaussian (WithLp.toLp 2 ![1 / 2 + y 0 / 2 + y 1 / 4])
            !![1 / 2]).map WithLp.ofLp := by
  filter_upwards [heteroskedastic_scalar_model.condDistrib_param_data_of_blocks] with y hy
  rw [hy, posteriorKernel_eq_multivariateGaussian, heteroskedastic_scalar_mean,
    heteroskedastic_scalar_covariance]

/-- The rank one design observing the sum of two parameters. -/
def twoParameterDesign : GMat[1, 2] := !![1, 1]

/-- The prior has mean `(1, -1)` and identity covariance. The independent error is standard
normal. -/
noncomputable abbrev twoParameterLaw : Measure (GVec[2] × GVec[1]) :=
  (multivariateGaussian (WithLp.toLp 2 ![1, -1]) 1).prod (multivariateGaussian 0 1)

private theorem two_parameter_model :
    IsNormalLinearModel twoParameterLaw twoParameterDesign 1 1 ![1, -1]
      (fun q => q.1.ofLp) (fun q => q.2.ofLp) :=
  conditioning_product_model _ _ PosDef.one PosDef.one

private theorem two_parameter_covariance :
    (designPrecision twoParameterDesign 1 1)⁻¹ = !![2 / 3, -1 / 3; -1 / 3, 2 / 3] := by
  have he : designPrecision twoParameterDesign 1 1 = !![2, 1; 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [designPrecision, twoParameterDesign, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.one_apply]
  rw [he]
  apply inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private theorem two_parameter_mean (y : Fin 1 → ℝ) :
    penalizedEstimate twoParameterDesign 1 (1 : GMat[2, 2])⁻¹ ![1, -1] y =
      ![1 + y 0 / 3, -1 + y 0 / 3] := by
  change (designPrecision twoParameterDesign 1 1)⁻¹ *ᵥ _ = _
  rw [two_parameter_covariance]
  ext i
  fin_cases i <;> simp [twoParameterDesign, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- The two parameter posterior has means `1 + y₀/3` and `-1 + y₀/3`, with variances
`2/3` and covariance `-1/3`. -/
theorem two_parameter_condDistrib :
    condDistrib (fun q => q.1.ofLp) (fun q => twoParameterDesign *ᵥ q.1.ofLp + q.2.ofLp)
      twoParameterLaw =ᵐ[twoParameterLaw.map (fun q => twoParameterDesign *ᵥ q.1.ofLp + q.2.ofLp)]
      fun y => (multivariateGaussian (WithLp.toLp 2 ![1 + y 0 / 3, -1 + y 0 / 3])
        !![2 / 3, -1 / 3; -1 / 3, 2 / 3]).map WithLp.ofLp := by
  filter_upwards [two_parameter_model.condDistrib_param_data_of_blocks] with y hy
  rw [hy, posteriorKernel_eq_multivariateGaussian, two_parameter_mean, two_parameter_covariance]

end CausalInference.NetworkMetaAnalysis
