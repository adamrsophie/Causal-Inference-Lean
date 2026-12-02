/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.LinearModelRankDeficient
public import CausalInference.NetworkMetaAnalysis.LinearModelLikelihoodRatio
public import CausalInference.NetworkMetaAnalysis.LinearModelMetaAnalysis

/-!
# Examples for the Gaussian linear model

* **A three observation, two parameter design**: `X` with rows `(1, 0)`, `(1, 1)`, `(1, 2)` and
  `y = (1, 2, 4)`. In Lean: `(Xᵀ X)⁻¹`, the hat matrix, `tr H = rank H = 2`, `rank M = 1`, the
  estimate `(5/6, 3/2)`, `RSS = 1/6`, `ESS = 9/2`, `TSS = 14/3`, `R² = 27/28`, the slope `t`
  statistic `3 √3` and the intercept `t` statistic `√5`, which is also `regInterceptStat`. With
  `Y ~ N(X β, σ² I)` the exact laws hold with one residual degree of freedom. For `β₂ = 0` the
  restricted minimum is `14/3`, `F = 27` and the likelihood ratio is `(√28)⁻³`.
* **A rank deficient design**: `X` with rows `(1, 1)`, `(1, 1)` and `y = (1, 3)`. The solutions
  `(2, 0)` and `(0, 2)` of the normal equations have the same fitted values `(2, 2)`, the minimum
  norm solution is `(1, 1)`, `β₁ + β₂` is estimable and has a linear unbiased estimator, and `β₁`
  has neither.
* **Meta-analysis**: the intercept only model with `v = (1, 1)` and `y = (1, 3)` has `Q = RSS = 2`,
  and the Hartung-Knapp, Cochran and Egger laws for three studies follow from the general laws.

## Main definitions

* `X3`, `y3`, `C3`, `Xd`, `yd`.

## Main results

* `hatMatrix_X3`, `residualSS_X3`, `rSquared_X3`, `tStat_X3`, `regInterceptStat_X3`,
  `restricted_X3`, `likelihoodRatio_X3`, `hasLaw_tStat_X3`, `hasLaw_fStat_X3`.
* `fitted_Xd`, `minNormSolution_Xd`, `isEstimable_Xd`, `unbiased_Xd`.

## References

* G. A. F. Seber and A. J. Lee, *Linear Regression Analysis*, second edition, Wiley (2003).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

namespace LinearModelExamples

open Matrix MeasureTheory ProbabilityTheory MetaAnalysis

/-! ### A three observation, two parameter design -/

/-- The design with rows `(1, 0)`, `(1, 1)`, `(1, 2)`. -/
def X3 : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 1, 1; 1, 2]

/-- The data `y = (1, 2, 4)`. -/
def y3 : Fin 3 → ℝ := ![1, 2, 4]

theorem X3_mulVec (b : Fin 2 → ℝ) : X3 *ᵥ b = ![b 0, b 0 + b 1, b 0 + 2 * b 1] := by
  ext i
  fin_cases i <;> simp [X3, mulVec, dotProduct, Fin.sum_univ_succ]

theorem injective_X3 : Function.Injective X3.mulVec := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [X3_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  ext j
  fin_cases j
  · exact h0
  · simp only [Fin.mk_one, Fin.isValue]
    linarith

theorem gram_X3 : X3ᵀ * X3 = !![3, 3; 3, 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [X3, Matrix.mul_apply, Fin.sum_univ_succ]

theorem inv_gram_X3 : (X3ᵀ * X3)⁻¹ = !![5 / 6, -1 / 2; -1 / 2, 1 / 2] := by
  rw [gram_X3]
  refine inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

/-- `β̂ = (5/6, 3/2)`. -/
theorem glsEstimate_X3 : glsEstimate X3 1 y3 = ![5 / 6, 3 / 2] := by
  refine glsEstimate_one_eq_of_normalEquations injective_X3 ?_
  ext i
  fin_cases i <;> norm_num [X3, y3, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The hat matrix of the design. -/
theorem hatMatrix_X3 :
    hatMatrix X3 = !![5 / 6, 1 / 3, -1 / 6; 1 / 3, 1 / 3, 1 / 3; -1 / 6, 1 / 3, 5 / 6] := by
  have hT : X3ᵀ = !![1, 1, 1; 0, 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hatMatrix, glsMatrix_one, inv_gram_X3, hT]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [X3, Matrix.mul_apply, Fin.sum_univ_succ]

/-- `tr H = rank H = 2`: the instances of `trace_hatMatrix` and `rank_hatMatrix`. The diagonal
of the computed `H` sums to the same value. -/
theorem trace_hatMatrix_X3 :
    (hatMatrix X3).trace = 2 ∧ (hatMatrix X3).rank = 2 ∧
      (5 / 6 + 1 / 3 + 5 / 6 : ℝ) = 2 := by
  refine ⟨by simpa using trace_hatMatrix injective_X3, by simpa using rank_hatMatrix injective_X3,
    by norm_num⟩

/-- `RSS = 1/6`. -/
theorem residualSS_X3 : residualSS X3 1 y3 = 1 / 6 := by
  rw [residualSS, glsEstimate_X3, glsObjective_one, X3_mulVec]
  norm_num [y3, dotProduct, Fin.sum_univ_succ]

/-- `RSS = yᵀ M y`, the instance of `residualSS_one_eq`. -/
theorem residualMaker_X3 : y3 ⬝ᵥ (residualMaker X3 *ᵥ y3) = 1 / 6 :=
  (residualSS_one_eq injective_X3 y3).2.symm.trans residualSS_X3

/-- `rank M = n - p = 1`, the instance of `rank_residualMaker`. -/
theorem rank_residualMaker_X3 : (residualMaker X3).rank = 1 := by
  simpa using (rank_residualMaker injective_X3).2

/-- The design contains the intercept. -/
theorem hint_X3 : ∃ v, X3 *ᵥ v = fun _ => 1 :=
  ⟨![1, 0], by rw [X3_mulVec]; ext i; fin_cases i <;> simp⟩

theorem totalSS_y3 : totalSS y3 = 14 / 3 := by
  norm_num [totalSS, regMean, y3, Fin.sum_univ_succ]

theorem totalSS_y3_pos : 0 < totalSS y3 := by
  rw [totalSS_y3]
  norm_num

/-- `ESS = TSS - RSS = 9/2`, the instance of `totalSS_eq_add`. -/
theorem explainedSS_X3 : explainedSS X3 y3 = 9 / 2 := by
  have h := totalSS_eq_add injective_X3 hint_X3 y3
  rw [totalSS_y3, residualSS_X3] at h
  linarith

/-- `R² = 27/28`, an instance of `rSquared_eq_one_sub` and `rSquared_mem_Icc`. -/
theorem rSquared_X3 : rSquared X3 y3 = 27 / 28 ∧ rSquared X3 y3 ∈ Set.Icc 0 1 := by
  refine ⟨?_, rSquared_mem_Icc injective_X3 hint_X3 y3 totalSS_y3_pos⟩
  rw [rSquared_eq_one_sub injective_X3 hint_X3 y3 totalSS_y3_pos, residualSS_X3, totalSS_y3]
  norm_num

/-- Since `0 < R² < 1`, the data are not in the column space and the fitted values are not
constant: the instances of `rSquared_eq_one_iff` and `rSquared_eq_zero_iff`. -/
theorem rSquared_X3_ne : y3 ∉ LinearMap.range X3.mulVecLin ∧
    X3 *ᵥ glsEstimate X3 1 y3 ≠ fun _ => regMean y3 := by
  constructor
  · rw [← rSquared_eq_one_iff injective_X3 hint_X3 y3 totalSS_y3_pos, rSquared_X3.1]
    norm_num
  · rw [Ne, ← rSquared_eq_zero_iff y3 totalSS_y3_pos, rSquared_X3.1]
    norm_num

/-- The minimum norm solution of a full rank design is `β̂`: `minNormSolution_eq_glsEstimate`. -/
theorem minNormSolution_X3 : minNormSolution X3 y3 = ![5 / 6, 3 / 2] := by
  rw [minNormSolution_eq_glsEstimate injective_X3, glsEstimate_X3]

theorem rms_X3 : residualMeanSquare X3 1 y3 = 1 / 6 := by
  rw [residualMeanSquare, residualSS_X3]
  norm_num

theorem inv_gram_X3' : (X3ᵀ * (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ * X3)⁻¹ =
    !![5 / 6, -1 / 2; -1 / 2, 1 / 2] := by
  rw [inv_one, Matrix.mul_one, inv_gram_X3]

/-- The slope `t` statistic is `3 √3`. -/
theorem tStat_X3 : tStat X3 1 ![0, 1] 0 y3 = 3 * √3 := by
  have hv : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (!![5 / 6, -1 / 2; -1 / 2, 1 / 2] *ᵥ ![0, 1]) = 1 / 2 := by
    norm_num [dotProduct, mulVec, Fin.sum_univ_succ]
  have he : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ ![5 / 6, 3 / 2] = 3 / 2 := by
    norm_num [dotProduct, Fin.sum_univ_succ]
  have hs : √(1 / 6 * (1 / 2) : ℝ) = √3 / 6 := by
    rw [show (1 / 6 * (1 / 2) : ℝ) = (√3 / 6) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
      Real.sqrt_sq (by positivity)]
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h3p : 0 < √(3 : ℝ) := by positivity
  rw [tStat, rms_X3, inv_gram_X3', glsEstimate_X3, hv, he, hs, sub_zero]
  field_simp
  linarith

theorem lineDesign_X3 : lineDesign ![0, 1, 2] = X3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lineDesign, X3]

/-- The intercept `t` statistic is `√5`, and it is `regInterceptStat` (`tStat_lineDesign`). -/
theorem regInterceptStat_X3 :
    tStat X3 1 ![1, 0] 0 y3 = √5 ∧ regInterceptStat ![0, 1, 2] y3 = √5 := by
  have hS : regSxx (![0, 1, 2] : Fin 3 → ℝ) ≠ 0 := by
    norm_num [regSxx, regMean, Fin.sum_univ_succ]
  have hv : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (!![5 / 6, -1 / 2; -1 / 2, 1 / 2] *ᵥ ![1, 0]) = 5 / 6 := by
    norm_num [dotProduct, mulVec, Fin.sum_univ_succ]
  have he : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![5 / 6, 3 / 2] = 5 / 6 := by
    norm_num [dotProduct, Fin.sum_univ_succ]
  have hs : √(1 / 6 * (5 / 6) : ℝ) = √5 / 6 := by
    rw [show (1 / 6 * (5 / 6) : ℝ) = (√5 / 6) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
      Real.sqrt_sq (by positivity)]
  have h5 : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h5p : 0 < √(5 : ℝ) := by positivity
  have h1 : tStat X3 1 ![1, 0] 0 y3 = √5 := by
    rw [tStat, rms_X3, inv_gram_X3', glsEstimate_X3, hv, he, hs, sub_zero]
    field_simp
    linarith
  refine ⟨h1, ?_⟩
  rw [← tStat_lineDesign hS, lineDesign_X3, h1]

/-- The hypothesis `C = (0, 1)`, a single row. -/
def C3 : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]

theorem injective_C3 : Function.Injective C3ᵀ.mulVec := by
  intro a b h
  have h1 := congrFun h 1
  ext i
  fin_cases i
  simpa [C3, mulVec, dotProduct] using h1

/-! ### Exact laws on the three observation design -/

section Laws

variable (β : Fin 2 → ℝ) {σ2 : ℝ} (hσ : 0 < σ2)

/-- The model `Y ~ N(X β, σ² I)` on its own sample space. -/
noncomputable abbrev P3 (σ2 : ℝ) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  multivariateGaussian (WithLp.toLp 2 (X3 *ᵥ β)) (σ2 • 1)

theorem hasLaw_id_P3 : HasLaw id (P3 β σ2) (P3 β σ2) := ⟨aemeasurable_id, Measure.map_id⟩

theorem card_X3 : Fintype.card (Fin 3) = Fintype.card (Fin 2) + (0 + 1) := by simp

include hσ

/-- `β̂ ~ N(β, σ² (Xᵀ X)⁻¹)` with `(Xᵀ X)⁻¹` computed. -/
theorem hasLaw_glsEstimate_X3 :
    HasLaw (fun z => WithLp.toLp 2 (glsEstimate X3 1 (WithLp.ofLp z)))
      (multivariateGaussian (WithLp.toLp 2 β) (σ2 • !![5 / 6, -1 / 2; -1 / 2, 1 / 2]))
      (P3 β σ2) := by
  have h := hasLaw_glsEstimate PosDef.one injective_X3 hσ.le (hasLaw_id_P3 β)
  rwa [inv_one, Matrix.mul_one, inv_gram_X3] at h

theorem indepFun_X3 :
    IndepFun (fun z => glsEstimate X3 1 (WithLp.ofLp z))
      (fun z => residualSS X3 1 (WithLp.ofLp z)) (P3 β σ2) :=
  (indepFun_glsEstimate_residual PosDef.one injective_X3 hσ.le (hasLaw_id_P3 β)).2

theorem hasLaw_residualSS_X3 :
    HasLaw (fun z => residualSS X3 1 (WithLp.ofLp z) / σ2) (chiSquared 1) (P3 β σ2) :=
  hasLaw_residualSS_div card_X3 PosDef.one injective_X3 hσ (hasLaw_id_P3 β)

theorem hasLaw_tStat_X3 :
    HasLaw (fun z => tStat X3 1 ![0, 1] (![0, 1] ⬝ᵥ β) (WithLp.ofLp z)) (studentT 1) (P3 β σ2) :=
  hasLaw_tStat card_X3 PosDef.one injective_X3 hσ (fun h => one_ne_zero (congrFun h 1))
    (hasLaw_id_P3 β)

theorem coverage_X3 (q : ℝ) :
    P3 β σ2 {z | |![0, 1] ⬝ᵥ glsEstimate X3 1 (WithLp.ofLp z) - ![0, 1] ⬝ᵥ β| ≤
        q * √(residualMeanSquare X3 1 (WithLp.ofLp z) *
          (![0, 1] ⬝ᵥ ((X3ᵀ * (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ * X3)⁻¹ *ᵥ ![0, 1])))} =
      studentT 1 (Set.Icc (-q) q) :=
  measure_tStat_coverage card_X3 PosDef.one injective_X3 hσ
    (fun h => one_ne_zero (congrFun h 1)) (hasLaw_id_P3 β) q

/-- Under `β₂ = 0` the `F` statistic of `C = (0, 1)` has law `F(1, 1)`. -/
theorem hasLaw_fStat_X3 (hβ : β 1 = 0) :
    HasLaw (fun z => fStat X3 1 C3 ![0] (WithLp.ofLp z)) (fLaw 1 1) (P3 β σ2) := by
  exact hasLaw_fStat card_X3 PosDef.one injective_X3 hσ injective_C3
    (d := ![0]) (by ext i; fin_cases i; simp [C3, mulVec, dotProduct, Fin.sum_univ_succ, hβ])
    (r := 0) (by simp) (hasLaw_id_P3 β)

end Laws

/-- **Restricted least squares** under `β₂ = 0`: the minimum of `S(b)` over `{b₂ = 0}` is
`RSS + W = 1/6 + 9/2 = 14/3` (`restrictedEstimate_spec`), and `F = W / s² = 27 = (3 √3)²`. -/
theorem restricted_X3 :
    glsObjective X3 1 y3 (restrictedEstimate X3 C3 ![0] y3) = 14 / 3 ∧
      fStat X3 1 C3 ![0] y3 = 27 := by
  obtain ⟨-, hval, -⟩ := restrictedEstimate_spec injective_X3 injective_C3 ![0] y3
  have hCC : C3 * (X3ᵀ * X3)⁻¹ * C3ᵀ = !![1 / 2] := by
    rw [inv_gram_X3]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [C3, Matrix.mul_apply, Fin.sum_univ_succ]
  have hinv : (!![1 / 2] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![2] := by
    refine inv_eq_left_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply]
  have hW : (C3 *ᵥ glsEstimate X3 1 y3 - ![0]) ⬝ᵥ ((C3 * (X3ᵀ * X3)⁻¹ * C3ᵀ)⁻¹ *ᵥ
      (C3 *ᵥ glsEstimate X3 1 y3 - ![0])) = 9 / 2 := by
    rw [hCC, hinv, glsEstimate_X3]
    norm_num [C3, mulVec, dotProduct, Fin.sum_univ_succ]
  refine ⟨by rw [hval, hW, residualSS_X3]; norm_num, ?_⟩
  rw [fStat, inv_one, Matrix.mul_one, hW, rms_X3]
  norm_num

/-- **The likelihood ratio test** for `β₂ = 0` at `y = (1, 2, 4)`: every likelihood is at most
`Lmax(1/6)` (`gaussianLik_le_maxLik`), and the likelihood ratio is
`(√(1 + F))⁻³ = (√28)⁻³` (`maxLik_div_maxLik`), below its value `1` at `F = 0`
(`strictAntiOn_likelihoodRatio`). -/
theorem likelihoodRatio_X3 :
    (∀ b v, 0 < v → gaussianLik X3 y3 b v ≤ maxLik 3 (1 / 6)) ∧
      maxLik 3 (14 / 3) / maxLik 3 (1 / 6) = (√28)⁻¹ ^ 3 ∧ (√28)⁻¹ ^ 3 < (1 : ℝ) := by
  have hR : (0 : ℝ) < residualSS X3 1 y3 := by rw [residualSS_X3]; norm_num
  have h := (maxLik_div_maxLik card_X3 le_rfl (by simp) injective_X3 injective_C3 ![0]
    (y := y3) hR).2.2.2.2
  rw [restricted_X3.1, restricted_X3.2, residualSS_X3] at h
  have hanti := strictAntiOn_likelihoodRatio (N := 3) (q := 1) (m := 1) (by norm_num) le_rfl le_rfl
    (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 27)) (by norm_num)
  have e : (1 : ℝ) + 27 = 28 := by norm_num
  refine ⟨fun b v hv => ?_, by simpa [e] using h, by simpa [e] using hanti⟩
  · have hle := (glsObjective_glsEstimate_le PosDef.one injective_X3 y3 b).1
    have h' := gaussianLik_le_maxLik (by norm_num : (0 : ℝ) < 1 / 6)
      (le_of_eq_of_le residualSS_X3.symm hle) hv
    simpa using h'

/-- **Unbiased scale**: under the Gaussian product model with variance `2` the residual mean
square has mean `2`. -/
theorem integral_residualMeanSquare_X3 (β : Fin 2 → ℝ) :
    ∫ x, residualMeanSquare X3 1 (fun i => x i)
      ∂(Measure.pi fun i => gaussianReal ((X3 *ᵥ β) i) (2 : ℝ).toNNReal) = 2 := by
  have h := isLinearModel_pi_gaussian X3 (v := fun _ => 2) (fun _ => by norm_num)
  have h2 : diagonal (fun _ : Fin 3 => (2 : ℝ)) = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [← diagonal_one, ← diagonal_smul]
    congr 1
    funext i
    simp
  rw [h2] at h
  exact h.integral_residualMeanSquare PosDef.one injective_X3 (by simp) β

/-! ### A rank deficient design -/

/-- The design with two equal rows `(1, 1)`. -/
def Xd : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]

/-- The data `y = (1, 3)`. -/
def yd : Fin 2 → ℝ := ![1, 3]

theorem Xd_mulVec (b : Fin 2 → ℝ) : Xd *ᵥ b = ![b 0 + b 1, b 0 + b 1] := by
  ext i
  fin_cases i <;> simp [Xd, mulVec, dotProduct, Fin.sum_univ_succ]

theorem Xd_transpose_mulVec (a : Fin 2 → ℝ) : Xdᵀ *ᵥ a = ![a 0 + a 1, a 0 + a 1] := by
  ext i
  fin_cases i <;> simp [Xd, mulVec, dotProduct, Fin.sum_univ_succ]

/-- The design is rank deficient: `X (1, -1) = 0`. -/
theorem not_injective_Xd : ¬ Function.Injective Xd.mulVec := by
  intro h
  have := h (a₁ := ![1, -1]) (a₂ := 0) (by rw [Xd_mulVec, mulVec_zero]; ext i; fin_cases i <;> simp)
  have h0 := congrFun this 0
  simp at h0

theorem normalEquations_Xd_iff (b : Fin 2 → ℝ) :
    (Xdᵀ * Xd) *ᵥ b = Xdᵀ *ᵥ yd ↔ b 0 + b 1 = 2 := by
  rw [← mulVec_mulVec, Xd_mulVec, Xd_transpose_mulVec, Xd_transpose_mulVec]
  constructor
  · intro h
    have h0 : b 0 + b 1 + (b 0 + b 1) = 1 + 3 := by simpa [yd] using congrFun h 0
    linarith
  · intro h
    have h' : b 0 + b 1 + (b 0 + b 1) = 1 + 3 := by linarith
    ext i
    fin_cases i <;> simpa [yd] using h'

/-- **Invariance of the fitted values**: `(2, 0)` and `(0, 2)` both solve the normal equations
and have fitted values `(2, 2)` and the same residual sum of squares `2`. -/
theorem fitted_Xd :
    Xd *ᵥ ![2, 0] = Xd *ᵥ ![0, 2] ∧ Xd *ᵥ ![2, 0] = ![2, 2] ∧
      glsObjective Xd 1 yd ![2, 0] = glsObjective Xd 1 yd ![0, 2] ∧
      glsObjective Xd 1 yd ![2, 0] = 2 := by
  have h1 := (normalEquations_Xd_iff ![2, 0]).2 (by simp)
  have h2 := (normalEquations_Xd_iff ![0, 2]).2 (by simp)
  obtain ⟨hf, ho⟩ := mulVec_eq_of_normalEquations h1 h2
  refine ⟨hf, by rw [Xd_mulVec]; ext i; fin_cases i <;> norm_num, ho, ?_⟩
  rw [glsObjective_one, Xd_mulVec]
  norm_num [yd, dotProduct, Fin.sum_univ_succ]

/-- **The minimum norm solution** is `(1, 1)`. -/
theorem minNormSolution_Xd : minNormSolution Xd yd = ![1, 1] := by
  refine (eq_minNormSolution_of_mem_range ((normalEquations_Xd_iff _).2 (by norm_num))
    ⟨![1 / 2, 1 / 2], ?_⟩).symm
  rw [mulVecLin_apply, Xd_transpose_mulVec]
  ext i
  fin_cases i <;> norm_num

/-- **Estimability**: `β₁ + β₂` is estimable and `β₁` is not. -/
theorem isEstimable_Xd : IsEstimable Xd ![1, 1] ∧ ¬ IsEstimable Xd ![1, 0] := by
  rw [isEstimable_iff, isEstimable_iff]
  refine ⟨⟨![1 / 2, 1 / 2], ?_⟩, ?_⟩
  · rw [mulVecLin_apply, Xd_transpose_mulVec]
    ext i
    fin_cases i <;> norm_num
  · rintro ⟨a, ha⟩
    rw [mulVecLin_apply, Xd_transpose_mulVec] at ha
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    simp at h0 h1
    linarith

/-- **Unbiased estimation**: in the Gaussian model `yᵢ ~ N((X β)ᵢ, 1)` with the rank deficient
design, `β₁ + β₂` has a linear unbiased estimator and `β₁` has none
(`IsLinearModel.exists_unbiased_iff`). -/
theorem unbiased_Xd :
    (∃ a : Fin 2 → ℝ, ∀ β, ∫ x, a ⬝ᵥ (fun i => x i)
        ∂(Measure.pi fun i => gaussianReal ((Xd *ᵥ β) i) (1 : ℝ).toNNReal) = ![1, 1] ⬝ᵥ β) ∧
      ¬ ∃ a : Fin 2 → ℝ, ∀ β, ∫ x, a ⬝ᵥ (fun i => x i)
        ∂(Measure.pi fun i => gaussianReal ((Xd *ᵥ β) i) (1 : ℝ).toNNReal) = ![1, 0] ⬝ᵥ β := by
  have h := isLinearModel_pi_gaussian Xd (v := fun _ => 1) (fun _ => one_pos)
  exact ⟨(h.exists_unbiased_iff _).2 isEstimable_Xd.1,
    fun h' => isEstimable_Xd.2 ((h.exists_unbiased_iff _).1 h')⟩

/-! ### The intercept only model -/

/-- With `v = (1, 1)` and `y = (1, 3)`: `θ̂ = 2` and `Q = RSS = 2`. -/
theorem onesDesign_example :
    glsEstimate (onesDesign (Fin 2)) (diagonal ![1, 1]) ![1, 3] = (fun _ => 2) ∧
      residualSS (onesDesign (Fin 2)) (diagonal ![1, 1]) ![1, 3] = 2 := by
  have hv : ∀ i, 0 < (![1, 1] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> simp
  have hivw : ivwEstimate ![1, 1] ![1, 3] = 2 := by
    norm_num [ivwEstimate, PopulationAdjustment.weightedMean, ivWeight, Fin.sum_univ_succ]
  refine ⟨by rw [glsEstimate_onesDesign hv, hivw], ?_⟩
  rw [residualSS_onesDesign hv, cochranQ, hivw]
  norm_num [ivWeight, Fin.sum_univ_succ]

/-- The Hartung-Knapp statistic of `k = 3` independent studies `Yᵢ ~ N(θ, σ²)` has law `t₂`. -/
theorem hasLaw_hartungKnapp_example {θ σ2 : ℝ} (hσ : 0 < σ2) :
    HasLaw (fun x : Fin 3 → ℝ => hartungKnappStat (fun _ => 1) θ fun i => x i) (studentT 2)
      (Measure.pi fun _ => gaussianReal θ (σ2 * 1).toNNReal) :=
  hasLaw_hartungKnappStat_of_tStat (by simp) (by norm_num) (fun _ => one_pos) hσ
    (iIndepFun_pi fun _ => aemeasurable_id)
    fun i => (measurePreserving_eval (fun _ : Fin 3 => gaussianReal θ (σ2 * 1).toNNReal) i).hasLaw

/-- Cochran's `Q` of `k = 3` independent studies `Yᵢ ~ N(θ, σ²)` satisfies `Q / σ² ~ χ²₂`. -/
theorem hasLaw_cochranQ_example {θ σ2 : ℝ} (hσ : 0 < σ2) :
    HasLaw (fun x : Fin 3 → ℝ => cochranQ (fun _ => 1) (fun i => x i) / σ2) (chiSquared 2)
      (Measure.pi fun _ => gaussianReal θ (σ2 * 1).toNNReal) :=
  hasLaw_cochranQ_div_of_residualSS (by simp) (fun _ => one_pos) hσ
    (iIndepFun_pi fun _ => aemeasurable_id)
    fun i => (measurePreserving_eval (fun _ : Fin 3 => gaussianReal θ (σ2 * 1).toNNReal) i).hasLaw

/-- The Egger statistic of `k = 3` independent studies with standard errors `(1, 1, 1/2)` has law
`t₁`. -/
theorem hasLaw_egger_example {θ σ2 : ℝ} (hσ : 0 < σ2) :
    HasLaw (fun x : Fin 3 → ℝ => eggerStat ![1, 1, 1 / 2] fun i => x i) (studentT 1)
      (Measure.pi fun i => gaussianReal θ (σ2 * (![1, 1, 1 / 2] : Fin 3 → ℝ) i ^ 2).toNNReal) :=
  hasLaw_eggerStat_of_tStat (by simp) le_rfl (fun i => by fin_cases i <;> norm_num)
    ⟨0, 2, by norm_num⟩ hσ (iIndepFun_pi fun _ => aemeasurable_id)
    fun i => (measurePreserving_eval
      (fun i : Fin 3 => gaussianReal θ (σ2 * (![1, 1, 1 / 2] : Fin 3 → ℝ) i ^ 2).toNNReal) i).hasLaw

end LinearModelExamples

end NetworkMetaAnalysis

end CausalInference
