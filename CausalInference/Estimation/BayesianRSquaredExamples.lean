/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.BayesianRSquared
public import CausalInference.NetworkMetaAnalysis.LinearModelRankDeficient

/-!
# Examples of the Bayesian R²

* **The classical ratio exceeds `1`**: for `x = (-2, -1, 0, 1, 2)`,
  `y = (-1.3, -0.4, -0.5, 1.4, 0.8)` and the coefficient
  `b = (25 · 1 + ∑ xᵢ yᵢ)/(25 + ∑ xᵢ²) = 31/35`, the fitted values `b x` give
  `V(ŷ)/V(y) = 3844/2303 > 1`, while the Bayesian R² with `σ² = 1` is `961/1451 ∈ [0, 1]`
  (`classical_gt_one_example`). The least squares fit with an intercept has `R² = 36/47`,
  which is also its residual based Bayesian R² (`leastSquares_example`).
* **The model based R² with the plug in `σ̂² = RSS/(N - k)` can decrease when a column is
  added**: for `y = (2, 0, -2, 0)`, the design `(1, x)` with `x = (1, 1, -1, -1)` gives `2/5`, and
  adding `z = (1, -1, 1, -1)` gives `1/4`, while the classical `R² = 1/2` for both
  (`plugIn_not_monotone`).
* **Affine changes**: `y ↦ 3 + 2 y` leaves both Bayesian R² unchanged
  (`affine_logistic_instances`).
* **Expected residual variance** for independent normal errors with variances `vᵢ`:
  `E V(e) = ∑ᵢ vᵢ/N` (`integral_sampleVar_pi_gaussian`), and the logistic R² for
  `π = (1/4, 3/4)`, which is `2/5` (`logistic_example`).
-/

@[expose] public section

namespace CausalInference

namespace BayesianRSquared

open MeasureTheory ProbabilityTheory Matrix NetworkMetaAnalysis
open scoped NNReal

/-! ### The classical ratio above one -/

section ClassicalAboveOne

/-- The covariate `x = (-2, -1, 0, 1, 2)`. -/
noncomputable def x5 : Fin 5 → ℝ := ![-2, -1, 0, 1, 2]

/-- The outcome `y = (-1.3, -0.4, -0.5, 1.4, 0.8)`. -/
noncomputable def y5 : Fin 5 → ℝ := ![-1.3, -0.4, -0.5, 1.4, 0.8]

theorem sampleVar_five (a : Fin 5 → ℝ) :
    sampleVar a = ((a 0 - (a 0 + a 1 + a 2 + a 3 + a 4) / 5) ^ 2 +
      (a 1 - (a 0 + a 1 + a 2 + a 3 + a 4) / 5) ^ 2 +
      (a 2 - (a 0 + a 1 + a 2 + a 3 + a 4) / 5) ^ 2 +
      (a 3 - (a 0 + a 1 + a 2 + a 3 + a 4) / 5) ^ 2 +
      (a 4 - (a 0 + a 1 + a 2 + a 3 + a 4) / 5) ^ 2) / 4 := by
  simp only [sampleVar, MetaAnalysis.regMean, Fin.sum_univ_five, Fintype.card_fin]
  norm_num

/-- **The classical ratio exceeds `1`** for the fitted values `b x`,
`b = (25 · 1 + ∑ xᵢ yᵢ)/(25 + ∑ xᵢ²) = 31/35`, while the model based Bayesian R² with
`σ² = 1` lies in `[0, 1]`. -/
theorem classical_gt_one_example :
    (1 / 0.04 * 1 + ∑ i, x5 i * y5 i) / (1 / 0.04 + ∑ i, x5 i ^ 2) = (31 / 35 : ℝ) ∧
      classicalRSquared y5 (fun i => 31 / 35 * x5 i) = 3844 / 2303 ∧
      1 < classicalRSquared y5 (fun i => 31 / 35 * x5 i) ∧
      bayesRSquared (fun i => 31 / 35 * x5 i) 1 = 961 / 1451 ∧
      bayesRSquared (fun i => 31 / 35 * x5 i) 1 ∈ Set.Icc 0 1 := by
  have hc : classicalRSquared y5 (fun i => 31 / 35 * x5 i) = 3844 / 2303 := by
    rw [classicalRSquared, sampleVar_five, sampleVar_five]
    norm_num [x5, y5]
  refine ⟨?_, hc, by rw [hc]; norm_num, ?_, bayesRSquared_mem_Icc _ zero_le_one⟩
  · simp only [Fin.sum_univ_five, x5, y5]
    norm_num
  · rw [bayesRSquared, sampleVar_five]
    norm_num [x5]

/-- The design `(1, x)` for `x = (-2, -1, 0, 1, 2)`. -/
noncomputable def X5 : Matrix (Fin 5) (Fin 2) ℝ := !![1, -2; 1, -1; 1, 0; 1, 1; 1, 2]

theorem X5_mulVec (b : Fin 2 → ℝ) :
    X5 *ᵥ b = ![b 0 - 2 * b 1, b 0 - b 1, b 0, b 0 + b 1, b 0 + 2 * b 1] := by
  ext i
  fin_cases i <;> simp [X5, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem injective_X5 : Function.Injective X5.mulVec := by
  intro a b h
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [X5_mulVec] at h2 h3
  norm_num at h2 h3
  ext j
  fin_cases j
  · exact h2
  · simp only [Fin.mk_one, Fin.isValue]
    linarith

theorem glsEstimate_X5 : glsEstimate X5 1 y5 = ![0, 3 / 5] := by
  refine glsEstimate_one_eq_of_normalEquations injective_X5 ?_
  ext i
  fin_cases i <;> norm_num [X5, y5, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ]

/-- **Least squares**: the fit `ŷ = (3/5) x` has `R² = 36/47`, which is its residual based
Bayesian R² (`residualRSquared_glsEstimate`). -/
theorem leastSquares_example :
    rSquared X5 y5 = 36 / 47 ∧ residualRSquared y5 (X5 *ᵥ glsEstimate X5 1 y5) = 36 / 47 := by
  have hint : ∃ v, X5 *ᵥ v = fun _ => 1 :=
    ⟨![1, 0], by rw [X5_mulVec]; ext i; fin_cases i <;> simp⟩
  have hres : residualRSquared y5 (X5 *ᵥ glsEstimate X5 1 y5) = 36 / 47 := by
    rw [glsEstimate_X5, X5_mulVec, residualRSquared, sampleVar_five, sampleVar_five]
    norm_num [y5]
  refine ⟨?_, hres⟩
  rw [← residualRSquared_glsEstimate injective_X5 hint (by simp) y5, hres]

end ClassicalAboveOne

/-! ### The plug in model based R² is not monotone -/

section PlugIn

/-- The **model based R² at the least squares fit with `σ̂² = RSS/(N - k)`**. -/
noncomputable def plugInRSquared {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    [DecidableEq p]
    (X : Matrix n p ℝ) (y : n → ℝ) : ℝ :=
  bayesRSquared (X *ᵥ glsEstimate X 1 y)
    (residualSS X 1 y / (Fintype.card n - Fintype.card p))

/-- The design `(1, x)`, `x = (1, 1, -1, -1)`. -/
noncomputable def Xa : Matrix (Fin 4) (Fin 2) ℝ := !![1, 1; 1, 1; 1, -1; 1, -1]

/-- The design `(1, x, z)`, `z = (1, -1, 1, -1)`. -/
noncomputable def Xb : Matrix (Fin 4) (Fin 3) ℝ := !![1, 1, 1; 1, 1, -1; 1, -1, 1; 1, -1, -1]

/-- The coefficients expressing `(1, x)` through `(1, x, z)`. -/
noncomputable def Aab : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]

/-- The outcome `y = (2, 0, -2, 0)`. -/
noncomputable def y4 : Fin 4 → ℝ := ![2, 0, -2, 0]

theorem Xa_mulVec (b : Fin 2 → ℝ) : Xa *ᵥ b = ![b 0 + b 1, b 0 + b 1, b 0 - b 1, b 0 - b 1] := by
  ext i
  fin_cases i <;> simp [Xa, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem Xb_mulVec (b : Fin 3 → ℝ) : Xb *ᵥ b =
    ![b 0 + b 1 + b 2, b 0 + b 1 - b 2, b 0 - b 1 + b 2, b 0 - b 1 - b 2] := by
  ext i
  fin_cases i <;> simp [Xb, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem injective_Xa : Function.Injective Xa.mulVec := by
  intro a b h
  have h0 := congrFun h 0
  have h2 := congrFun h 2
  simp only [Xa_mulVec] at h0 h2
  norm_num at h0 h2
  ext j
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]; linarith
  · simp only [Fin.mk_one, Fin.isValue]; linarith

theorem injective_Xb : Function.Injective Xb.mulVec := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Xb_mulVec] at h0 h1 h2
  norm_num at h0 h1 h2
  ext j
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]; linarith
  · simp only [Fin.mk_one, Fin.isValue]; linarith
  · simp only [Fin.reduceFinMk, Fin.isValue]; linarith

theorem glsEstimate_Xa : glsEstimate Xa 1 y4 = ![0, 1] := by
  refine glsEstimate_one_eq_of_normalEquations injective_Xa ?_
  ext i
  fin_cases i <;> norm_num [Xa, y4, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ]

theorem glsEstimate_Xb : glsEstimate Xb 1 y4 = ![0, 1, 0] := by
  refine glsEstimate_one_eq_of_normalEquations injective_Xb ?_
  ext i
  fin_cases i <;> norm_num [Xb, y4, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ]

theorem sampleVar_four (a : Fin 4 → ℝ) :
    sampleVar a = ((a 0 - (a 0 + a 1 + a 2 + a 3) / 4) ^ 2 +
      (a 1 - (a 0 + a 1 + a 2 + a 3) / 4) ^ 2 + (a 2 - (a 0 + a 1 + a 2 + a 3) / 4) ^ 2 +
      (a 3 - (a 0 + a 1 + a 2 + a 3) / 4) ^ 2) / 3 := by
  simp only [sampleVar, MetaAnalysis.regMean, Fin.sum_univ_four, Fintype.card_fin]
  norm_num

/-- **Adding the column `z` lowers the plug in model based R² from `2/5` to `1/4`**, while the
classical `R²` stays `1/2`, as `rSquared_le_of_mul` allows. -/
theorem plugIn_not_monotone :
    plugInRSquared Xa y4 = 2 / 5 ∧ plugInRSquared Xb y4 = 1 / 4 ∧
      rSquared Xa y4 = 1 / 2 ∧ rSquared Xb y4 = 1 / 2 ∧ rSquared Xa y4 ≤ rSquared Xb y4 := by
  have hA : Xb * Aab = Xa := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Xa, Xb, Aab, Matrix.mul_apply, Fin.sum_univ_succ]
  have hint : ∃ v, Xa *ᵥ v = fun _ => 1 :=
    ⟨![1, 0], by rw [Xa_mulVec]; ext i; fin_cases i <;> simp⟩
  have hRa : residualSS Xa 1 y4 = 4 := by
    rw [residualSS, glsEstimate_Xa, glsObjective_one, Xa_mulVec]
    norm_num [y4, dotProduct, Fin.sum_univ_four]
  have hRb : residualSS Xb 1 y4 = 4 := by
    rw [residualSS, glsEstimate_Xb, glsObjective_one, Xb_mulVec]
    norm_num [y4, dotProduct, Fin.sum_univ_four]
  have htss : totalSS y4 = 8 := by
    simp [totalSS, MetaAnalysis.regMean, y4, Fin.sum_univ_four]
    norm_num
  have hra : rSquared Xa y4 = 1 / 2 := by
    rw [rSquared_eq_one_sub injective_Xa hint y4 (by rw [htss]; norm_num), hRa, htss]
    norm_num
  have hrb : rSquared Xb y4 = 1 / 2 := by
    have hintb : ∃ v, Xb *ᵥ v = fun _ => 1 :=
      ⟨![1, 0, 0], by rw [Xb_mulVec]; ext i; fin_cases i <;> simp⟩
    rw [rSquared_eq_one_sub injective_Xb hintb y4 (by rw [htss]; norm_num), hRb, htss]
    norm_num
  refine ⟨?_, ?_, hra, hrb, rSquared_le_of_mul injective_Xa injective_Xb hint hA y4
    (by rw [htss]; norm_num)⟩
  · rw [plugInRSquared, hRa, glsEstimate_Xa, Xa_mulVec, bayesRSquared, sampleVar_four]
    simp only [Fintype.card_fin]
    norm_num
  · rw [plugInRSquared, hRb, glsEstimate_Xb, Xb_mulVec, bayesRSquared, sampleVar_four]
    simp only [Fintype.card_fin]
    norm_num

end PlugIn

/-! ### The residual variance and the logistic R² -/

section Residual

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Independent normal errors** `eᵢ ~ N(0, vᵢ)`, `vᵢ > 0`, satisfy the hypotheses of
`integral_sampleVar_of_uncorrelated`: `E V(e) = ∑ᵢ vᵢ/N` for `N ≥ 2`. -/
theorem integral_sampleVar_pi_gaussian {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hN : 2 ≤ Fintype.card n) :
    (∀ i j, Integrable (fun ω : n → ℝ => ω i * ω j)
        (Measure.pi fun i => gaussianReal 0 (v i).toNNReal)) ∧
      (∀ i j, ∫ ω, ω i * ω j ∂(Measure.pi fun i => gaussianReal 0 (v i).toNNReal) =
        if i = j then v i else 0) ∧
      ∫ ω, sampleVar (fun i => ω i) ∂(Measure.pi fun i => gaussianReal 0 (v i).toNNReal) =
        (∑ i, v i) / Fintype.card n := by
  have h := isLinearModel_pi_gaussian (0 : Matrix n Unit ℝ) hv
  simp only [zero_mulVec, Pi.zero_apply] at h
  have hint : ∀ i j, Integrable (fun ω : n → ℝ => ω i * ω j)
      (Measure.pi fun i => gaussianReal 0 (v i).toNNReal) := fun i j =>
    (h.memLp 0 i).integrable_mul (h.memLp 0 j)
  have hcov : ∀ i j, ∫ ω, ω i * ω j ∂(Measure.pi fun i => gaussianReal 0 (v i).toNNReal) =
      if i = j then v i else 0 := by
    intro i j
    have hc := congrFun (congrFun (h.covMatrix_eq 0) i) j
    simp only [BiasAnalysis.MeasurementError.covMatrix, Matrix.of_apply, covariance,
      h.integral_eq 0, diagonal_apply] at hc
    simpa using hc
  exact ⟨hint, hcov, integral_sampleVar_of_uncorrelated hN hint hcov⟩

/-- **The logistic R² for `π = (1/4, 3/4)` is `2/5`**, and it is the model based R² with the
expected sample variance of errors with variances `πᵢ (1 - πᵢ) = 3/16` (here normal). -/
theorem logistic_example :
    logisticRSquared ![1 / 4, 3 / 4] = 2 / 5 ∧
      logisticRSquared ![1 / 4, 3 / 4] = bayesRSquared ![1 / 4, 3 / 4]
        (∫ ω, sampleVar (fun i => ω i)
          ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 ((3 : ℝ) / 16).toNNReal)) := by
  have hv : ∀ _ : Fin 2, (0 : ℝ) < 3 / 16 := fun _ => by norm_num
  obtain ⟨hint, hcov, -⟩ := integral_sampleVar_pi_gaussian hv (by simp)
  have hcov' : ∀ i j : Fin 2, ∫ ω, ω i * ω j
      ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 ((3 : ℝ) / 16).toNNReal) =
      if i = j then (![1 / 4, 3 / 4] : Fin 2 → ℝ) i * (1 - (![1 / 4, 3 / 4] : Fin 2 → ℝ) i)
        else 0 := by
    intro i j
    rw [hcov]
    split_ifs with hij
    · subst hij
      fin_cases i <;> norm_num
    · rfl
  refine ⟨?_, logisticRSquared_eq_integral (by simp) hint hcov'⟩
  simp only [logisticRSquared, sampleVar, MetaAnalysis.regMean, Fin.sum_univ_two,
    Fintype.card_fin]
  norm_num

/-- **Affine changes and the logistic range**: `y ↦ 3 + 2 y` leaves both Bayesian R² unchanged
for the fitted values `(31/35) x`, and the logistic R² of `π = (1/4, 3/4)` lies in `[0, 1]`. -/
theorem affine_logistic_instances :
    bayesRSquared (fun i => 3 + 2 * (31 / 35 * x5 i)) (2 ^ 2 * 1) =
        bayesRSquared (fun i => 31 / 35 * x5 i) 1 ∧
      residualRSquared (fun i => 3 + 2 * y5 i) (fun i => 3 + 2 * (31 / 35 * x5 i)) =
        residualRSquared y5 (fun i => 31 / 35 * x5 i) ∧
      logisticRSquared ![1 / 4, 3 / 4] ∈ Set.Icc 0 1 :=
  ⟨bayesRSquared_affine 3 two_ne_zero _ 1, residualRSquared_affine 3 3 two_ne_zero _ _,
    logisticRSquared_mem_Icc fun i => by fin_cases i <;> norm_num⟩

end Residual

end BayesianRSquared

end CausalInference
