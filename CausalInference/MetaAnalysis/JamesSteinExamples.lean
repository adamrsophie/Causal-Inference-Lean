/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.JamesSteinRisk
public import CausalInference.MetaAnalysis.JamesSteinEmpiricalBayes

/-!
# Instances of Stein's lemma and of James-Stein shrinkage

Concrete models on which every hypothesis of the general results is discharged and the numbers
are recomputed.

* Stein's lemma for `g(x) = x` under `N(1, 2)`: `E[(X - 1) X] = 2`
  (`stein_lemma_gaussianReal_id_example`); the multivariate form for `g(y) = y` under
  `N(1, 3) ⊗ N(-1, 3)`: `E[(X - θ) ⬝ᵥ X] = 6` (`stein_lemma_sphericalNormal_id_example`).
* Stein's unbiased risk identity for `X - X/2` under `N(0, 4) ⊗ N(0, 4)`: the risk is `2`
  (`stein_unbiased_risk_half_example`).
* Shrinkage by `1 - 1/‖X‖²` for `k = 3`, `σ² = 1` at `θ = 0`: the risk is `2`
  (`shrinkage_risk_inv_sumSq_example`).
* The James-Stein estimator for `k = 3`, `σ² = 2` at `θ = 0`: `E[1/‖X‖²] = 1/2` and the risk is
  `3 · 2 - (3 - 2) · 2 = 4 = 2σ²`, against `6` for `X` (`jamesStein_risk_zero_example`); for
  `k = 3`, `θ = (1, 2, 3)`, `σ² = 1` the risk is below `3` (`jamesStein_risk_example`), also as
  the trace of the mean squared error matrix (`trace_mseMatrix_jamesStein_example`).
* `E[1/‖X‖²] = ∞` for `k = 2` at `θ = 0` (`not_integrable_inv_sumSq_example`).
* Shrinkage toward the grand mean for `k = 4`, `θ = (1, 2, 3, 4)`, `σ² = 1`: the risk is below
  `4` (`jamesSteinGrandMean_risk_example`).
* The positive part estimator for `k = 3`, `θ = (0, 1, 0)`, `σ² = 1`
  (`jamesSteinPlus_risk_example`), the sign lemma for `h = 1` under `N(2, 1)`
  (`mul_integral_mul_sq_gaussianReal_example`) and its coordinate form under
  `N(2, 1) ⊗ N(0, 1)` (`mul_integral_mul_coord_example`).
* Empirical Bayes in the random effects model with `k = 4`, `σ² = 1`, `τ² = 3`: the James-Stein
  factor has expectation `1/4 = σ²/(σ² + τ²)` (`integral_jamesSteinFactor_example`),
  `‖Y - θ‖²/4 ~ χ²₄` (`hasLaw_sumSq_div_chiSquared_example`), and `E[1/χ²₄] = 1/2`
  (`integral_inv_chiSquared_four`).
-/

@[expose] public section

namespace CausalInference

namespace MetaAnalysis

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

/-- **Stein's lemma for `g(x) = x`**: for `X ~ N(1, 2)`, `E[(X - 1) X] = 2 E[1] = 2`. -/
theorem stein_lemma_gaussianReal_id_example :
    ∫ z, (z - 1) * z ∂gaussianReal 1 (2 : ℝ).toNNReal = 2 := by
  have h := (stein_lemma_gaussianReal (θ := 1) (σ2 := 2) (g := id) (g' := fun _ ↦ 1)
    two_pos measurable_const (fun z ↦ by simp) (integrable_const _)).2
  simpa using h

/-- **The multivariate Stein lemma for `g(y) = y`**: for `X ~ N(1, 3) ⊗ N(-1, 3)`,
`E[(X - θ) ⬝ᵥ X] = 3 E[div g(X)] = 3 · 2 = 6`. -/
theorem stein_lemma_sphericalNormal_id_example :
    ∫ y, (y - ![1, -1]) ⬝ᵥ y ∂sphericalNormal ![1, -1] 3 = 6 := by
  have hg : ∀ i, Integrable (fun y : Fin 2 → ℝ ↦ (y i - ![1, -1] i) * y i)
      (sphericalNormal ![1, -1] 3) := fun i ↦ by
    have hm : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal (![(1 : ℝ), -1] i) (3 : ℝ).toNNReal) :=
      memLp_id_gaussianReal' 2 (by simp)
    exact integrable_comp_eval (μ := fun j ↦ gaussianReal (![(1 : ℝ), -1] j) (3 : ℝ).toNNReal)
      ((hm.sub (memLp_const _)).integrable_mul hm)
  have h := stein_lemma_sphericalNormal ![1, -1] (σ2 := 3) (by norm_num) (g := fun y ↦ y)
    (D := fun _ _ ↦ 1) (fun _ ↦ measurable_const) (fun _ ↦ integrable_const _) hg
    (fun i ↦ Eventually.of_forall fun y x ↦ by simp)
  rw [h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul]
  norm_num

/-- **Stein's unbiased risk identity for `X - X/2`**: for `X ~ N(0, 4) ⊗ N(0, 4)` and
`g(y) = -y/2`, `div g = -1`, the risk `E‖X + g(X)‖² = E[2 · 4 + ‖X‖²/4 - 2 · 4] = 2`. -/
theorem stein_unbiased_risk_half_example :
    ∫ y, ∑ i, (y i + -(y i / 2) - (0 : Fin 2 → ℝ) i) ^ 2 ∂sphericalNormal 0 4 = 2 := by
  have hsq := integrable_sq_sub_sphericalNormal (0 : Fin 2 → ℝ) 4
  have hg : ∀ i, Integrable (fun y : Fin 2 → ℝ ↦ (y i - (0 : Fin 2 → ℝ) i) * -(y i / 2))
      (sphericalNormal 0 4) := fun i ↦ by
    refine ((hsq i).const_mul (-1 / 2)).congr (Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.zero_apply, sub_zero]
    ring
  have hg2 : ∀ i, Integrable (fun y : Fin 2 → ℝ ↦ (-(y i / 2)) ^ 2) (sphericalNormal 0 4) :=
    fun i ↦ by
      refine ((hsq i).const_mul (1 / 4)).congr (Eventually.of_forall fun y ↦ ?_)
      simp only [Pi.zero_apply, sub_zero]
      ring
  have h := (stein_unbiased_risk (0 : Fin 2 → ℝ) (σ2 := 4) (by norm_num)
    (g := fun y i ↦ -(y i / 2)) (D := fun _ _ ↦ -1 / 2) (fun _ ↦ measurable_const)
    (fun _ ↦ integrable_const _) hg hg2
    (fun i ↦ Eventually.of_forall fun y x ↦ by simp; ring)).2
  rw [h]
  have e : ∀ y : Fin 2 → ℝ, ((2 : ℕ) : ℝ) * 4 + ∑ i, (-(y i / 2)) ^ 2 + 2 * 4 * ∑ _i : Fin 2,
      (-1 / 2 : ℝ) = 1 / 4 * ∑ i, (y i - (0 : Fin 2 → ℝ) i) ^ 2 := fun y ↦ by
    simp only [Fin.sum_univ_two, Pi.zero_apply, sub_zero]
    push_cast
    ring
  simp only [e]
  rw [integral_const_mul, integral_sum_sq_sub_sphericalNormal 0 (by norm_num)]
  norm_num

/-- **The James-Stein estimator at `θ = 0`** for `k = 3` and `σ² = 2`: `E[1/‖X‖²] = 1/2`, the
James-Stein risk is `3 · 2 - (3 - 2) · 2 = 4 = 2σ²`, and the risk of `X` is `6`. -/
theorem jamesStein_risk_zero_example :
    ∫ y, 1 / sumSq y ∂sphericalNormal (0 : Fin 3 → ℝ) 2 = 1 / 2 ∧
    ∫ y, ∑ i, (jamesStein 2 y i - (0 : Fin 3 → ℝ) i) ^ 2 ∂sphericalNormal 0 2 = 4 ∧
    ∫ y, ∑ i, (y i - (0 : Fin 3 → ℝ) i) ^ 2 ∂sphericalNormal 0 2 = 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_inv_sumSq_zero (k := 3) le_rfl two_pos]
    norm_num
  · rw [jamesStein_risk_zero (k := 3) le_rfl two_pos]
    norm_num
  · rw [integral_sum_sq_sub_sphericalNormal 0 (by norm_num)]
    norm_num

/-- **James-Stein dominance at `θ = (1, 2, 3)`**, `σ² = 1`: the James-Stein risk
`3 - E[1/‖X‖²]` is below the risk `3` of `X`. -/
theorem jamesStein_risk_example :
    ∫ y, ∑ i, (jamesStein 1 y i - ![1, 2, 3] i) ^ 2 ∂sphericalNormal ![1, 2, 3] 1 < 3 := by
  obtain ⟨-, -, -, -, h5, h6⟩ := jamesStein_risk (k := 3) le_rfl ![1, 2, 3] one_pos
  rw [h5]
  norm_num at h6 ⊢
  linarith

/-- **The inverse second moment is infinite in two dimensions**: `1/‖X‖²` is not integrable
under `N(0, 1) ⊗ N(0, 1)`. -/
theorem not_integrable_inv_sumSq_example :
    ¬ Integrable (fun y ↦ 1 / sumSq y) (sphericalNormal (0 : Fin 2 → ℝ) 1) :=
  not_integrable_inv_sumSq (by norm_num) le_rfl one_pos

/-- **Shrinkage toward the grand mean at `θ = (1, 2, 3, 4)`**, `σ² = 1`: the risk
`4 - E[1/S]` is below the risk `4` of `X`. -/
theorem jamesSteinGrandMean_risk_example :
    ∫ y, ∑ i, (jamesSteinGrandMean 1 y i - ![1, 2, 3, 4] i) ^ 2
      ∂sphericalNormal ![1, 2, 3, 4] 1 < 4 := by
  obtain ⟨-, -, h3, h4⟩ := jamesSteinGrandMean_risk (k := 4) le_rfl ![1, 2, 3, 4] one_pos
  rw [h3]
  rw [integral_sum_sq_sub_sphericalNormal _ zero_le_one] at h4
  norm_num at h4 ⊢
  linarith

/-- **The positive part estimator at `θ = (0, 1, 0)`**, `σ² = 1`, has smaller risk than the
James-Stein estimator. -/
theorem jamesSteinPlus_risk_example :
    ∫ y, ∑ i, (jamesSteinPlus 1 y i - ![0, 1, 0] i) ^ 2 ∂sphericalNormal ![0, 1, 0] 1 <
      ∫ y, ∑ i, (jamesStein 1 y i - ![0, 1, 0] i) ^ 2 ∂sphericalNormal ![0, 1, 0] 1 :=
  (jamesSteinPlus_risk_lt (k := 3) le_rfl ![0, 1, 0] one_pos).2

/-- **The sign lemma for `h = 1`**: for `X ~ N(2, 1)`, `2 E[X · 1] = 4 ≥ 0`. -/
theorem mul_integral_mul_sq_gaussianReal_example :
    0 ≤ 2 * ∫ x, x * (fun _ : ℝ ↦ (1 : ℝ)) (x ^ 2) ∂gaussianReal 2 (1 : ℝ).toNNReal ∧
      2 * ∫ x, x * (fun _ : ℝ ↦ (1 : ℝ)) (x ^ 2) ∂gaussianReal 2 (1 : ℝ).toNNReal = 4 := by
  have hint : Integrable (fun x : ℝ ↦ x * (fun _ : ℝ ↦ (1 : ℝ)) (x ^ 2))
      (gaussianReal 2 (1 : ℝ).toNNReal) := by
    exact ((memLp_id_gaussianReal' (μ := 2) (v := (1 : ℝ).toNNReal) 1 (by simp)).integrable
      le_rfl).congr (Eventually.of_forall fun x ↦ by simp)
  refine ⟨mul_integral_mul_sq_gaussianReal_nonneg one_pos (fun _ ↦ zero_le_one) hint, ?_⟩
  simp only [mul_one]
  rw [integral_id_gaussianReal]
  norm_num

/-- **The James-Stein factor in a random effects model with four studies**: with `σ² = 1`,
`τ² = 3` and the common mean `θ = 5`, `E[(4 - 2) · 1/‖Y - θ‖²] = 1/4 = σ²/(σ² + τ²)`. -/
theorem integral_jamesSteinFactor_example :
    ∫ ω, ((4 : ℕ) - 2 : ℝ) * 1 / sumSq (fun i : Fin 4 ↦ 5 + ω.1 i + ω.2 i - 5)
      ∂(Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 (3 : ℝ).toNNReal).prod
        (Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 (1 : ℝ).toNNReal) = 1 / 4 := by
  have h := isGaussianRandomEffectsModel_prod (ι := Fin 4) (v := fun _ ↦ 1)
    (fun _ ↦ one_pos) (τ2 := 3) (by norm_num)
  rw [h.integral_jamesSteinFactor (by norm_num) one_pos 5, shrinkageFactor]
  norm_num

/-- **The inverse moment of `χ²₄`**: `E[1/χ²₄] = 1/2`. -/
theorem integral_inv_chiSquared_four : ∫ x, 1 / x ∂chiSquared 4 = 1 / 2 := by
  rw [integral_inv_chiSquared (by norm_num : 3 ≤ 4)]
  norm_num

/-- **Shrinkage by `1 - 1/‖X‖²` at `θ = 0`** for `k = 3`, `σ² = 1`: since `E[1/‖X‖²] = 1`, the
risk is `3 + (1 - 2 · 1 · 1) · 1 = 2`. -/
theorem shrinkage_risk_inv_sumSq_example :
    ∫ y, ∑ i, ((1 - 1 / sumSq y) * y i - (0 : Fin 3 → ℝ) i) ^ 2 ∂sphericalNormal 0 1 = 2 := by
  rw [(shrinkage_risk_inv_sumSq (k := 3) (by norm_num) 0 one_pos
    (integrable_inv_sumSq le_rfl 0 one_pos) 1).2, integral_inv_sumSq_zero (k := 3) le_rfl one_pos]
  norm_num

/-- **The mean squared error matrix of the James-Stein estimator** for `k = 3`,
`θ = (1, 2, 3)`, `σ² = 1` has a smaller trace than that of `X`. -/
theorem trace_mseMatrix_jamesStein_example :
    (mseMatrix (sphericalNormal ![1, 2, 3] 1) (fun i y ↦ jamesStein 1 y i) ![1, 2, 3]).trace <
      (mseMatrix (sphericalNormal ![1, 2, 3] 1) (fun i y ↦ y i) ![1, 2, 3]).trace :=
  trace_mseMatrix_jamesStein_lt (k := 3) le_rfl _ one_pos

/-- **The scaled chi-square law in a random effects model with four studies**: with `σ² = 1`,
`τ² = 3`, `θ = 5`, `‖Y - θ‖²/4 ~ χ²₄`. -/
theorem hasLaw_sumSq_div_chiSquared_example :
    HasLaw (fun ω : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ sumSq (fun i ↦ 5 + ω.1 i + ω.2 i - 5) / (1 + 3))
      (chiSquared 4)
      ((Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 (3 : ℝ).toNNReal).prod
        (Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 (1 : ℝ).toNNReal)) :=
  (isGaussianRandomEffectsModel_prod (ι := Fin 4) (v := fun _ ↦ 1) (fun _ ↦ one_pos)
    (τ2 := 3) (by norm_num)).hasLaw_sumSq_div_chiSquared one_pos 5

/-- **The coordinate sign lemma for `f = 1`**: for `X ~ N(2, 1) ⊗ N(0, 1)`,
`θ₀ E[1 · X₀] = 2 · 2 = 4 ≥ 0`. -/
theorem mul_integral_mul_coord_example :
    0 ≤ ![(2 : ℝ), 0] 0 * ∫ y, (fun _ : ℝ ↦ (1 : ℝ)) (sumSq y) * y 0
        ∂sphericalNormal ![2, 0] 1 ∧
      ![(2 : ℝ), 0] 0 * ∫ y, (fun _ : ℝ ↦ (1 : ℝ)) (sumSq y) * y 0
        ∂sphericalNormal ![2, 0] 1 = 4 := by
  have hx : Integrable (fun x : ℝ ↦ x) (gaussianReal (![(2 : ℝ), 0] 0) (1 : ℝ).toNNReal) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hint : Integrable (fun y : Fin 2 → ℝ ↦ (fun _ : ℝ ↦ (1 : ℝ)) (sumSq y) * y 0)
      (sphericalNormal ![2, 0] 1) := by
    simp only [one_mul]
    exact integrable_comp_eval (μ := fun j ↦ gaussianReal (![(2 : ℝ), 0] j) (1 : ℝ).toNNReal)
      (i := (0 : Fin 2)) hx
  refine ⟨mul_integral_mul_coord_nonneg ![2, 0] one_pos (fun _ ↦ zero_le_one) 0 hint, ?_⟩
  simp only [one_mul]
  rw [sphericalNormal, integral_comp_eval (μ := fun j ↦ gaussianReal (![(2 : ℝ), 0] j)
    (1 : ℝ).toNNReal) (i := 0) (f := fun x ↦ x) hx.aestronglyMeasurable,
    integral_id_gaussianReal]
  norm_num

end MetaAnalysis

end CausalInference
