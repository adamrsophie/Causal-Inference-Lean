/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ComponentModel
public import CausalInference.NetworkMetaRegression.AggregationIdentity

/-!
# Component network meta-analysis with individual and aggregate data

**The model.** The additive component model with individual patient data is the multilevel model
of `NetworkMetaRegression/Model.lean` whose treatment effects and treatment by covariate
interactions are additive in the components (`componentMultilevelModel`): treatment `k` has effect
`(C d)_k` and interactions `(C Γ)_k` for component effects `d` and component by covariate
interactions `Γ`. The linear predictor of a patient with covariates `x` is
`α + xᵀβ₁ + (C (d + Γ x))_k` (`eta_componentMultilevelModel`), and the conditional effect of `b`
against `a` on the link scale is `(C_b - C_a) · (d + Γ x)` (`eta_sub_eta_componentMultilevelModel`).

**The two likelihood parts.** A study with individual data informs the conditional effects; a
study with aggregate data informs the arm means `∫ g⁻¹(η_k(x)) F(dx)` of its covariate law `F`.
On the identity link the aggregate contrast is the conditional contrast at the covariate mean
`x̄`, `(C_b - C_a) · (d + Γ x̄)` (`armMean_sub_armMean_componentMultilevelModel`), for every law
with integrable coordinates: the two parts are consistent. It has the form `δ + βᵀ x̄` of the
aggregate data regression with `δ = (C_b - C_a) · d` and `β = Γᵀ (C_b - C_a)`
(`armMean_sub_armMean_eq_regression`). It equals `δ` alone, the contrast of the individual data
part without covariates, exactly when `(C_b - C_a) · Γ x̄ = 0`
(`armMean_sub_armMean_eq_iff`).

**Aggregation bias.** Off the identity link the parts can disagree. For the inverse link `exp` and
the law with two atoms of mass `1/2`, the aggregation bias of an arm is
`(exp(η₁/2) - exp(η₂/2))² / 2` for the predictors `η₁` and `η₂` at the atoms
(`aggBias_exp_twoAtomLaw`), positive whenever `η₁ ≠ η₂` (`aggBias_exp_twoAtomLaw_pos`). With
`η₁ = a` and `η₂ = a + b` this is `exp(a) (1 - exp(b/2))² / 2`.

## Main definitions

* `componentMultilevelModel`: the multilevel model with additive effects and interactions.

## Main results

* `eta_componentMultilevelModel`, `eta_sub_eta_componentMultilevelModel`.
* `armMean_sub_armMean_componentMultilevelModel`, `armMean_sub_armMean_eq_regression`,
  `armMean_sub_armMean_eq_iff`.
* `aggBias_exp_twoAtomLaw`, `aggBias_exp_twoAtomLaw_pos`.

## References

* O. Efthimiou, M. Seo, E. Karyotaki, P. Cuijpers, T. A. Furukawa, G. Schwarzer, G. Rücker and
  D. Mavridis, *Bayesian models for aggregate and individual patient data component network
  meta-analysis*, Statistics in Medicine 41 (2022).
* D. M. Phillippo, S. Dias, A. E. Ades, M. Belger, A. Brnabic, A. Schacht, D. Saure, Z. Kadziola
  and N. J. Welton, *Multilevel network meta-regression for population-adjusted treatment
  comparisons*, Journal of the Royal Statistical Society Series A 183 (2020).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory NetworkMetaRegression IndirectComparison

variable {J K Comp : Type*} [Fintype Comp] {p : ℕ}

/-- The **additive component multilevel model**: study intercepts `μ`, prognostic effects `β₁`,
treatment effects `C d` and treatment by covariate interactions `C Γ`, for component effects `d`
and component by covariate interactions `Γ`. -/
def componentMultilevelModel (μ : J → ℝ) (β₁ : Fin p → ℝ) (C : Matrix K Comp ℝ)
    (d : Comp → ℝ) (Γ : Matrix Comp (Fin p) ℝ) : MultilevelModel J K p :=
  ⟨μ, β₁, C *ᵥ d, fun k => (C * Γ) k⟩

variable (μ : J → ℝ) (β₁ : Fin p → ℝ) (C : Matrix K Comp ℝ) (d : Comp → ℝ)
  (Γ : Matrix Comp (Fin p) ℝ)

/-- **The linear predictor of the additive component model**:
`η_k(x) = α + xᵀβ₁ + (C (d + Γ x))_k`. -/
theorem eta_componentMultilevelModel (α : ℝ) (k : K) (x : Fin p → ℝ) :
    (componentMultilevelModel μ β₁ C d Γ).eta α k x = α + x ⬝ᵥ β₁ + (C *ᵥ (d + Γ *ᵥ x)) k := by
  have h : x ⬝ᵥ (C * Γ) k = (C *ᵥ (Γ *ᵥ x)) k := by
    rw [mulVec_mulVec, mulVec, dotProduct_comm]
  simp only [MultilevelModel.eta, metaRegressionPredictor, componentMultilevelModel, h,
    mulVec_add, Pi.add_apply]
  ring

/-- **The conditional effect is additive in the components**: on the link scale the effect of `b`
against `a` for a patient with covariates `x` is `(C_b - C_a) · (d + Γ x)`. -/
theorem eta_sub_eta_componentMultilevelModel (α : ℝ) (a b : K) (x : Fin p → ℝ) :
    (componentMultilevelModel μ β₁ C d Γ).eta α b x -
        (componentMultilevelModel μ β₁ C d Γ).eta α a x =
      treatmentContrast C a b ⬝ᵥ (d + Γ *ᵥ x) := by
  rw [eta_componentMultilevelModel, eta_componentMultilevelModel, treatmentContrast_dotProduct]
  ring

section Identity

variable {F : Measure (Fin p → ℝ)} [IsProbabilityMeasure F]
  (hF : ∀ i, Integrable (fun x : Fin p → ℝ => x i) F)
include hF

/-- **The two likelihood parts agree on the identity link**: the aggregate contrast of `b` against
`a` under the covariate law `F` is the conditional contrast at the covariate mean,
`(C_b - C_a) · (d + Γ x̄)`. -/
theorem armMean_sub_armMean_componentMultilevelModel (α : ℝ) (a b : K) :
    (componentMultilevelModel μ β₁ C d Γ).armMean id α F b -
        (componentMultilevelModel μ β₁ C d Γ).armMean id α F a =
      treatmentContrast C a b ⬝ᵥ (d + Γ *ᵥ covMean F) := by
  rw [MultilevelModel.armMean_id _ α hF, MultilevelModel.armMean_id _ α hF,
    eta_sub_eta_componentMultilevelModel]

/-- **The aggregate contrast is a meta-regression on the covariate mean**: it is `δ + βᵀ x̄` with
`δ = (C_b - C_a) · d` and `β = Γᵀ (C_b - C_a)`. -/
theorem armMean_sub_armMean_eq_regression (α : ℝ) (a b : K) :
    (componentMultilevelModel μ β₁ C d Γ).armMean id α F b -
        (componentMultilevelModel μ β₁ C d Γ).armMean id α F a =
      treatmentContrast C a b ⬝ᵥ d + covMean F ⬝ᵥ (Γᵀ *ᵥ treatmentContrast C a b) := by
  rw [armMean_sub_armMean_componentMultilevelModel μ β₁ C d Γ hF, dotProduct_add,
    dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm (covMean F)]

/-- **When the aggregate contrast needs no covariate term**: it equals `(C_b - C_a) · d` exactly
when `(C_b - C_a) · Γ x̄ = 0`. -/
theorem armMean_sub_armMean_eq_iff (α : ℝ) (a b : K) :
    (componentMultilevelModel μ β₁ C d Γ).armMean id α F b -
        (componentMultilevelModel μ β₁ C d Γ).armMean id α F a =
      treatmentContrast C a b ⬝ᵥ d ↔ treatmentContrast C a b ⬝ᵥ (Γ *ᵥ covMean F) = 0 := by
  rw [armMean_sub_armMean_componentMultilevelModel μ β₁ C d Γ hF, dotProduct_add]
  constructor <;> intro h <;> linarith

end Identity

/-! ### Aggregation bias off the identity link -/

omit [Fintype Comp] in
/-- **The aggregation bias of the exponential inverse link** under the law with two atoms of mass
`1/2`: `(exp(η₁/2) - exp(η₂/2))² / 2` for the predictors `η₁`, `η₂` at the atoms. -/
theorem aggBias_exp_twoAtomLaw (M : MultilevelModel J K p) (α : ℝ) (k : K)
    (x₁ x₂ : Fin p → ℝ) :
    M.aggBias Real.exp α (twoAtomLaw x₁ x₂ (1 / 2)) k =
      (Real.exp (M.eta α k x₁ / 2) - Real.exp (M.eta α k x₂ / 2)) ^ 2 / 2 := by
  have ht0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have ht1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hmean : covMean (twoAtomLaw x₁ x₂ (1 / 2)) =
      fun j => (1 - 1 / 2) * x₁ j + 1 / 2 * x₂ j :=
    funext fun j => integral_twoAtomLaw ht0 ht1 (fun x => x j)
  have hη : M.eta α k (fun j => (1 - 1 / 2) * x₁ j + 1 / 2 * x₂ j) =
      M.eta α k x₁ / 2 + M.eta α k x₂ / 2 := by
    simp only [MultilevelModel.eta_eq_affine, dotProduct, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    ring
  rw [MultilevelModel.aggBias, MultilevelModel.armMean, integral_twoAtomLaw ht0 ht1, hmean, hη]
  simp only [MultilevelModel.surface]
  have e1 : Real.exp (M.eta α k x₁) = Real.exp (M.eta α k x₁ / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have e2 : Real.exp (M.eta α k x₂) = Real.exp (M.eta α k x₂ / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [e1, e2, Real.exp_add]
  ring

omit [Fintype Comp] in
/-- **The aggregation bias of the exponential inverse link is positive** when the predictors at
the two atoms differ. -/
theorem aggBias_exp_twoAtomLaw_pos (M : MultilevelModel J K p) (α : ℝ) (k : K)
    {x₁ x₂ : Fin p → ℝ} (h : M.eta α k x₁ ≠ M.eta α k x₂) :
    0 < M.aggBias Real.exp α (twoAtomLaw x₁ x₂ (1 / 2)) k := by
  rw [aggBias_exp_twoAtomLaw]
  have hne : Real.exp (M.eta α k x₁ / 2) - Real.exp (M.eta α k x₂ / 2) ≠ 0 := by
    intro h0
    apply h
    have := Real.exp_injective (sub_eq_zero.1 h0)
    linarith
  positivity

end NetworkMetaAnalysis

end CausalInference
