/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.JamesStein
public import CausalInference.MetaAnalysis.HierarchicalEmpiricalBayes
public import CausalInference.MetaAnalysis.RandomEffects
public import CausalInference.Estimation.ChiSquared

/-!
# The James-Stein factor as an empirical Bayes estimate

In the Gaussian random effects model `Yᵢ = θ + bᵢ + εᵢ` with `bᵢ ~ N(0, τ²)`, `εᵢ ~ N(0, σ²)`,
all independent, and a common known within study variance `σ²`, the Bayes estimate of the study
effect `θ + bᵢ` is the shrinkage estimate `θ + (1 - B)(Yᵢ - θ)` with the shrinkage factor
`B = σ²/(σ² + τ²)` (`shrinkageFactor`). Marginally the centered estimates `Yᵢ - θ` are
independent `N(0, σ² + τ²)`, so `‖Y - θ‖²/(σ² + τ²)` has the chi-square law with `k` degrees of
freedom (`IsGaussianRandomEffectsModel.hasLaw_sumSq_div_chiSquared`). Since
`E[1/χ²ₖ] = 1/(k - 2)` for `k ≥ 3` (`integral_inv_chiSquared`), the James-Stein factor
`(k - 2) σ²/‖Y - θ‖²` is an unbiased estimate of `B`
(`IsGaussianRandomEffectsModel.integral_jamesSteinFactor`), and the James-Stein estimator
centered at `θ` is the shrinkage estimate with `B` replaced by this estimate
(`jamesStein_eq_shrinkageEstimate`). This is the empirical Bayes reading of the James-Stein
estimator of Efron and Morris (1973).

## Main results

* `chiSquared_eq_map_sumSq`, `integral_inv_chiSquared`,
  `IsGaussianRandomEffectsModel.hasLaw_sub_sphericalNormal`,
  `IsGaussianRandomEffectsModel.hasLaw_sumSq_div_chiSquared`,
  `IsGaussianRandomEffectsModel.integral_jamesSteinFactor`, `jamesStein_eq_shrinkageEstimate`.

## References

* B. Efron and C. Morris, *Stein's estimation rule and its competitors: an empirical Bayes
  approach*, Journal of the American Statistical Association 68 (1973).
-/

@[expose] public section

namespace CausalInference

namespace MetaAnalysis

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **The chi-square law as the law of a sum of squares**: `χ²ₖ` is the image of
`⊗ᵢ N(0, 1)` on `ℝᵏ` under `y ↦ ∑ᵢ yᵢ²`. -/
theorem chiSquared_eq_map_sumSq (k : ℕ) :
    chiSquared k = (sphericalNormal (0 : Fin k → ℝ) 1).map sumSq := by
  rw [chiSquared, multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  · funext y
    simp [sumSq, EuclideanSpace.real_norm_sq_eq]
  · simp only [sphericalNormal, Pi.zero_apply, Real.toNNReal_one]

/-- **The inverse moment of the chi-square law**: `E[1/χ²ₖ] = 1/(k - 2)` for `k ≥ 3`. Proof:
`integral_inv_sumSq_zero` with `σ² = 1`, which is Stein's lemma for `y ↦ y/‖y‖²`. -/
theorem integral_inv_chiSquared {k : ℕ} (hk : 3 ≤ k) :
    ∫ x, 1 / x ∂chiSquared k = 1 / ((k : ℝ) - 2) := by
  rw [chiSquared_eq_map_sumSq, integral_map measurable_sumSq.aemeasurable
    (by fun_prop : Measurable fun x : ℝ ↦ 1 / x).aestronglyMeasurable,
    integral_inv_sumSq_zero hk one_pos, mul_one]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {k : ℕ}
  {b ε : Fin k → Ω → ℝ} {τ2 σ2 : ℝ}

/-- **The centered estimates of the random effects model**: in the Gaussian random effects
model with a common within study variance `σ²`, the vector `Y - θ = b + ε` has the law
`⊗ᵢ N(0, σ² + τ²)`. -/
theorem IsGaussianRandomEffectsModel.hasLaw_sub_sphericalNormal
    (h : IsGaussianRandomEffectsModel P b ε τ2 fun _ ↦ σ2) (θ : ℝ) :
    HasLaw (fun ω i ↦ θ + b i ω + ε i ω - θ) (sphericalNormal 0 (σ2 + τ2)) P := by
  have h0 := h.hasLaw_pi 0
  have e : (fun ω i ↦ θ + b i ω + ε i ω - θ) = fun ω i ↦ 0 + b i ω + ε i ω := by
    funext ω i
    ring
  rw [e]
  exact h0

/-- **The marginal law of the sum of squares is a scaled chi-square law**: in the Gaussian
random effects model with a common within study variance `σ² > 0`,
`‖Y - θ‖²/(σ² + τ²) ~ χ²ₖ`. -/
theorem IsGaussianRandomEffectsModel.hasLaw_sumSq_div_chiSquared
    (h : IsGaussianRandomEffectsModel P b ε τ2 fun _ ↦ σ2) (hσ : 0 < σ2) (θ : ℝ) :
    HasLaw (fun ω ↦ sumSq (fun i ↦ θ + b i ω + ε i ω - θ) / (σ2 + τ2)) (chiSquared k) P := by
  have hs : 0 < σ2 + τ2 := add_pos_of_pos_of_nonneg hσ h.tau_nonneg
  set c := (√(σ2 + τ2))⁻¹ with hc
  have hc2 : c ^ 2 = 1 / (σ2 + τ2) := by
    rw [hc, inv_pow, Real.sq_sqrt hs.le, one_div]
  have hscale : HasLaw (fun y : Fin k → ℝ ↦ fun i ↦ c * y i) (sphericalNormal 0 1)
      (sphericalNormal 0 (σ2 + τ2)) := by
    refine ⟨(measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i).const_mul c).aemeasurable, ?_⟩
    rw [sphericalNormal, Measure.pi_map_pi (fun _ ↦ (measurable_const_mul c).aemeasurable)]
    simp only [sphericalNormal]
    congr 1
    funext i
    rw [gaussianReal_map_const_mul, Pi.zero_apply, mul_zero, Real.toNNReal_one]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hs.le, NNReal.coe_one, hc2]
    field_simp
  have hsum : HasLaw sumSq (chiSquared k) (sphericalNormal (0 : Fin k → ℝ) 1) := by
    rw [chiSquared_eq_map_sumSq]
    exact hasLaw_map measurable_sumSq.aemeasurable
  have := hsum.comp (hscale.comp (h.hasLaw_sub_sphericalNormal θ))
  convert this using 1
  funext ω
  simp only [Function.comp_apply, sumSq, mul_pow, ← Finset.mul_sum, hc2]
  ring

/-- **The James-Stein factor is an unbiased estimate of the Bayes shrinkage factor.** In the
Gaussian random effects model with `k ≥ 3` studies and a common known within study variance
`σ² > 0`, `E[(k - 2) σ²/‖Y - θ‖²] = σ²/(σ² + τ²) = shrinkageFactor σ² τ²`. Proof:
`Y - θ ~ ⊗ᵢ N(0, σ² + τ²)` and `E[1/‖Y - θ‖²] = 1/((k - 2)(σ² + τ²))`. -/
theorem IsGaussianRandomEffectsModel.integral_jamesSteinFactor (hk : 3 ≤ k)
    (h : IsGaussianRandomEffectsModel P b ε τ2 fun _ ↦ σ2) (hσ : 0 < σ2) (θ : ℝ) :
    ∫ ω, ((k : ℝ) - 2) * σ2 / sumSq (fun i ↦ θ + b i ω + ε i ω - θ) ∂P =
      shrinkageFactor σ2 τ2 := by
  have hs : 0 < σ2 + τ2 := add_pos_of_pos_of_nonneg hσ h.tau_nonneg
  have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hlaw := h.hasLaw_sub_sphericalNormal θ
  have e := hlaw.integral_comp (f := fun y ↦ ((k : ℝ) - 2) * σ2 / sumSq y)
    (by fun_prop : Measurable fun y : Fin k → ℝ ↦ ((k : ℝ) - 2) * σ2 / sumSq y).aestronglyMeasurable
  simp only [Function.comp_def] at e
  rw [e]
  simp_rw [div_eq_mul_one_div (((k : ℝ) - 2) * σ2)]
  rw [integral_const_mul, integral_inv_sumSq_zero hk hs, shrinkageFactor]
  field_simp

/-- **The James-Stein estimator centered at `θ` is an empirical Bayes shrinkage estimate**: it
is the shrinkage estimate `B θ + (1 - B) Yᵢ` with the shrinkage factor `B` replaced by the
James-Stein factor `(k - 2) σ²/‖Y - θ‖²`. -/
theorem jamesStein_eq_shrinkageEstimate {k : ℕ} (σ2 θ : ℝ) (y : Fin k → ℝ) (i : Fin k) :
    θ + jamesStein σ2 (fun j ↦ y j - θ) i =
      ((k : ℝ) - 2) * σ2 / sumSq (fun j ↦ y j - θ) * θ +
        (1 - ((k : ℝ) - 2) * σ2 / sumSq (fun j ↦ y j - θ)) * y i := by
  simp only [jamesStein]
  ring

end MetaAnalysis

end CausalInference
