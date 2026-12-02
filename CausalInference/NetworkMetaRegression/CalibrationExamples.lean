/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.CalibrationCorrelation
public import CausalInference.NetworkMetaRegression.CalibrationSurvival
public import CausalInference.NetworkMetaRegression.Examples
public import CausalInference.NetworkMetaAnalysis.Deviance

/-!
# Instances for the log link, pooled populations, survival hazards and saturated fits

* **Log link with a Gaussian covariate** (`logGaussian_instance`): in the triangle model with
  prognostic effect `1`, interaction `1` for treatment `a` and the reference `c`, under the
  standard normal covariate, the conditional log rate ratio of `a` against `c` at the covariate
  mean is `0`, the marginal one is `3/2`, and the bound of
  `MultilevelModel.abs_linkMarginal_sub_linkConditional_log_gaussian_le` is `1 · 1 + 1/2 = 3/2`.
* **Pooling** (`logitTriangle_linkConditional_mixture`): the conditional log odds ratio of the
  half mixture of the point masses at `0` and `1` is the half mixture of `log 2` and `log 2`.
* **The spline model with `ζ = id`** (`splineSurvival_id_instance`): the survival function is
  `exp(-θ t)`; at `t = 2` with `θ = 1` the hazard is `1` and the expression without the factor
  `1/t` is `2`.
* **The log-normal model** (`lognormalSurvival_instance`): with `θ = σ = 1`, at `t = e` the hazard
  is `φ(1) / (e (1 - Φ(1)))`, and `φ(1) / (e Φ(1))` is a different number.
* **The log-normal law** (`not_integrable_exp_lognormal`): `E[exp(e^Z)]` is infinite.
* **Saturated fits of a two parameter binomial** (`binomialLogLik_saturated_not_unique`): one
  event, fitted as `1` event out of `1` or as `1` event out of `2` with probability `1/2`. Both
  fit the count exactly, and the saturated log likelihoods are `0` and `-2 log 2`.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaRegression

open MeasureTheory ProbabilityTheory EffectMeasure IndirectComparison NetworkMetaAnalysis
  MultilevelModel Matrix
open BiasAnalysis.MeasurementError (covMatrix)

/-! ### The log link with a Gaussian covariate -/

/-- **The log link gap with a standard normal covariate.** In `triangleModel 0 0 1 0 0 1 0`
(prognostic effect `1`, interaction `1` for `a = 0`, reference `c = 2`) under `stdGaussianLaw`:
the conditional log rate ratio of `a` against `c` is `0`, the marginal one is `3/2`, the cross
term `β₁ᵀΣβ₂,a` is `1`, and the bound `√(β₁ᵀΣβ₁) √(β₂,aᵀΣβ₂,a) + ½ β₂,aᵀΣβ₂,a` is `3/2`. -/
theorem logGaussian_instance :
    let M := triangleModel 0 0 1 0 0 1 0
    linkConditional Real.log stdGaussianLaw (M.surface Real.exp 0 2) (M.surface Real.exp 0 0) =
        0 ∧
      linkMarginal Real.log stdGaussianLaw (M.surface Real.exp 0 2) (M.surface Real.exp 0 0) =
        3 / 2 ∧
      M.β₁ ⬝ᵥ covMatrix stdGaussianLaw (fun i x => x i) *ᵥ M.β₂ 0 = 1 ∧
      Real.sqrt (slopeVar stdGaussianLaw M.β₁) * Real.sqrt (slopeVar stdGaussianLaw (M.β₂ 0)) +
        slopeVar stdGaussianLaw (M.β₂ 0) / 2 = 3 / 2 := by
  intro M
  have hc : M.β₂ 2 = 0 := rfl
  have hv1 : slopeVar stdGaussianLaw M.β₁ = 1 := by
    rw [slopeVar_stdGaussianLaw]; simp [M, triangleModel]
  have hv2 : slopeVar stdGaussianLaw (M.β₂ 0) = 1 := by
    rw [slopeVar_stdGaussianLaw]; simp [M, triangleModel]
  have hcond : linkConditional Real.log stdGaussianLaw (M.surface Real.exp 0 2)
      (M.surface Real.exp 0 0) = 0 := by
    rw [linkConditional_surface Real.log_exp M 0
      (fun i => (memLp_coord_of_isGaussian stdGaussianLaw i).integrable one_le_two),
      covMean_stdGaussianLaw]
    simp [M, triangleModel]
  have hgap := linkMarginal_sub_linkConditional_log_gaussian_anchored M 0 stdGaussianLaw hc 0
  have hmarg : linkMarginal Real.log stdGaussianLaw (M.surface Real.exp 0 2)
      (M.surface Real.exp 0 0) = 3 / 2 := by
    rw [linkMarginal_log_gaussian, covMean_stdGaussianLaw, slopeVar_stdGaussianLaw,
      slopeVar_stdGaussianLaw]
    simp [M, triangleModel]
    norm_num
  refine ⟨hcond, hmarg, ?_, ?_⟩
  · rw [hcond, hmarg, hv2] at hgap
    linarith
  · rw [hv1, hv2]
    norm_num

/-! ### Pooling -/

/-- **The conditional effect of the pooled population**: in `logitTriangle`, the conditional log
odds ratio under the half mixture of the point masses at `0` and `1` is the half mixture of the
two conditional log odds ratios, `log 2`. -/
theorem logitTriangle_linkConditional_mixture (α : ℝ) :
    linkConditional logit
        (mixtureLaw (Measure.dirac fun _ : Fin 1 => (0 : ℝ)) (Measure.dirac fun _ => 1) (1 / 2))
        (logitTriangle.surface Real.sigmoid α 0) (logitTriangle.surface Real.sigmoid α 1) =
      (1 - 1 / 2) * Real.log 2 + 1 / 2 * Real.log 2 := by
  have hd : ∀ x : ℝ, linkConditional logit (Measure.dirac fun _ : Fin 1 => x)
      (logitTriangle.surface Real.sigmoid α 0) (logitTriangle.surface Real.sigmoid α 1) =
      Real.log 2 := fun x => by
    simpa [linkConditional, integral_dirac] using
      (logitTriangle_linkConditional α).1 fun _ => x
  rw [linkConditional_mixture (by norm_num) (by norm_num) (integrable_dirac (by simp))
    (integrable_dirac (by simp)), hd, hd]

/-! ### Survival hazards -/

/-- **The spline model with `ζ = id` is exponential**: `S(t) = exp(-θ t)` for `t > 0`; with
`θ = 1`, at `t = 2` the hazard is `1`, while `d exp(ζ(log t)) θ = 2`. -/
theorem splineSurvival_id_instance :
    (∀ θ t : ℝ, 0 < t → splineSurvival id θ t = Real.exp (-(t * θ))) ∧
      HasDerivAt (fun s => -Real.log (splineSurvival id 1 s)) 1 2 ∧
      1 * Real.exp (id (Real.log 2)) * 1 = 2 := by
  refine ⟨fun θ t ht => by simp [splineSurvival, Real.exp_log ht], ?_, ?_⟩
  · have h := hasDerivAt_neg_log_splineSurvival (ζ := id) (θ := 1) (t := 2) two_pos
      (hasDerivAt_id _)
    convert h using 1
    simp [Real.exp_log two_pos]
  · simp [Real.exp_log two_pos]

/-- **The log-normal hazard at `t = e`** with `θ = σ = 1` (so `z = 1`): the hazard is
`φ(1) / (e (1 - Φ(1)))`, and it differs from `φ(1) / (e Φ(1))`. -/
theorem lognormalSurvival_instance :
    HasDerivAt (fun s => -Real.log (lognormalSurvival 1 1 s))
        (gaussianPDFReal 0 1 1 / (Real.exp 1 * 1 * (1 - cdf (gaussianReal 0 1) 1)))
        (Real.exp 1) ∧
      gaussianPDFReal 0 1 1 / (Real.exp 1 * 1 * (1 - cdf (gaussianReal 0 1) 1)) ≠
        gaussianPDFReal 0 1 1 / (Real.exp 1 * 1 * cdf (gaussianReal 0 1) 1) := by
  have h := hasDerivAt_neg_log_lognormalSurvival (θ := 1) (σ := 1) (Real.exp_pos 1) one_ne_zero
  simp only [Real.log_exp, Real.log_one, sub_zero, div_one] at h
  exact ⟨h, lognormalHazard_ne_of_ne_zero (Real.exp_pos 1) one_ne_zero one_ne_zero⟩

/-! ### The log-normal law -/

/-- **`E[exp(e^Z)]` is infinite** for `Z ∼ N(0, 1)`: the case `s = 1` of
`not_integrable_exp_mul_lognormal`. -/
theorem not_integrable_exp_lognormal :
    ¬ Integrable (fun w => Real.exp w) ((gaussianReal 0 1).map Real.exp) := by
  simpa using not_integrable_exp_mul_lognormal one_pos

/-! ### Saturated fits of a two parameter binomial -/

/-- **The saturated fit of a two parameter binomial is not unique.** One event fitted exactly as
`1` out of `1` (probability `1`) or as `1` out of `2` (probability `1/2`): both fitted counts are
`1`, and the saturated log likelihoods are `0` and `-2 log 2`, which differ. -/
theorem binomialLogLik_saturated_not_unique :
    (1 : ℝ) * 1 = 1 ∧ (2 : ℝ) * (1 / 2) = 1 ∧ binomialLogLik 1 1 1 = 0 ∧
      binomialLogLik 2 1 (1 / 2) = -(2 * Real.log 2) ∧
      binomialLogLik 1 1 1 ≠ binomialLogLik 2 1 (1 / 2) := by
  have h1 : binomialLogLik 1 1 1 = 0 := by simp [binomialLogLik]
  have h2 : binomialLogLik 2 1 (1 / 2) = -(2 * Real.log 2) := by
    simp only [binomialLogLik]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]
    ring
  refine ⟨by norm_num, by norm_num, h1, h2, ?_⟩
  rw [h1, h2]
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  linarith

end NetworkMetaRegression

end CausalInference
