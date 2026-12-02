/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.UnanchoredMarginalEffect

/-!
# The causal marginal effect on the link scale

The consistency theorems on the link scale
(`tendstoInMeasure_unanchored_linkScale_of_lipschitzWith`,
`tendstoInMeasure_unanchored_linkScale_exp`) have the standardized comparison
`g(∫ m_B dQ) - g(∫ m_A dQ)` as their limit. In an unanchored setting whose model surfaces satisfy
the assumptions of the unanchored identification theorem, this limit is the causal marginal
effect `g(E Y(b)) - g(E Y(a))` of the target population
(`tendstoInMeasure_unanchored_marginalEffect` gives the same identity for a scale `g` continuous
at the standardized means). On the link scale
the continuity of `g` is a consequence of the model, so the hypotheses are on the inverse link,
the covariate laws and the setting only:

* for a Lipschitz, strictly increasing `g⁻¹` with left inverse `g` and covariates integrable under
  the aggregate law `F_B` and in the target
  (`tendstoInMeasure_unanchored_marginalEffect_linkScale_of_lipschitzWith`);
* for the log link, `g⁻¹ = exp`, `g = log`, with every exponential moment finite under `F_B` and
  in the target (`tendstoInMeasure_unanchored_marginalEffect_linkScale_exp`).

The target covariate law is a probability law because the target law is one and the target
covariate is measurable (`isProbabilityMeasure_target_covLaw`).

## Main results

* `isProbabilityMeasure_target_covLaw`.
* `tendstoInMeasure_unanchored_marginalEffect_linkScale_of_lipschitzWith`,
  `tendstoInMeasure_unanchored_marginalEffect_linkScale_exp`.

## References

* D. M. Phillippo, S. Dias, A. E. Ades, M. Belger, A. Brnabic, A. Schacht, D. Saure, Z. Kadziola
  and N. J. Welton, *Multilevel network meta-regression for population-adjusted treatment
  comparisons*, Journal of the Royal Statistical Society Series A 183 (2020).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaRegression

open MeasureTheory Filter Topology EffectMeasure

variable {p : ℕ} {ginv g : ℝ → ℝ} {Ω Ω₁ Ω₂ Ω₃ J K : Type*} [MeasurableSpace Ω]
  [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃] {P : Measure Ω}
  {S : IndirectComparison.UnanchoredSetting Ω₁ Ω₂ Ω₃ (Fin p → ℝ) K} {D : Set ℝ}
  {M : MultilevelModel J K p} {jA jB : J}

/-- The target covariate law of an unanchored setting with a probability law and a measurable
target covariate is a probability law. -/
theorem isProbabilityMeasure_target_covLaw [IsProbabilityMeasure S.target.μ]
    (hX : Measurable S.target.X) : IsProbabilityMeasure S.target.covLaw :=
  (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance

/-- **The causal marginal effect on the link scale, Lipschitz inverse link.** In an unanchored
setting with finite source laws and a probability target law, let `g⁻¹` be `L`-Lipschitz and
strictly increasing with left inverse `g`, let the covariates be integrable under the aggregate
law `F_B` (a probability law) and under the target covariate law, let the surfaces of `a` at
`μ_{j_A}` and of `b` at `μ_{j_B}` satisfy the assumptions of the unanchored identification
theorem, and let `a`, `b` share their effect modifiers. If `α̂`, `β̂`, `θ̂` converge in
probability to the cell intercept and cell slope of `a` and the aggregate mean of `b`, then
`g(∫ g⁻¹(c(β̂, θ̂) + xᵀβ̂) dQ) - g(∫ g⁻¹(α̂ + xᵀβ̂) dQ)` converges in probability to the target
marginal effect `g(E Y(b)) - g(E Y(a))`. -/
theorem tendstoInMeasure_unanchored_marginalEffect_linkScale_of_lipschitzWith
    [IsFiniteMeasure S.sourceA.μ] [IsFiniteMeasure S.sourceB.μ] [IsProbabilityMeasure S.target.μ]
    {FB : Measure (Fin p → ℝ)} [IsProbabilityMeasure FB] {L : NNReal} (hmono : StrictMono ginv)
    (hL : LipschitzWith L ginv) (hg : ∀ t, g (ginv t) = t)
    (hFB : ∀ i, Integrable (fun x : Fin p → ℝ => x i) FB)
    (hQ : ∀ i, Integrable (fun x : Fin p → ℝ => x i) S.target.covLaw)
    (hS : S.IdentificationAssumptions D (M.surface ginv (M.μ jA) S.a)
      (M.surface ginv (M.μ jB) S.b))
    (hM : M.SharedEffectModifiers {S.a, S.b})
    {αhat θhat : ℕ → Ω → ℝ} {βhat : ℕ → Ω → Fin p → ℝ}
    (hα : TendstoInMeasure P αhat atTop (fun _ => M.cellIntercept jA S.a))
    (hβ : TendstoInMeasure P βhat atTop (fun _ => M.cellSlope S.a))
    (hθ : TendstoInMeasure P θhat atTop (fun _ => M.armMean ginv (M.μ jB) FB S.b)) :
    TendstoInMeasure P
      (fun n ω => g (shiftMean S.target.covLaw ginv (fun x => x ⬝ᵥ βhat n ω)
          (calibratedShift FB ginv (βhat n ω) (θhat n ω))) -
        g (shiftMean S.target.covLaw ginv (fun x => x ⬝ᵥ βhat n ω) (αhat n ω))) atTop
      (fun _ => S.target.marginalEffect g S.a S.b) := by
  have := isProbabilityMeasure_target_covLaw hS.measurable_target
  have hEQ := localEnvelope_of_lipschitzWith hL hQ
  exact tendstoInMeasure_unanchored_marginalEffect hmono hL.continuous
    (localEnvelope_of_lipschitzWith hL hFB) hEQ hS hM
    (continuousAt_link_integral_surface hmono hL.continuous hg hEQ M jA S.a)
    (continuousAt_link_integral_surface hmono hL.continuous hg hEQ M jB S.b) hα hβ hθ

/-- **The causal marginal effect on the log scale.** In an unanchored setting with finite source
laws and a probability target law, with the log link (`g⁻¹ = exp`, `g = log`), every exponential
moment `∫ exp(xᵀβ) dF_B` and `∫ exp(xᵀβ) dQ` finite under the aggregate law `F_B` (a probability
law) and the target covariate law `Q`, the surfaces of `a` at `μ_{j_A}` and of `b` at `μ_{j_B}`
satisfying the assumptions of the unanchored identification theorem, and `a`, `b` sharing their
effect modifiers: if `α̂`, `β̂`, `θ̂` converge in probability to the cell intercept and cell
slope of `a` and the aggregate mean of `b`, then
`log(∫ exp(c(β̂, θ̂) + xᵀβ̂) dQ) - log(∫ exp(α̂ + xᵀβ̂) dQ)` converges in probability to the
target marginal log ratio `log E Y(b) - log E Y(a)`. -/
theorem tendstoInMeasure_unanchored_marginalEffect_linkScale_exp
    [IsFiniteMeasure S.sourceA.μ] [IsFiniteMeasure S.sourceB.μ] [IsProbabilityMeasure S.target.μ]
    {FB : Measure (Fin p → ℝ)} [IsProbabilityMeasure FB]
    (hFB : ∀ β : Fin p → ℝ, Integrable (fun x => Real.exp (x ⬝ᵥ β)) FB)
    (hQ : ∀ β : Fin p → ℝ, Integrable (fun x => Real.exp (x ⬝ᵥ β)) S.target.covLaw)
    (hS : S.IdentificationAssumptions D (M.surface Real.exp (M.μ jA) S.a)
      (M.surface Real.exp (M.μ jB) S.b))
    (hM : M.SharedEffectModifiers {S.a, S.b})
    {αhat θhat : ℕ → Ω → ℝ} {βhat : ℕ → Ω → Fin p → ℝ}
    (hα : TendstoInMeasure P αhat atTop (fun _ => M.cellIntercept jA S.a))
    (hβ : TendstoInMeasure P βhat atTop (fun _ => M.cellSlope S.a))
    (hθ : TendstoInMeasure P θhat atTop (fun _ => M.armMean Real.exp (M.μ jB) FB S.b)) :
    TendstoInMeasure P
      (fun n ω => Real.log (shiftMean S.target.covLaw Real.exp (fun x => x ⬝ᵥ βhat n ω)
          (calibratedShift FB Real.exp (βhat n ω) (θhat n ω))) -
        Real.log (shiftMean S.target.covLaw Real.exp (fun x => x ⬝ᵥ βhat n ω) (αhat n ω)))
      atTop (fun _ => S.target.marginalEffect Real.log S.a S.b) := by
  have := isProbabilityMeasure_target_covLaw hS.measurable_target
  have hEQ := localEnvelope_exp_iff.2 hQ
  exact tendstoInMeasure_unanchored_marginalEffect Real.exp_strictMono Real.continuous_exp
    (localEnvelope_exp_iff.2 hFB) hEQ hS hM
    (continuousAt_link_integral_surface Real.exp_strictMono Real.continuous_exp Real.log_exp hEQ
      M jA S.a)
    (continuousAt_link_integral_surface Real.exp_strictMono Real.continuous_exp Real.log_exp hEQ
      M jB S.b) hα hβ hθ

end NetworkMetaRegression

end CausalInference
