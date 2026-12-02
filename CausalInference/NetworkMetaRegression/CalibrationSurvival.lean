/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.UnanchoredSurvivalHazardLimit
public import CausalInference.NetworkMetaAnalysis.ProbitAggregation
public import CausalInference.BiasAnalysis.DistributionsExamples

/-!
# Hazards of two parametric survival models

The likelihood contribution of an event or censoring time is `S(t) λ(t)^y`, where the hazard is
`λ(t) = -(d/dt) log S(t)`. This file computes the hazard of two survival models used in
multilevel network meta-regression of survival outcomes.

**The spline model of the log cumulative hazard** (Royston and Parmar 2002). With a function `ζ`
of `log t` and a rate `θ`, the survival function is `S(t) = exp(-exp(ζ(log t)) θ)`
(`splineSurvival`). If `ζ` has derivative `d` at `log t`, the hazard at `t > 0` is
`θ d exp(ζ(log t)) / t` (`hasDerivAt_neg_log_splineSurvival`): the derivative of `ζ` is taken
with respect to `log t`, so the chain rule contributes the factor `1/t`. The expression
`d exp(ζ(log t)) θ` without this factor is not the hazard at any `t ≠ 1` where `d ≠ 0` and
`θ ≠ 0` (`splineHazard_ne_of_ne_one`). With `ζ = id` the model is exponential with rate `θ`,
whose hazard is the constant `θ`, while `d exp(ζ(log t)) θ = θ t`.

**The log-normal model** (an accelerated failure time model). With scale `θ > 0` and `σ > 0`,
`S(t) = 1 - Φ(z)` with `z = (log t - log θ) / σ` (`lognormalSurvival`). The hazard is
`φ(z) / (t σ (1 - Φ(z)))` (`hasDerivAt_neg_log_lognormalSurvival`), with `φ` the standard normal
density. The expression `φ(z) / (t σ Φ(z))` agrees with it only at `z = 0`, that is at the median
`t = θ` (`lognormalHazard_ne_of_ne_zero`).

## Main definitions

* `splineSurvival`, `lognormalSurvival`.

## Main results

* `hasDerivAt_neg_log_splineSurvival`, `splineHazard_ne_of_ne_one`.
* `hasDerivAt_cdf_stdNormal`, `hasDerivAt_neg_log_lognormalSurvival`,
  `lognormalHazard_ne_of_ne_zero`.

## References

* P. Royston and M. K. B. Parmar, *Flexible parametric proportional-hazards and
  proportional-odds models for censored survival data, with application to prognostic modelling
  and estimation of treatment effects*, Statistics in Medicine 21 (2002).
* D. Collett, *Modelling Survival Data in Medical Research*, second edition, Chapman and Hall
  (2003).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaRegression

open MeasureTheory ProbabilityTheory NetworkMetaAnalysis BiasAnalysis.Distributions

/-! ### The spline model of the log cumulative hazard -/

/-- The survival function `S(t) = exp(-exp(ζ(log t)) θ)` of the spline model of the log
cumulative hazard. -/
noncomputable def splineSurvival (ζ : ℝ → ℝ) (θ t : ℝ) : ℝ :=
  Real.exp (-(Real.exp (ζ (Real.log t)) * θ))

/-- **The hazard of the spline model**: if `ζ` has derivative `d` at `log t` and `t > 0`, the
hazard `-(d/dt) log S(t)` is `θ d exp(ζ(log t)) / t`. -/
theorem hasDerivAt_neg_log_splineSurvival {ζ : ℝ → ℝ} {θ t d : ℝ} (ht : 0 < t)
    (hζ : HasDerivAt ζ d (Real.log t)) :
    HasDerivAt (fun s => -Real.log (splineSurvival ζ θ s))
      (θ * d * Real.exp (ζ (Real.log t)) / t) t := by
  have e : (fun s => -Real.log (splineSurvival ζ θ s)) =
      fun s => Real.exp (ζ (Real.log s)) * θ := by
    funext s
    simp [splineSurvival, Real.log_exp]
  rw [e]
  have h := ((hζ.comp t (Real.hasDerivAt_log ht.ne')).exp).mul_const θ
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  rw [div_eq_mul_inv]
  ring

/-- **Dropping the factor `1/t` gives a different value**: for `t > 0` with `t ≠ 1`, `d ≠ 0`
and `θ ≠ 0`, `θ d exp(ζ(log t)) / t ≠ d exp(ζ(log t)) θ`. -/
theorem splineHazard_ne_of_ne_one {ζ : ℝ → ℝ} {θ t d : ℝ} (ht : 0 < t) (ht1 : t ≠ 1)
    (hd : d ≠ 0) (hθ : θ ≠ 0) :
    θ * d * Real.exp (ζ (Real.log t)) / t ≠ d * Real.exp (ζ (Real.log t)) * θ := by
  intro h
  have hc : θ * d * Real.exp (ζ (Real.log t)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hθ hd) (Real.exp_pos _).ne'
  rw [div_eq_iff ht.ne'] at h
  have h' : θ * d * Real.exp (ζ (Real.log t)) * (t - 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.1 h' with h0 | h0
  · exact hc h0
  · exact ht1 (by linarith)

/-! ### The log-normal model -/

/-- **The standard normal distribution function has derivative `φ`** at every point. -/
theorem hasDerivAt_cdf_stdNormal (z : ℝ) :
    HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 z) z := by
  have e : (volume.withDensity fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x)) =
      gaussianReal 0 1 := (gaussianReal_of_var_ne_zero 0 one_ne_zero).symm
  have : IsProbabilityMeasure
      (volume.withDensity fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
    rw [e]
    infer_instance
  have h := hasDerivAt_cdf_withDensity (measurable_gaussianPDFReal 0 1)
    (gaussianPDFReal_nonneg 0 1) (t := z)
    (by unfold gaussianPDFReal; fun_prop)
  rwa [e] at h

/-- The log-normal survival function `S(t) = 1 - Φ((log t - log θ) / σ)`. -/
noncomputable def lognormalSurvival (θ σ t : ℝ) : ℝ :=
  1 - cdf (gaussianReal 0 1) ((Real.log t - Real.log θ) / σ)

/-- **The hazard of the log-normal model**: at `t > 0`, with `σ ≠ 0` and
`z = (log t - log θ) / σ`, the hazard `-(d/dt) log S(t)` is `φ(z) / (t σ (1 - Φ(z)))`. -/
theorem hasDerivAt_neg_log_lognormalSurvival {θ σ t : ℝ} (ht : 0 < t) (hσ : σ ≠ 0) :
    HasDerivAt (fun s => -Real.log (lognormalSurvival θ σ s))
      (gaussianPDFReal 0 1 ((Real.log t - Real.log θ) / σ) /
        (t * σ * (1 - cdf (gaussianReal 0 1) ((Real.log t - Real.log θ) / σ)))) t := by
  set z := (Real.log t - Real.log θ) / σ
  have hu : HasDerivAt (fun s => (Real.log s - Real.log θ) / σ) (t⁻¹ / σ) t :=
    ((Real.hasDerivAt_log ht.ne').sub_const _).div_const σ
  have hΦ := (hasDerivAt_cdf_stdNormal z).comp t hu
  have hS : HasDerivAt (lognormalSurvival θ σ) (-(gaussianPDFReal 0 1 z * (t⁻¹ / σ))) t :=
    hΦ.const_sub 1
  have hpos : 0 < 1 - cdf (gaussianReal 0 1) z := by
    linarith [(cdf_gaussianReal_mem_Ioo z).2]
  have hS' : lognormalSurvival θ σ t = 1 - cdf (gaussianReal 0 1) z := rfl
  convert (hS.log (by rw [hS']; exact hpos.ne')).neg using 1
  rw [hS']
  field_simp

/-- **The hazard with `Φ(z)` in place of `1 - Φ(z)`**: for `t > 0` and `σ ≠ 0`, the value
`φ(z) / (t σ Φ(z))` differs from the hazard `φ(z) / (t σ (1 - Φ(z)))` whenever `z ≠ 0`. -/
theorem lognormalHazard_ne_of_ne_zero {t σ z : ℝ} (ht : 0 < t) (hσ : σ ≠ 0) (hz : z ≠ 0) :
    gaussianPDFReal 0 1 z / (t * σ * (1 - cdf (gaussianReal 0 1) z)) ≠
      gaussianPDFReal 0 1 z / (t * σ * cdf (gaussianReal 0 1) z) := by
  have hφ : 0 < gaussianPDFReal 0 1 z := gaussianPDFReal_pos 0 1 z one_ne_zero
  have hI := cdf_gaussianReal_mem_Ioo z
  intro h
  have h1 : t * σ * (1 - cdf (gaussianReal 0 1) z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero ht.ne' hσ) (by linarith [hI.2])
  have h2 : t * σ * cdf (gaussianReal 0 1) z ≠ 0 :=
    mul_ne_zero (mul_ne_zero ht.ne' hσ) hI.1.ne'
  rw [div_eq_div_iff h1 h2] at h
  have h3 : t * σ * cdf (gaussianReal 0 1) z = t * σ * (1 - cdf (gaussianReal 0 1) z) :=
    mul_left_cancel₀ hφ.ne' h
  have h4 : cdf (gaussianReal 0 1) z = cdf (gaussianReal 0 1) 0 := by
    rw [cdf_stdNormal_zero]
    have := mul_left_cancel₀ (mul_ne_zero ht.ne' hσ) h3
    linarith
  exact hz (strictMono_cdf_gaussianReal.injective h4)

end NetworkMetaRegression

end CausalInference
