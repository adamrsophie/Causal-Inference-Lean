/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Efficiency.WeightedEffectBound
public import CausalInference.PointTreatment.WeightedEstimandsTrimmingRule

/-!
# The efficiency bound of a fixed covariate subpopulation

An indicator tilt gives the average effect conditional on membership in a measurable covariate
set. Its efficiency bound reduces to the scaled trimming objective when the retained population
has a common constant arm variance and a constant conditional effect.

## Main results

* `tiltedAte_indicator_eq_cond` identifies the effect of an indicator tilt.
* `hasDerivAt_subpopulationRegressionFunctional` gives the indicator weighted gradient.
* `isLUB_submodelBounds_subpopulation` gives the bound as a restricted integral.
* `weightedEffectEfficiencyVariance_indicator_eq_trimmingObjective` gives the constant variance
  and constant conditional effect reduction.

## References

* K. Hirano, G. W. Imbens and G. Ridder (2003), *Efficient Estimation of Average Treatment
  Effects Using the Estimated Propensity Score*, Econometrica 71, 1161 to 1189.
* R. K. Crump, V. J. Hotz, G. W. Imbens and O. A. Mitnik (2009), *Dealing with limited overlap
  in estimation of average treatment effects*, Biometrika 96, 187 to 199.
-/

@[expose] public section

namespace CausalInference.Efficiency

open MeasureTheory ProbabilityTheory Set PointTreatment
open scoped ProbabilityTheory ENNReal

variable {Ω 𝒲 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒲]
  {μ : Measure Ω} {W : Ω → 𝒲} {A : Ω → Bool} {Y : Bool → Ω → ℝ}
  {e : 𝒲 → ℝ} {m v : Bool → 𝒲 → ℝ} {ε : ℝ} {G : Set 𝒲}

private theorem integral_indicator_cov (hW : Measurable W) (hG : MeasurableSet G) (f : Ω → ℝ) :
    (∫ ω, G.indicator (1 : 𝒲 → ℝ) (W ω) * f ω ∂μ) = ∫ ω in W ⁻¹' G, f ω ∂μ := by
  rw [← integral_indicator (hW hG)]
  congr 1
  funext ω
  by_cases hw : W ω ∈ G <;> simp [hw]

private theorem integral_indicator_cov_one (hW : Measurable W) (hG : MeasurableSet G) :
    (∫ ω, G.indicator (1 : 𝒲 → ℝ) (W ω) ∂μ) = μ.real (W ⁻¹' G) := by
  rw [← integral_indicator_one (hW hG)]
  rfl

omit [MeasurableSpace 𝒲] in
private theorem abs_indicator_cov_one_le (G : Set 𝒲) (w : 𝒲) :
    |G.indicator (1 : 𝒲 → ℝ) w| ≤ 1 := by
  by_cases hw : w ∈ G <;> simp [hw]

private theorem integrable_indicator_cov_mul (hW : Measurable W) (hG : MeasurableSet G)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    Integrable (fun ω => G.indicator (1 : 𝒲 → ℝ) (W ω) * f ω) μ :=
  hf.bdd_mul ((measurable_one.indicator hG).comp hW).aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using abs_indicator_cov_one_le G (W ω))

/-- The indicator tilted effect is the mean individual effect conditional on the covariate set. -/
theorem tiltedAte_indicator_eq_cond [IsFiniteMeasure μ] (hW : Measurable W) (hG : MeasurableSet G)
    (_hY : Integrable (indivEffect Y) μ) (hp : 0 < μ.real (W ⁻¹' G)) :
    tiltedAte μ W Y (G.indicator 1) = ∫ ω, indivEffect Y ω ∂μ[|W ⁻¹' G] := by
  rw [tiltedAte, integral_indicator_cov hW hG, integral_indicator_cov_one hW hG,
    Manski.setIntegral_eq_measureReal_mul_cond, mul_div_cancel_left₀ _ hp.ne']

/-- The fixed subpopulation gradient is the centered augmented contrast times the indicator,
divided by retained probability. -/
theorem hasDerivAt_subpopulationRegressionFunctional [IsProbabilityMeasure μ]
    (hW : Measurable W) (hA : Measurable A) (hY : ∀ a, Measurable (Y a))
    (hYi : ∀ a, Integrable (Y a) μ) (hps : IsPropensityScore μ A W e)
    (hreg : IsOutcomeRegression μ A W (obsOutcome A Y) m)
    (hmi : ∀ a, MeanIgnorable μ A W Y a) (hov : StrictOverlapAE e (μ.map W) ε)
    (hG : MeasurableSet G) (hp : 0 < μ.real (W ⁻¹' G))
    {s : 𝒲 × Bool × ℝ → ℝ} (hs : IsBoundedScore μ (obsData A Y W) s) :
    let τG := ∫ ω, indivEffect Y ω ∂μ[|W ⁻¹' G]
    HasDerivAt (fun t => weightedRegressionFunctional A Y W (G.indicator 1)
      (scoreTilt μ (fun ω => s (obsData A Y W ω)) t))
      (∫ ω, weightedEffectEIF e m (G.indicator 1) τG (μ.real (W ⁻¹' G))
        (obsData A Y W ω) * s (obsData A Y W ω) ∂μ) 0 := by
  have h := hasDerivAt_weightedRegressionFunctional hW hA hY hYi hps hreg hmi hov
    (measurable_one.indicator hG) (abs_indicator_cov_one_le G)
    (by rwa [integral_indicator_cov_one hW hG]) hs
  rw [integral_indicator_cov_one hW hG,
    tiltedAte_indicator_eq_cond hW hG (integrable_indivEffect (hYi true) (hYi false)) hp] at h
  exact h

private theorem weightedEffectEfficiencyVariance_indicator (hW : Measurable W)
    (hG : MeasurableSet G) (hY : Integrable (indivEffect Y) μ) [IsFiniteMeasure μ]
    (hp : 0 < μ.real (W ⁻¹' G)) :
    let τG := ∫ ω, indivEffect Y ω ∂μ[|W ⁻¹' G]
    weightedEffectEfficiencyVariance μ W Y e v (G.indicator 1) =
      (∫ ω in W ⁻¹' G, v true (W ω) / e (W ω) + v false (W ω) / (1 - e (W ω)) +
        (cate μ W Y ω - τG) ^ 2 ∂μ) / μ.real (W ⁻¹' G) ^ 2 := by
  dsimp only
  rw [weightedEffectEfficiencyVariance, integral_indicator_cov_one hW hG,
    tiltedAte_indicator_eq_cond hW hG hY hp, ← integral_indicator (hW hG)]
  congr 1
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hw : W ω ∈ G <;> simp [hw]

/-- The efficiency bound for a fixed covariate set is the integral over the set of conditional
residual variance and effect heterogeneity, divided by squared retained probability. -/
theorem isLUB_submodelBounds_subpopulation [IsProbabilityMeasure μ]
    (hW : Measurable W) (hA : Measurable A) (hY : ∀ a, Measurable (Y a))
    (hY2 : ∀ a, MemLp (Y a) 2 μ) (hps : IsPropensityScore μ A W e)
    (hreg : IsOutcomeRegression μ A W (obsOutcome A Y) m)
    (hv : IsOutcomeRegression μ A W (fun ω => (obsOutcome A Y ω - m (A ω) (W ω)) ^ 2) v)
    (hmi : ∀ a, MeanIgnorable μ A W Y a) (hov : StrictOverlapAE e (μ.map W) ε)
    (hG : MeasurableSet G) (hp : 0 < μ.real (W ⁻¹' G)) :
    let τG := ∫ ω, indivEffect Y ω ∂μ[|W ⁻¹' G]
    IsLUB (weightedEffectSubmodelBounds μ A Y W (G.indicator 1))
      ((∫ ω in W ⁻¹' G, v true (W ω) / e (W ω) + v false (W ω) / (1 - e (W ω)) +
        (cate μ W Y ω - τG) ^ 2 ∂μ) / μ.real (W ⁻¹' G) ^ 2) := by
  have h := isLUB_submodelBounds_weightedEffect hW hA hY hY2 hps hreg hv hmi hov
    (measurable_one.indicator hG) (abs_indicator_cov_one_le G)
    (by rwa [integral_indicator_cov_one hW hG])
  rw [weightedEffectEfficiencyVariance_indicator hW hG
    (integrable_indivEffect ((hY2 true).integrable one_le_two)
      ((hY2 false).integrable one_le_two)) hp] at h
  exact h

/-- If both arm variances and the conditional effect are constant on the subpopulation, the
bound is the common arm variance times the trimming objective for the covariate law. -/
theorem weightedEffectEfficiencyVariance_indicator_eq_trimmingObjective [IsProbabilityMeasure μ]
    (hW : Measurable W) (he : Measurable e) (hov : StrictOverlapAE e (μ.map W) ε)
    (hG : MeasurableSet G) (hp : 0 < μ.real (W ⁻¹' G)) (hY : Integrable (indivEffect Y) μ)
    {σ2 τ : ℝ} (hσ : 0 ≤ σ2)
    (hv : ∀ a, ∀ᵐ ω ∂μ.restrict (W ⁻¹' G), v a (W ω) = σ2)
    (hτ : cate μ W Y =ᵐ[μ.restrict (W ⁻¹' G)] fun _ => τ) :
    ENNReal.ofReal (weightedEffectEfficiencyVariance μ W Y e v (G.indicator 1)) =
      ENNReal.ofReal σ2 * trimmingObjective (μ.map W) e G := by
  let ν := μ.map W
  let S := W ⁻¹' G
  have hν : ν.real G = μ.real S := by rw [measureReal_def, Measure.map_apply hW hG]; rfl
  have hτG : (∫ ω, indivEffect Y ω ∂μ[|S]) = τ := by
    rw [← tiltedAte_indicator_eq_cond hW hG hY hp,
      tiltedAte_eq_integral_cate hW (measurable_one.indicator hG) hY
        (integrable_indicator_cov_mul hW hG hY) (by rwa [integral_indicator_cov_one hW hG]),
      integral_indicator_cov hW hG, integral_indicator_cov_one hW hG, integral_congr_ae hτ,
      integral_const, smul_eq_mul]
    simpa only [measureReal_def, Measure.restrict_apply_univ] using
      mul_div_cancel_left₀ τ hp.ne'
  have hc : Measurable (trimmingCost e) := measurable_const.div (he.mul (measurable_const.sub he))
  have he' : ∀ᵐ w ∂ν, 0 < e w ∧ 0 < 1 - e w := by
    filter_upwards [hov.2] with w hw
    exact ⟨hov.1.trans_le hw.1, by linarith [hov.1, hw.2]⟩
  have hn : ∀ᵐ w ∂ν, 0 ≤ trimmingCost e w := he'.mono fun w hw =>
    one_div_nonneg.mpr (mul_pos hw.1 hw.2).le
  have hi : Integrable (trimmingCost e) ν := by
    refine (integrable_const (1 / ε ^ 2)).mono' hc.aestronglyMeasurable ?_
    filter_upwards [hov.2, hn] with w hw hn'
    rw [Real.norm_of_nonneg hn']
    apply one_div_le_one_div_of_le (sq_pos_of_pos hov.1)
    rw [pow_two]
    exact mul_le_mul hw.1 (by linarith [hw.2]) hov.1.le (hov.1.trans_le hw.1).le
  have htrim : trimmingObjective ν e G =
      ENNReal.ofReal ((∫ w in G, trimmingCost e w ∂ν) / ν.real G ^ 2) := by
    have hp' : 0 < ν.real G := hν.symm ▸ hp
    rw [trimmingObjective, ENNReal.ofReal_div_of_pos (sq_pos_of_pos hp'),
      ENNReal.ofReal_pow hp'.le, ofReal_integral_eq_lintegral_ofReal hi.integrableOn
        (ae_mono Measure.restrict_le_self hn)]
    simp [measureReal_def]
  have hsum : (∫ ω in S, v true (W ω) / e (W ω) + v false (W ω) / (1 - e (W ω)) +
      (cate μ W Y ω - τ) ^ 2 ∂μ) = σ2 * ∫ w in G, trimmingCost e w ∂ν := by
    rw [setIntegral_map hG hc.aestronglyMeasurable hW.aemeasurable, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hv true, hv false, hτ,
      ae_mono Measure.restrict_le_self (hov.ae_comp hW.aemeasurable)] with ω h₁ h₀ ht ho
    have h₁' : e (W ω) ≠ 0 := (hov.1.trans_le ho.1).ne'
    have h₀' : 1 - e (W ω) ≠ 0 := (show 0 < 1 - e (W ω) by linarith [hov.1, ho.2]).ne'
    rw [h₁, h₀, ht, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
    simp only [trimmingCost, overlapTilt]
    field_simp
    ring
  rw [weightedEffectEfficiencyVariance_indicator hW hG hY hp, hτG, hsum, ← hν,
    mul_div_assoc, ENNReal.ofReal_mul hσ, ← htrim]

end CausalInference.Efficiency
