/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.OutcomeSwap

/-!
# Identification in the treated and control populations

An arm-specific regression identifies the counterfactual mean when the source arm
has positive probability on the target arm's covariate support.

## Main results

* `att_eq_sub_regression`, `atc_eq_sub_regression`: regression identification.
* `att_eq_sub_oddsWeight`, `atc_eq_sub_oddsWeight`: identification by propensity odds.

## References

* P. Ding (2024), *A First Course in Causal Inference*, Chapman and Hall/CRC.
-/

@[expose] public section

namespace CausalInference.PointTreatment

open MeasureTheory ProbabilityTheory MissingData

variable {Ω 𝒲 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒲] {μ : Measure Ω}
  {A : Ω → Bool} {W : Ω → 𝒲} {Y : Bool → Ω → ℝ} {e : 𝒲 → ℝ} {m : Bool → 𝒲 → ℝ}

private theorem arm_indicator_mul (a : Bool) (f : Ω → ℝ) :
    (fun ω => respInd (arm A a) ω * f ω) = (A ⁻¹' {a}).indicator f := by
  ext ω
  by_cases h : A ω = a <;> simp [respInd_arm_apply, h]

private theorem ae_armProb_pos_on_arm [IsFiniteMeasure μ] (hW : Measurable W)
    (hA : Measurable A) (hps : IsPropensityScore μ A W e) (a : Bool) :
    ∀ᵐ ω ∂μ, A ω = a → 0 < armProb e a (W ω) := by
  let bad := {ω | armProb e a (W ω) ≤ 0}
  have hb : MeasurableSet[MeasurableSpace.comap W inferInstance] bad :=
    measurableSet_le ((measurable_armProb hps.1 a).comp (comap_measurable W)) measurable_const
  let d := bad.indicator (fun _ => (1 : ℝ))
  have hd : StronglyMeasurable[MeasurableSpace.comap W inferInstance] d :=
    (measurable_const.indicator hb).stronglyMeasurable
  have hp : ∀ᵐ ω ∂μ, 0 ≤ armProb e a (W ω) := by
    filter_upwards [hps.ae_mem_Icc hW hA] with ω hω
    cases a
    · simpa [armProb] using sub_nonneg.mpr hω.2
    · exact hω.1
  have hz : (fun ω => armProb e a (W ω) * d ω) =ᵐ[μ] 0 := by
    filter_upwards [hp] with ω hω
    by_cases h : ω ∈ bad
    · have he : armProb e a (W ω) = 0 := le_antisymm h hω
      simp [he]
    · simp [d, h]
  have hi := integrable_respInd (μ := μ) (measurable_arm hA a)
  have hnon : 0 ≤ᵐ[μ] respInd (arm A a) :=
    Filter.Eventually.of_forall (respInd_nonneg (arm A a))
  have hc := hps.condExp_arm hW hA a
  have hid := integrable_mul_of_condExp_eq hW.comap_le hi hnon hd hc
    ((integrable_zero Ω ℝ μ).congr hz.symm)
  have he := (integral_mul_eq_of_condExp_eq hW.comap_le hi hd hid hc).2
  rw [integral_congr_ae hz] at he
  simp only [Pi.zero_apply, integral_zero] at he
  have hn : 0 ≤ᵐ[μ] fun ω => respInd (arm A a) ω * d ω :=
    Filter.Eventually.of_forall fun ω =>
      mul_nonneg (respInd_nonneg _ _) (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hid).1 he] with ω hω ha
  by_contra! h
  have hbad : ω ∈ bad := h
  simp [respInd_arm_apply, ha, d, hbad] at hω

private theorem condMeanArm_counterfactual_regression [IsFiniteMeasure μ] (hW : Measurable W)
    (hA : Measurable A) (hYi : ∀ a, Integrable (Y a) μ) (hps : IsPropensityScore μ A W e)
    (hreg : IsOutcomeRegression μ A W (obsOutcome A Y) m) (a b : Bool)
    (hmi : MeanIgnorable μ A W Y a)
    (hs : ∀ᵐ ω ∂μ, 0 < armProb e b (W ω) → 0 < armProb e a (W ω))
    (hprob : μ (A ⁻¹' {b}) ≠ 0) :
    condMeanArm μ A b (Y a) = condMeanArm μ A b (fun ω => m a (W ω)) := by
  let c := μ[Y a | MeasurableSpace.comap W inferInstance]
  have hb : MeasurableSet (A ⁻¹' {b}) := hA (measurableSet_singleton b)
  have hmatch : c =ᵐ[μ.restrict (A ⁻¹' {b})] (fun ω => m a (W ω)) := by
    change ∀ᵐ ω ∂μ.restrict (A ⁻¹' {b}), c ω = m a (W ω)
    rw [ae_restrict_iff' hb]
    filter_upwards [hreg.ae_eq_condExp_of_pos hW hA (integrable_obsOutcome hA hYi)
      a (hYi a) hps hmi, hs, ae_armProb_pos_on_arm hW hA hps b] with ω hm hs' hb' ha
    exact (hm (hs' (hb' ha))).symm
  have hi : Integrable (fun ω => Y a ω * respInd (arm A b) ω) μ := by
    simpa only [mul_comm (Y a _) _, arm_indicator_mul] using (hYi a).indicator hb
  have ht := (integral_mul_eq_of_condExp_eq (hW.prodMk hA).comap_le (hYi a)
    (measurable_respInd_arm_comap W A b).stronglyMeasurable hi hmi).2
  simp only [mul_comm _ (respInd (arm A b) _), arm_indicator_mul, integral_indicator hb] at ht
  rw [integral_congr_ae hmatch, setIntegral_eq_measureReal_mul_condMeanArm,
    setIntegral_eq_measureReal_mul_condMeanArm] at ht
  exact mul_left_cancel₀ ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 hprob) ht

/-- Regression identification of the ATT using positivity of controls on treated support. -/
theorem att_eq_sub_regression [IsFiniteMeasure μ] (hW : Measurable W) (hA : Measurable A)
    (hYi : ∀ a, Integrable (Y a) μ) (hreg : IsOutcomeRegression μ A W (obsOutcome A Y) m)
    (hps : IsPropensityScore μ A W e) (hmi : MeanIgnorable μ A W Y false)
    (hs : ∀ᵐ ω ∂μ, 0 < e (W ω) → 0 < 1 - e (W ω)) (ht : μ (A ⁻¹' {true}) ≠ 0) :
    att μ A Y = condMeanArm μ A true (obsOutcome A Y) -
      condMeanArm μ A true (fun ω => m false (W ω)) := by
  rw [att_eq_sub (hYi true) (hYi false), condMeanArm_obsOutcome hA true,
    condMeanArm_counterfactual_regression hW hA hYi hps hreg false true hmi hs ht]

/-- A weighted observed outcome in one arm integrates to its potential outcome regression
weighted by the same covariate multiplier and the arm probability. -/
theorem integral_weighted_observed_eq_propensity_mul [IsFiniteMeasure μ] (hW : Measurable W)
    (hA : Measurable A) (hps : IsPropensityScore μ A W e) (a : Bool)
    (hmi : MeanIgnorable μ A W Y a) (hYa : Integrable (Y a) μ)
    {k : 𝒲 → ℝ} (hk : Measurable k)
    (hi : Integrable (fun ω => respInd (arm A a) ω * k (W ω) * obsOutcome A Y ω) μ) :
    Integrable (fun ω => armProb e a (W ω) * (k (W ω) *
      μ[Y a | MeasurableSpace.comap W inferInstance] ω)) μ ∧
    (∫ ω, respInd (arm A a) ω * k (W ω) * obsOutcome A Y ω ∂μ) =
      ∫ ω, armProb e a (W ω) * (k (W ω) *
        μ[Y a | MeasurableSpace.comap W inferInstance] ω) ∂μ := by
  let r := respInd (arm A a)
  let c := μ[Y a | MeasurableSpace.comap W inferInstance]
  have he : (fun ω => r ω * k (W ω) * obsOutcome A Y ω) =
      fun ω => Y a ω * (r ω * k (W ω)) := by
    ext ω
    calc
      _ = r ω * obsOutcome A Y ω * k (W ω) := mul_right_comm ..
      _ = r ω * Y a ω * k (W ω) := by rw [respInd_arm_mul_obsOutcome A Y a ω]
      _ = _ := by ring
  rw [he] at hi ⊢
  have hkWA : StronglyMeasurable[MeasurableSpace.comap (fun ω => (W ω, A ω)) inferInstance]
      (fun ω => r ω * k (W ω)) :=
    ((measurable_respInd_arm_comap W A a).mul
      (hk.comp (measurable_fst.comp (comap_measurable _)))).stronglyMeasurable
  obtain ⟨hic, hc⟩ := integral_mul_eq_of_condExp_eq (hW.prodMk hA).comap_le hYa hkWA hi hmi
  have hrw : (fun ω => c ω * (r ω * k (W ω))) = fun ω => r ω * (k (W ω) * c ω) := by
    ext ω
    ring
  rw [hrw] at hic hc
  have hcW : StronglyMeasurable[MeasurableSpace.comap W inferInstance]
      (fun ω => k (W ω) * c ω) :=
    ((hk.comp (comap_measurable W)).mul stronglyMeasurable_condExp.measurable).stronglyMeasurable
  obtain ⟨hi', h⟩ := integral_mul_eq_of_condExp_eq hW.comap_le
    (integrable_respInd (μ := μ) (measurable_arm hA a)) hcW hic (hps.condExp_arm hW hA a)
  exact ⟨hi', hc.trans h⟩

private theorem condMeanArm_counterfactual_odds [IsFiniteMeasure μ] (hW : Measurable W)
    (hA : Measurable A) (hps : IsPropensityScore μ A W e) (a b : Bool)
    (hmi : MeanIgnorable μ A W Y a) (hYa : Integrable (Y a) μ)
    (hs : ∀ᵐ ω ∂μ, 0 < armProb e b (W ω) → 0 < armProb e a (W ω))
    (hb : μ (A ⁻¹' {b}) ≠ 0)
    (hi : Integrable (fun ω => respInd (arm A a) ω *
      (armProb e b (W ω) / armProb e a (W ω)) * obsOutcome A Y ω) μ) :
    condMeanArm μ A b (Y a) = (∫ ω, respInd (arm A a) ω *
      (armProb e b (W ω) / armProb e a (W ω)) * obsOutcome A Y ω ∂μ) /
        μ.real (A ⁻¹' {b}) := by
  let c := μ[Y a | MeasurableSpace.comap W inferInstance]
  have hbmeas : MeasurableSet (A ⁻¹' {b}) := hA (measurableSet_singleton b)
  have hr : Integrable (fun ω => respInd (arm A b) ω * Y a ω) μ := by
    simpa only [arm_indicator_mul] using hYa.indicator hbmeas
  have hr' : Integrable (fun ω => Y a ω * respInd (arm A b) ω) μ := by
    simpa only [mul_comm (Y a _) _] using hr
  obtain ⟨hic, hc⟩ := integral_mul_eq_of_condExp_eq (hW.prodMk hA).comap_le hYa
    (measurable_respInd_arm_comap W A b).stronglyMeasurable hr' hmi
  simp only [mul_comm _ (respInd (arm A b) _)] at hic hc
  have hp := (integral_mul_eq_of_condExp_eq hW.comap_le
    (integrable_respInd (μ := μ) (measurable_arm hA b))
    (stronglyMeasurable_condExp (f := Y a)) hic (hps.condExp_arm hW hA b)).2
  rw [arm_indicator_mul, integral_indicator hbmeas,
    setIntegral_eq_measureReal_mul_condMeanArm] at hc
  have he := (integral_weighted_observed_eq_propensity_mul hW hA hps a hmi hYa
    ((measurable_armProb hps.1 b).div (measurable_armProb hps.1 a)) hi).2
  simp only [Pi.div_apply] at he
  have hcancel : (fun ω => armProb e a (W ω) *
      (armProb e b (W ω) / armProb e a (W ω) * c ω)) =ᵐ[μ]
      fun ω => armProb e b (W ω) * c ω := by
    filter_upwards [hs, hps.ae_mem_Icc hW hA] with ω hω hpω
    by_cases h : 0 < armProb e b (W ω)
    · field_simp [(hω h).ne']
    · have hn : 0 ≤ armProb e b (W ω) := by
        cases b
        · simpa [armProb] using sub_nonneg.mpr hpω.2
        · exact hpω.1
      rw [le_antisymm (le_of_not_gt h) hn]
      simp
  rw [he, integral_congr_ae hcancel, ← hp, ← hc, mul_comm,
    mul_div_cancel_right₀ _ ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 hb)]

/-- Identification of the ATT by weighting controls with treated-to-control propensity odds. -/
theorem att_eq_sub_oddsWeight [IsFiniteMeasure μ] (hW : Measurable W) (hA : Measurable A)
    (hYi : ∀ a, Integrable (Y a) μ) (hps : IsPropensityScore μ A W e)
    (hmi : MeanIgnorable μ A W Y false)
    (hs : ∀ᵐ ω ∂μ, 0 < e (W ω) → 0 < 1 - e (W ω)) (ht : μ (A ⁻¹' {true}) ≠ 0)
    (hi : Integrable (fun ω => respInd (arm A false) ω * (e (W ω) / (1 - e (W ω))) *
      obsOutcome A Y ω) μ) :
    att μ A Y = condMeanArm μ A true (obsOutcome A Y) -
      (∫ ω, respInd (arm A false) ω * (e (W ω) / (1 - e (W ω))) *
        obsOutcome A Y ω ∂μ) / μ.real (A ⁻¹' {true}) := by
  rw [att_eq_sub (hYi true) (hYi false), condMeanArm_obsOutcome hA true,
    condMeanArm_counterfactual_odds hW hA hps false true hmi (hYi false) hs ht hi]
  rfl

/-- Regression identification of the ATC using positivity of treatment on control support. -/
theorem atc_eq_sub_regression [IsFiniteMeasure μ] (hW : Measurable W) (hA : Measurable A)
    (hYi : ∀ a, Integrable (Y a) μ) (hreg : IsOutcomeRegression μ A W (obsOutcome A Y) m)
    (hps : IsPropensityScore μ A W e) (hmi : MeanIgnorable μ A W Y true)
    (hs : ∀ᵐ ω ∂μ, 0 < 1 - e (W ω) → 0 < e (W ω)) (ht : μ (A ⁻¹' {false}) ≠ 0) :
    atc μ A Y = condMeanArm μ A false (fun ω => m true (W ω)) -
      condMeanArm μ A false (obsOutcome A Y) := by
  unfold atc indivEffect
  rw [condMeanArm_sub (hYi true) (hYi false), condMeanArm_obsOutcome hA false,
    condMeanArm_counterfactual_regression hW hA hYi hps hreg true false hmi hs ht]

/-- Identification of the ATC by weighting treated units with control-to-treated odds. -/
theorem atc_eq_sub_oddsWeight [IsFiniteMeasure μ] (hW : Measurable W) (hA : Measurable A)
    (hYi : ∀ a, Integrable (Y a) μ) (hps : IsPropensityScore μ A W e)
    (hmi : MeanIgnorable μ A W Y true)
    (hs : ∀ᵐ ω ∂μ, 0 < 1 - e (W ω) → 0 < e (W ω)) (ht : μ (A ⁻¹' {false}) ≠ 0)
    (hi : Integrable (fun ω => respInd (arm A true) ω * ((1 - e (W ω)) / e (W ω)) *
      obsOutcome A Y ω) μ) :
    atc μ A Y = (∫ ω, respInd (arm A true) ω * ((1 - e (W ω)) / e (W ω)) *
      obsOutcome A Y ω ∂μ) / μ.real (A ⁻¹' {false}) -
        condMeanArm μ A false (obsOutcome A Y) := by
  unfold atc indivEffect
  rw [condMeanArm_sub (hYi true) (hYi false), condMeanArm_obsOutcome hA false,
    condMeanArm_counterfactual_odds hW hA hps true false hmi (hYi true) hs ht hi]
  rfl

end CausalInference.PointTreatment
