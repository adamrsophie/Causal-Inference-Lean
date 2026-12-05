/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.TreatedIdentification
public import CausalInference.PointTreatment.OverlapVariance

/-!
# Covariate-weighted average treatment effects

Tilting the covariate law changes the population over which the effect is averaged.
Inverse probability weighting identifies the effect when both treatments are available
where the tilt gives weight. The overlap tilt needs no global positivity.

## Main definitions and results

* `tiltedAte`: the treatment effect averaged using a covariate tilt.
* `tiltedAte_eq_integral_cate`, `tiltedAte_eq_ipw`: conditional effect and weighting formulas.
* `overlapAte_eq_weighted_contrast`: identification using complementary arm probabilities.
* `trimmedAte_eq_ipw`: identification on the retained propensity region.
* `tiltedAte_propensity`, `tiltedAte_one_sub_propensity`: the ATT and ATC as tilted effects.

## References

* P. Ding (2024), *A First Course in Causal Inference*, Chapman and Hall/CRC.
* F. Li, K. L. Morgan and A. M. Zaslavsky (2018), *Balancing Covariates via Propensity Score
  Weighting*, Journal of the American Statistical Association 113, 390 to 400.
* R. K. Crump, V. J. Hotz, G. W. Imbens and O. A. Mitnik (2009), *Dealing with Limited Overlap
  in Estimation of Average Treatment Effects*, Biometrika 96, 187 to 199.
-/

@[expose] public section

namespace CausalInference.PointTreatment

open MeasureTheory ProbabilityTheory MissingData

variable {Ω 𝒲 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒲] {μ : Measure Ω}
  {A : Ω → Bool} {W : Ω → 𝒲} {Y : Bool → Ω → ℝ} {e g : 𝒲 → ℝ}

omit [MeasurableSpace 𝒲] in
/-- The covariate-weighted average of the individual effect, normalized by average tilt. -/
noncomputable def tiltedAte (μ : Measure Ω) (W : Ω → 𝒲) (Y : Bool → Ω → ℝ)
    (g : 𝒲 → ℝ) : ℝ :=
  (∫ ω, g (W ω) * indivEffect Y ω ∂μ) / (∫ ω, g (W ω) ∂μ)

/-- Averaging the conditional average effect against the tilt recovers the tilted estimand. -/
theorem tiltedAte_eq_integral_cate [IsFiniteMeasure μ] (hW : Measurable W) (hg : Measurable g)
    (hY : Integrable (indivEffect Y) μ)
    (hi : Integrable (fun ω => g (W ω) * indivEffect Y ω) μ)
    (hp : 0 < ∫ ω, g (W ω) ∂μ) :
    tiltedAte μ W Y g = (∫ ω, g (W ω) * cate μ W Y ω ∂μ) / (∫ ω, g (W ω) ∂μ) := by
  have ht := integral_mul_eq_of_condExp_eq (g := fun ω => g (W ω)) hW.comap_le hY
    (hg.comp (comap_measurable W)).stronglyMeasurable
    (by simpa only [mul_comm (indivEffect Y _) _] using hi)
    (ae_eq_refl (cate μ W Y))
  unfold tiltedAte
  apply (div_left_inj₀ hp.ne').2
  simpa only [mul_comm (indivEffect Y _) _, mul_comm (cate μ W Y _) _] using ht.2

/-- If the covariate multipliers times their respective arm probabilities equal the same tilt,
their observed weighted contrast identifies the tilted effect. -/
private theorem tiltedAte_eq_weighted [IsFiniteMeasure μ] (hW : Measurable W) (hA : Measurable A)
    (hps : IsPropensityScore μ A W e) (hmi : ∀ a, MeanIgnorable μ A W Y a)
    (hYi : ∀ a, Integrable (Y a) μ) (hg : Measurable g)
    (hi : Integrable (fun ω => g (W ω) * indivEffect Y ω) μ)
    (hp : 0 < ∫ ω, g (W ω) ∂μ) (k : Bool → 𝒲 → ℝ) (hk : ∀ a, Measurable (k a))
    (he : ∀ a, ∀ᵐ ω ∂μ, armProb e a (W ω) * k a (W ω) = g (W ω))
    (ho : ∀ a, Integrable (fun ω => respInd (arm A a) ω * k a (W ω) * obsOutcome A Y ω) μ) :
    tiltedAte μ W Y g =
      (∫ ω, (respInd (arm A true) ω * k true (W ω) * obsOutcome A Y ω -
        respInd (arm A false) ω * k false (W ω) * obsOutcome A Y ω) ∂μ) /
      (∫ ω, g (W ω) ∂μ) := by
  let c := fun a => μ[Y a | MeasurableSpace.comap W inferInstance]
  have hh (a : Bool) : Integrable (fun ω => g (W ω) * c a ω) μ ∧
      (∫ ω, respInd (arm A a) ω * k a (W ω) * obsOutcome A Y ω ∂μ) =
        ∫ ω, g (W ω) * c a ω ∂μ := by
    obtain ⟨h1, h2⟩ :=
      integral_weighted_observed_eq_propensity_mul hW hA hps a (hmi a) (hYi a) (hk a) (ho a)
    have h3 : (fun ω => armProb e a (W ω) * (k a (W ω) * c a ω)) =ᵐ[μ]
        fun ω => g (W ω) * c a ω := by
      filter_upwards [he a] with ω hω
      rw [← mul_assoc, hω]
    exact ⟨h1.congr h3, h2.trans (integral_congr_ae h3)⟩
  rw [tiltedAte_eq_integral_cate hW hg (integrable_indivEffect (hYi true) (hYi false)) hi hp,
    integral_sub (ho true) (ho false), (hh true).2, (hh false).2,
    ← integral_sub (hh true).1 (hh false).1]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [cate_ae_eq_sub W hYi] with ω hω
  rw [hω, Pi.sub_apply, mul_sub]

/-- A tilted effect is identified by inverse probability weighting on the support of its tilt.
Outside that support no positivity is needed. -/
theorem tiltedAte_eq_ipw [IsFiniteMeasure μ] (hW : Measurable W) (hA : Measurable A)
    (hps : IsPropensityScore μ A W e) (hmi : ∀ a, MeanIgnorable μ A W Y a)
    (hYi : ∀ a, Integrable (Y a) μ) (hg : Measurable g)
    (hi : Integrable (fun ω => g (W ω) * indivEffect Y ω) μ)
    (hp : 0 < ∫ ω, g (W ω) ∂μ)
    (hs : ∀ a, ∀ᵐ ω ∂μ, g (W ω) ≠ 0 → 0 < armProb e a (W ω))
    (ho : ∀ a, Integrable (fun ω => respInd (arm A a) ω *
      (g (W ω) / armProb e a (W ω)) * obsOutcome A Y ω) μ) :
    tiltedAte μ W Y g =
      (∫ ω, (respInd (arm A true) ω * (g (W ω) / e (W ω)) * obsOutcome A Y ω -
        respInd (arm A false) ω * (g (W ω) / (1 - e (W ω))) * obsOutcome A Y ω) ∂μ) /
        (∫ ω, g (W ω) ∂μ) := by
  refine tiltedAte_eq_weighted hW hA hps hmi hYi hg hi hp (fun a x => g x / armProb e a x)
    (fun a => hg.div (measurable_armProb hps.1 a)) (fun a => ?_) ho
  filter_upwards [hs a] with ω hω
  by_cases h : g (W ω) = 0
  · simp [h]
  · field_simp [(hω h).ne']

/-- The overlap tilt is the product of the two arm probabilities. -/
def overlapTilt (e : 𝒲 → ℝ) (x : 𝒲) : ℝ := e x * (1 - e x)

/-- The average treatment effect in the population tilted toward covariate overlap. -/
noncomputable def overlapAte (μ : Measure Ω) (W : Ω → 𝒲) (Y : Bool → Ω → ℝ)
    (e : 𝒲 → ℝ) : ℝ := tiltedAte μ W Y (overlapTilt e)

private theorem armProb_bounds [IsFiniteMeasure μ] (hW : Measurable W) (hA : Measurable A)
    (hps : IsPropensityScore μ A W e) (a : Bool) :
    ∀ᵐ ω ∂μ, 0 ≤ armProb e a (W ω) ∧ armProb e a (W ω) ≤ 1 := by
  filter_upwards [hps.ae_mem_Icc hW hA] with ω hω
  cases a
  · dsimp [armProb]
    exact ⟨by linarith [hω.2], by linarith [hω.1]⟩
  · exact hω

private theorem integrable_weighted_observed (hA : Measurable A) (hW : Measurable W)
    (hYi : ∀ a, Integrable (Y a) μ) (a : Bool) {k : 𝒲 → ℝ} (hk : Measurable k)
    {M : ℝ} (hM : ∀ᵐ ω ∂μ, ‖k (W ω)‖ ≤ M) :
    Integrable (fun ω => respInd (arm A a) ω * k (W ω) * obsOutcome A Y ω) μ := by
  have hR := measurable_respInd (measurable_arm hA a)
  have hB : ∀ᵐ ω ∂μ, ‖respInd (arm A a) ω * k (W ω)‖ ≤ M := by
    filter_upwards [hM] with ω hω
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (respInd_nonneg _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (respInd_le_one _ _)).trans hω
  exact (integrable_obsOutcome hA hYi).bdd_mul
    (hR.mul (hk.comp hW)).aestronglyMeasurable hB

private theorem measurable_overlapTilt (he : Measurable e) : Measurable (overlapTilt e) :=
  he.mul (measurable_const.sub he)

private theorem overlapTilt_bounds [IsFiniteMeasure μ] (hW : Measurable W) (hA : Measurable A)
    (hps : IsPropensityScore μ A W e) :
    ∀ᵐ ω ∂μ, ‖overlapTilt e (W ω)‖ ≤ 1 := by
  filter_upwards [hps.ae_mem_Icc hW hA] with ω hω
  have h0 : 0 ≤ 1 - e (W ω) := sub_nonneg.mpr hω.2
  rw [overlapTilt, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hω.1 h0)]
  exact (mul_le_of_le_one_left h0 hω.2).trans (by linarith [hω.1])

/-- Complementary arm probabilities identify the overlap effect without dividing by any
propensity or requiring global positivity. -/
theorem overlapAte_eq_weighted_contrast [IsFiniteMeasure μ] (hW : Measurable W) (hA : Measurable A)
    (hps : IsPropensityScore μ A W e) (hmi : ∀ a, MeanIgnorable μ A W Y a)
    (hYi : ∀ a, Integrable (Y a) μ) (hp : 0 < ∫ ω, overlapTilt e (W ω) ∂μ) :
    overlapAte μ W Y e =
      (∫ ω, (respInd (arm A true) ω * (1 - e (W ω)) * obsOutcome A Y ω -
        respInd (arm A false) ω * e (W ω) * obsOutcome A Y ω) ∂μ) /
        (∫ ω, overlapTilt e (W ω) ∂μ) := by
  have hg := measurable_overlapTilt hps.1
  refine tiltedAte_eq_weighted hW hA hps hmi hYi hg
    ((integrable_indivEffect (hYi true) (hYi false)).bdd_mul (hg.comp hW).aestronglyMeasurable
      (overlapTilt_bounds hW hA hps)) hp (fun a => armProb e (!a))
    (fun a => measurable_armProb hps.1 (!a)) (fun a => ?_) (fun a => ?_)
  · exact Filter.Eventually.of_forall (fun ω => by
      cases a <;> simp [armProb, overlapTilt, mul_comm])
  · refine integrable_weighted_observed hA hW hYi a (measurable_armProb hps.1 (!a)) (M := 1) ?_
    filter_upwards [armProb_bounds hW hA hps (!a)] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact hω.2

/-- The overlap tilt also has an inverse probability representation, including when either
arm has zero probability outside the overlap population. -/
theorem overlapAte_eq_ipw [IsFiniteMeasure μ] (hW : Measurable W) (hA : Measurable A)
    (hps : IsPropensityScore μ A W e) (hmi : ∀ a, MeanIgnorable μ A W Y a)
    (hYi : ∀ a, Integrable (Y a) μ) (hp : 0 < ∫ ω, overlapTilt e (W ω) ∂μ) :
    overlapAte μ W Y e =
      (∫ ω, (respInd (arm A true) ω * (overlapTilt e (W ω) / e (W ω)) * obsOutcome A Y ω -
        respInd (arm A false) ω * (overlapTilt e (W ω) / (1 - e (W ω))) * obsOutcome A Y ω) ∂μ) /
        (∫ ω, overlapTilt e (W ω) ∂μ) := by
  have hg := measurable_overlapTilt hps.1
  refine tiltedAte_eq_ipw hW hA hps hmi hYi hg
    ((integrable_indivEffect (hYi true) (hYi false)).bdd_mul (hg.comp hW).aestronglyMeasurable
      (overlapTilt_bounds hW hA hps)) hp (fun a => ?_) (fun a => ?_)
  · filter_upwards [hps.ae_mem_Icc hW hA] with ω hω hn
    have h1 := (mul_ne_zero_iff.mp hn).1
    have h0 := (mul_ne_zero_iff.mp hn).2
    cases a
    · exact lt_of_le_of_ne (sub_nonneg.mpr hω.2) h0.symm
    · exact lt_of_le_of_ne hω.1 h1.symm
  · refine integrable_weighted_observed hA hW hYi a (hg.div (measurable_armProb hps.1 a))
      (M := 1) ?_
    filter_upwards [armProb_bounds hW hA hps (!a)] with ω hω
    change ‖overlapTilt e (W ω) / armProb e a (W ω)‖ ≤ 1
    by_cases h : armProb e a (W ω) = 0
    · simp [h]
    · have he : overlapTilt e (W ω) = armProb e (!a) (W ω) * armProb e a (W ω) := by
        cases a <;> simp [overlapTilt, armProb, mul_comm]
      rw [he, mul_div_cancel_right₀ _ h, Real.norm_eq_abs, abs_of_nonneg hω.1]
      exact hω.2

omit [MeasurableSpace 𝒲] in
/-- The covariate region where the propensity lies between `η` and `1 - η`. -/
def trimRegion (e : 𝒲 → ℝ) (η : ℝ) : Set 𝒲 := e ⁻¹' Set.Icc η (1 - η)

omit [MeasurableSpace 𝒲] in
/-- The indicator of the retained covariate region. -/
noncomputable def trimTilt (e : 𝒲 → ℝ) (η : ℝ) : 𝒲 → ℝ := (trimRegion e η).indicator 1

omit [MeasurableSpace 𝒲] in
/-- The treatment effect averaged over the covariate region retained by trimming. -/
noncomputable def trimmedAte (μ : Measure Ω) (W : Ω → 𝒲) (Y : Bool → Ω → ℝ)
    (e : 𝒲 → ℝ) (η : ℝ) : ℝ :=
  tiltedAte μ W Y (trimTilt e η)

private theorem integral_trimTilt (hW : Measurable W) (he : Measurable e) (η : ℝ) :
    (∫ ω, trimTilt e η (W ω) ∂μ) = μ.real (W ⁻¹' trimRegion e η) :=
  integral_indicator_one (hW (he measurableSet_Icc))

/-- With positive retained mass, the trimmed effect is the conditional average effect
given that the covariate falls in the retained region. -/
theorem trimmedAte_eq_cond [IsFiniteMeasure μ] (hW : Measurable W) (he : Measurable e) (η : ℝ)
    (_hi : Integrable (indivEffect Y) μ) (hp : μ (W ⁻¹' trimRegion e η) ≠ 0) :
    trimmedAte μ W Y e η = ∫ ω, indivEffect Y ω ∂μ[|W ⁻¹' trimRegion e η] := by
  let s := W ⁻¹' trimRegion e η
  have hs : MeasurableSet s := hW (he measurableSet_Icc)
  have hreal := (measureReal_ne_zero_iff (measure_ne_top _ _)).2 hp
  have heq : (fun ω => trimTilt e η (W ω) * indivEffect Y ω) = s.indicator (indivEffect Y) := by
    ext ω
    by_cases h : W ω ∈ trimRegion e η <;> simp [trimTilt, s, h]
  unfold trimmedAte tiltedAte
  rw [heq, integral_indicator hs, integral_trimTilt hW he,
    Manski.setIntegral_eq_measureReal_mul_cond, mul_comm, mul_div_cancel_right₀ _ hreal]

omit [MeasurableSpace 𝒲] in
private theorem le_armProb_of_mem_trimRegion {η : ℝ} {x : 𝒲} (a : Bool)
    (h : x ∈ trimRegion e η) : η ≤ armProb e a x := by
  change η ≤ e x ∧ e x ≤ 1 - η at h
  cases a
  · dsimp [armProb]
    linarith [h.2]
  · exact h.1

/-- Inverse probability weighting identifies the trimmed effect. The threshold bounds
the inverse weights on retained covariates and the weights are zero elsewhere. -/
theorem trimmedAte_eq_ipw [IsFiniteMeasure μ] (hW : Measurable W) (hA : Measurable A)
    (hps : IsPropensityScore μ A W e) (hmi : ∀ a, MeanIgnorable μ A W Y a)
    (hYi : ∀ a, Integrable (Y a) μ) {η : ℝ} (hη : 0 < η)
    (hp : μ (W ⁻¹' trimRegion e η) ≠ 0) :
    trimmedAte μ W Y e η =
      (∫ ω, (respInd (arm A true) ω * (trimTilt e η (W ω) / e (W ω)) * obsOutcome A Y ω -
        respInd (arm A false) ω * (trimTilt e η (W ω) / (1 - e (W ω))) * obsOutcome A Y ω) ∂μ) /
        μ.real (W ⁻¹' trimRegion e η) := by
  have hg : Measurable (trimTilt e η) := measurable_const.indicator (hps.1 measurableSet_Icc)
  have hden := integral_trimTilt (μ := μ) hW hps.1 η
  have hpos : 0 < ∫ ω, trimTilt e η (W ω) ∂μ := by
    rw [hden]
    exact lt_of_le_of_ne measureReal_nonneg
      ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 hp).symm
  have hi : Integrable (fun ω => trimTilt e η (W ω) * indivEffect Y ω) μ := by
    refine (integrable_indivEffect (hYi true) (hYi false)).bdd_mul
      (hg.comp hW).aestronglyMeasurable (c := 1) ?_
    exact Filter.Eventually.of_forall fun ω => by
      by_cases h : W ω ∈ trimRegion e η <;> simp [trimTilt, h]
  rw [trimmedAte, ← hden]
  refine tiltedAte_eq_ipw hW hA hps hmi hYi hg hi hpos (fun a => ?_) (fun a => ?_)
  · refine Filter.Eventually.of_forall fun ω hn => hη.trans_le (le_armProb_of_mem_trimRegion a ?_)
    by_contra h
    exact hn (by simp [trimTilt, h])
  · refine integrable_weighted_observed hA hW hYi a (hg.div (measurable_armProb hps.1 a))
      (M := 1 / η) (Filter.Eventually.of_forall fun ω => ?_)
    change ‖trimTilt e η (W ω) / armProb e a (W ω)‖ ≤ 1 / η
    by_cases h : W ω ∈ trimRegion e η
    · have hle := le_armProb_of_mem_trimRegion a h
      simpa [trimTilt, h, Real.norm_eq_abs, abs_of_nonneg (le_of_lt (hη.trans_le hle))] using
        one_div_le_one_div_of_le hη hle
    · simp [trimTilt, h, hη.le]

private theorem tiltedAte_armProb_eq_condMeanArm [IsFiniteMeasure μ] (hW : Measurable W)
    (hA : Measurable A) (hps : IsPropensityScore μ A W e) (hmi : ∀ a, MeanIgnorable μ A W Y a)
    (hYi : ∀ a, Integrable (Y a) μ) (a : Bool) (ha : μ (A ⁻¹' {a}) ≠ 0) :
    tiltedAte μ W Y (armProb e a) = condMeanArm μ A a (indivEffect Y) := by
  let r := respInd (arm A a)
  let s := A ⁻¹' {a}
  let f := indivEffect Y
  have hi : Integrable f μ := integrable_indivEffect (hYi true) (hYi false)
  have hs : MeasurableSet s := hA (measurableSet_singleton a)
  have hp : 0 < ∫ ω, armProb e a (W ω) ∂μ := by
    rw [integral_armProb_comp hW hA hps]
    exact lt_of_le_of_ne measureReal_nonneg
      ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 ha).symm
  have hcond : μ[f | MeasurableSpace.comap (fun ω => (W ω, A ω)) inferInstance] =ᵐ[μ]
      cate μ W Y :=
    (condExp_sub (hYi true) (hYi false) _).trans
      (((hmi true).sub (hmi false)).trans (cate_ae_eq_sub W hYi).symm)
  have he : (fun ω => f ω * r ω) = s.indicator f := by
    ext ω
    by_cases h : A ω = a <;> simp [r, s, respInd_arm_apply, h]
  have hr : Integrable (fun ω => f ω * r ω) μ := he ▸ hi.indicator hs
  obtain ⟨hc, h1⟩ := integral_mul_eq_of_condExp_eq (hW.prodMk hA).comap_le hi
    (measurable_respInd_arm_comap W A a).stronglyMeasurable hr hcond
  simp only [mul_comm (cate μ W Y _) _] at hc h1
  have h2 := (integral_mul_eq_of_condExp_eq hW.comap_le
    (integrable_respInd (measurable_arm hA a)) (stronglyMeasurable_condExp (f := f))
    hc (hps.condExp_arm hW hA a)).2
  change (∫ ω, r ω * cate μ W Y ω ∂μ) = ∫ ω, armProb e a (W ω) * cate μ W Y ω ∂μ at h2
  have hm := measurable_armProb hps.1 a
  have hi' : Integrable (fun ω => armProb e a (W ω) * f ω) μ := by
    refine hi.bdd_mul (hm.comp hW).aestronglyMeasurable (c := 1) ?_
    filter_upwards [armProb_bounds hW hA hps a] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact hω.2
  rw [tiltedAte_eq_integral_cate hW hm hi hi' hp, ← h2, ← h1, he, integral_indicator hs,
    integral_armProb_comp hW hA hps, setIntegral_eq_measureReal_mul_condMeanArm, mul_comm,
    mul_div_cancel_right₀ _ ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 ha)]

/-- Under mean ignorability for both potential outcomes, tilting by the propensity gives the
ATT as long as the treated arm has positive mass. -/
theorem tiltedAte_propensity [IsFiniteMeasure μ] (hW : Measurable W) (hA : Measurable A)
    (hps : IsPropensityScore μ A W e) (hmi : ∀ a, MeanIgnorable μ A W Y a)
    (hYi : ∀ a, Integrable (Y a) μ) (ht : μ (A ⁻¹' {true}) ≠ 0) :
    tiltedAte μ W Y e = att μ A Y :=
  tiltedAte_armProb_eq_condMeanArm hW hA hps hmi hYi true ht

/-- Under mean ignorability for both potential outcomes, tilting by the control probability
gives the ATC as long as the control arm has positive mass. -/
theorem tiltedAte_one_sub_propensity [IsFiniteMeasure μ] (hW : Measurable W) (hA : Measurable A)
    (hps : IsPropensityScore μ A W e) (hmi : ∀ a, MeanIgnorable μ A W Y a)
    (hYi : ∀ a, Integrable (Y a) μ) (hc : μ (A ⁻¹' {false}) ≠ 0) :
    tiltedAte μ W Y (fun x => 1 - e x) = atc μ A Y :=
  tiltedAte_armProb_eq_condMeanArm hW hA hps hmi hYi false hc

end CausalInference.PointTreatment
