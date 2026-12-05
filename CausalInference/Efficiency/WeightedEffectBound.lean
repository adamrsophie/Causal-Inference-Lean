/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Efficiency.AverageEffectBound
public import CausalInference.PointTreatment.WeightedEstimands

/-!
# The efficiency bound of a fixed covariate tilt

A bounded measurable covariate tilt multiplies both arm regressions. The denominator is the
population mean of the tilt and varies along the score submodels.

## Main definitions and results

* `weightedRegressionFunctional` is the observed data functional for a fixed tilt.
* `weightedEffectEIF` multiplies the centered augmented contrast by the normalized tilt.
* `weightedRegressionFunctional_eq_tiltedAte` identifies the functional at the population law.
* `hasDerivAt_weightedRegressionFunctional` gives its derivative along bounded score submodels.
* `isOutcomeRegression_sq_of_indicatorIgnorable` identifies the conditional arm variances.
* `weightedEffectEIF_moments` decomposes the influence function variance.
* `isLUB_submodelBounds_weightedEffect` gives the least upper bound for the fixed tilt.

## References

* K. Hirano, G. W. Imbens and G. Ridder (2003), *Efficient Estimation of Average Treatment
  Effects Using the Estimated Propensity Score*, Econometrica 71, 1161 to 1189.
-/

@[expose] public section

namespace CausalInference.Efficiency

open MeasureTheory ProbabilityTheory Filter Topology MissingData PointTreatment

variable {Ω 𝒲 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒲]
  {μ : Measure Ω} {W : Ω → 𝒲} {A : Ω → Bool} {Y : Bool → Ω → ℝ}
  {h e : 𝒲 → ℝ} {m : Bool → 𝒲 → ℝ} {ε : ℝ}

/-- The difference of the two regressions of the tilt times the observed outcome, divided by
the mean tilt. -/
noncomputable def weightedRegressionFunctional (A : Ω → Bool) (Y : Bool → Ω → ℝ)
    (W : Ω → 𝒲) (h : 𝒲 → ℝ) (ν : Measure Ω) : ℝ :=
  (regressionFunctional ν (arm A true) W (fun ω => h (W ω) * obsOutcome A Y ω) -
    regressionFunctional ν (arm A false) W (fun ω => h (W ω) * obsOutcome A Y ω)) /
      (∫ ω, h (W ω) ∂ν)

omit [MeasurableSpace 𝒲] in
/-- The centered augmented contrast, weighted by the tilt divided by its mean `p`. -/
noncomputable def weightedEffectEIF (e : 𝒲 → ℝ) (m : Bool → 𝒲 → ℝ) (h : 𝒲 → ℝ)
    (ψ p : ℝ) (z : 𝒲 × Bool × ℝ) : ℝ :=
  (h z.1 * ateEIF e m ψ z) / p

private theorem scaled_condExp {m' : MeasurableSpace Ω} {H f : Ω → ℝ}
    (hH : StronglyMeasurable[m'] H) (hm' : m' ≤ mΩ) (hf : Integrable f μ)
    {C : ℝ} (hb : ∀ᵐ ω ∂μ, ‖H ω‖ ≤ C) :
    μ[fun ω => H ω * f ω | m'] =ᵐ[μ] fun ω => H ω * μ[f | m'] ω :=
  condExp_mul_of_stronglyMeasurable_left hH (hf.bdd_mul (hH.mono hm').aestronglyMeasurable hb) hf

variable [IsProbabilityMeasure μ]

private theorem weighted_regression_numerator (hW : Measurable W) (hA : Measurable A)
    (hYi : ∀ a, Integrable (Y a) μ) (hps : IsPropensityScore μ A W e)
    (hreg : IsOutcomeRegression μ A W (obsOutcome A Y) m)
    (hmi : ∀ a, MeanIgnorable μ A W Y a) (hov : StrictOverlapAE e (μ.map W) ε)
    (hh : Measurable h) {C : ℝ} (hb : ∀ w, |h w| ≤ C) (a : Bool) :
    μ[fun ω => boolToReal (arm A a ω) * (h (W ω) * obsOutcome A Y ω) |
        MeasurableSpace.comap W inferInstance] =ᵐ[μ]
      fun ω => armProb e a (W ω) * (h (W ω) * m a (W ω)) := by
  have hpos := armProb_pos_of_ae (hov.overlapAE.ae_comp hW.aemeasurable) a
  have hid := hreg.ae_eq_condExp hW hA hYi hps a (hmi a) hpos
  have hmI := integrable_condExp.congr hid.symm
  have hYo := integrable_obsOutcome hA hYi
  let T : Ω → ℝ := fun ω => boolToReal (arm A a ω)
  have hT : Measurable T := (Measurable.of_discrete (f := boolToReal)).comp (measurable_arm hA a)
  have hTI : Integrable (fun ω => T ω * obsOutcome A Y ω) μ :=
    hYo.bdd_mul hT.aestronglyMeasurable (c := 1)
      (ae_of_all _ fun ω => by dsimp [T]; cases arm A a ω <;> simp [boolToReal])
  have hH := (hh.comp (comap_measurable W)).stronglyMeasurable
  have hb' := ae_of_all μ (fun ω => by simpa only [Real.norm_eq_abs] using hb (W ω))
  have hce := scaled_condExp hH hW.comap_le hTI hb'
  have hN := condExp_arm_mul_obsOutcome hW hA hYo hps hreg a hmI
  have heq : (fun ω => T ω * (h (W ω) * obsOutcome A Y ω)) =
      fun ω => h (W ω) * (T ω * obsOutcome A Y ω) := by
    funext ω
    ring
  change μ[fun ω => T ω * (h (W ω) * obsOutcome A Y ω) | _] =ᵐ[μ] _
  rw [heq]
  filter_upwards [hce, hN] with ω hc hn
  change μ[fun ω => T ω * obsOutcome A Y ω | _] ω = _ at hn
  simp only [Function.comp_apply] at hc
  rw [hc, hn]
  ring

/-- At the population law, the weighted regression contrast identifies the tilted causal
effect. -/
theorem weightedRegressionFunctional_eq_tiltedAte (hW : Measurable W) (hA : Measurable A)
    (hYi : ∀ a, Integrable (Y a) μ) (hps : IsPropensityScore μ A W e)
    (hreg : IsOutcomeRegression μ A W (obsOutcome A Y) m)
    (hmi : ∀ a, MeanIgnorable μ A W Y a) (hov : StrictOverlapAE e (μ.map W) ε)
    (hh : Measurable h) {C : ℝ} (hb : ∀ w, |h w| ≤ C)
    (hp : 0 < ∫ ω, h (W ω) ∂μ) :
    weightedRegressionFunctional A Y W h μ = tiltedAte μ W Y h := by
  have hpos := armProb_pos_of_ae (hov.overlapAE.ae_comp hW.aemeasurable)
  have hI := integrable_indivEffect (hYi true) (hYi false)
  have hbm : ∀ᵐ ω ∂μ, ‖h (W ω)‖ ≤ C :=
    ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hb (W ω)
  have hhm := (hh.comp hW).aestronglyMeasurable (μ := μ)
  have hJ (a : Bool) : Integrable (fun ω => h (W ω) * m a (W ω)) μ :=
    (integrable_condExp.congr
      (hreg.ae_eq_condExp hW hA hYi hps a (hmi a) (hpos a)).symm).bdd_mul hhm hbm
  have harm (a : Bool) :
      regressionFunctional μ (arm A a) W (fun ω => h (W ω) * obsOutcome A Y ω) =
        ∫ ω, h (W ω) * m a (W ω) ∂μ := by
    unfold regressionFunctional
    apply integral_congr_ae
    filter_upwards [weighted_regression_numerator hW hA hYi hps hreg hmi hov hh hb a,
      condExp_arm_boolToReal hW hA hps a, hpos a] with ω hn hd ha
    rw [hn, hd, mul_div_cancel_left₀ _ ha.ne']
  rw [weightedRegressionFunctional, harm true, harm false, ← integral_sub (hJ true) (hJ false),
    tiltedAte_eq_integral_cate hW hh hI (hI.bdd_mul hhm hbm) hp]
  congr 1
  apply integral_congr_ae
  filter_upwards [hreg.sub_ae_eq_cate hW hA hYi hps hmi hov.overlapAE] with ω hw
  rw [← hw, mul_sub]

omit [IsProbabilityMeasure μ] in
private theorem hasDerivAt_tiltMean {H S : Ω → ℝ} (hH : Integrable H μ)
    (hS : Measurable S) {C : ℝ} (hb : ∀ ω, |S ω| ≤ C) :
    HasDerivAt (fun t => ∫ ω, H ω ∂scoreTilt μ S t) (∫ ω, H ω * S ω ∂μ) 0 := by
  have hHS := hH.mul_bdd hS.aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hb ω)
  have hd : HasDerivAt (fun t : ℝ => (∫ ω, H ω ∂μ) + t * ∫ ω, H ω * S ω ∂μ)
      (∫ ω, H ω * S ω ∂μ) 0 := by
    simpa only [one_mul, id_eq] using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _
  apply hd.congr_of_eventuallyEq
  have hcont : ContinuousAt (fun t : ℝ => |t| * C) 0 := by fun_prop
  have ht : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| * C < 1 :=
    hcont.eventually (gt_mem_nhds (show |(0 : ℝ)| * C < 1 by simp))
  filter_upwards [ht] with t ht
  have hm : Measurable (fun ω => 1 + t * S ω) := measurable_const.add (measurable_const.mul hS)
  rw [scoreTilt, integral_withDensity_ofReal_eq hm
    (one_add_mul_nonneg_of_abs_le hb ht.le)]
  have heq : (fun ω => (1 + t * S ω) * H ω) = fun ω => H ω + t * (H ω * S ω) := by
    funext ω
    ring
  rw [heq, integral_add hH (hHS.const_mul t), integral_const_mul]

/-- Along every bounded score submodel, the derivative is the mean product of the score and
the normalized, centered, tilted augmented contrast. -/
theorem hasDerivAt_weightedRegressionFunctional (hW : Measurable W) (hA : Measurable A)
    (hY : ∀ a, Measurable (Y a)) (hYi : ∀ a, Integrable (Y a) μ)
    (hps : IsPropensityScore μ A W e) (hreg : IsOutcomeRegression μ A W (obsOutcome A Y) m)
    (hmi : ∀ a, MeanIgnorable μ A W Y a) (hov : StrictOverlapAE e (μ.map W) ε)
    (hh : Measurable h) {C : ℝ} (hb : ∀ w, |h w| ≤ C)
    (hp : 0 < ∫ ω, h (W ω) ∂μ) {s : 𝒲 × Bool × ℝ → ℝ}
    (hs : IsBoundedScore μ (obsData A Y W) s) :
    HasDerivAt (fun t => weightedRegressionFunctional A Y W h
        (scoreTilt μ (fun ω => s (obsData A Y W ω)) t))
      (∫ ω, weightedEffectEIF e m h (tiltedAte μ W Y h) (∫ z, h (W z) ∂μ)
        (obsData A Y W ω) * s (obsData A Y W ω) ∂μ) 0 := by
  let S : Ω → ℝ := fun ω => s (obsData A Y W ω)
  let H : Ω → ℝ := h ∘ W
  let p : ℝ := ∫ ω, H ω ∂μ
  let ψ := tiltedAte μ W Y h
  have hSm : Measurable S := hs.1.comp (measurable_obsData hW hA hY)
  have hSb := fun ω => hs.2.1.choose_spec (obsData A Y W ω)
  have hSn := ae_of_all μ (fun ω => by simpa [S, Real.norm_eq_abs] using hSb ω)
  have hHm : Measurable H := hh.comp hW
  have hHn := ae_of_all μ (fun ω => by simpa [H, Real.norm_eq_abs] using hb (W ω))
  have hHI := Integrable.of_bound hHm.aestronglyMeasurable C hHn
  have hpos := le_armProb_of_ae (hov.ae_comp hW.aemeasurable)
  have hn := fun a => (hpos a).mono fun _ ha => (hov.1.trans_le ha).ne'
  have hE (a : Bool) : ∀ᵐ ω ∂μ, ε ≤ armProb e a (W ω) ∧ armProb e a (W ω) ≤ 1 := by
    filter_upwards [hpos a, hps.ae_mem_Icc hW hA] with ω h₁ h₂
    exact ⟨h₁, by cases a <;> simp only [armProb_true, armProb_false] <;> linarith [h₂.1, h₂.2]⟩
  have hd (a : Bool) :
      HasDerivAt (fun t => regressionFunctional (scoreTilt μ S t)
        (arm A a) W (fun ω => H ω * obsOutcome A Y ω))
        (∫ ω, (H ω * aipwScore e m a (obsData A Y W ω)) * S ω ∂μ) 0 := by
    have hmi' := hreg.ae_eq_condExp hW hA hYi hps a (hmi a)
      ((hpos a).mono fun _ ha => hov.1.trans_le ha)
    have hmI : Integrable (fun ω => m a (W ω)) μ := integrable_condExp.congr hmi'.symm
    have hd' := hasDerivAt_regressionFunctional (measurable_arm hA a) hW
      ((integrable_obsOutcome hA hYi).bdd_mul hHm.aestronglyMeasurable hHn)
      (measurable_armProb hps.1 a) (hh.mul (hreg.1 a))
      (condExp_arm_boolToReal hW hA hps a)
      (weighted_regression_numerator hW hA hYi hps hreg hmi hov hh hb a)
      (hmI.bdd_mul hHm.aestronglyMeasurable hHn) hov.1 (hE a) hSm hSb hs.2.2 0
    convert hd' using 1
    apply integral_congr_ae
    filter_upwards [hn a] with ω hw
    rw [aipwScore_eq a hw, armIndicator_obsData, respInd_eq_boolToReal]
    simp only [H, obsData, Function.comp_apply, sub_zero, div_eq_mul_inv, Pi.mul_apply]
    ring
  have hscoreI (a : Bool) :
      Integrable (fun ω => (H ω * aipwScore e m a (obsData A Y W ω)) * S ω) μ := by
    have hi := integrable_armEIF hW hA hYi hps hreg a (hmi a) hov.1 (hpos a) 0
    simp only [armEIF, sub_zero] at hi
    exact (hi.bdd_mul hHm.aestronglyMeasurable hHn).mul_bdd hSm.aestronglyMeasurable hSn
  have hHS := hHI.mul_bdd hSm.aestronglyMeasurable hSn
  have hzero : scoreTilt μ S 0 = μ := by simp [scoreTilt]
  let N : ℝ → ℝ := fun t =>
    regressionFunctional (scoreTilt μ S t) (arm A true) W (fun ω => H ω * obsOutcome A Y ω) -
    regressionFunctional (scoreTilt μ S t) (arm A false) W (fun ω => H ω * obsOutcome A Y ω)
  have hN0 : N 0 = ψ * p := by
    have heq := weightedRegressionFunctional_eq_tiltedAte hW hA hYi hps hreg hmi hov hh hb hp
    apply (div_eq_iff hp.ne').mp
    simpa only [N, hzero, weightedRegressionFunctional, H, p, ψ, Function.comp_apply] using heq
  have hd' := ((hd true).sub (hd false)).div (hasDerivAt_tiltMean hHI hSm hSb)
    (by rw [hzero]; exact hp.ne')
  change HasDerivAt _ (((_ - _) * (∫ ω, H ω ∂scoreTilt μ S 0) -
    N 0 * _) / (∫ ω, H ω ∂scoreTilt μ S 0) ^ 2) 0 at hd'
  rw [hzero, hN0, ← integral_sub (hscoreI true) (hscoreI false)] at hd'
  convert hd' using 1
  · rfl
  change (∫ ω, weightedEffectEIF e m h ψ p (obsData A Y W ω) * S ω ∂μ) = _
  have hp' : p ≠ 0 := hp.ne'
  have heq (x y : ℝ) : (x * p - ψ * p * y) / p ^ 2 = (x - ψ * y) / p := by
    field_simp [hp']
  rw [heq, div_eq_inv_mul, ← integral_const_mul ψ, ← integral_sub
    (f := fun ω => H ω * aipwScore e m true (obsData A Y W ω) * S ω -
      H ω * aipwScore e m false (obsData A Y W ω) * S ω)
    ((hscoreI true).sub (hscoreI false)) (hHS.const_mul ψ), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [weightedEffectEIF, ateEIF, obsData, H, Function.comp_apply, div_eq_mul_inv]
  ring

/-- Under indicator ignorability, conditional potential outcome variances are the regressions
of squared observed residuals in their respective arms. -/
theorem isOutcomeRegression_sq_of_indicatorIgnorable (hW : Measurable W) (hA : Measurable A)
    (hY : ∀ a, Measurable (Y a)) (hY2 : ∀ a, MemLp (Y a) 2 μ)
    (hps : IsPropensityScore μ A W e) (hreg : IsOutcomeRegression μ A W (obsOutcome A Y) m)
    (hign : IndicatorIgnorable μ A W Y) (hov : OverlapAE e (μ.map W))
    {v : Bool → 𝒲 → ℝ} (hvm : ∀ a, Measurable (v a))
    (hv : ∀ a, μ[fun ω => (Y a ω - m a (W ω)) ^ 2 | MeasurableSpace.comap W inferInstance]
      =ᵐ[μ] fun ω => v a (W ω)) :
    IsOutcomeRegression μ A W (fun ω => (obsOutcome A Y ω - m (A ω) (W ω)) ^ 2) v := by
  let WA := fun ω => (W ω, A ω)
  let mWA := MeasurableSpace.comap WA inferInstance
  let f (a : Bool) (ω : Ω) := (Y a ω - m a (W ω)) ^ 2
  let T := A ⁻¹' ({true} : Set Bool)
  have hWA : mWA ≤ mΩ := (hW.prodMk hA).comap_le
  have hTm : MeasurableSet[mWA] T :=
    (measurable_snd.comp (comap_measurable WA)) (measurableSet_singleton true)
  have hYi := fun a => (hY2 a).integrable one_le_two
  have hi (a : Bool) : Integrable (f a) μ := by
    have hm := hreg.ae_eq_condExp hW hA hYi hps a
      (hign.meanIgnorable hW hA hY a (hYi a)) (armProb_pos_of_ae (hov.ae_comp hW.aemeasurable) a)
    exact ((hY2 a).sub (((hY2 a).condExp one_le_two).ae_eq hm.symm)).integrable_sq
  have heq (a : Bool) : μ[f a | mWA] =ᵐ[μ] fun ω => v a (W ω) := by
    let g (q : 𝒲 × (ℝ × ℝ)) := ((if a then q.2.2 else q.2.1) - m a q.1) ^ 2
    have hgm : Measurable g := by
      cases a
      · exact (measurable_snd.fst.sub ((hreg.1 false).comp measurable_fst)).pow_const 2
      · exact (measurable_snd.snd.sub ((hreg.1 true).comp measurable_fst)).pow_const 2
    have hg : (fun ω => g (W ω, potentialPair Y ω)) = f a := by
      funext ω
      cases a <;> rfl
    have hc := hign.condExp_comp_eq hW hA hY hgm (by rw [hg]; exact hi a)
    rw [hg] at hc
    exact hc.trans (hv a)
  have hsplit : (fun ω => (obsOutcome A Y ω - m (A ω) (W ω)) ^ 2) =
      T.indicator (f true) + Tᶜ.indicator (f false) := by
    funext ω
    cases ha : A ω <;> simp [T, ha, f, obsOutcome]
  refine ⟨hvm, ?_⟩
  rw [hsplit]
  filter_upwards [condExp_add ((hi true).indicator (hWA _ hTm))
    ((hi false).indicator (hWA _ hTm.compl)) mWA,
    condExp_indicator (hi true) hTm, condExp_indicator (hi false) hTm.compl,
    heq true, heq false] with ω hadd ht hf ht' hf'
  rw [hadd, Pi.add_apply, ht, hf]
  cases ha : A ω <;> simp [T, ha, ht', hf']

/-- The conditional second moment of an inverse probability weighted residual is the arm
variance divided by its propensity. -/
private theorem condExp_weightedResidual_sq_tilt (hW : Measurable W) (hA : Measurable A)
    (hps : IsPropensityScore μ A W e) (hreg : IsOutcomeRegression μ A W (obsOutcome A Y) m)
    (hYo2 : MemLp (obsOutcome A Y) 2 μ) {v : Bool → 𝒲 → ℝ}
    (hv : IsOutcomeRegression μ A W (fun ω => (obsOutcome A Y ω - m (A ω) (W ω)) ^ 2) v)
    (a : Bool) (hε : 0 < ε) (ha : ∀ᵐ ω ∂μ, ε ≤ armProb e a (W ω)) :
    μ[fun ω => weightedResidual A Y W e m a ω ^ 2 | MeasurableSpace.comap W inferInstance] =ᵐ[μ]
      fun ω => v a (W ω) / armProb e a (W ω) := by
  let WA := fun ω => (W ω, A ω)
  let mWA := MeasurableSpace.comap WA inferInstance
  let mW := MeasurableSpace.comap W inferInstance
  have hWA : mWA ≤ mΩ := (hW.prodMk hA).comap_le
  have hle : mW ≤ mWA := (measurable_fst.comp (comap_measurable WA)).comap_le
  let K : Ω → ℝ := fun ω => respInd (arm A a) ω / armProb e a (W ω)
  have hK : StronglyMeasurable[mWA] K := stronglyMeasurable_respInd_div hps.1 a
  have hKb : ∀ᵐ ω ∂μ, ‖K ω ^ 2‖ ≤ ε⁻¹ ^ 2 := by
    filter_upwards [norm_respInd_div_le (A := A) hε ha] with ω hw
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  let L : Ω → ℝ := fun ω => v a (W ω) / armProb e a (W ω) ^ 2
  have hL : StronglyMeasurable[mW] L :=
    (((hv.1 a).comp (comap_measurable W)).div
      (((measurable_armProb hps.1 a).comp (comap_measurable W)).pow_const 2)).stronglyMeasurable
  let r : Ω → ℝ := fun ω => (obsOutcome A Y ω - m (A ω) (W ω)) ^ 2
  have hri : Integrable r μ :=
    (hYo2.sub ((hYo2.condExp one_le_two).ae_eq hreg.2)).integrable_sq
  have hvi : Integrable (fun ω => v (A ω) (W ω)) μ := integrable_condExp.congr hv.2
  have hKprod (ω : Ω) : K ω ^ 2 * v (A ω) (W ω) = L ω * respInd (arm A a) ω := by
    simp only [K, L, respInd_arm_apply]
    split_ifs with hω
    · rw [hω]
      ring
    · simp
  have hLi : Integrable (L * respInd (arm A a)) μ :=
    (hvi.bdd_mul ((hK.pow 2).mono hWA).aestronglyMeasurable hKb).congr
      (ae_of_all _ hKprod)
  have hinner : μ[fun ω => weightedResidual A Y W e m a ω ^ 2 | mWA] =ᵐ[μ]
      L * respInd (arm A a) := by
    have heq : (fun ω => weightedResidual A Y W e m a ω ^ 2) = fun ω => K ω ^ 2 * r ω := by
      funext ω
      rw [weightedResidual_eq]
      dsimp [K, r]
      ring
    rw [heq]
    filter_upwards [scaled_condExp (hK.pow 2) hWA hri hKb, hv.2] with ω hc hv'
    exact hc.trans (by rw [hv']; exact hKprod ω)
  calc
    _ =ᵐ[μ] μ[μ[fun ω => weightedResidual A Y W e m a ω ^ 2 | mWA] | mW] :=
      (condExp_condExp_of_le hle hWA).symm
    _ =ᵐ[μ] μ[L * respInd (arm A a) | mW] := condExp_congr_ae hinner
    _ =ᵐ[μ] _ := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hL hLi
        (integrable_respInd (measurable_arm hA a)), hps.condExp_arm hW hA a, ha] with ω h₁ h₂ h₃
      rw [h₁, Pi.mul_apply, h₂]
      dsimp [L]
      field_simp [(hε.trans_le h₃).ne']

/-- The second moment for a fixed tilt includes residual variance and the dispersion around
the tilted effect of the conditional average effects. -/
noncomputable def weightedEffectEfficiencyVariance (μ : Measure Ω) (W : Ω → 𝒲)
    (Y : Bool → Ω → ℝ) (e : 𝒲 → ℝ) (v : Bool → 𝒲 → ℝ) (h : 𝒲 → ℝ) : ℝ :=
  (∫ ω, h (W ω) ^ 2 * (v true (W ω) / e (W ω) + v false (W ω) / (1 - e (W ω))) +
    h (W ω) ^ 2 * (cate μ W Y ω - tiltedAte μ W Y h) ^ 2 ∂μ) / (∫ ω, h (W ω) ∂μ) ^ 2

/-- The tilted influence function is centered and square integrable, with second moment equal
to the sum of the conditional residual and effect heterogeneity contributions. -/
theorem weightedEffectEIF_moments (hW : Measurable W) (hA : Measurable A)
    (hY : ∀ a, Measurable (Y a)) (hY2 : ∀ a, MemLp (Y a) 2 μ)
    (hps : IsPropensityScore μ A W e) (hreg : IsOutcomeRegression μ A W (obsOutcome A Y) m)
    {v : Bool → 𝒲 → ℝ}
    (hv : IsOutcomeRegression μ A W (fun ω => (obsOutcome A Y ω - m (A ω) (W ω)) ^ 2) v)
    (hmi : ∀ a, MeanIgnorable μ A W Y a) (hov : StrictOverlapAE e (μ.map W) ε)
    (hh : Measurable h) {C : ℝ} (hb : ∀ w, |h w| ≤ C) (hp : 0 < ∫ ω, h (W ω) ∂μ) :
    let φ := weightedEffectEIF e m h (tiltedAte μ W Y h) (∫ ω, h (W ω) ∂μ)
    MemLp (fun ω => φ (obsData A Y W ω)) 2 μ ∧
      (∫ ω, φ (obsData A Y W ω) ∂μ) = 0 ∧
      (∫ ω, φ (obsData A Y W ω) ^ 2 ∂μ) = weightedEffectEfficiencyVariance μ W Y e v h := by
  let H : Ω → ℝ := fun ω => h (W ω)
  let ψ := tiltedAte μ W Y h
  let p := ∫ ω, H ω ∂μ
  let U (a : Bool) := weightedResidual A Y W e m a
  let R (a : Bool) (ω : Ω) := H ω * U a ω
  let b : 𝒲 → ℝ := fun w => m true w - m false w - ψ
  let B : Ω → ℝ := fun ω => H ω * b (W ω)
  let Q : Ω → ℝ := fun ω => R true ω + -R false ω + B ω
  have hhm : AEStronglyMeasurable H μ := (hh.comp hW).aestronglyMeasurable
  have hHb : ∀ᵐ ω ∂μ, ‖H ω‖ ≤ C := ae_of_all _ fun ω => by simpa [H, Real.norm_eq_abs] using hb _
  have hHtop : MemLp H ⊤ μ := memLp_top_of_bound hhm C hHb
  have hH2 : MemLp H 2 μ := MemLp.of_bound hhm C hHb
  have hHi := hH2.integrable one_le_two
  have hYI := fun a => (hY2 a).integrable one_le_two
  have hYo := memLp_obsOutcome hA hY hY2
  have hmA := (hYo.condExp one_le_two).ae_eq hreg.2
  have hpos := le_armProb_of_ae (hov.ae_comp hW.aemeasurable)
  have hpos' := fun a => (hpos a).mono fun _ hp' => hov.1.trans_le hp'
  have hm (a : Bool) : MemLp (fun ω => m a (W ω)) 2 μ :=
    ((hY2 a).condExp one_le_two).ae_eq (hreg.ae_eq_condExp hW hA hYI hps a (hmi a) (hpos' a)).symm
  have hU (a : Bool) : MemLp (U a) 2 μ :=
    memLp_weightedResidual hA hW hps.1 (hreg.1 a) hYo (hm a) hov.1 (hpos a)
  have hR (a : Bool) : MemLp (R a) 2 μ := hHtop.mul (hU a)
  have hb2 : MemLp (fun ω => b (W ω)) 2 μ := ((hm true).sub (hm false)).sub (memLp_const ψ)
  have hB : MemLp B 2 μ := hHtop.mul hb2
  have hQ : MemLp Q 2 μ := ((hR true).add (hR false).neg).add hB
  have hφ : (fun ω => p⁻¹ * Q ω) =ᵐ[μ] fun ω =>
      weightedEffectEIF e m h ψ p (obsData A Y W ω) := by
    filter_upwards [hpos' true, hpos' false] with ω h₁ h₀
    rw [weightedEffectEIF, ateEIF_obsData_eq ψ h₁.ne' h₀.ne']
    simp only [R, B, Q, b, H, U, obsData, div_eq_mul_inv]
    ring
  have hcate := hreg.sub_ae_eq_cate hW hA hYI hps hmi hov.overlapAE
  have hBc : B =ᵐ[μ] fun ω => H ω * (cate μ W Y ω - ψ) :=
    hcate.mono fun ω hw => by simp only [B, b, hw]
  have hB0 : ∫ ω, B ω ∂μ = 0 := by
    let D := indivEffect Y
    have hD : Integrable D μ := integrable_indivEffect (hYI true) (hYI false)
    have hHD : Integrable (fun ω => H ω * D ω) μ := hD.bdd_mul hhm hHb
    have hC : Integrable (fun ω => H ω * cate μ W Y ω) μ :=
      (integrable_condExp (f := D)).bdd_mul hhm hHb
    have hψ : ψ = (∫ ω, H ω * cate μ W Y ω ∂μ) / p :=
      tiltedAte_eq_integral_cate hW hh hD hHD hp
    have hp' : p ≠ 0 := hp.ne'
    rw [integral_congr_ae hBc]
    simp only [mul_sub]
    rw [integral_sub hC (hHi.mul_const ψ), integral_mul_const, hψ]
    change _ - p * (_ / p) = _
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hp', sub_self]
  have hr0 (a : Bool) : ∫ ω, R a ω ∂μ = 0 := by
    have hr := integral_weightedResidual_mul_eq_zero hW hA hps.1 hreg
      (hYo.integrable one_le_two) a hov.1 (hpos a) hh (hYo.integrable_mul hH2)
      (hmA.integrable_mul hH2)
    simpa only [R, H, U, mul_comm (h (W _))] using hr
  have hQ0 : ∫ ω, Q ω ∂μ = 0 := by
    change (∫ ω, (R true + -R false) ω + B ω ∂μ) = 0
    rw [integral_add ((hR true).integrable one_le_two |>.add ((hR false).integrable one_le_two).neg)
      (hB.integrable one_le_two), integral_add' ((hR true).integrable one_le_two)
      ((hR false).integrable one_le_two).neg, integral_neg', hr0 true, hr0 false, hB0]
    simp
  refine ⟨(hQ.const_mul _).ae_eq hφ, ?_, ?_⟩
  · rw [← integral_congr_ae hφ, integral_const_mul, hQ0, mul_zero]
  have hcross (a : Bool) : ∫ ω, R a ω * B ω ∂μ = 0 := by
    let k : 𝒲 → ℝ := fun w => h w * (h w * b w)
    have hkm : Measurable k := hh.mul (hh.mul (((hreg.1 true).sub (hreg.1 false)).sub_const ψ))
    have hk2 : MemLp (fun ω => k (W ω)) 2 μ := hHtop.mul hB
    have hcross := integral_weightedResidual_mul_eq_zero hW hA hps.1 hreg
      (hYo.integrable one_le_two) a hov.1 (hpos a) hkm (hYo.integrable_mul hk2)
      (hmA.integrable_mul hk2)
    rw [← hcross]
    congr 1
    funext ω
    simp only [R, U, B, H, k]
    ring
  let D : Ω → ℝ := fun ω => R true ω + -R false ω
  have hD : MemLp D 2 μ := (hR true).add (hR false).neg
  have hDB : ∫ ω, D ω * B ω ∂μ = 0 := by
    have heq : (fun ω => D ω * B ω) = fun ω => R true ω * B ω - R false ω * B ω := by
      funext ω
      dsimp [D]
      ring
    rw [heq, integral_sub (f := fun ω => R true ω * B ω) (g := fun ω => R false ω * B ω)
      ((hR true).integrable_mul hB) ((hR false).integrable_mul hB),
      hcross true, hcross false, sub_self]
  have hRR : ∫ ω, R true ω * -R false ω ∂μ = 0 := by
    have hz : (fun ω => R true ω * -R false ω) = 0 := by
      funext ω
      have hzero := weightedResidual_true_mul_false (A := A) (Y := Y) (W := W) (e := e) (m := m) ω
      simp only [R, U, Pi.zero_apply]
      calc
        _ = -(H ω ^ 2 * (U true ω * U false ω)) := by dsimp [U]; ring
        _ = 0 := by rw [show U true ω * U false ω = 0 from hzero]; simp
    rw [hz]
    exact integral_zero _ _
  have hQs : (∫ ω, Q ω ^ 2 ∂μ) =
      (∫ ω, R true ω ^ 2 ∂μ) + (∫ ω, R false ω ^ 2 ∂μ) + ∫ ω, B ω ^ 2 ∂μ := by
    change (∫ ω, (D ω + B ω) ^ 2 ∂μ) = _
    rw [integral_add_sq_of_integral_mul_eq_zero hD hB hDB]
    congr 1
    change (∫ ω, (R true ω + (-R false) ω) ^ 2 ∂μ) = _
    rw [integral_add_sq_of_integral_mul_eq_zero (hR true) (hR false).neg hRR]
    simp only [Pi.neg_apply, neg_sq]
  let V (a : Bool) (ω : Ω) := H ω ^ 2 * (v a (W ω) / armProb e a (W ω))
  have hRV (a : Bool) : Integrable (V a) μ ∧
      (∫ ω, R a ω ^ 2 ∂μ) = ∫ ω, V a ω ∂μ := by
    have hcond := condExp_weightedResidual_sq_tilt hW hA hps hreg hYo hv a hov.1 (hpos a)
    have heq : μ[fun ω => R a ω ^ 2 | MeasurableSpace.comap W inferInstance] =ᵐ[μ] V a := by
      have hR' : (fun ω => R a ω ^ 2) = fun ω => H ω ^ 2 * U a ω ^ 2 := by
        funext ω
        exact mul_pow _ _ _
      have hHB : ∀ᵐ ω ∂μ, ‖H ω ^ 2‖ ≤ C ^ 2 := by
        filter_upwards [hHb] with ω hw
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hw 2
      have hHsm : StronglyMeasurable[MeasurableSpace.comap W inferInstance] H :=
        (hh.comp (comap_measurable W)).stronglyMeasurable
      rw [hR']
      filter_upwards [scaled_condExp (hHsm.pow 2) hW.comap_le (hU a).integrable_sq hHB,
        hcond] with ω hc hv'
      have he := congrArg (fun z => H ω ^ 2 * z) hv'
      exact hc.trans (by simpa only [U, V, Pi.pow_apply] using he)
    exact ⟨integrable_condExp.congr heq, (integral_condExp hW.comap_le).symm.trans
      (integral_congr_ae heq)⟩
  change (∫ ω, weightedEffectEIF e m h ψ p (obsData A Y W ω) ^ 2 ∂μ) = _
  have hφsq := hφ.mono fun ω hw => congrArg (fun z : ℝ => z ^ 2) hw
  rw [← integral_congr_ae hφsq]
  simp only [mul_pow]
  rw [integral_const_mul, hQs, (hRV true).2, (hRV false).2,
    ← integral_add (hRV true).1 (hRV false).1,
    ← integral_add (f := fun ω => V true ω + V false ω)
      ((hRV true).1.add (hRV false).1) hB.integrable_sq]
  unfold weightedEffectEfficiencyVariance
  rw [div_eq_inv_mul, inv_pow]
  congr 1
  apply integral_congr_ae
  filter_upwards [hBc] with ω hw
  simp only [V, H, armProb_true, armProb_false] at hw ⊢
  rw [hw]
  ring

/-- The Cramér Rao bounds for the fixed tilt over bounded score submodels with positive
information. -/
def weightedEffectSubmodelBounds (μ : Measure Ω) (A : Ω → Bool) (Y : Bool → Ω → ℝ)
    (W : Ω → 𝒲) (h : 𝒲 → ℝ) : Set ℝ :=
  {r | ∃ s, IsBoundedScore μ (obsData A Y W) s ∧
    0 < ∫ ω, s (obsData A Y W ω) ^ 2 ∂μ ∧
    ∃ d, HasDerivAt (fun t => weightedRegressionFunctional A Y W h
      (scoreTilt μ (fun ω => s (obsData A Y W ω)) t)) d 0 ∧
      r = d ^ 2 / ∫ ω, s (obsData A Y W ω) ^ 2 ∂μ}

private theorem exists_positive_information (hW : Measurable W) (hA : Measurable A)
    (hY : ∀ a, Measurable (Y a))
    (hps : IsPropensityScore μ A W e) (hov : StrictOverlapAE e (μ.map W) ε) :
    ∃ s, IsBoundedScore μ (obsData A Y W) s ∧ 0 < ∫ ω, s (obsData A Y W ω) ^ 2 ∂μ := by
  have hpos := le_armProb_of_ae (hov.ae_comp hW.aemeasurable)
  have ha (a : Bool) : 0 < μ.real (A ⁻¹' {a}) := by
    have hi : Integrable (fun ω => armProb e a (W ω)) μ :=
      integrable_condExp.congr (hps.condExp_arm hW hA a)
    have hle := integral_mono_ae (integrable_const (μ := μ) ε) hi (hpos a)
    rw [integral_const, probReal_univ, one_smul, integral_armProb_comp hW hA hps a] at hle
    exact hov.1.trans_le hle
  let p := μ.real (A ⁻¹' {true})
  have hp : 0 < p := ha true
  have hp' : p < 1 := by
    have h := ha false
    rw [measureReal_false_eq_one_sub hA] at h
    exact sub_pos.mp h
  let s : 𝒲 × Bool × ℝ → ℝ := fun z => armIndicator true z - p
  have hss : ∀ ω, s (obsData A Y W ω) = respInd A ω - p := by
    intro ω
    change armIndicator true (obsData A Y W ω) - p = _
    rw [armIndicator_obsData, arm_true]
  have hs : IsBoundedScore μ (obsData A Y W) s := by
    refine ⟨(measurable_armIndicator true).sub_const p, ⟨1 + |p|, fun z => ?_⟩, ?_⟩
    · have hz : |armIndicator true z| ≤ 1 := by unfold armIndicator; split_ifs <;> norm_num
      exact (abs_sub _ _).trans (add_le_add hz le_rfl)
    · simp only [hss]
      have hmean := integral_armProb_comp hW hA hps true
      simp only [armProb_true] at hmean
      rw [integral_sub (integrable_respInd hA) (integrable_const _),
        ← integral_condExp (f := respInd A) hW.comap_le, integral_congr_ae hps.2,
        hmean, integral_const, probReal_univ, one_smul]
      exact sub_self _
  have hsq := (hs.memLp (measurable_obsData hW hA hY) 2).integrable_sq
  have hsupport : Function.support (fun ω => s (obsData A Y W ω) ^ 2) = Set.univ := by
    ext ω
    simp only [Function.mem_support, hss, Set.mem_univ, iff_true]
    apply pow_ne_zero
    rw [respInd_apply]
    split_ifs
    · exact (sub_pos.mpr hp').ne'
    · exact (sub_neg.mpr hp).ne
  exact ⟨s, hs, (integral_pos_iff_support_of_nonneg (fun ω => sq_nonneg _) hsq).mpr
    (by rw [hsupport, measure_univ]; exact zero_lt_one)⟩

/-- The least upper bound of the bounded score submodel bounds is the variance of the
normalized tilted influence function. The formula includes a zero variance bound. -/
theorem isLUB_submodelBounds_weightedEffect (hW : Measurable W) (hA : Measurable A)
    (hY : ∀ a, Measurable (Y a)) (hY2 : ∀ a, MemLp (Y a) 2 μ)
    (hps : IsPropensityScore μ A W e) (hreg : IsOutcomeRegression μ A W (obsOutcome A Y) m)
    {v : Bool → 𝒲 → ℝ}
    (hv : IsOutcomeRegression μ A W (fun ω => (obsOutcome A Y ω - m (A ω) (W ω)) ^ 2) v)
    (hmi : ∀ a, MeanIgnorable μ A W Y a) (hov : StrictOverlapAE e (μ.map W) ε)
    (hh : Measurable h) {C : ℝ} (hb : ∀ w, |h w| ≤ C) (hp : 0 < ∫ ω, h (W ω) ∂μ) :
    IsLUB (weightedEffectSubmodelBounds μ A Y W h)
      (weightedEffectEfficiencyVariance μ W Y e v h) := by
  let O := obsData A Y W
  let φ := weightedEffectEIF e m h (tiltedAte μ W Y h) (∫ ω, h (W ω) ∂μ)
  obtain ⟨hφ2, hφ0, hV⟩ := weightedEffectEIF_moments hW hA hY hY2 hps hreg hv hmi hov hh hb hp
  have hφm : Measurable φ :=
    ((hh.comp measurable_fst).mul (measurable_ateEIF hps.1 hreg.1 _)).div_const _
  have hO := measurable_obsData hW hA hY
  have hYi := fun a => (hY2 a).integrable one_le_two
  have hd := fun s (hs : IsBoundedScore μ O s) =>
    hasDerivAt_weightedRegressionFunctional hW hA hY hYi hps hreg hmi hov hh hb hp hs
  have hset : weightedEffectSubmodelBounds μ A Y W h = submodelBounds μ O φ := by
    ext r
    constructor
    · rintro ⟨s, hs, hi, d, hds, rfl⟩
      exact ⟨s, hs, hi, by rw [hds.unique (hd s hs)]⟩
    · rintro ⟨s, hs, hi, rfl⟩
      exact ⟨s, hs, hi, _, hd s hs, rfl⟩
  rw [hset, ← hV]
  have hn : 0 ≤ ∫ ω, φ (O ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  rcases hn.eq_or_lt with hz | hz
  · change 0 = (∫ ω, φ (O ω) ^ 2 ∂μ) at hz
    rw [← hz]
    have hsq : (fun ω => φ (O ω) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (φ (O ω))) hφ2.integrable_sq).mp hz.symm
    have hmul (s : 𝒲 × Bool × ℝ → ℝ) : ∫ ω, φ (O ω) * s (O ω) ∂μ = 0 := by
      have heq : (fun ω => φ (O ω) * s (O ω)) =ᵐ[μ] fun _ => 0 := by
        filter_upwards [hsq] with ω hw
        have hzero : φ (O ω) = 0 := by simpa using hw
        simp [hzero]
      rw [integral_congr_ae heq, integral_zero]
    refine ⟨?_, fun b hb' => ?_⟩
    · rintro r ⟨s, _, _, rfl⟩
      simp [hmul s]
    · obtain ⟨s, hs, hi⟩ := exists_positive_information hW hA hY hps hov
      exact hb' ⟨s, hs, hi, by simp [hmul s]⟩
  · exact isLUB_submodelBounds hO hφm hφ2 hφ0 hz

end CausalInference.Efficiency
