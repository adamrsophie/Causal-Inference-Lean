/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedMomentOrderBoundary
public import CausalInference.PopulationAdjustment.WeightedMomentOrderEffectiveSize

/-!
# The weighted arm mean of the coin trial under first moments of the tilts

The coin trial over a feature law `lam` (`sharpInstTrial`) with the outcome `Y(a) = f a X`. With
the population dual minimizer `β*` and the moment generating function of `lam` finite on a ball
around `β*`:

* for every measurable outcome with `(1 + |f a|) exp(βᵀ(y - t))` integrable near `β*`, the
  weighted arm mean converges in probability to `E[f a w*] / E[w*]`,
  `w* = exp(β*ᵀ(X - t))` (`momentOrderInst_tendstoInMeasure_of_mgf`);
* for an affine outcome `f a x = c + dᵀx`, it is consistent for `c + dᵀt`
  (`momentOrderInst_consistent_of_mgf`), by the balance `E[(X - t) w*] = 0`.

Neither a norm moment `E[exp(s ‖X - t‖)] < ∞` nor a second moment of `w*` is assumed.

**The exponential law at every target.** For the standard exponential law
(`momentOrderExpLaw`) and every `t > 0`, `β* = 1 - 1/t` and the moment generating function is
finite for `β < 1`, hence on the ball of radius `1/(2t)` around `β*`
(`integrable_exp_momentOrderExpLaw_of_le`). So, for every `t > 0`, including `t ≥ 2` where the
population weight has an infinite second moment (`integrable_sq_tilt_expMeasure_iff`):

* the sample dual minimizer converges in probability to `1 - 1/t`
  (`momentOrderExpLaw_tendstoInMeasure_dualMinimizer`);
* for every outcome with `|f a x| ≤ C exp(κ |x|)` and `κ < 1/t`, the weighted arm mean converges
  in probability to `E[f a w*] / E[w*]` (`momentOrderExpLaw_tendstoInMeasure_of_growth`); in
  particular for bounded outcomes (`momentOrderExpLaw_tendstoInMeasure_of_bounded`) and for
  `|f a x| ≤ C (1 + |x|)` (`momentOrderExpLaw_tendstoInMeasure_of_linear`);
* for `Y(true) = 1 + 2X` the weighted arm mean is consistent for `1 + 2t`
  (`momentOrderExpLaw_consistent_sharpInstOutcome`).

## Main results

* `exists_margin_sharpInst`, `tiltArmMean_sharpInstTrial`,
  `momentOrderInst_tendstoInMeasure_of_mgf`, `momentOrderInst_consistent_of_mgf`.
* `integrable_exp_momentOrderExpLaw_of_le`, `momentOrderExpLaw_tendstoInMeasure_dualMinimizer`,
  `momentOrderExpLaw_tendstoInMeasure_of_growth`, `momentOrderExpLaw_tendstoInMeasure_of_bounded`,
  `momentOrderExpLaw_tendstoInMeasure_of_linear`,
  `momentOrderExpLaw_consistent_sharpInstOutcome`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

namespace CausalInference

namespace PopulationAdjustment

open PointTreatment IndirectComparison EffectMeasure

variable {p : ℕ} {lam : Measure (Fin p → ℝ)} {f : Bool → (Fin p → ℝ) → ℝ}

/-! ### The coin trial -/

section CoinTrial

/-- The individual data law of the coin trial is the image of `lam × halfLaw` under the record
map. -/
theorem ipdLaw_sharpInstTrial :
    (sharpInstTrial lam f).ipdLaw = (lam.prod halfLaw).map (sharpInstRecord lam f) := rfl

/-- The record law of the coin trial maps to the feature law under the covariate. -/
theorem map_fst_sharpInstSample [IsProbabilityMeasure lam] (hf : ∀ a, Measurable (f a)) :
    ((sharpInstLaw lam f).map (sharpInstSample lam f 0)).map
      (fun z : (Fin p → ℝ) × Bool × ℝ => id z.1) = lam := by
  rw [map_sharpInstSample hf 0, ipdLaw_sharpInstTrial,
    Measure.map_map (g := fun z : (Fin p → ℝ) × Bool × ℝ => id z.1)
      (measurable_id.comp measurable_fst) (measurable_sharpInstRecord hf)]
  change (lam.prod halfLaw).map Prod.fst = lam
  rw [Measure.map_fst_prod, measure_univ, one_smul]

/-- **The margin condition for the records of the coin trial** from the interior condition for
the feature law. -/
theorem exists_margin_sharpInst [IsProbabilityMeasure lam] (hf : ∀ a, Measurable (f a))
    {t : Fin p → ℝ} (hint : t ∈ interior (closedConvexHull ℝ lam.support)) :
    ∃ δ, 0 < δ ∧ ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ ((sharpInstLaw lam f).map (sharpInstSample lam f 0)).real
        {z | δ ≤ v ⬝ᵥ (id z.1 - t)} := by
  have : IsProbabilityMeasure ((sharpInstLaw lam f).map (sharpInstSample lam f 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sharpInstSample hf 0).aemeasurable).2
      inferInstance
  refine exists_margin_of_mem_interior_map (f := fun z : (Fin p → ℝ) × Bool × ℝ => id z.1)
    (measurable_id.comp measurable_fst) ?_
  rw [map_fst_sharpInstSample hf]; exact hint

/-- Integration of a function of the record against the record law of the coin trial. -/
theorem integral_sharpInstSample [IsProbabilityMeasure lam] (hf : ∀ a, Measurable (f a))
    {F : (Fin p → ℝ) × Bool × ℝ → ℝ} (hF : Measurable F) :
    ∫ z, F z ∂((sharpInstLaw lam f).map (sharpInstSample lam f 0)) =
      ∫ ω, F (sharpInstRecord lam f ω) ∂(lam.prod halfLaw) := by
  rw [map_sharpInstSample hf 0, ipdLaw_sharpInstTrial, integral_map
    (measurable_sharpInstRecord hf).aemeasurable hF.aestronglyMeasurable]

/-- The record of a unit of arm `a` carries the outcome `f a X`. -/
theorem armIndObs_sharpInstRecord (a : Bool) (ω : (Fin p → ℝ) × Bool) (F : ℝ → ℝ) :
    armIndObs a (sharpInstRecord lam f ω) * F (sharpInstRecord lam f ω).2.2 =
      F (f a ω.1) * (if ω.2 = a then 1 else 0) := by
  simp only [sharpInstRecord, armIndObs, Trial.obsOutcome, sharpInstTrial]
  by_cases h : ω.2 = a
  · simp [h]
  · simp [h]

/-- **The tilted arm mean of the coin trial** is the tilted mean of the outcome under the
feature law: `E[f a w] / E[w]`, `w = exp(βᵀ(X - t))`. -/
theorem tiltArmMean_sharpInstTrial [IsProbabilityMeasure lam] (hf : ∀ a, Measurable (f a))
    (t : Fin p → ℝ) (a : Bool) (β : Fin p → ℝ) :
    tiltArmMean ((sharpInstLaw lam f).map (sharpInstSample lam f 0)) id t a β =
      (∫ y, Real.exp (β ⬝ᵥ (y - t)) * f a y ∂lam) / ∫ y, Real.exp (β ⬝ᵥ (y - t)) ∂lam := by
  have hw : Measurable fun z : (Fin p → ℝ) × Bool × ℝ => Real.exp (β ⬝ᵥ (id z.1 - t)) :=
    measurable_exp_dotProduct_sub (measurable_id.comp measurable_fst) t β
  have hq : ∫ b, (if b = a then (1 : ℝ) else 0) ∂halfLaw = 1 / 2 := by
    rw [integral_stratumLaw (fun _ => by norm_num)]
    cases a <;> simp [standardizedRisk]
  have hnum : ∫ z, armIndObs a z * tiltWeight id t 0 β z.1 * z.2.2
      ∂((sharpInstLaw lam f).map (sharpInstSample lam f 0)) =
      (∫ y, Real.exp (β ⬝ᵥ (y - t)) * f a y ∂lam) * (1 / 2) := by
    simp only [tiltWeight, zero_add]
    rw [integral_sharpInstSample (F := fun z => armIndObs a z *
        Real.exp (β ⬝ᵥ (id z.1 - t)) * z.2.2) hf
        (((measurable_armIndObs a).mul hw).mul measurable_snd.snd), ← hq, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    by_cases h : ω.2 = a
    · simp [sharpInstRecord, armIndObs, Trial.obsOutcome, sharpInstTrial, h]
    · simp [sharpInstRecord, armIndObs, Trial.obsOutcome, sharpInstTrial, h]
  have hden : ∫ z, armIndObs a z * tiltWeight id t 0 β z.1
      ∂((sharpInstLaw lam f).map (sharpInstSample lam f 0)) =
      (∫ y, Real.exp (β ⬝ᵥ (y - t)) ∂lam) * (1 / 2) := by
    simp only [tiltWeight, zero_add]
    rw [integral_sharpInstSample (F := fun z => armIndObs a z * Real.exp (β ⬝ᵥ (id z.1 - t)))
      hf ((measurable_armIndObs a).mul hw), ← hq, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    by_cases h : ω.2 = a
    · simp [sharpInstRecord, armIndObs, Trial.obsOutcome, sharpInstTrial, h]
    · simp [sharpInstRecord, armIndObs, Trial.obsOutcome, sharpInstTrial, h]
  rw [tiltArmMean, hnum, hden, mul_div_mul_right _ _ (by norm_num)]

/-- Integrability of a tilt with the outcome of arm `a` transfers from the feature law to the
record law of the coin trial. -/
theorem integrable_sharpInst_of_integrable [IsProbabilityMeasure lam]
    (hf : ∀ a, Measurable (f a)) {t : Fin p → ℝ} (a : Bool) (β : Fin p → ℝ)
    (h : Integrable (fun y => (1 + |f a y|) * Real.exp (β ⬝ᵥ (y - t))) lam) :
    Integrable (fun z : (Fin p → ℝ) × Bool × ℝ =>
      (1 + armIndObs a z * |z.2.2|) * Real.exp (β ⬝ᵥ (id z.1 - t)))
      ((sharpInstLaw lam f).map (sharpInstSample lam f 0)) := by
  have hm : Measurable fun z : (Fin p → ℝ) × Bool × ℝ =>
      (1 + armIndObs a z * |z.2.2|) * Real.exp (β ⬝ᵥ (id z.1 - t)) :=
    (measurable_const.add ((measurable_armIndObs a).mul
      (continuous_abs.measurable.comp measurable_snd.snd))).mul
      (measurable_exp_dotProduct_sub (measurable_id.comp measurable_fst) t β)
  rw [map_sharpInstSample hf 0, ipdLaw_sharpInstTrial, integrable_map_measure
    hm.aestronglyMeasurable (measurable_sharpInstRecord hf).aemeasurable]
  refine (h.comp_fst halfLaw).mono' (hm.comp (measurable_sharpInstRecord hf)).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  have hI : 0 ≤ armIndObs a (sharpInstRecord lam f ω) := by unfold armIndObs; split_ifs <;> simp
  have he := Real.exp_pos (β ⬝ᵥ (ω.1 - t))
  change ‖(1 + armIndObs a (sharpInstRecord lam f ω) * |(sharpInstRecord lam f ω).2.2|) *
    Real.exp (β ⬝ᵥ (ω.1 - t))‖ ≤ (1 + |f a ω.1|) * Real.exp (β ⬝ᵥ (ω.1 - t))
  rw [armIndObs_sharpInstRecord a ω (fun y => |y|), Real.norm_eq_abs,
    abs_of_nonneg (by split_ifs <;> positivity)]
  refine mul_le_mul_of_nonneg_right ?_ he.le
  split_ifs <;> simp

/-- **The weighted arm mean of the coin trial under first moments of the tilts.** For a feature
law `lam` with `t` in the interior of the closed convex hull of its support, a minimizer `β*` of
`E[exp(βᵀ(y - t))]`, measurable outcome functions and `(1 + |f a|) exp(βᵀ(y - t))` integrable for
every `β` with `‖β - β*‖ ≤ r`, `r > 0`, the weighted arm mean of arm `a` at targets `tₙ → t`
converges in probability to `E[f a w*] / E[w*]` with `w* = exp(β*ᵀ(X - t))`. -/
theorem momentOrderInst_tendstoInMeasure_of_mgf [IsProbabilityMeasure lam]
    (hf : ∀ a, Measurable (f a)) {t : Fin p → ℝ}
    (hint : t ∈ interior (closedConvexHull ℝ lam.support))
    {βs : Fin p → ℝ} (hmin : IsMinOn (sharpDualObjective lam id t) Set.univ βs)
    {tn : ℕ → Fin p → ℝ} (htn : Tendsto tn atTop (𝓝 t)) (a : Bool) {r : ℝ} (hr : 0 < r)
    (hmgf : ∀ β : Fin p → ℝ, ‖β - βs‖ ≤ r →
      Integrable (fun y => (1 + |f a y|) * Real.exp (β ⬝ᵥ (y - t))) lam) :
    TendstoInMeasure (sharpInstLaw lam f)
      (fun n ω => sampleBalancedArmMean id (tn n) (sharpInstSample lam f) a n ω) atTop
      (fun _ => (∫ y, Real.exp (βs ⬝ᵥ (y - t)) * f a y ∂lam) /
        ∫ y, Real.exp (βs ⬝ᵥ (y - t)) ∂lam) := by
  obtain ⟨δ, hδ, hmargin⟩ := exists_margin_sharpInst hf hint
  have hmin' : IsMinOn (sharpDualObjective ((sharpInstLaw lam f).map (sharpInstSample lam f 0))
      (fun z => id z.1) t) Set.univ βs := by
    rw [map_sharpInstSample hf 0, sharpDualObjective_ipdLaw measurable_fst measurable_snd
      (measurable_obsOutcome_bool measurable_snd ((hf true).comp measurable_fst)
        ((hf false).comp measurable_fst)) measurable_id t, sharpInstTrial_covLaw]
    exact hmin
  have hq : 0 < ((sharpInstLaw lam f).map (sharpInstSample lam f 0)).real
      {z : (Fin p → ℝ) × Bool × ℝ | z.2.1 = a} := by
    rw [map_sharpInstSample hf 0, ipdLaw_sharpInstTrial, map_measureReal_apply
      (measurable_sharpInstRecord hf) (measurableSet_eq_fun measurable_snd.fst measurable_const)]
    have := sharpInstTrial_prob_arm lam f a
    change (lam.prod halfLaw).real (Prod.snd ⁻¹' {a}) = 1 / 2 at this
    convert (show (0 : ℝ) < 1 / 2 by norm_num) using 1
    rw [← this]; rfl
  have h := tendstoInMeasure_sampleBalancedArmMean_of_mgf (isIIDSample_sharpInstSample hf)
    measurable_id hδ hmargin (tm := fun n _ => tn n)
    (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => htn)) hmin' a hr
    (fun β hβ => integrable_sharpInst_of_integrable hf a β (hmgf β hβ)) hq
  rwa [tiltArmMean_sharpInstTrial hf t a βs] at h

/-- **Consistency in the coin trial under first moments of the tilts, every dimension.** For a
feature law `lam` with `t` in the interior of the closed convex hull of its support, a minimizer
`β*` of `E[exp(βᵀ(y - t))]` with `E[exp(βᵀ(y - t))] < ∞` for every `β` with `‖β - β*‖ ≤ r`,
`r > 0`, measurable outcome functions and the outcome of arm `a` affine in the features,
`f a x = c + dᵀx`, the weighted arm mean at targets `tₙ → t` is consistent for `c + dᵀt`. No norm
moment of the features and no second moment of the population weight is assumed. -/
theorem momentOrderInst_consistent_of_mgf [IsProbabilityMeasure lam]
    (hf : ∀ a, Measurable (f a)) {t : Fin p → ℝ}
    (hint : t ∈ interior (closedConvexHull ℝ lam.support))
    {βs : Fin p → ℝ} (hmin : IsMinOn (sharpDualObjective lam id t) Set.univ βs) {r : ℝ}
    (hr : 0 < r)
    (hmgf : ∀ β : Fin p → ℝ, ‖β - βs‖ ≤ r → Integrable (fun y => Real.exp (β ⬝ᵥ (y - t))) lam)
    {tn : ℕ → Fin p → ℝ} (htn : Tendsto tn atTop (𝓝 t)) (a : Bool) {c : ℝ} {d : Fin p → ℝ}
    (haff : ∀ x, f a x = c + d ⬝ᵥ x) :
    IsConsistent (fun n ω => sampleBalancedArmMean id (tn n) (sharpInstSample lam f) a n ω)
      (c + d ⬝ᵥ t) (sharpInstLaw lam f) := by
  obtain ⟨H, hH, henv⟩ := exists_envelope_of_mgf (G := fun _ => (1 : ℝ)) (ν := lam) (f := id)
    (t := t) (fun _ => zero_le_one) hr (fun β hβ => by simpa only [one_mul, id] using hmgf β hβ)
  set K : ℝ := 1 + |c + d ⬝ᵥ t| + p * ‖d‖ with hK
  have hfa : ∀ y, 1 + |f a y| ≤ K * (1 + ‖y - t‖) := fun y => by
    have h1 : |f a y| ≤ |c + d ⬝ᵥ t| + p * ‖d‖ * ‖y - t‖ := by
      rw [haff, show c + d ⬝ᵥ y = (c + d ⬝ᵥ t) + d ⬝ᵥ (y - t) by rw [dotProduct_sub]; ring]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [mul_assoc]; exact abs_dotProduct_le_mul_norm d _
    have h2 : 0 ≤ (p : ℝ) * ‖d‖ := by positivity
    nlinarith [norm_nonneg (y - t), abs_nonneg (c + d ⬝ᵥ t)]
  have hmgfY : ∀ β : Fin p → ℝ, ‖β - βs‖ ≤ r / 2 →
      Integrable (fun y => (1 + |f a y|) * Real.exp (β ⬝ᵥ (y - t))) lam := fun β hβ =>
    (hH.const_mul K).mono' (((measurable_const.add (continuous_abs.measurable.comp
      (hf a))).mul (measurable_exp_dotProduct_sub measurable_id t β)).aestronglyMeasurable)
      (ae_of_all _ fun y => by
        have h1 := henv β hβ y
        simp only [one_mul, id] at h1
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hK0 : 0 ≤ K := by positivity
        calc (1 + |f a y|) * Real.exp (β ⬝ᵥ (y - t))
            ≤ K * (1 + ‖y - t‖) * Real.exp (β ⬝ᵥ (y - t)) :=
              mul_le_mul_of_nonneg_right (hfa y) (Real.exp_pos _).le
          _ ≤ K * H y := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hK0)
  have h := momentOrderInst_tendstoInMeasure_of_mgf hf hint hmin htn a (half_pos hr) hmgfY
  -- the balance of the population tilt identifies the limit
  have hmar : ∃ δ, 0 < δ ∧ ∀ v : Fin p → ℝ, ‖v‖ = 1 → δ ≤ lam.real {y | δ ≤ v ⬝ᵥ (id y - t)} :=
    exists_margin_of_mem_interior_map measurable_id (by rw [Measure.map_id]; exact hint)
  obtain ⟨δ, hδ, hmargin⟩ := hmar
  have hbal := integral_feature_mul_exp_eq_zero_of_mgf (f := id) measurable_id hδ hmargin hmin hr
    hmgf
  have hwi : Integrable (fun y => Real.exp (βs ⬝ᵥ (y - t))) lam :=
    hmgf βs (by rw [sub_self, norm_zero]; exact hr.le)
  have hki : ∀ k, Integrable (fun y => (y - t) k * Real.exp (βs ⬝ᵥ (y - t))) lam := fun k =>
    hH.mono' (((measurable_pi_apply k).comp (measurable_id.sub_const t)).mul
      (measurable_exp_dotProduct_sub measurable_id t βs)).aestronglyMeasurable
      (ae_of_all _ fun y => by
        have h1 := henv βs (by rw [sub_self, norm_zero]; positivity) y
        simp only [one_mul, id] at h1
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine le_trans ?_ h1
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have := norm_le_pi_norm (y - t) k
        rw [Real.norm_eq_abs] at this
        linarith)
  have hwpos : 0 < ∫ y, Real.exp (βs ⬝ᵥ (y - t)) ∂lam := by
    rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hwi]
    have : Function.support (fun y : Fin p → ℝ => Real.exp (βs ⬝ᵥ (y - t))) = Set.univ :=
      Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
    rw [this, measure_univ]; exact one_pos
  have hnum : ∫ y, Real.exp (βs ⬝ᵥ (y - t)) * f a y ∂lam =
      (c + d ⬝ᵥ t) * ∫ y, Real.exp (βs ⬝ᵥ (y - t)) ∂lam := by
    have e : (fun y => Real.exp (βs ⬝ᵥ (y - t)) * f a y) = fun y =>
        (c + d ⬝ᵥ t) * Real.exp (βs ⬝ᵥ (y - t)) +
          ∑ k, d k * ((y - t) k * Real.exp (βs ⬝ᵥ (y - t))) := funext fun y => by
      rw [haff, show c + d ⬝ᵥ y = (c + d ⬝ᵥ t) + d ⬝ᵥ (y - t) by rw [dotProduct_sub]; ring]
      simp only [dotProduct]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, integral_add (hwi.const_mul _) (integrable_finsetSum _ fun k _ => (hki k).const_mul _),
      integral_const_mul, integral_finsetSum _ fun k _ => (hki k).const_mul _]
    simp only [integral_const_mul, id] at hbal ⊢
    simp only [hbal, mul_zero, Finset.sum_const_zero, add_zero]
  rw [hnum, mul_div_assoc, div_self hwpos.ne', mul_one] at h
  exact h

end CoinTrial

/-! ### The exponential law at every target -/

section Exponential

/-- **The moment generating function of the exponential feature law below one**:
`E[exp(βᵀ(X - t))] < ∞` for every `β` with `β ≤ b < 1` in the coordinate, and the same with the
factor `exp(κ X)` for `b + κ < 1`. -/
theorem integrable_exp_momentOrderExpLaw_of_le (t : ℝ) {β : Fin 1 → ℝ} (hβ : β 0 < 1) :
    Integrable (fun y => Real.exp (β ⬝ᵥ (y - featureLineVec t))) momentOrderExpLaw := by
  have h := (integrable_exp_directional_momentOrderExpLaw_iff t 1 β).2 (by rw [one_mul]; exact hβ)
  simpa only [one_mul] using h

/-- The coordinate of a vector within `r` of `β*` is within `r` of the coordinate of `β*`. -/
theorem apply_zero_le_of_norm_sub_le {β βs : Fin 1 → ℝ} {r : ℝ} (h : ‖β - βs‖ ≤ r) :
    β 0 ≤ βs 0 + r := by
  have := (norm_le_pi_norm (β - βs) 0).trans h
  rw [Real.norm_eq_abs, Pi.sub_apply] at this
  linarith [le_abs_self (β 0 - βs 0)]

/-- **The dual minimizer on the exponential law at every target.** In the coin trial over
the standard exponential law with any measurable outcomes, at targets `tₙ → t` with `t > 0`, the
sample dual minimizer converges in probability to `β* = 1 - 1/t`. For `t ≥ 2` the population
weight `exp(β*(X - t))` has an infinite second moment (`integrable_sq_tilt_expMeasure_iff`). -/
theorem momentOrderExpLaw_tendstoInMeasure_dualMinimizer {f : Bool → (Fin 1 → ℝ) → ℝ}
    (hf : ∀ a, Measurable (f a)) {t : ℝ} (ht : 0 < t) {tn : ℕ → Fin 1 → ℝ}
    (htn : Tendsto tn atTop (𝓝 (featureLineVec t))) :
    TendstoInMeasure (sharpInstLaw momentOrderExpLaw f)
      (fun n ω => dualMinimizer fun i : Fin n =>
        id (sharpInstSample momentOrderExpLaw f i ω).1 - tn n) atTop
      (fun _ => featureLineVec (1 - 1 / t)) := by
  obtain ⟨δ, hδ, hmargin⟩ := exists_margin_sharpInst hf (mem_interior_momentOrderExpLaw ht)
  have hcov : Measurable (sharpInstTrial momentOrderExpLaw f).obsOutcome :=
    measurable_obsOutcome_bool measurable_snd ((hf true).comp measurable_fst)
      ((hf false).comp measurable_fst)
  have hmin' : IsMinOn (sharpDualObjective ((sharpInstLaw momentOrderExpLaw f).map
      (sharpInstSample momentOrderExpLaw f 0)) (fun z => id z.1) (featureLineVec t)) Set.univ
      (featureLineVec (1 - 1 / t)) := by
    rw [map_sharpInstSample hf 0, sharpDualObjective_ipdLaw measurable_fst measurable_snd hcov
      measurable_id _, sharpInstTrial_covLaw]
    exact isMinOn_sharpDualObjective_momentOrderExpLaw ht
  have hr : (0 : ℝ) < 1 / (2 * t) := by positivity
  refine (tendstoInMeasure_dualMinimizer_of_mgf (isIIDSample_sharpInstSample hf)
    (f := fun z : (Fin 1 → ℝ) × Bool × ℝ => id z.1) (measurable_id.comp measurable_fst) hδ
    hmargin (tm := fun n _ => tn n)
    (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => htn)) hmin' hr fun β hβ => ?_).2
  have hm : Measurable fun y : Fin 1 → ℝ => Real.exp (β ⬝ᵥ (y - featureLineVec t)) :=
    measurable_exp_dotProduct_sub measurable_id _ β
  simp only [id]
  rw [map_sharpInstSample hf 0, integrable_fst_ipdLaw_iff measurable_fst measurable_snd hcov hm,
    sharpInstTrial_covLaw]
  refine integrable_exp_momentOrderExpLaw_of_le t ?_
  have h1 := apply_zero_le_of_norm_sub_le hβ
  have h2 : featureLineVec (1 - 1 / t) 0 = 1 - 1 / t := rfl
  have h3 : 1 / (2 * t) < 1 / t := by
    rw [div_lt_div_iff₀ (by positivity) ht]; linarith
  linarith

/-- **The weighted arm mean on the exponential law at every target, outcomes of exponential
growth below `1/t`.** In the coin trial over the standard exponential law at targets `tₙ → t`,
`t > 0`, let the outcome of arm `a` be measurable with `|f a x| ≤ C exp(κ |x|)` and `κ < 1/t`.
Then the weighted arm mean of arm `a` converges in probability to `E[f a w*] / E[w*]`,
`w* = exp(β*(X - t))`, `β* = 1 - 1/t`. -/
theorem momentOrderExpLaw_tendstoInMeasure_of_growth {f : Bool → (Fin 1 → ℝ) → ℝ}
    (hf : ∀ a, Measurable (f a)) {t : ℝ} (ht : 0 < t) {tn : ℕ → Fin 1 → ℝ}
    (htn : Tendsto tn atTop (𝓝 (featureLineVec t))) (a : Bool) {C κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ < 1 / t) (hgrowth : ∀ x, |f a x| ≤ C * Real.exp (κ * |x 0|)) :
    TendstoInMeasure (sharpInstLaw momentOrderExpLaw f)
      (fun n ω => sampleBalancedArmMean id (tn n) (sharpInstSample momentOrderExpLaw f) a n ω)
      atTop (fun _ =>
        (∫ y, Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t)) * f a y
          ∂momentOrderExpLaw) /
        ∫ y, Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t))
          ∂momentOrderExpLaw) := by
  set r : ℝ := (1 / t - κ) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  refine momentOrderInst_tendstoInMeasure_of_mgf hf (mem_interior_momentOrderExpLaw ht)
    (isMinOn_sharpDualObjective_momentOrderExpLaw ht) htn a hr0 fun β hβ => ?_
  have hb := apply_zero_le_of_norm_sub_le hβ
  have hbs : featureLineVec (1 - 1 / t) 0 = 1 - 1 / t := rfl
  rw [hbs] at hb
  set u : Fin 1 → ℝ := fun _ => κ with hu
  have hdot : ∀ (γ : Fin 1 → ℝ) (y : Fin 1 → ℝ), γ ⬝ᵥ (y - featureLineVec t) =
      γ 0 * (y 0 - t) := fun γ y => by simp [dotProduct, featureLineVec]
  have i0 := integrable_exp_momentOrderExpLaw_of_le t (β := β) (by linarith)
  have ip := integrable_exp_momentOrderExpLaw_of_le t (β := β + u) (by
    simp only [Pi.add_apply, hu]; linarith)
  have im := integrable_exp_momentOrderExpLaw_of_le t (β := β - u) (by
    simp only [Pi.sub_apply, hu]; linarith)
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hgrowth 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  refine (i0.add (((ip.add im).const_mul (C * Real.exp (κ * |t|))))).mono'
    (((measurable_const.add (continuous_abs.measurable.comp (hf a))).mul
      (measurable_exp_dotProduct_sub measurable_id _ β)).aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul, one_mul]
  refine add_le_add le_rfl ?_
  rw [hdot, hdot (β + u), hdot (β - u)]
  simp only [Pi.add_apply, Pi.sub_apply, hu]
  have hg := hgrowth y
  have hx : κ * |y 0| ≤ κ * |y 0 - t| + κ * |t| := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by
      calc |y 0| = |(y 0 - t) + t| := by ring_nf
        _ ≤ |y 0 - t| + |t| := abs_add_le _ _) hκ0
  have hs : Real.exp (κ * |y 0 - t|) ≤ Real.exp (κ * (y 0 - t)) + Real.exp (-κ * (y 0 - t)) := by
    rcases abs_cases (y 0 - t) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; linarith [Real.exp_pos (-κ * (y 0 - t))]
    · rw [h, mul_neg, ← neg_mul]; linarith [Real.exp_pos (κ * (y 0 - t))]
  have he := Real.exp_pos (β 0 * (y 0 - t))
  calc |f a y| * Real.exp (β 0 * (y 0 - t))
      ≤ C * Real.exp (κ * |y 0|) * Real.exp (β 0 * (y 0 - t)) :=
        mul_le_mul_of_nonneg_right hg he.le
    _ ≤ C * (Real.exp (κ * |t|) * Real.exp (κ * |y 0 - t|)) * Real.exp (β 0 * (y 0 - t)) := by
        gcongr
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    _ ≤ C * (Real.exp (κ * |t|) * (Real.exp (κ * (y 0 - t)) + Real.exp (-κ * (y 0 - t)))) *
          Real.exp (β 0 * (y 0 - t)) := by gcongr
    _ = C * Real.exp (κ * |t|) * (Real.exp ((β 0 + κ) * (y 0 - t)) +
          Real.exp ((β 0 - κ) * (y 0 - t))) := by
        rw [add_mul, sub_mul, Real.exp_add, Real.exp_sub]
        rw [show -κ * (y 0 - t) = -(κ * (y 0 - t)) by ring, Real.exp_neg]
        field_simp

/-- **Outcomes of linear growth on the exponential law at every target.** In the coin trial over
the standard exponential law at targets `tₙ → t`, `t > 0`, let the outcome of arm `a` be
measurable with `|f a x| ≤ C (1 + |x|)`. Then the weighted arm mean of arm `a` converges in
probability to `E[f a w*] / E[w*]`, `w* = exp(β*(X - t))`, `β* = 1 - 1/t`. -/
theorem momentOrderExpLaw_tendstoInMeasure_of_linear {f : Bool → (Fin 1 → ℝ) → ℝ}
    (hf : ∀ a, Measurable (f a)) {t : ℝ} (ht : 0 < t) {tn : ℕ → Fin 1 → ℝ}
    (htn : Tendsto tn atTop (𝓝 (featureLineVec t))) (a : Bool) {C : ℝ}
    (hlin : ∀ x, |f a x| ≤ C * (1 + |x 0|)) :
    TendstoInMeasure (sharpInstLaw momentOrderExpLaw f)
      (fun n ω => sampleBalancedArmMean id (tn n) (sharpInstSample momentOrderExpLaw f) a n ω)
      atTop (fun _ =>
        (∫ y, Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t)) * f a y
          ∂momentOrderExpLaw) /
        ∫ y, Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t))
          ∂momentOrderExpLaw) := by
  have hκ : 1 / (2 * t) < 1 / t := by rw [div_lt_div_iff₀ (by positivity) ht]; linarith
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hlin 0)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  refine momentOrderExpLaw_tendstoInMeasure_of_growth hf ht htn a (by positivity) hκ
    (C := C * (1 + 2 * t)) fun x => (hlin x).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  set y := |x 0|
  have hy : 0 ≤ y := abs_nonneg _
  have h1 := Real.add_one_le_exp (y / (2 * t))
  have h2 : 1 ≤ Real.exp (1 / (2 * t) * y) := Real.one_le_exp (by positivity)
  have h3 : y / (2 * t) = 1 / (2 * t) * y := by ring
  rw [h3] at h1
  have h4 : y = 2 * t * (1 / (2 * t) * y) := by field_simp
  nlinarith

/-- **Bounded outcomes on the exponential law at every target.** In the coin trial over the
standard exponential law at targets `tₙ → t`, `t > 0`, let the outcome of arm `a` be measurable
with `|f a x| ≤ C`. Then the weighted arm mean of arm `a` converges in probability to
`E[f a w*] / E[w*]`, `w* = exp(β*(X - t))`, `β* = 1 - 1/t`. -/
theorem momentOrderExpLaw_tendstoInMeasure_of_bounded {f : Bool → (Fin 1 → ℝ) → ℝ}
    (hf : ∀ a, Measurable (f a)) {t : ℝ} (ht : 0 < t) {tn : ℕ → Fin 1 → ℝ}
    (htn : Tendsto tn atTop (𝓝 (featureLineVec t))) (a : Bool) {C : ℝ}
    (hbd : ∀ x, |f a x| ≤ C) :
    TendstoInMeasure (sharpInstLaw momentOrderExpLaw f)
      (fun n ω => sampleBalancedArmMean id (tn n) (sharpInstSample momentOrderExpLaw f) a n ω)
      atTop (fun _ =>
        (∫ y, Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t)) * f a y
          ∂momentOrderExpLaw) /
        ∫ y, Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t))
          ∂momentOrderExpLaw) :=
  momentOrderExpLaw_tendstoInMeasure_of_growth hf ht htn a le_rfl (by positivity) fun x => by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hbd x

/-- **The affine outcome on the exponential law at every target.** In the coin trial over the
standard exponential law with `Y(true) = 1 + 2X`, at targets `tₙ → t` with `t > 0`, the weighted
arm mean of arm `true` is consistent for `1 + 2t`. For `t ≥ 2` the population weight has an
infinite second moment (`integrable_sq_tilt_expMeasure_iff`) and the one sided hypothesis
`E[exp(2 (1 + ε) β* (X - t))] < ∞` fails (`not_integrable_directional_momentOrderExpLaw`). -/
theorem momentOrderExpLaw_consistent_sharpInstOutcome {t : ℝ} (ht : 0 < t)
    {tn : ℕ → Fin 1 → ℝ} (htn : Tendsto tn atTop (𝓝 (featureLineVec t))) :
    IsConsistent (fun n ω => sampleBalancedArmMean id (tn n)
      (sharpInstSample momentOrderExpLaw sharpInstOutcome) true n ω) (1 + 2 * t)
      (sharpInstLaw momentOrderExpLaw sharpInstOutcome) := by
  have hr : (0 : ℝ) < 1 / (2 * t) := by positivity
  have h := momentOrderInst_consistent_of_mgf measurable_sharpInstOutcome
    (mem_interior_momentOrderExpLaw ht) (isMinOn_sharpDualObjective_momentOrderExpLaw ht) hr
    (fun β hβ => integrable_exp_momentOrderExpLaw_of_le t (by
      have h1 := apply_zero_le_of_norm_sub_le hβ
      have h2 : featureLineVec (1 - 1 / t) 0 = 1 - 1 / t := rfl
      have h3 : 1 / (2 * t) < 1 / t := by
        rw [div_lt_div_iff₀ (by positivity) ht]; linarith
      linarith)) htn true sharpInstOutcome_true
  have hv : 1 + featureLineVec 2 ⬝ᵥ featureLineVec t = 1 + 2 * t := by
    simp [featureLineVec, dotProduct]
  rwa [hv] at h

end Exponential

end PopulationAdjustment

end CausalInference
