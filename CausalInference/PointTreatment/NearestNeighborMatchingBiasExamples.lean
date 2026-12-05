/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.NearestNeighborMatchingBias
public import CausalInference.PointTreatment.NearestNeighborMatchingRateExamples
public import CausalInference.PointTreatment.Randomized
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# A uniform covariate example for conditional matching bias

## Main results

* `nearestArm_uniform_conditional_bias_example`: with one treated unit and one control,
  the mean absolute conditional bias is bounded by one half when both potential outcomes
  equal the covariate, treatment is randomized, and the covariate is uniform.

## References

* A. Abadie and G. W. Imbens (2006), *Large Sample Properties of Matching Estimators for
  Average Treatment Effects*, Econometrica 74, 235 to 267.
-/

@[expose] public section

namespace CausalInference.PointTreatment

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

/-- A fair treatment label independent of a uniform covariate. -/
noncomputable def nearestBiasExampleLaw : Measure (Bool × I) :=
  (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩).prod volume

/-- In this population both potential outcomes equal the covariate. -/
def nearestBiasExampleY (_ : Bool) (ω : Bool × I) : ℝ :=
  ω.2

/-- For one draw from each arm, the conditional bias equals the treated covariate minus the
control covariate almost everywhere, and its mean absolute value is at most one half. -/
theorem nearestArm_uniform_conditional_bias_example :
    let P := (Measure.pi (fun _ : Fin 1 ⊕ Fin 1 => nearestBiasExampleLaw))[|
      {z | (∀ i : Fin 1, (z (.inl i)).1 = true) ∧ ∀ j : Fin 1, (z (.inr j)).1 = false}]
    let G := MeasurableSpace.comap
      (fun z : (Fin 1 ⊕ Fin 1) → Bool × I => Prod.snd ∘ z) inferInstance
    let B := P[nearestArmSampleAttError Prod.snd nearestBiasExampleY (fun _ => 0) | G]
    (B =ᵐ[P] fun z => ((z (.inl 0)).2 : ℝ) - (z (.inr 0)).2) ∧
    (∫ z, |B z| ∂P) ≤ 1 / 2 := by
  classical
  let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let q := bernoulliMeasure true false p
  let Q := nearestBiasExampleLaw
  let : IsProbabilityMeasure Q := by
    change IsProbabilityMeasure (q.prod volume)
    infer_instance
  have hq (a : Bool) : q.real {a} = 1 / 2 := by
    rw [bernoulliMeasure_real_apply _ (measurableSet_singleton a)]
    cases a <;> norm_num [p, unitInterval.coe_symm_eq]
  have hfst (a : Bool) :
      (Prod.fst : Bool × I → Bool) ⁻¹' {a} = {a} ×ˢ (univ : Set I) := by
    ext z
    simp
  have hQr (a : Bool) : Q.real (Prod.fst ⁻¹' {a}) = 1 / 2 := by
    rw [hfst]
    change (q.prod (volume : Measure I)).real ({a} ×ˢ univ) = 1 / 2
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one]
    exact hq a
  have hQa (a : Bool) : Q (Prod.fst ⁻¹' {a}) ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top _ _)).1 (by rw [hQr]; norm_num)
  have hmass : HasIntervalMassLowerBound (Q[|Prod.fst ⁻¹' {false}].map Prod.snd) 1 := by
    have hmap : Q[|Prod.fst ⁻¹' {false}].map Prod.snd = volume := by
      ext t ht
      rw [Measure.map_apply measurable_snd ht, cond_apply (measurable_fst (measurableSet_singleton
        false))]
      have he : Prod.fst ⁻¹' {false} ∩ Prod.snd ⁻¹' t = {false} ×ˢ t := by
        ext z
        simp
      rw [he, hfst]
      change ((q.prod volume) ({false} ×ˢ univ))⁻¹ *
        (q.prod volume) ({false} ×ˢ t) = volume t
      have hq₀ : q {false} ≠ 0 := by
        intro h
        have hz := hq false
        rw [measureReal_def, h, ENNReal.toReal_zero] at hz
        norm_num at hz
      rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
        ← mul_assoc, ENNReal.inv_mul_cancel hq₀ (measure_ne_top _ _), one_mul]
    rw [hmap]
    exact nearestInterval_volume_mass
  have hind : IndepFun (Prod.fst : Bool × I → Bool) Prod.snd Q :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hps : IsPropensityScore Q Prod.fst Prod.snd (fun _ => 1 / 2) := by
    simpa only [hQr true] using
      isPropensityScore_const_of_indepFun measurable_snd measurable_fst hind
  let m := fun (_ : Bool) (x : I) => (x : ℝ)
  have hYi (a) : Integrable (nearestBiasExampleY a) Q :=
    (integrable_const (1 : ℝ)).mono'
      (measurable_subtype_coe.comp measurable_snd).aestronglyMeasurable <|
        Filter.Eventually.of_forall fun ω => by
          change ‖(ω.2 : ℝ)‖ ≤ 1
          simpa [Real.norm_eq_abs, abs_of_nonneg ω.2.2.1] using ω.2.2.2
  have hv : obsOutcome Prod.fst nearestBiasExampleY = nearestBiasExampleY false := rfl
  have hWA : StronglyMeasurable[MeasurableSpace.comap
      (fun ω : Bool × I => (ω.2, ω.1)) inferInstance] (nearestBiasExampleY false) :=
    (measurable_subtype_coe.comp (measurable_fst.comp (comap_measurable _))).stronglyMeasurable
  have hW : StronglyMeasurable[MeasurableSpace.comap
      (Prod.snd : Bool × I → I) inferInstance] (nearestBiasExampleY false) :=
    (measurable_subtype_coe.comp (comap_measurable Prod.snd)).stronglyMeasurable
  have hreg : IsOutcomeRegression Q Prod.fst Prod.snd
      (obsOutcome Prod.fst nearestBiasExampleY) m := by
    refine ⟨fun _ => measurable_subtype_coe, ?_⟩
    rw [hv, condExp_of_stronglyMeasurable (measurable_snd.prodMk measurable_fst).comap_le
      hWA (hYi false)]
    rfl
  have hmi : MeanIgnorable Q Prod.fst Prod.snd nearestBiasExampleY false := by
    rw [MeanIgnorable,
      condExp_of_stronglyMeasurable (measurable_snd.prodMk measurable_fst).comap_le hWA (hYi false),
      condExp_of_stronglyMeasurable measurable_snd.comap_le hW (hYi false)]
  have hpos : ∀ᵐ ω ∂Q, ω.1 = true → 0 < armProb (fun _ => (1 / 2 : ℝ)) false (ω.2 : I) :=
    Filter.Eventually.of_forall fun _ _ => by norm_num [armProb]
  have hm : LipschitzWith 1 (m false) :=
    LipschitzWith.of_dist_le_mul fun _ _ => by rw [NNReal.coe_one, one_mul, Subtype.dist_eq]
  have hj : Measurable (fun _ : I × (Fin 1 → I) => (0 : Fin 1)) := measurable_const
  obtain ⟨j, _, hmin⟩ := exists_measurable_nearestControl (by decide : 0 < 1)
  have hnear (r : I × (Fin 1 → I)) : dist r.1 (r.2 0) =
      nearestSampleDistance (by decide : 0 < 1) r.1 r.2 := by
    simpa only [Subsingleton.elim (j r) 0] using hmin r
  have hb := condExp_nearestArmSampleAttError (n := 1) measurable_fst measurable_snd
    hYi hQa hreg hps hmi hpos hm hj
  have hu := integral_abs_condExp_nearestArmSampleAttError_le (n := 1)
    measurable_fst measurable_snd hYi hQa hreg hps hmi hpos (by decide)
    (by decide) zero_lt_one hmass hm hj hnear
  dsimp only
  rw [← nearestArmSampleLaw_eq_cond (μ := Q) measurable_fst hQa]
  refine ⟨hb.mono fun z hz => hz.trans ?_, by norm_num at hu ⊢; exact hu⟩
  have hf : matchArm Finset.univ (nearestArmObservations Prod.snd nearestBiasExampleY z) true =
      {Sum.inl (0 : Fin 1)} := by
    ext x
    simp only [matchArm, Finset.mem_filter]
    cases x <;> simp [nearestArmObservations, nearestArmLabel, Subsingleton.elim _ (0 : Fin 1)]
  simp only [nearestMatchBias, nearestTreatedMean, hf, Finset.sum_singleton, Finset.card_singleton,
    Nat.cast_one, div_one]
  rfl

end CausalInference.PointTreatment
