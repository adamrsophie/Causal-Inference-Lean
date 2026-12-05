/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.PopulationOverlapBalance
public import CausalInference.PopulationAdjustment.EffectiveSampleSize
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Population moments of overlap weights

## Main definitions

* `OverlapDensityPair` gives two normalized covariate densities.
* `OverlapDensityPair.pooledLaw` pools the two laws while retaining the study label.
* `OverlapDensityPair.overlapMass` and `OverlapDensityPair.secondMoment` integrate the moment
  densities.

## Main results

* `OverlapDensityPair.integral_weight` gives the first moment independently of study proportions.
* `OverlapDensityPair.integral_weight_sq` gives the second moment at arbitrary proportions.
* `OverlapDensityPair.secondDensity_eq_density_formula` expands it in the two study densities.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.PopulationAdjustment

open MeasureTheory PointTreatment

/-- The two studies have nonnegative measurable probability densities against a common measure. -/
structure OverlapDensityPair {X : Type*} [MeasurableSpace X] (ρ : Measure X) where
  /-- The density for each study, with true denoting study one. -/
  density : Bool → X → ℝ
  /-- Each density is measurable. -/
  measurable_density : ∀ s, Measurable (density s)
  /-- Each density is nonnegative. -/
  nonneg_density : ∀ s x, 0 ≤ density s x
  /-- Each density is integrable against the common measure. -/
  integrable_density : ∀ s, Integrable (density s) ρ
  /-- Each density has unit mass. -/
  integral_density : ∀ s, ∫ x, density s x ∂ρ = 1

namespace OverlapDensityPair

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X}

/-- The study covariate law with the given density. -/
noncomputable def armLaw (d : OverlapDensityPair ρ) (s : Bool) : Measure X :=
  ρ.withDensity fun x => ENNReal.ofReal (d.density s x)

instance (d : OverlapDensityPair ρ) (s : Bool) : IsProbabilityMeasure (d.armLaw s) := by
  constructor
  rw [armLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (d.integrable_density s)
      (ae_of_all _ (d.nonneg_density s)), d.integral_density s, ENNReal.ofReal_one]

/-- The joint law of the label and covariate in the pool with study one proportion `p`. -/
noncomputable def pooledLaw (d : OverlapDensityPair ρ) (p : ℝ) : Measure (Bool × X) :=
  ENNReal.ofReal p • (d.armLaw true).map (fun x => (true, x)) +
    ENNReal.ofReal (1 - p) • (d.armLaw false).map (fun x => (false, x))

/-- The joint pooled law is normalized for a valid study proportion. -/
theorem isProbabilityMeasure_pooledLaw (d : OverlapDensityPair ρ) {p : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1) : IsProbabilityMeasure (d.pooledLaw p) := by
  constructor
  have hm (s : Bool) : Measurable (fun x : X => (s, x)) := measurable_const.prodMk measurable_id
  simp only [pooledLaw, add_apply, smul_apply, smul_eq_mul,
    Measure.map_apply (hm _) MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp (sub_nonneg.mpr hq), add_sub_cancel, ENNReal.ofReal_one]

/-- The complementary arm probability at the offset propensity is the observation's weight. -/
noncomputable def weight (d : OverlapDensityPair ρ) (z : Bool × X) : ℝ :=
  overlapArmWeight z.1 (offsetStudyPropensity (d.density true z.2) (d.density false z.2)) z.1

/-- The two studies' common unnormalized overlap density. -/
noncomputable def commonDensity (d : OverlapDensityPair ρ) (x : X) : ℝ :=
  overlapCommonDensity (d.density true x) (d.density false x)

/-- The total mass of the common overlap density. -/
noncomputable def overlapMass (d : OverlapDensityPair ρ) : ℝ :=
  ∫ x, d.commonDensity x ∂ρ

/-- The density of the second weight moment against the common measure. -/
noncomputable def secondDensity (d : OverlapDensityPair ρ) (p : ℝ) (x : X) : ℝ :=
  d.commonDensity x * (p * d.weight (true, x) + (1 - p) * d.weight (false, x))

/-- The integrated second weight moment density. -/
noncomputable def secondMoment (d : OverlapDensityPair ρ) (p : ℝ) : ℝ :=
  ∫ x, d.secondDensity p x ∂ρ

variable (d : OverlapDensityPair ρ)

/-- On pooled support the second moment density is the product of the two densities times
the proportion weighted reversed mixture, divided by the squared density sum. -/
theorem secondDensity_eq_density_formula (p : ℝ) (x : X) :
    d.secondDensity p x =
      if d.density true x + d.density false x = 0 then 0
      else d.density true x * d.density false x *
        (p * d.density false x + (1 - p) * d.density true x) /
          (d.density true x + d.density false x) ^ 2 := by
  by_cases h : d.density true x + d.density false x = 0
  · simp [secondDensity, commonDensity, overlapCommonDensity, h]
  · simp only [secondDensity, commonDensity, overlapCommonDensity, h, ite_false, weight,
      overlapArmWeight, Bool.false_eq_true, ite_true, offsetStudyPropensity]
    field_simp
    ring

private theorem measurable_offset : Measurable
    (fun x => offsetStudyPropensity (d.density true x) (d.density false x)) := by
  unfold offsetStudyPropensity
  exact (d.measurable_density true).div
    ((d.measurable_density true).add (d.measurable_density false))

private theorem offset_mem (x : X) :
    offsetStudyPropensity (d.density true x) (d.density false x) ∈ Set.Icc 0 1 := by
  unfold offsetStudyPropensity
  have ht := d.nonneg_density true x
  have hf := d.nonneg_density false x
  have hd := add_nonneg ht hf
  refine ⟨div_nonneg ht hd, ?_⟩
  rcases hd.eq_or_lt with h | h
  · simp [← h]
  · exact (div_le_one h).2 (le_add_of_nonneg_right hf)

/-- Every overlap weight lies between zero and one, including at the boundaries. -/
theorem weight_mem (z : Bool × X) : d.weight z ∈ Set.Icc 0 1 := by
  obtain ⟨s, x⟩ := z
  have h := d.offset_mem x
  cases s
  · exact h
  · exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

/-- The weights are measurable for the joint label and covariate law. -/
theorem measurable_weight : Measurable d.weight := by
  have he := (d.measurable_offset).comp (measurable_snd : Measurable (Prod.snd : Bool × X → X))
  have hsub : Measurable (fun z : Bool × X => 1 -
      offsetStudyPropensity (d.density true z.2) (d.density false z.2)) := by
    fun_prop
  have hb : MeasurableSet {z : Bool × X | z.1 = true} :=
    measurable_fst (measurableSet_singleton true)
  have hw : d.weight = fun z =>
      if z.1 = true then 1 - offsetStudyPropensity (d.density true z.2) (d.density false z.2)
      else offsetStudyPropensity (d.density true z.2) (d.density false z.2) := by
    funext z
    simp [weight, overlapArmWeight]
  rw [hw]
  exact hsub.ite hb he

private theorem measurable_weight_arm (s : Bool) : Measurable (fun x => d.weight (s, x)) :=
  d.measurable_weight.comp (measurable_const.prodMk measurable_id)

/-- On each arm the density times its overlap weight is the common density. -/
theorem density_mul_weight (s : Bool) (x : X) :
    d.density s x * d.weight (s, x) = d.commonDensity x := by
  have h := overlap_weight_mul_density (d.nonneg_density true x) (d.nonneg_density false x) s
  cases s <;> exact h

/-- The common overlap density is integrable against the common measure. -/
theorem integrable_commonDensity : Integrable d.commonDensity ρ := by
  have h := (d.integrable_density true).bdd_mul (d.measurable_weight_arm true).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (d.weight_mem (true, x)).1]
      exact (d.weight_mem (true, x)).2)
  refine h.congr (ae_of_all _ fun x => ?_)
  change d.weight (true, x) * d.density true x = d.commonDensity x
  rw [mul_comm, d.density_mul_weight]

/-- The common overlap density is nonnegative. -/
theorem commonDensity_nonneg (x : X) : 0 ≤ d.commonDensity x := by
  rw [← d.density_mul_weight true]
  exact mul_nonneg (d.nonneg_density true x) (d.weight_mem _).1

private theorem integral_pooled {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) {g : Bool × X → ℝ}
    (hg : Measurable g) (hb : ∀ z, ‖g z‖ ≤ 1) :
    ∫ z, g z ∂d.pooledLaw p =
      p * (∫ x, d.density true x * g (true, x) ∂ρ) +
        (1 - p) * (∫ x, d.density false x * g (false, x) ∂ρ) := by
  have hm (s : Bool) : Measurable (fun x : X => (s, x)) := measurable_const.prodMk measurable_id
  have hi (s : Bool) (c : ℝ) :
      Integrable g (ENNReal.ofReal c • (d.armLaw s).map (fun x => (s, x))) :=
    (Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ hb)).smul_measure
      ENNReal.ofReal_ne_top
  have harm (s : Bool) :
      ∫ z, g z ∂(d.armLaw s).map (fun x => (s, x)) =
        ∫ x, d.density s x * g (s, x) ∂ρ := by
    rw [integral_map (hm s).aemeasurable hg.aestronglyMeasurable, armLaw,
      integral_withDensity_eq_integral_toReal_smul (d.measurable_density s).ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (d.nonneg_density s _), smul_eq_mul]
  rw [pooledLaw, integral_add_measure (hi true _) (hi false _), integral_smul_measure,
    integral_smul_measure, harm true, harm false, ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hq)]
  rfl

/-- The expected weight in the pooled law is the mass of the common overlap density,
independently of the sample size proportions. -/
theorem integral_weight {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    ∫ z, d.weight z ∂d.pooledLaw p = d.overlapMass := by
  rw [d.integral_pooled hp hq d.measurable_weight (fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (d.weight_mem z).1]
    exact (d.weight_mem z).2)]
  simp only [d.density_mul_weight, overlapMass]
  ring

private theorem integrable_density_mul_weight_sq (s : Bool) :
    Integrable (fun x => d.density s x * d.weight (s, x) ^ 2) ρ := by
  have h := (d.integrable_density s).bdd_mul
    ((d.measurable_weight_arm s).pow_const 2).aestronglyMeasurable (c := 1)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [(d.weight_mem (s, x)).1, (d.weight_mem (s, x)).2,
        mul_nonneg (d.weight_mem (s, x)).1 (sub_nonneg.mpr (d.weight_mem (s, x)).2)])
  exact h.congr (ae_of_all _ fun x => mul_comm _ _)

/-- The second weight moment is the integral of the common density times the
proportion weighted mean of the two arm weights. -/
theorem integral_weight_sq {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    ∫ z, d.weight z ^ 2 ∂d.pooledLaw p = d.secondMoment p := by
  rw [d.integral_pooled hp hq (d.measurable_weight.pow_const 2) (fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc d.weight z ^ 2 ≤ (1 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (d.weight_mem z).1 (d.weight_mem z).2 2
      _ = 1 := one_pow _)]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((d.integrable_density_mul_weight_sq true).const_mul p)
      ((d.integrable_density_mul_weight_sq false).const_mul (1 - p))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hm (s : Bool) : d.density s x * d.weight (s, x) ^ 2 =
      d.commonDensity x * d.weight (s, x) := by
    rw [pow_two, ← mul_assoc, d.density_mul_weight]
  simp only [hm, secondDensity]
  ring

end OverlapDensityPair

end CausalInference.PopulationAdjustment

