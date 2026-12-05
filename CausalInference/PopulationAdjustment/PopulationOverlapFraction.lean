/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.PopulationOverlapMoments
public import CausalInference.Estimation.PosteriorLimitTotalVariation

/-!
# Population overlap fractions and total variation

## Main definitions

* `OverlapDensityPair.fraction` is the effective sample size fraction of the pooled law.
* `OverlapDensityPair.overlapCoefficient` is the integral of the smaller density.
* `OverlapDensityPair.triangularDensity` is the squared difference divided by the density sum.

## Main results

* `OverlapDensityPair.fraction_eq_moments` gives the general moment formula.
* `OverlapDensityPair.fraction_half_eq_triangular` gives the balanced formula.
* `OverlapDensityPair.fraction_half_eq_zero_iff` and
  `OverlapDensityPair.fraction_half_eq_one_iff` give the endpoint characterizations.
* `OverlapDensityPair.fraction_half_tv_bounds` gives two bounds by total variation.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.PopulationAdjustment.OverlapDensityPair

open MeasureTheory PointTreatment PosteriorLimit

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X} (d : OverlapDensityPair ρ)

/-- The population effective sample size fraction, set to zero if the weights vanish
almost surely and the ratio would have zero denominator. -/
noncomputable def fraction (p : ℝ) : ℝ :=
  if (∫ z, d.weight z ^ 2 ∂d.pooledLaw p) = 0 then 0
  else essFraction (d.pooledLaw p) d.weight

/-- The population fraction uses the common overlap mass and the proportion dependent
second moment. -/
theorem fraction_eq_moments {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    d.fraction p =
      if d.secondMoment p = 0 then 0 else d.overlapMass ^ 2 / d.secondMoment p := by
  simp only [fraction, essFraction, d.integral_weight hp hq, d.integral_weight_sq hp hq]

/-- At equal study proportions the second moment is half the common overlap mass. -/
theorem secondMoment_half : d.secondMoment (1 / 2) = d.overlapMass / 2 := by
  have h (x : X) : d.secondDensity (1 / 2) x = d.commonDensity x / 2 := by
    simp only [secondDensity, weight, overlapArmWeight, Bool.false_eq_true, ite_false, ite_true]
    ring
  rw [secondMoment, funext h, integral_div, overlapMass]

/-- At equal study proportions the fraction is twice the common overlap mass. -/
theorem fraction_half : d.fraction (1 / 2) = 2 * d.overlapMass := by
  rw [d.fraction_eq_moments (by norm_num) (by norm_num), d.secondMoment_half]
  by_cases h : d.overlapMass = 0
  · simp [h]
  · rw [ite_eq_right (div_ne_zero h (by norm_num))]
    field_simp

/-- The pointwise triangular discrimination between the two study densities. -/
noncomputable def triangularDensity (x : X) : ℝ :=
  if d.density true x + d.density false x = 0 then 0
  else (d.density true x - d.density false x) ^ 2 / (d.density true x + d.density false x)

private theorem triangular_identity (x : X) :
    d.triangularDensity x = d.density true x + d.density false x - 4 * d.commonDensity x := by
  by_cases h : d.density true x + d.density false x = 0
  · simp [triangularDensity, commonDensity, overlapCommonDensity, h]
  · simp only [triangularDensity, commonDensity, overlapCommonDensity, h, ite_false]
    field_simp
    ring

private theorem integrable_triangular : Integrable d.triangularDensity ρ :=
  (((d.integrable_density true).add (d.integrable_density false)).sub
    (d.integrable_commonDensity.const_mul 4)).congr
    (ae_of_all _ fun x => (d.triangular_identity x).symm)

/-- The balanced fraction is one minus half the integrated triangular discrimination. -/
theorem fraction_half_eq_triangular :
    d.fraction (1 / 2) = 1 - (∫ x, d.triangularDensity x ∂ρ) / 2 := by
  rw [d.fraction_half, integral_congr_ae (ae_of_all _ d.triangular_identity),
    integral_sub (f := fun x => d.density true x + d.density false x)
      ((d.integrable_density true).add (d.integrable_density false))
      (d.integrable_commonDensity.const_mul 4),
    integral_add (d.integrable_density true) (d.integrable_density false),
    integral_const_mul, d.integral_density, d.integral_density, overlapMass]
  ring

private theorem triangular_eq_zero_iff (x : X) :
    d.triangularDensity x = 0 ↔ d.density true x = d.density false x := by
  have h₁ := d.nonneg_density true x
  have h₀ := d.nonneg_density false x
  by_cases h : d.density true x + d.density false x = 0
  · simp [triangularDensity, show d.density true x = d.density false x by linarith]
  · simp [triangularDensity, h, div_eq_zero_iff, pow_eq_zero_iff, sub_eq_zero]

/-- The balanced fraction is one exactly when the densities agree almost everywhere. -/
theorem fraction_half_eq_one_iff :
    d.fraction (1 / 2) = 1 ↔ d.density true =ᵐ[ρ] d.density false := by
  rw [d.fraction_half_eq_triangular,
    show (1 - (∫ x, d.triangularDensity x ∂ρ) / 2 = 1) ↔
      (∫ x, d.triangularDensity x ∂ρ) = 0 by constructor <;> intro h <;> linarith]
  rw [integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => by
    unfold triangularDensity
    split_ifs
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (add_nonneg (d.nonneg_density true x)
        (d.nonneg_density false x))) d.integrable_triangular]
  exact Filter.eventually_congr (ae_of_all _ d.triangular_eq_zero_iff)

private theorem density_of_agreement (x : X) (h : d.density true x = d.density false x) :
    d.commonDensity x = d.density true x / 2 := by
  unfold commonDensity overlapCommonDensity
  rw [← h]
  by_cases hz : d.density true x = 0
  · simp [hz]
  · rw [ite_eq_right (by intro hn; apply hz; linarith)]
    field_simp
    ring

/-- Identical covariate laws give fraction one for any valid study proportion. -/
theorem fraction_eq_one_of_ae_eq {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (h : d.density true =ᵐ[ρ] d.density false) : d.fraction p = 1 := by
  have hm : d.overlapMass = 1 / 2 := by
    rw [overlapMass, integral_congr_ae (h.mono d.density_of_agreement),
      integral_div, d.integral_density]
  have hb (x : X) (hx : d.density true x = d.density false x) :
      d.secondDensity p x = d.density true x / 4 := by
    have hk := d.density_of_agreement x hx
    by_cases hz : d.density true x = 0
    · simp [secondDensity, hk, hz]
    · have he : offsetStudyPropensity (d.density true x) (d.density false x) = 1 / 2 := by
        refine (offset_study_propensity_eq_half_iff ?_).2 hx
        rw [← hx]
        exact add_pos (lt_of_le_of_ne (d.nonneg_density true x) (Ne.symm hz))
          (lt_of_le_of_ne (d.nonneg_density true x) (Ne.symm hz))
      simp only [secondDensity, weight, he, overlapArmWeight, Bool.false_eq_true,
        ite_false, ite_true, hk]
      ring
  have hs : d.secondMoment p = 1 / 4 := by
    rw [secondMoment, integral_congr_ae (h.mono hb), integral_div, d.integral_density]
  rw [d.fraction_eq_moments hp hq, hm, hs]
  norm_num

private theorem commonDensity_zero_iff (x : X) :
    d.commonDensity x = 0 ↔ d.density true x = 0 ∨ d.density false x = 0 := by
  by_cases h : d.density true x + d.density false x = 0
  · have h₁ := d.nonneg_density true x
    have h₀ := d.nonneg_density false x
    simp [commonDensity, overlapCommonDensity, show d.density true x = 0 by linarith]
  · simp [commonDensity, overlapCommonDensity, h, div_eq_zero_iff, mul_eq_zero]

private theorem armLaw_null_iff (s : Bool) (t : Set X) :
    d.armLaw s t = 0 ↔ ∀ᵐ x ∂ρ, x ∈ t → d.density s x = 0 := by
  have h : d.armLaw s t = 0 ↔ ∀ᵐ x ∂d.armLaw s, x ∉ t := by rw [ae_iff]; simp
  rw [h, armLaw, ae_withDensity_iff (d.measurable_density s).ennreal_ofReal]
  apply Filter.eventually_congr
  apply ae_of_all
  intro x
  rw [show ENNReal.ofReal (d.density s x) ≠ 0 ↔ d.density s x ≠ 0 by
    simp only [ne_eq, ENNReal.ofReal_eq_zero]
    exact not_congr (le_antisymm_iff.trans (and_iff_left (d.nonneg_density s x))).symm]
  tauto

/-- The common density has zero mass exactly when the two study laws are mutually singular. -/
theorem overlapMass_eq_zero_iff : d.overlapMass = 0 ↔ d.armLaw true ⟂ₘ d.armLaw false := by
  rw [overlapMass,
    integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ d.commonDensity_nonneg)
      d.integrable_commonDensity]
  constructor
  · intro h
    let s := {x | d.density true x = 0}
    have hs : MeasurableSet s := (d.measurable_density true) (measurableSet_singleton _)
    refine ⟨s, hs, (d.armLaw_null_iff true s).2 (ae_of_all _ fun _ hn => hn), ?_⟩
    refine (d.armLaw_null_iff false sᶜ).2 ?_
    filter_upwards [h] with x hx hn
    exact ((d.commonDensity_zero_iff x).1 hx).resolve_left hn
  · rintro ⟨s, _, hs, ht⟩
    filter_upwards [(d.armLaw_null_iff true s).1 hs, (d.armLaw_null_iff false sᶜ).1 ht]
      with x hsx htx
    exact (d.commonDensity_zero_iff x).2
      (by by_cases hx : x ∈ s; exacts [Or.inl (hsx hx), Or.inr (htx hx)])

/-- The balanced population fraction is zero exactly for mutually singular laws. -/
theorem fraction_half_eq_zero_iff :
    d.fraction (1 / 2) = 0 ↔ d.armLaw true ⟂ₘ d.armLaw false := by
  rw [d.fraction_half, mul_eq_zero, or_iff_right (by norm_num), d.overlapMass_eq_zero_iff]

/-- The integral of the pointwise smaller density. -/
noncomputable def overlapCoefficient : ℝ :=
  ∫ x, min (d.density true x) (d.density false x) ∂ρ

private theorem integrable_min_density :
    Integrable (fun x => min (d.density true x) (d.density false x)) ρ := by
  refine (d.integrable_density true).mono'
    ((d.measurable_density true).min (d.measurable_density false)).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min (d.nonneg_density true x)
    (d.nonneg_density false x))]
  exact min_le_left _ _

private theorem overlap_density_bounds (x : X) :
    min (d.density true x) (d.density false x) ≤ 2 * d.commonDensity x ∧
      2 * d.commonDensity x ≤ 2 * min (d.density true x) (d.density false x) := by
  have h (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : a ≤ b) (hs : 0 < a + b) :
      a ≤ 2 * (a * b / (a + b)) ∧ 2 * (a * b / (a + b)) ≤ 2 * a := by
    rw [← mul_div_assoc, le_div_iff₀ hs, div_le_iff₀ hs]
    exact ⟨by nlinarith [mul_nonneg ha (sub_nonneg.mpr hle)], by nlinarith [sq_nonneg a]⟩
  let a := d.density true x
  let b := d.density false x
  have ha : 0 ≤ a := d.nonneg_density true x
  have hb : 0 ≤ b := d.nonneg_density false x
  change min a b ≤ 2 * overlapCommonDensity a b ∧ 2 * overlapCommonDensity a b ≤ 2 * min a b
  rcases (add_nonneg ha hb).eq_or_lt with hz | hz
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    rw [ha0, hb0]
    norm_num [overlapCommonDensity]
  · rw [overlapCommonDensity, ite_eq_right hz.ne']
    rcases le_total a b with hab | hba
    · simpa only [min_eq_left hab] using h a b ha hb hab hz
    · simpa only [min_eq_right hba, add_comm b a, mul_comm b a] using
        h b a hb ha hba (by linarith)

/-- The overlap coefficient bounds the balanced fraction below and twice it bounds the
fraction above. -/
theorem fraction_half_overlap_bounds :
    d.overlapCoefficient ≤ d.fraction (1 / 2) ∧
      d.fraction (1 / 2) ≤ 2 * d.overlapCoefficient := by
  rw [d.fraction_half, overlapCoefficient, overlapMass, ← integral_const_mul,
    ← integral_const_mul]
  exact ⟨integral_mono d.integrable_min_density (d.integrable_commonDensity.const_mul 2)
      (fun x => (d.overlap_density_bounds x).1),
    integral_mono (d.integrable_commonDensity.const_mul 2)
      (d.integrable_min_density.const_mul 2) (fun x => (d.overlap_density_bounds x).2)⟩

/-- The overlap coefficient is one minus half the total variation norm of the difference. -/
theorem overlapCoefficient_eq_one_sub_half_tvDist :
    d.overlapCoefficient = 1 - tvDist (d.armLaw true) (d.armLaw false) / 2 := by
  let s := {x | d.density true x ≤ d.density false x}
  have hs : MeasurableSet s := measurableSet_le (d.measurable_density true)
    (d.measurable_density false)
  have hh : IsHahnDecomposition (d.armLaw true) (d.armLaw false) s := by
    refine ⟨hs, ?_, ?_⟩
    · simp only [armLaw, restrict_withDensity hs]
      exact withDensity_mono ((ae_restrict_iff' hs).2 (ae_of_all _ fun _ hx =>
        ENNReal.ofReal_le_ofReal hx))
    · simp only [armLaw, restrict_withDensity hs.compl]
      exact withDensity_mono ((ae_restrict_iff' hs.compl).2 (ae_of_all _ fun _ hx =>
        ENNReal.ofReal_le_ofReal (le_of_not_ge hx)))
  have hval : d.overlapCoefficient = (d.armLaw true).real s + (d.armLaw false).real sᶜ := by
    rw [overlapCoefficient,
      ← integral_add_compl hs (f := fun x => min (d.density true x) (d.density false x))
        d.integrable_min_density,
      setIntegral_congr_fun hs (g := d.density true) (fun _ hx => min_eq_left hx),
      setIntegral_congr_fun hs.compl (g := d.density false)
        (fun _ hx => min_eq_right (le_of_not_ge hx))]
    rw [armLaw, armLaw,
      measureReal_withDensity_ofReal (d.integrable_density true) (d.nonneg_density true) hs,
      measureReal_withDensity_ofReal (d.integrable_density false) (d.nonneg_density false) hs.compl]
  rw [hval, hh.tvDist_eq, probReal_compl_eq_one_sub hs, probReal_compl_eq_one_sub hs]
  ring

/-- Total variation gives two bounds for the balanced population fraction. -/
theorem fraction_half_tv_bounds :
    1 - tvDist (d.armLaw true) (d.armLaw false) / 2 ≤ d.fraction (1 / 2) ∧
      d.fraction (1 / 2) ≤ 2 * (1 - tvDist (d.armLaw true) (d.armLaw false) / 2) := by
  rw [← d.overlapCoefficient_eq_one_sub_half_tvDist]
  exact d.fraction_half_overlap_bounds

end CausalInference.PopulationAdjustment.OverlapDensityPair

