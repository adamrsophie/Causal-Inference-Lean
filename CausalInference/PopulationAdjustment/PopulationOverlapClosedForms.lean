/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.PopulationOverlapFractionExamples
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Closed forms for balanced population overlap fractions

## Main definitions

* `overlapUniformDensities` describes two unit interval uniform laws.

## Main results

* `overlap_fraction_half_count` gives the finite sum formula.
* `overlap_fraction_half_bernoulli` gives the two terms for Bernoulli laws.
* `overlap_fraction_half_unit_uniform` gives the intersection length for unit intervals.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.PopulationAdjustment

open MeasureTheory Set OverlapDensityPair
open scoped unitInterval

/-- At equal proportions, the population fraction on a finite set sums twice the
product divided by the sum of the cell masses, with a zero term for an empty cell. -/
theorem overlap_fraction_half_count {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (d : OverlapDensityPair (Measure.count : Measure X)) :
    d.fraction (1 / 2) = 2 * ∑ x, overlapCommonDensity (d.density true x) (d.density false x) := by
  rw [d.fraction_half, overlapMass, integral_count]
  rfl

/-- The balanced Bernoulli fraction sums the success and failure contributions. -/
theorem overlap_fraction_half_bernoulli (a b : I) :
    (overlapBernoulliDensities a b).fraction (1 / 2) =
      2 * (overlapCommonDensity a b + overlapCommonDensity (1 - a) (1 - b)) := by
  rw [overlap_fraction_half_count, Fintype.sum_bool]
  simp [overlapBernoulliDensities]

/-- Unit uniform laws on zero to one and on its translate by `t`. -/
noncomputable def overlapUniformDensities (t : ℝ) :
    OverlapDensityPair (volume : Measure ℝ) :=
  let J := fun s : Bool => if s then Icc (0 : ℝ) 1 else Icc t (t + 1)
  have hm (s : Bool) : MeasurableSet (J s) := by cases s <;> exact measurableSet_Icc
  { density := fun s => (J s).indicator 1
    measurable_density := fun s => measurable_const.indicator (hm s)
    nonneg_density := fun s x => indicator_nonneg (fun _ _ => zero_le_one) x
    integrable_density := fun s => (integrable_indicator_iff (hm s)).2
      (integrableOn_const (by cases s <;> simp [J, Real.volume_Icc]))
    integral_density := fun s => by
      rw [integral_indicator_one (hm s)]
      cases s <;> norm_num [J, measureReal_def, Real.volume_Icc] }

/-- For unit uniform laws translated by a distance from zero to one, the balanced fraction
is the length of the intersection, namely one minus the translation. -/
theorem overlap_fraction_half_unit_uniform {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) :
    (overlapUniformDensities t).fraction (1 / 2) = 1 - t := by
  have h (x : ℝ) : (overlapUniformDensities t).commonDensity x =
      (Icc t 1).indicator (fun _ => 1 / 2) x := by
    change overlapCommonDensity ((Icc (0 : ℝ) 1).indicator 1 x)
      ((Icc t (t + 1)).indicator 1 x) = _
    have hi : x ∈ Icc t 1 ↔ x ∈ Icc (0 : ℝ) 1 ∧ x ∈ Icc t (t + 1) := by
      simp only [mem_Icc]
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨⟨ht.trans h₁, h₂⟩, ⟨h₁, by linarith⟩⟩
      · rintro ⟨⟨_, h₂⟩, h₁, _⟩
        exact ⟨h₁, h₂⟩
    by_cases h₁ : x ∈ Icc (0 : ℝ) 1 <;> by_cases h₂ : x ∈ Icc t (t + 1) <;>
      norm_num [Set.indicator_apply, hi, h₁, h₂, overlapCommonDensity]
  rw [fraction_half, overlapMass, funext h, integral_indicator measurableSet_Icc, setIntegral_const,
    smul_eq_mul, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr h1)]
  ring

end CausalInference.PopulationAdjustment

