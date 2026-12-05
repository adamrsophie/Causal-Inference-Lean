/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.OwenTProbability

/-!
# Instances for Owen's T function

## Main results

* `owenT_zero_one_value`: the T function at threshold zero and unit slope is one eighth.
* `owenT_one_one_bound`: an exponential bound at threshold one and unit slope.

* `stdNormalPair_wedge_zero_one`, `stdNormalPair_wedge_neg_one_abs`: wedges of unit slope.
* `stdNormalPair_wedge_neg_one_counterexample`: an unreflected negative threshold gives a
  different probability.

## References

* D. B. Owen (1956), Tables for computing bivariate normal probabilities,
  Annals of Mathematical Statistics 27, 1075 to 1090.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Real

namespace CausalInference.BiasAnalysis

open IndirectComparisonBias

/-- The standard normal wedge at threshold zero and unit slope has mass one eighth. -/
theorem owenT_zero_one_value : owenT 0 1 = 1 / 8 := by
  rw [owenT_zero_left, Real.arctan_one]
  have := Real.pi_pos
  field_simp
  norm_num

/-- At threshold one and unit slope, the upper bound is the exponential of minus one half
divided by eight. -/
theorem owenT_one_one_bound : owenT 1 1 ≤ (1 / 8) * Real.exp (-1 / 2) := by
  calc
    _ ≤ (Real.arctan 1 / (2 * π)) * Real.exp (-(1 ^ 2 / 2)) :=
      owenT_le_exp_mul_arctan 1 (by norm_num)
    _ = _ := by
      rw [← owenT_zero_left, owenT_zero_one_value]
      norm_num

/-- The probability of the unit wedge above zero is one eighth. -/
theorem stdNormalPair_wedge_zero_one :
    stdNormalPair.real {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < p.1} = 1 / 8 := by
  simpa only [one_mul, owenT_zero_one_value] using
    measureReal_stdNormalPair_wedge (h := 0) (a := 1) (by norm_num) (by norm_num)

/-- The reflected threshold at minus one gives the unit-slope T value at one. -/
theorem stdNormalPair_wedge_neg_one_abs :
    stdNormalPair.real {p : ℝ × ℝ | 1 < p.1 ∧ 0 < p.2 ∧ p.2 < p.1} =
      owenT 1 1 := by
  simpa only [abs_neg, abs_one, one_mul, owenT_neg_left] using
    measureReal_stdNormalPair_wedge_abs (-1) (a := 1) (by norm_num)

/-- A negative threshold in the wedge is not the threshold in Owen's T. -/
theorem stdNormalPair_wedge_neg_one_counterexample :
    stdNormalPair.real {p : ℝ × ℝ | -1 < p.1 ∧ 0 < p.2 ∧ p.2 < p.1} ≠ owenT (-1) 1 := by
  have hm := measureReal_stdNormalPair_wedge_max (-1) (a := 1) (by norm_num)
  rw [max_eq_right (by norm_num : (-1 : ℝ) ≤ 0), owenT_zero_one_value] at hm
  simp only [one_mul] at hm
  rw [hm, owenT_neg_left]
  refine ne_of_gt (owenT_one_one_bound.trans_lt ?_)
  have he : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end CausalInference.BiasAnalysis
