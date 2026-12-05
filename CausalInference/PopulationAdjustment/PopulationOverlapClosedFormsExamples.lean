/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.PopulationOverlapClosedForms

/-!
# Closed form population overlap examples

## Main results

* `overlap_fraction_bernoulli_example` gives three quarters for one quarter and three quarters.
* `overlap_fraction_three_cell_example` gives five sixths for two three point laws.
* `overlap_fraction_uniform_example` gives one half for unit intervals shifted by one half.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.PopulationAdjustment

open MeasureTheory
open scoped unitInterval

/-- Bernoulli laws with success probabilities one quarter and three quarters give three quarters. -/
theorem overlap_fraction_bernoulli_example :
    let a : I := ⟨1 / 4, by constructor <;> norm_num⟩
    let b : I := ⟨3 / 4, by constructor <;> norm_num⟩
    (overlapBernoulliDensities a b).fraction (1 / 2) = 3 / 4 := by
  intro a b
  rw [overlap_fraction_half_bernoulli]
  norm_num [overlapCommonDensity, a, b]

/-- The three cell masses are reversed between the two study laws. -/
noncomputable def overlapThreeCellDensities :
    OverlapDensityPair (Measure.count : Measure (Fin 3)) where
  density s := if s then ![1 / 2, 1 / 3, 1 / 6] else ![1 / 6, 1 / 3, 1 / 2]
  measurable_density _ := measurable_of_finite _
  nonneg_density s i := by cases s <;> fin_cases i <;> norm_num
  integrable_density _ := Integrable.of_finite
  integral_density s := by
    rw [integral_count, Fin.sum_univ_three]
    cases s <;> norm_num

/-- The measures with reversed cell masses have a balanced fraction of five sixths. -/
theorem overlap_fraction_three_cell_example :
    overlapThreeCellDensities.fraction (1 / 2) = 5 / 6 := by
  rw [overlap_fraction_half_count]
  norm_num [Fin.sum_univ_three, overlapThreeCellDensities, overlapCommonDensity]

/-- The uniform laws on zero to one and on one half to three halves have fraction one half. -/
theorem overlap_fraction_uniform_example :
    (overlapUniformDensities (1 / 2)).fraction (1 / 2) = 1 / 2 := by
  rw [overlap_fraction_half_unit_uniform (by norm_num) (by norm_num)]
  norm_num

end CausalInference.PopulationAdjustment

