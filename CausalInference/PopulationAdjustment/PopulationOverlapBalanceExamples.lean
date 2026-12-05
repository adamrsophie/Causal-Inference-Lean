/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.PopulationOverlapBalance

/-!
# Numerical instances of overlap balance

## Main results

* `study_overlap_point_law_example` gives both weighted point laws with mass one half.
* `study_overlap_weight_product_example` gives a common density of six fifths at one point.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.PopulationAdjustment

open MeasureTheory PointTreatment

/-- For identical point laws, either weighted measure is one half of the point mass. -/
theorem study_overlap_point_law_example (s : Bool) :
    ((Measure.dirac ()).withDensity
      (fun _ => ENNReal.ofReal (overlapArmWeight s (offsetStudyPropensity 1 1) s))) =
      ENNReal.ofReal (1 / 2) • Measure.dirac () := by
  have h := study_overlap_weighted_measure (Measure.dirac ())
    (f₁ := fun _ => 1) (f₀ := fun _ => 1) measurable_const measurable_const
    (fun _ => zero_le_one) (fun _ => zero_le_one) s
  cases s <;> norm_num [overlapCommonDensity] at h ⊢ <;> exact h

/-- With density values three and two, either weighted density is six fifths. -/
theorem study_overlap_weight_product_example (s : Bool) :
    (if s then 3 else 2) * overlapArmWeight s (offsetStudyPropensity 3 2) s = 6 / 5 := by
  rw [overlap_weight_mul_density (by norm_num) (by norm_num)]
  norm_num [overlapCommonDensity]

end CausalInference.PopulationAdjustment

