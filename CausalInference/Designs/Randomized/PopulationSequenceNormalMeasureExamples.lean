/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Designs.Randomized.PopulationSequenceNormalMeasure
public import CausalInference.Designs.Randomized.PopulationSequenceExamples

/-!
# Measure examples for complete randomization

## Main results

* `four_unit_allocation_measure_moments`: mean and variance of the four-unit contrast.
* `four_unit_allocation_measure_tail`: the real mass of an error event.
* `four_unit_constant_in_distribution`: convergence to a point mass for a constant statistic.

## References

* X. Li and P. Ding (2017), General forms of finite population central limit theorems with
  applications to causal inference, Journal of the American Statistical Association 112,
  1759 to 1769.
-/

@[expose] public section

namespace CausalInference.Randomized

open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction

/-- The four-unit contrast has integral two and variance seven halves. -/
theorem four_unit_allocation_measure_moments :
    let d := completeDesign (ι := Fin 4) 2 (by decide)
    (∫ a, fourUnitPO.diffInMeans 2 2 a ∂d.allocationMeasure) = 2 ∧
      ProbabilityTheory.variance (fourUnitPO.diffInMeans 2 2) d.allocationMeasure = 7 / 2 := by
  dsimp only
  rw [← Design.expect_eq_integral, ← Design.variance_eq_measureVariance]
  exact ⟨fourUnit_expect_direct, fourUnit_variance_direct⟩

/-- In the four-unit population the allocation measure assigns mass two thirds to the
event of absolute estimation error at least one. -/
theorem four_unit_allocation_measure_tail :
    (PopulationSequence.boundedArmExample.designMeasure 0).real
      {a | 1 ≤ |fourUnitPO.diffInMeans 2 2 a - fourUnitPO.ate|} = 2 / 3 := by
  change ((PopulationSequence.boundedArmExample.design 0).allocationMeasure).real _ = _
  rw [← Design.prob_eq_measureReal]
  exact PopulationSequence.bounded_arm_tail 0

/-- The constant statistic two on the four-unit sequence converges to the point mass at two. -/
theorem four_unit_constant_in_distribution :
    TendstoInDistribution (fun (_ : ℕ) _ => (2 : ℝ)) atTop id
      PopulationSequence.boundedArmExample.designMeasure (Measure.dirac 2) := by
  apply (PopulationSequence.boundedArmExample.tendstoInDistribution_iff_tendsto_designExpect
    _ _).2
  intro g
  simp only [Design.expect_const, integral_dirac]
  exact tendsto_const_nhds

end CausalInference.Randomized
