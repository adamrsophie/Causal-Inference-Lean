/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.PopulationOverlapSampleSize

/-!
# Numerical instances of overlap effective sample size

## Main results

* `overlap_sample_size_unequal_weights_example` gives an effective sample size of eight fifths.
* `overlap_sample_size_half_example` gives an effective sample size of two.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.PopulationAdjustment

open PointTreatment

/-- Two observations have complementary weights one quarter and three quarters, so their
effective sample size is eight fifths and the percentage is eighty. -/
theorem overlap_sample_size_unequal_weights_example :
    let S : Fin 2 → Bool := ![true, false]
    let e : Fin 2 → ℝ := fun _ => 3 / 4
    overlapSampleESS S e = 8 / 5 ∧ overlapSamplePercent S e = 80 ∧
      0 < overlapSampleESS S e ∧ overlapSamplePercent S e ≤ 100 := by
  intro S e
  have hb := overlap_sample_ess_bounds (by decide : 0 < 2) S e (fun _ => by norm_num [e])
  have hess : overlapSampleESS S e = 8 / 5 := by
    norm_num [overlapSampleESS, ess, Fin.sum_univ_two, S, e, overlapArmWeight]
  refine ⟨hess, ?_, hb.1, hb.2.2.2⟩
  norm_num [overlapSamplePercent, hess]

/-- With the half propensity, one observation per arm retains the full sample size of two. -/
theorem overlap_sample_size_half_example :
    overlapSampleESS (![true, false] : Fin 2 → Bool) (fun _ => 1 / 2) = 2 := by
  exact overlap_sample_ess_half (by decide) _

end CausalInference.PopulationAdjustment

