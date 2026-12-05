/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.PopulationOverlapPropensity

/-!
# Numerical instances of the study membership offset

## Main results

* `study_membership_identical_point_laws` gives the joint mass on a shared covariate point.
* `sigmoid_offset_study_membership_example` computes the offset for unequal study sizes.
* `offset_study_propensity_agreement_example` checks the balanced and boundary cases.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.PopulationAdjustment

open MeasureTheory

/-- With identical point masses and sample sizes three and one, the score is three quarters
and its weighted covariate measure has total mass three quarters. -/
theorem study_membership_identical_point_laws :
    studyMembershipPropensity 3 1 1 1 = 3 / 4 ∧
      ((Measure.dirac ()).withDensity
        (fun _ => ENNReal.ofReal (studyMembershipPropensity 3 1 1 1))).real Set.univ = 3 / 4 := by
  have h := study_membership_submeasure (Measure.dirac ())
    (f₁ := fun _ => 1) (f₀ := fun _ => 1) measurable_const measurable_const
    (fun _ => zero_le_one) (fun _ => zero_le_one) (n₁ := 3) (n₀ := 1) (by norm_num) (by norm_num)
  have hscore : studyMembershipPropensity 3 1 1 1 = 3 / 4 := by
    norm_num [studyMembershipPropensity]
  norm_num [studyMixtureDensity] at h
  refine ⟨hscore, ?_⟩
  rw [withDensity_const, h]
  norm_num [measureReal_def, smul_apply, ENNReal.toReal_ofReal]

/-- For sizes three and one and densities three and two, the offset score is three fifths. -/
theorem sigmoid_offset_study_membership_example :
    Real.sigmoid (EffectMeasure.logit (studyMembershipPropensity 3 1 3 2) -
      Real.log 3 + Real.log 1) = 3 / 5 := by
  rw [sigmoid_offset_study_membership (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [offsetStudyPropensity]

/-- Equal densities two and two yield one half. Densities two and zero yield one. -/
theorem offset_study_propensity_agreement_example :
    offsetStudyPropensity 2 2 = 1 / 2 ∧ offsetStudyPropensity 2 0 = 1 :=
  ⟨(offset_study_propensity_eq_half_iff (by norm_num)).2 rfl,
    (offset_study_propensity_boundary (by norm_num)).1⟩

/-- Densities two and three on a point multiply to a measure of mass six. -/
theorem with_density_real_product_example :
    ((Measure.dirac ()).withDensity (fun _ => ENNReal.ofReal 2)).withDensity
        (fun _ => ENNReal.ofReal 3) = ENNReal.ofReal 6 • Measure.dirac () := by
  rw [with_density_real_product _ measurable_const measurable_const (fun _ => by norm_num)]
  norm_num [withDensity_const]

end CausalInference.PopulationAdjustment

