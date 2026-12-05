/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.PopulationOverlapFraction

/-!
# Numerical population overlap fractions

## Main definitions

* `overlapBernoulliDensities` describes two Bernoulli covariate laws.

## Main results

* `overlap_fraction_changes_with_proportion` gives different fractions for a fixed law pair.
* `overlap_fraction_balanced_example` gives the balanced fraction and overlap coefficient.
* `overlap_fraction_boundary_examples` gives the coinciding and singular cases.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.PopulationAdjustment

open MeasureTheory PointTreatment OverlapDensityPair
open scoped unitInterval

/-- Bernoulli laws on the two covariate values with success probabilities `a` and `b`. -/
noncomputable def overlapBernoulliDensities (a b : I) :
    OverlapDensityPair (Measure.count : Measure Bool) where
  density s x :=
    let t : ℝ := if s then (a : ℝ) else (b : ℝ)
    if x then t else 1 - t
  measurable_density _ := measurable_of_finite _
  nonneg_density s x := by
    cases s <;> cases x <;> simp only [Bool.false_eq_true, ite_true, ite_false]
    · exact sub_nonneg.mpr b.2.2
    · exact b.2.1
    · exact sub_nonneg.mpr a.2.2
    · exact a.2.1
  integrable_density _ := Integrable.of_finite
  integral_density s := by
    rw [integral_count, Fintype.sum_bool]
    cases s <;> simp

/-- The first study is certain of success and the other study is fair. -/
noncomputable def overlapAsymmetricExample : OverlapDensityPair (Measure.count : Measure Bool) :=
  overlapBernoulliDensities 1 ⟨1 / 2, by constructor <;> norm_num⟩

/-- The asymmetric pair has common overlap mass one third. -/
theorem overlap_mass_asymmetric_example : overlapAsymmetricExample.overlapMass = 1 / 3 := by
  norm_num [overlapMass, commonDensity, overlapCommonDensity, overlapAsymmetricExample,
    overlapBernoulliDensities, integral_count, Fintype.sum_bool]

/-- The asymmetric pair has second moment `(2 - p) / 9` at study one proportion `p`. -/
theorem overlap_second_moment_asymmetric_example (p : ℝ) :
    overlapAsymmetricExample.secondMoment p = (2 - p) / 9 := by
  norm_num [secondMoment, secondDensity, commonDensity, overlapCommonDensity, weight,
    overlapArmWeight, offsetStudyPropensity, overlapAsymmetricExample, overlapBernoulliDensities,
    integral_count, Fintype.sum_bool]
  ring

/-- At the shared point, the second moment density at proportion three quarters is
five thirty-sixths. -/
theorem overlap_second_density_asymmetric_example :
    overlapAsymmetricExample.secondDensity (3 / 4) true = 5 / 36 := by
  rw [secondDensity_eq_density_formula]
  norm_num [overlapAsymmetricExample, overlapBernoulliDensities]

/-- Changing the study one proportion from one quarter to three quarters, at fixed laws,
changes the population fraction from four sevenths to four fifths. -/
theorem overlap_fraction_changes_with_proportion :
    overlapAsymmetricExample.fraction (1 / 4) = 4 / 7 ∧
      overlapAsymmetricExample.fraction (3 / 4) = 4 / 5 := by
  constructor <;>
    rw [fraction_eq_moments _ (by norm_num) (by norm_num), overlap_mass_asymmetric_example,
      overlap_second_moment_asymmetric_example] <;> norm_num

/-- At study one proportion three quarters the pooled law is a probability law with
mean weight one third and second moment five thirty-sixths. -/
theorem overlap_population_moments_example :
    IsProbabilityMeasure (overlapAsymmetricExample.pooledLaw (3 / 4)) ∧
      (∫ z, overlapAsymmetricExample.weight z ∂overlapAsymmetricExample.pooledLaw (3 / 4)) =
        1 / 3 ∧
      (∫ z, overlapAsymmetricExample.weight z ^ 2 ∂overlapAsymmetricExample.pooledLaw (3 / 4)) =
        5 / 36 := by
  refine ⟨isProbabilityMeasure_pooledLaw _ (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [integral_weight _ (by norm_num) (by norm_num), overlap_mass_asymmetric_example]
  · rw [integral_weight_sq _ (by norm_num) (by norm_num), overlap_second_moment_asymmetric_example]
    norm_num

/-- For a certain and a fair study, the balanced population fraction is two thirds,
the overlap coefficient is one half, and the total variation norm is one. -/
theorem overlap_fraction_balanced_example :
    overlapAsymmetricExample.fraction (1 / 2) = 2 / 3 ∧
      overlapAsymmetricExample.overlapCoefficient = 1 / 2 ∧
      tvDist (overlapAsymmetricExample.armLaw true) (overlapAsymmetricExample.armLaw false) = 1 :=
    by
  have hk : overlapAsymmetricExample.overlapCoefficient = 1 / 2 := by
    norm_num [overlapCoefficient, overlapAsymmetricExample, overlapBernoulliDensities,
      integral_count, Fintype.sum_bool]
  have ht := overlapAsymmetricExample.overlapCoefficient_eq_one_sub_half_tvDist
  rw [hk] at ht
  refine ⟨?_, hk, by linarith⟩
  rw [overlapAsymmetricExample.fraction_half, overlap_mass_asymmetric_example]
  norm_num

/-- For the asymmetric pair, triangular discrimination is two thirds and the total
variation bounds on the fraction are one half and one. -/
theorem overlap_balanced_diagnostics_example :
    (∫ x, overlapAsymmetricExample.triangularDensity x ∂Measure.count) = 2 / 3 ∧
      1 / 2 ≤ overlapAsymmetricExample.fraction (1 / 2) ∧
      overlapAsymmetricExample.fraction (1 / 2) ≤ 1 := by
  have ht := overlapAsymmetricExample.fraction_half_eq_triangular
  rw [overlap_fraction_balanced_example.1] at ht
  have hb := overlapAsymmetricExample.fraction_half_tv_bounds
  rw [overlap_fraction_balanced_example.2.2] at hb
  exact ⟨by linarith, by linarith [hb.1], by linarith [hb.2]⟩

/-- Identical fair laws yield fraction one under unequal proportions; laws concentrated at
opposite points yield balanced fraction zero and are mutually singular. -/
theorem overlap_fraction_boundary_examples :
    let fair : I := ⟨1 / 2, by constructor <;> norm_num⟩
    let matching := overlapBernoulliDensities fair fair
    let singular := overlapBernoulliDensities 1 0
    matching.fraction (3 / 4) = 1 ∧ matching.fraction (1 / 2) = 1 ∧
      singular.fraction (1 / 2) = 0 ∧ singular.armLaw true ⟂ₘ singular.armLaw false := by
  intro fair matching singular
  have hzero : singular.fraction (1 / 2) = 0 := by
    rw [singular.fraction_half]
    norm_num [overlapMass, commonDensity, overlapCommonDensity, singular, overlapBernoulliDensities,
      integral_count, Fintype.sum_bool]
  have heq : matching.density true =ᵐ[Measure.count] matching.density false :=
    ae_of_all _ fun _ => rfl
  exact ⟨matching.fraction_eq_one_of_ae_eq (by norm_num) (by norm_num) heq,
    matching.fraction_half_eq_one_iff.mpr heq, hzero,
    singular.fraction_half_eq_zero_iff.mp hzero⟩

end CausalInference.PopulationAdjustment

