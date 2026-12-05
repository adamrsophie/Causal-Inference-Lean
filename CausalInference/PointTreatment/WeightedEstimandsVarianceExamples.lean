/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.WeightedEstimandsVariance
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Variance comparisons on two covariate cells

Two equally probable cells have propensity scores one quarter and one half.

## Main results

* `two_cell_variances` evaluates the overlap tilt, the unit tilt, and both singleton tilts.
* `two_cell_overlap_le_trimming` instantiates the comparison with every trimming set.

## References

* F. Li, K. L. Morgan and A. M. Zaslavsky (2018), *Balancing Covariates via Propensity Score
  Weighting*, Journal of the American Statistical Association 113, 390 to 400.
-/

@[expose] public section

namespace CausalInference.PointTreatment.WeightedVarianceExample

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

/-- The covariate law gives the same probability to both cells. -/
noncomputable def covLaw : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

/-- The propensity scores are one half and one quarter. -/
noncomputable def prop (x : Bool) : ℝ := if x then 1 / 2 else 1 / 4

instance : IsProbabilityMeasure covLaw := by
  unfold covLaw
  infer_instance

private theorem prop_range (x : Bool) : prop x ∈ Ioo (0 : ℝ) 1 := by
  cases x <;> norm_num [prop, mem_Ioo]

/-- Both cells have unit arm variance. The overlap tilt improves on the unit and singleton tilts. -/
theorem two_cell_variances :
    weightedEffectVariance covLaw prop 1 1 (overlapTilt prop) = 32 / 7 ∧
    weightedEffectVariance covLaw prop 1 1 1 = 14 / 3 ∧
    weightedEffectVariance covLaw prop 1 1 (({true} : Set Bool).indicator 1) = 8 ∧
    weightedEffectVariance covLaw prop 1 1 (({false} : Set Bool).indicator 1) = 32 / 3 := by
  have h := weightedEffectVariance_overlap_min (ν := covLaw) (e := prop) (v := 1)
    (h := 1) Measurable.of_discrete (ae_of_all _ prop_range) (by norm_num)
    Integrable.of_finite (by
      change 0 < ∫ _ : Bool, (1 : ℝ) ∂covLaw
      rw [integral_const, probReal_univ, one_smul]
      exact zero_lt_one) Integrable.of_finite
  change weightedEffectVariance covLaw prop 1 1 (overlapTilt prop) =
    1 / (∫ x, overlapTilt prop x ∂covLaw) ∧ _ at h
  rw [h.1]
  simp only [weightedEffectVariance, covLaw, integral_bernoulliMeasure, smul_eq_mul]
  norm_num [overlapTilt, prop, Pi.one_apply, Set.indicator_apply]

/-- Trimming at three tenths retains the higher propensity cell and gives objective eight. -/
theorem two_cell_trim_variance :
    trimRegion prop (3 / 10) = {true} ∧
    trimmingObjective covLaw prop (trimRegion prop (3 / 10)) = 8 := by
  have hA : trimRegion prop (3 / 10) = {true} := by
    ext x
    cases x <;> norm_num [trimRegion, prop]
  have hp : covLaw.real {true} = 1 / 2 := by
    unfold covLaw
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem] <;> simp
  have h := weightedEffectVariance_indicator (ν := covLaw) (e := prop) (v := 1)
    prop_range (by norm_num) (measurableSet_singleton true) (by rw [hp]; norm_num)
    (Integrable.of_finite.integrableOn)
  change ENNReal.ofReal (weightedEffectVariance covLaw prop 1 1 _) = _ at h
  refine ⟨hA, ?_⟩
  rw [hA, two_cell_variances.2.2.1] at *
  simpa using h.symm

/-- The overlap variance is bounded above by every positive-mass trimming objective. -/
theorem two_cell_overlap_le_trimming {A : Set Bool} (hA : 0 < covLaw.real A) :
    ENNReal.ofReal (32 / 7) ≤ trimmingObjective covLaw prop A := by
  have h := weightedEffectVariance_overlap_le_trimmingObjective
    (ν := covLaw) (e := prop) (v := 1) Measurable.of_discrete prop_range
    (by norm_num) MeasurableSet.of_discrete hA
  change ENNReal.ofReal (weightedEffectVariance covLaw prop 1 1 _) ≤ _ at h
  simpa only [two_cell_variances.1, ENNReal.ofReal_one, one_mul] using h

end CausalInference.PointTreatment.WeightedVarianceExample
