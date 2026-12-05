/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Designs.Randomized.RegressionAdjustment

/-!
# Regression adjustment in a four-unit experiment

A complete design assigns two of four units to treatment. Each unit has a scalar covariate
and two fixed potential outcomes.

## Main definitions

* `RegressionAdjustmentExample.outcomes`, `RegressionAdjustmentExample.covariate`, and
  `RegressionAdjustmentExample.design`: the population vectors and the randomization design.

## Main results

* `RegressionAdjustmentExample.variance_unadjusted_neyman` and
  `RegressionAdjustmentExample.variance_unadjusted_direct`: both calculations give `13/6`.
* `RegressionAdjustmentExample.unit_coefficients`: coefficients `(1, 1)` give mean `3`
  and variance `1/2`.
* `RegressionAdjustmentExample.population_slopes`, `RegressionAdjustmentExample.design_projection`,
  and `RegressionAdjustmentExample.variance_population_slopes`: population slopes `(5/2, 1)`
  yield projection coefficient `7/2` and variance `1/8`.
* `RegressionAdjustmentExample.observed_ols` and `RegressionAdjustmentExample.observed_interacted`:
  the fitted treatment coefficients on one assignment are `3/2` and `3`.

## References

* Peng Ding (2024), *A First Course in Causal Inference*, Chapman & Hall/CRC.
* Winston Lin (2013), *Agnostic notes on regression adjustments to experimental data:
  Reexamining Freedman's critique*, The Annals of Applied Statistics.
-/

@[expose] public section

namespace CausalInference.Randomized
namespace RegressionAdjustmentExample

open Finset

/-- The treated and control potential outcomes for the four units. -/
def outcomes : PotentialOutcomes (Fin 4) where
  y1 := ![3, 5, 4, 8]
  y0 := ![1, 2, 2, 3]

/-- The four covariate values. -/
def covariate : Fin 4 → ℝ := ![0, 1, 1, 2]

/-- The complete design treating two of four units. -/
noncomputable def design : Design (Fin 4) :=
  completeDesign 2 (by norm_num)

/-- The assignment in which the first two units are treated. -/
def allocation : Fin 4 → Bool := ![true, true, false, false]

private theorem counts : 2 + 2 = Fintype.card (Fin 4) := by norm_num

private theorem two_pos : 0 < (2 : ℕ) := by norm_num

private theorem on_support : allocation ∈ completeSupport 2 := by
  rw [fourUnit_completeSupport]
  simp [allocation]

private theorem treated_count : numTreated allocation = 2 := mem_completeSupport.mp on_support

private theorem varies : ∃ i j, covariate i ≠ covariate j := by
  exact ⟨0, 1, by norm_num [covariate]⟩

/-- The population covariate mean is one. -/
theorem covariate_mean : popMean covariate = 1 := by
  norm_num [popMean, covariate, Fin.sum_univ_four]

/-- The average treatment effect is three. -/
theorem treatment_effect : outcomes.ate = 3 := by
  norm_num [PotentialOutcomes.ate, PotentialOutcomes.unitEffect, outcomes, popMean,
    Fin.sum_univ_four]

/-- The adjusted potential outcomes have the same average treatment effect. -/
theorem adjusted_treatment_effect : (outcomes.adjust covariate 1 1).ate = 3 := by
  rw [ate_adjust, treatment_effect]

/-- On the first assignment the realized-count and adjusted-outcome calculations give
the same unit-coefficient contrast, `5/2`. -/
theorem adjusted_first_assignment :
    outcomes.diffInMeansAdjObs covariate 1 1 allocation = 5 / 2 ∧
      (outcomes.adjust covariate 1 1).diffInMeans 2 2 allocation = 5 / 2 := by
  rw [diffInMeansAdjObs_eq_diffInMeansAdj _ _ _ _ counts on_support,
    ← diffInMeansAdj_eq_diffInMeans_adjust]
  norm_num [PotentialOutcomes.diffInMeansAdj, regressionArmMean, PotentialOutcomes.observed,
    treatInd, outcomes, covariate, popMean, allocation, Fin.sum_univ_four]

/-- Neyman's formula gives the unadjusted design variance `13/6`. -/
theorem variance_unadjusted_neyman : design.variance (outcomes.diffInMeans 2 2) = 13 / 6 := by
  unfold design
  rw [neyman_variance outcomes counts two_pos two_pos]
  norm_num [PotentialOutcomes.varTreated, PotentialOutcomes.varControl, PotentialOutcomes.varEffect,
    PotentialOutcomes.unitEffect, outcomes, popVar, popMean, Fin.sum_univ_four]

private theorem expect_enum (f : (Fin 4 → Bool) → ℝ) :
    design.expect f =
      (f ![true, true, false, false] + f ![true, false, true, false] +
        f ![true, false, false, true] + f ![false, true, true, false] +
        f ![false, true, false, true] + f ![false, false, true, true]) / 6 := by
  simp only [design, completeDesign, Design.uniform_expect, fourUnit_card]
  rw [fourUnit_completeSupport, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

/-- Directly averaging the squared deviations over the six assignments gives `13/6`. -/
theorem variance_unadjusted_direct : design.variance (outcomes.diffInMeans 2 2) = 13 / 6 := by
  have hmean : design.expect (outcomes.diffInMeans 2 2) = 3 := by
    rw [expect_enum]
    norm_num [PotentialOutcomes.diffInMeans, treatInd, PotentialOutcomes.observed, outcomes,
      Fin.sum_univ_four]
  rw [Design.variance_eq_of_expect _ _ 3 hmean, expect_enum]
  norm_num [PotentialOutcomes.diffInMeans, treatInd, PotentialOutcomes.observed, outcomes,
    Fin.sum_univ_four]

/-- Unit slopes give design mean three and design variance one half. -/
theorem unit_coefficients :
    design.expect (outcomes.diffInMeansAdj covariate 1 1 2 2) = 3 ∧
      design.variance (outcomes.diffInMeansAdj covariate 1 1 2 2) = 1 / 2 := by
  unfold design
  refine ⟨(complete_diffInMeansAdj_unbiased _ _ _ _ counts two_pos two_pos).trans
    treatment_effect, ?_⟩
  rw [neyman_variance_adj _ _ _ _ counts two_pos two_pos]
  norm_num [PotentialOutcomes.adjust, PotentialOutcomes.unitEffect, outcomes, covariate,
    popVar, popMean, Fin.sum_univ_four]

/-- The population least-squares slopes are `5/2` under treatment and `1` under control. -/
theorem population_slopes :
    populationOlsSlope outcomes.y1 covariate = 5 / 2 ∧
      populationOlsSlope outcomes.y0 covariate = 1 := by
  norm_num [populationOlsSlope, popCov, popVar, popMean, outcomes, covariate,
    Fin.sum_univ_four]

/-- The mean of the covariate values in the treated arm. -/
noncomputable def treatedCovariateMean (a : Fin 4 → Bool) : ℝ :=
  regressionArmMean (treatInd a) 2 covariate

/-- The treated covariate mean has positive design variance, equal to `1/6`. -/
theorem treated_covariate_variance :
    0 < design.variance treatedCovariateMean ∧ design.variance treatedCovariateMean = 1 / 6 := by
  refine ⟨(variance_treated_regressionArmMean_pos_iff _ counts two_pos two_pos).mpr varies, ?_⟩
  unfold design treatedCovariateMean
  rw [variance_treated_regressionArmMean _ counts two_pos two_pos]
  norm_num [popVar, popMean, covariate, Fin.sum_univ_four]

/-- The design covariance divided by the treated covariate mean variance is `7/2`. -/
theorem design_projection :
    design.covariance (outcomes.diffInMeans 2 2) treatedCovariateMean /
      design.variance treatedCovariateMean = 7 / 2 := by
  have h := variance_diffInMeansAdj_projCoef outcomes covariate counts two_pos two_pos varies
  change (2 * populationOlsSlope outcomes.y1 covariate +
    2 * populationOlsSlope outcomes.y0 covariate) / 2 =
      design.covariance (outcomes.diffInMeans 2 2) treatedCovariateMean /
        design.variance treatedCovariateMean at h
  rw [← h, population_slopes.1, population_slopes.2]
  norm_num

private theorem design_covariance :
    design.covariance (outcomes.diffInMeans 2 2) treatedCovariateMean = 7 / 12 := by
  have h := (div_eq_iff treated_covariate_variance.1.ne').mp design_projection
  rw [h, treated_covariate_variance.2]
  norm_num

/-- The variance curve for the common coefficient `b` has linear coefficient `-7/3` and
quadratic coefficient `2/3`. -/
theorem variance_common_coefficient (b : ℝ) :
    design.variance (outcomes.diffInMeansAdj covariate b b 2 2) =
      13 / 6 - (7 / 3) * b + (2 / 3) * b ^ 2 := by
  rw [show design.variance (outcomes.diffInMeansAdj covariate b b 2 2) =
    design.variance (outcomes.diffInMeans 2 2) -
      2 * ((2 * b + 2 * b) / 2) *
        design.covariance (outcomes.diffInMeans 2 2) treatedCovariateMean +
      ((2 * b + 2 * b) / 2) ^ 2 * design.variance treatedCovariateMean from
    variance_diffInMeansAdj_quadratic _ _ _ _ counts two_pos two_pos,
    variance_unadjusted_neyman, design_covariance, treated_covariate_variance.2]
  ring

/-- The six adjusted contrasts at the population slopes, ordered by the treated pair. -/
theorem projection_values :
    ([allocation, ![true, false, true, false], ![true, false, false, true],
      ![false, true, true, false], ![false, true, false, true], ![false, false, true, true]] :
        List (Fin 4 → Bool)).map (outcomes.diffInMeansAdj covariate (5 / 2) 1 2 2) =
      [13 / 4, 11 / 4, 7 / 2, 5 / 2, 13 / 4, 11 / 4] := by
  norm_num [PotentialOutcomes.diffInMeansAdj, regressionArmMean, PotentialOutcomes.observed,
    treatInd, outcomes, covariate, popMean, allocation, Fin.sum_univ_four]

/-- The six adjusted contrasts at the population slopes have mean `3` and variance `1/8`. -/
theorem variance_population_slopes :
    design.expect (outcomes.diffInMeansAdj covariate (5 / 2) 1 2 2) = 3 ∧
      design.variance (outcomes.diffInMeansAdj covariate (5 / 2) 1 2 2) = 1 / 8 := by
  have hmean : design.expect (outcomes.diffInMeansAdj covariate (5 / 2) 1 2 2) = 3 := by
    rw [expect_enum]
    norm_num [PotentialOutcomes.diffInMeansAdj, regressionArmMean, PotentialOutcomes.observed,
      treatInd, outcomes, covariate, popMean, Fin.sum_univ_four]
  refine ⟨hmean, ?_⟩
  rw [Design.variance_eq_of_expect _ _ 3 hmean, expect_enum]
  norm_num [PotentialOutcomes.diffInMeansAdj, regressionArmMean, PotentialOutcomes.observed,
    treatInd, outcomes, covariate, popMean, Fin.sum_univ_four]

/-- The common slope `7/4` yields the same contrast at each assignment in the support. -/
theorem common_slope_same_contrast {a : Fin 4 → Bool} (ha : a ∈ completeSupport 2) :
    outcomes.diffInMeansAdj covariate (7 / 4) (7 / 4) 2 2 a =
      outcomes.diffInMeansAdj covariate (5 / 2) 1 2 2 a := by
  rw [diffInMeansAdj_eq_sub_mul _ _ _ _ counts two_pos two_pos ha,
    diffInMeansAdj_eq_sub_mul _ _ _ _ counts two_pos two_pos ha]
  norm_num

/-- The common slope `7/4` attains the same design variance, `1/8`. -/
theorem variance_common_slope :
    design.variance (outcomes.diffInMeansAdj covariate (7 / 4) (7 / 4) 2 2) = 1 / 8 := by
  rw [Design.variance_congr _ fun _ ha => common_slope_same_contrast ha]
  exact variance_population_slopes.2

/-- The population slopes attain the minimum over all fixed coefficients. -/
theorem variance_bound (b1 b0 : ℝ) :
    1 / 8 ≤ design.variance (outcomes.diffInMeansAdj covariate b1 b0 2 2) := by
  have h := variance_diffInMeansAdj_le outcomes covariate b1 b0 counts two_pos two_pos varies
  change design.variance (outcomes.diffInMeansAdj covariate _ _ 2 2) ≤ _ at h
  rwa [population_slopes.1, population_slopes.2, variance_population_slopes.2] at h

example : 0 ≤ design.variance (outcomes.diffInMeans 2 2) - 1 / 8 := by
  have h := variance_diffInMeansAdj_le_unadjusted outcomes covariate counts two_pos two_pos varies
  change design.variance (outcomes.diffInMeansAdj covariate _ _ 2 2) ≤ _ at h
  rw [population_slopes.1, population_slopes.2, variance_population_slopes.2] at h
  exact sub_nonneg.mpr h

example (b : ℝ) : design.variance (outcomes.diffInMeansAdj covariate b b 2 2) =
    1 / 8 + (1 / 6) * (2 * b - 7 / 2) ^ 2 := by
  have h := variance_diffInMeansAdj_completed_square outcomes covariate b b
    counts two_pos two_pos varies
  change design.variance (outcomes.diffInMeansAdj covariate b b 2 2) =
    design.variance (outcomes.diffInMeans 2 2) -
      design.covariance (outcomes.diffInMeans 2 2) treatedCovariateMean ^ 2 /
        design.variance treatedCovariateMean +
      design.variance treatedCovariateMean *
        ((2 * b + 2 * b) / 2 -
          design.covariance (outcomes.diffInMeans 2 2) treatedCovariateMean /
            design.variance treatedCovariateMean) ^ 2 at h
  rw [variance_unadjusted_neyman, design_projection, design_covariance,
    treated_covariate_variance.2] at h
  rw [h]
  ring

/-- The treatment-only fit has intercept `5/2` and treatment coefficient `3/2`, which
equals the observed difference in means. -/
theorem observed_ols :
    IsTreatmentOls outcomes allocation (5 / 2) (3 / 2) ∧
      outcomes.diffInMeansObs allocation = 3 / 2 := by
  have fit : IsTreatmentOls outcomes allocation (5 / 2) (3 / 2) := by
    norm_num [IsTreatmentOls, PotentialOutcomes.observed, treatInd, outcomes, allocation,
      Fin.sum_univ_four]
  refine ⟨fit, (olsSlope_treat_eq_diffInMeansObs _ _ _ _ ?_ ?_ fit).symm⟩ <;>
    norm_num [treated_count]

/-- The interacted fit has treatment coefficient `3`, obtained by adjusting the
observed arm means with within-arm slopes `2` and `1`. -/
theorem observed_interacted :
    IsInteractedTreatmentOls outcomes covariate allocation 2 3 1 1 ∧
      outcomes.diffInMeansAdjObs covariate 2 1 allocation = 3 := by
  have fit : IsInteractedTreatmentOls outcomes covariate allocation 2 3 1 1 := by
    norm_num [IsInteractedTreatmentOls, PotentialOutcomes.observed, treatInd, outcomes,
      covariate, popMean, allocation, Fin.sum_univ_four]
  have vt : 0 < regressionArmCovariateSS (treatInd allocation) (numTreated allocation)
      covariate := by
    rw [treated_count]
    norm_num [regressionArmCovariateSS, regressionArmMean, treatInd, covariate,
      allocation, Fin.sum_univ_four]
  have vc : 0 < regressionArmCovariateSS (fun i => 1 - treatInd allocation i)
      (Fintype.card (Fin 4) - numTreated allocation) covariate := by
    rw [treated_count]
    norm_num [regressionArmCovariateSS, regressionArmMean, treatInd, covariate,
      allocation, Fin.sum_univ_four]
  have h := olsSlope_treat_interacted_eq outcomes covariate allocation 2 3 1 1
    (by norm_num [treated_count]) (by norm_num [treated_count]) vt vc fit
  have bt : withinArmOlsSlope (treatInd allocation) (numTreated allocation) covariate
      (outcomes.observed allocation) = 2 := by
    rw [treated_count]
    norm_num [withinArmOlsSlope, regressionArmCovariateSS, regressionArmMean, treatInd, covariate,
      PotentialOutcomes.observed, outcomes, allocation, Fin.sum_univ_four]
  have bc : withinArmOlsSlope (fun i => 1 - treatInd allocation i)
      (Fintype.card (Fin 4) - numTreated allocation) covariate
      (outcomes.observed allocation) = 1 := by
    rw [treated_count]
    norm_num [withinArmOlsSlope, regressionArmCovariateSS, regressionArmMean, treatInd, covariate,
      PotentialOutcomes.observed, outcomes, allocation, Fin.sum_univ_four]
  rw [bt, bc] at h
  exact ⟨fit, h.symm⟩

end RegressionAdjustmentExample
end CausalInference.Randomized
