/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Designs.Randomized.RegressionAdjustmentEstimatedVariance
public import CausalInference.Designs.Randomized.RegressionAdjustmentEstimated
public import CausalInference.Designs.Randomized.RegressionAdjustmentExamples

/-!
# Finite-population examples of regression adjustment

## Main definitions

* `RegressionAdjustmentEstimatedExample.biasedCovariate`,
  `RegressionAdjustmentEstimatedExample.biasedOutcomes`,
  `RegressionAdjustmentEstimatedExample.symmetricCovariate`, and
  `RegressionAdjustmentEstimatedExample.symmetricOutcomes`: two six-unit populations.
* `RegressionAdjustmentEstimatedExample.sixUnitDesign`: the complete design with three units
  in each arm.

## Main results

* `RegressionAdjustmentEstimatedExample.fixed_variance_estimate`: in a four-unit experiment,
  the fixed unit slopes give variance `1/2` and expected Neyman variance estimate `1`.
* `RegressionAdjustmentEstimatedExample.four_unit_estimated_error` and
  `RegressionAdjustmentEstimatedExample.four_unit_covariance_bias`: an assignment error and
  a design bias computed using the fitted-slope identities.
* `RegressionAdjustmentEstimatedExample.six_unit_slopes_exist`: both slopes exist throughout
  the support for both populations.
* `RegressionAdjustmentEstimatedExample.biased_adjustment_expectation` and
  `RegressionAdjustmentEstimatedExample.symmetric_adjustment_expectation`: enumeration gives
  biases of `-7/90` and `0`, respectively.

## References

* David A. Freedman (2008), *On regression adjustments to experimental data*,
  Advances in Applied Mathematics, 40(2), 180 to 193.
* Winston Lin (2013), *Agnostic notes on regression adjustments to experimental data:
  Reexamining Freedman's critique*, The Annals of Applied Statistics.
-/

@[expose] public section

namespace CausalInference.Randomized.RegressionAdjustmentEstimatedExample

open Finset

/-- For two units per arm, fixed unit slopes give a conservative estimate with expectation
one and actual design variance one half. -/
theorem fixed_variance_estimate :
    let po := RegressionAdjustmentExample.outcomes
    let x := RegressionAdjustmentExample.covariate
    let d := RegressionAdjustmentExample.design
    d.variance (po.diffInMeansAdj x 1 1 2 2) ≤ d.expect (po.adjust x 1 1).neymanVarEst ∧
      d.expect (po.adjust x 1 1).neymanVarEst = 1 ∧
      d.variance (po.diffInMeansAdj x 1 1 2 2) = 1 / 2 := by
  dsimp only
  have hn : 2 + 2 = Fintype.card (Fin 4) := by norm_num
  refine ⟨(complete_neymanVarEst_adjust_conservative _ _ 1 1 hn (by decide) (by decide)).1,
    ?_, RegressionAdjustmentExample.unit_coefficients.2⟩
  rw [RegressionAdjustmentExample.design, complete_neymanVarEst_expect _ hn (by decide)
    (by decide)]
  norm_num [PotentialOutcomes.varTreated, PotentialOutcomes.varControl, PotentialOutcomes.adjust,
    RegressionAdjustmentExample.outcomes, RegressionAdjustmentExample.covariate, popVar,
    popMean, Fin.sum_univ_four]

/-- Four distinct covariate values, with two units assigned to each arm. -/
def fourUnitCovariate : Fin 4 → ℝ := ![0, 1, 2, 3]

private theorem four_unit_ss_pos {a : Fin 4 → Bool} (ha : a ∈ completeSupport 2) :
    0 < regressionArmCovariateSS (treatInd a) 2 fourUnitCovariate ∧
      0 < regressionArmCovariateSS (fun i => 1 - treatInd a i) 2 fourUnitCovariate := by
  simp only [fourUnit_completeSupport, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [regressionArmCovariateSS, regressionArmMean, fourUnitCovariate, treatInd,
      Fin.sum_univ_four]

/-- Treating the first two units gives a fitted-slope error of `3/2`. -/
theorem four_unit_estimated_error :
    RegressionAdjustmentExample.outcomes.diffInMeansAdjEstimated fourUnitCovariate
        RegressionAdjustmentExample.allocation - RegressionAdjustmentExample.outcomes.ate =
      3 / 2 := by
  open RegressionAdjustmentExample in
  have h1 : numTreated allocation = 2 := by decide
  have h0 : Fintype.card (Fin 4) - numTreated allocation = 2 := by decide
  have hv := four_unit_ss_pos (a := RegressionAdjustmentExample.allocation) (by decide)
  rw [diffInMeansAdjEstimated_sub_ate _ _ _ (by rw [h1]; exact hv.1)
    (by rw [h0]; exact hv.2), h0, h1,
    RegressionAdjustmentExample.treatment_effect]
  simp only [PotentialOutcomes.diffInMeansAdjObs, PotentialOutcomes.sampleTreatedOlsSlope,
    PotentialOutcomes.sampleControlOlsSlope, h1]
  norm_num [PotentialOutcomes.diffInMeansAdj,
    withinArmOlsSlope, populationOlsSlope, popCov, popVar, regressionArmCovariateSS,
    regressionArmMean, fourUnitCovariate, PotentialOutcomes.observed,
    RegressionAdjustmentExample.outcomes, RegressionAdjustmentExample.allocation,
    treatInd, popMean, Fin.sum_univ_four]

private theorem expect_four (f : (Fin 4 → Bool) → ℝ) :
    (completeDesign 2 (by decide)).expect f =
      (f ![true, true, false, false] + f ![true, false, true, false] +
        f ![true, false, false, true] + f ![false, true, true, false] +
        f ![false, true, false, true] + f ![false, false, true, true]) / 6 := by
  simp only [completeDesign, Design.uniform_expect, fourUnit_card]
  rw [fourUnit_completeSupport, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

/-- Evaluating the signed covariance formula gives a fitted-slope bias of `-5/12`. -/
theorem four_unit_covariance_bias :
    RegressionAdjustmentExample.design.expect
        (RegressionAdjustmentExample.outcomes.diffInMeansAdjEstimated fourUnitCovariate) -
      RegressionAdjustmentExample.outcomes.ate = -(5 / 12) := by
  have hn : 2 + 2 = Fintype.card (Fin 4) := by decide
  change (completeDesign 2 (by decide)).expect
    (RegressionAdjustmentExample.outcomes.diffInMeansAdjEstimated fourUnitCovariate) - _ = _
  rw [complete_diffInMeansAdjEstimated_bias _ _ hn (by decide) (by decide)
    (fun _ => four_unit_ss_pos)]
  simp only [Design.covariance, expect_four]
  norm_num [PotentialOutcomes.sampleTreatedOlsSlope, PotentialOutcomes.sampleControlOlsSlope,
    withinArmOlsSlope, regressionArmCovariateSS, regressionArmMean, fourUnitCovariate,
    PotentialOutcomes.observed, RegressionAdjustmentExample.outcomes, treatInd, numTreated,
    Fin.sum_univ_four, Fin.card_filter_univ_succ]

/-- Unequally spaced covariate levels with two units at each level. -/
def biasedCovariate : Fin 6 → ℝ := ![0, 0, 1, 1, 3, 3]

/-- Only the two units at the highest covariate level have a nonzero outcome under
treatment. All control outcomes are zero. -/
def biasedOutcomes : PotentialOutcomes (Fin 6) where
  y1 := ![0, 0, 0, 0, 1, 1]
  y0 := fun _ => 0

/-- Equally spaced covariate levels symmetric about zero. -/
def symmetricCovariate : Fin 6 → ℝ := ![-1, -1, 0, 0, 1, 1]

/-- The treated and control potential outcomes for the symmetric covariate population. -/
def symmetricOutcomes : PotentialOutcomes (Fin 6) where
  y1 := ![0, 1, 3, 3, 5, 6]
  y0 := ![0, 1, 1, 1, 1, 2]

/-- Complete randomization of three of the six units to treatment. -/
noncomputable def sixUnitDesign : Design (Fin 6) := completeDesign 3 (by decide)

/-- All three-unit treated sets, in lexicographic order. -/
private def sixUnitAllocations : List (Fin 6 → Bool) :=
  [![true, true, true, false, false, false],
   ![true, true, false, true, false, false],
   ![true, true, false, false, true, false],
   ![true, true, false, false, false, true],
   ![true, false, true, true, false, false],
   ![true, false, true, false, true, false],
   ![true, false, true, false, false, true],
   ![true, false, false, true, true, false],
   ![true, false, false, true, false, true],
   ![true, false, false, false, true, true],
   ![false, true, true, true, false, false],
   ![false, true, true, false, true, false],
   ![false, true, true, false, false, true],
   ![false, true, false, true, true, false],
   ![false, true, false, true, false, true],
   ![false, true, false, false, true, true],
   ![false, false, true, true, true, false],
   ![false, false, true, true, false, true],
   ![false, false, true, false, true, true],
   ![false, false, false, true, true, true]]

private theorem six_unit_support : completeSupport (ι := Fin 6) 3 =
    sixUnitAllocations.toFinset := by decide

private theorem expect_six (f : (Fin 6 → Bool) → ℝ) :
    sixUnitDesign.expect f = (sixUnitAllocations.map f).sum / 20 := by
  have hcard : #(completeSupport (ι := Fin 6) 3) = 20 := by decide
  simp only [sixUnitDesign, completeDesign, Design.uniform_expect, hcard]
  rw [six_unit_support, List.sum_toFinset _ (by decide)]
  ring

/-- Both populations have positive within-arm covariate sums of squares in every allocation. -/
theorem six_unit_slopes_exist (x : Fin 6 → ℝ) (hx : x = biasedCovariate ∨ x = symmetricCovariate)
    {a : Fin 6 → Bool} (ha : a ∈ sixUnitDesign.support) :
    0 < regressionArmCovariateSS (treatInd a) 3 x ∧
      0 < regressionArmCovariateSS (fun i => 1 - treatInd a i) 3 x := by
  change a ∈ completeSupport 3 at ha
  simp only [six_unit_support, List.mem_toFinset, sixUnitAllocations, List.mem_cons,
    List.not_mem_nil, or_false] at ha
  rcases hx with rfl | rfl <;>
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [regressionArmCovariateSS, regressionArmMean, biasedCovariate, symmetricCovariate,
      treatInd, Fin.sum_univ_succ]

/-- Reversing the units changes the sign of the symmetric covariate. -/
theorem symmetric_covariate_reflection (i : Fin 6) :
    symmetricCovariate i.rev = -symmetricCovariate i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [symmetricCovariate, Fin.rev]

/-- With three units per arm, the fitted-slope estimator has mean `23/90` and bias `-7/90`,
while every fixed-coefficient estimator has mean equal to the average effect `1/3`. -/
theorem biased_adjustment_expectation :
    sixUnitDesign.expect (biasedOutcomes.diffInMeansAdjEstimated biasedCovariate) = 23 / 90 ∧
      biasedOutcomes.ate = 1 / 3 ∧
      sixUnitDesign.expect (biasedOutcomes.diffInMeansAdjEstimated biasedCovariate) -
        biasedOutcomes.ate = -(7 / 90) ∧
      ∀ b1 b0, sixUnitDesign.expect (biasedOutcomes.diffInMeansAdj biasedCovariate b1 b0 3 3) =
        biasedOutcomes.ate := by
  have hmean :
      sixUnitDesign.expect (biasedOutcomes.diffInMeansAdjEstimated biasedCovariate) = 23 / 90 := by
    rw [expect_six]
    norm_num [sixUnitAllocations, PotentialOutcomes.diffInMeansAdjEstimated,
      PotentialOutcomes.diffInMeansAdjObs, PotentialOutcomes.diffInMeansAdj,
      PotentialOutcomes.sampleTreatedOlsSlope, PotentialOutcomes.sampleControlOlsSlope,
      withinArmOlsSlope, regressionArmCovariateSS, regressionArmMean, PotentialOutcomes.observed,
      biasedOutcomes, biasedCovariate, treatInd, numTreated, Fin.card_filter_univ_succ,
      popMean, Fin.sum_univ_succ, List.sum_cons]
  have hate : biasedOutcomes.ate = 1 / 3 := by
    norm_num [PotentialOutcomes.ate, PotentialOutcomes.unitEffect, biasedOutcomes, popMean,
      Fin.sum_univ_succ]
  refine ⟨hmean, hate, ?_, fun b1 b0 => ?_⟩
  · rw [hmean, hate]
    norm_num
  · exact complete_diffInMeansAdj_unbiased _ _ b1 b0 (by decide) (by decide) (by decide)

/-- With the symmetric covariate, the fitted-slope estimator has mean and average effect both
equal to two, hence zero design bias. -/
theorem symmetric_adjustment_expectation :
    sixUnitDesign.expect (symmetricOutcomes.diffInMeansAdjEstimated symmetricCovariate) = 2 ∧
      symmetricOutcomes.ate = 2 ∧
      sixUnitDesign.expect (symmetricOutcomes.diffInMeansAdjEstimated symmetricCovariate) -
        symmetricOutcomes.ate = 0 := by
  have hmean :
      sixUnitDesign.expect (symmetricOutcomes.diffInMeansAdjEstimated symmetricCovariate) = 2 := by
    rw [expect_six]
    norm_num [sixUnitAllocations, PotentialOutcomes.diffInMeansAdjEstimated,
      PotentialOutcomes.diffInMeansAdjObs, PotentialOutcomes.diffInMeansAdj,
      PotentialOutcomes.sampleTreatedOlsSlope, PotentialOutcomes.sampleControlOlsSlope,
      withinArmOlsSlope, regressionArmCovariateSS, regressionArmMean, PotentialOutcomes.observed,
      symmetricOutcomes, symmetricCovariate, treatInd, numTreated, Fin.card_filter_univ_succ,
      popMean, Fin.sum_univ_succ, List.sum_cons]
  have hate : symmetricOutcomes.ate = 2 := by
    norm_num [PotentialOutcomes.ate, PotentialOutcomes.unitEffect, symmetricOutcomes, popMean,
      Fin.sum_univ_succ]
  exact ⟨hmean, hate, by rw [hmean, hate, sub_self]⟩

end CausalInference.Randomized.RegressionAdjustmentEstimatedExample
