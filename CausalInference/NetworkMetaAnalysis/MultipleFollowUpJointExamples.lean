/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.MultipleFollowUpJoint
public import CausalInference.NetworkMetaAnalysis.MultipleFollowUpExamples

/-!
# The joint law of the period counts: numerical instances

Three subjects, two periods, survival `1, 1/2, 1/4`, one event in each period and one survivor.

## Main results

* `jointCellProb_sum`: the cell probabilities `1/2, 1/4, 1/4` sum to `1`.
* `jointMultinomial_instance`, `jointMultinomial_value`: the multinomial probability
  `3! / (1! 1! 1!) · (1/2)(1/4)(1/4) = 3/16` equals the product of the binomial probabilities
  `C(3, 1)(1/2)(1/2)² · C(2, 1)(1/2)(1/2) = 3/16`.
* `jointStep_instance`: cut points `0, 1, 2, …`, rate `1`: the multinomial probability is
  `6 (1 - e⁻¹)² e⁻³`.
-/

@[expose] public section

open Finset Real

namespace CausalInference

namespace NetworkMetaAnalysis

namespace MultipleFollowUpExamples

open MultipleFollowUp

theorem jointCellProb_sum :
    ∑ u ∈ range 3, periodCellProb (fun u => (1 / 2 : ℝ) ^ u) 2 u = 1 := by
  rw [sum_periodCellProb]
  norm_num

theorem jointMultinomial_instance :
    multinomialPMF (range 3) (periodCounts 2 events (atRisk 2))
        (periodCellProb (fun u => (1 / 2 : ℝ) ^ u) 2) =
      ∏ u ∈ range 2, binomialPMF (atRisk u) (events u)
        (periodProb (fun u => (1 / 2 : ℝ) ^ u) u) :=
  multinomialPMF_eq_prod_binomialPMF (by norm_num) (fun u _ => by positivity) events atRisk
    atRisk_step

theorem jointMultinomial_value :
    multinomialPMF (range 3) (periodCounts 2 events (atRisk 2))
        (periodCellProb (fun u => (1 / 2 : ℝ) ^ u) 2) = 3 / 16 ∧
      ∏ u ∈ range 2, binomialPMF (atRisk u) (events u)
        (periodProb (fun u => (1 / 2 : ℝ) ^ u) u) = 3 / 16 := by
  refine ⟨?_, ?_⟩
  · rw [multinomialPMF, multinomial_periodCounts events atRisk atRisk_step]
    simp [prod_range_succ, periodCounts, periodCellProb, events, atRisk]
    norm_num
  · simp [prod_range_succ, binomialPMF, periodProb, events, atRisk]
    norm_num

theorem jointStep_instance :
    multinomialPMF (range 3) (periodCounts 2 events (atRisk 2))
        (periodCellProb (cutSurvival (fun k : ℕ => (k : ℝ)) 3 fun _ => 1) 2) =
      6 * (1 - exp (-1)) ^ 2 * exp (-1) ^ 3 := by
  rw [multinomialPMF_step isCutPoints_id (by norm_num) _ events atRisk atRisk_step]
  simp [prod_range_succ, binomialPMF, events, atRisk]
  ring

end MultipleFollowUpExamples

end NetworkMetaAnalysis

end CausalInference
