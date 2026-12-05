/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.NearestNeighborMatching

/-!
# A two observation matching example

## Main results

* `nearestMatch_two_observations`: a treated and a control observation give an observed
  contrast of three, with regression discrepancy and residual contrast both equal to minus one.

## References

* A. Abadie and G. W. Imbens (2006), *Large Sample Properties of Matching Estimators for
  Average Treatment Effects*, Econometrica 74, 235 to 267.
-/

@[expose] public section

namespace CausalInference.PointTreatment

open Finset

/-- One treated observation at zero and one control observation at one. -/
def nearestMatchPair (i : Bool) : ℝ × Bool × ℝ :=
  if i then (0, true, 7) else (1, false, 4)

/-- For the identity control regression and a treated regression of five, the two observation
contrast equals three and attains the Lipschitz bound on the regression discrepancy. -/
theorem nearestMatch_two_observations :
    IsNearestControlMatch univ nearestMatchPair (fun _ => false) ∧
    nearestMatchAtt univ nearestMatchPair (fun _ => false) = 3 ∧
    nearestMatchBias univ nearestMatchPair (fun _ => false) id = -1 ∧
    |nearestMatchBias univ nearestMatchPair (fun _ => false) id| =
      nearestTreatedMean univ nearestMatchPair
        (fun i => dist (nearestMatchPair i).1 (nearestMatchPair false).1) := by
  have ht : matchArm univ nearestMatchPair true = {true} := by
    ext i
    simp only [matchArm, mem_filter, mem_univ, true_and, mem_singleton]
    cases i <;> simp [nearestMatchPair]
  have hc : matchArm univ nearestMatchPair false = {false} := by
    ext i
    simp only [matchArm, mem_filter, mem_univ, true_and, mem_singleton]
    cases i <;> simp [nearestMatchPair]
  have hres := nearestMatchAtt_decomposition univ nearestMatchPair (fun _ => false)
    (fun _ => 5) id
  have hid : LipschitzWith 1 (id : ℝ → ℝ) := .of_dist_le_mul fun _ _ => by simp
  have hbound := abs_nearestMatchBias_le univ nearestMatchPair (fun _ => false)
    (ht.symm ▸ singleton_nonempty true) hid
  simp only [nearestMatchBias, nearestTreatedMean, ht, sum_singleton, card_singleton] at hres
  norm_num [nearestMatchPair] at hres
  refine ⟨?_, hres, ?_, ?_⟩
  · rw [IsNearestControlMatch, ht, hc]
    simp
  · simp only [nearestMatchBias, nearestTreatedMean, ht, sum_singleton, card_singleton]
    norm_num [nearestMatchPair]
  · apply le_antisymm
    · simpa using hbound
    · simp only [nearestMatchBias, nearestTreatedMean, ht, sum_singleton, card_singleton]
      norm_num [nearestMatchPair, Real.dist_eq]

end CausalInference.PointTreatment
