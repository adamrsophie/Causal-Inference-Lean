/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Designs.Randomized.RegressionAdjustment

/-!
# Neyman variance estimation with fixed regression coefficients

## Main results

* `complete_neymanVarEst_adjust_conservative`: applying Neyman's variance estimator to
  outcomes adjusted with fixed slopes is conservative in expectation. Equality holds exactly
  when the adjusted unit effects are constant.

## References

* Winston Lin (2013), *Agnostic notes on regression adjustments to experimental data:
  Reexamining Freedman's critique*, The Annals of Applied Statistics.
-/

@[expose] public section

namespace CausalInference.Randomized

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The expected Neyman variance estimate on the adjusted outcomes bounds the design
variance of the fixed-slope estimator. Equality holds exactly for constant adjusted effects. -/
theorem complete_neymanVarEst_adjust_conservative (po : PotentialOutcomes ι) (x : ι → ℝ)
    (b1 b0 : ℝ) {n1 n0 : ℕ} (hn : n1 + n0 = Fintype.card ι) (hn1 : 2 ≤ n1) (hn0 : 2 ≤ n0) :
    let d := completeDesign (ι := ι) n1 (by omega)
    let q := po.adjust x b1 b0
    d.variance (po.diffInMeansAdj x b1 b0 n1 n0) ≤ d.expect q.neymanVarEst ∧
      (d.expect q.neymanVarEst = d.variance (po.diffInMeansAdj x b1 b0 n1 n0) ↔
        ∀ i j, q.unitEffect i = q.unitEffect j) := by
  dsimp only
  let d := completeDesign (ι := ι) n1 (by omega)
  let q := po.adjust x b1 b0
  have hvar : d.variance q.diffInMeansObs = d.variance (po.diffInMeansAdj x b1 b0 n1 n0) := by
    apply d.variance_congr
    intro a ha
    rw [diffInMeansAdj_eq_diffInMeans_adjust,
      q.diffInMeansObs_eq_diffInMeans hn ha]
  have hbias := complete_neymanVarEst_bias q hn hn1 hn0
  change d.expect q.neymanVarEst - d.variance q.diffInMeansObs = _ at hbias
  rw [hvar] at hbias
  refine ⟨sub_nonneg.mp (hbias ▸ div_nonneg (popVar_nonneg _ (by omega)) (Nat.cast_nonneg _)), ?_⟩
  rw [← sub_eq_zero, hbias, div_eq_zero_iff, or_iff_left, PotentialOutcomes.varEffect,
    popVar_eq_zero_iff _ (by omega)]
  exact Nat.cast_ne_zero.mpr (by omega)

end CausalInference.Randomized
