/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PearsonChiSquaredLocal
public import CausalInference.Estimation.PearsonChiSquaredExamples

/-!
# A three-cell local alternative for Pearson's statistic

## Main definitions

* `pearsonExampleDirection` gives the shift in the three cell probabilities.

## Main results

* The limit law has two degrees of freedom and noncentrality one quarter.

## References

* A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology NNReal

namespace CausalInference

open NetworkMetaRegression

/-- The tangent direction in the three-cell example. -/
noncomputable def pearsonExampleDirection : Fin 3 → ℝ := ![1 / 4, -1 / 8, -1 / 8]

/-- The three coordinates of the local direction sum to zero. -/
theorem pearsonExampleDirection_sum : ∑ k, pearsonExampleDirection k = 0 := by
  norm_num [pearsonExampleDirection, Fin.sum_univ_three]

/-- The noncentrality of the three-cell local alternative is one quarter. -/
theorem pearsonExample_noncentrality :
    (∑ k, pearsonExampleDirection k ^ 2 / pearsonExampleNull k).toNNReal = 1 / 4 := by
  have he : (∑ k, pearsonExampleDirection k ^ 2 / pearsonExampleNull k) = 1 / 4 := by
    norm_num [pearsonExampleDirection, pearsonExampleNull, Fin.sum_univ_three]
  rw [he]
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by norm_num)]
  norm_num

/-- With null probabilities `(1/2, 1/4, 1/4)` and direction `(1/4, -1/8, -1/8)`,
the limit law of Pearson's statistic is noncentral chi-squared with two degrees of freedom
and noncentrality `1/4`. -/
theorem pearsonExample_tendsto_noncentralChiSquared :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → Fin 3) =>
      pearsonStatistic pearsonExampleNull n (categoryCount x)) atTop id
      (fun n => (pearsonLocalSampleLaw pearsonExampleNull pearsonExampleDirection
        pearsonExampleNull_isWeights n : Measure (Fin n → Fin 3)))
      (noncentralChiSquared 2 (1 / 4)) := by
  have h : NeZero (Fintype.card (Fin 3) - 1) := ⟨by decide⟩
  have ht := pearsonStatistic_tendsto_noncentralChiSquared
    pearsonExampleNull_pos pearsonExampleNull_isWeights pearsonExampleDirection_sum
  simpa [pearsonExample_noncentrality] using ht

example :
    let hw : EffectMeasure.IsWeights (fun _ : Fin 1 => (1 : ℝ)) := ⟨fun _ => by norm_num, by
      simp⟩
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → Fin 1) =>
      pearsonStatistic (fun _ => 1) n (categoryCount x)) atTop id
      (fun n => (pearsonLocalSampleLaw (fun _ => 1) 0 hw n : Measure (Fin n → Fin 1)))
      (chiSquared 0) := by
  intro hw
  exact pearsonStatistic_tendsto_chiSquared_of_card_one (by simp) hw

end CausalInference
