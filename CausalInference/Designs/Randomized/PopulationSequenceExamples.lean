/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Designs.Randomized.PopulationSequenceSlopes

/-!
# Examples of consistency under complete randomization

## Main definitions

* `PopulationSequence.repeatedBlock`: equally many copies of two unit types.
* `PopulationSequence.boundedArmExample`: the same four units randomized at every index.

## Main results

* All three estimators are consistent on the repeated block.
* The difference in means is not consistent in the four-unit sequence.

## References

* X. Li and P. Ding (2017), General Forms of Finite Population Central Limit Theorems
  with Applications to Causal Inference, Journal of the American Statistical Association.
-/

@[expose] public section

namespace CausalInference.Randomized.PopulationSequence

open Filter Finset
open scoped Topology

/-- The two covariate values in a repeated block. -/
def repeatedBlockSign (b : Bool) : ℝ := if b then 1 else -1

/-- The population at index `k` has `k + 2` copies of both signs, with outcomes twice the
sign and the sign, respectively. Both arms have size `k + 2`. -/
noncomputable def repeatedBlock : PopulationSequence where
  Unit k := Fin (k + 2) × Bool
  unitFintype _ := inferInstance
  unitDecidableEq _ := inferInstance
  outcomes _ := ⟨fun i => 2 * repeatedBlockSign i.2, fun i => repeatedBlockSign i.2⟩
  covariate _ i := repeatedBlockSign i.2
  n1 k := k + 2
  n0 k := k + 2
  arm_sum k := by simp; omega
  two_le_n1 _ := by omega
  two_le_n0 _ := by omega

private theorem pop_mean_repeat_block (k : ℕ) (f : Bool → ℝ) :
    popMean (fun i : repeatedBlock.Unit k => f i.2) = (f false + f true) / 2 := by
  change @popMean (Fin (k + 2) × Bool) _ (fun i => f i.2) = _
  simp only [popMean, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat, Fintype.sum_prod_type, Fintype.sum_bool, sum_const, card_univ, nsmul_eq_mul]
  have h : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem repeat_block_covariate_mean (k : ℕ) : popMean (repeatedBlock.covariate k) = 0 := by
  change popMean (fun i : repeatedBlock.Unit k => repeatedBlockSign i.2) = 0
  rw [pop_mean_repeat_block]
  norm_num [repeatedBlockSign]

/-- The repeated block has fourth moments `1`, `16`, and `1`. -/
theorem repeated_block_fourth (k : ℕ) :
    popMean (fun i => repeatedBlock.covariate k i ^ 4) = 1 ∧
    popMean (fun i => (repeatedBlock.outcomes k).y1 i ^ 4) = 16 ∧
    popMean (fun i => (repeatedBlock.outcomes k).y0 i ^ 4) = 1 := by
  change popMean (fun i : repeatedBlock.Unit k => repeatedBlockSign i.2 ^ 4) = 1 ∧
    popMean (fun i : repeatedBlock.Unit k => (2 * repeatedBlockSign i.2) ^ 4) = 16 ∧
    popMean (fun i : repeatedBlock.Unit k => repeatedBlockSign i.2 ^ 4) = 1
  constructor
  · rw [pop_mean_repeat_block k (fun b => repeatedBlockSign b ^ 4)]
    norm_num [repeatedBlockSign]
  · constructor
    · rw [pop_mean_repeat_block k (fun b => (2 * repeatedBlockSign b) ^ 4)]
      norm_num [repeatedBlockSign]
    · rw [pop_mean_repeat_block k (fun b => repeatedBlockSign b ^ 4)]
      norm_num [repeatedBlockSign]

/-- The covariate variance is at least one at every index, even as the population size grows. -/
theorem repeated_block_covariate_variance (k : ℕ) : 1 ≤ popVar (repeatedBlock.covariate k) := by
  rw [popVar, repeat_block_covariate_mean]
  have hi (i : repeatedBlock.Unit k) : (repeatedBlock.covariate k i - 0) ^ 2 = 1 := by
    change (repeatedBlockSign i.2 - 0) ^ 2 = 1
    cases i.2 <;> norm_num [repeatedBlockSign]
  simp only [hi, sum_const, card_univ, nsmul_eq_mul, mul_one, ← div_eq_inv_mul]
  have hN := repeatedBlock.card_gt_one k
  have hNr : (1 : ℝ) < Fintype.card (repeatedBlock.Unit k) := by exact_mod_cast hN
  apply (le_div_iff₀ (sub_pos.mpr hNr)).2
  linarith

private theorem repeated_block_moments : repeatedBlock.BoundedFourthMoments 16 := by
  intro k
  obtain ⟨h, h1, h0⟩ := repeated_block_fourth k
  norm_num [h, h1, h0]

private theorem repeated_block_arm_growth :
    Tendsto repeatedBlock.n1 atTop atTop ∧ Tendsto repeatedBlock.n0 atTop atTop :=
  ⟨tendsto_add_atTop_nat 2, tendsto_add_atTop_nat 2⟩

private theorem repeated_block_raw_bounded (k : ℕ) :
    (repeatedBlock.outcomes k).varTreated ≤ 34 ∧ (repeatedBlock.outcomes k).varControl ≤ 34 := by
  constructor
  · simpa [PotentialOutcomes.varTreated, show (2 : ℝ) * (1 + 16) = 34 by norm_num] using
      repeatedBlock.variance_le_of_fourth (fun j => (repeatedBlock.outcomes j).y1)
        (fun j => (repeated_block_moments j).2.1) k
  · simpa [PotentialOutcomes.varControl, show (2 : ℝ) * (1 + 16) = 34 by norm_num] using
      repeatedBlock.variance_le_of_fourth (fun j => (repeatedBlock.outcomes j).y0)
        (fun j => (repeated_block_moments j).2.2) k

private theorem repeated_block_adjusted_bounded (k : ℕ) :
    ((repeatedBlock.adjusted (fun _ => 1) (fun _ => 0)).outcomes k).varTreated ≤ 4 ∧
    ((repeatedBlock.adjusted (fun _ => 1) (fun _ => 0)).outcomes k).varControl ≤ 4 := by
  have h1 : ((repeatedBlock.adjusted (fun _ => 1) (fun _ => 0)).outcomes k).y1 =
      repeatedBlock.covariate k := by
    funext i
    change 2 * repeatedBlockSign i.2 -
      1 * (repeatedBlockSign i.2 - popMean (repeatedBlock.covariate k)) =
      repeatedBlockSign i.2
    rw [repeat_block_covariate_mean]
    ring
  have h0 : ((repeatedBlock.adjusted (fun _ => 1) (fun _ => 0)).outcomes k).y0 =
      repeatedBlock.covariate k := by
    funext i
    change repeatedBlockSign i.2 -
      0 * (repeatedBlockSign i.2 - popMean (repeatedBlock.covariate k)) =
      repeatedBlockSign i.2
    ring
  unfold PotentialOutcomes.varTreated PotentialOutcomes.varControl
  rw [h1, h0]
  have hb : popVar (repeatedBlock.covariate k) ≤ 2 * (1 + 1) :=
    repeatedBlock.variance_le_of_fourth repeatedBlock.covariate
      (fun j => (repeated_block_fourth j).1.le) k
  norm_num at hb
  exact ⟨hb, hb⟩

/-- The unadjusted and fixed-adjusted Neyman upper bounds both vanish on the repeated block. -/
theorem repeated_block_neyman_bounds :
    Tendsto repeatedBlock.neymanUpper atTop (𝓝 0) ∧
    Tendsto (repeatedBlock.adjusted (fun _ => 1) (fun _ => 0)).neymanUpper atTop (𝓝 0) :=
  ⟨repeatedBlock.neymanUpper_tendsto_of_bounded 34 repeated_block_raw_bounded
      repeated_block_arm_growth.1 repeated_block_arm_growth.2,
    (repeatedBlock.adjusted (fun _ => 1) (fun _ => 0)).neymanUpper_tendsto_of_bounded
      4 repeated_block_adjusted_bounded repeated_block_arm_growth.1 repeated_block_arm_growth.2⟩

/-- The difference in means is consistent on the repeated block. -/
theorem repeated_block_unadjusted :
    repeatedBlock.IsDesignConsistent
      (fun k => (repeatedBlock.outcomes k).diffInMeans (repeatedBlock.n1 k) (repeatedBlock.n0 k))
      (fun k => (repeatedBlock.outcomes k).ate) :=
  repeatedBlock.diff_in_means_consistent_of_bounded 34 repeated_block_raw_bounded
    repeated_block_arm_growth.1 repeated_block_arm_growth.2

/-- The estimator with fixed coefficients one and zero is consistent on the repeated block. -/
theorem repeated_block_fixed :
    repeatedBlock.IsDesignConsistent
      (fun k => (repeatedBlock.outcomes k).diffInMeansAdj (repeatedBlock.covariate k) 1 0
        (repeatedBlock.n1 k) (repeatedBlock.n0 k))
      (fun k => (repeatedBlock.outcomes k).ate) :=
  repeatedBlock.fixed_adjustment_consistent_of_bounded _ _ 4 repeated_block_adjusted_bounded
    repeated_block_arm_growth.1 repeated_block_arm_growth.2

/-- The estimator with fitted slopes is consistent on the repeated block. -/
theorem repeated_block_estimated :
    repeatedBlock.IsDesignConsistent
      (fun k => (repeatedBlock.outcomes k).diffInMeansAdjEstimated (repeatedBlock.covariate k))
      (fun k => (repeatedBlock.outcomes k).ate) :=
  repeatedBlock.estimated_adjustment_consistent 16 1 (by norm_num)
    repeated_block_moments repeated_block_covariate_variance
    repeated_block_arm_growth.1 repeated_block_arm_growth.2

/-- In both repeated-block arms the slope is consistent for its population counterpart,
and the probability of a zero within-arm covariate sum of squares tends to zero. -/
theorem repeated_block_arm_fits (z : Bool) :
    repeatedBlock.IsDesignConsistent (repeatedBlock.sampleOlsSlope z)
      (fun k => populationOlsSlope (repeatedBlock.armOutcome z k) (repeatedBlock.covariate k)) ∧
    Tendsto (fun k => (repeatedBlock.design k).prob
      (fun a => repeatedBlock.armCovariateSS z k a = 0)) atTop (𝓝 0) := by
  have h : Tendsto (repeatedBlock.armSize z) atTop atTop := by
    cases z
    · exact repeated_block_arm_growth.2
    · exact repeated_block_arm_growth.1
  exact ⟨repeatedBlock.ols_slopes_consistent z 16 1 (by norm_num)
      repeated_block_moments repeated_block_covariate_variance h,
    repeatedBlock.zero_ss_probability_tendsto_zero z 16 1 (by norm_num)
      repeated_block_moments repeated_block_covariate_variance h⟩

/-- Both the within-arm sample covariate variance and the sample covariance of
covariate and outcome have vanishing design variance on the repeated block. -/
theorem repeated_block_cross_variances (z : Bool) :
    Tendsto (fun k => (repeatedBlock.design k).variance
      (repeatedBlock.armCross z repeatedBlock.covariate repeatedBlock.covariate k)) atTop (𝓝 0) ∧
    Tendsto (fun k => (repeatedBlock.design k).variance
      (repeatedBlock.armCross z repeatedBlock.covariate (repeatedBlock.armOutcome z) k))
      atTop (𝓝 0) := by
  have h : Tendsto (repeatedBlock.armSize z) atTop atTop := by
    cases z
    · exact repeated_block_arm_growth.2
    · exact repeated_block_arm_growth.1
  have hx k := (repeated_block_moments k).1
  have hy (k : ℕ) : popMean (fun i => repeatedBlock.armOutcome z k i ^ 4) ≤ 16 := by
    cases z
    · exact (repeated_block_moments k).2.2
    · exact (repeated_block_moments k).2.1
  exact ⟨repeatedBlock.arm_cross_variance_tendsto_zero z _ _ 16 hx hx h,
    repeatedBlock.arm_cross_variance_tendsto_zero z _ _ 16 hx hy h⟩

/-- The same four units are completely randomized between two arms of size two at every index. -/
noncomputable def boundedArmExample : PopulationSequence where
  Unit _ := Fin 4
  unitFintype _ := inferInstance
  unitDecidableEq _ := inferInstance
  outcomes _ := fourUnitPO
  covariate _ _ := 0
  n1 _ := 2
  n0 _ := 2
  arm_sum _ := by decide
  two_le_n1 _ := le_rfl
  two_le_n0 _ := le_rfl

/-- Chebyshev bounds the probability of a deviation of at least two in the four-unit design
by seven eighths. -/
theorem bounded_arm_chebyshev (k : ℕ) :
    (boundedArmExample.design k).prob
      (fun a => 2 ≤ |(boundedArmExample.outcomes k).diffInMeans 2 2 a - 2|) ≤ 7 / 8 := by
  let d := completeDesign (ι := Fin 4) 2 (by decide)
  have h := d.prob_abs_sub_expect_le_variance_div_sq (fourUnitPO.diffInMeans 2 2)
    (ε := 2) (by norm_num)
  change (d.prob fun a => 2 ≤ |fourUnitPO.diffInMeans 2 2 a - 2|) ≤ 7 / 8
  have he : d.expect (fourUnitPO.diffInMeans 2 2) = 2 := fourUnit_expect_direct
  have hv : d.variance (fourUnitPO.diffInMeans 2 2) = 7 / 2 := fourUnit_variance
  calc
    _ ≤ d.prob (fun a => 2 ≤ |fourUnitPO.diffInMeans 2 2 a -
        d.expect (fourUnitPO.diffInMeans 2 2)|) := by
      apply Design.prob_mono
      intro a _ ha
      rwa [he]
    _ ≤ _ := by rw [hv] at h; norm_num at h ⊢; exact h

/-- Four of the six allocations have absolute estimation error at least one. -/
theorem bounded_arm_tail (k : ℕ) :
    (boundedArmExample.design k).prob (fun a =>
      1 ≤ |(boundedArmExample.outcomes k).diffInMeans 2 2 a - (boundedArmExample.outcomes k).ate|)
      = 2 / 3 := by
  change (completeDesign (ι := Fin 4) 2 (by decide)).prob
    (fun a => 1 ≤ |fourUnitPO.diffInMeans 2 2 a - fourUnitPO.ate|) = 2 / 3
  simp only [Design.prob, completeDesign, Design.uniform_expect, fourUnit_card]
  rw [fourUnit_completeSupport, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [fourUnit_ate]
  norm_num [PotentialOutcomes.diffInMeans, treatInd, PotentialOutcomes.observed,
    fourUnitPO, Fin.sum_univ_four]

/-- Since the error tail stays at two thirds, the difference in means is not consistent
when every index repeats this fixed randomized experiment. -/
theorem bounded_arm_not_consistent :
    ¬ boundedArmExample.IsDesignConsistent
      (fun k => (boundedArmExample.outcomes k).diffInMeans 2 2)
      (fun k => (boundedArmExample.outcomes k).ate) := by
  intro h
  have ht := h 1 (by norm_num)
  have he := ht.congr (fun k => bounded_arm_tail k)
  have hz : (2 / 3 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds he
  norm_num at hz

end CausalInference.Randomized.PopulationSequence
