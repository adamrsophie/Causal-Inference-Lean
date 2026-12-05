/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Designs.Randomized.PopulationSequenceNormalCoverage
public import CausalInference.Designs.Randomized.PopulationSequenceExamples

/-!
# Examples for simple random sampling limits

## Main results

* `repeated_block_standardized_treated_mean`: the standardized treated mean of the signs
  in the repeated block has a standard normal limit.
* `repeated_block_standardized_contrast`: the observed contrast has a standard normal limit
  after exact Neyman standardization.
* `repeated_block_neyman_ratio` and `repeated_block_wald_coverage`: ratio consistency and
  conservative coverage on the repeated block.

## References

* J. Hájek (1960), Limiting distributions in simple random sampling from a finite population,
  Publications of the Mathematical Institute of the Hungarian Academy of Sciences 5, 361 to 374.
* X. Li and P. Ding (2017), General forms of finite population central limit theorems with
  applications to causal inference, Journal of the American Statistical Association 112,
  1759 to 1769.
-/

@[expose] public section

namespace CausalInference.Randomized.PopulationSequence

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

/-- Uniformly permuting a given two-treated allocation yields the four-unit design mean. -/
example :
    permAverage (fun σ : Equiv.Perm (Fin 4) =>
      fourUnitPO.diffInMeans 2 2 (![true, false, true, false] ∘ σ)) = 2 := by
  rw [perm_average_comp_eq_complete_expect 2 (by decide) _ (by decide)]
  exact fourUnit_expect_direct

private def fourSigns : Fin 4 → ℝ := ![-1, 1, -1, 1]

/-- The coupling bound for the identity test on the centered four-unit sign vector. -/
example :
    |(completeDesign (ι := Fin 4) 2 (by decide)).expect (allocationTotal fourSigns) -
      (bernoulliDesign (ι := Fin 4) (1 / 2) (by norm_num) (by norm_num)).expect
        (allocationTotal fourSigns)| ≤ 5 / 3 := by
  have hs : ∑ i, fourSigns i = 0 := by norm_num [fourSigns, Fin.sum_univ_four]
  have hv : popVar fourSigns = 4 / 3 := by
    norm_num [popVar, popMean, hs, fourSigns, Fin.sum_univ_four]
  let d := bernoulliDesign (ι := Fin 4) (1 / 2) (by norm_num) (by norm_num)
  have hc : d.expect (fun a => |(numTreated a : ℝ) - 2|) ≤ 2 := by
    calc
      _ ≤ d.expect (fun _ => 2) := by
        apply d.expect_mono
        intro a _
        have ha : numTreated a ≤ 4 := by
          simpa only [numTreated, card_univ, Fintype.card_fin] using
            card_filter_le univ (fun i : Fin 4 => a i = true)
        have har : (numTreated a : ℝ) ≤ 4 := by exact_mod_cast ha
        exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (numTreated a)], by linarith⟩
      _ = _ := d.expect_const _
  have h := complete_bernoulli_test_bound fourSigns hs (by decide) 2 (by decide)
    (1 / 2) (by norm_num) (by norm_num) 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    id (by simp)
  rw [hv] at h
  norm_num at h
  calc
    _ ≤ 1 + (1 / 3) * d.expect (fun a => |(numTreated a : ℝ) - 2|) := h
    _ ≤ _ := by linarith only [hc]

private theorem repeated_block_normal_pop_mean (k : ℕ) :
    popMean (repeatedBlock.covariate k) = 0 := by
  have hb : (∑ b : Bool, repeatedBlockSign b) = 0 := by
    norm_num [Fintype.sum_bool, repeatedBlockSign]
  change @popMean (Fin (k + 2) × Bool) _ (fun i => repeatedBlockSign i.2) = 0
  simp only [popMean, Fintype.sum_prod_type, hb, sum_const_zero, mul_zero]

/-- The largest squared centered deviation is one and the variance is at least one.
The maximal-deviation ratio is consequently at most the reciprocal arm size. -/
theorem repeated_block_hajek_max : repeatedBlock.HajekMaxCondition repeatedBlock.covariate := by
  refine ⟨fun k => zero_lt_one.trans_le (repeated_block_covariate_variance k), ?_⟩
  have hmax (k : ℕ) :
      sSup (Set.range (fun i : repeatedBlock.Unit k =>
        (repeatedBlock.covariate k i - popMean (repeatedBlock.covariate k)) ^ 2)) = 1 := by
    rw [show (fun i : repeatedBlock.Unit k => (repeatedBlock.covariate k i -
        popMean (repeatedBlock.covariate k)) ^ 2) = (fun _ => 1) from funext fun i => by
      rw [repeated_block_normal_pop_mean, sub_zero]
      change repeatedBlockSign i.2 ^ 2 = 1
      cases i.2 <;> norm_num [repeatedBlockSign]]
    have : Nonempty (repeatedBlock.Unit k) := by
      change Nonempty (Fin (k + 2) × Bool)
      infer_instance
    simp
  refine squeeze_zero (fun k => ?_) (fun k => ?_)
    (g := fun k => (((k + 2 : ℕ) : ℝ))⁻¹)
    (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2))
  · rw [hmax]
    have hv := repeated_block_covariate_variance k
    exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hv))
  · rw [hmax, one_div]
    change (((min (k + 2) (k + 2) : ℕ) : ℝ) * popVar (repeatedBlock.covariate k))⁻¹ ≤ _
    rw [min_self]
    apply inv_anti₀ (by positivity)
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left (repeated_block_covariate_variance k)
      (Nat.cast_nonneg (k + 2)))

/-- The repeated signs meet the truncated squared-mass condition. -/
theorem repeated_block_hajek_lindeberg :
    repeatedBlock.HajekLindebergCondition repeatedBlock.covariate :=
  repeatedBlock.hajekLindebergCondition_of_max _ repeated_block_hajek_max

/-- The standardized treated sample mean of the repeated signs converges to the standard normal. -/
theorem repeated_block_standardized_treated_mean :
    TendstoInDistribution (repeatedBlock.standardizedTreatedMean repeatedBlock.covariate)
      atTop id repeatedBlock.designMeasure (gaussianReal 0 1) :=
  repeatedBlock.standardized_treated_mean_tendstoInDistribution _ repeated_block_hajek_lindeberg

/-- The maximal-deviation form of the theorem applies to the same repeated signs. -/
example : TendstoInDistribution (repeatedBlock.standardizedTreatedMean repeatedBlock.covariate)
    atTop id repeatedBlock.designMeasure (gaussianReal 0 1) :=
  repeatedBlock.standardized_treated_mean_tendstoInDistribution_of_max _ repeated_block_hajek_max

private theorem repeated_contrast_scale (k : ℕ) :
    repeatedBlock.contrastVector k =
      fun i => (3 / ((k + 2 : ℕ) : ℝ)) * repeatedBlock.covariate k i := by
  funext i
  change (2 * repeatedBlockSign i.2) / ((k + 2 : ℕ) : ℝ) +
    repeatedBlockSign i.2 / ((k + 2 : ℕ) : ℝ) =
      (3 / ((k + 2 : ℕ) : ℝ)) * repeatedBlockSign i.2
  ring

private theorem repeated_signed_max (c : ℝ) (k : ℕ) :
    sSup (Set.range (fun i : repeatedBlock.Unit k =>
      (c * repeatedBlock.covariate k i -
        popMean (fun j => c * repeatedBlock.covariate k j)) ^ 2)) = c ^ 2 := by
  have hv (i : repeatedBlock.Unit k) :
      (c * repeatedBlock.covariate k i -
        popMean (fun j => c * repeatedBlock.covariate k j)) ^ 2 = c ^ 2 := by
    rw [popMean_smul, repeated_block_normal_pop_mean, mul_zero, sub_zero]
    change (c * repeatedBlockSign i.2) ^ 2 = c ^ 2
    cases i.2 <;> simp [repeatedBlockSign]
  rw [funext hv]
  have : Nonempty (repeatedBlock.Unit k) := by
    change Nonempty (Fin (k + 2) × Bool)
    infer_instance
  simp

private theorem repeated_contrast_var (k : ℕ) :
    popVar (repeatedBlock.contrastVector k) =
      (3 / ((k + 2 : ℕ) : ℝ)) ^ 2 * popVar (repeatedBlock.covariate k) := by
  rw [repeated_contrast_scale]
  simp only [popVar, popMean_smul, ← mul_sub, mul_pow, ← mul_sum]
  ring

/-- The normalized contrast vector has the same maximal-deviation ratio as the signs. -/
theorem repeated_block_contrast_hajek_max :
    repeatedBlock.HajekMaxCondition repeatedBlock.contrastVector := by
  refine ⟨fun k => ?_, ?_⟩
  · rw [repeated_contrast_var]
    exact mul_pos (by positivity) (zero_lt_one.trans_le (repeated_block_covariate_variance k))
  · refine repeated_block_hajek_max.2.congr fun k => ?_
    have hc : (3 / ((k + 2 : ℕ) : ℝ) : ℝ) ≠ 0 := by positivity
    have hM : sSup (Set.range (fun i : repeatedBlock.Unit k =>
        (repeatedBlock.covariate k i - popMean (repeatedBlock.covariate k)) ^ 2)) = 1 := by
      simpa only [one_mul, one_pow] using repeated_signed_max 1 k
    rw [hM, repeated_contrast_var]
    rw [show sSup (Set.range (fun i : repeatedBlock.Unit k =>
        (repeatedBlock.contrastVector k i - popMean (repeatedBlock.contrastVector k)) ^ 2)) =
        (3 / ((k + 2 : ℕ) : ℝ)) ^ 2 by
      rw [repeated_contrast_scale, repeated_signed_max]]
    have hp := (zero_lt_one.trans_le (repeated_block_covariate_variance k)).ne'
    field_simp

/-- The observed difference in means of the repeated-block sequence has a standard normal
limit with the exact Neyman normalization. -/
theorem repeated_block_standardized_contrast :
    TendstoInDistribution repeatedBlock.standardizedDifferenceInMeans atTop id
      repeatedBlock.designMeasure (gaussianReal 0 1) :=
  repeatedBlock.standardized_diffInMeans_tendstoInDistribution
    (repeatedBlock.hajekLindebergCondition_of_max _ repeated_block_contrast_hajek_max)

/-- The maximal-deviation contrast theorem also applies directly to the repeated block. -/
example :
    TendstoInDistribution repeatedBlock.standardizedDifferenceInMeans atTop id
      repeatedBlock.designMeasure (gaussianReal 0 1) :=
  repeatedBlock.standardized_diffInMeans_tendstoInDistribution_of_max
    repeated_block_contrast_hajek_max

/-- The exact variance at the first repeated block is strictly positive. -/
example : 0 < repeatedBlock.exactNeymanVariance 0 :=
  repeatedBlock.exactNeymanVariance_pos 0 (repeated_block_contrast_hajek_max.1 0)

/-- Assigning the positive signs to treatment gives the observed contrast three. -/
example : (repeatedBlock.outcomes 0).diffInMeansObs (fun i => i.2) = 3 := by
  let a : repeatedBlock.Unit 0 → Bool := fun i => i.2
  have ha : a ∈ (repeatedBlock.design 0).support := by
    change (fun i : Fin 2 × Bool => i.2) ∈ completeSupport 2
    decide
  change (repeatedBlock.outcomes 0).diffInMeansObs a = _
  rw [repeatedBlock.diffInMeansObs_eq_affine_armMean 0 ha]
  simp only [armMean, armSize, ↓reduceIte]
  rw [repeated_contrast_scale]
  change (2 : ℝ) * regressionArmMean (treatInd (fun i : Fin 2 × Bool => i.2)) 2
    (fun i => (3 / 2) * repeatedBlockSign i.2) -
      (2 : ℝ)⁻¹ * ∑ i : Fin 2 × Bool, repeatedBlockSign i.2 = 3
  norm_num [regressionArmMean, Fintype.sum_prod_type, Fintype.sum_bool,
    treatInd, repeatedBlockSign, Fin.sum_univ_two]

/-- The repeated block has bounded fourth moments, and the conservative variance is at
least the reciprocal of its arm size. -/
theorem repeated_block_neyman_ratio : repeatedBlock.NeymanRatioConsistent := by
  refine repeatedBlock.neymanRatioConsistent_of_fourth 16 1 (by norm_num) ?_
    (tendsto_add_atTop_nat 2) (tendsto_add_atTop_nat 2) ?_
  · intro z k
    obtain ⟨_, h1, h0⟩ := repeated_block_fourth k
    cases z
    · exact h0.trans_le (by norm_num)
    · exact h1.le
  · intro k
    let p := repeatedBlock.outcomes k
    have hc : 1 ≤ p.varControl := repeated_block_covariate_variance k
    have ht : 0 ≤ p.varTreated := popVar_nonneg _ (repeatedBlock.card_gt_one k)
    have hn : (((k + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
    change 1 ≤ (((min (k + 2) (k + 2) : ℕ) : ℝ)) *
      (p.varTreated / ((k + 2 : ℕ) : ℝ) + p.varControl / ((k + 2 : ℕ) : ℝ))
    simp only [min_self, mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ hn]
    linarith

/-- The repeated block has conservative asymptotic coverage at critical value one. -/
theorem repeated_block_wald_coverage :
    2 * cdf (gaussianReal 0 1) 1 - 1 ≤
      Filter.liminf (repeatedBlock.neymanWaldCoverage 1) atTop := by
  have hz : cdf (gaussianReal 0 1) 1 = 1 - (2 * (1 - cdf (gaussianReal 0 1) 1)) / 2 := by ring
  have h := repeatedBlock.le_liminf_neymanWaldCoverage
    (repeatedBlock.hajekLindebergCondition_of_max _ repeated_block_contrast_hajek_max)
    repeated_block_neyman_ratio (by norm_num : (0 : ℝ) < 1) hz
  linarith only [h]

end CausalInference.Randomized.PopulationSequence
