/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Designs.Randomized.PopulationSequenceNormalConverseContrast
public import CausalInference.Designs.Randomized.PopulationSequenceNormalDominant
public import CausalInference.Designs.Randomized.PopulationSequenceNormalExamples

/-!
# Examples of the finite-population converse

## Main results

* `repeated_block_converse_example`: the balanced repeated signs satisfy the
  Lindeberg condition and have a standard normal limit.
* `dominant_unit_converse_example`: the single nonzero unit fails the Lindeberg
  condition and the standardized treated mean fails to have a standard normal limit.

## References

* J. Hájek (1960), Limiting distributions in simple random sampling from a finite population,
  Publications of the Mathematical Institute of the Hungarian Academy of Sciences 5, 361 to 374.
-/

@[expose] public section

namespace CausalInference.Randomized.PopulationSequence

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

private theorem signs_variance_pos (k : ℕ) : 0 < popVar (repeatedBlock.covariate k) :=
  zero_lt_one.trans_le (repeated_block_covariate_variance k)

private theorem signs_centered_sq (k : ℕ) (i : repeatedBlock.Unit k) :
    (repeatedBlock.covariate k i - popMean (repeatedBlock.covariate k)) ^ 2 = 1 := by
  have hz : popMean (repeatedBlock.covariate k) = 0 := by
    have hb : (∑ b : Bool, repeatedBlockSign b) = 0 := by
      norm_num [Fintype.sum_bool, repeatedBlockSign]
    change popMean (fun i : Fin (k + 2) × Bool => repeatedBlockSign i.2) = 0
    simp only [popMean, Fintype.sum_prod_type, hb, sum_const_zero, mul_zero]
  rw [hz, sub_zero]
  change repeatedBlockSign i.2 ^ 2 = 1
  cases i.2 <;> norm_num [repeatedBlockSign]

private theorem signs_negligible : repeatedBlock.CenteredSquareNegligible repeatedBlock.covariate :=
  (tendsto_inv_atTop_nhds_zero_nat.comp
    (tendsto_atTop_mono (fun k => Nat.le.intro (repeatedBlock.arm_sum k))
      (show Tendsto repeatedBlock.n1 atTop atTop from tendsto_add_atTop_nat 2))).congr (fun k => by
    have : Nonempty (repeatedBlock.Unit k) := ⟨(⟨0, by omega⟩, false)⟩
    simp [signs_centered_sq, one_div])

private theorem dominant_variance_pos (k : ℕ) : 0 < popVar (dominantUnitVector k) := by
  have hn := repeatedBlock.card_gt_one k
  have hn' : (1 : ℝ) < Fintype.card (repeatedBlock.Unit k) := by exact_mod_cast hn
  rw [popVar, sum_sq_sub_popMean _ (by omega)]
  have hs : ∑ i, dominantUnitVector k i = 1 := by simp [dominantUnitVector]
  have hss : ∑ i, (dominantUnitVector k i) ^ 2 = 1 := by simp [dominantUnitVector]
  rw [hs, hss, one_pow, mul_one]
  exact mul_pos (inv_pos.mpr (sub_pos.mpr hn'))
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ hn'))

/-- Repeated balanced signs satisfy the truncated squared-mass condition and give a
standard normal limit. -/
theorem repeated_block_converse_example :
    repeatedBlock.HajekLindebergCondition repeatedBlock.covariate ∧
      TendstoInDistribution (repeatedBlock.standardizedTreatedMean repeatedBlock.covariate)
        atTop id repeatedBlock.designMeasure (gaussianReal 0 1) := by
  have h := repeatedBlock.standardized_treated_mean_normal_iff_hajekLindebergCondition
    repeatedBlock.covariate signs_variance_pos (tendsto_add_atTop_nat 2) (tendsto_add_atTop_nat 2)
  exact ⟨h.1 repeated_block_standardized_treated_mean, h.2 repeated_block_hajek_lindeberg⟩

/-- A single unit of value one among zero-valued units prevents the standard normal limit. -/
theorem dominant_unit_converse_example :
    ¬ TendstoInDistribution (repeatedBlock.standardizedTreatedMean dominantUnitVector)
      atTop id repeatedBlock.designMeasure (gaussianReal 0 1) := by
  have h := repeatedBlock.standardized_treated_mean_normal_iff_hajekLindebergCondition
    dominantUnitVector dominant_variance_pos (tendsto_add_atTop_nat 2) (tendsto_add_atTop_nat 2)
  exact fun hn => dominant_unit_not_hajek_lindeberg (h.1 hn)

/-- The weak-limit transfer gives the normal limit for independently assigned repeated signs. -/
example : TendstoInDistribution (repeatedBlock.standardizedBernoulliTotal repeatedBlock.covariate)
    atTop id (fun k => (repeatedBlock.bernoulliRow k).allocationMeasure) (gaussianReal 0 1) :=
  (repeatedBlock.tendstoInDistribution_treatedMean_iff_bernoulliTotal repeatedBlock.covariate
    signs_variance_pos (tendsto_add_atTop_nat 2) (tendsto_add_atTop_nat 2) _).1
    repeated_block_standardized_treated_mean

/-- The finite-population converse with negligibility applies to repeated signs. -/
example : repeatedBlock.HajekLindebergCondition repeatedBlock.covariate :=
  repeatedBlock.hajekLindebergCondition_of_normal_of_row_negligible repeatedBlock.covariate
    signs_variance_pos (tendsto_add_atTop_nat 2) (tendsto_add_atTop_nat 2) signs_negligible
    repeated_block_standardized_treated_mean

/-- The normal limit implies negligibility for the repeated signs. -/
example : repeatedBlock.CenteredSquareNegligible repeatedBlock.covariate :=
  repeatedBlock.centeredSquareNegligible_of_normal repeatedBlock.covariate
    signs_variance_pos (tendsto_add_atTop_nat 2) (tendsto_add_atTop_nat 2)
    repeated_block_standardized_treated_mean

/-- The converse without a negligibility hypothesis applies to the repeated signs. -/
example : repeatedBlock.HajekLindebergCondition repeatedBlock.covariate :=
  repeatedBlock.hajekLindebergCondition_of_normal repeatedBlock.covariate
    signs_variance_pos (tendsto_add_atTop_nat 2) (tendsto_add_atTop_nat 2)
    repeated_block_standardized_treated_mean

/-- The contrast equivalence gives the Lindeberg condition for the repeated-block contrast. -/
example : repeatedBlock.HajekLindebergCondition repeatedBlock.contrastVector :=
  (repeatedBlock.standardized_diffInMeans_normal_iff_hajekLindebergCondition
    repeated_block_contrast_hajek_max.1 (tendsto_add_atTop_nat 2) (tendsto_add_atTop_nat 2)).1
    repeated_block_standardized_contrast

/-- A single symmetric unit-variance two-point law, with a zero remainder, does not approach
the standard normal law. -/
example :
    let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    ¬ ∀ t : ℝ, Tendsto (fun _ : ℕ => charFun (varianceScaledBernoulli p 1) t)
      atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
  dsimp only
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  intro h
  apply no_standard_normal_of_two_point_factor (fun _ => p) (fun _ => 1) (fun _ => μ)
    1 zero_lt_one (fun _ => by norm_num)
  · intro _
    change (∫⁻ z, ENNReal.ofReal (z ^ 2) ∂Measure.dirac (0 : ℝ)) ≤ ENNReal.ofReal (1 - 1)
    rw [lintegral_dirac' _ (by fun_prop)]
    norm_num
  · intro t
    change Tendsto (fun _ : ℕ => charFun (varianceScaledBernoulli p 1) t *
      charFun (Measure.dirac 0) t) atTop _
    simpa [p, charFun_dirac] using h t

end CausalInference.Randomized.PopulationSequence
