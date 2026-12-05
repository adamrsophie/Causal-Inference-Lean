/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Designs.Randomized.PopulationSequenceNormal
public import CausalInference.Designs.Randomized.PopulationSequenceExamples

/-!
# A dominant unit without a normal limit

## Main definitions

* `dominantUnitVector`: one unit has value one and every other unit has value zero.

## Main results

* `dominant_unit_not_hajek_lindeberg` and `dominant_unit_not_hajek_max`: neither
  condition holds for the dominant unit vector.
* `dominant_unit_standardized_mean_eq` and `dominant_unit_not_standard_normal`: the
  standardized treated mean takes values in `{-1, 1}` and has no standard normal limit.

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
open scoped Topology NNReal

/-- The first unit of the negative-sign half of the block. -/
def dominantUnit (k : ℕ) : repeatedBlock.Unit k :=
  (⟨0, by omega⟩, false)

/-- On the growing balanced block sequence, a single unit has value one. -/
noncomputable def dominantUnitVector (k : ℕ) (i : repeatedBlock.Unit k) : ℝ :=
  if i = dominantUnit k then 1 else 0

private theorem dominant_card (k : ℕ) :
    (Fintype.card (repeatedBlock.Unit k) : ℝ) = 2 * ((k + 2 : ℕ) : ℝ) := by
  change (Fintype.card (Fin (k + 2) × Bool) : ℝ) = _
  simp [Fintype.card_prod, mul_comm]

private theorem dominant_sum (k : ℕ) : ∑ i, dominantUnitVector k i = 1 := by
  simp [dominantUnitVector]

private theorem dominant_sq_sum (k : ℕ) : ∑ i, (dominantUnitVector k i) ^ 2 = 1 := by
  simp [dominantUnitVector]

private theorem dominant_pop_mean (k : ℕ) :
    popMean (dominantUnitVector k) = (Fintype.card (repeatedBlock.Unit k) : ℝ)⁻¹ := by
  simp [popMean, dominant_sum]

private theorem dominant_centered_sq_sum (k : ℕ) :
    (∑ i, (dominantUnitVector k i - popMean (dominantUnitVector k)) ^ 2) =
      1 - (Fintype.card (repeatedBlock.Unit k) : ℝ)⁻¹ := by
  rw [sum_sq_sub_popMean _ (by have := repeatedBlock.card_gt_one k; omega),
    dominant_sum, dominant_sq_sum, one_pow, mul_one]

private theorem dominant_pop_var (k : ℕ) :
    popVar (dominantUnitVector k) = (Fintype.card (repeatedBlock.Unit k) : ℝ)⁻¹ := by
  have hN : (1 : ℝ) < Fintype.card (repeatedBlock.Unit k) := by
    exact_mod_cast repeatedBlock.card_gt_one k
  have hN0 : (Fintype.card (repeatedBlock.Unit k) : ℝ) ≠ 0 := by linarith
  have hN1 : (Fintype.card (repeatedBlock.Unit k) : ℝ) - 1 ≠ 0 := by linarith
  rw [popVar, dominant_centered_sq_sum]
  field_simp

private theorem dominant_SD (k : ℕ) :
    Real.sqrt (repeatedBlock.treatedMeanVariance dominantUnitVector k) =
      (Fintype.card (repeatedBlock.Unit k) : ℝ)⁻¹ := by
  rw [treatedMeanVariance, dominant_pop_var, dominant_card]
  change Real.sqrt ((2 * ((k + 2 : ℕ) : ℝ))⁻¹ *
    ((((k + 2 : ℕ) : ℝ))⁻¹ - (2 * ((k + 2 : ℕ) : ℝ))⁻¹)) = _
  have hn : (((k + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [show (((k + 2 : ℕ) : ℝ))⁻¹ - (2 * ((k + 2 : ℕ) : ℝ))⁻¹ =
      (2 * ((k + 2 : ℕ) : ℝ))⁻¹ by field_simp; ring, ← sq,
    Real.sqrt_sq (by positivity)]

/-- The standardized treated mean is one if the dominant unit is treated, and minus one
otherwise. -/
theorem dominant_unit_standardized_mean_eq (k : ℕ) (a : repeatedBlock.Unit k → Bool) :
    repeatedBlock.standardizedTreatedMean dominantUnitVector k a =
      2 * treatInd a (dominantUnit k) - 1 := by
  have hsum : ∑ i, treatInd a i * dominantUnitVector k i = treatInd a (dominantUnit k) := by
    simp [dominantUnitVector, mul_ite]
  rw [standardizedTreatedMean, dominant_SD, dominant_pop_mean, dominant_card]
  simp only [armMean, armInd, armSize, ↓reduceIte, regressionArmMean, hsum]
  change ((((k + 2 : ℕ) : ℝ))⁻¹ * treatInd a (dominantUnit k) -
    (2 * ((k + 2 : ℕ) : ℝ))⁻¹) / (2 * ((k + 2 : ℕ) : ℝ))⁻¹ = _
  have hn : (((k + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp

/-- The centered squared-mass fraction above half the total standard deviation is bounded
away from zero. -/
theorem dominant_unit_not_hajek_lindeberg :
    ¬ repeatedBlock.HajekLindebergCondition dominantUnitVector := by
  intro h
  have hlim := h.2.2.2 (1 / 2) (by norm_num)
  have hlo : (1 / 4 : ℝ) ≤ 0 := ge_of_tendsto' hlim (fun k => by
    let N : ℝ := Fintype.card (repeatedBlock.Unit k)
    have hN : 2 ≤ N := by
      dsimp only [N]
      exact_mod_cast (repeatedBlock.card_gt_one k)
    have hs : (repeatedBlock.n1 k : ℝ) *
        Real.sqrt (repeatedBlock.treatedMeanVariance dominantUnitVector k) = 1 / 2 := by
      rw [dominant_SD, dominant_card]
      change (((k + 2 : ℕ) : ℝ)) * (2 * ((k + 2 : ℕ) : ℝ))⁻¹ = _
      have hn : (((k + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
      field_simp
    have hl : 1 / 2 ≤ dominantUnitVector k (dominantUnit k) -
        popMean (dominantUnitVector k) := by
      have hi : N⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hN
      rw [dominant_pop_mean, show dominantUnitVector k (dominantUnit k) = 1 by
        simp [dominantUnitVector]]
      change 1 / 2 ≤ 1 - N⁻¹
      linarith
    let s : Finset (repeatedBlock.Unit k) := {i |
      (1 / 2 : ℝ) * ((repeatedBlock.n1 k : ℝ) *
        Real.sqrt (repeatedBlock.treatedMeanVariance dominantUnitVector k))
        < |dominantUnitVector k i - popMean (dominantUnitVector k)|}
    have hm : dominantUnit k ∈ s := by
      simp only [s, mem_filter, mem_univ, true_and, hs]
      exact (by norm_num : (1 / 2 : ℝ) * (1 / 2) < 1 / 2).trans_le (hl.trans (le_abs_self _))
    have hnum : 1 / 4 ≤ ∑ i ∈ s, (dominantUnitVector k i - popMean (dominantUnitVector k)) ^ 2 :=
      (show (1 / 4 : ℝ) ≤ (dominantUnitVector k (dominantUnit k) -
        popMean (dominantUnitVector k)) ^ 2 by
        nlinarith only [hl, sq_nonneg
          (dominantUnitVector k (dominantUnit k) - popMean (dominantUnitVector k) - 1 / 2)]).trans
        (single_le_sum (f := fun i => (dominantUnitVector k i -
          popMean (dominantUnitVector k)) ^ 2) (fun i _ => sq_nonneg _) hm)
    have hd : 0 < 1 - N⁻¹ := by
      apply sub_pos.mpr
      exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2) hN).trans_lt (by norm_num)
    change (1 / 4 : ℝ) ≤ (∑ i ∈ s, (dominantUnitVector k i - popMean (dominantUnitVector k)) ^ 2) /
      (∑ i, (dominantUnitVector k i - popMean (dominantUnitVector k)) ^ 2)
    rw [dominant_centered_sq_sum]
    exact (le_div_iff₀ hd).2
      ((mul_le_of_le_one_right (by norm_num) (sub_le_self _ (inv_nonneg.mpr (by linarith)))).trans
        hnum))
  norm_num at hlo

/-- The maximal-deviation condition also fails on the dominant unit vector. -/
theorem dominant_unit_not_hajek_max : ¬ repeatedBlock.HajekMaxCondition dominantUnitVector :=
  fun h => dominant_unit_not_hajek_lindeberg
    (repeatedBlock.hajekLindebergCondition_of_max _ h)

/-- The Gaussian probability of the open interval between the two possible values is positive,
whereas the standardized treated mean assigns it probability zero at every index. -/
theorem dominant_unit_not_standard_normal :
    ¬ TendstoInDistribution (repeatedBlock.standardizedTreatedMean dominantUnitVector)
      atTop id repeatedBlock.designMeasure (gaussianReal 0 1) := by
  intro h
  have hz (k : ℕ) : ((repeatedBlock.designMeasure k).map
      (repeatedBlock.standardizedTreatedMean dominantUnitVector k)) (Set.Ioo (-1) 1) = 0 := by
    rw [Measure.map_apply (measurable_of_finite _) measurableSet_Ioo]
    have he : (repeatedBlock.standardizedTreatedMean dominantUnitVector k) ⁻¹'
        Set.Ioo (-1) 1 = ∅ := by
      ext a
      simp only [Set.mem_preimage, Set.mem_Ioo, Set.mem_empty_iff_false,
        dominant_unit_standardized_mean_eq]
      cases ha : a (dominantUnit k) <;> norm_num [treatInd, ha]
    rw [he, measure_empty]
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto
    (isOpen_Ioo (a := (-1 : ℝ)) (b := 1))
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id, hz, liminf_const] at hport
  have hvol := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0))
    (le_antisymm hport bot_le)
  rw [Real.volume_Ioo] at hvol
  norm_num at hvol

end CausalInference.Randomized.PopulationSequence
