/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Designs.Randomized.PopulationSequenceNormal

/-!
# The normal limit of the difference in means

## Main definitions

* `PopulationSequence.contrastVector`: the treatment and control potential outcomes divided
  by their respective arm sizes and added.
* `PopulationSequence.exactNeymanVariance`: the exact design variance of the contrast.
* `PopulationSequence.standardizedDifferenceInMeans`: the observed difference minus the
  average effect, divided by its exact design standard deviation.

## Main results

* `PopulationSequence.diffInMeansObs_eq_affine_armMean`: the contrast as a function of
  the treated arm mean of the contrast vector.
* `PopulationSequence.standardized_diffInMeans_tendstoInDistribution`: the normal limit.

## References

* X. Li and P. Ding (2017), General forms of finite population central limit theorems with
  applications to causal inference, Journal of the American Statistical Association 112,
  1759 to 1769.
-/

@[expose] public section

namespace CausalInference.Randomized.PopulationSequence

open Finset Filter MeasureTheory ProbabilityTheory

variable (P : PopulationSequence)

/-- The fixed population vector whose treated total gives the stochastic component of the
difference in means. -/
noncomputable def contrastVector (k : ℕ) (i : P.Unit k) : ℝ :=
  (P.outcomes k).y1 i / P.n1 k + (P.outcomes k).y0 i / P.n0 k

/-- On the complete randomization support, the observed contrast equals the treated arm
mean of the contrast vector times the treatment count, minus the scaled control total. -/
theorem diffInMeansObs_eq_affine_armMean (k : ℕ) {a : P.Unit k → Bool}
    (ha : a ∈ (P.design k).support) :
    (P.outcomes k).diffInMeansObs a =
      (P.n1 k : ℝ) * P.armMean true P.contrastVector k a -
        (P.n0 k : ℝ)⁻¹ * ∑ i, (P.outcomes k).y0 i := by
  have hn : (P.n1 k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (P.arm_size_pos true k).ne'
  rw [PotentialOutcomes.diffInMeansObs_eq_diffInMeans _ (P.arm_sum k) ha,
    PotentialOutcomes.diffInMeans_eq_linear]
  simp only [armMean, armInd, armSize, ↓reduceIte, regressionArmMean, contrastVector,
    ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  ring

private theorem contrastVector_mean_eq (k : ℕ) :
    (P.n1 k : ℝ) * popMean (P.contrastVector k) -
      (P.n0 k : ℝ)⁻¹ * ∑ i, (P.outcomes k).y0 i = (P.outcomes k).ate := by
  have hn1 : (P.n1 k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (P.arm_size_pos true k).ne'
  have hn0 : (P.n0 k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (P.arm_size_pos false k).ne'
  have hN : (Fintype.card (P.Unit k) : ℝ) = (P.n1 k : ℝ) + P.n0 k := by
    exact_mod_cast (P.arm_sum k).symm
  have hpos1 : (0 : ℝ) < P.n1 k := by exact_mod_cast P.arm_size_pos true k
  have hpos0 : (0 : ℝ) < P.n0 k := by exact_mod_cast P.arm_size_pos false k
  simp only [popMean, contrastVector, PotentialOutcomes.ate, PotentialOutcomes.unitEffect,
    sum_add_distrib, sum_sub_distrib, ← sum_div, hN]
  field_simp
  ring

/-- The exact Neyman variance, including the subtraction for the variance of unit effects. -/
noncomputable def exactNeymanVariance (k : ℕ) : ℝ :=
  P.neymanUpper k - (P.outcomes k).varEffect / Fintype.card (P.Unit k)

/-- The exact Neyman variance is the squared treatment count times the design variance
of the treated mean of the contrast vector. -/
theorem exactNeymanVariance_eq_mul_treatedMeanVariance (k : ℕ) :
    P.exactNeymanVariance k =
      (P.n1 k : ℝ) ^ 2 * P.treatedMeanVariance P.contrastVector k := by
  let d := P.design k
  let f := P.armMean true P.contrastVector k
  let c := (P.n0 k : ℝ)⁻¹ * ∑ i, (P.outcomes k).y0 i
  have hV : d.variance (P.outcomes k).diffInMeansObs = P.exactNeymanVariance k :=
    neyman_variance_obs _ (P.arm_sum k) (P.arm_size_pos true k) (P.arm_size_pos false k)
  rw [← hV, d.variance_congr (g := fun a => (P.n1 k : ℝ) * f a - c)
    (fun a ha => P.diffInMeansObs_eq_affine_armMean k ha), Design.variance_eq_measureVariance]
  rw [variance_sub_const (AEStronglyMeasurable.of_discrete) c, variance_const_mul,
    ← Design.variance_eq_measureVariance, P.treated_mean_variance_eq]

/-- The exact contrast variance is positive when the contrast vector is nonconstant. -/
theorem exactNeymanVariance_pos (k : ℕ) (hv : 0 < popVar (P.contrastVector k)) :
    0 < P.exactNeymanVariance k := by
  have hn : (0 : ℝ) < P.n1 k := by exact_mod_cast P.arm_size_pos true k
  have hlt : (P.n1 k : ℝ) < Fintype.card (P.Unit k) := by
    have := P.arm_sum k
    have := P.two_le_n0 k
    exact_mod_cast (by omega : P.n1 k < Fintype.card (P.Unit k))
  rw [P.exactNeymanVariance_eq_mul_treatedMeanVariance, treatedMeanVariance]
  exact mul_pos (pow_pos hn _) (mul_pos hv (sub_pos.mpr (inv_strictAnti₀ hn hlt)))

/-- The observed difference in means centered at the average effect and scaled by its
exact Neyman standard deviation. -/
noncomputable def standardizedDifferenceInMeans (k : ℕ) (a : P.Unit k → Bool) : ℝ :=
  ((P.outcomes k).diffInMeansObs a - (P.outcomes k).ate) / Real.sqrt (P.exactNeymanVariance k)

private theorem standardized_contrast_eq_treated_mean (k : ℕ) {a : P.Unit k → Bool}
    (ha : a ∈ (P.design k).support) :
    P.standardizedDifferenceInMeans k a = P.standardizedTreatedMean P.contrastVector k a := by
  have hn : (0 : ℝ) < P.n1 k := by exact_mod_cast P.arm_size_pos true k
  rw [standardizedDifferenceInMeans, P.diffInMeansObs_eq_affine_armMean k ha,
    ← P.contrastVector_mean_eq k, P.exactNeymanVariance_eq_mul_treatedMeanVariance,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn.le, standardizedTreatedMean]
  rw [show _ - _ - (_ - _) = (P.n1 k : ℝ) *
    (P.armMean true P.contrastVector k a - popMean (P.contrastVector k)) by ring]
  exact mul_div_mul_left _ _ hn.ne'

/-- Under the finite-population Lindeberg condition for the contrast vector, the standardized
observed difference in means has a standard normal limit. -/
theorem standardized_diffInMeans_tendstoInDistribution
    (h : P.HajekLindebergCondition P.contrastVector) :
    TendstoInDistribution P.standardizedDifferenceInMeans atTop id P.designMeasure
      (gaussianReal 0 1) :=
  (P.standardized_treated_mean_tendstoInDistribution _ h).congr
    (fun k => ((P.design k).ae_mem_allocationSupport).mono
      fun _ ha => (P.standardized_contrast_eq_treated_mean k ha).symm)
    (ae_of_all _ fun _ => rfl)

/-- Under the maximal-deviation condition for the contrast vector, the standardized observed
difference in means has a standard normal limit. -/
theorem standardized_diffInMeans_tendstoInDistribution_of_max
    (h : P.HajekMaxCondition P.contrastVector) :
    TendstoInDistribution P.standardizedDifferenceInMeans atTop id P.designMeasure
      (gaussianReal 0 1) :=
  P.standardized_diffInMeans_tendstoInDistribution (P.hajekLindebergCondition_of_max _ h)

end CausalInference.Randomized.PopulationSequence
