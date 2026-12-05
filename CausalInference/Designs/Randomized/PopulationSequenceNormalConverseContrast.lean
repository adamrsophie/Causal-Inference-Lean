/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Designs.Randomized.PopulationSequenceNormalContrast
public import CausalInference.Designs.Randomized.PopulationSequenceNormalConverse

/-!
# The converse for the difference in means

## Main results

* `PopulationSequence.standardized_diffInMeans_normal_iff_hajekLindebergCondition`:
  under positive contrast-vector variances and diverging arms, exact Neyman
  standardization gives a standard normal limit exactly under the truncated
  squared-mass condition for the contrast vector.

## References

* J. Hájek (1960), Limiting distributions in simple random sampling from a finite population,
  Publications of the Mathematical Institute of the Hungarian Academy of Sciences 5, 361 to 374.
-/

@[expose] public section

namespace CausalInference.Randomized.PopulationSequence

open Finset Filter MeasureTheory ProbabilityTheory

variable (P : PopulationSequence)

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

/-- With positive contrast-vector variances and two growing arms, the standardized difference
in means has a standard normal limit exactly when the contrast vector satisfies the
finite-population Lindeberg condition. -/
theorem standardized_diffInMeans_normal_iff_hajekLindebergCondition
    (hv : ∀ k, 0 < popVar (P.contrastVector k)) (h1 : Tendsto P.n1 atTop atTop)
    (h0 : Tendsto P.n0 atTop atTop) :
    TendstoInDistribution P.standardizedDifferenceInMeans atTop id P.designMeasure
      (gaussianReal 0 1) ↔ P.HajekLindebergCondition P.contrastVector := by
  constructor
  · intro h
    apply P.hajekLindebergCondition_of_normal P.contrastVector hv h1 h0
    exact h.congr (fun k => ((P.design k).ae_mem_allocationSupport).mono
      fun _ ha => P.standardized_contrast_eq_treated_mean k ha) (ae_of_all _ fun _ => rfl)
  · exact P.standardized_diffInMeans_tendstoInDistribution

end CausalInference.Randomized.PopulationSequence
