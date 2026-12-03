/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.SubclassificationBiasBoundary

/-!
# Numerical examples for the best boundary of two subclasses

## Main results

* `twoSubclass_quartile_example`: splitting a standard normal covariate at its upper quartile
  (`Φ(z) = 3/4`) gives the proportion `16 φ(z)² / 3 ∈ (0.537, 0.541)`, strictly below the value
  `2 / π ∈ (0.636, 0.637)` of the median split.
* `twoSubclass_one_example`: the split at `z = 1` gives a proportion strictly below `2 / π`.

## References

* W. G. Cochran, The effectiveness of adjustment by subclassification in removing bias in
  observational studies, *Biometrics* 24 (1968) 295 to 313.
-/

@[expose] public section

namespace CausalInference

namespace Subclassification

open MeasureTheory ProbabilityTheory Real Finset BiasAnalysis.Distributions

/-- **The upper quartile split.** For `Φ(z) = 3/4` the two subclass proportion
`φ(z)² / Φ(z) + φ(z)² / (1 - Φ(z))` lies in `(0.537, 0.541)`, below `2 / π`. -/
theorem twoSubclass_quartile_example {z : ℝ} (hz : cdf (gaussianReal 0 1) z = 3 / 4) :
    0.537 < stdNormalPDF z ^ 2 / cdf (gaussianReal 0 1) z +
        stdNormalPDF z ^ 2 / (1 - cdf (gaussianReal 0 1) z) ∧
      stdNormalPDF z ^ 2 / cdf (gaussianReal 0 1) z +
        stdNormalPDF z ^ 2 / (1 - cdf (gaussianReal 0 1) z) < 0.541 ∧
      stdNormalPDF z ^ 2 / cdf (gaussianReal 0 1) z +
        stdNormalPDF z ^ 2 / (1 - cdf (gaussianReal 0 1) z) < 2 / π := by
  obtain ⟨hl, hu⟩ := quantile_mem hz
    (SubgroupInteraction.cdf_stdNormal_lt_of_poly (x := 0.672) (c := 3 / 4) 4 (by norm_num)
      (by norm_num) (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial]))
    (SubgroupInteraction.lt_cdf_stdNormal_of_poly (x := 0.676) 4 (by norm_num)
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial]))
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, BiasAnalysis.Distributions.cdf_stdNormal_zero] at hz
    norm_num at hz
  refine ⟨?_, ?_, twoSubclass_reduction_lt hz0⟩ <;>
  · have he := exp_quantile_mem (eU := 0.795735) (eL := 0.797885) (by norm_num) hl hu
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have key := mul_mem_of_mem inv_sqrt_two_pi_sq_mem (sq_mem_of_mem (by norm_num) he)
      (by norm_num) (by norm_num)
    rw [hz, stdNormalPDF_eq_mul]
    have e : ((√(2 * π))⁻¹ * exp (-(z ^ 2 / 2))) ^ 2 / (3 / 4) +
        ((√(2 * π))⁻¹ * exp (-(z ^ 2 / 2))) ^ 2 / (1 - 3 / 4) =
        16 / 3 * (((√(2 * π))⁻¹) ^ 2 * exp (-(z ^ 2 / 2)) ^ 2) := by ring
    rw [e]
    norm_num at key ⊢
    linarith [key.1, key.2]

/-- **The split at `z = 1`** removes strictly less than the median split. -/
theorem twoSubclass_one_example :
    1 - ∑ i, (∫ x in twoSubclass 1 ⁻¹' {i}, stdNormalPDF x) *
        ((∫ x in twoSubclass 1 ⁻¹' {i}, x ^ 2 * stdNormalPDF x) /
            (∫ x in twoSubclass 1 ⁻¹' {i}, stdNormalPDF x) -
          ((∫ x in twoSubclass 1 ⁻¹' {i}, x * stdNormalPDF x) /
            (∫ x in twoSubclass 1 ⁻¹' {i}, stdNormalPDF x)) ^ 2) < 2 / π := by
  obtain ⟨hle, hiff⟩ := twoSubclass_one_sub_within_le 1
  exact lt_of_le_of_ne hle fun h => one_ne_zero (hiff.1 h)

end Subclassification

end CausalInference
