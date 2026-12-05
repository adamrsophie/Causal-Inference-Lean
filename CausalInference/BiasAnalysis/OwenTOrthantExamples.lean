/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.OwenTOrthant

/-!
# Equal-threshold bivariate normal instances

## Main results

* `bivariateNormal_lower_owenT_zero_neg_one`: the lower rectangle at threshold minus one for
  independent normals.
* `bivariateNormal_upper_owenT_zero_zero`: the upper quadrant for independent normals.

## References

* D. B. Owen (1956), Tables for computing bivariate normal probabilities,
  Annals of Mathematical Statistics 27, 1075 to 1090.
-/

@[expose] public section

namespace CausalInference.BiasAnalysis

open MeasureTheory ProbabilityTheory Set Distributions

/-- The independent lower orthant at minus one has probability Φ(-1) squared. -/
theorem bivariateNormal_lower_owenT_zero_neg_one :
    (bivariateNormal 0).real {x | x 0 ≤ -1 ∧ x 1 ≤ -1} = cdf (gaussianReal 0 1) (-1) ^ 2 := by
  rw [bivariateNormal_lower_owenT (ρ := 0) ⟨by norm_num, by norm_num⟩ (-1)]
  norm_num only [sub_zero, add_zero, div_one, Real.sqrt_one]
  rw [owenT_one]
  ring

/-- The independent upper quadrant at zero has probability one quarter. -/
theorem bivariateNormal_upper_owenT_zero_zero :
    (bivariateNormal 0).real {x | 0 < x 0 ∧ 0 < x 1} = 1 / 4 := by
  have h := bivariateNormal_upper_owenT (ρ := 0) ⟨by norm_num, by norm_num⟩ 0
  norm_num only [neg_zero, sub_zero, add_zero, div_one, Real.sqrt_one] at h
  rw [owenT_one, cdf_stdNormal_zero] at h
  convert h using 1
  norm_num

end CausalInference.BiasAnalysis
