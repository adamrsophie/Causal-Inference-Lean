/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.IndirectComparisonEValue

/-!
# The E-value of a protective confidence interval

For a confidence interval `[lo, hi]` of a risk ratio lying below the null (`lo ≤ hi < 1`), the
E-value of the interval `eValueLimit lo hi` is the E-value of the upper limit `hi`, the limit
closest to the null. This file proves the protective counterpart of
`one_lt_div_of_max_lt_eValueLimit`: a confounder with parameters `a, b ≥ 1` whose larger parameter
is below `eValueLimit lo hi` cannot move the upper limit to the null, that is `hi * B < 1` for
every bias factor `0 < B ≤ boundingFactor a b`. The two side conditions `lo ≤ hi` and
`a, b ≥ 1` cannot be dropped: concrete counterexamples are given.

## Main results

* `eValueLimit_of_lt_one`: for `lo ≤ hi < 1`, `eValueLimit lo hi = eValue hi`.
* `mul_lt_one_of_max_lt_eValueLimit`: for `lo ≤ hi < 1`, `a, b ≥ 1`,
  `max a b < eValueLimit lo hi` and `0 < B ≤ boundingFactor a b`, `hi * B < 1`.
* `mul_eq_one_of_eValueLimit`, `isLeast_eValueLimit_of_lt_one`: the diagonal confounder at
  `E = eValueLimit lo hi` moves the upper limit exactly to the null, and `E` is the least common
  strength that does so.
* `not_mul_lt_one_of_one_lt_lo`, `not_mul_lt_one_of_lt_one_params`: the conclusion fails when
  `1 < lo` (an empty interval) or when the parameters are below one.

## References

* T. J. VanderWeele and P. Ding, *Sensitivity analysis in observational research: introducing the
  E-value*, Annals of Internal Medicine 167 (2017).
-/

@[expose] public section

namespace CausalInference

namespace BiasAnalysis

namespace IndirectComparisonBias

open Set BiasFormulas ExternalAdjustment

/-- For an interval `lo ≤ hi < 1` below the null, the E-value of the interval is the E-value of
its upper limit. -/
theorem eValueLimit_of_lt_one {lo hi : ℝ} (hlo : lo ≤ hi) (hhi : hi < 1) :
    eValueLimit lo hi = eValue hi := by
  rw [eValueLimit, ite_eq_right (by linarith), ite_eq_left hhi]

/-- **A confounder below the E-value of the upper limit leaves the interval below the null.**
For an interval `lo ≤ hi < 1`, a confounder with parameters `a, b ≥ 1` and
`max a b < eValueLimit lo hi`, and any bias factor `0 < B ≤ boundingFactor a b` it may produce,
the corrected upper limit `hi * B` is still below one. -/
theorem mul_lt_one_of_max_lt_eValueLimit {lo hi a b B : ℝ} (hlo : lo ≤ hi) (hhi : hi < 1)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hmax : max a b < eValueLimit lo hi) (hB0 : 0 < B)
    (hB : B ≤ boundingFactor a b) : hi * B < 1 := by
  rcases le_or_gt hi 0 with h0 | h0
  · nlinarith
  rw [eValueLimit_of_lt_one hlo hhi] at hmax
  have hlt : boundingFactor a b < hi⁻¹ := by
    by_contra hle
    exact absurd (eValue_le_max_of_lt_one h0 hhi ha hb (not_lt.1 hle)) (not_le.2 hmax)
  calc hi * B ≤ hi * boundingFactor a b := mul_le_mul_of_nonneg_left hB h0.le
    _ < hi * hi⁻¹ := mul_lt_mul_of_pos_left hlt h0
    _ = 1 := mul_inv_cancel₀ h0.ne'

/-- **The diagonal confounder at the E-value of the upper limit moves that limit to the null**:
for `0 < hi`, `lo ≤ hi < 1` and `E = eValueLimit lo hi`, `hi * boundingFactor E E = 1`. -/
theorem mul_eq_one_of_eValueLimit {lo hi : ℝ} (h0 : 0 < hi) (hlo : lo ≤ hi) (hhi : hi < 1) :
    hi * boundingFactor (eValueLimit lo hi) (eValueLimit lo hi) = 1 := by
  rw [eValueLimit_of_lt_one hlo hhi]
  exact boundingFactor_eValue_inv h0 hhi.le

/-- **The E-value of a protective interval is the least common strength** that moves the upper
limit to the null: for `0 < hi`, `lo ≤ hi < 1`, it is the least `v ≥ 1` with
`1 / hi ≤ boundingFactor v v`. -/
theorem isLeast_eValueLimit_of_lt_one {lo hi : ℝ} (h0 : 0 < hi) (hlo : lo ≤ hi) (hhi : hi < 1) :
    IsLeast {v | 1 ≤ v ∧ hi⁻¹ ≤ boundingFactor v v} (eValueLimit lo hi) := by
  rw [eValueLimit_of_lt_one hlo hhi]
  exact isLeast_eValue_of_le_one h0 hhi.le

/-- `boundingFactor 3 3 = 9/5`. -/
lemma boundingFactor_three_three : boundingFactor 3 3 = 9 / 5 := by
  norm_num [boundingFactor]

/-- **The hypothesis `lo ≤ hi` cannot be dropped.** For `lo = 2`, `hi = 9/10` (so that
`eValueLimit lo hi = eValue 2 = 2 + √2` is the E-value of the lower limit), the pair `a = b = 3`
has `max a b < eValueLimit lo hi`, and the bias `B = boundingFactor 3 3 = 9/5` gives
`hi * B = 81/50 > 1`. -/
theorem not_mul_lt_one_of_one_lt_lo :
    (9 / 10 : ℝ) < 1 ∧ max (3 : ℝ) 3 < eValueLimit 2 (9 / 10) ∧
      (0 : ℝ) < 9 / 5 ∧ (9 / 5 : ℝ) ≤ boundingFactor 3 3 ∧ ¬ (9 / 10 : ℝ) * (9 / 5) < 1 := by
  have hs : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  refine ⟨by norm_num, ?_, by norm_num, boundingFactor_three_three.ge, by norm_num⟩
  rw [eValueLimit, ite_eq_left (by norm_num), eValue_of_one_le (by norm_num)]
  norm_num
  linarith

/-- **The hypotheses `a, b ≥ 1` cannot be dropped.** For the interval `[1/2, 9/10]` the pair
`a = b = 3/5` has `max a b = 3/5 < 1 ≤ eValueLimit lo hi`, but `boundingFactor (3/5) (3/5) = 9/5`
and the bias `B = 9/5` gives `hi * B = 81/50 > 1`. -/
theorem not_mul_lt_one_of_lt_one_params :
    (1 / 2 : ℝ) ≤ 9 / 10 ∧ (9 / 10 : ℝ) < 1 ∧
      max (3 / 5 : ℝ) (3 / 5) < eValueLimit (1 / 2) (9 / 10) ∧
      boundingFactor (3 / 5) (3 / 5) = 9 / 5 ∧ ¬ (9 / 10 : ℝ) * (9 / 5) < 1 := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num [boundingFactor], by norm_num⟩
  rw [eValueLimit_of_lt_one (by norm_num) (by norm_num)]
  have := one_le_eValue (show (0 : ℝ) < 9 / 10 by norm_num)
  rw [max_self]
  linarith

end IndirectComparisonBias

end BiasAnalysis

end CausalInference
