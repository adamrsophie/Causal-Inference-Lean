/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Interaction.SubgroupInteractionTest
public import CausalInference.NetworkMetaAnalysis.ProbitAggregation

/-!
# Numerical power of the subgroup interaction test

Certified values for the two sided test at the critical value `1.96` with overall noncentrality
`2.8 ≈ 1.96 + 0.84`, the design that gives the overall test a power of about 80% (Brookes et
al., 2004).

## Main results

* `subgroupInteraction_cdf_bounds`: `Φ(0.56) ∈ (0.7122, 0.7123)`, `Φ(0.84) ∈ (0.7995, 0.7996)`,
  `Φ(0.02) < 0.508` and `0.9986 < Φ(3)`.
* `twoSidedPower_overall_example`: the overall power `twoSidedPower 2.8 1.96` lies in
  `(0.79, 0.81)`.
* `twoSidedPower_interaction_example`: with an interaction equal to the overall effect
  (`ψ = 1`) and equal subgroups the interaction power lies in `(0.28, 0.30)`; the paper reports
  about 29%.
* `inflationFactor_examples`: the sample size inflation `4 / ψ²` is `4`, `16` and `100` for
  `ψ = 1`, `1/2`, `1/5`, and the subgroup ratio `1:2` raises the variance factor from `4` to
  `9/2`.
* `exactlyOne_example`: each equal subgroup test then has power `p ∈ (1/2, 0.51)`, so exactly
  one subgroup is significant with probability `2 p (1 - p) ∈ (0.4998, 1/2]`; under the null with
  `p = 0.05` the probability is `0.095`.

## References

* S. T. Brookes, E. Whitely, M. Egger, G. Davey Smith, P. A. Mulheran and T. J. Peters, Subgroup
  analyses in randomized trials: risks of subgroup-specific analyses; power and sample size for
  the interaction test, *Journal of Clinical Epidemiology* 57 (2004) 229 to 236.
-/

@[expose] public section

namespace CausalInference

namespace SubgroupInteraction

open MeasureTheory ProbabilityTheory BiasAnalysis.Distributions

/-- A certified lower bound `c < Φ(x)` from the even polynomial bound. -/
lemma lt_cdf_stdNormal_of_poly {x c : ℝ} (m : ℕ) (hx : 0 ≤ x)
    (hp : 0 ≤ gaussIntPoly (2 * m) x)
    (h : (c - 1 / 2) ^ 2 * (2 * 3.141593) < gaussIntPoly (2 * m) x ^ 2) :
    c < cdf (gaussianReal 0 1) x := by
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have h1 := mul_sqrt_two_pi_lt hp h
  have h2 : c - 1 / 2 < gaussIntPoly (2 * m) x / Real.sqrt (2 * Real.pi) :=
    (lt_div_iff₀ hs).2 h1
  linarith [(cdf_stdNormal_mem_polyBounds m hx).1]

/-- A certified upper bound `Φ(x) < c` from the odd polynomial bound. -/
lemma cdf_stdNormal_lt_of_poly {x c : ℝ} (m : ℕ) (hx : 0 ≤ x) (hc : 0 ≤ c - 1 / 2)
    (h : gaussIntPoly (2 * m + 1) x ^ 2 < (c - 1 / 2) ^ 2 * (2 * 3.141592)) :
    cdf (gaussianReal 0 1) x < c := by
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have h1 := lt_mul_sqrt_two_pi hc h
  have h2 : gaussIntPoly (2 * m + 1) x / Real.sqrt (2 * Real.pi) < c - 1 / 2 :=
    (div_lt_iff₀ hs).2 h1
  linarith [(cdf_stdNormal_mem_polyBounds m hx).2]

/-- Certified values of `Φ` used below. -/
theorem subgroupInteraction_cdf_bounds :
    (0.7122 < cdf (gaussianReal 0 1) 0.56 ∧ cdf (gaussianReal 0 1) 0.56 < 0.7123) ∧
    (0.7995 < cdf (gaussianReal 0 1) 0.84 ∧ cdf (gaussianReal 0 1) 0.84 < 0.7996) ∧
    cdf (gaussianReal 0 1) 0.02 < 0.508 ∧ 0.9986 < cdf (gaussianReal 0 1) 3 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact lt_cdf_stdNormal_of_poly 4 (by norm_num)
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial])
  · exact cdf_stdNormal_lt_of_poly 4 (by norm_num) (by norm_num)
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial])
  · exact lt_cdf_stdNormal_of_poly 5 (by norm_num)
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial])
  · exact cdf_stdNormal_lt_of_poly 5 (by norm_num) (by norm_num)
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial])
  · exact cdf_stdNormal_lt_of_poly 2 (by norm_num) (by norm_num)
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial])
  · exact lt_cdf_stdNormal_of_poly 12 (by norm_num)
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial])

/-- The lower tail beyond `-3`: `0 < Φ(-x) < 0.0014` for `x ≥ 3`. -/
lemma cdf_stdNormal_neg_tail {x : ℝ} (hx : 3 ≤ x) :
    0 < cdf (gaussianReal 0 1) (-x) ∧ cdf (gaussianReal 0 1) (-x) < 0.0014 := by
  refine ⟨(NetworkMetaAnalysis.cdf_gaussianReal_mem_Ioo _).1, ?_⟩
  rw [cdf_stdNormal_neg]
  have h3 := subgroupInteraction_cdf_bounds.2.2.2
  have hm := NetworkMetaAnalysis.strictMono_cdf_gaussianReal.monotone hx
  linarith

/-- **The overall power at noncentrality `2.8`** is about 80%. -/
theorem twoSidedPower_overall_example :
    0.79 < twoSidedPower 2.8 1.96 ∧ twoSidedPower 2.8 1.96 < 0.81 := by
  have h := subgroupInteraction_cdf_bounds.2.1
  have ht := cdf_stdNormal_neg_tail (x := 4.76) (by norm_num)
  rw [twoSidedPower, show (2.8 : ℝ) - 1.96 = 0.84 by norm_num,
    show -(2.8 : ℝ) - 1.96 = -4.76 by norm_num]
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

/-- **The interaction power for `ψ = 1`.** If the overall estimate has variance `V > 0` and
noncentrality `δ / √V = 2.8`, an interaction equal to `δ` has, with equal subgroups (variance
`4 V`), power in `(0.28, 0.30)`. -/
theorem twoSidedPower_interaction_example {δ V : ℝ} (h : δ / Real.sqrt V = 2.8) :
    0.28 < twoSidedPower (1 * δ / Real.sqrt (4 * V)) 1.96 ∧
      twoSidedPower (1 * δ / Real.sqrt (4 * V)) 1.96 < 0.30 := by
  rw [interaction_noncentrality_eq, h, twoSidedPower,
    show (1 : ℝ) / 2 * 2.8 - 1.96 = -0.56 by norm_num,
    show -((1 : ℝ) / 2 * 2.8) - 1.96 = -3.36 by norm_num, cdf_stdNormal_neg]
  have h1 := subgroupInteraction_cdf_bounds.1
  have ht := cdf_stdNormal_neg_tail (x := 3.36) (by norm_num)
  constructor <;> linarith [h1.1, h1.2, ht.1, ht.2]

/-- **Inflation factors.** For equal subgroups the sample size `N / (ψ² f (1 - f))` of
`interaction_noncentrality_eq_iff` is `4 N`, `16 N`, `100 N` for `ψ = 1`, `1/2`, `1/5`; the
variance factor `1 / (f (1 - f))` is `4` for equal subgroups and `9/2` for the ratio `1:2`. -/
theorem inflationFactor_examples (N : ℝ) :
    N / ((1 : ℝ) ^ 2 * (1 / 2 * (1 - 1 / 2))) = 4 * N ∧
      N / ((1 / 2 : ℝ) ^ 2 * (1 / 2 * (1 - 1 / 2))) = 16 * N ∧
      N / ((1 / 5 : ℝ) ^ 2 * (1 / 2 * (1 - 1 / 2))) = 100 * N ∧
      1 / ((1 / 2 : ℝ) * (1 - 1 / 2)) = 4 ∧ 1 / ((1 / 3 : ℝ) * (1 - 1 / 3)) = 9 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> ring

/-- **Exactly one significant subgroup at 80% overall power.** With overall noncentrality `2.8`
each equal subgroup estimate has variance `2 V`, hence noncentrality `2.8 / √2`, and its two
sided test has power `p ∈ (1/2, 0.51)`. Two independent such tests give exactly one significant
result with probability `2 p (1 - p) ∈ (0.4998, 1/2]`. Under the null, `p = 0.05` gives
`0.095`. -/
theorem exactlyOne_example :
    (1 / 2 < twoSidedPower (2.8 / Real.sqrt 2) 1.96 ∧
      twoSidedPower (2.8 / Real.sqrt 2) 1.96 < 0.51) ∧
    (0.4998 < 2 * twoSidedPower (2.8 / Real.sqrt 2) 1.96 *
      (1 - twoSidedPower (2.8 / Real.sqrt 2) 1.96)) ∧
    2 * (0.05 : ℝ) * (1 - 0.05) = 0.095 := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hlo : 1.4 < Real.sqrt 2 := by nlinarith
  have hhi : Real.sqrt 2 < 1.4143 := by nlinarith
  have e : 2.8 / Real.sqrt 2 = 1.4 * Real.sqrt 2 := by
    field_simp
    nlinarith
  have hx0 : 0 < 2.8 / Real.sqrt 2 - 1.96 := by rw [e]; nlinarith
  have hx1 : 2.8 / Real.sqrt 2 - 1.96 < 0.02 := by rw [e]; nlinarith
  have hΦ0 : 1 / 2 < cdf (gaussianReal 0 1) (2.8 / Real.sqrt 2 - 1.96) := by
    rw [← cdf_stdNormal_zero]
    exact NetworkMetaAnalysis.strictMono_cdf_gaussianReal hx0
  have hΦ1 : cdf (gaussianReal 0 1) (2.8 / Real.sqrt 2 - 1.96) < 0.508 :=
    (NetworkMetaAnalysis.strictMono_cdf_gaussianReal hx1).trans
      subgroupInteraction_cdf_bounds.2.2.1
  have ht := cdf_stdNormal_neg_tail (x := 2.8 / Real.sqrt 2 + 1.96) (by linarith)
  have hp : 1 / 2 < twoSidedPower (2.8 / Real.sqrt 2) 1.96 ∧
      twoSidedPower (2.8 / Real.sqrt 2) 1.96 < 0.51 := by
    rw [twoSidedPower, show -(2.8 / Real.sqrt 2) - 1.96 = -(2.8 / Real.sqrt 2 + 1.96) by ring]
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨hp, ?_, by norm_num⟩
  nlinarith [hp.1, hp.2]

end SubgroupInteraction

end CausalInference
