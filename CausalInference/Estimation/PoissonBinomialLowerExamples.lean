/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialExamples
public import CausalInference.Estimation.PoissonBinomialLowerVariance

/-!
# Worked examples for the lower bound and the variance criterion

* **The test function at `s = 30`.** The first difference at `0` is at least `1 - 1/900`, the
  second difference is at most `1/3`.
* **Three trials with success probabilities `1/2, 1/4, 1/4`.** The mean success probability is
  `1/3`, `x = nπ(1 - π) = 2/3`, the spread is `1/24`, the variance is `5/8`, so the variance
  defect is `r = 1 - (5/8)/(2/3) = 1/16`, and the factor is
  `c = 1 - (1/3)⁴ - (2/3)⁴ = 64/81`. The supremum distance is `d = tvDist / 2 = 7/288`.
  The lower bound reads `1/(21616 · 24) ≤ 7/288`; Corollary 1 reads
  `(1/43232)(64/81)(1/16) ≤ 7/288 ≤ (3/4)(64/81)(1/16) = 1/27`; the control of the defect
  reads `1/16 ≤ 4 (64/81)`; and `(1/16)² ≤ 345856 (7/144)`.
* **A constant sequence.** The sequence repeating the three trials has total variation `7/144`
  at every index, so by Corollary 2 its variance ratio does not tend to `1`.
* **Two trials.** For `(3/4, 1/4)` the closed form `(q₁ - q₂)² = 1/4` is the total variation and
  the bound; the constant for two trials at `π = 1/2` is `1`.

## Main results

* `lowerTest_thirty_examples`, `lowerTest_thirty_bounds`, `moments_threeTrials`,
  `curvWeight_threeTrials`, `stein_lowerTest_threeTrials`, `bounds_threeTrials`.
* `lower_bound_threeTrials`, `corollary_one_threeTrials`,
  `one_sub_variance_div_threeTrials`, `not_tendsto_variance_ratio_threeTrials`,
  `tvDist_two_eq_twoTrials`.

## References

* W. Ehm, *Binomial approximation to the Poisson binomial distribution*, Statistics &
  Probability Letters 11 (1991), 7-16.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

namespace CausalInference

namespace PoissonBinomial

open NetworkMetaRegression

/-! ### The test function at `s = 30` -/

/-- At `s = 30`: `G(1) - G(0) ≥ 1 - 1/900`, and the second difference at `0` is at most
`10/30 = 1/3` in absolute value. -/
theorem lowerTest_thirty_examples :
    1 - 1 / 900 ≤ lowerTest 30 1 - lowerTest 30 0 ∧
      |(lowerTest 30 1 - lowerTest 30 0) - (lowerTest 30 0 - lowerTest 30 (0 - 1))| ≤ 1 / 3 := by
  refine ⟨?_, ?_⟩
  · have h := lowerTest_succ_sub_ge (s := 30) (by norm_num) 0
    norm_num at h ⊢
    linarith
  · have h := abs_lowerTest_second_diff_le (s := 30) (by norm_num) 0
    norm_num at h ⊢
    linarith

theorem variance_div_threeTrials :
    1 - variance (fun k : ℕ => (k : ℝ)) (poissonBinomial threeTrials) /
        (3 * meanProb threeTrials * (1 - meanProb threeTrials)) = 1 / 16 := by
  rw [variance_threeTrials, meanProb_threeTrials]; norm_num

/-- The remaining analytic estimates at `s = 30`: the derivative identities, the bound
`|g''| ≤ 1/3`, the mean value bound for `g` with constant `1`, and the bounds
`z g(z) ≤ 900`, `|g(u)| ≤ 1/2 + 450` and `|z g(z - 1)| ≤ 1350 + 1/2` at `z = u = 1`. -/
theorem lowerTest_thirty_bounds :
    HasDerivAt (fun t => Real.exp (-(t / 30) ^ 2))
        (Real.exp (-(1 / 30) ^ 2) * (-(2 * 1 / 30 ^ 2))) 1 ∧
      HasDerivAt (lowerTest 30) (lowerTestDeriv 30 1) 1 ∧
      HasDerivAt (lowerTestDeriv 30) (lowerTestDeriv2 30 1) 1 ∧
      |lowerTestDeriv2 30 1| ≤ 1 / 3 ∧
      |lowerTest 30 (1 + 1) - lowerTest 30 1| ≤ 1 ∧
      |lowerTest 30 1 - lowerTest 30 (1 - 1)| ≤ 1 ∧
      1 * lowerTest 30 1 ≤ 900 ∧ 0 ≤ 1 * lowerTest 30 1 ∧
      |lowerTest 30 1| ≤ 1 / 2 + 450 ∧ |1 * lowerTest 30 (1 - 1)| ≤ 1350 + 1 / 2 := by
  have hs : (30 : ℝ) ≠ 0 := by norm_num
  have h2 := abs_lowerTestDeriv2_le (s := 30) (by norm_num) 1
  have hm := mul_lowerTest_le hs 1
  have ha := abs_lowerTest_le hs 1
  have hb := abs_mul_lowerTest_sub_one_le hs 1
  norm_num at h2 hm ha hb
  refine ⟨hasDerivAt_exp_neg_sq hs 1, hasDerivAt_lowerTest hs 1, hasDerivAt_lowerTestDeriv hs 1,
    by norm_num; linarith, abs_sub_le_of_hasDerivAt (hasDerivAt_lowerTest hs)
      abs_lowerTestDeriv_le_one 1, abs_lowerTest_sub_le hs 1, by norm_num; linarith,
    mul_lowerTest_nonneg 1, by linarith, by norm_num at hb ⊢; linarith⟩

/-! ### The general identities on the three trials -/

theorem threeTrials_unit (i : Fin 3) :
    0 ≤ (fun i => (threeTrials i : ℝ)) i ∧ (fun i => (threeTrials i : ℝ)) i ≤ 1 :=
  (threeTrials i).2

theorem sum_threeTrials :
    ∑ i, (fun i => (threeTrials i : ℝ)) i = Fintype.card (Fin 3) * (1 / 3) := by
  simp only [Fin.sum_univ_three, threeTrials, Fintype.card_fin]
  norm_num

theorem trialPoly_threeTrials :
    trialPoly (fun i => (threeTrials i : ℝ)) univ = poissonBinomialPoly threeTrials := rfl

/-- **The moments and the spread of the three trials through the Stein identity**: the mean is
`3 (1/3) = 1`, the variance is `2/3 - 1/24 = 5/8`, `∑ᵢ (pᵢ - π) pᵢ = 1/24` and
`∑ᵢ (pᵢ - π) pᵢ² = 1/32 ≤ 2/24`. -/
theorem moments_threeTrials :
    ∑ k ∈ range 4, (poissonBinomialPoly threeTrials).coeff k * k = 1 ∧
      ∑ k ∈ range 4, (poissonBinomialPoly threeTrials).coeff k * (k - 3 * (1 / 3)) ^ 2 =
        5 / 8 ∧
      ∑ i, ((threeTrials i : ℝ) - 1 / 3) * threeTrials i = 1 / 24 ∧
      ∑ i, ((threeTrials i : ℝ) - 1 / 3) * (threeTrials i : ℝ) ^ 2 = 1 / 32 ∧
      (1 / 32 : ℝ) ≤ 2 * (1 / 24) := by
  have h1 := sum_coeff_mul_eq sum_threeTrials
  have h2 := sum_coeff_mul_sub_sq_eq sum_threeTrials
  have h3 := sum_sub_mul_eq_sum_sq sum_threeTrials
  have h4 := sum_sub_mul_sq_le threeTrials_unit (by norm_num) sum_threeTrials
  have hD : ∑ i, ((fun i => (threeTrials i : ℝ)) i - 1 / 3) ^ 2 = 1 / 24 := by
    have := sum_sq_threeTrials; rw [meanProb_threeTrials] at this; exact this
  have hc : ∑ i, ((fun i => (threeTrials i : ℝ)) i - 1 / 3) * (fun i => (threeTrials i : ℝ)) i ^ 2
      = 1 / 32 := by
    simp only [Fin.sum_univ_three, threeTrials]; norm_num
  simp only [Fintype.card_fin, trialPoly_threeTrials] at h1 h2
  rw [hD] at h2 h3 h4
  rw [hc] at h4
  push_cast at h1 h2
  refine ⟨by linarith, by rw [h2]; norm_num, h3, hc, h4⟩

/-- **The expansion (20) and the curvature weights on the three trials**: the weights
`∑ᵢ (pᵢ - π) pᵢ² P₋ᵢ(j)` are nonnegative and sum to `1/32`; Chebyshev's sum inequality gives
`∑ᵢ (pᵢ - π) pᵢ ≥ 0`; for `i ≠ k` the difference `pᵢ² P₋ᵢ(j) - pₖ² P₋ₖ(j)` is a nonnegative
multiple of `pᵢ - pₖ`; and with `Δ(j) = j` the expansion reads
`∑ⱼ σ(j) j = (1/24) · 1 - ∑ⱼ σ̃(j)`. -/
theorem curvWeight_threeTrials (j : ℕ) :
    0 ≤ curvWeight (fun i => (threeTrials i : ℝ)) (1 / 3) j ∧
      ∑ j ∈ range 4, curvWeight (fun i => (threeTrials i : ℝ)) (1 / 3) j = 1 / 32 ∧
      0 ≤ ∑ i, ((threeTrials i : ℝ) - 1 / 3) * threeTrials i ∧
      (∃ w, 0 ≤ w ∧ (threeTrials 0 : ℝ) ^ 2 *
          (trialPoly (fun i => (threeTrials i : ℝ)) (univ.erase 0)).coeff j -
        (threeTrials 1 : ℝ) ^ 2 * (trialPoly (fun i => (threeTrials i : ℝ)) (univ.erase 1)).coeff j
          = ((threeTrials 0 : ℝ) - threeTrials 1) * w) ∧
      ∑ j ∈ range 4, steinWeight (fun i => (threeTrials i : ℝ)) (1 / 3) j * j =
        1 / 24 * 1 - ∑ j ∈ range 4, curvWeight (fun i => (threeTrials i : ℝ)) (1 / 3) j := by
  have hc := sum_curvWeight (fun i => (threeTrials i : ℝ)) (1 / 3)
  have hc' : ∑ i, ((fun i => (threeTrials i : ℝ)) i - 1 / 3) * (fun i => (threeTrials i : ℝ)) i ^ 2
      = 1 / 32 := by
    simp only [Fin.sum_univ_three, threeTrials]; norm_num
  have hD : ∑ i, ((fun i => (threeTrials i : ℝ)) i - 1 / 3) ^ 2 = 1 / 24 := by
    have := sum_sq_threeTrials; rw [meanProb_threeTrials] at this; exact this
  have hm := (moments_threeTrials).1
  have he := sum_steinWeight_mul_eq sum_threeTrials (fun j => (j : ℝ))
  simp only [Fintype.card_fin, trialPoly_threeTrials, hD, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_left, mul_one] at he hc
  rw [hc'] at hc
  refine ⟨curvWeight_nonneg threeTrials_unit sum_threeTrials j, hc,
    sum_sub_mul_nonneg_of_monovary sum_threeTrials (u := fun i => (threeTrials i : ℝ))
      (fun i k => mul_self_nonneg _),
    sq_mul_coeff_erase_sub threeTrials_unit (by decide) j, ?_⟩
  rw [he, hm]

/-- **The Stein operator on the test function for the three trials at `s = 30`**: the operator is
bounded by `2/3 + 1350 + 1/2` at `y = 0`, and its mean is at least
`(1/24)(1 - 3/900 - 20/30)`. -/
theorem stein_lowerTest_threeTrials :
    |1 / 3 * (3 - 0) * lowerTest 30 (0 - 3 * (1 / 3)) -
        (1 - 1 / 3) * 0 * lowerTest 30 (0 - 3 * (1 / 3) - 1)| ≤ 2 / 3 + 1350 + 1 / 2 ∧
      1 / 24 * (1 - 3 / 900 - 20 / 30) ≤
        ∑ k ∈ range 4, (poissonBinomialPoly threeTrials).coeff k *
          (1 / 3 * (3 - k) * lowerTest 30 (k - 3 * (1 / 3)) -
            (1 - 1 / 3) * k * lowerTest 30 (k - 3 * (1 / 3) - 1)) := by
  have h1 := abs_stein_lowerTest_le (s := 30) (by norm_num) (π := 1 / 3) (N := 3) (by norm_num)
    (by norm_num) (by norm_num) 0
  have h2 := sum_coeff_mul_stein_lowerTest_ge threeTrials_unit sum_threeTrials (by norm_num)
    (s := 30) (by norm_num)
  have hD : ∑ i, ((fun i => (threeTrials i : ℝ)) i - 1 / 3) ^ 2 = 1 / 24 := by
    have := sum_sq_threeTrials; rw [meanProb_threeTrials] at this; exact this
  simp only [Fintype.card_fin, trialPoly_threeTrials, hD] at h2
  push_cast at h2
  refine ⟨by norm_num at h1 ⊢; linarith, ?_⟩
  refine le_trans (le_of_eq ?_) h2
  norm_num

/-- **The remaining bounds for the three trials**: the spread `1/24` is at most
`5404 (2/3 + 1)(7/144)` and at most `(3 · 1/3)² = 1`, it equals `(2/3)(1/16)`, and the total
variation `7/144` is at most `2 (1/16) = 1/8`. -/
theorem bounds_threeTrials :
    ∑ i, ((threeTrials i : ℝ) - meanProb threeTrials) ^ 2 ≤
        5404 * ((3 : ℕ) * (1 / 3 : ℝ) * (1 - 1 / 3) + 1) *
          tvDist (poissonBinomial threeTrials) Bin(3, meanProb threeTrials) ∧
      (1 / 24 : ℝ) ≤ 5404 * (2 / 3 + 1) * (7 / 144) ∧ (0 : ℝ) < (3 : ℕ) ∧
      ∑ i, ((threeTrials i : ℝ) - meanProb threeTrials) ^ 2 = (3 : ℕ) * (1 / 3 : ℝ) * (1 - 1 / 3) *
        (1 / 16) ∧
      ∑ i, ((threeTrials i : ℝ) - meanProb threeTrials) ^ 2 ≤ ((3 : ℕ) * (1 / 3 : ℝ)) ^ 2 ∧
      tvDist (poissonBinomial threeTrials) Bin(3, meanProb threeTrials) ≤ 2 * (1 / 16) := by
  have h0 : 0 < (meanProb threeTrials : ℝ) := by rw [meanProb_threeTrials]; norm_num
  have h1 : (meanProb threeTrials : ℝ) < 1 := by rw [meanProb_threeTrials]; norm_num
  have ha := sum_sq_le_mul_tvDist_lower threeTrials
  have hb := sum_sq_eq_mul_one_sub_variance_div threeTrials h0 h1
  have hc := sum_sq_le_sq_mul threeTrials
  have hd := tvDist_le_two_mul_one_sub_variance_div threeTrials h0 h1
  have hr := variance_div_threeTrials
  push_cast at hb hd hr
  rw [meanProb_threeTrials] at ha hc
  rw [hr, meanProb_threeTrials] at hb
  rw [hr] at hd
  rw [meanProb_threeTrials]
  refine ⟨ha, by norm_num, pos_of_meanProb_pos threeTrials h0, by rw [hb]; push_cast; ring, hc,
    hd⟩

/-- **The lower bound for three trials**: `(1/21616) min(1, 3/2) (1/24) ≤ 7/288`, the supremum
distance. -/
theorem lower_bound_threeTrials :
    1 / 21616 * min 1 (1 / ((3 : ℕ) * (meanProb threeTrials : ℝ) *
        (1 - meanProb threeTrials))) * ∑ i, ((threeTrials i : ℝ) - meanProb threeTrials) ^ 2 ≤
      tvDist (poissonBinomial threeTrials) Bin(3, meanProb threeTrials) / 2 ∧
    1 / 21616 * min 1 (1 / ((3 : ℕ) * (meanProb threeTrials : ℝ) *
        (1 - meanProb threeTrials))) * ∑ i, ((threeTrials i : ℝ) - meanProb threeTrials) ^ 2 =
      1 / (21616 * 24) ∧
    tvDist (poissonBinomial threeTrials) Bin(3, meanProb threeTrials) / 2 = 7 / 288 := by
  have h0 : 0 < (meanProb threeTrials : ℝ) := by rw [meanProb_threeTrials]; norm_num
  have h1 : (meanProb threeTrials : ℝ) < 1 := by rw [meanProb_threeTrials]; norm_num
  refine ⟨mul_min_le_half_tvDist threeTrials h0 h1, ?_, ?_⟩
  · rw [sum_sq_threeTrials, meanProb_threeTrials]; norm_num
  · rw [tvDist_threeTrials]; norm_num

/-- **Corollary 1 for three trials**: `(1/43232)(64/81)(1/16) ≤ 7/288 ≤ (3/4)(64/81)(1/16) =
1/27`. -/
theorem corollary_one_threeTrials :
    1 / 43232 * (64 / 81) * (1 / 16) ≤
        tvDist (poissonBinomial threeTrials) Bin(3, meanProb threeTrials) / 2 ∧
      tvDist (poissonBinomial threeTrials) Bin(3, meanProb threeTrials) / 2 ≤
        3 / 4 * (64 / 81) * (1 / 16) ∧
      (3 / 4 * (64 / 81) * (1 / 16) : ℝ) = 1 / 27 := by
  have h0 : 0 < (meanProb threeTrials : ℝ) := by rw [meanProb_threeTrials]; norm_num
  have h1 : (meanProb threeTrials : ℝ) < 1 := by rw [meanProb_threeTrials]; norm_num
  obtain ⟨hl, hu⟩ := mul_le_half_tvDist_and_half_tvDist_le threeTrials h0 h1
  have hr := variance_div_threeTrials
  have hc : (1 - (meanProb threeTrials : ℝ) ^ (3 + 1) - (1 - meanProb threeTrials) ^ (3 + 1)) =
      64 / 81 := by rw [meanProb_threeTrials]; norm_num
  push_cast at hl hu hr
  rw [hc, hr] at hl hu
  refine ⟨hl, ?_, by norm_num⟩
  norm_num at hu ⊢
  linarith

/-- **The defect is controlled by the factor for three trials**: `1/16 ≤ 4 (64/81)`, and
`(1/16)² ≤ 345856 (7/144)`; also `(3/2)/(1 + 3/2) ≤ 64/81` at `t = 1/3`. -/
theorem one_sub_variance_div_threeTrials :
    (1 / 16 : ℝ) ≤ 4 * (1 - (1 / 3) ^ (3 + 1) - (1 - 1 / 3) ^ (3 + 1)) ∧
      (1 / 16 : ℝ) ^ 2 ≤ 345856 * (7 / 144) ∧
      (3 : ℕ) * (1 / 3 : ℝ) / (1 + (3 : ℕ) * (1 / 3)) ≤
        1 - (1 / 3) ^ (3 + 1) - (1 - 1 / 3) ^ (3 + 1) := by
  have h0 : 0 < (meanProb threeTrials : ℝ) := by rw [meanProb_threeTrials]; norm_num
  have h1 : (meanProb threeTrials : ℝ) < 1 := by rw [meanProb_threeTrials]; norm_num
  have ha := one_sub_variance_div_le threeTrials h0 h1
  have hb := sq_one_sub_variance_div_le_mul_tvDist threeTrials h0 h1
  have hr := variance_div_threeTrials
  push_cast at ha hb hr
  rw [hr, meanProb_threeTrials] at ha
  rw [hr, tvDist_threeTrials] at hb
  exact ⟨ha, hb, div_one_add_le_one_sub_pow_sub_pow (by norm_num) (by norm_num) 3⟩

/-- **Corollary 2 for a constant sequence**: repeating the three trials, the total variation is
`7/144` at every index, so the variance ratio `15/16` does not tend to `1`. -/
theorem not_tendsto_variance_ratio_threeTrials :
    ¬ Tendsto (fun _ : ℕ => variance (fun k : ℕ => (k : ℝ)) (poissonBinomial threeTrials) /
        ((3 : ℕ) * meanProb threeTrials * (1 - meanProb threeTrials))) atTop (𝓝 1) := by
  have h0 : 0 < (meanProb threeTrials : ℝ) := by rw [meanProb_threeTrials]; norm_num
  have h1 : (meanProb threeTrials : ℝ) < 1 := by rw [meanProb_threeTrials]; norm_num
  rw [← tendsto_tvDist_zero_iff (N := fun _ => 3) (fun _ => threeTrials) (fun _ => h0)
    (fun _ => h1)]
  simp only [tvDist_threeTrials, tendsto_const_nhds_iff]
  norm_num

/-! ### Two trials -/

/-- **Remark 2 for `(3/4, 1/4)`**: the closed form `(3/4 - 1/4)² = 1/4` is the total variation,
and it equals the bound with constant `ehmConst 2 (1/2) = 1`. -/
theorem tvDist_two_eq_twoTrials :
    tvDist (poissonBinomial twoTrials) Bin(2, meanProb twoTrials) = (3 / 4 - 1 / 4) ^ 2 ∧
      tvDist (poissonBinomial twoTrials) Bin(2, meanProb twoTrials) =
        2 * ehmConst 2 (meanProb twoTrials) *
          ∑ i, ((twoTrials i : ℝ) - meanProb twoTrials) ^ 2 ∧
      ehmConst 2 (1 / 2) = 1 := by
  have h0 : 0 < (meanProb twoTrials : ℝ) := by rw [meanProb_twoTrials]; norm_num
  have h1 : (meanProb twoTrials : ℝ) < 1 := by rw [meanProb_twoTrials]; norm_num
  refine ⟨?_, tvDist_two_eq_bound twoTrials h0 h1, ehmConst_two (by norm_num) (by norm_num)⟩
  rw [tvDist_two_eq]
  simp [twoTrials]

end PoissonBinomial

end CausalInference
