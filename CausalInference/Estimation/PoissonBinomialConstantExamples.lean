/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialConstant
public import CausalInference.Estimation.PoissonBinomialLowerExamples
public import CausalInference.Estimation.PoissonBinomialHypergeometricExamples

/-!
# Examples of the Gaussian Stein lower bounds

The three-trial Poisson binomial example and four draws from an urn with four balls of each color
give explicit instances of the lower bounds.

## Main results

* `ehm_gaussian_test_example`: the estimates at scale `7`.
* `ehm_three_trials_lower`, `ehm_three_trials_variance`: the three-trial bounds.
* `ehm_four_draws_lower`: the lower bound for four draws.

## References

* W. Ehm, *Binomial approximation to the Poisson binomial distribution*, Statistics and
  Probability Letters 11 (1991), 7 to 16.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace CausalInference.PoissonBinomial

open NetworkMetaRegression

/-- The second derivative and difference have bound `2/7` at scale `7`. For four trials with
mean success probability `1/2`, the scale is `7` and the increment bound is `17/49`. -/
theorem ehm_gaussian_test_example :
    |lowerTestDeriv2 7 1| ≤ 2 / 7 ∧
    |(lowerTest 7 (1 + 1) - lowerTest 7 1) - (lowerTest 7 1 - lowerTest 7 (1 - 1))| ≤ 2 / 7 ∧
    -(2 * Real.exp (-(3 / 2)) + 49 * Real.exp (-1) + 7 * Real.sqrt (Real.exp (-1) / 2)) ≤
        ehmLowerStein 7 4 (1 / 2) 2 ∧
    ehmLowerStein 7 4 (1 / 2) 2 ≤ 5 / 4 ∧
    17 / 49 ≤ (1 : ℝ) - 4 / 49 - 4 / 7 ∧
    -(43 / 2) ≤ ehmLowerStein 7 4 (1 / 2) 2 := by
  have hb := stein_lowerTest_signed_bounds (s := 7) (N := 4) (θ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2
  have hs := ehm_scale_estimates (N := 4) (θ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Real.sqrt_one] at hb hs
  exact ⟨abs_lowerTestDeriv2_le_two_div (by norm_num) 1,
    abs_lowerTest_second_diff_le_two_div (s := 7) (by norm_num) 1,
    by rw [Real.sqrt_div (Real.exp_pos _).le]; linarith [hb.1], by linarith [hb.2], by norm_num,
    by linarith [(hs 2).1]⟩

/-- The spread is `1/24` and the distance is `7/288`. Both lower bounds apply. -/
theorem ehm_three_trials_lower :
    (1 / (124 * 24) : ℝ) ≤ 7 / 288 ∧ (1 / (70 * 24) : ℝ) ≤ 7 / 288 := by
  have h0 : 0 < (meanProb threeTrials : ℝ) := by rw [meanProb_threeTrials]; norm_num
  have h1 : (meanProb threeTrials : ℝ) < 1 := by rw [meanProb_threeTrials]; norm_num
  have ha := mul_min_le_half_tvDist_ehm threeTrials h0 h1
  have hb := mul_min_le_half_tvDist_centered threeTrials h0 h1
  rw [sum_sq_threeTrials, meanProb_threeTrials, tvDist_threeTrials] at ha hb
  exact ⟨by convert ha using 1 <;> norm_num, by convert hb using 1 <;> norm_num⟩

/-- The variance form gives a lower bound based on defect `1/16` and upper bound `1/27`. -/
theorem ehm_three_trials_variance :
    (1 / 124 * (64 / 81) * (1 / 16) : ℝ) ≤ 7 / 288 ∧ (7 / 288 : ℝ) ≤ 1 / 27 := by
  have h0 : 0 < (meanProb threeTrials : ℝ) := by rw [meanProb_threeTrials]; norm_num
  have h1 : (meanProb threeTrials : ℝ) < 1 := by rw [meanProb_threeTrials]; norm_num
  obtain ⟨hl, hu⟩ := mul_le_half_tvDist_and_half_tvDist_le_ehm threeTrials h0 h1
  rw [tvDist_threeTrials, variance_threeTrials, meanProb_threeTrials] at hl hu
  exact ⟨by convert hl using 1 <;> norm_num, by convert hu using 1 <;> norm_num⟩

/-- Four draws from four balls of each color give a distance of `39/280` and a lower bound of
`(1/124)(3/7)`. -/
theorem ehm_four_draws_lower :
    1 / 124 * (3 / 7 : ℝ) ≤ tvDist (hypergeometric 4 4 4) Bin(4, halfPoint) / 2 ∧
    tvDist (hypergeometric 4 4 4) Bin(4, halfPoint) / 2 = 39 / 280 := by
  have h := le_half_tvDist_hypergeometric_ehm (n₁ := 4) (n₂ := 4) (r := 4)
    le_rfl le_rfl (by norm_num) halfPoint (by norm_num [halfPoint]) (by norm_num [halfPoint])
  refine ⟨by norm_num at h ⊢; exact h, ?_⟩
  obtain ⟨q, hP, hq⟩ := exists_poissonBinomial_eq_hypergeometric
    (n₁ := 4) (n₂ := 4) (r := 4) le_rfl le_rfl
  rw [← hP, tvDist_poissonBinomial_binomial_eq]
  simp only [poissonBinomial_real_eq_coeff, show trialPoly (fun i => (q i : ℝ)) univ =
    poissonBinomialPoly q from rfl, hq, binomial_real_eq_binomialMass, sum_range_succ,
    sum_range_zero]
  norm_num [halfPoint, hyperMass, binomialMass, Nat.choose, abs_of_pos, abs_of_neg]

end CausalInference.PoissonBinomial
