/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialLower
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Estimates for the Gaussian Stein test

The second derivative and second difference of the Gaussian test are bounded by `2/s`.
The signed bounds for its binomial Stein operator give an absolute bound at scale
`s = 7 √(max 1 x)`, where `x` is the binomial variance.

## Main results

* `abs_lowerTestDeriv2_le_two_div`, `abs_lowerTest_second_diff_le_two_div`.
* `stein_lowerTest_signed_bounds`, `ehm_scale_estimates`.

## References

* W. Ehm, *Binomial approximation to the Poisson binomial distribution*, Statistics and
  Probability Letters 11 (1991), 7 to 16.
-/

@[expose] public section

open Real

namespace CausalInference.PoissonBinomial

private theorem abs_gaussian_cubic_le_exp (y : ℝ) :
    |y * (2 * y ^ 2 - 3)| ≤ exp (y ^ 2) := by
  suffices h : |y| * |2 * |y| ^ 2 - 3| ≤ exp (|y| ^ 2) by
    simpa only [sq_abs, abs_mul] using h
  generalize hy : |y| = a
  have ha : 0 ≤ a := hy ▸ abs_nonneg y
  have he := sum_le_exp_of_nonneg (sq_nonneg a) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  rw [← abs_of_nonneg ha, ← abs_mul]
  rw [abs_le, abs_of_nonneg ha]
  constructor
  · have hq := quadratic_le_exp_of_nonneg (sq_nonneg a)
    have h₁ : 0 ≤ (a - 1 / 2) ^ 2 * (a ^ 2 + a + 3 / 4) / 2 := by positivity
    have h₂ : 0 ≤ (a - 1 / 2) ^ 2 * (2 * a) := by positivity
    nlinarith [sq_nonneg (a - 1 / 2 - 1 / 24)]
  · by_cases h : 0 ≤ 2 * a ^ 2 - 3
    · have h₁ : a ≤ (1 + a ^ 2) / 2 := by nlinarith [sq_nonneg (a - 1)]
      have h₂ := mul_le_mul_of_nonneg_right h₁ h
      have h₃ : 0 ≤ a ^ 2 * (a ^ 2 - 3 / 2) ^ 2 := by positivity
      nlinarith
    · exact (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge h)).trans (exp_pos _).le

/-- The Gaussian test has second derivative bounded in absolute value by `2/s`. -/
theorem abs_lowerTestDeriv2_le_two_div {s : ℝ} (hs : 0 < s) (t : ℝ) :
    |lowerTestDeriv2 s t| ≤ 2 / s := by
  set y := t / s with hy
  have ht : t / s ^ 2 = y / s := by rw [hy]; field_simp
  unfold lowerTestDeriv2
  rw [← hy, ht, show exp (-y ^ 2) * (y / s) * (4 * y ^ 2 - 6) =
    (2 * (exp (-y ^ 2) * (y * (2 * y ^ 2 - 3)))) / s by ring,
    abs_div, abs_of_pos hs, abs_mul, abs_mul, abs_of_pos (exp_pos _),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply div_le_div_of_nonneg_right _ hs.le
  have h := mul_le_mul_of_nonneg_left (abs_gaussian_cubic_le_exp y) (exp_pos (-y ^ 2)).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  linarith

/-- The Gaussian test has unit second difference bounded by `2/s`. -/
theorem abs_lowerTest_second_diff_le_two_div {s : ℝ} (hs : 0 < s) (z : ℝ) :
    |(lowerTest s (z + 1) - lowerTest s z) - (lowerTest s z - lowerTest s (z - 1))| ≤ 2 / s := by
  have hd (t : ℝ) : HasDerivAt (fun t => lowerTest s (t + 1) - lowerTest s t)
      (lowerTestDeriv s (t + 1) - lowerTestDeriv s t) t := by
    have h := (hasDerivAt_lowerTest hs.ne' (t + 1)).comp t ((hasDerivAt_id t).add_const 1)
    simp only [mul_one] at h
    exact h.sub (hasDerivAt_lowerTest hs.ne' t)
  have h := abs_sub_le_of_hasDerivAt hd
    (abs_sub_le_of_hasDerivAt (hasDerivAt_lowerTestDeriv hs.ne')
      (abs_lowerTestDeriv2_le_two_div hs)) (z - 1)
  simpa only [sub_add_cancel] using h

private theorem lowerTestDeriv_ge (s t : ℝ) :
    -(2 * exp (-(3 / 2))) ≤ lowerTestDeriv s t := by
  set w := (t / s) ^ 2
  have h := mul_exp_neg_le_exp_neg_one (w - 1 / 2)
  have h' := mul_le_mul_of_nonneg_right h (exp_pos (-(1 / 2))).le
  have he : exp (-(w - 1 / 2)) * exp (-(1 / 2)) = exp (-w) := by
    rw [← exp_add]; congr 1; ring
  rw [mul_assoc, he, ← exp_add, show (-1 : ℝ) + -(1 / 2) = -(3 / 2) by norm_num] at h'
  change _ ≤ exp (-w) * (1 - 2 * w)
  nlinarith

private theorem lowerTest_sub_ge {s : ℝ} (hs : 0 < s) (z : ℝ) :
    -(2 * exp (-(3 / 2))) ≤ lowerTest s z - lowerTest s (z - 1) := by
  have h := mul_sub_le_image_sub_of_le_deriv
    (fun t => (hasDerivAt_lowerTest hs.ne' t).differentiableAt)
    (C := -(2 * exp (-(3 / 2)))) (fun t => by
      rw [(hasDerivAt_lowerTest hs.ne' t).deriv]
      exact lowerTestDeriv_ge s t) (show z - 1 ≤ z by linarith)
  simpa only [sub_sub_cancel, mul_one] using h

private theorem mul_lowerTest_le_exp {s : ℝ} (hs : 0 < s) (z : ℝ) :
    z * lowerTest s z ≤ s ^ 2 * exp (-1) := by
  have e : z * lowerTest s z = s ^ 2 * ((z / s) ^ 2 * exp (-(z / s) ^ 2)) := by
    unfold lowerTest
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (mul_exp_neg_le_exp_neg_one _) (sq_nonneg _)

private theorem abs_lowerTest_le_exp {s : ℝ} (hs : 0 < s) (z : ℝ) :
    |lowerTest s z| ≤ s * sqrt (exp (-1) / 2) := by
  set w := (z / s) ^ 2
  have hz : z ^ 2 = s ^ 2 * w := by simp only [w]; field_simp
  have h := mul_le_mul_of_nonneg_left (mul_exp_neg_le_exp_neg_one (2 * w))
    (show 0 ≤ s ^ 2 / 2 by positivity)
  have e : |lowerTest s z| ^ 2 = s ^ 2 / 2 * (2 * w * exp (-(2 * w))) := by
    rw [sq_abs, lowerTest, mul_pow, hz, ← exp_nat_mul]
    change s ^ 2 * w * exp ((2 : ℕ) * -w) = _
    push_cast
    rw [show (2 : ℝ) * -w = -(2 * w) by ring]
    ring
  have hroot : 0 ≤ sqrt (exp (-1) / 2) := sqrt_nonneg _
  have hr : (s * sqrt (exp (-1) / 2)) ^ 2 = s ^ 2 / 2 * exp (-1) := by
    rw [mul_pow, sq_sqrt (by positivity)]; ring
  have hsq : |lowerTest s z| ^ 2 ≤ (s * sqrt (exp (-1) / 2)) ^ 2 := by
    rwa [e, hr]
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hs.le hroot) hsq

/-- The binomial Stein operator applied to the centered Gaussian test. -/
noncomputable def ehmLowerStein (s N θ y : ℝ) : ℝ :=
  θ * (N - y) * lowerTest s (y - N * θ) - (1 - θ) * y * lowerTest s (y - N * θ - 1)

/-- Ehm's signed bounds on the Stein test, with (x = Nθ(1-θ)). -/
theorem stein_lowerTest_signed_bounds {s N θ : ℝ} (hs : 0 < s) (hN : 0 ≤ N)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (y : ℝ) :
    let x := N * θ * (1 - θ);
    -(2 * exp (-(3 / 2)) * x + s ^ 2 * exp (-1) + s * sqrt (exp (-1) / 2)) ≤
        ehmLowerStein s N θ y ∧ ehmLowerStein s N θ y ≤ x + 1 / 4 := by
  intro x
  set z := y - N * θ
  have hq : 0 ≤ 1 - θ := sub_nonneg.mpr h1
  have hx : 0 ≤ x := mul_nonneg (mul_nonneg hN h0) hq
  have e : ehmLowerStein s N θ y =
      x * (lowerTest s z - lowerTest s (z - 1)) - θ * (z * lowerTest s z) -
        (1 - θ) * (z * lowerTest s (z - 1)) := by
    simp only [ehmLowerStein, x, z]; ring
  rw [e]
  constructor
  · have hd := mul_le_mul_of_nonneg_left (lowerTest_sub_ge hs z) hx
    have hb := mul_le_mul_of_nonneg_left (mul_lowerTest_le_exp hs z) h0
    have hc : z * lowerTest s (z - 1) ≤ s ^ 2 * exp (-1) + s * sqrt (exp (-1) / 2) := by
      have he : z * lowerTest s (z - 1) =
          (z - 1) * lowerTest s (z - 1) + lowerTest s (z - 1) := by ring
      rw [he]
      exact add_le_add (mul_lowerTest_le_exp hs _)
        ((le_abs_self _).trans (abs_lowerTest_le_exp hs _))
    have hc' := mul_le_mul_of_nonneg_left hc hq
    have hf := mul_nonneg h0 (show 0 ≤ s * sqrt (exp (-1) / 2) by positivity)
    linarith
  · have hd := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_lowerTest_sub_le hs.ne' z)) hx
    have hb := mul_nonneg h0 (mul_lowerTest_nonneg (s := s) z)
    have hc : -(z * lowerTest s (z - 1)) ≤ 1 / 4 := by
      have he : -(z * lowerTest s (z - 1)) =
          z * (1 - z) * exp (-((z - 1) / s) ^ 2) := by unfold lowerTest; ring
      rw [he]
      rcases le_total 0 (z * (1 - z)) with h | h
      · have h' : exp (-((z - 1) / s) ^ 2) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
        nlinarith [mul_le_mul_of_nonneg_left h' h, sq_nonneg (z - 1 / 2)]
      · exact (mul_nonpos_of_nonpos_of_nonneg h (exp_pos _).le).trans (by norm_num)
    have hc' := mul_le_mul_of_nonneg_left hc hq
    linarith

private theorem exp_neg_one_le : exp (-1) ≤ 46 / 125 := by
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  nlinarith [exp_one_gt_d9]

private theorem two_exp_neg_three_halves_le : 2 * exp (-(3 / 2)) ≤ 9 / 20 := by
  have he := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  rw [exp_neg]
  have h : 2 / exp (3 / 2) ≤ 9 / 20 :=
    (div_le_iff₀ (exp_pos _)).2 (by linarith)
  simpa only [div_eq_mul_inv] using h

private theorem sqrt_exp_neg_one_half_le : sqrt (exp (-1) / 2) ≤ 43 / 100 :=
  (sqrt_le_iff).2 ⟨by norm_num, by linarith [exp_neg_one_le]⟩

/-- At Ehm's scale the mean increment less the curvature loss is at least `17/49`.
The Stein operator belongs to the interval from `-(43/2) max(1,x)` to `(5/4) max(1,x)`. -/
theorem ehm_scale_estimates {N θ : ℝ} (hN : 0 ≤ N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    let x := N * θ * (1 - θ);
    let m := max 1 x
    let s := 7 * sqrt m
    0 < s ∧ 17 / 49 ≤ 1 - (3 * x + 1) / s ^ 2 - 4 / s ∧
      ∀ y, -(43 / 2) * m ≤ ehmLowerStein s N θ y ∧ ehmLowerStein s N θ y ≤ 5 / 4 * m := by
  intro x m s
  have hx : 0 ≤ x := mul_nonneg (mul_nonneg hN h0) (sub_nonneg.mpr h1)
  have hm : 1 ≤ m := le_max_left _ _
  have hxm : x ≤ m := le_max_right _ _
  have hs7 : 7 ≤ s := by
    have h : (1 : ℝ) ≤ sqrt m := by
      simpa only [sqrt_one] using sqrt_le_sqrt hm
    change 7 ≤ 7 * sqrt m
    linarith
  have hs : 0 < s := by linarith
  have hsq : s ^ 2 = 49 * m := by
    change (7 * sqrt m) ^ 2 = _
    rw [mul_pow, sq_sqrt (by linarith)]; norm_num
  have hsle : s ≤ 7 * m := by
    have hroot := sqrt_nonneg m
    have hsq' := sq_sqrt (show 0 ≤ m by linarith)
    have hprod := mul_nonneg (show 0 ≤ m by linarith) (show 0 ≤ m - 1 by linarith)
    have h : sqrt m ≤ m := by
      apply le_of_pow_le_pow_left₀ two_ne_zero (show 0 ≤ m by linarith)
      nlinarith
    change 7 * sqrt m ≤ 7 * m
    linarith
  refine ⟨hs, ?_, fun y => ?_⟩
  · have ha : (3 * x + 1) / s ^ 2 ≤ 4 / 49 := by
      rw [hsq, div_le_iff₀ (by linarith : 0 < 49 * m)]
      linarith
    have hb : 4 / s ≤ 4 / 7 := (div_le_div_iff_of_pos_left (by norm_num) hs (by norm_num)).2 hs7
    linarith
  · obtain ⟨hl, hu⟩ := stein_lowerTest_signed_bounds hs hN h0 h1 y
    have ha := mul_le_mul_of_nonneg_right two_exp_neg_three_halves_le hx
    have hb := mul_le_mul_of_nonneg_left exp_neg_one_le (sq_nonneg s)
    have hc := mul_le_mul_of_nonneg_left sqrt_exp_neg_one_half_le hs.le
    rw [hsq] at hb hl
    change -(2 * exp (-(3 / 2)) * x + 49 * m * exp (-1) + s * sqrt (exp (-1) / 2)) ≤
      ehmLowerStein s N θ y at hl
    change ehmLowerStein s N θ y ≤ x + 1 / 4 at hu
    exact ⟨by linarith, by linarith⟩

end CausalInference.PoissonBinomial
