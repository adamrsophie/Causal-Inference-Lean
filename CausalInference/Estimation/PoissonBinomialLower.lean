/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialEhmBound
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The test function of the lower bound

For `s > 0` let `g(t) = t exp(-(t/s)²)`, the test function `z exp(-z²/v)` with `v = s²`. Every
estimate on `g` needed for the lower bound of the binomial approximation is proved here:

* `|g'| ≤ 1` and `|g''| ≤ 10/s`, through `1 + w ≤ exp w` and `1 + w + w²/2 ≤ exp w`;
* hence `|g(z) - g(z - 1)| ≤ 1` and `|g(z + 1) - 2 g(z) + g(z - 1)| ≤ 10/s`, by the mean value
  inequality;
* `g(z + 1) - g(z) ≥ 1 - (3z² + 3z + 1)/s²`, from `1 - g'(t) ≤ 3t²/s²`;
* `z² exp(-(z/s)²) ≤ s²` and `|z g(z - 1)| ≤ (3/2) s² + 1/2`.

## Main definitions

* `lowerTest s t`, `lowerTestDeriv s t`, `lowerTestDeriv2 s t`.

## Main results

* `hasDerivAt_lowerTest`, `hasDerivAt_lowerTestDeriv`.
* `abs_lowerTestDeriv_le_one`, `abs_lowerTestDeriv2_le`.
* `abs_sub_le_of_hasDerivAt`: a function with derivative bounded by `L` moves by at most `L`
  over a step of length one.
* `abs_lowerTest_sub_le`, `abs_lowerTest_second_diff_le`, `lowerTest_succ_sub_ge`,
  `mul_lowerTest_le`, `abs_mul_lowerTest_sub_one_le`.

## References

* W. Ehm, *Binomial approximation to the Poisson binomial distribution*, Statistics &
  Probability Letters 11 (1991), 7-16.
-/

@[expose] public section

open Real

namespace CausalInference

namespace PoissonBinomial

/-- The test function `g(t) = t exp(-(t/s)²)` of the lower bound. -/
noncomputable def lowerTest (s t : ℝ) : ℝ := t * exp (-(t / s) ^ 2)

/-- Its derivative `exp(-(t/s)²) (1 - 2 (t/s)²)`. -/
noncomputable def lowerTestDeriv (s t : ℝ) : ℝ := exp (-(t / s) ^ 2) * (1 - 2 * (t / s) ^ 2)

/-- Its second derivative `exp(-(t/s)²) (t/s²) (4 (t/s)² - 6)`. -/
noncomputable def lowerTestDeriv2 (s t : ℝ) : ℝ :=
  exp (-(t / s) ^ 2) * (t / s ^ 2) * (4 * (t / s) ^ 2 - 6)

variable {s : ℝ}

theorem hasDerivAt_exp_neg_sq (hs : s ≠ 0) (t : ℝ) :
    HasDerivAt (fun t => exp (-(t / s) ^ 2)) (exp (-(t / s) ^ 2) * (-(2 * t / s ^ 2))) t := by
  have h : HasDerivAt (fun t => -(t / s) ^ 2) (-(2 * t / s ^ 2)) t := by
    have h1 : HasDerivAt (fun t : ℝ => t / s) (1 / s) t := (hasDerivAt_id t).div_const s
    refine ((h1.pow 2).neg).congr_deriv ?_
    norm_num
    field_simp
  exact h.exp

theorem hasDerivAt_lowerTest (hs : s ≠ 0) (t : ℝ) :
    HasDerivAt (lowerTest s) (lowerTestDeriv s t) t := by
  refine ((hasDerivAt_id t).mul (hasDerivAt_exp_neg_sq hs t)).congr_deriv ?_
  unfold lowerTestDeriv
  simp only [id]
  field_simp
  ring

theorem hasDerivAt_lowerTestDeriv (hs : s ≠ 0) (t : ℝ) :
    HasDerivAt (lowerTestDeriv s) (lowerTestDeriv2 s t) t := by
  have h1 : HasDerivAt (fun t => 1 - 2 * (t / s) ^ 2) (-(4 * t / s ^ 2)) t := by
    have h : HasDerivAt (fun t : ℝ => t / s) (1 / s) t := (hasDerivAt_id t).div_const s
    refine (((h.pow 2).const_mul 2).const_sub 1).congr_deriv ?_
    norm_num
    field_simp
    ring
  refine ((hasDerivAt_exp_neg_sq hs t).mul h1).congr_deriv ?_
  unfold lowerTestDeriv2
  field_simp
  ring

/-- `|g'(t)| ≤ 1`: with `w = (t/s)²`, `|1 - 2w| ≤ exp w` by `1 + w + w²/2 ≤ exp w`. -/
theorem abs_lowerTestDeriv_le_one (t : ℝ) : |lowerTestDeriv s t| ≤ 1 := by
  set w := (t / s) ^ 2 with hw
  have hw0 : 0 ≤ w := sq_nonneg _
  have he := quadratic_le_exp_of_nonneg hw0
  have hpos := exp_pos (-w)
  have hinv : exp (-w) * exp w = 1 := by rw [← exp_add]; simp
  unfold lowerTestDeriv
  rw [← hw, abs_mul, abs_of_pos hpos]
  have hb : |1 - 2 * w| ≤ exp w := by
    rw [abs_le]; constructor <;> nlinarith
  calc exp (-w) * |1 - 2 * w| ≤ exp (-w) * exp w := mul_le_mul_of_nonneg_left hb hpos.le
    _ = 1 := hinv

/-- `|g''(t)| ≤ 10/s` for `s > 0`: with `y = t/s`, `|y (4y² - 6)| ≤ 10 exp(y²)`. -/
theorem abs_lowerTestDeriv2_le (hs : 0 < s) (t : ℝ) : |lowerTestDeriv2 s t| ≤ 10 / s := by
  set y := t / s with hy
  have ht : t / s ^ 2 = y / s := by rw [hy]; field_simp
  have hw0 : 0 ≤ y ^ 2 := sq_nonneg _
  have he := quadratic_le_exp_of_nonneg hw0
  have hpos := exp_pos (-y ^ 2)
  have hinv : exp (-y ^ 2) * exp (y ^ 2) = 1 := by rw [← exp_add]; simp
  have hb : |y * (4 * y ^ 2 - 6)| ≤ 10 * exp (y ^ 2) := by
    have hy1 : |y| ≤ (1 + y ^ 2) / 2 := by
      have := sq_abs y; nlinarith [sq_nonneg (|y| - 1), abs_nonneg y]
    have h4 : |4 * y ^ 2 - 6| ≤ 4 * y ^ 2 + 6 := by
      rw [abs_le]; constructor <;> nlinarith
    rw [abs_mul]
    calc |y| * |4 * y ^ 2 - 6| ≤ (1 + y ^ 2) / 2 * (4 * y ^ 2 + 6) :=
          mul_le_mul hy1 h4 (abs_nonneg _) (by positivity)
      _ ≤ 10 * exp (y ^ 2) := by nlinarith
  unfold lowerTestDeriv2
  rw [← hy, ht, show exp (-y ^ 2) * (y / s) * (4 * y ^ 2 - 6) =
    (exp (-y ^ 2) * (y * (4 * y ^ 2 - 6))) / s by ring, abs_div, abs_of_pos hs, abs_mul,
    abs_of_pos hpos]
  apply div_le_div_of_nonneg_right _ hs.le
  calc exp (-y ^ 2) * |y * (4 * y ^ 2 - 6)| ≤ exp (-y ^ 2) * (10 * exp (y ^ 2)) :=
        mul_le_mul_of_nonneg_left hb hpos.le
    _ = 10 := by rw [mul_left_comm, hinv, mul_one]

/-- **A step of length one**: if `f` has derivative `f'` everywhere with `|f'| ≤ L`, then
`|f(z + 1) - f(z)| ≤ L`. -/
theorem abs_sub_le_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) {L : ℝ}
    (hL : ∀ t, |f' t| ≤ L) (z : ℝ) : |f (z + 1) - f z| ≤ L := by
  have hd : Differentiable ℝ f := fun t => (hf t).differentiableAt
  have hderiv : ∀ t, deriv f t = f' t := fun t => (hf t).deriv
  have h1 := image_sub_le_mul_sub_of_deriv_le hd (C := L)
    (fun t => by rw [hderiv]; exact (le_abs_self _).trans (hL t)) (show z ≤ z + 1 by linarith)
  have h2 := mul_sub_le_image_sub_of_le_deriv hd (C := -L)
    (fun t => by rw [hderiv]; exact (neg_le_neg (hL t)).trans (neg_abs_le _))
    (show z ≤ z + 1 by linarith)
  rw [abs_le]
  constructor <;> nlinarith

/-- `|g(z) - g(z - 1)| ≤ 1`. -/
theorem abs_lowerTest_sub_le (hs : s ≠ 0) (z : ℝ) : |lowerTest s z - lowerTest s (z - 1)| ≤ 1 := by
  have h := abs_sub_le_of_hasDerivAt (hasDerivAt_lowerTest hs) abs_lowerTestDeriv_le_one (z - 1)
  rwa [sub_add_cancel] at h

/-- **The second difference**: `|g(z + 1) - 2 g(z) + g(z - 1)| ≤ 10/s`. -/
theorem abs_lowerTest_second_diff_le (hs : 0 < s) (z : ℝ) :
    |(lowerTest s (z + 1) - lowerTest s z) - (lowerTest s z - lowerTest s (z - 1))| ≤ 10 / s := by
  have hφ : ∀ t, HasDerivAt (fun t => lowerTest s (t + 1) - lowerTest s t)
      (lowerTestDeriv s (t + 1) - lowerTestDeriv s t) t := fun t => by
    have h1 := (hasDerivAt_lowerTest hs.ne' (t + 1)).comp t ((hasDerivAt_id t).add_const 1)
    simp only [mul_one] at h1
    exact h1.sub (hasDerivAt_lowerTest hs.ne' t)
  have hL : ∀ t, |lowerTestDeriv s (t + 1) - lowerTestDeriv s t| ≤ 10 / s := fun t => by
    have h := abs_sub_le_of_hasDerivAt (hasDerivAt_lowerTestDeriv hs.ne')
      (abs_lowerTestDeriv2_le hs) t
    exact h
  have h := abs_sub_le_of_hasDerivAt hφ hL (z - 1)
  simp only [sub_add_cancel] at h
  exact h

/-- **The increment from below**: `g(z + 1) - g(z) ≥ 1 - (3z² + 3z + 1)/s²`, because
`t ↦ g(t) - t + t³/s²` has derivative `g'(t) - 1 + 3(t/s)² ≥ 0`. -/
theorem lowerTest_succ_sub_ge (hs : s ≠ 0) (z : ℝ) :
    1 - (3 * z ^ 2 + 3 * z + 1) / s ^ 2 ≤ lowerTest s (z + 1) - lowerTest s z := by
  set H : ℝ → ℝ := fun t => lowerTest s t - t + t ^ 3 / s ^ 2
  have hH : ∀ t, HasDerivAt H (lowerTestDeriv s t - 1 + 3 * t ^ 2 / s ^ 2) t := fun t => by
    refine (((hasDerivAt_lowerTest hs t).sub (hasDerivAt_id t)).add
      ((hasDerivAt_pow 3 t).div_const (s ^ 2))).congr_deriv ?_
    norm_num
  have hpos : ∀ t, 0 ≤ lowerTestDeriv s t - 1 + 3 * t ^ 2 / s ^ 2 := fun t => by
    set w := (t / s) ^ 2 with hw
    have hw' : 3 * t ^ 2 / s ^ 2 = 3 * w := by rw [hw]; field_simp
    have hw0 : 0 ≤ w := sq_nonneg _
    have he := add_one_le_exp (-w)
    have he1 : exp (-w) ≤ 1 := exp_le_one_iff.2 (by linarith)
    rw [hw', lowerTestDeriv, ← hw]
    rcases le_total (1 - 2 * w) 0 with h | h
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_right he h]
  have hd : Differentiable ℝ H := fun t => (hH t).differentiableAt
  have hmono := mul_sub_le_image_sub_of_le_deriv hd (C := 0)
    (fun t => by rw [(hH t).deriv]; exact hpos t) (show z ≤ z + 1 by linarith)
  simp only [H, zero_mul] at hmono
  have e : (3 * z ^ 2 + 3 * z + 1) / s ^ 2 = (z + 1) ^ 3 / s ^ 2 - z ^ 3 / s ^ 2 := by
    rw [← sub_div]; ring_nf
  rw [e]
  linarith

/-- `z g(z) = z² exp(-(z/s)²) ≤ s²`, by `w ≤ exp w`. -/
theorem mul_lowerTest_le (hs : s ≠ 0) (z : ℝ) : z * lowerTest s z ≤ s ^ 2 := by
  set w := (z / s) ^ 2 with hw
  have hz : z ^ 2 = s ^ 2 * w := by rw [hw]; field_simp
  have he := add_one_le_exp w
  have hinv : exp (-w) * exp w = 1 := by rw [← exp_add]; simp
  have hpos := exp_pos (-w)
  have hs2 : 0 < s ^ 2 := by positivity
  unfold lowerTest
  rw [← hw, ← mul_assoc, ← sq, hz]
  have : w * exp (-w) ≤ 1 := by nlinarith
  nlinarith

theorem mul_lowerTest_nonneg (z : ℝ) : 0 ≤ z * lowerTest s z := by
  unfold lowerTest
  rw [← mul_assoc]; exact mul_nonneg (mul_self_nonneg z) (exp_pos _).le

/-- `|u| exp(-(u/s)²) ≤ 1/2 + s²/2`. -/
theorem abs_lowerTest_le (hs : s ≠ 0) (u : ℝ) : |lowerTest s u| ≤ 1 / 2 + s ^ 2 / 2 := by
  have h1 := mul_lowerTest_le hs u
  have hpos := exp_pos (-(u / s) ^ 2)
  have he1 : exp (-(u / s) ^ 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg (u / s)])
  unfold lowerTest at h1 ⊢
  rw [abs_mul, abs_of_pos hpos]
  have hu : |u| ≤ (1 + u ^ 2) / 2 := by
    have := sq_abs u; nlinarith [sq_nonneg (|u| - 1), abs_nonneg u]
  have : u * (u * exp (-(u / s) ^ 2)) = u ^ 2 * exp (-(u / s) ^ 2) := by ring
  nlinarith [mul_le_mul_of_nonneg_right hu hpos.le]

/-- `|z g(z - 1)| ≤ (3/2) s² + 1/2`. -/
theorem abs_mul_lowerTest_sub_one_le (hs : s ≠ 0) (z : ℝ) :
    |z * lowerTest s (z - 1)| ≤ 3 / 2 * s ^ 2 + 1 / 2 := by
  have h1 := mul_lowerTest_le hs (z - 1)
  have h0 := mul_lowerTest_nonneg (s := s) (z - 1)
  have h2 := abs_lowerTest_le hs (z - 1)
  have e : z * lowerTest s (z - 1) = (z - 1) * lowerTest s (z - 1) + lowerTest s (z - 1) := by
    ring
  rw [e]
  calc |(z - 1) * lowerTest s (z - 1) + lowerTest s (z - 1)|
      ≤ |(z - 1) * lowerTest s (z - 1)| + |lowerTest s (z - 1)| := abs_add_le _ _
    _ ≤ s ^ 2 + (1 / 2 + s ^ 2 / 2) := by rw [abs_of_nonneg h0]; linarith
    _ = 3 / 2 * s ^ 2 + 1 / 2 := by ring

end PoissonBinomial

end CausalInference
