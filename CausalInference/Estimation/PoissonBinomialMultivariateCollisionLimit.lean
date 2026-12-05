/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialMultivariateDraws

/-!
# Small collision probabilities for ordered draws

If the draw size tends to infinity while its squared size divided by the population size tends
to zero, the collision probability is asymptotic to the squared draw size divided by twice the
population size. A single draw gives zero probability of collision at every population size.

## Main results

* `half_tvDist_urnDraws_asymptotic`, `one_draw_collision_counterexample`.

## References

* W. Ehm, *Binomial approximation to the Poisson binomial distribution*, Statistics and
  Probability Letters 11 (1991), 7 to 16.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace CausalInference.PoissonBinomial

private theorem collision_factor_lower {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    let A := (r : ℝ) * ((r : ℝ) - 1) / (2 * n)
    A / (1 + A) ≤ 1 - (n.descFactorial r : ℝ) / (n : ℝ) ^ r := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let A (k : ℕ) := (k : ℝ) * ((k : ℝ) - 1) / (2 * n)
  let C (k : ℕ) := (n.descFactorial k : ℝ) / (n : ℝ) ^ k
  have hA (k : ℕ) : 0 ≤ A k := by
    cases k with
    | zero => simp [A]
    | succ k => simp only [A, Nat.cast_succ, add_sub_cancel_right]; positivity
  have hstep (k : ℕ) : A (k + 1) = A k + k / (n : ℝ) := by
    simp only [A, Nat.cast_add, Nat.cast_one]
    ring
  have hrec (k : ℕ) (hk : k ≤ n) : C (k + 1) = C k * (1 - k / (n : ℝ)) := by
    simp only [C, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hk, pow_succ]
    field_simp
  have hbound : C r ≤ 1 / (1 + A r) := by
    induction r with
    | zero => simp [A, C]
    | succ r ih =>
      have hrn : r ≤ n := by omega
      have hcast : (r : ℝ) ≤ n := by exact_mod_cast hrn
      let z := (r : ℝ) / n
      have hz : 0 ≤ z := by positivity
      have hz1 : 0 ≤ 1 - z := sub_nonneg.mpr ((div_le_one hn').2 hcast)
      have ha : 0 < 1 + A r := by linarith [hA r]
      have hb : 0 < 1 + A r + z := by linarith
      rw [hrec r hrn, hstep]
      change C r * (1 - z) ≤ 1 / (1 + (A r + z))
      refine (mul_le_mul_of_nonneg_right (ih hrn) hz1).trans ?_
      rw [one_div_mul_eq_div, div_le_div_iff₀ ha (by linarith)]
      nlinarith [mul_nonneg hz (hA r), sq_nonneg z]
  change A r / (1 + A r) ≤ 1 - C r
  have hiden : 1 - 1 / (1 + A r) = A r / (1 + A r) := by
    have hne : 1 + A r ≠ 0 := by linarith [hA r]
    field_simp
    ring
  rw [← hiden]
  exact sub_le_sub_left hbound 1

/-- For sparse samples with a growing draw size, the collision distance is asymptotic to
`r²/(2n)`. -/
theorem half_tvDist_urnDraws_asymptotic (N R : ℕ → ℕ)
    (hN : ∀ m, 0 < N m) (hR : ∀ m, 0 < R m) (hfit : ∀ m, R m ≤ N m)
    (hgrow : Tendsto R atTop atTop)
    (hsparse : Tendsto (fun m => (R m : ℝ) ^ 2 / (2 * N m)) atTop (𝓝 0)) :
    Tendsto (fun m => (tvDist (urnDrawsWithoutReplacement (N m) (R m))
      (urnDrawsWithReplacement (N m) (R m)) / 2) / ((R m : ℝ) ^ 2 / (2 * N m)))
      atTop (𝓝 1) := by
  let B (m : ℕ) := (R m : ℝ) ^ 2 / (2 * N m)
  let A (m : ℕ) := (R m : ℝ) * ((R m : ℝ) - 1) / (2 * N m)
  let d (m : ℕ) := tvDist (urnDrawsWithoutReplacement (N m) (R m))
    (urnDrawsWithReplacement (N m) (R m)) / 2
  have hB (m : ℕ) : 0 < B m := by
    have hn : (0 : ℝ) < N m := by exact_mod_cast hN m
    have hr : (0 : ℝ) < R m := by exact_mod_cast hR m
    unfold B
    positivity
  have hquot (m : ℕ) : A m / B m = 1 - 1 / (R m : ℝ) := by
    have hn : (0 : ℝ) < N m := by exact_mod_cast hN m
    have hr : (0 : ℝ) < R m := by exact_mod_cast hR m
    dsimp only [A, B]
    field_simp
  have hLim : Tendsto (fun m => A m / B m) atTop (𝓝 1) := by
    simp_rw [hquot]
    simpa only [Function.comp_def, sub_zero] using
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hgrow).const_sub 1
  have hA : Tendsto A atTop (𝓝 0) := by
    change Tendsto B atTop (𝓝 0) at hsparse
    have he : (fun m => (A m / B m) * B m) = A := funext fun m => div_mul_cancel₀ _ (hB m).ne'
    simpa only [he, mul_zero] using hLim.mul hsparse
  have hlo : Tendsto (fun m => (A m / B m) / (1 + A m)) atTop (𝓝 1) := by
    have h := hLim.div (hA.const_add 1) (by norm_num : (1 + 0 : ℝ) ≠ 0)
    change Tendsto (fun m => (A m / B m) / (1 + A m)) atTop (𝓝 (1 / (1 + 0))) at h
    simpa only [add_zero, div_one] using h
  change Tendsto (fun m => d m / B m) atTop (𝓝 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hLim ?_ ?_
  · intro m
    have h := collision_factor_lower (hN m) (hfit m)
    rw [← half_tvDist_urnDraws_eq (hN m) (hfit m)] at h
    have h' := div_le_div_of_nonneg_right h (hB m).le
    have he : A m / B m / (1 + A m) = A m / (1 + A m) / B m := by ring
    change A m / B m / (1 + A m) ≤ d m / B m
    rw [he]
    exact h'
  · intro m
    exact div_le_div_of_nonneg_right (half_tvDist_urnDraws_le (hN m) (hfit m)) (hB m).le

/-- One draw has identically zero collision distance even as `1/(2n)` tends to zero. -/
theorem one_draw_collision_counterexample :
    Tendsto (fun m : ℕ => (1 : ℝ) / (2 * (m + 1))) atTop (𝓝 0) ∧
      ¬ Tendsto (fun m : ℕ => (tvDist (urnDrawsWithoutReplacement (m + 1) 1)
        (urnDrawsWithReplacement (m + 1) 1) / 2) / (1 / (2 * (m + 1)))) atTop (𝓝 1) := by
  constructor
  · have h := (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).comp
      (tendsto_atTop_mono (fun m : ℕ => show m ≤ m + 1 by omega) tendsto_id)
    convert h using 1
    ext m
    simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  · have he (m : ℕ) : tvDist (urnDrawsWithoutReplacement (m + 1) 1)
        (urnDrawsWithReplacement (m + 1) 1) / 2 = 0 := by
      rw [half_tvDist_urnDraws_eq (by omega) (by omega), Nat.descFactorial_succ]
      have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
      simp [hm]
    intro h
    simp only [he, zero_div] at h
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

end CausalInference.PoissonBinomial
