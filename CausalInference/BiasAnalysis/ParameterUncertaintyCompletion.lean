/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.ParameterUncertaintyFitting

/-!
# Existence of the logistic normal fit to a mean and a lower bound

A probability `X` with `logit X ∼ N(μ, s²)` is fitted to a mean `m` and a lower `95%` bound `b`
by the two equations `μ - 1.96 s = B` and `μ = q √(s² + (M / q)²)`, where `B = logit b`,
`M = logit m` and `q = Φ⁻¹(m)`. The quadratic these equations imply and the uniqueness of the
solution for `|q| < 1.96` are `ParameterUncertaintyFitting.logitNormalFit_quadratic` and
`ParameterUncertaintyFitting.logitNormalFit_unique`. This file settles existence, for any
critical value `z > 0` in place of `1.96`.

## Main results

* `logitNormalFit_root`: if `0 < |q| < z` and `B < q |M / q|`, the root
  `μ = (B - E √(B² - M² + E² M²)) / (1 - E²)`, `E = z / q`, of the quadratic, with
  `s = (μ - B) / z`, solves both unsquared equations and has `s > 0`.
* `logitNormalFit_exists_iff`: for `|q| < z` (including `q = 0`), a solution with `s > 0`
  exists iff `B < q |M / q|`.
* `mul_abs_div_of_mul_nonneg`: when `q ≠ 0` and `M q ≥ 0` the bound `q |M / q|` is `M`, so the
  condition reads `B < M`, that is `logit b < logit m`.
* `logitNormalFit_root_example`: for `q = 1`, `M = 0`, `B = -0.96` the root is `(μ, s) = (1, 1)`.
* `logitNormalFit_not_exists_example`: for the mean `m = 1/2` (`q = M = 0`) a bound `b = 1/2`
  (`B = 0`) has no solution with `s > 0`, while a bound `B = -1` has one; with `q = 1`, `M = 0`
  the bound `B = 0` has none and `B = -0.96` has one.

## References

* P. Doubilet, C. B. Begg, M. C. Weinstein, P. Braun and B. J. McNeil, *Probabilistic
  sensitivity analysis using Monte Carlo simulation: a practical approach*, Medical Decision
  Making 5 (1985), 157 to 177.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace CausalInference

namespace ParameterUncertaintyCompletion

/-! ### The logistic normal fit -/

/-- **The explicit root solves the fitting equations.** Let `0 < |q| < z`, `E = z / q` and
`B < q |M / q|`. Then `μ = (B - E √(B² - M² + E² M²)) / (1 - E²)` and `s = (μ - B) / z` satisfy
`s > 0`, `μ - z s = B` and `μ = q √(s² + (M / q)²)`. -/
theorem logitNormalFit_root {z q B M : ℝ} (hz : 0 < z) (hq0 : q ≠ 0) (hq : |q| < z)
    (hB : B < q * |M / q|) :
    let E := z / q
    let μ := (B - E * √(B ^ 2 - M ^ 2 + E ^ 2 * M ^ 2)) / (1 - E ^ 2)
    0 < (μ - B) / z ∧ μ - z * ((μ - B) / z) = B ∧
      μ = q * √(((μ - B) / z) ^ 2 + (M / q) ^ 2) := by
  intro E μ
  have hEdef : E = z / q := rfl
  have hμdef : μ = (B - E * √(B ^ 2 - M ^ 2 + E ^ 2 * M ^ 2)) / (1 - E ^ 2) := rfl
  clear_value μ E
  set D := B ^ 2 - M ^ 2 + E ^ 2 * M ^ 2 with hD
  set R := √D with hRdef
  have hzE : z = E * q := by rw [hEdef]; field_simp
  have hq2 : q ^ 2 < z ^ 2 := by
    rw [← sq_abs q]; exact pow_lt_pow_left₀ hq (abs_nonneg q) two_ne_zero
  have hE2 : 1 < E ^ 2 := by
    rw [hzE, mul_pow] at hq2
    have : 0 < q ^ 2 := by positivity
    nlinarith
  set k := E ^ 2 - 1 with hk
  have hk0 : 0 < k := by linarith
  have hDk : D = B ^ 2 + k * M ^ 2 := by rw [hD, hk]; ring
  have hD0 : 0 ≤ D := by rw [hDk]; positivity
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = D := Real.sq_sqrt hD0
  have hkμ : k * μ = E * R - B := by
    have h1 : 1 - E ^ 2 ≠ 0 := by linarith
    rw [hμdef, hk]
    field_simp
    ring
  have hsign : 0 < E * R - E ^ 2 * B ∧ 0 ≤ q * (E * R - B) := by
    rcases lt_or_gt_of_ne hq0 with hneg | hpos
    · have hE : E < 0 := hEdef ▸ div_neg_of_pos_of_neg hz hneg
      have hc : q * |M / q| = -|M| := by
        rw [abs_div, abs_of_neg hneg]; field_simp
      rw [hc] at hB
      have hB0 : B < 0 := by linarith [abs_nonneg M]
      have hMB : M ^ 2 < B ^ 2 := by
        rw [← sq_abs M, ← sq_abs B, abs_of_neg hB0]
        exact pow_lt_pow_left₀ (by linarith) (abs_nonneg M) two_ne_zero
      have hRlt : R < E * B := by
        have hEB : 0 < E * B := mul_pos_of_neg_of_neg hE hB0
        nlinarith
      have hRge : -B ≤ -E * R := by
        have h1 : B ^ 2 ≤ (E * R) ^ 2 := by
          rw [mul_pow, hR2, hDk]; nlinarith [sq_nonneg M, sq_nonneg B]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hE.le hR0]
      constructor
      · nlinarith
      · nlinarith
    · have hE : 0 < E := hEdef ▸ div_pos hz hpos
      have hc : q * |M / q| = |M| := by
        rw [abs_div, abs_of_pos hpos]; field_simp
      rw [hc] at hB
      have hRgt : E * B < R := by
        rcases lt_or_ge B 0 with hB0 | hB0
        · nlinarith [mul_neg_of_pos_of_neg hE hB0]
        · have hMB : B ^ 2 < M ^ 2 := by
            rw [← sq_abs M]
            exact pow_lt_pow_left₀ hB (by linarith) two_ne_zero
          have hEB : 0 ≤ E * B := mul_nonneg hE.le hB0
          nlinarith
      have hRge : B ≤ E * R := by
        have h1 : B ^ 2 ≤ (E * R) ^ 2 := by
          rw [mul_pow, hR2, hDk]; nlinarith [sq_nonneg M, sq_nonneg B]
        nlinarith [mul_nonneg hE.le hR0]
      constructor
      · nlinarith
      · nlinarith
  obtain ⟨hA, hS⟩ := hsign
  have hμB : μ - B = (E * R - E ^ 2 * B) / k := by
    rw [eq_div_iff hk0.ne']
    linear_combination hkμ
  have hs : 0 < (μ - B) / z := by
    rw [hμB]; positivity
  refine ⟨hs, by rw [mul_div_cancel₀ _ hz.ne']; ring, ?_⟩
  have hG : k * μ ^ 2 + 2 * B * μ - B ^ 2 - E ^ 2 * M ^ 2 = 0 := by
    have h : k * (k * μ ^ 2 + 2 * B * μ - B ^ 2 - E ^ 2 * M ^ 2) = 0 := by
      linear_combination (k * μ + E * R + B) * hkμ + E ^ 2 * hR2 - E ^ 2 * hDk
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hk0.ne'
    · exact h
  have key : (μ - B) ^ 2 + E ^ 2 * M ^ 2 = E ^ 2 * μ ^ 2 := by
    rw [hk] at hG; linear_combination -hG
  have hE0 : E ≠ 0 := by rintro rfl; norm_num at hE2
  have hsq : ((μ - B) / z) ^ 2 + (M / q) ^ 2 = (μ / q) ^ 2 := by
    calc ((μ - B) / z) ^ 2 + (M / q) ^ 2 = ((μ - B) ^ 2 + E ^ 2 * M ^ 2) / (E ^ 2 * q ^ 2) := by
          rw [hzE, div_pow, div_pow, mul_pow]; field_simp
      _ = E ^ 2 * μ ^ 2 / (E ^ 2 * q ^ 2) := by rw [key]
      _ = (μ / q) ^ 2 := by rw [div_pow]; field_simp
  rw [hsq, Real.sqrt_sq_eq_abs, abs_div]
  have hqμ : 0 ≤ q * μ := by
    have : q * μ = q * (E * R - B) / k := by rw [← hkμ]; field_simp
    rw [this]; positivity
  rcases lt_or_gt_of_ne hq0 with hneg | hpos
  · have hμ0 : μ ≤ 0 := by
      by_contra h; linarith [mul_neg_of_neg_of_pos hneg (not_le.1 h)]
    rw [abs_of_nonpos hμ0, abs_of_neg hneg]
    field_simp
  · have hμ0 : 0 ≤ μ := by
      by_contra h; linarith [mul_neg_of_pos_of_neg hpos (not_le.1 h)]
    rw [abs_of_nonneg hμ0, abs_of_pos hpos]
    field_simp

/-- **Existence of the logistic normal fit.** For `|q| < z` (the case `q = 0` included), the
equations `μ - z s = B` and `μ = q √(s² + (M / q)²)` have a solution with `s > 0` iff
`B < q |M / q|`. With `z = 1.96`, `B = logit b`, `M = logit m` and `q = Φ⁻¹(m)`. -/
theorem logitNormalFit_exists_iff {z q B M : ℝ} (hz : 0 < z) (hq : |q| < z) :
    (∃ μ s : ℝ, 0 < s ∧ μ - z * s = B ∧ μ = q * √(s ^ 2 + (M / q) ^ 2)) ↔
      B < q * |M / q| := by
  constructor
  · rintro ⟨μ, s, hs, h1, h2⟩
    have hlip := ParameterUncertaintyFitting.abs_sqrt_sq_add_sub_le (sq_nonneg (M / q)) s 0
    rw [sub_zero, abs_of_pos hs, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq_eq_abs] at hlip
    have hle : q * (√(s ^ 2 + (M / q) ^ 2) - |M / q|) ≤ |q| * s := by
      calc q * (√(s ^ 2 + (M / q) ^ 2) - |M / q|)
          ≤ abs (q * (√(s ^ 2 + (M / q) ^ 2) - |M / q|)) := le_abs_self _
        _ = |q| * abs (√(s ^ 2 + (M / q) ^ 2) - |M / q|) := abs_mul _ _
        _ ≤ |q| * s := mul_le_mul_of_nonneg_left hlip (abs_nonneg q)
    have : |q| * s < z * s := mul_lt_mul_of_pos_right hq hs
    nlinarith
  · intro hB
    rcases eq_or_ne q 0 with rfl | hq0
    · refine ⟨0, -B / z, ?_, ?_, by simp⟩
      · simp only [zero_mul] at hB
        exact div_pos (by linarith) hz
      · field_simp; ring
    · obtain ⟨hs, h1, h2⟩ := logitNormalFit_root hz hq0 hq hB
      exact ⟨_, _, hs, h1, h2⟩

/-- **Instance.** With `z = 1.96`, `q = 1`, `M = 0` and `B = -0.96` the explicit root is
`(μ, s) = (1, 1)`, and it solves the fitting equations. -/
theorem logitNormalFit_root_example :
    ((-0.96 : ℝ) - 1.96 / 1 * √((-0.96) ^ 2 - 0 ^ 2 + (1.96 / 1) ^ 2 * 0 ^ 2)) /
        (1 - (1.96 / 1) ^ 2) = 1 ∧
      (1 : ℝ) - 1.96 * 1 = -0.96 ∧ (1 : ℝ) = 1 * √(1 ^ 2 + (0 / 1) ^ 2) := by
  have h : √((-0.96 : ℝ) ^ 2 - 0 ^ 2 + (1.96 / 1) ^ 2 * 0 ^ 2) = 0.96 := by
    rw [show (-0.96 : ℝ) ^ 2 - 0 ^ 2 + (1.96 / 1) ^ 2 * 0 ^ 2 = 0.96 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨?_, by norm_num, by simp⟩
  rw [h]
  norm_num

/-- **The condition when `M` and `q` have the same sign.** If `q ≠ 0` and `M q ≥ 0` then
`q |M / q| = M`. -/
theorem mul_abs_div_of_mul_nonneg {q M : ℝ} (hq : q ≠ 0) (h : 0 ≤ M * q) : q * |M / q| = M := by
  have hpos : 0 ≤ M / q := by
    rw [show M / q = M * q / q ^ 2 by field_simp]
    exact div_nonneg h (sq_nonneg q)
  rw [abs_of_nonneg hpos]
  field_simp

/-- **Instance of the existence condition.** For the mean `m = 1/2`, where `q = M = 0`, a bound
`b = 1/2` (`B = 0`) has no fit with `s > 0`, while `B = -1` has one. With `q = 1` and `M = 0`,
the bound `B = 0` has no fit and `B = -0.96` has one. With `q = 1` and `M = 2` the condition is
`B < 2`. -/
theorem logitNormalFit_not_exists_example :
    ¬ (∃ μ s : ℝ, 0 < s ∧ μ - 1.96 * s = 0 ∧ μ = 0 * √(s ^ 2 + (0 / 0) ^ 2)) ∧
      (∃ μ s : ℝ, 0 < s ∧ μ - 1.96 * s = -1 ∧ μ = 0 * √(s ^ 2 + (0 / 0) ^ 2)) ∧
      ¬ (∃ μ s : ℝ, 0 < s ∧ μ - 1.96 * s = 0 ∧ μ = 1 * √(s ^ 2 + (0 / 1) ^ 2)) ∧
      (∃ μ s : ℝ, 0 < s ∧ μ - 1.96 * s = -0.96 ∧ μ = 1 * √(s ^ 2 + (0 / 1) ^ 2)) ∧
      (1 : ℝ) * |2 / 1| = 2 := by
  refine ⟨fun h => ?_, (logitNormalFit_exists_iff (by norm_num) (by norm_num)).2 (by norm_num),
    fun h => ?_, (logitNormalFit_exists_iff (by norm_num) (by norm_num)).2 (by norm_num),
    mul_abs_div_of_mul_nonneg one_ne_zero (by norm_num)⟩
  · have := (logitNormalFit_exists_iff (z := 1.96) (q := 0) (B := 0) (M := 0) (by norm_num)
      (by norm_num)).1 h
    norm_num at this
  · have := (logitNormalFit_exists_iff (z := 1.96) (q := 1) (B := 0) (M := 0) (by norm_num)
      (by norm_num)).1 h
    norm_num at this

end ParameterUncertaintyCompletion

end CausalInference
