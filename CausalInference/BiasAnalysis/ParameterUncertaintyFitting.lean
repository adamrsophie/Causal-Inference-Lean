/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.Distributions

/-!
# Fitting parameter distributions to a mean and a bound or a variance

Probabilistic sensitivity analysis assigns each probability in a decision model a distribution on
`(0, 1)`. Two common choices: a logistic normal law, `logit X ∼ N(μ, s²)`, fitted to a mean `m`
and a lower `95%` bound `b`; and a beta law fitted to a mean and a variance.

For the logistic normal law the lower bound gives `μ - 1.96 s = B` with `B = logit b`. The mean
is approximated by replacing `e^z / (1 + e^z)` with `Φ(z / t)`, `t = M / q`, `M = logit m`,
`q = Φ⁻¹(m)`; the Gaussian probit integral `E Φ(a + c Z) = Φ((a + c μ) / √(1 + c² s²))`
(`integral_cdf_gaussianReal` in `CausalInference.NetworkMetaAnalysis.ProbitAggregation`) then
turns the mean condition into `μ = q √(s² + (M / q)²)`.

## Main results

* `integral_sigmoid_gaussianReal_zero`: if `logit X ∼ N(0, v)` then `E X = 1/2`, so a mean of
  one half is fitted by `μ = 0` and `s = -B / 1.96`.
* `hasLaw_neg_logit`: if `logit X ∼ N(μ, v)` then `1 - X = expit(-logit X)` with
  `-logit X ∼ N(-μ, v)`: the complement of a logistic normal probability is logistic normal.
* `logitNormalFit_quadratic`: the two fitting equations imply the quadratic
  `(1 - E²) μ² - 2 μ B + B² + E² M² = 0`, `E = 1.96 / q`.
* `logitNormalFit_unique`: when `0 < |q| < 1.96` (that is `0.025 < m < 0.975`, `m ≠ 1/2`), the
  two fitting equations have at most one solution `(μ, s)`, so squaring introduces at most one
  spurious root.
* `logitNormalFit_example`: for `q = 1`, `M = 0` and `B = -0.96` the unique solution is
  `(μ, s) = (1, 1)`.
* `beta_params_eq_of_moments`: a beta law `Beta(a, b)` with mean `m` and variance `v` has
  `v < m (1 - m)`, `a = m (m (1 - m) - v) / v` and `b = (1 - m) (m (1 - m) - v) / v`; with
  `betaMeasure_method_of_moments` this gives existence and uniqueness of the fit.
* `beta_params_example`: the fit to mean `0.195` and standard deviation `0.061`.

## References

* P. Doubilet, C. B. Begg, M. C. Weinstein, P. Braun and B. J. McNeil, *Probabilistic
  sensitivity analysis using Monte Carlo simulation: a practical approach*, Medical Decision
  Making 5 (1985), 157 to 177.
* G. C. Critchfield and K. E. Willard, *Probabilistic analysis of decision trees using Monte
  Carlo simulation*, Medical Decision Making 6 (1986), 85 to 92.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace CausalInference

namespace ParameterUncertaintyFitting

open BiasAnalysis.Distributions

/-! ### The logistic normal law -/

/-- **Mean one half.** If `logit X ∼ N(0, v)`, then `E X = E expit(logit X) = 1/2`. -/
theorem integral_sigmoid_gaussianReal_zero (v : ℝ≥0) :
    ∫ z, Real.sigmoid z ∂(gaussianReal 0 v) = 1 / 2 := by
  have hint : Integrable Real.sigmoid (gaussianReal 0 v) := by
    refine Integrable.of_bound (C := 1) (by fun_prop : Continuous Real.sigmoid).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.sigmoid_pos z)]
    exact (Real.sigmoid_lt_one z).le
  have hsymm : ∫ z, Real.sigmoid z ∂(gaussianReal 0 v) =
      ∫ z, Real.sigmoid (-z) ∂(gaussianReal 0 v) := by
    conv_lhs => rw [← neg_zero, ← gaussianReal_map_neg]
    rw [integral_map (by fun_prop) (by fun_prop : Continuous Real.sigmoid).aestronglyMeasurable]
  simp_rw [Real.sigmoid_neg] at hsymm
  rw [integral_sub (integrable_const 1) hint, integral_const] at hsymm
  simp at hsymm
  linarith

/-- **The complement of a logistic normal probability.** If `Z = logit X ∼ N(μ, v)`, then
`1 - X = expit(-Z)` and `-Z ∼ N(-μ, v)`. -/
theorem hasLaw_neg_logit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ} {μ : ℝ}
    {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal μ v) P) :
    (∀ ω, 1 - Real.sigmoid (Z ω) = Real.sigmoid (-Z ω)) ∧
      HasLaw (fun ω => -Z ω) (gaussianReal (-μ) v) P := by
  refine ⟨fun ω => (Real.sigmoid_neg _).symm, ?_⟩
  exact (show HasLaw (fun x : ℝ => -x) (gaussianReal (-μ) v) (gaussianReal μ v) from
    ⟨by fun_prop, gaussianReal_map_neg⟩).comp hZ

/-! ### Fitting to a mean and a lower bound -/

/-- **The quadratic.** If `μ - 1.96 s = B` and `μ = q √(s² + (M / q)²)` with `q ≠ 0`, then
`(1 - E²) μ² - 2 μ B + B² + E² M² = 0` with `E = 1.96 / q`. -/
theorem logitNormalFit_quadratic {q B M μ s : ℝ} (hq : q ≠ 0) (h1 : μ - 1.96 * s = B)
    (h5 : μ = q * √(s ^ 2 + (M / q) ^ 2)) :
    (1 - (1.96 / q) ^ 2) * μ ^ 2 - 2 * μ * B + B ^ 2 + (1.96 / q) ^ 2 * M ^ 2 = 0 := by
  have hsq : μ ^ 2 = q ^ 2 * s ^ 2 + M ^ 2 := by
    rw [h5, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hs : s = (μ - B) / 1.96 := by rw [eq_div_iff (by norm_num)]; linarith
  rw [hs] at hsq
  field_simp
  linear_combination (-(1.96 : ℝ) ^ 2) * hsq

lemma abs_sqrt_sq_add_sub_le {c : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    |√(x ^ 2 + c) - √(y ^ 2 + c)| ≤ |x - y| := by
  set a := √(x ^ 2 + c) with ha
  set b := √(y ^ 2 + c) with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = x ^ 2 + c := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = y ^ 2 + c := Real.sq_sqrt (by positivity)
  have hxa : |x| ≤ a := by
    rw [ha]; exact Real.abs_le_sqrt (by nlinarith)
  have hyb : |y| ≤ b := by
    rw [hb]; exact Real.abs_le_sqrt (by nlinarith)
  rcases eq_or_lt_of_le (add_nonneg ha0 hb0) with h0 | hpos
  · have hab : a - b = 0 := by linarith
    rw [hab, abs_zero]
    exact abs_nonneg _
  · have key : |a - b| * (a + b) ≤ |x - y| * (a + b) := by
      have e : |a - b| * (a + b) = |x - y| * |x + y| := by
        rw [← abs_of_pos hpos, ← abs_mul, ← abs_mul]
        congr 1
        nlinarith
      rw [e]
      exact mul_le_mul_of_nonneg_left ((abs_add_le x y).trans (by linarith)) (abs_nonneg _)
    exact le_of_mul_le_mul_right key hpos

/-- **At most one fit.** If `0 < |q| < 1.96`, two solutions `(μ₁, s₁)`, `(μ₂, s₂)` of
`μ - 1.96 s = B` and `μ = q √(s² + (M / q)²)` coincide. -/
theorem logitNormalFit_unique {q B M μ₁ s₁ μ₂ s₂ : ℝ} (_hq0 : q ≠ 0) (hq : |q| < 1.96)
    (h₁ : μ₁ - 1.96 * s₁ = B) (h₁' : μ₁ = q * √(s₁ ^ 2 + (M / q) ^ 2))
    (h₂ : μ₂ - 1.96 * s₂ = B) (h₂' : μ₂ = q * √(s₂ ^ 2 + (M / q) ^ 2)) :
    μ₁ = μ₂ ∧ s₁ = s₂ := by
  have hlip := abs_sqrt_sq_add_sub_le (sq_nonneg (M / q)) s₁ s₂
  have hμ : μ₁ - μ₂ = 1.96 * (s₁ - s₂) := by linarith
  have hμ' : |μ₁ - μ₂| = |q| * |√(s₁ ^ 2 + (M / q) ^ 2) - √(s₂ ^ 2 + (M / q) ^ 2)| := by
    rw [h₁', h₂', ← mul_sub, abs_mul]
  have hle : 1.96 * |s₁ - s₂| ≤ |q| * |s₁ - s₂| := by
    calc 1.96 * |s₁ - s₂| = |μ₁ - μ₂| := by rw [hμ, abs_mul]; norm_num
      _ ≤ |q| * |s₁ - s₂| := by rw [hμ']; exact mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
  have hs : |s₁ - s₂| = 0 := by
    have := abs_nonneg (s₁ - s₂)
    nlinarith
  have hs' : s₁ = s₂ := sub_eq_zero.1 (abs_eq_zero.1 hs)
  exact ⟨by linarith, hs'⟩

/-- **Instance.** With `q = 1`, `M = 0` and `B = -0.96`, the pair `(1, 1)` solves the fitting
equations and is the only solution. -/
theorem logitNormalFit_example {μ s : ℝ} :
    ((1 : ℝ) - 1.96 * 1 = -0.96 ∧ (1 : ℝ) = 1 * √(1 ^ 2 + (0 / 1) ^ 2)) ∧
      (μ - 1.96 * s = -0.96 → μ = 1 * √(s ^ 2 + (0 / 1) ^ 2) → μ = 1 ∧ s = 1) := by
  refine ⟨⟨by norm_num, by simp⟩, fun h1 h5 => ?_⟩
  exact logitNormalFit_unique (q := 1) (M := 0) one_ne_zero (by norm_num) h1 h5
    (μ₂ := 1) (s₂ := 1) (by norm_num) (by simp)

/-! ### Fitting a beta law to a mean and a variance -/

/-- **The beta law is determined by its mean and variance.** If `Beta(a, b)` has mean `m` and
variance `v`, then `0 < v < m (1 - m)`, `a = m (m (1 - m) - v) / v` and
`b = (1 - m) (m (1 - m) - v) / v`. -/
theorem beta_params_eq_of_moments {a b m v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hmean : ∫ x, x ∂(betaMeasure a b) = m)
    (hvar : ∫ x, (x - m) ^ 2 ∂(betaMeasure a b) = v) :
    0 < v ∧ v < m * (1 - m) ∧ a = m * (m * (1 - m) - v) / v ∧
      b = (1 - m) * (m * (1 - m) - v) / v := by
  rw [integral_id_betaMeasure ha hb] at hmean
  rw [← hmean, integral_sub_sq_betaMeasure ha hb] at hvar
  subst hmean hvar
  have hn : 0 < a + b := by linarith
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_pos ha hb, mul_pos (mul_pos ha hb) hn]
  · field_simp
    ring
  · field_simp
    ring

/-- **Instance.** A probability with mean `0.195` and standard deviation `0.061` is fitted by
`Beta(a, b)` with `a = 0.195 k`, `b = 0.805 k`, `k = 0.195 · 0.805 / 0.061² - 1`; and these are
the only beta parameters with this mean and variance. -/
theorem beta_params_example {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hmean : ∫ x, x ∂(betaMeasure a b) = 0.195)
    (hvar : ∫ x, (x - 0.195) ^ 2 ∂(betaMeasure a b) = 0.061 ^ 2) :
    a = 0.195 * (0.195 * (1 - 0.195) / 0.061 ^ 2 - 1) ∧
      b = (1 - 0.195) * (0.195 * (1 - 0.195) / 0.061 ^ 2 - 1) := by
  obtain ⟨-, -, h1, h2⟩ := beta_params_eq_of_moments ha hb hmean hvar
  rw [h1, h2]
  constructor <;> field_simp

end ParameterUncertaintyFitting

end CausalInference
