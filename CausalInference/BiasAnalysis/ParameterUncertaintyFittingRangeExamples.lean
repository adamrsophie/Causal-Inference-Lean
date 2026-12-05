/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.ParameterUncertaintyFittingRange

/-!
# Numerical cases of tail fitting

## Main results

* `logit_quarter_three_quarters`: the logits of the two probabilities are strictly ordered.
* `logitNormalFit_tail_range_examples`: the negative tail, positive boundary and positive
  far tail have distinct sets of admissible bounds.
* `logitNormalFit_mean_bound_far_tail`: with normal index `5` and critical value `3`,
  a lower quantile bound can equal the mean.

## References

* P. Doubilet, C. B. Begg, M. C. Weinstein, P. Braun and B. J. McNeil, *Probabilistic
  sensitivity analysis using Monte Carlo simulation: a practical approach*, Medical Decision
  Making 5 (1985), 157 to 177.
-/

@[expose] public section

namespace CausalInference.ParameterUncertaintyCompletion

open ProbabilityTheory EffectMeasure Set

private theorem sqrt_sixteen_eq_four : √(16 : ℝ) = 4 :=
  (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)

/-- The logits of `1/4` and `3/4` are ordered, with values `-log 3` and `log 3`. -/
theorem logit_quarter_three_quarters :
    logit (1 / 4) = -Real.log 3 ∧ logit (3 / 4) = Real.log 3 ∧ logit (1 / 4) < logit (3 / 4) := by
  refine ⟨?_, ?_, logit_strictMonoOn_unitInterval (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by norm_num)⟩
  · rw [logit_eq_log_div, show (1 / 4 : ℝ) / (1 - 1 / 4) = 3⁻¹ by norm_num, Real.log_inv]
  · rw [logit_eq_log_div, show (3 / 4 : ℝ) / (1 - 3 / 4) = 3 by norm_num]

/-- The negative tail excludes its upper endpoint, the positive boundary gives an open
interval, and the positive far tail includes its lower endpoint. -/
theorem logitNormalFit_tail_range_examples (B : ℝ) :
    ((∃ μ s : ℝ, 0 < s ∧ μ - 1 * s = B ∧ μ = (-2) * √(s ^ 2 + ((-2) / (-2)) ^ 2)) ↔ B < -2) ∧
      ((∃ μ s : ℝ, 0 < s ∧ μ - 1 * s = B ∧ μ = 1 * √(s ^ 2 + (2 / 1) ^ 2)) ↔
        0 < B ∧ B < 2) ∧
      ((∃ μ s : ℝ, 0 < s ∧ μ - 3 * s = B ∧ μ = 5 * √(s ^ 2 + (5 / 5) ^ 2)) ↔ 4 ≤ B) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [logitNormalFit_tail_exists_iff (by norm_num) (by norm_num)]
    norm_num
  · rw [logitNormalFit_tail_exists_iff (by norm_num) (by norm_num)]
    norm_num
  · rw [logitNormalFit_tail_exists_iff (by norm_num) (by norm_num)]
    norm_num [sqrt_sixteen_eq_four]

/-- When `q = 5`, `z = 3`, and `m = Φ(5)`, fitting works at `b = m`, even though the
comparison `b < m` fails. The minimum logit bound is four fifths of `logit m`. -/
theorem logitNormalFit_mean_bound_far_tail :
    let m := cdf (gaussianReal 0 1) 5
    |logit m / 5| * √(5 ^ 2 - 3 ^ 2) = 4 / 5 * logit m ∧
      ∃ μ s : ℝ, 0 < s ∧ μ - 3 * s = logit m ∧ μ = 5 * √(s ^ 2 + (logit m / 5) ^ 2) := by
  intro m
  have hm : m ∈ Ioo (0 : ℝ) 1 := NetworkMetaAnalysis.cdf_gaussianReal_mem_Ioo 5
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hlt : (1 / 2 : ℝ) < m := by
    have h := NetworkMetaAnalysis.strictMono_cdf_gaussianReal (show (0 : ℝ) < 5 by norm_num)
    rwa [BiasAnalysis.Distributions.cdf_stdNormal_zero] at h
  have hM := logit_strictMonoOn_unitInterval hhalf hm hlt
  have hzero : logit (1 / 2) = 0 := by norm_num [logit_eq_log_div]
  rw [hzero] at hM
  have hT : |logit m / 5| * √(5 ^ 2 - 3 ^ 2) = 4 / 5 * logit m := by
    rw [abs_of_pos (div_pos hM (by norm_num)), show (5 ^ 2 - 3 ^ 2 : ℝ) = 16 by norm_num,
      sqrt_sixteen_eq_four]
    ring
  refine ⟨hT, ?_⟩
  rw [logitNormalFit_probability_tail_exists_iff (by norm_num) (by norm_num) hm hm rfl]
  simp only [ite_eq_right (show ¬(5 : ℝ) < 0 by norm_num),
    ite_eq_right (show (5 : ℝ) ≠ 3 by norm_num)]
  rw [hT]
  calc
    Real.sigmoid (4 / 5 * logit m) ≤ Real.sigmoid (logit m) :=
      Real.sigmoid_strictMono.monotone (by linarith)
    _ = m := ExpDispersion.sigmoid_logit hm.1 hm.2

end CausalInference.ParameterUncertaintyCompletion
