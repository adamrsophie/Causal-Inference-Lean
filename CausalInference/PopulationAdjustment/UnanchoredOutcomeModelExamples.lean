/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.UnanchoredOutcomeModel

/-!
# Unanchored comparisons from an outcome model: instances

Numerical instances of the results of `PopulationAdjustment.UnanchoredOutcomeModel`.

## Main results

* `omittedBias_identity_example`: an omitted factor with mean `0` in `A` and `2` in `B` and
  coefficient `3` gives the bias `6` on the identity link.
* `omittedBias_log_gaussian_example`: normal omitted factors `N(0, 1)` in `A` and `N(1, 2)` in
  `B` with coefficient `1` give the bias `3/2` on the log scale; with equal means and the
  variances `1` and `2` the bias is still `1/2`.
* `sum_sigmoid_eq_sum_example`: one event in two subjects; the intercept `0` maximizes the
  logistic log likelihood, each fitted probability is `1/2`, and their sum is `1`.

## References

* S. Ren, S. Ren, N. J. Welton and M. Strong, *Advancing unanchored simulated treatment
  comparisons: a novel implementation and simulation study*, Research Synthesis Methods 15
  (2024) 657 to 670.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Real

/-- **Identity link**: covariate fixed at `1`, factor at `0` in `A` and `2` in `B`, coefficient
`3`: the bias is `3 (2 - 0) = 6`. -/
theorem omittedBias_identity_example (b₀ b₁ : ℝ) :
    ∫ x, (∫ u, (b₀ + b₁ * x + 3 * u) ∂Measure.dirac (2 : ℝ)) ∂Measure.dirac (1 : ℝ) -
        ∫ z, (b₀ + b₁ * z.1 + 3 * z.2) ∂((Measure.dirac (1 : ℝ)).prod (Measure.dirac 0)) =
      6 := by
  rw [omittedBias_identity b₀ b₁ 3 (integrable_dirac (by simp)) (integrable_dirac (by simp))
    (integrable_dirac (by simp))]
  simp
  norm_num

/-- **Log link with normal omitted factors**: `N(0, 1)` in `A`, `N(1, 2)` in `B`, coefficient
`1`: the bias `1 + (2 - 1) / 2 = 3/2`; with `N(0, 1)` against `N(0, 2)` the bias `1/2`. -/
theorem omittedBias_log_gaussian_example (b₀ b₁ : ℝ) :
    log (∫ x, (∫ u, exp (b₀ + b₁ * x + 1 * u) ∂gaussianReal 1 2) ∂Measure.dirac (0 : ℝ)) -
        log (∫ z, exp (b₀ + b₁ * z.1 + 1 * z.2) ∂((Measure.dirac (0 : ℝ)).prod
          (gaussianReal 0 1))) = 3 / 2 ∧
      log (∫ x, (∫ u, exp (b₀ + b₁ * x + 1 * u) ∂gaussianReal 0 2) ∂Measure.dirac (0 : ℝ)) -
        log (∫ z, exp (b₀ + b₁ * z.1 + 1 * z.2) ∂((Measure.dirac (0 : ℝ)).prod
          (gaussianReal 0 1))) = 1 / 2 := by
  have hx : Integrable (fun x => exp (b₁ * x)) (Measure.dirac (0 : ℝ)) :=
    integrable_dirac (by simp)
  refine ⟨?_, ?_⟩
  · rw [omittedBias_log_gaussian b₀ b₁ 1 hx 0 1 1 2]
    norm_num
  · rw [omittedBias_log_gaussian b₀ b₁ 1 hx 0 0 1 2]
    norm_num

/-- `4 e^b ≤ (1 + e^b)²`, so `b - 2 log (1 + e^b) ≤ -2 log 2`. -/
theorem sub_two_mul_log_one_add_exp_le (b : ℝ) :
    b - 2 * log (1 + exp b) ≤ 0 - 2 * log (1 + exp 0) := by
  have h4 : 4 * exp b ≤ (1 + exp b) ^ 2 := by nlinarith [sq_nonneg (1 - exp b)]
  have hl := log_le_log (by positivity) h4
  rw [log_mul (by norm_num) (exp_pos b).ne', log_exp, log_pow] at hl
  have h2 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  rw [exp_zero, show (1 : ℝ) + 1 = 2 by norm_num]
  push_cast at hl
  linarith

/-- **One event in two subjects** with no covariate effect: the intercept `0` maximizes the
logistic log likelihood, each fitted probability is `σ(0) = 1/2`, and the fitted probabilities
sum to `1`, the number of events. -/
theorem sum_sigmoid_eq_sum_example :
    IsLocalMax (interceptLogisticLogLik ![0, 0] ![0, 1] 0) 0 ∧
      (∀ j, sigmoid (0 + 0 * (![0, 0] : Fin 2 → ℝ) j) = 1 / 2) ∧
      ∑ j, sigmoid (0 + 0 * (![0, 0] : Fin 2 → ℝ) j) = 1 := by
  have hmax : IsLocalMax (interceptLogisticLogLik ![0, 0] ![0, 1] 0) 0 := by
    refine IsMaxOn.isLocalMax (s := Set.univ) (fun b _ => ?_) Filter.univ_mem
    have := sub_two_mul_log_one_add_exp_le b
    simp only [Set.mem_ofPred_eq, interceptLogisticLogLik, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_mul, one_mul]
    linarith
  refine ⟨hmax, fun j => by simp [sigmoid_zero], ?_⟩
  rw [sum_sigmoid_eq_sum_of_isLocalMax hmax, Fin.sum_univ_two]
  simp

end PopulationAdjustment

end CausalInference
