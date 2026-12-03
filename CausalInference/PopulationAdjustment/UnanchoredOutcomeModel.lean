/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.ExponentialDispersionInstances
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Unanchored comparisons from an outcome model: omitted prognostic factors and the logistic fit

An unanchored comparison of `B` against `A` fits an outcome model `g(E[Y | X = x]) = b₀ + b₁ x`
to the individual data of the `B` study and standardizes it over the covariate law of the `A`
population, `θ̂_B(A) = ∫ g⁻¹(b₀ + b₁ x) dF_A`; the estimand is the marginal effect
`g(θ_B(A)) - g(θ_A(A))` in the `A` population. Every prognostic factor must be in the model.

* **An omitted prognostic factor, identity link.** Let the outcome mean be `b₀ + b₁ x + b_U u` in
  both populations, with the factor `U` independent of `X`, of law `λ_A` in `A` and `λ_B` in `B`.
  The model fitted in `B` with `X` alone is `b₀ + b_U E_B U + b₁ x`, and its standardized value
  over `F_A` misses the mean of `A` by `b_U (E_B U - E_A U)` (`omittedBias_identity`).
* **An omitted prognostic factor, log link.** With the outcome mean `exp(b₀ + b₁ x + b_U u)` the
  model fitted in `B` with `X` alone is `exp(b₀ + b₁ x) E_B e^{b_U U}`, and on the log scale its
  standardized value misses the target by `log E_B e^{b_U U} - log E_A e^{b_U U}`
  (`omittedBias_log`). For normal factors `U ~ N(μ, v)` this is
  `b_U (μ_B - μ_A) + b_U² (v_B - v_A) / 2` (`omittedBias_log_gaussian`): the bias does not vanish
  when only the variances of the omitted factor differ.
* **The logistic fit reproduces the observed proportion.** At a maximizer in the intercept of the
  logistic log likelihood, the mean fitted probability equals the observed proportion
  (`sum_sigmoid_eq_sum_of_isLocalMax`); so the standardized prediction over the `B` sample
  itself returns the observed event proportion.

The general residual of an omitted variable on the mean scale is
`Population.armMean_omitted_residual`; the plug in bias on the log link with normal covariates
is `MultilevelModel.aggBias_exp_gaussian`; the noncollapsibility of the odds ratio, the reason
the estimand is a marginal effect, is `not_linkCollapsible_logit`.

## Main definitions

* `interceptLogisticLogLik`.

## Main results

* `omittedBias_identity`, `omittedBias_log`, `omittedBias_log_gaussian`.
* `hasDerivAt_interceptLogisticLogLik`, `sum_sigmoid_eq_sum_of_isLocalMax`.

## References

* S. Ren, S. Ren, N. J. Welton and M. Strong, *Advancing unanchored simulated treatment
  comparisons: a novel implementation and simulation study*, Research Synthesis Methods 15
  (2024) 657 to 670.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Real

/-! ### Omitted prognostic factors -/

section Omitted

variable {ν lA lB : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure lA]
  [IsProbabilityMeasure lB]

/-- **An omitted prognostic factor on the identity link**: the standardized value of the model
fitted without `U` misses the target mean by `b_U (E_B U - E_A U)`. -/
theorem omittedBias_identity (b₀ b₁ bU : ℝ) (hx : Integrable (fun x => x) ν)
    (hA : Integrable (fun u => u) lA) (hB : Integrable (fun u => u) lB) :
    ∫ x, (∫ u, (b₀ + b₁ * x + bU * u) ∂lB) ∂ν -
        ∫ z, (b₀ + b₁ * z.1 + bU * z.2) ∂(ν.prod lA) =
      bU * (∫ u, u ∂lB - ∫ u, u ∂lA) := by
  have hin : ∀ x, ∫ u, (b₀ + b₁ * x + bU * u) ∂lB = b₀ + b₁ * x + bU * ∫ u, u ∂lB := fun x => by
    rw [integral_add (integrable_const _) (hB.const_mul bU), integral_const, probReal_univ,
      one_smul, integral_const_mul]
  have h1 : Integrable (fun x => b₀ + b₁ * x) ν := (integrable_const _).add (hx.const_mul b₁)
  have hout : ∫ x, (b₀ + b₁ * x + bU * ∫ u, u ∂lB) ∂ν =
      b₀ + b₁ * ∫ x, x ∂ν + bU * ∫ u, u ∂lB := by
    rw [integral_add h1 (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_add (integrable_const _) (hx.const_mul b₁), integral_const, probReal_univ,
      one_smul, integral_const_mul]
  have hprod : ∫ z, (b₀ + b₁ * z.1 + bU * z.2) ∂(ν.prod lA) =
      b₀ + b₁ * ∫ x, x ∂ν + bU * ∫ u, u ∂lA := by
    rw [integral_add (h1.comp_fst lA) ((hA.const_mul bU).comp_snd ν),
      integral_fun_fst (fun x => b₀ + b₁ * x), integral_fun_snd (fun u => bU * u), probReal_univ,
      probReal_univ, one_smul, one_smul, integral_add (integrable_const _) (hx.const_mul b₁),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  simp only [hin, hout, hprod]
  ring

/-- **An omitted prognostic factor on the log link**: on the log scale the standardized value of
the model fitted without `U` misses the target by `log E_B e^{b_U U} - log E_A e^{b_U U}`. -/
theorem omittedBias_log (b₀ b₁ bU : ℝ) (hx : Integrable (fun x => exp (b₁ * x)) ν)
    (hA : Integrable (fun u => exp (bU * u)) lA) (hB : Integrable (fun u => exp (bU * u)) lB) :
    log (∫ x, (∫ u, exp (b₀ + b₁ * x + bU * u) ∂lB) ∂ν) -
        log (∫ z, exp (b₀ + b₁ * z.1 + bU * z.2) ∂(ν.prod lA)) =
      log (∫ u, exp (bU * u) ∂lB) - log (∫ u, exp (bU * u) ∂lA) := by
  have hsplit : ∀ x u, exp (b₀ + b₁ * x + bU * u) = exp b₀ * (exp (b₁ * x) * exp (bU * u)) :=
    fun x u => by rw [exp_add, exp_add]; ring
  have hin : ∀ x, ∫ u, exp (b₀ + b₁ * x + bU * u) ∂lB =
      exp b₀ * (exp (b₁ * x) * ∫ u, exp (bU * u) ∂lB) := fun x => by
    simp only [hsplit, integral_const_mul]
  have hout : ∫ x, (∫ u, exp (b₀ + b₁ * x + bU * u) ∂lB) ∂ν =
      exp b₀ * ((∫ x, exp (b₁ * x) ∂ν) * ∫ u, exp (bU * u) ∂lB) := by
    simp only [hin, integral_const_mul, integral_mul_const]
  have hprod : ∫ z, exp (b₀ + b₁ * z.1 + bU * z.2) ∂(ν.prod lA) =
      exp b₀ * ((∫ x, exp (b₁ * x) ∂ν) * ∫ u, exp (bU * u) ∂lA) := by
    simp only [hsplit, integral_const_mul]
    rw [integral_prod_mul (fun x => exp (b₁ * x)) (fun u => exp (bU * u))]
  have hX := integral_exp_pos hx
  have hIA := integral_exp_pos hA
  have hIB := integral_exp_pos hB
  rw [hout, hprod, log_mul (exp_pos _).ne' (by positivity), log_mul (exp_pos _).ne' (by positivity),
    log_mul hX.ne' hIB.ne', log_mul hX.ne' hIA.ne']
  ring

/-- **Normal omitted factors on the log link**: with `U ~ N(μ_A, v_A)` in `A` and
`U ~ N(μ_B, v_B)` in `B`, the bias on the log scale is
`b_U (μ_B - μ_A) + b_U² (v_B - v_A) / 2`. -/
theorem omittedBias_log_gaussian (b₀ b₁ bU : ℝ) (hx : Integrable (fun x => exp (b₁ * x)) ν)
    (μA μB : ℝ) (vA vB : NNReal) :
    log (∫ x, (∫ u, exp (b₀ + b₁ * x + bU * u) ∂gaussianReal μB vB) ∂ν) -
        log (∫ z, exp (b₀ + b₁ * z.1 + bU * z.2) ∂(ν.prod (gaussianReal μA vA))) =
      bU * (μB - μA) + bU ^ 2 * ((vB : ℝ) - vA) / 2 := by
  have hmgf : ∀ (μ : ℝ) (v : NNReal),
      ∫ u, exp (bU * u) ∂gaussianReal μ v = exp (μ * bU + v * bU ^ 2 / 2) := fun μ v => by
    have := congrFun (mgf_fun_id_gaussianReal (μ := μ) (v := v)) bU
    rwa [mgf] at this
  rw [omittedBias_log b₀ b₁ bU hx (integrable_exp_mul_gaussianReal bU)
    (integrable_exp_mul_gaussianReal bU), hmgf, hmgf, log_exp, log_exp]
  ring

end Omitted

/-! ### The logistic fit with an intercept -/

section Logistic

variable {N : ℕ}

/-- The **logistic log likelihood** of the binary outcomes `y` with covariates `x`, as a function
of the intercept `b₀` for a fixed slope `b₁`. -/
noncomputable def interceptLogisticLogLik (x y : Fin N → ℝ) (b₁ b₀ : ℝ) : ℝ :=
  ∑ j, (y j * (b₀ + b₁ * x j) - log (1 + exp (b₀ + b₁ * x j)))

/-- **The intercept score** is `∑ (y_j - σ(b₀ + b₁ x_j))`. -/
theorem hasDerivAt_interceptLogisticLogLik (x y : Fin N → ℝ) (b₁ b₀ : ℝ) :
    HasDerivAt (interceptLogisticLogLik x y b₁)
      (∑ j, (y j - sigmoid (b₀ + b₁ * x j))) b₀ := by
  unfold interceptLogisticLogLik
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hlin : HasDerivAt (fun b => b + b₁ * x j) 1 b₀ := (hasDerivAt_id b₀).add_const _
  have h1 := hlin.const_mul (y j)
  have h2 := (ExpDispersion.hasDerivAt_bernoulliCumulant (b₀ + b₁ * x j)).comp b₀ hlin
  simpa [ExpDispersion.bernoulliCumulant, Function.comp_def] using h1.fun_sub h2

/-- **The mean fitted probability is the observed proportion**: at a local maximizer of the
logistic log likelihood in the intercept, `∑ σ(b₀ + b₁ x_j) = ∑ y_j`. -/
theorem sum_sigmoid_eq_sum_of_isLocalMax {x y : Fin N → ℝ} {b₁ b₀ : ℝ}
    (h : IsLocalMax (interceptLogisticLogLik x y b₁) b₀) :
    ∑ j, sigmoid (b₀ + b₁ * x j) = ∑ j, y j := by
  have h0 := h.hasDerivAt_eq_zero (hasDerivAt_interceptLogisticLogLik x y b₁ b₀)
  rw [Finset.sum_sub_distrib, sub_eq_zero] at h0
  exact h0.symm

end Logistic

end PopulationAdjustment

end CausalInference
