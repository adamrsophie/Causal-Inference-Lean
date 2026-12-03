/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.LinkFramework

/-!
# Likelihoods and links for network meta-analysis: instances

Numerical instances of the results of `NetworkMetaAnalysis.LinkFramework`.

## Main definitions

* `leveragePoint`, `leverageContribution`.

## Main results

* `poissonDeviance_example`: a zero cell with fitted mean `3` contributes `6`, and the count `2`
  fitted exactly contributes `0`.
* `multinomialDeviance_example`: the counts `(1, 3)` out of `4` have deviance `0` at the
  probabilities `(1/4, 3/4)` and a positive deviance at `(1/2, 1/2)`.
* `binomialDeviance_multinomial_example`: the binomial deviance of `1` event out of `4` at
  `1/4` is `0`.
* `sum_competingRiskProb_example`: the hazards `1` and `2` over the time `1`.
* `probitCategoryProb_example`: three ordered categories under the standard normal
  distribution function.
* `devianceInformationCriterion_example`, `effectiveParameters_normalContribution_example`: a
  posterior concentrated at `θ = 1` and the contributions `θ²` and `(3 - θ)²` give the leverages
  `0` and the criterion `5`.
* `multiArm_example`: in a three arm trial the coefficient is `1/2`, not `1/3`, and the residual
  variance is `3/4` of `τ²`.
* `poissonDeviance_unitDeviance_example`, `competingRiskProb_pos_example`.

## References

* S. Dias, A. J. Sutton, A. E. Ades and N. J. Welton, *Evidence synthesis for decision making 2:
  a generalized linear modeling framework for pairwise and network meta-analysis of randomized
  controlled trials*, Medical Decision Making 33 (2013) 607 to 617.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Real Matrix MeasureTheory ProbabilityTheory

/-- **Zero cell and exact fit.** -/
theorem poissonDeviance_example : poissonDeviance 0 3 = 6 ∧ poissonDeviance 2 2 = 0 := by
  refine ⟨by rw [poissonDeviance_zero]; norm_num, ?_⟩
  exact (poissonDeviance_eq_zero_iff (by norm_num) (by norm_num)).2 rfl

/-- **Observed and wrong proportions.** -/
theorem multinomialDeviance_example :
    multinomialDeviance 4 ![1, 3] ![1 / 4, 3 / 4] = 0 ∧
      0 < multinomialDeviance 4 ![1, 3] ![1 / 2, 1 / 2] := by
  have hr0 : ∀ m, 0 ≤ (![1, 3] : Fin 2 → ℝ) m := fun m => by fin_cases m <;> norm_num
  have hr : ∑ m, (![1, 3] : Fin 2 → ℝ) m = 4 := by norm_num [Fin.sum_univ_two]
  refine ⟨(multinomialDeviance_eq_zero_iff (by norm_num) hr0
    (fun m => by fin_cases m <;> norm_num) (by norm_num [Fin.sum_univ_two]) hr).2
    fun m => by fin_cases m <;> norm_num, ?_⟩
  have hp : ∀ m, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) m := fun m => by fin_cases m <;> norm_num
  have hp1 : ∑ m, (![1 / 2, 1 / 2] : Fin 2 → ℝ) m = 1 := by norm_num [Fin.sum_univ_two]
  refine (multinomialDeviance_nonneg (by norm_num) hr0 hp hp1 hr).lt_of_ne fun h => ?_
  have := ((multinomialDeviance_eq_zero_iff (by norm_num) hr0 hp hp1 hr).1 h.symm) 0
  norm_num at this

/-- **Two cells**: one event out of `4` at the probability `1/4`. -/
theorem binomialDeviance_multinomial_example : binomialDeviance 4 1 (1 / 4) = 0 := by
  rw [binomialDeviance_eq_multinomialDeviance]
  refine (multinomialDeviance_eq_zero_iff (by norm_num) (fun m => by fin_cases m <;> norm_num)
    (fun m => by fin_cases m <;> norm_num) (by norm_num [Fin.sum_univ_two])
    (by norm_num [Fin.sum_univ_two])).2 fun m => by fin_cases m <;> norm_num

/-- **Competing risks** with hazards `1` and `2` over the time `1`: the probabilities
`(1 - e^{-3}) / 3`, `2 (1 - e^{-3}) / 3` and `e^{-3}` sum to `1`. -/
theorem sum_competingRiskProb_example :
    competingRiskProb ![1, 2] 1 0 = (1 - exp (-3)) / 3 ∧
      ∑ m, competingRiskProb ![(1 : ℝ), 2] 1 m + noEventProb ![1, 2] 1 = 1 := by
  refine ⟨?_, sum_competingRiskProb_add (by norm_num [Fin.sum_univ_two]) 1⟩
  simp only [competingRiskProb, Fin.sum_univ_two]
  norm_num
  ring

/-- **Three ordered categories** under the standard normal distribution function `Φ` with cutoffs
`c₁ = 0 ≤ c₂ = 1`: the probabilities are nonnegative, sum to `1`, and do not change under a
common shift by `2`; the lowest category has probability `Φ(-θ)` and the highest `1 - Φ(1 - θ)`.
-/
theorem probitCategoryProb_example (θ : ℝ) :
    (∀ j, 0 ≤ probitCategoryProb (cdf (gaussianReal 0 1)) (fun i => (i : ℝ) - 1) 2 θ j) ∧
      ∑ j ∈ Finset.range 3, probitCategoryProb (cdf (gaussianReal 0 1)) (fun i => (i : ℝ) - 1)
        2 θ j = 1 ∧
      probitCategoryProb (cdf (gaussianReal 0 1)) (fun i => (i : ℝ) - 1 + 2) 2 (θ + 2) 1 =
        probitCategoryProb (cdf (gaussianReal 0 1)) (fun i => (i : ℝ) - 1) 2 θ 1 ∧
      probitCategoryProb (cdf (gaussianReal 0 1)) (fun i => (i : ℝ) - 1) 2 θ 0 =
        cdf (gaussianReal 0 1) (-θ) ∧
      probitCategoryProb (cdf (gaussianReal 0 1)) (fun i => (i : ℝ) - 1) 2 θ 2 =
        1 - cdf (gaussianReal 0 1) (1 - θ) :=
  ⟨probitCategoryProb_nonneg (monotone_cdf _) (cdf_nonneg _) (cdf_le_one _)
      (fun a b h => by simpa using (Nat.cast_le (α := ℝ)).2 h) 2 θ,
    sum_probitCategoryProb _ _ 2 θ, probitCategoryProb_add _ _ 2 θ 2 1,
    by norm_num [probitCategoryProb, probitCumulative],
    by norm_num [probitCategoryProb, probitCumulative]⟩

/-- The point `θ = 1` in one dimension. -/
noncomputable def leveragePoint : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => 1

/-- The contributions `θ²` and `(3 - θ)²`. -/
noncomputable def leverageContribution (a : Fin 2) (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (![0, 3] a - θ 0) ^ 2

/-- **A concentrated posterior**: the leverages vanish and the criterion is `1 + 4 = 5`. -/
theorem devianceInformationCriterion_example :
    devianceInformationCriterion (Measure.dirac leveragePoint)
      (fun θ => ∑ a, leverageContribution a θ) = 5 := by
  have hD : ∀ a, Integrable (leverageContribution a) (Measure.dirac leveragePoint) :=
    fun a => integrable_dirac (by simp)
  rw [(devianceInformationCriterion_sum_sq_add hD (fun a θ => sq_nonneg _) (fun _ => 1)
    fun _ => Or.inl rfl).2]
  simp [Fin.sum_univ_two, posteriorMeanDeviance, effectiveParameters, posteriorMean,
    leverageContribution, leveragePoint]
  norm_num

/-- **The normal leverage at a concentrated posterior** is `0 / v = 0`. -/
theorem effectiveParameters_normalContribution_example :
    effectiveParameters (Measure.dirac leveragePoint)
      (fun θ : EuclideanSpace ℝ (Fin 1) => (3 - θ 0) ^ 2 / 2) = 0 := by
  rw [effectiveParameters_normalContribution 0 (memLp_dirac (by simp)) 3 two_pos,
    variance_dirac,
    zero_div]

/-- **Three arm trial**: one previous effect, `m = 1`. The coefficient `1/2` solves the normal
equations and `1/3` does not; the residual variance is `3/4`, `k / (2 (k - 1))` at `k = 3`,
both from the formula and from the quadratic form. -/
theorem multiArm_example :
    (((1 / 2 : ℝ) • (1 + onesMatrix (Fin 1))) *ᵥ (fun _ => 1 / 2) = fun _ => 1 / 2) ∧
      (((1 / 2 : ℝ) • (1 + onesMatrix (Fin 1))) *ᵥ (fun _ => 1 / 3) ≠ fun _ => 1 / 2) ∧
      conditionalVariance (1 / 2) (fun _ : Fin 1 => (1 / 2 : ℝ)) = 3 / 4 ∧
      2 * (1 / 2) - 2 * ((fun _ : Fin 1 => (1 / 2 : ℝ)) ⬝ᵥ fun _ => 1 / 2) +
          (fun _ : Fin 1 => (1 / 2 : ℝ)) ⬝ᵥ (((1 / 2 : ℝ) • (1 + onesMatrix (Fin 1))) *ᵥ
            fun _ => 1 / 2) = 3 / 4 := by
  have h := smul_one_add_onesMatrix_mulVec_eq_const_iff (m := Fin 1) (c := 1 / 2) (by norm_num)
  have hcv : conditionalVariance (1 / 2) (fun _ : Fin 1 => (1 / 2 : ℝ)) = 3 / 4 := by
    have := conditionalVariance_multiArm (m := Fin 1) 1
    norm_num at this ⊢
    exact this
  refine ⟨(h _).2 (by norm_num), fun h3 => ?_, hcv, ?_⟩
  · have := congrFun ((h _).1 h3) 0
    norm_num at this
  · rw [residualVariance_eq_conditionalVariance ((h _).2 (by norm_num)), hcv]

/-- **The Poisson deviance is the unit deviance of the log link**: at `y = 2` and `μ = 1` it is
`4 log 2 - 2`, nonnegative, and equal to the unit deviance. -/
theorem poissonDeviance_unitDeviance_example :
    poissonDeviance 2 1 = 4 * Real.log 2 - 2 ∧ 0 ≤ poissonDeviance 2 1 ∧
      poissonDeviance 2 1 = GLM.unitDeviance exp Set.univ 2 1 :=
  ⟨by rw [poissonDeviance, div_one]; ring, poissonDeviance_nonneg (by norm_num) one_pos,
    poissonDeviance_eq_unitDeviance (by norm_num) one_pos⟩

/-- **Each cause is possible**: with hazards `1` and `2` over the time `1`, the second cause has
the positive probability `2 (1 - e^{-3}) / 3`. -/
theorem competingRiskProb_pos_example :
    competingRiskProb ![(1 : ℝ), 2] 1 1 = 2 * (1 - exp (-3)) / 3 ∧
      0 < competingRiskProb ![(1 : ℝ), 2] 1 1 := by
  refine ⟨?_, competingRiskProb_pos (fun l => by fin_cases l <;> norm_num) one_pos 1⟩
  simp only [competingRiskProb, Fin.sum_univ_two]
  norm_num
  ring

end NetworkMetaAnalysis

end CausalInference
