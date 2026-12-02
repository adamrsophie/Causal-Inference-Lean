/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelDevianceFamilies

/-!
# Worked examples for generalized linear models

**A logistic model for two groups.** Group `0` has `1` event in `4` trials and group `1` has `3`
events in `4` trials, entered as proportions `y = (1/4, 3/4)` with prior weights `w = (4, 4)` and
dispersion `1`. The design has an intercept and a group indicator, `X = [[1, 0], [1, 1]]`, and the
canonical (logit) link.

* The maximum likelihood coefficient is `β̂ = (-log 3, 2 log 3)`: the fitted probabilities are
  `σ(-log 3) = 1/4` and `σ(log 3) = 3/4`, the score vanishes (`twoGroup_score`), `β̂` maximizes the
  log likelihood (`twoGroup_isMaxOn`) and is the only maximizer (`twoGroup_eq_fit`).
* The working weights are `4 · (1/4) · (3/4) = 3/4`, so the expected information is
  `Xᵀ W X = [[3/2, 3/4], [3/4, 3/4]]`, equal to the observed information (`twoGroup_expInfo`), and
  `β̂` is a fixed point of the iteratively reweighted least squares step (`twoGroup_irlsStep`).
* The intercept-only model `X₀ = X A` with `A = (1, 0)ᵀ` is fitted at `β₀ = 0` (pooled
  probability `1/2`). Its deviance is `12 log 3 - 16 log 2` (`twoGroup_deviance_null`), the full
  model is saturated with deviance `0` (`twoGroup_deviance_fit`), and the log likelihood ratio is
  `6 log 3 - 8 log 2` (`twoGroup_logLik_ratio`).

**Unit deviances.** Poisson `d(2, 1) = 2 (2 log 2 - 1)` and `d(0, 3) = 6`; normal `d(3, 1) = 4`;
gamma `d(2, 1) = 2 (1 - log 2)`; Bernoulli `d(0, 1/2) = 2 log 2` and `d(1, 1/4) = 4 log 2`; and
the binomial deviance of `0` events in `4` trials at `p = 1/2` is `8 log 2`.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Matrix ExpDispersion

/-! ### The two group logistic model -/

/-- The design of two groups: an intercept and the indicator of group `1`. -/
def twoGroupDesign : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]

/-- The prior weights: `4` trials per group. -/
def twoGroupWeight : Fin 2 → ℝ := ![4, 4]

/-- The observed proportions `1/4` and `3/4`. -/
noncomputable def twoGroupResponse : Fin 2 → ℝ := ![1 / 4, 3 / 4]

/-- The maximum likelihood coefficient `(-log 3, 2 log 3)`. -/
noncomputable def twoGroupFit : Fin 2 → ℝ := ![-log 3, 2 * log 3]

theorem twoGroupDesign_mulVec_fit : twoGroupDesign *ᵥ twoGroupFit = ![-log 3, log 3] := by
  ext i
  fin_cases i <;>
    simp [twoGroupDesign, twoGroupFit, mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem sigmoid_neg_log_three : sigmoid (-log 3) = 1 / 4 := by
  rw [sigmoid_def, neg_neg, exp_log (by norm_num)]
  norm_num

theorem sigmoid_log_three : sigmoid (log 3) = 3 / 4 := by
  rw [sigmoid_def, exp_neg, exp_log (by norm_num)]
  norm_num

theorem twoGroupDesign_injective : Function.Injective twoGroupDesign.mulVec := by
  intro u v h
  have h0 : u 0 = v 0 := by
    simpa [twoGroupDesign, mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
  have h1 : u 0 + u 1 = v 0 + v 1 := by
    simpa [twoGroupDesign, mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
  funext i
  fin_cases i
  · exact h0
  · simp only [Fin.mk_one, Fin.isValue]
    linarith

theorem twoGroup_admissible (β : Fin 2 → ℝ) : β ∈ admissible twoGroupDesign univ :=
  fun _ => mem_univ _

/-- **The canonical score vanishes at `β̂ = (-log 3, 2 log 3)`.** -/
theorem twoGroup_score :
    twoGroupDesignᵀ *ᵥ (fun i => twoGroupWeight i * (twoGroupResponse i -
      deriv bernoulliCumulant ((twoGroupDesign *ᵥ twoGroupFit) i))) = 0 := by
  rw [deriv_bernoulliCumulant, twoGroupDesign_mulVec_fit]
  ext j
  fin_cases j <;>
    simp [twoGroupDesign, twoGroupWeight, twoGroupResponse, mulVec, dotProduct,
      Fin.sum_univ_two, sigmoid_neg_log_three, sigmoid_log_three]

/-- **`β̂` maximizes the logistic log likelihood.** -/
theorem twoGroup_isMaxOn :
    IsMaxOn (logLik bernoulliCumulant id twoGroupDesign twoGroupWeight twoGroupResponse 1)
      (admissible twoGroupDesign univ) twoGroupFit :=
  isMaxOn_of_score_eq_zero isCumulantFunction_bernoulli twoGroupDesign
    (fun i => by fin_cases i <;> norm_num [twoGroupWeight]) twoGroupResponse one_pos
    (twoGroup_admissible _) twoGroup_score

theorem twoGroupWeight_pos (i : Fin 2) : 0 < twoGroupWeight i := by
  fin_cases i <;> norm_num [twoGroupWeight]

/-- **`β̂` is the only maximizer.** -/
theorem twoGroup_eq_fit {β : Fin 2 → ℝ}
    (hβ : IsMaxOn (logLik bernoulliCumulant id twoGroupDesign twoGroupWeight twoGroupResponse 1)
      (admissible twoGroupDesign univ) β) : β = twoGroupFit :=
  eq_of_isMaxOn_logLik isCumulantFunction_bernoulli twoGroupDesign_injective twoGroupWeight_pos
    twoGroupResponse one_pos (twoGroup_admissible _) (twoGroup_admissible _) hβ twoGroup_isMaxOn

/-- The maximizer solves the score equations (the converse direction). -/
example : twoGroupDesignᵀ *ᵥ (fun i => twoGroupWeight i * (twoGroupResponse i -
    deriv bernoulliCumulant ((twoGroupDesign *ᵥ twoGroupFit) i))) = 0 :=
  score_eq_zero_of_isMaxOn isCumulantFunction_bernoulli twoGroupDesign twoGroupWeight
    twoGroupResponse one_ne_zero (twoGroup_admissible _) twoGroup_isMaxOn

/-- The solution of the score equations is unique. -/
example {β : Fin 2 → ℝ} (hs : twoGroupDesignᵀ *ᵥ (fun i => twoGroupWeight i *
    (twoGroupResponse i - deriv bernoulliCumulant ((twoGroupDesign *ᵥ β) i))) = 0) :
    β = twoGroupFit :=
  eq_of_score_eq_zero isCumulantFunction_bernoulli twoGroupDesign_injective twoGroupWeight_pos
    twoGroupResponse (twoGroup_admissible _) (twoGroup_admissible _) hs twoGroup_score

/-- The log likelihood is strictly concave. -/
example : StrictConcaveOn ℝ (admissible twoGroupDesign univ)
    (logLik bernoulliCumulant id twoGroupDesign twoGroupWeight twoGroupResponse 1) :=
  strictConcaveOn_logLik isCumulantFunction_bernoulli twoGroupDesign_injective
    twoGroupWeight_pos twoGroupResponse one_pos

/-- The log likelihood ratio against `β = 0` is a weighted sum of Bregman divergences. -/
example : logLik bernoulliCumulant id twoGroupDesign twoGroupWeight twoGroupResponse 1
      twoGroupFit - logLik bernoulliCumulant id twoGroupDesign twoGroupWeight twoGroupResponse 1 0
    = ∑ i, twoGroupWeight i / 1 * bregman bernoulliCumulant ((twoGroupDesign *ᵥ 0) i)
      ((twoGroupDesign *ᵥ twoGroupFit) i) :=
  logLik_sub_eq_sum_bregman _ _ _ _ _ twoGroup_score 0

/-- The working weights at `β̂` are `3/4`. -/
theorem twoGroup_workWeight (i : Fin 2) :
    workWeight bernoulliCumulant id (fun _ => 1) twoGroupDesign twoGroupWeight 1 twoGroupFit i =
      3 / 4 := by
  rw [workWeight, deriv_deriv_bernoulliCumulant, twoGroupDesign_mulVec_fit]
  fin_cases i <;> norm_num [twoGroupWeight, sigmoid_neg_log_three, sigmoid_log_three]

/-- **The expected information at `β̂` is `[[3/2, 3/4], [3/4, 3/4]]`, equal to the observed
information.** -/
theorem twoGroup_expInfo :
    obsInfo bernoulliCumulant id (fun _ => 1) (fun _ => 0) twoGroupDesign twoGroupWeight
        twoGroupResponse 1 twoGroupFit =
      expInfo bernoulliCumulant id (fun _ => 1) twoGroupDesign twoGroupWeight 1 twoGroupFit ∧
    expInfo bernoulliCumulant id (fun _ => 1) twoGroupDesign twoGroupWeight 1 twoGroupFit =
      !![3 / 2, 3 / 4; 3 / 4, 3 / 4] := by
  refine ⟨obsInfo_canonical _ _ _ _ _ _, ?_⟩
  ext j k
  rw [expInfo_apply]
  simp only [Fin.sum_univ_two, twoGroup_workWeight]
  fin_cases j <;> fin_cases k <;> norm_num [twoGroupDesign]

theorem twoGroup_hasDerivAt_score (j k : Fin 2) :
    HasDerivAt (fun t => score bernoulliCumulant id (fun _ => 1) twoGroupDesign twoGroupWeight
        twoGroupResponse 1 (Function.update twoGroupFit k t) j)
      (-obsInfo bernoulliCumulant id (fun _ => 1) (fun _ => 0) twoGroupDesign twoGroupWeight
        twoGroupResponse 1 twoGroupFit j k) (twoGroupFit k) :=
  hasDerivAt_score isCumulantFunction_bernoulli _ _ _ _ (fun _ => mem_univ _)
    (fun _ => hasDerivAt_id _) (fun _ => hasDerivAt_const _ _) j k

theorem twoGroup_expInfo_isUnit (β : Fin 2 → ℝ) :
    IsUnit (expInfo bernoulliCumulant id (fun _ => 1) twoGroupDesign twoGroupWeight 1 β) :=
  (expInfo_posDef _ _ _ _ _ _ twoGroupDesign_injective
    (workWeight_pos isCumulantFunction_bernoulli _ twoGroupWeight_pos one_pos
      (fun _ => mem_univ _) fun _ => one_ne_zero)).isUnit

/-- The score of the general form at `β̂` vanishes. -/
theorem twoGroup_score_general :
    score bernoulliCumulant id (fun _ => 1) twoGroupDesign twoGroupWeight twoGroupResponse 1
      twoGroupFit = 0 := by
  have := twoGroup_score
  funext j
  have hj := congrFun this j
  simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply] at hj
  simp only [score, id, mul_one, div_one, Pi.zero_apply]
  rw [← hj]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **`β̂` is a fixed point of the iteratively reweighted least squares step.** -/
theorem twoGroup_irlsStep :
    irlsStep bernoulliCumulant id (fun _ => 1) twoGroupDesign twoGroupWeight twoGroupResponse 1
      twoGroupFit = twoGroupFit :=
  (irlsStep_eq_self_iff isCumulantFunction_bernoulli _ _ _ _ (fun _ => mem_univ _)
    (fun _ => one_ne_zero) (twoGroup_expInfo_isUnit _)).2 twoGroup_score_general

/-- A fixed point solves the score equations. -/
example : score bernoulliCumulant id (fun _ => 1) twoGroupDesign twoGroupWeight twoGroupResponse 1
    twoGroupFit = 0 :=
  score_eq_zero_of_irlsStep_eq isCumulantFunction_bernoulli _ twoGroupDesign_injective
    twoGroupWeight_pos one_pos (fun _ => mem_univ _) (fun _ => one_ne_zero) twoGroup_irlsStep

/-- The step from `β = 0` is the Fisher scoring step. -/
example : irlsStep bernoulliCumulant id (fun _ => 1) twoGroupDesign twoGroupWeight
      twoGroupResponse 1 0 =
    0 + (expInfo bernoulliCumulant id (fun _ => 1) twoGroupDesign twoGroupWeight 1 0)⁻¹ *ᵥ
      score bernoulliCumulant id (fun _ => 1) twoGroupDesign twoGroupWeight twoGroupResponse 1 0 :=
  irlsStep_eq_fisherScoring isCumulantFunction_bernoulli _ _ _ _ (fun _ => mem_univ _)
    (fun _ => one_ne_zero) (twoGroup_expInfo_isUnit _)

/-- The score is the derivative of the log likelihood, and vanishes at the maximizer. -/
example (j : Fin 2) :
    HasDerivAt (fun t => logLik bernoulliCumulant id twoGroupDesign twoGroupWeight
      twoGroupResponse 1 (Function.update twoGroupFit j t))
      (score bernoulliCumulant id (fun _ => 1) twoGroupDesign twoGroupWeight twoGroupResponse 1
        twoGroupFit j) (twoGroupFit j) :=
  hasDerivAt_logLik isCumulantFunction_bernoulli _ _ _ _ (fun _ => mem_univ _)
    (fun _ => hasDerivAt_id _) j

example (j : Fin 2) : score bernoulliCumulant id (fun _ => 1) twoGroupDesign twoGroupWeight
    twoGroupResponse 1 twoGroupFit j = 0 :=
  score_eq_zero_of_isLocalMax isCumulantFunction_bernoulli _ _ _ _ (fun _ => mem_univ _)
    (fun _ => hasDerivAt_id _)
    (twoGroup_isMaxOn.isLocalMax ((isOpen_admissible _ isOpen_univ).mem_nhds
      (twoGroup_admissible _))) j

example (j : Fin 2) :
    HasDerivAt (fun t => logLik bernoulliCumulant id twoGroupDesign twoGroupWeight
      twoGroupResponse 1 (Function.update twoGroupFit j t))
      ((twoGroupDesignᵀ *ᵥ fun i => twoGroupWeight i * (twoGroupResponse i -
        deriv bernoulliCumulant ((twoGroupDesign *ᵥ twoGroupFit) i))) j / 1) (twoGroupFit j) :=
  hasDerivAt_logLik_canonical isCumulantFunction_bernoulli _ _ _ _ (fun _ => mem_univ _) j

/-- With the logit link written as the canonical link of the mean `σ(η)`, the link form of the
score is the canonical one. -/
example (j : Fin 2) :
    linkScore (varianceFunction bernoulliCumulant univ) (deriv bernoulliCumulant)
        (fun μ => (varianceFunction bernoulliCumulant univ μ)⁻¹) twoGroupDesign twoGroupWeight
        twoGroupResponse 1 twoGroupFit j =
      (twoGroupDesignᵀ *ᵥ fun i => twoGroupWeight i * (twoGroupResponse i -
        deriv bernoulliCumulant ((twoGroupDesign *ᵥ twoGroupFit) i))) j / 1 :=
  linkScore_canonical isCumulantFunction_bernoulli _ _ _ _ (fun _ => mem_univ _) j

example : logLik bernoulliCumulant (canonicalLink bernoulliCumulant univ ∘ deriv bernoulliCumulant)
      twoGroupDesign twoGroupWeight twoGroupResponse 1 twoGroupFit =
    logLik bernoulliCumulant id twoGroupDesign twoGroupWeight twoGroupResponse 1 twoGroupFit :=
  logLik_canonicalLink_deriv isCumulantFunction_bernoulli _ _ _ _ (fun _ => mem_univ _)

/-- The concavity statement for convex `b` and nonnegative weights. -/
example : ConcaveOn ℝ (admissible twoGroupDesign univ)
    (logLik bernoulliCumulant id twoGroupDesign twoGroupWeight twoGroupResponse 1) :=
  concaveOn_logLik _ isCumulantFunction_bernoulli.strictConvexOn.convexOn
    (fun i => (twoGroupWeight_pos i).le) _ one_pos

/-! ### The expectation of the observed information -/

/-- **The observed information has expectation `Xᵀ W X`** when the responses are independent
members of the Bernoulli family with natural parameters `X β̂`. The second derivative input `h''`
is taken to be the constant `1`, so the observed information carries a residual term; its mean
is zero whatever this input is. -/
theorem twoGroup_integral_obsInfo (j k : Fin 2) :
    haveI : ∀ i, IsProbabilityMeasure
        (law bernoulliBase 1 ((twoGroupDesign *ᵥ twoGroupFit) i)) := fun _ =>
      isProbabilityMeasure_law bernoulliBase_ne_zero (by rw [natParamSet_bernoulliBase]; trivial)
    ∫ ω, obsInfo bernoulliCumulant id (fun _ => 1) (fun _ => 1) twoGroupDesign twoGroupWeight ω 1
        twoGroupFit j k ∂Measure.pi
          (fun i => law bernoulliBase 1 ((twoGroupDesign *ᵥ twoGroupFit) i)) =
      expInfo bernoulliCumulant id (fun _ => 1) twoGroupDesign twoGroupWeight 1 twoGroupFit
        j k := by
  have : ∀ i, IsProbabilityMeasure
      (law bernoulliBase 1 (id ((twoGroupDesign *ᵥ twoGroupFit) i))) := fun _ =>
    isProbabilityMeasure_law bernoulliBase_ne_zero (by rw [natParamSet_bernoulliBase]; trivial)
  exact integral_obsInfo_law (ν := fun _ => bernoulliBase) (ψ := fun _ => 1) _ id _ _ _ _ _ _
    (fun _ => one_ne_zero) (fun _ => by rw [natParamSet_bernoulliBase]; trivial)
    (fun _ => cumulant_bernoulliBase) j k

/-! ### Deviances of the two group model -/

/-- The intercept-only design `X₀ = X A` with `A = (1, 0)ᵀ`. -/
def twoGroupNullDesign : Matrix (Fin 2) (Fin 1) ℝ := fun _ _ => 1

theorem twoGroupNullDesign_eq : twoGroupNullDesign = twoGroupDesign * !![(1 : ℝ); 0] := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [twoGroupNullDesign, twoGroupDesign, Matrix.mul_apply, Fin.sum_univ_two]

theorem twoGroupNull_mulVec_zero : twoGroupNullDesign *ᵥ 0 = 0 := mulVec_zero _

/-- **The deviance of the intercept-only fit is `12 log 3 - 16 log 2`.** -/
theorem twoGroup_deviance_null :
    deviance bernoulliCumulant univ id twoGroupNullDesign twoGroupWeight twoGroupResponse 0 =
      12 * log 3 - 16 * log 2 := by
  have hh : (1 : ℝ) / 2 ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h1 : (1 : ℝ) / 4 ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h3 : (3 : ℝ) / 4 ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hs : sigmoid 0 = 1 / 2 := by rw [sigmoid_def]; norm_num
  simp only [deviance, twoGroupNull_mulVec_zero, Pi.zero_apply, id, deriv_bernoulliCumulant, hs,
    Fin.sum_univ_two]
  simp only [twoGroupResponse, twoGroupWeight, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [unitDeviance_bernoulli h1 hh, unitDeviance_bernoulli h3 hh]
  norm_num
  simp only [one_div, log_inv]
  rw [log_div (by norm_num) (by norm_num)]
  ring

/-- **The full two group model is saturated: its deviance at `β̂` is `0`.** -/
theorem twoGroup_deviance_fit :
    deviance bernoulliCumulant univ id twoGroupDesign twoGroupWeight twoGroupResponse
      twoGroupFit = 0 := by
  have hs : ∀ i, deriv bernoulliCumulant (id ((twoGroupDesign *ᵥ twoGroupFit) i)) =
      twoGroupResponse i := by
    intro i
    rw [deriv_bernoulliCumulant, twoGroupDesign_mulVec_fit]
    fin_cases i <;> simp [twoGroupResponse, sigmoid_neg_log_three, sigmoid_log_three]
  have hmem : ∀ i, twoGroupResponse i ∈ meanSpace bernoulliCumulant univ := by
    intro i
    rw [meanSpace_bernoulli]
    fin_cases i <;> norm_num [twoGroupResponse]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hs, (unitDeviance_eq_zero_iff isCumulantFunction_bernoulli (hmem i) (hmem i)).2 rfl,
    mul_zero]

/-- **The log likelihood ratio of the two group model against the intercept-only model is
`6 log 3 - 8 log 2`**, half the deviance difference. -/
theorem twoGroup_logLik_ratio :
    logLik bernoulliCumulant id twoGroupDesign twoGroupWeight twoGroupResponse 1 twoGroupFit -
      logLik bernoulliCumulant id twoGroupNullDesign twoGroupWeight twoGroupResponse 1 0 =
      6 * log 3 - 8 * log 2 := by
  have := deviance_sub_deviance isCumulantFunction_bernoulli id id twoGroupNullDesign
    twoGroupDesign twoGroupWeight twoGroupResponse one_ne_zero (β₀ := 0) (β₁ := twoGroupFit)
    (fun _ => mem_univ _) (fun _ => mem_univ _)
  rw [twoGroup_deviance_null, twoGroup_deviance_fit] at this
  linarith

/-- The nested comparison: the full model has the smaller deviance. -/
example : deviance bernoulliCumulant univ id twoGroupDesign twoGroupWeight twoGroupResponse
      twoGroupFit ≤
    deviance bernoulliCumulant univ id twoGroupNullDesign twoGroupWeight twoGroupResponse 0 :=
  deviance_le_of_nested isCumulantFunction_bernoulli twoGroupNullDesign_eq _ _ one_pos
    (fun _ => mem_univ _) (twoGroup_admissible _) twoGroup_isMaxOn

/-- The deviance as twice the drop from the saturated log likelihood. -/
example : deviance bernoulliCumulant univ id twoGroupDesign twoGroupWeight twoGroupResponse
      twoGroupFit =
    2 * 1 * (satLogLik bernoulliCumulant univ twoGroupWeight twoGroupResponse 1 -
      logLik bernoulliCumulant id twoGroupDesign twoGroupWeight twoGroupResponse 1 twoGroupFit) :=
  deviance_eq isCumulantFunction_bernoulli _ _ _ _ one_ne_zero (fun _ => mem_univ _)

theorem twoGroupResponse_mem (i : Fin 2) :
    twoGroupResponse i ∈ meanSpace bernoulliCumulant univ := by
  rw [meanSpace_bernoulli]
  fin_cases i <;> norm_num [twoGroupResponse]

theorem twoGroup_bddAbove (i : Fin 2) :
    BddAbove ((fun θ => twoGroupResponse i * θ - bernoulliCumulant θ) '' univ) :=
  (isGreatest_conjugate isCumulantFunction_bernoulli (twoGroupResponse_mem i)).bddAbove

example : logLik bernoulliCumulant id twoGroupNullDesign twoGroupWeight twoGroupResponse 1 0 ≤
    satLogLik bernoulliCumulant univ twoGroupWeight twoGroupResponse 1 :=
  logLik_le_satLogLik _ _ (fun i => (twoGroupWeight_pos i).le) _ one_pos twoGroup_bddAbove
    (fun _ => mem_univ _)

example : 0 ≤ deviance bernoulliCumulant univ id twoGroupNullDesign twoGroupWeight
    twoGroupResponse 0 :=
  deviance_nonneg _ _ (fun i => (twoGroupWeight_pos i).le) _ twoGroup_bddAbove
    (fun _ => mem_univ _)

/-- The saturated fit of the two proportions has deviance `0`. -/
example : deviance bernoulliCumulant univ id (1 : Matrix (Fin 2) (Fin 2) ℝ) twoGroupWeight
    twoGroupResponse (fun i => canonicalLink bernoulliCumulant univ (twoGroupResponse i)) = 0 :=
  deviance_saturated isCumulantFunction_bernoulli _ _ twoGroupResponse_mem

/-! ### A non-canonical link: Poisson with the identity link -/

/-- **The score in the link form for a Poisson count `3` at mean `2` under the identity link** is
`(3 - 2) / V(2) = 1/2`. -/
theorem poissonIdentity_linkScore :
    linkScore (varianceFunction exp univ) id (fun _ => 1) !![(1 : ℝ)] ![1] ![3] 1 ![2] 0 =
      1 / 2 := by
  simp [linkScore, mulVec, dotProduct, varianceFunction_poisson (two_pos : (0 : ℝ) < 2)]
  norm_num

example : HasDerivAt (fun t => logLik exp (canonicalLink exp univ ∘ id) !![(1 : ℝ)] ![1] ![3] 1
      (Function.update ![2] 0 t))
    (linkScore (varianceFunction exp univ) id (fun _ => 1) !![(1 : ℝ)] ![1] ![3] 1 ![2] 0)
    (![(2 : ℝ)] 0) := by
  refine hasDerivAt_logLik_link isCumulantFunction_poisson _ _ _ _ (fun i => ?_)
    (fun i => ?_) (fun _ => one_ne_zero) 0
  · rw [meanSpace_poisson]
    fin_cases i
    simp [mulVec, dotProduct]
  · rw [inv_one]
    exact hasDerivAt_id _

example : linkScore (varianceFunction exp univ) id (fun _ => 1) !![(1 : ℝ)] ![1] ![3] 1 ![2] =
    !![(1 : ℝ)]ᵀ *ᵥ fun i => ![1] i * (![3] i - id ((!![(1 : ℝ)] *ᵥ ![2]) i)) /
      (1 * varianceFunction exp univ (id ((!![(1 : ℝ)] *ᵥ ![2]) i)) * 1) :=
  linkScore_eq_mulVec _ _ _ _ _ _ _ _

/-! ### The likelihood of the population adjustment layer -/

/-- **One Bernoulli record `(c, 1)` at linear predictor `0` has log likelihood `-log 2`.** -/
theorem log_glmLikelihood_bernoulli_one :
    log (PopulationAdjustment.glmLikelihood (density bernoulliBase 1) (fun _ : Unit => ![1])
      ![((), 1)] ![0]) = -log 2 := by
  rw [log_glmLikelihood_density, logLik]
  simp [mulVec, dotProduct, cumulant_bernoulliBase, bernoulliCumulant]
  norm_num

/-! ### Unit deviances -/

theorem unitDeviance_poisson_two_one : unitDeviance exp univ 2 1 = 2 * (2 * log 2 - 1) := by
  rw [unitDeviance_poisson two_pos one_pos, div_one]
  ring

theorem unitDeviance_poisson_zero_three : unitDeviance exp univ 0 3 = 6 := by
  rw [unitDeviance_poisson_zero (by norm_num)]
  norm_num

theorem unitDeviance_normal_three_one : unitDeviance (fun θ : ℝ => θ ^ 2 / 2) univ 3 1 = 4 := by
  rw [unitDeviance_normal]
  norm_num

theorem unitDeviance_gamma_two_one : unitDeviance gammaCumulant (Iio 0) 2 1 = 2 * (1 - log 2) := by
  rw [unitDeviance_gamma two_pos one_pos, div_one]
  ring

theorem unitDeviance_bernoulli_zero_half :
    unitDeviance bernoulliCumulant univ 0 (1 / 2) = 2 * log 2 := by
  rw [unitDeviance_bernoulli_zero ⟨by norm_num, by norm_num⟩]
  norm_num
  rw [one_div, log_inv]
  ring

theorem unitDeviance_bernoulli_one_quarter :
    unitDeviance bernoulliCumulant univ 1 (1 / 4) = 4 * log 2 := by
  rw [unitDeviance_bernoulli_one ⟨by norm_num, by norm_num⟩, one_div, log_inv,
    show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  push_cast
  ring

/-- **The binomial deviance of `0` events in `4` trials at `p = 1/2` is `8 log 2`**, four times
the Bernoulli unit deviance at the response `0`. -/
theorem binomialDeviance_four_zero_half :
    NetworkMetaAnalysis.binomialDeviance 4 0 (1 / 2) = 8 * log 2 := by
  rw [binomialDeviance_eq_mul_unitDeviance (by norm_num) le_rfl (by norm_num)
    ⟨by norm_num, by norm_num⟩, zero_div, unitDeviance_bernoulli_zero_half]
  ring

/-- The Poisson unit deviance as twice the Bregman divergence of the conjugate
`μ ↦ μ log μ - μ` (`conjugate_poisson`), and as twice the Bregman divergence of `exp`. -/
example : unitDeviance exp univ 2 1 = 2 * bregman (conjugate exp univ) 2 1 :=
  unitDeviance_eq_bregman_conjugate isCumulantFunction_poisson
    (by rw [meanSpace_poisson]; norm_num) (by rw [meanSpace_poisson]; norm_num)

example : unitDeviance exp univ 2 1 = 2 * bregman exp (canonicalLink exp univ 1)
    (canonicalLink exp univ 2) :=
  unitDeviance_eq_bregman isCumulantFunction_poisson (by rw [meanSpace_poisson]; norm_num)

/-- The Poisson conjugate at `1` is `-1`, with derivative `log 1 = 0`. -/
theorem conjugate_poisson_one : conjugate exp univ 1 = -1 := by
  rw [conjugate, canonicalLink_poisson one_pos, log_one, exp_zero]
  ring

example : HasDerivAt (conjugate exp univ) (canonicalLink exp univ 1) 1 :=
  hasDerivAt_conjugate isCumulantFunction_poisson (by rw [meanSpace_poisson]; norm_num)

example : 0 ≤ unitDeviance exp univ 2 1 :=
  unitDeviance_nonneg isCumulantFunction_poisson (by rw [meanSpace_poisson]; norm_num)
    (by rw [meanSpace_poisson]; norm_num)

example : unitDeviance exp univ 2 2 = 0 :=
  (unitDeviance_eq_zero_iff isCumulantFunction_poisson (by rw [meanSpace_poisson]; norm_num)
    (by rw [meanSpace_poisson]; norm_num)).2 rfl

/-- At the boundary count `0` the Poisson saturated supremum is finite, so the deviance is
nonnegative. -/
example : 0 ≤ unitDeviance exp univ 0 3 :=
  unitDeviance_nonneg_of_bddAbove ⟨0, by
    rintro _ ⟨θ, -, rfl⟩
    simp only [zero_mul, zero_sub, neg_nonpos]
    exact (exp_pos θ).le⟩ (by rw [meanSpace_poisson]; norm_num)

/-- **The Bregman divergence of `exp` from `0` to `1` is `e - 2`**, and it is positive. -/
theorem bregman_exp_one_zero : bregman exp 1 0 = exp 1 - 2 := by
  rw [bregman, Real.deriv_exp, exp_zero]
  ring

example : 0 < exp 1 - 2 := by
  rw [← bregman_exp_one_zero]
  exact bregman_pos isCumulantFunction_poisson (mem_univ _) (mem_univ _) one_ne_zero

example : bregman exp 1 0 = 0 ↔ (1 : ℝ) = 0 :=
  bregman_eq_zero_iff isCumulantFunction_poisson (mem_univ _) (mem_univ _)

/-! ### Further instances of the general results -/

/-- The observed information at `β̂` as the expected information minus the residual term, for the
second derivative input `1`; the residual term vanishes since the fitted means are the responses.
-/
example (j k : Fin 2) :
    obsInfo bernoulliCumulant id (fun _ => 1) (fun _ => 1) twoGroupDesign twoGroupWeight
        twoGroupResponse 1 twoGroupFit j k =
      expInfo bernoulliCumulant id (fun _ => 1) twoGroupDesign twoGroupWeight 1 twoGroupFit j k -
        ∑ i, twoGroupDesign i j * twoGroupDesign i k * (twoGroupWeight i * (twoGroupResponse i -
          deriv bernoulliCumulant (id ((twoGroupDesign *ᵥ twoGroupFit) i))) * 1 / 1) :=
  obsInfo_eq _ _ _ _ _ _ _ _ _ j k

/-- The score at `β = 0` in working form. -/
example : score bernoulliCumulant id (fun _ => 1) twoGroupDesign twoGroupWeight twoGroupResponse 1
      0 =
    (twoGroupDesignᵀ * diagonal (workWeight bernoulliCumulant id (fun _ => 1) twoGroupDesign
      twoGroupWeight 1 0)) *ᵥ
      (workResponse bernoulliCumulant id (fun _ => 1) twoGroupDesign twoGroupResponse 0 -
        twoGroupDesign *ᵥ 0) :=
  score_eq_working isCumulantFunction_bernoulli _ _ _ _ (fun _ => mem_univ _)
    (fun _ => one_ne_zero)

example : IsMaxOn (logLik bernoulliCumulant id twoGroupDesign twoGroupWeight twoGroupResponse 1)
      (admissible twoGroupDesign univ) twoGroupFit ↔
    twoGroupDesignᵀ *ᵥ (fun i => twoGroupWeight i * (twoGroupResponse i -
      deriv bernoulliCumulant ((twoGroupDesign *ᵥ twoGroupFit) i))) = 0 :=
  isMaxOn_iff_score_eq_zero isCumulantFunction_bernoulli _ (fun i => (twoGroupWeight_pos i).le)
    _ one_pos (twoGroup_admissible _)

example : Convex ℝ (admissible twoGroupDesign (Iio (0 : ℝ))) :=
  convex_admissible _ (convex_Iio 0)

example : 0 ≤ bregman bernoulliCumulant 1 0 :=
  bregman_nonneg isCumulantFunction_bernoulli (mem_univ _) (mem_univ _)

example : bregman bernoulliCumulant 0 0 = 0 := bregman_self _ _

/-- The Poisson saturated term at `2` is the conjugate `2 log 2 - 2`. -/
theorem satTerm_poisson_two : satTerm exp univ 2 = 2 * log 2 - 2 := by
  rw [satTerm_eq_conjugate isCumulantFunction_poisson (by rw [meanSpace_poisson]; norm_num),
    conjugate_poisson two_pos]

example : unitDeviance exp univ 2 1 = 2 * (2 * (canonicalLink exp univ 2 -
    canonicalLink exp univ 1) - exp (canonicalLink exp univ 2) + exp (canonicalLink exp univ 1)) :=
  unitDeviance_eq isCumulantFunction_poisson (by rw [meanSpace_poisson]; norm_num)

end GLM

end CausalInference
