/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.EcologicalBias
public import CausalInference.MetaAnalysis.CommonEffect
public import CausalInference.Measures.Aggregation

/-!
# Clustering of patients within trials in a one step analysis of pooled data

Patients `j : ι` belong to trials `tr j : I`, with covariate (for instance the treatment
indicator) `x j` and outcome `y j`. A one step analysis that ignores the clustering fits a
single line to all patients: its slope is `lsSlope x y`. The analysis that accounts for the
clustering gives every trial its own intercept: its slope is the pooled within-trial slope
`withinSlope tr x y` (`BiasAnalysis.EcologicalBias.feRSS_le`).

## Main definitions

* `grandMean x`: the mean of `x` over all patients.
* `trialSxx`, `trialSxy`, `trialSlope`: the within-trial sums of squares and products and the
  within-trial slope `Sxy_i / Sxx_i` of a single trial.
* `pooledRisk n w p`: the risk in one arm of the pooled data, with trial sizes `n`, arm
  fractions `w` and trial risks `p`.

## Main results

* `lsSlope_eq_add_trial_terms`: under the outcome model `y_j = α_{tr j} + β x_j + e_j` the
  slope that ignores the clustering is `β + lsSlope x (α ∘ tr) + lsSlope x e`, and
  `lsSlope_trial_term` gives the confounding by trial term
  `∑ᵢ αᵢ nᵢ (x̄ᵢ - x̄) / Sxx`. `integral_lsSlope_trial_effect` takes the mean over errors of
  mean zero.
* `lsSlope_trial_eq_zero_iff`: the confounding term vanishes for every set of trial intercepts
  exactly when every trial has the overall covariate mean (equal allocation ratios); it
  vanishes for equal intercepts (`lsSlope_const`).
* `withinSlope_eq_ivwEstimate`: with a common residual variance `σ²`, the slope with stratified
  intercepts equals the two stage fixed effect estimate, the inverse variance weighted mean of
  the trial slopes with variances `σ² / Sxx_i`; `ivPooledVariance_within` and
  `variance_withinSlope` show that both have variance `σ² / ∑ Sxx_i`.
* `lsSlope_eq_withinSlope_of_balanced`, `pooledRSS_eq_of_balanced`: with equal covariate means
  in every trial the two slopes coincide, and the residual sum of squares of the line that
  ignores clustering exceeds that of the stratified model by the between-trial sum of squares
  `B = ∑ⱼ (ȳ_{tr j} - ȳ)²`; `residualVariance_le_iff_of_balanced` compares the two
  residual variance estimates, hence the two standard errors.
* `pooledRisk_eq_standardizedRisk`, `pooled_oddsRatio_mem_Ioo`: with a common allocation ratio
  the pooled risks are standardized risks, so a common odds ratio `ψ > 1` within trials with
  varying baseline risks gives a pooled odds ratio strictly between `1` and `ψ`
  (non-collapsibility, `Measures.Aggregation`).

## References

* G. Abo-Zaid, B. Guo, J. J. Deeks, T. P. A. Debray, E. W. Steyerberg, K. G. M. Moons and
  R. D. Riley, Individual participant data meta-analyses should not ignore clustering, *Journal
  of Clinical Epidemiology* 66 (2013) 865 to 873.
-/

@[expose] public section

namespace CausalInference

namespace ClusteredPooling

open MeasureTheory ProbabilityTheory Finset BiasAnalysis.EcologicalBias EffectMeasure

variable {ι I : Type*} [Fintype ι] [Fintype I] [DecidableEq I] {tr : ι → I}

/-! ### The slope that ignores clustering -/

/-- The mean of `x` over all patients. -/
noncomputable def grandMean (x : ι → ℝ) : ℝ := (∑ k, x k) / Fintype.card ι

omit [Fintype I] [DecidableEq I] in
theorem sum_sub_grandMean (x : ι → ℝ) : ∑ j, (x j - grandMean x) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, grandMean, Finset.card_univ]
  by_cases h : (Fintype.card ι : ℝ) = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by exact_mod_cast h)
    simp
  · field_simp
    ring

omit [Fintype I] [DecidableEq I] in
/-- The slope that ignores clustering is linear in the outcome:
`lsSlope x y = ∑ⱼ (x_j - x̄) / Sxx · y_j`. -/
theorem lsSlope_eq_sum_mul (x y : ι → ℝ) :
    lsSlope x y = ∑ j, (x j - grandMean x) / (∑ k, (x k - grandMean x) ^ 2) * y j := by
  have h : ∑ j, (x j - grandMean x) * (y j - grandMean y) = ∑ j, (x j - grandMean x) * y j := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [show ∀ j, (x j - grandMean x) * (y j - grandMean y) - (x j - grandMean x) * y j =
      -grandMean y * (x j - grandMean x) from fun j => by ring]
    rw [← Finset.mul_sum, sum_sub_grandMean, mul_zero]
  change (∑ j, (x j - grandMean x) * (y j - grandMean y)) / ∑ k, (x k - grandMean x) ^ 2 = _
  rw [h, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by rw [div_mul_eq_mul_div]

omit [Fintype I] in
/-- The sum of `x` over trial `i` is `nᵢ x̄ᵢ`. -/
theorem sum_trial_eq (x : ι → ℝ) (i : I) :
    ∑ j with tr j = i, x j = (trialSize tr i : ℝ) * trialMean tr x i := by
  by_cases hn : (trialSize tr i : ℝ) = 0
  · have h0 : ({j | tr j = i} : Finset ι) = ∅ := by
      rw [← Finset.card_eq_zero]; exact_mod_cast hn
    rw [h0, hn]; simp
  · rw [trialMean, mul_div_cancel₀ _ hn]

/-- The sum `∑ⱼ (x_j - x̄) α_{tr j}` collected by trial. -/
theorem sum_sub_grandMean_mul_trial (x : ι → ℝ) (α : I → ℝ) :
    ∑ j, (x j - grandMean x) * α (tr j) =
      ∑ i, α i * ((trialSize tr i : ℝ) * (trialMean tr x i - grandMean x)) := by
  rw [← Finset.sum_fiberwise Finset.univ tr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl (g := fun k => α i * (x k - grandMean x)) fun k hk => by
    rw [(Finset.mem_filter.1 hk).2]; ring, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, sum_trial_eq]
  unfold trialSize
  ring

/-- **The confounding by trial term.** The slope of a trial-level quantity `α (tr j)` on `x`
is `∑ᵢ αᵢ nᵢ (x̄ᵢ - x̄) / Sxx`. -/
theorem lsSlope_trial_term (x : ι → ℝ) (α : I → ℝ) :
    lsSlope x (fun j => α (tr j)) = (∑ i, α i * ((trialSize tr i : ℝ) *
      (trialMean tr x i - grandMean x))) / ∑ k, (x k - grandMean x) ^ 2 := by
  rw [lsSlope_eq_sum_mul]
  simp only [div_mul_eq_mul_div]
  rw [← Finset.sum_div, sum_sub_grandMean_mul_trial]

omit [Fintype I] [DecidableEq I] in
/-- The slope of the covariate on itself is `1` when the covariate is not constant. -/
theorem lsSlope_self (x : ι → ℝ) (hS : ∑ k, (x k - grandMean x) ^ 2 ≠ 0) : lsSlope x x = 1 := by
  change (∑ j, (x j - grandMean x) * (x j - grandMean x)) / ∑ k, (x k - grandMean x) ^ 2 = 1
  simp only [← pow_two]
  exact div_self hS

omit [Fintype I] [DecidableEq I] in
/-- The slope is additive in the outcome. -/
theorem lsSlope_add (x y z : ι → ℝ) :
    lsSlope x (fun j => y j + z j) = lsSlope x y + lsSlope x z := by
  simp only [lsSlope_eq_sum_mul, mul_add, Finset.sum_add_distrib]

omit [Fintype I] [DecidableEq I] in
/-- The slope is homogeneous in the outcome. -/
theorem lsSlope_smul (x y : ι → ℝ) (c : ℝ) : lsSlope x (fun j => c * y j) = c * lsSlope x y := by
  simp only [lsSlope_eq_sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [Fintype I] [DecidableEq I] in
/-- The slope of a constant outcome is `0`. -/
theorem lsSlope_const (x : ι → ℝ) (c : ℝ) : lsSlope x (fun _ => c) = 0 := by
  simp only [lsSlope_eq_sum_mul, ← Finset.sum_mul, ← Finset.sum_div, sum_sub_grandMean,
    zero_div, zero_mul]

omit [Fintype I] [DecidableEq I] in
/-- **The slope that ignores clustering under trial-specific intercepts.** If
`y_j = α_{tr j} + β x_j + e_j` and the covariate is not constant, the slope of `y` on `x` that
ignores the trials is `β` plus the confounding by trial term plus the slope of the errors. -/
theorem lsSlope_eq_add_trial_terms (x e : ι → ℝ) (α : I → ℝ) (β : ℝ)
    (hS : ∑ k, (x k - grandMean x) ^ 2 ≠ 0) :
    lsSlope x (fun j => α (tr j) + β * x j + e j) =
      β + lsSlope x (fun j => α (tr j)) + lsSlope x e := by
  rw [lsSlope_add x (fun j => α (tr j) + β * x j) e, lsSlope_add, lsSlope_smul, lsSlope_self x hS]
  ring

omit [Fintype I] in
/-- **When ignoring clustering does not bias the slope.** If the covariate is not constant, the
confounding by trial term vanishes for every choice of trial intercepts exactly when every trial
has the overall covariate mean (for a treatment indicator: equal allocation ratios). -/
theorem lsSlope_trial_eq_zero_iff [Finite I] (x : ι → ℝ) (hS : ∑ k, (x k - grandMean x) ^ 2 ≠ 0) :
    (∀ α : I → ℝ, lsSlope x (fun j => α (tr j)) = 0) ↔
      ∀ j, trialMean tr x (tr j) = grandMean x := by
  have key : ∀ α : I → ℝ, lsSlope x (fun j => α (tr j)) =
      (∑ j, (x j - grandMean x) * α (tr j)) / ∑ k, (x k - grandMean x) ^ 2 := by
    intro α
    rw [lsSlope_eq_sum_mul]
    simp only [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
  -- `x_j - x̄ = dev x j + (x̄_{tr j} - x̄)` and deviations are orthogonal to trial terms
  have split : ∀ α : I → ℝ, ∑ j, (x j - grandMean x) * α (tr j) =
      ∑ j, (trialMean tr x (tr j) - grandMean x) * α (tr j) := by
    intro α
    have h0 := sum_dev_mul_trial (tr := tr) x α
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h0]
    exact Finset.sum_congr rfl fun j _ => by unfold dev; ring
  constructor
  · intro h
    have h1 := (key (fun i => trialMean tr x i - grandMean x)).symm.trans
      (h (fun i => trialMean tr x i - grandMean x))
    rw [div_eq_zero_iff, split (fun i => trialMean tr x i - grandMean x)] at h1
    rcases h1 with h1 | h1
    · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg
        (trialMean tr x (tr j) - grandMean x)).1 h1
      intro j
      exact sub_eq_zero.1 (mul_self_eq_zero.1 (hz j (Finset.mem_univ _)))
    · exact absurd h1 hS
  · intro h α
    rw [key, split]
    simp [h]

omit [Fintype I] [DecidableEq I] in
/-- **The mean of the slope that ignores clustering.** If the errors are integrable with mean
zero, the mean of the slope is `β` plus the confounding by trial term. -/
theorem integral_lsSlope_trial_effect {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (x : ι → ℝ) (e : ι → Ω → ℝ) (α : I → ℝ) (β : ℝ)
    (hS : ∑ k, (x k - grandMean x) ^ 2 ≠ 0) (he : ∀ j, Integrable (e j) P)
    (hmean : ∀ j, ∫ ω, e j ω ∂P = 0) :
    ∫ ω, lsSlope x (fun j => α (tr j) + β * x j + e j ω) ∂P =
      β + lsSlope x (fun j => α (tr j)) := by
  simp_rw [lsSlope_eq_add_trial_terms x _ α β hS, lsSlope_eq_sum_mul x (fun j => e j _)]
  rw [integral_add (integrable_const _), integral_const, MetaAnalysis.integral_sum_mul he hmean]
  · simp
  · exact MeasureTheory.integrable_finsetSum _ fun j _ => (he j).const_mul _

/-! ### Stratified intercepts and the two stage fixed effect estimate -/

/-- The within-trial sum of squares `Sxx_i = ∑_{j ∈ i} (x_j - x̄_i)²` of trial `i`. -/
noncomputable def trialSxx (tr : ι → I) (x : ι → ℝ) (i : I) : ℝ :=
  ∑ j with tr j = i, dev tr x j ^ 2

/-- The within-trial sum of products `Sxy_i = ∑_{j ∈ i} (x_j - x̄_i)(y_j - ȳ_i)` of trial `i`. -/
noncomputable def trialSxy (tr : ι → I) (x y : ι → ℝ) (i : I) : ℝ :=
  ∑ j with tr j = i, dev tr x j * dev tr y j

/-- The slope `Sxy_i / Sxx_i` estimated in trial `i` alone (the first stage). -/
noncomputable def trialSlope (tr : ι → I) (x y : ι → ℝ) (i : I) : ℝ :=
  trialSxy tr x y i / trialSxx tr x i

theorem sum_trialSxx (x : ι → ℝ) : ∑ i, trialSxx tr x i = ∑ j, dev tr x j ^ 2 :=
  Finset.sum_fiberwise Finset.univ tr _

theorem sum_trialSxy (x y : ι → ℝ) :
    ∑ i, trialSxy tr x y i = ∑ j, dev tr x j * dev tr y j :=
  Finset.sum_fiberwise Finset.univ tr _

/-- **Stratified intercepts give the two stage fixed effect estimate.** If every trial has
within-trial variation of the covariate (`Sxx_i > 0`) and the trial slopes are given the inverse
variance weights of a common residual variance `σ² ≠ 0` (variance `σ² / Sxx_i`), the inverse
variance weighted mean of the trial slopes is the slope of the model with a free intercept for
every trial. -/
theorem withinSlope_eq_ivwEstimate (x y : ι → ℝ) (hS : ∀ i, 0 < trialSxx tr x i) {σ : ℝ}
    (hσ : σ ≠ 0) :
    withinSlope tr x y =
      MetaAnalysis.ivwEstimate (fun i => σ ^ 2 / trialSxx tr x i) (trialSlope tr x y) := by
  unfold MetaAnalysis.ivwEstimate PopulationAdjustment.weightedMean MetaAnalysis.ivWeight
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have e1 : ∀ i, 1 / (σ ^ 2 / trialSxx tr x i) * trialSlope tr x y i =
      trialSxy tr x y i / σ ^ 2 := fun i => by
    unfold trialSlope; field_simp [(hS i).ne']
  have e2 : ∀ i, 1 / (σ ^ 2 / trialSxx tr x i) = trialSxx tr x i / σ ^ 2 := fun i => by
    field_simp [(hS i).ne']
  simp only [e1]
  simp only [e2, ← Finset.sum_div, sum_trialSxx, sum_trialSxy, withinSlope]
  rw [div_div_div_cancel_right₀ hσ2]

/-- **The variance of the two stage estimate**:
`1 / ∑ᵢ (Sxx_i / σ²) = σ² / ∑ⱼ (x_j - x̄_{tr j})²`. -/
theorem ivPooledVariance_within (x : ι → ℝ) (hS : ∀ i, 0 < trialSxx tr x i) {σ : ℝ}
    (hσ : σ ≠ 0) :
    1 / ∑ i, MetaAnalysis.ivWeight (fun i => σ ^ 2 / trialSxx tr x i) i =
      σ ^ 2 / ∑ j, dev tr x j ^ 2 := by
  unfold MetaAnalysis.ivWeight
  have e2 : ∀ i, 1 / (σ ^ 2 / trialSxx tr x i) = trialSxx tr x i / σ ^ 2 := fun i => by
    field_simp [(hS i).ne']
  simp only [e2, ← Finset.sum_div, sum_trialSxx]
  rw [one_div_div]

omit [Fintype I] in
/-- The slope with stratified intercepts is linear in the outcome:
`withinSlope tr x y = ∑ⱼ (x_j - x̄_{tr j}) / ∑ (x - x̄)² · y_j`. -/
theorem withinSlope_eq_sum_mul [Finite I] (x y : ι → ℝ) :
    withinSlope tr x y = ∑ j, dev tr x j / (∑ k, dev tr x k ^ 2) * y j := by
  have h : ∑ j, dev tr x j * dev tr y j = ∑ j, dev tr x j * y j := by
    have h0 := sum_dev_mul_trial (tr := tr) x (trialMean tr y)
    have e : ∑ j, dev tr x j * dev tr y j =
        ∑ j, dev tr x j * y j - ∑ j, dev tr x j * trialMean tr y (tr j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by unfold dev; ring
    rw [e, h0, sub_zero]
  rw [withinSlope, h, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by rw [div_mul_eq_mul_div]

omit [Fintype I] in
/-- **The variance of the slope with stratified intercepts.** For pairwise uncorrelated square
integrable outcomes of common variance `σ²`, the slope has variance `σ² / ∑ (x - x̄_{tr})²`, the
variance of the two stage estimate (`ivPooledVariance_within`). -/
theorem variance_withinSlope [Finite I] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (x : ι → ℝ) (Y : ι → Ω → ℝ) (hD : ∑ j, dev tr x j ^ 2 ≠ 0) {σ : ℝ}
    (hY : ∀ j, MemLp (Y j) 2 P) (hunc : ∀ j k, j ≠ k → cov[Y j, Y k; P] = 0)
    (hvar : ∀ j, Var[Y j; P] = σ ^ 2) :
    Var[fun ω => withinSlope tr x (fun j => Y j ω); P] = σ ^ 2 / ∑ j, dev tr x j ^ 2 := by
  simp_rw [withinSlope_eq_sum_mul]
  rw [MetaAnalysis.variance_sum_mul_of_uncorrelated hY hunc]
  simp only [hvar, div_pow, ← Finset.sum_mul, ← Finset.sum_div]
  field_simp

omit [Fintype I] in
/-- The slope with stratified intercepts of `c x` on `x` is `c`. -/
theorem withinSlope_const_mul_self [Finite I] (x : ι → ℝ) (c : ℝ)
    (hD : ∑ j, dev tr x j ^ 2 ≠ 0) : withinSlope tr x (fun j => c * x j) = c := by
  have h1 : withinSlope tr x x = 1 := by
    rw [withinSlope, ← div_self hD]
    exact congrArg (· / _) (Finset.sum_congr rfl fun j _ => (sq _).symm)
  rw [withinSlope_eq_sum_mul] at h1 ⊢
  have e : ∀ j, dev tr x j / (∑ k, dev tr x k ^ 2) * (c * x j) =
      c * (dev tr x j / (∑ k, dev tr x k ^ 2) * x j) := fun j => by ring
  simp only [e, ← Finset.mul_sum, h1, mul_one]

/-! ### Balanced allocation -/

omit [Fintype I] in
/-- With equal covariate means in every trial the deviations from the trial means are the
deviations from the overall mean. -/
theorem dev_eq_of_balanced {x : ι → ℝ} (hbal : ∀ j, trialMean tr x (tr j) = grandMean x)
    (j : ι) : dev tr x j = x j - grandMean x := by
  rw [dev, hbal]

omit [Fintype I] in
/-- **Equal allocation: the two slopes coincide.** If every trial has the overall covariate
mean, the slope that ignores clustering equals the slope with stratified intercepts. -/
theorem lsSlope_eq_withinSlope_of_balanced [Finite I] {x : ι → ℝ}
    (hbal : ∀ j, trialMean tr x (tr j) = grandMean x) (y : ι → ℝ) :
    lsSlope x y = withinSlope tr x y := by
  rw [lsSlope_eq_sum_mul, withinSlope_eq_sum_mul]
  simp only [dev_eq_of_balanced hbal]

omit [Fintype I] in
/-- **Equal allocation: the residual sums of squares.** If every trial has the overall covariate
mean, the residual sum of squares of the least squares line that ignores clustering is the
residual sum of squares of the model with stratified intercepts plus the between-trial sum of
squares `∑ⱼ (ȳ_{tr j} - ȳ)²`. -/
theorem pooledRSS_eq_of_balanced [Finite I] {x : ι → ℝ}
    (hbal : ∀ j, trialMean tr x (tr j) = grandMean x) (y : ι → ℝ) :
    ∑ j, (y j - lsIntercept x y - lsSlope x y * x j) ^ 2 =
      ∑ j, (dev tr y j - withinSlope tr x y * dev tr x j) ^ 2 +
        ∑ j, (trialMean tr y (tr j) - grandMean y) ^ 2 := by
  rw [← sum_sq_split x y (withinSlope tr x y) (fun _ => grandMean y)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lsSlope_eq_withinSlope_of_balanced hbal, dev_eq_of_balanced hbal]
  change (y j - ((∑ k, y k) / Fintype.card ι - lsSlope x y * grandMean x) -
    withinSlope tr x y * x j) ^ 2 = _
  rw [lsSlope_eq_withinSlope_of_balanced hbal]
  change _ = (y j - withinSlope tr x y * (x j - grandMean x) - (∑ k, y k) / Fintype.card ι) ^ 2
  ring

/-- **Comparing the residual variance estimates under equal allocation.** Let `n` patients in
`K` trials, `RSS_FE` the residual sum of squares of the model with stratified intercepts (on
`n - K - 1` degrees of freedom) and `B` the between-trial sum of squares, so that the line that
ignores clustering has residual sum of squares `RSS_FE + B` on `n - 2` degrees of freedom
(`pooledRSS_eq_of_balanced`). The two slopes and their covariate sums of squares coincide, so
the standard error that ignores clustering is at least the one that accounts for it exactly when
`(K - 1) RSS_FE ≤ (n - K - 1) B`. -/
theorem residualVariance_le_iff_of_balanced {n K RSS B : ℝ} (hK : 1 ≤ K) (hn : K + 1 < n) :
    RSS / (n - K - 1) ≤ (RSS + B) / (n - 2) ↔ (K - 1) * RSS ≤ (n - K - 1) * B := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-! ### Non-collapsibility of the odds ratio over trials -/

/-- The risk in one arm of the pooled data: trial `i` has `nᵢ` patients, a fraction `wᵢ` of them
in the arm, and risk `pᵢ` in the arm. -/
noncomputable def pooledRisk (n w p : I → ℝ) : ℝ :=
  (∑ i, n i * w i * p i) / ∑ i, n i * w i

omit [DecidableEq I] in
/-- **A common allocation ratio makes the pooled risk a standardized risk** with the trial size
shares `nᵢ / ∑ n` as weights. -/
theorem pooledRisk_eq_standardizedRisk {n p : I → ℝ} {c : ℝ} (hc : c ≠ 0) :
    pooledRisk n (fun _ => c) p = standardizedRisk (fun i => n i / ∑ k, n k) p := by
  unfold pooledRisk standardizedRisk
  rw [Finset.sum_div]
  by_cases h : ∑ k, n k = 0
  · simp [h, ← Finset.sum_mul]
  · simp only [← Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp

omit [DecidableEq I] in
/-- **Ignoring clustering attenuates a common odds ratio.** Suppose every trial allocates the
same fraction `t ∈ (0, 1)` of its `nᵢ > 0` patients to treatment, the trial risks lie in
`(0, 1)`, and the treated versus control odds ratio is a common `ψ > 1` in every trial. If the
control risks differ between two trials, the odds ratio of the pooled data lies strictly between
`1` and `ψ`. -/
theorem pooled_oddsRatio_mem_Ioo {n p₁ p₀ : I → ℝ} {t ψ : ℝ} (hn : ∀ i, 0 < n i) (ht0 : 0 < t)
    (ht1 : t < 1) (hψ : 1 < ψ) (h₁ : ∀ i, p₁ i < 1) (h0 : ∀ i, 0 < p₀ i) (h1 : ∀ i, p₀ i < 1)
    (hOR : ∀ i, oddsRatio (p₁ i) (p₀ i) = ψ) (hvar : ∃ i k, p₀ i ≠ p₀ k) :
    oddsRatio (pooledRisk n (fun _ => t) p₁) (pooledRisk n (fun _ => 1 - t) p₀) ∈
      Set.Ioo 1 ψ := by
  obtain ⟨i, k, hik⟩ := hvar
  have hN : 0 < ∑ k, n k := Finset.sum_pos (fun k _ => hn k) ⟨i, Finset.mem_univ _⟩
  have hw : IsWeights (fun i => n i / ∑ k, n k) :=
    ⟨fun i => div_nonneg (hn i).le hN.le, by rw [← Finset.sum_div, div_self hN.ne']⟩
  have hpos : ∀ i, 0 < n i / ∑ k, n k := fun i => div_pos (hn i) hN
  rw [pooledRisk_eq_standardizedRisk ht0.ne', pooledRisk_eq_standardizedRisk (by linarith)]
  exact oddsRatio_marginal_mem_Ioo_of_one_lt hw hψ (fun i _ => h₁ i) (fun i _ => h0 i)
    (fun i _ => h1 i) (fun i _ => hOR i) ⟨i, k, hpos i, hpos k, hik⟩

end ClusteredPooling

end CausalInference
