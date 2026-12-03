/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.GroupLevelRegression
public import CausalInference.BiasAnalysis.EcologicalInteraction
public import CausalInference.Measures.LinkScaleExamples

/-!
# Across trial regression of the marginal log odds ratio on a binary modifier

Every trial shares the same risks `r t x` in arm `t` and stratum `x` of a binary effect modifier;
trial `i` differs only in the proportion `pᵢ` of patients with the modifier. Its marginal risk in
arm `t` is `(1 - pᵢ) r t 0 + pᵢ r t 1` and its marginal log odds ratio is
`θ(pᵢ) = logit((1 - pᵢ) r 1 0 + pᵢ r 1 1) - logit((1 - pᵢ) r 0 0 + pᵢ r 0 1)`. Under the logistic
model `r t x = σ(α + γ x + t (δ + β x))` the within trial interaction on the log odds ratio scale
is `β` in every trial. The across trial regression of `θ(pᵢ)` on `pᵢ` does not recover `β`: the
odds ratio does not average over strata, so `θ` is not affine in `p`. On the risk difference
scale the marginal effect is affine in `p` and the across trial slope is the within trial
interaction exactly.

## Main definitions

* `armRisk r t p`, `marginalLogOddsRatio r p`, `marginalRiskDiff r p`.
* `stratumInteraction r`, `stratumRiskInteraction r`: the within trial interactions on the log
  odds ratio and on the risk difference scale.
* `logisticRisk α γ δ β`: the cell risks of the logistic model with interaction `β`.

## Main results

* `marginalLogOddsRatio_logisticRisk`: the formula for `θ(p)` under the logistic model, and
  `stratumInteraction_logisticRisk`: its within trial interaction is `β`.
* `marginalLogOddsRatio_one_sub_zero`: `θ(1) - θ(0)` is the within trial interaction.
* `logisticRisk_example`: the risks of the instance below come from the logistic model.
* `wlsSlope_two`: with two trials the weighted least squares slope is `(θ₂ - θ₁) / (p₂ - p₁)`.
* `wlsSlope_marginalRiskDiff`: on the risk difference scale the across trial slope, for any
  number of trials and any weights, is the within trial interaction.
* `slope_ne_interaction_example`: with risks `1/2, 2/3` (control) and `3/4, 2/3` (treated) the
  within trial interaction is `-log 3` and two trials with `p = 1/4, 3/4` have marginal odds
  ratios `385/169` and `33/25`, so the slope is `2 log (5577/9625) ≠ -log 3`.
* `slope_ne_zero_of_no_interaction_example`: no interaction (`β = 0`) and a nonzero slope.
* `slope_zero_of_interaction_example`: an interaction `β = log (11/9) ≠ 0` and two trials with
  equal marginal log odds ratios, so a zero slope.

## References

* J. A. Berlin, J. Santanna, C. H. Schmid, L. A. Szczech and H. I. Feldman, *Individual patient
  versus group level data meta-regressions for the investigation of treatment effect modifiers:
  ecological bias rears its ugly head*, Statistics in Medicine 21 (2002), 371 to 387.
-/

@[expose] public section

open Set Real

namespace CausalInference

namespace GroupLevelRegression

open EffectMeasure BiasAnalysis.BiasedEstimates

/-! ### Definitions -/

/-- The marginal risk `(1 - p) r t 0 + p r t 1` in arm `t` of a trial with a proportion `p` of
patients with the modifier. -/
noncomputable def armRisk (r : Bool → Bool → ℝ) (t : Bool) (p : ℝ) : ℝ :=
  (1 - p) * r t false + p * r t true

/-- The marginal log odds ratio `θ(p)` of a trial with a proportion `p` of patients with the
modifier. -/
noncomputable def marginalLogOddsRatio (r : Bool → Bool → ℝ) (p : ℝ) : ℝ :=
  logit (armRisk r true p) - logit (armRisk r false p)

/-- The marginal risk difference of a trial with a proportion `p` of patients with the
modifier. -/
noncomputable def marginalRiskDiff (r : Bool → Bool → ℝ) (p : ℝ) : ℝ :=
  armRisk r true p - armRisk r false p

/-- The within trial interaction on the log odds ratio scale: the log odds ratio in the stratum
with the modifier minus the log odds ratio in the stratum without it. -/
noncomputable def stratumInteraction (r : Bool → Bool → ℝ) : ℝ :=
  (logit (r true true) - logit (r false true)) - (logit (r true false) - logit (r false false))

/-- The within trial interaction on the risk difference scale. -/
def stratumRiskInteraction (r : Bool → Bool → ℝ) : ℝ :=
  (r true true - r false true) - (r true false - r false false)

/-- The cell risks `σ(α + γ x + t (δ + β x))` of the logistic model with a treatment by modifier
interaction `β`. -/
noncomputable def logisticRisk (α γ δ β : ℝ) (t x : Bool) : ℝ :=
  sigmoid (α + (if x then γ else 0) + (if t then δ + (if x then β else 0) else 0))

/-! ### General results -/

/-- **The marginal log odds ratio under the logistic model.**
`θ(p) = logit((1 - p) σ(α + δ) + p σ(α + γ + δ + β)) - logit((1 - p) σ(α) + p σ(α + γ))`, and
the within trial interaction is `β`. -/
theorem marginalLogOddsRatio_logisticRisk (α γ δ β p : ℝ) :
    marginalLogOddsRatio (logisticRisk α γ δ β) p =
      logit ((1 - p) * sigmoid (α + δ) + p * sigmoid (α + γ + δ + β)) -
        logit ((1 - p) * sigmoid α + p * sigmoid (α + γ)) := by
  simp only [marginalLogOddsRatio, armRisk, logisticRisk, Bool.false_eq_true, ↓reduceIte,
    add_zero]
  ring_nf

/-- Under the logistic model the within trial interaction is `β`. -/
theorem stratumInteraction_logisticRisk (α γ δ β : ℝ) :
    stratumInteraction (logisticRisk α γ δ β) = β := by
  simp only [stratumInteraction, logisticRisk, Bool.false_eq_true, ↓reduceIte, add_zero,
    logit_sigmoid]
  ring

/-- **The extreme trials recover the interaction.** The marginal log odds ratios of a trial with
no patient and of a trial with every patient having the modifier differ by the within trial
interaction. -/
theorem marginalLogOddsRatio_one_sub_zero (r : Bool → Bool → ℝ) :
    marginalLogOddsRatio r 1 - marginalLogOddsRatio r 0 = stratumInteraction r := by
  simp only [marginalLogOddsRatio, armRisk, stratumInteraction]
  norm_num

/-- **The slope through two trials.** With positive weights and distinct regressors, the
weighted least squares slope of two points is the slope of the line through them. -/
theorem wlsSlope_two (w x y : Fin 2 → ℝ) (hw0 : 0 < w 0) (hw1 : 0 < w 1) (hx : x 0 ≠ x 1) :
    wlsSlope w x y = (y 1 - y 0) / (x 1 - x 0) := by
  have hs : w 0 + w 1 ≠ 0 := by positivity
  have hd : x 1 - x 0 ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have e : ∀ z : Fin 2 → ℝ, z 0 - (w 0 * z 0 + w 1 * z 1) / (w 0 + w 1) =
      -(w 1 * (z 1 - z 0) / (w 0 + w 1)) ∧
      z 1 - (w 0 * z 0 + w 1 * z 1) / (w 0 + w 1) = w 0 * (z 1 - z 0) / (w 0 + w 1) := by
    intro z; constructor <;> field_simp <;> ring
  unfold wlsSlope wSxx wMean
  simp only [Fin.sum_univ_two]
  rw [(e x).1, (e x).2, (e y).1, (e y).2]
  have hden : w 0 * (-(w 1 * (x 1 - x 0) / (w 0 + w 1))) ^ 2 +
      w 1 * (w 0 * (x 1 - x 0) / (w 0 + w 1)) ^ 2 =
      w 0 * w 1 * (x 1 - x 0) ^ 2 / (w 0 + w 1) := by
    field_simp; ring
  rw [hden, div_eq_div_iff (by positivity) hd]
  field_simp
  ring

/-- The marginal risk difference is affine in the proportion `p`, with slope the within trial
interaction on the risk difference scale. -/
theorem marginalRiskDiff_eq (r : Bool → Bool → ℝ) (p : ℝ) :
    marginalRiskDiff r p =
      (r true false - r false false) + stratumRiskInteraction r * p := by
  simp only [marginalRiskDiff, armRisk, stratumRiskInteraction]
  ring

/-- **No ecological bias on the risk difference scale.** For any number of trials and any
weights with `∑ wᵢ ≠ 0` and `∑ wᵢ (pᵢ - p̄_w)² ≠ 0`, the weighted least squares slope of the
marginal risk differences on the trial proportions is the within trial interaction. -/
theorem wlsSlope_marginalRiskDiff {k : ℕ} (r : Bool → Bool → ℝ) {w p : Fin k → ℝ}
    (hw : ∑ i, w i ≠ 0) (hS : wSxx w p ≠ 0) :
    wlsSlope w p (fun i => marginalRiskDiff r (p i)) = stratumRiskInteraction r := by
  have h := BiasAnalysis.EcologicalBias.wlsSlope_affine_add hw hS
    (r true false - r false false) (stratumRiskInteraction r) (fun _ => 0)
  have h0 : wlsSlope w p (fun _ => (0 : ℝ)) = 0 := by
    simp [wlsSlope, wMean]
  simp only [add_zero, h0] at h
  rw [← h]
  congr 1
  funext i
  rw [marginalRiskDiff_eq]

lemma armRisk_mem_Ioo {r : Bool → Bool → ℝ} (hr : ∀ t x, r t x ∈ Ioo 0 1) (t : Bool) {p : ℝ}
    (hp : p ∈ Icc 0 1) : armRisk r t p ∈ Ioo 0 1 := by
  obtain ⟨h0, h1⟩ := hr t false
  obtain ⟨h2, h3⟩ := hr t true
  obtain ⟨hp0, hp1⟩ := hp
  unfold armRisk
  rcases le_total (r t false) (r t true) with hab | hab
  · constructor <;> nlinarith [mul_le_mul_of_nonneg_left hab hp0,
      mul_le_mul_of_nonneg_left hab (sub_nonneg.2 hp1)]
  · constructor <;> nlinarith [mul_le_mul_of_nonneg_left hab hp0,
      mul_le_mul_of_nonneg_left hab (sub_nonneg.2 hp1)]

lemma continuousOn_logit_comp {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s)
    (h : ∀ p ∈ s, f p ∈ Ioo 0 1) : ContinuousOn (fun p => logit (f p)) s := by
  simp only [logit_eq_log_div]
  refine ContinuousOn.log (hf.div (continuousOn_const.sub hf) fun p hp => ?_) fun p hp => ?_
  · linarith [(h p hp).2]
  · have := h p hp
    exact (div_pos this.1 (by linarith [this.2])).ne'

/-- The marginal log odds ratio is continuous in the proportion `p ∈ [0, 1]` when every cell
risk lies in `(0, 1)`. -/
theorem continuousOn_marginalLogOddsRatio {r : Bool → Bool → ℝ}
    (hr : ∀ t x, r t x ∈ Ioo 0 1) : ContinuousOn (marginalLogOddsRatio r) (Icc 0 1) := by
  have hc : ∀ t, ContinuousOn (armRisk r t) (Icc 0 1) := fun t => by
    unfold armRisk; fun_prop
  exact (continuousOn_logit_comp (hc true) fun p hp => armRisk_mem_Ioo hr true hp).sub
    (continuousOn_logit_comp (hc false) fun p hp => armRisk_mem_Ioo hr false hp)

/-! ### Instances -/

/-- The risks `1/2, 2/3` without and with the modifier in the control arm and `3/4, 2/3` in the
treated arm (odds `1, 2` and `3, 2`). -/
noncomputable def riskExample : Bool → Bool → ℝ :=
  fun t x => if t then (if x then 2 / 3 else 3 / 4) else (if x then 2 / 3 else 1 / 2)

lemma marginalLogOddsRatio_eq_log {r : Bool → Bool → ℝ} {p : ℝ}
    (h1 : armRisk r true p ∈ Ioo 0 1) (h0 : armRisk r false p ∈ Ioo 0 1) :
    marginalLogOddsRatio r p =
      Real.log (EffectMeasure.oddsRatio (armRisk r true p) (armRisk r false p)) :=
  logit_sub_logit h0.1 h0.2 h1.1 h1.2

/-- **Instance of the logistic slope.** The within trial interaction is `β = -log 3`; trials
with `p = 1/4` and `p = 3/4` have marginal odds ratios `385/169` and `33/25`; the slope through
them, `2 log (5577/9625)`, is not `-log 3`. -/
theorem slope_ne_interaction_example :
    stratumInteraction riskExample = -Real.log 3 ∧
      marginalLogOddsRatio riskExample (1 / 4) = Real.log (385 / 169) ∧
      marginalLogOddsRatio riskExample (3 / 4) = Real.log (33 / 25) ∧
      wlsSlope ![1, 1] ![1 / 4, 3 / 4]
          (fun i => marginalLogOddsRatio riskExample (![1 / 4, 3 / 4] i)) =
        2 * Real.log (5577 / 9625) ∧
      2 * Real.log (5577 / 9625) ≠ -Real.log 3 := by
  have hA : marginalLogOddsRatio riskExample (1 / 4) = Real.log (385 / 169) := by
    rw [marginalLogOddsRatio_eq_log (by norm_num [armRisk, riskExample])
      (by norm_num [armRisk, riskExample])]
    norm_num [armRisk, riskExample, EffectMeasure.oddsRatio, odds]
  have hB : marginalLogOddsRatio riskExample (3 / 4) = Real.log (33 / 25) := by
    rw [marginalLogOddsRatio_eq_log (by norm_num [armRisk, riskExample])
      (by norm_num [armRisk, riskExample])]
    norm_num [armRisk, riskExample, EffectMeasure.oddsRatio, odds]
  refine ⟨?_, hA, hB, ?_, ?_⟩
  · simp only [stratumInteraction, riskExample, ↓reduceIte, Bool.false_eq_true,
      logit_eq_log_div]
    norm_num
  · rw [wlsSlope_two _ _ _ (by norm_num) (by norm_num) (by norm_num)]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hA, hB, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
    ring
  · intro h
    have h' : Real.log ((5577 / 9625) ^ 2) = Real.log (1 / 3) := by
      rw [Real.log_pow, one_div, Real.log_inv]; push_cast; linarith
    have := Real.log_injOn_pos (by norm_num : ((5577 : ℝ) / 9625) ^ 2 ∈ Ioi 0)
      (by norm_num : (1 : ℝ) / 3 ∈ Ioi 0) h'
    norm_num at this

lemma sigmoid_log {a : ℝ} (ha : 0 < a) : sigmoid (Real.log a) = a / (1 + a) := by
  have h : Real.log a = logit (a / (1 + a)) := by
    rw [logit_eq_log_div]
    congr 1
    field_simp
    ring
  rw [h, sigmoid_logit (by positivity) (by rw [div_lt_one (by positivity)]; linarith)]

/-- **Instance of the logistic model.** The risks of `riskExample` are those of the logistic
model with `α = 0`, `γ = log 2`, `δ = log 3` and `β = -log 3`, so its within trial interaction is
`-log 3`; the marginal log odds ratio of the trial with `p = 1/4` given by the logistic formula is
`log (385/169)`; and the extreme trials have marginal log odds ratios `log 3` and `0`, which differ
by the interaction. -/
theorem logisticRisk_example :
    riskExample = logisticRisk 0 (Real.log 2) (Real.log 3) (-Real.log 3) ∧
      stratumInteraction riskExample = -Real.log 3 ∧
      logit ((1 - 1 / 4) * sigmoid (0 + Real.log 3) +
          1 / 4 * sigmoid (0 + Real.log 2 + Real.log 3 + -Real.log 3)) -
        logit ((1 - 1 / 4) * sigmoid 0 + 1 / 4 * sigmoid (0 + Real.log 2)) =
        Real.log (385 / 169) ∧
      marginalLogOddsRatio riskExample 0 = Real.log 3 ∧
      marginalLogOddsRatio riskExample 1 = 0 ∧
      marginalLogOddsRatio riskExample 1 - marginalLogOddsRatio riskExample 0 =
        stratumInteraction riskExample := by
  have hr : riskExample = logisticRisk 0 (Real.log 2) (Real.log 3) (-Real.log 3) := by
    funext t x
    cases t <;> cases x <;>
      simp only [riskExample, logisticRisk, Bool.false_eq_true, ↓reduceIte, add_zero,
        zero_add, add_neg_cancel, sigmoid_log (by norm_num : (0 : ℝ) < 2),
        sigmoid_log (by norm_num : (0 : ℝ) < 3), Real.sigmoid_zero] <;> norm_num
  have hI : stratumInteraction riskExample = -Real.log 3 := by
    rw [hr, stratumInteraction_logisticRisk]
  have h0 : marginalLogOddsRatio riskExample 0 = Real.log 3 := by
    rw [marginalLogOddsRatio_eq_log (by norm_num [armRisk, riskExample])
      (by norm_num [armRisk, riskExample])]
    norm_num [armRisk, riskExample, EffectMeasure.oddsRatio, odds]
  have h1 : marginalLogOddsRatio riskExample 1 = 0 := by
    rw [marginalLogOddsRatio_eq_log (by norm_num [armRisk, riskExample])
      (by norm_num [armRisk, riskExample])]
    norm_num [armRisk, riskExample, EffectMeasure.oddsRatio, odds]
  refine ⟨hr, hI, ?_, h0, h1, marginalLogOddsRatio_one_sub_zero riskExample⟩
  rw [← marginalLogOddsRatio_logisticRisk, ← hr, slope_ne_interaction_example.2.1]

/-- Odds `1, 2` in the control arm and `2, 4` in the treated arm: no interaction. -/
noncomputable def riskNoInteraction : Bool → Bool → ℝ :=
  fun t x => if t then (if x then 4 / 5 else 2 / 3) else (if x then 2 / 3 else 1 / 2)

/-- **No interaction, nonzero slope.** The within trial interaction is `0`, the trial without
the modifier has marginal odds ratio `2` and the trial with half its patients having it has
`55/28`, so the slope through them is `2 log (55/56) ≠ 0`. -/
theorem slope_ne_zero_of_no_interaction_example :
    stratumInteraction riskNoInteraction = 0 ∧
      wlsSlope ![1, 1] ![0, 1 / 2]
          (fun i => marginalLogOddsRatio riskNoInteraction (![0, 1 / 2] i)) =
        2 * Real.log (55 / 56) ∧ 2 * Real.log (55 / 56) ≠ 0 := by
  have hA : marginalLogOddsRatio riskNoInteraction 0 = Real.log 2 := by
    rw [marginalLogOddsRatio_eq_log (by norm_num [armRisk, riskNoInteraction])
      (by norm_num [armRisk, riskNoInteraction])]
    norm_num [armRisk, riskNoInteraction, EffectMeasure.oddsRatio, odds]
  have hB : marginalLogOddsRatio riskNoInteraction (1 / 2) = Real.log (55 / 28) := by
    rw [marginalLogOddsRatio_eq_log (by norm_num [armRisk, riskNoInteraction])
      (by norm_num [armRisk, riskNoInteraction])]
    norm_num [armRisk, riskNoInteraction, EffectMeasure.oddsRatio, odds]
  refine ⟨?_, ?_, ?_⟩
  · simp only [stratumInteraction, riskNoInteraction, ↓reduceIte, Bool.false_eq_true,
      logit_eq_log_div]
    norm_num
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  · rw [wlsSlope_two _ _ _ (by norm_num) (by norm_num) (by norm_num)]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hA, hB, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
    ring
  · exact mul_ne_zero two_ne_zero (Real.log_neg (by norm_num) (by norm_num)).ne

/-- Odds `1, 9` in the control arm and `9, 99` in the treated arm: interaction `log (11/9)`. -/
noncomputable def riskInteraction : Bool → Bool → ℝ :=
  fun t x => if t then (if x then 99 / 100 else 9 / 10) else (if x then 9 / 10 else 1 / 2)

/-- **An interaction and a zero slope.** The within trial interaction is `log (11/9) ≠ 0`, yet
some trial with a proportion `p ∈ [1/2, 1]` of patients with the modifier has the same marginal
log odds ratio `log 9` as the trial without the modifier, so the slope through the two trials is
zero. -/
theorem slope_zero_of_interaction_example :
    stratumInteraction riskInteraction = Real.log (11 / 9) ∧ Real.log (11 / 9) ≠ 0 ∧
      ∃ p ∈ Icc (1 / 2 : ℝ) 1,
        marginalLogOddsRatio riskInteraction p = marginalLogOddsRatio riskInteraction 0 ∧
        wlsSlope ![1, 1] ![0, p]
          (fun i => marginalLogOddsRatio riskInteraction (![0, p] i)) = 0 := by
  have hr : ∀ t x, riskInteraction t x ∈ Ioo 0 1 := by
    intro t x; cases t <;> cases x <;> norm_num [riskInteraction]
  have h0 : marginalLogOddsRatio riskInteraction 0 = Real.log 9 := by
    rw [marginalLogOddsRatio_eq_log (by norm_num [armRisk, riskInteraction])
      (by norm_num [armRisk, riskInteraction])]
    norm_num [armRisk, riskInteraction, EffectMeasure.oddsRatio, odds]
  have hh : marginalLogOddsRatio riskInteraction (1 / 2) = Real.log (81 / 11) := by
    rw [marginalLogOddsRatio_eq_log (by norm_num [armRisk, riskInteraction])
      (by norm_num [armRisk, riskInteraction])]
    norm_num [armRisk, riskInteraction, EffectMeasure.oddsRatio, odds]
  have h1 : marginalLogOddsRatio riskInteraction 1 = Real.log 11 := by
    rw [marginalLogOddsRatio_eq_log (by norm_num [armRisk, riskInteraction])
      (by norm_num [armRisk, riskInteraction])]
    norm_num [armRisk, riskInteraction, EffectMeasure.oddsRatio, odds]
  refine ⟨?_, (Real.log_pos (by norm_num)).ne', ?_⟩
  · simp only [stratumInteraction, riskInteraction, ↓reduceIte, Bool.false_eq_true,
      logit_eq_log_div]
    rw [show (99 / 100 : ℝ) / (1 - 99 / 100) = 9 * 11 by norm_num,
      show (9 / 10 : ℝ) / (1 - 9 / 10) = 9 by norm_num, show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by
      norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_one,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  · have hcont : ContinuousOn (marginalLogOddsRatio riskInteraction) (Icc (1 / 2) 1) :=
      (continuousOn_marginalLogOddsRatio hr).mono (Icc_subset_Icc (by norm_num) le_rfl)
    have hmem : Real.log 9 ∈ Icc (marginalLogOddsRatio riskInteraction (1 / 2))
        (marginalLogOddsRatio riskInteraction 1) := by
      rw [hh, h1]
      exact ⟨Real.log_le_log (by norm_num) (by norm_num),
        Real.log_le_log (by norm_num) (by norm_num)⟩
    obtain ⟨p, hp, hpv⟩ := intermediate_value_Icc (by norm_num) hcont hmem
    refine ⟨p, hp, hpv.trans h0.symm, ?_⟩
    rw [wlsSlope_two _ _ _ (by norm_num) (by norm_num) (by simp; linarith [hp.1])]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hpv, h0, sub_self, zero_div]

/-- **Instance of the risk difference result.** For the risks of `riskExample` and three trials
with `p = 1/4, 1/2, 3/4` and equal weights, the across trial slope of the marginal risk
differences is the within trial interaction `-1/4`. -/
theorem wlsSlope_marginalRiskDiff_example :
    wlsSlope ![1, 1, 1] ![1 / 4, 1 / 2, 3 / 4]
        (fun i => marginalRiskDiff riskExample (![1 / 4, 1 / 2, 3 / 4] i)) = -1 / 4 := by
  rw [wlsSlope_marginalRiskDiff riskExample (by simp [Fin.sum_univ_three]; norm_num)
    (by simp [wSxx, wMean, Fin.sum_univ_three]; norm_num)]
  norm_num [stratumRiskInteraction, riskExample]

end GroupLevelRegression

end CausalInference
