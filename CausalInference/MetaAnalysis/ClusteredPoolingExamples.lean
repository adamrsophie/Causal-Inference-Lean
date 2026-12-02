/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.ClusteredPooling

/-!
# Numerical examples of clustering in pooled patient data

## Main results

* `clusteredPooling_toy`: six patients in two trials of three, with treatment fractions `1/3`
  and `2/3` and trial intercepts `0` and `1`. For the outcome `α_{tr j} + 2 x_j` the slope that
  ignores clustering is `2 + 1/3`, the confounding by trial term of `lsSlope_trial_term` being
  `1/3`, while the slope with stratified intercepts is `2`.
* `clusteredPooling_balanced_toy`: two trials of two patients with treatment fraction `1/2` in
  both: the confounding term vanishes and the two slopes coincide for every outcome.
* `nicotineGum_riskDiff`: the two nicotine gum trials of Abo-Zaid et al. (2013). The pooled
  risk difference `85/672 - 89/948` lies below both trial risk differences.
* `nicotineGum_oddsRatio`: the pooled odds ratio `73015/52243 ∈ (1.39, 1.40)` lies below both
  trial odds ratios (above `1.71` and `5.31`), and its logarithm, the one step estimate that
  ignores clustering, lies in `(0.33, 0.34)`.
* `nicotineGum_twoStage`: the inverse variance weighted mean of the trial log odds ratios
  `0.538` (standard error `0.177`) and `1.670` (standard error `1.033`) lies in `(0.56, 0.58)`.

## References

* G. Abo-Zaid, B. Guo, J. J. Deeks, T. P. A. Debray, E. W. Steyerberg, K. G. M. Moons and
  R. D. Riley, Individual participant data meta-analyses should not ignore clustering, *Journal
  of Clinical Epidemiology* 66 (2013) 865 to 873, Table 3 and Table e3.
-/

@[expose] public section

namespace CausalInference

namespace ClusteredPooling

open BiasAnalysis.EcologicalBias EffectMeasure

/-- The trial of patient `j` among six: the first three are in trial `false`. -/
def toyTrial (j : Fin 6) : Bool := decide (3 ≤ (j : ℕ))

/-- Treatment indicators with fractions `1/3` and `2/3` in the two trials. -/
def toyX : Fin 6 → ℝ := ![1, 0, 0, 1, 1, 0]

/-- Trial intercepts `0` and `1`. -/
def toyAlpha (i : Bool) : ℝ := if i then 1 else 0

/-- **Confounding by trial in six patients.** The slope that ignores clustering is `2 + 1/3`, its
confounding term `1/3`; the slope with stratified intercepts is `2`. -/
theorem clusteredPooling_toy :
    lsSlope toyX (fun j => toyAlpha (toyTrial j)) = 1 / 3 ∧
      lsSlope toyX (fun j => toyAlpha (toyTrial j) + 2 * toyX j + 0) = 2 + 1 / 3 ∧
      withinSlope toyTrial toyX (fun j => 2 * toyX j + toyAlpha (toyTrial j)) = 2 := by
  have hS : ∑ k, (toyX k - grandMean toyX) ^ 2 = 3 / 2 := by
    simp [grandMean, toyX, Fin.sum_univ_six]; norm_num
  have hT : lsSlope toyX (fun j => toyAlpha (toyTrial j)) = 1 / 3 := by
    rw [lsSlope_eq_sum_mul, hS]
    simp [grandMean, toyX, toyAlpha, toyTrial, Fin.sum_univ_six]
    norm_num
  refine ⟨hT, ?_, ?_⟩
  · rw [lsSlope_eq_add_trial_terms toyX (fun _ => 0) toyAlpha 2 (by rw [hS]; norm_num), hT,
      lsSlope_const]
    norm_num
  · rw [withinSlope_add_trial toyX (fun j => 2 * toyX j) toyAlpha]
    refine withinSlope_const_mul_self toyX 2 fun h => ?_
    have hz : ∀ k, dev toyTrial toyX k = 0 := fun k => (pow_eq_zero_iff two_ne_zero).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (dev toyTrial toyX k)).1 h k
        (Finset.mem_univ _))
    have e0 := hz 0
    have e1 := hz 1
    unfold dev at e0 e1
    have h01 : toyTrial 1 = toyTrial 0 := rfl
    rw [h01] at e1
    have : toyX 0 = toyX 1 := by linarith
    simp [toyX] at this

/-- Treatment indicators with fraction `1/2` in both trials of four. -/
def toyBalancedX : Fin 4 → ℝ := ![1, 0, 1, 0]

/-- The trial of patient `j` among four: the first two are in trial `false`. -/
def toyBalancedTrial : Fin 4 → Bool := ![false, false, true, true]

/-- **Equal allocation removes the confounding term**: both trials allocate half, so the slope
that ignores clustering equals the slope with stratified intercepts
(`lsSlope_eq_withinSlope_of_balanced`), and the trial term vanishes. -/
theorem clusteredPooling_balanced_toy :
    lsSlope toyBalancedX (fun j => toyAlpha (toyBalancedTrial j)) = 0 ∧
      ∀ y, lsSlope toyBalancedX y = withinSlope toyBalancedTrial toyBalancedX y := by
  have hg : grandMean toyBalancedX = 1 / 2 := by
    simp [grandMean, toyBalancedX, Fin.sum_univ_four]; norm_num
  have hf : ({k | toyBalancedTrial k = false} : Finset (Fin 4)) = {0, 1} := by decide
  have ht : ({k | toyBalancedTrial k = true} : Finset (Fin 4)) = {2, 3} := by decide
  have hm : ∀ i, trialMean toyBalancedTrial toyBalancedX i = 1 / 2 := by
    intro i
    cases i
    · rw [trialMean, trialSize, hf]; norm_num [toyBalancedX]
    · rw [trialMean, trialSize, ht]; norm_num [toyBalancedX]
  have hbal : ∀ j, trialMean toyBalancedTrial toyBalancedX (toyBalancedTrial j) =
      grandMean toyBalancedX := fun j => by rw [hm, hg]
  exact ⟨(lsSlope_trial_eq_zero_iff toyBalancedX (by
      simp [grandMean, toyBalancedX, Fin.sum_univ_four]; norm_num)).2 hbal toyAlpha,
    lsSlope_eq_withinSlope_of_balanced hbal⟩

/-- **Nicotine gum, risk differences.** Trial 1: `64/402` quit with gum, `88/884` without;
trial 2: `21/270` and `1/64`. The pooled risks are `85/672` and `89/948`, and the pooled risk
difference lies below both trial risk differences. -/
theorem nicotineGum_riskDiff :
    pooledRisk ![1286, 334] ![402 / 1286, 270 / 334] ![64 / 402, 21 / 270] = 85 / 672 ∧
      pooledRisk ![1286, 334] ![884 / 1286, 64 / 334] ![88 / 884, 1 / 64] = 89 / 948 ∧
      riskDiff (85 / 672) (89 / 948) < riskDiff (64 / 402) (88 / 884) ∧
      riskDiff (85 / 672) (89 / 948) < riskDiff (21 / 270) (1 / 64) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [pooledRisk, riskDiff, Fin.sum_univ_two]

/-- **Nicotine gum, odds ratios.** The pooled odds ratio `73015/52243` lies in `(1.39, 1.40)`,
below the trial odds ratios (above `1.71` and above `5.31`); its logarithm lies in
`(0.33, 0.34)`. -/
theorem nicotineGum_oddsRatio :
    oddsRatio (85 / 672) (89 / 948) = 73015 / 52243 ∧
      (1.39 < (73015 / 52243 : ℝ) ∧ (73015 / 52243 : ℝ) < 1.40) ∧
      1.71 < oddsRatio (64 / 402) (88 / 884) ∧ 5.31 < oddsRatio (21 / 270) (1 / 64) ∧
      (0.33 < Real.log (73015 / 52243) ∧ Real.log (73015 / 52243) < 0.34) := by
  refine ⟨by norm_num [oddsRatio, odds], by norm_num, by norm_num [oddsRatio, odds],
    by norm_num [oddsRatio, odds], ?_, ?_⟩
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h := Real.exp_bound' (x := 0.33) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.quadratic_le_exp_of_nonneg (x := 0.34) (by norm_num)
    norm_num at h
    linarith

/-- **Nicotine gum, two stage estimate.** Inverse variance weighting of the trial log odds
ratios `0.538` and `1.670` with standard errors `0.177` and `1.033` gives a value in
`(0.56, 0.58)`. -/
theorem nicotineGum_twoStage :
    0.56 < MetaAnalysis.ivwEstimate ![0.177 ^ 2, 1.033 ^ 2] ![0.538, 1.670] ∧
      MetaAnalysis.ivwEstimate ![0.177 ^ 2, 1.033 ^ 2] ![0.538, 1.670] < 0.58 := by
  norm_num [MetaAnalysis.ivwEstimate, PopulationAdjustment.weightedMean, MetaAnalysis.ivWeight,
    Fin.sum_univ_two]

end ClusteredPooling

end CausalInference
