/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Survival.PiecewiseExponentialPoisson

/-!
# The piecewise exponential model: numerical instances

Two intervals `(0, 1]` and `(1, ∞)` (cut points `c k = k`, `K = 2`) with rates `2` and `1`.

## Main results

* `cumHazard_instance`: `H(3) = 2 · 1 + 1 · 2 = 4`, also as the integral of the step hazard.
* `hazard_instance`, `density_instance`: at `t = 3 / 2` the hazard is `1` and the derivative of
  the distribution function is `exp(-5 / 2)`.
* `law_instance`: `P(T > 3) = e⁻⁴`.
* `contribution_instance`: an event at `3 / 2` contributes `exp(-5 / 2)`.
* `sample_instance`: the sample `(1/2, event)`, `(3, censored)` has `D = (1, 0)`,
  `E = (3/2, 2)` and likelihood `2 e⁻⁵`.
* `poisson_instance`, `log_difference_instance`: the Poisson likelihood is the censored one
  times `3 / 2`; on the log scale the difference is `log (3 / 2)`.
* `mle_instance`, `mle_unique_instance`: `D = 3`, `E = 3 / 2` give the estimate `2`;
  `no_mle_instance`: `D = 0`, `E = 2` give no maximizer; `no_max_full_instance`.
* `offset_instance`, `offset_score_instance`: one cell with `d = 3`, `e = 3 / 2`; the
  intercept `log 2` solves the score equation and maximizes.
* `breslow_instance`: two subjects at risk throughout one interval of width `2`.
* `breslow_counterexample`: a subject censored inside the interval; the difference between the
  profile and the Breslow log likelihood is `-log 3 - 1` at `β = 0` and `-log(2e + 1)` at
  `β = 1`, so it depends on `β`.
* `logRank_instance`: two samples with one event each; the score at `0` is `1 / 2`.
* `first_failure_instance`: relative hazards `1` and `2`, constant baseline: `1 / 3`.
* `cox_table2_score`: Cox's Table 2, `n₁ - ∑ m A` lies between `10.25` and `10.26`.
* `ph_instance`, `interaction_instance`, `collapse_instance`, `stratified_instance`.

## References

* D. R. Cox, *Regression models and life-tables*, Journal of the Royal Statistical Society B 34
  (1972), Table 2.
* M. J. Crowther et al., BMC Medical Research Methodology 12 (2012).
-/

@[expose] public section

open Finset Set Real MeasureTheory Filter

namespace CausalInference

namespace Survival

namespace PiecewiseExponentialExamples

open PiecewiseExponential PiecewisePoisson ContinuousTime TimeGeneration

/-- The cut points `c k = k`. -/
noncomputable def cuts : ℕ → ℝ := fun k => k

/-- The rates `2` and `1`. -/
noncomputable def rates : ℕ → ℝ := fun k => 2 / (k + 1)

theorem range_two : Finset.range 2 = {0, 1} := by ext k; simp; omega

theorem isCutPoints_cuts : IsCutPoints cuts :=
  ⟨by simp [cuts], fun a b h => by simp only [cuts]; exact_mod_cast h⟩

theorem rates_pos : ∀ k < 2, 0 < rates k := fun k _ => by unfold rates; positivity

theorem expo_zero_three : expo cuts 2 0 3 = 1 := by norm_num [expo, cuts]

theorem expo_one_three : expo cuts 2 1 3 = 2 := by norm_num [expo, cuts]

theorem cumHazard_instance :
    stepCumHazard cuts 2 rates 3 = 4 ∧ cumHazard (stepHazard cuts 2 rates) 3 = 4 := by
  have h : stepCumHazard cuts 2 rates 3 = 4 := by
    simp only [stepCumHazard, Finset.sum_range_succ, Finset.sum_range_zero, expo_zero_three,
      expo_one_three, rates]
    norm_num
  exact ⟨h, by rw [← stepCumHazard_eq_cumHazard isCutPoints_cuts rates (by norm_num), h]⟩

theorem mem_one : (3 / 2 : ℝ) ∈ intervalSet cuts 2 1 :=
  mem_intervalSet.2 ⟨by norm_num [cuts], fun h => absurd h (by norm_num)⟩

theorem not_cut : ∀ j, (3 / 2 : ℝ) ≠ cuts j := by
  intro j h
  simp only [cuts] at h
  have h2 : (3 : ℝ) = 2 * j := by linarith
  have : (3 : ℕ) = 2 * j := by exact_mod_cast h2
  omega

theorem stepCumHazard_three_halves : stepCumHazard cuts 2 rates (3 / 2) = 5 / 2 := by
  simp only [stepCumHazard, Finset.sum_range_succ, Finset.sum_range_zero, rates]
  norm_num [expo, cuts]

theorem hazard_instance :
    curveHazard (expSurvival (stepCumHazard cuts 2 rates)) (3 / 2) = 1 := by
  rw [curveHazard_stepSurvival isCutPoints_cuts rates not_cut,
    stepHazard_of_mem isCutPoints_cuts rates (by norm_num) mem_one]
  norm_num [rates]

theorem density_instance :
    HasDerivAt (fun s => 1 - expSurvival (stepCumHazard cuts 2 rates) s) (exp (-(5 / 2)))
      (3 / 2) := by
  have h := hasDerivAt_stepDistribution isCutPoints_cuts rates not_cut (K := 2)
  rw [stepHazard_of_mem isCutPoints_cuts rates (by norm_num) mem_one, expSurvival,
    stepCumHazard_three_halves] at h
  convert h using 1
  norm_num [rates]

theorem law_instance :
    uniformLaw {u | 3 < genTime (stepCumHazard cuts 2 rates) 1 u} =
      ENNReal.ofReal (exp (-4)) := by
  rw [uniformLaw_stepTime_gt isCutPoints_cuts two_pos rates_pos (by norm_num),
    cumHazard_instance.1]

theorem not_mem_zero : (3 / 2 : ℝ) ∉ intervalSet cuts 2 0 := fun h => by
  have := (mem_intervalSet.1 h).2 (by norm_num); norm_num [cuts] at this

theorem contribution_instance :
    NetworkMetaRegression.censoredContribution (stepDensity cuts 2 rates)
      (fun s => exp (-stepCumHazard cuts 2 rates s)) (3 / 2) true = exp (-(5 / 2)) := by
  rw [censoredContribution_step isCutPoints_cuts two_pos rates (by norm_num)]
  rw [range_two, Finset.prod_pair zero_ne_one]
  rw [eventCount_of_notMem not_mem_zero, eventCount_of_mem mem_one, ← stepCumHazard_three_halves]
  simp only [stepCumHazard, Finset.sum_range_succ, Finset.sum_range_zero, rates]
  norm_num [expo, cuts]
  rw [← exp_add]; norm_num

/-- The sample `(1/2, event)`, `(3, censored)`. -/
noncomputable def sample : Fin 2 → ℝ × Bool := ![(1 / 2, true), (3, false)]

theorem half_mem_zero : (1 / 2 : ℝ) ∈ intervalSet cuts 2 0 :=
  mem_intervalSet.2 ⟨by norm_num [cuts], fun _ => by norm_num [cuts]⟩

theorem half_not_mem_one : (1 / 2 : ℝ) ∉ intervalSet cuts 2 1 := fun h => by
  have := (mem_intervalSet.1 h).1; norm_num [cuts] at this

theorem sample_events : totalEvents cuts 2 sample 0 = 1 ∧ totalEvents cuts 2 sample 1 = 0 := by
  simp only [totalEvents, Fin.sum_univ_two, sample, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [eventCount_of_mem half_mem_zero, eventCount_false, eventCount_of_notMem half_not_mem_one,
    eventCount_false]
  exact ⟨rfl, rfl⟩

theorem sample_expo : totalExpo cuts 2 sample 0 = 3 / 2 ∧ totalExpo cuts 2 sample 1 = 2 := by
  constructor <;> norm_num [totalExpo, sample, expo, cuts, Fin.sum_univ_two]

theorem sample_instance :
    ∏ i, NetworkMetaRegression.censoredContribution (stepDensity cuts 2 rates)
        (fun s => exp (-stepCumHazard cuts 2 rates s)) (sample i).1 (sample i).2 =
      2 * exp (-5) := by
  rw [prod_censoredContribution_step isCutPoints_cuts two_pos rates sample
    (fun i => by fin_cases i <;> norm_num [sample])]
  rw [range_two, Finset.prod_pair zero_ne_one, sample_events.1, sample_events.2,
    sample_expo.1, sample_expo.2]
  norm_num [rates]
  rw [mul_assoc, ← exp_add]; norm_num

/-- The totals of `sample` as functions of the interval. -/
noncomputable def expoTot : ℕ → ℝ := fun k => if k = 0 then 3 / 2 else 2

def eventsTot : ℕ → ℕ := fun k => if k = 0 then 1 else 0

theorem poisson_instance :
    ∏ k ∈ range 2, poissonLik (expoTot k * rates k) (eventsTot k) =
      pwLik (range 2) rates eventsTot expoTot * (3 / 2) := by
  rw [prod_poissonLik]
  norm_num [Finset.prod_range_succ, expoTot, eventsTot]

theorem log_difference_instance :
    log (∏ k ∈ range 2, poissonLik (expoTot k * rates k) (eventsTot k)) -
        log (pwLik (range 2) rates eventsTot expoTot) = log (3 / 2) := by
  rw [log_prod_poissonLik_sub (range 2) _ (fun k hk => rates_pos k (Finset.mem_range.1 hk))
    (fun k _ => by unfold expoTot; split_ifs <;> norm_num)]
  norm_num [Finset.sum_range_succ, expoTot, eventsTot]

theorem mle_instance {x : ℝ} (hx : 0 < x) : pwLogLik 3 (3 / 2) x ≤ pwLogLik 3 (3 / 2) 2 := by
  have := pwLogLik_le (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 3 / 2) hx
  rwa [show (3 : ℝ) / (3 / 2) = 2 by norm_num] at this

theorem mle_unique_instance {x : ℝ} (hx : 0 < x) :
    pwLogLik 3 (3 / 2) x = pwLogLik 3 (3 / 2) 2 ↔ x = 2 := by
  have := pwLogLik_eq_max_iff (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 3 / 2) hx
  rwa [show (3 : ℝ) / (3 / 2) = 2 by norm_num] at this

theorem no_mle_instance : ¬ ∃ x, 0 < x ∧ ∀ y, 0 < y → pwLogLik 0 2 y ≤ pwLogLik 0 2 x := by
  rw [exists_max_iff le_rfl (by norm_num)]; norm_num

theorem no_max_full_instance (lam : Fin 2 → ℝ) (hlam : ∀ j, 0 < lam j) :
    ¬ ∀ lam' : Fin 2 → ℝ, (∀ j, 0 < lam' j) →
      ∑ j, pwLogLik (![3, 0] j) (![3 / 2, 2] j) (lam' j) ≤
        ∑ j, pwLogLik (![3, 0] j) (![3 / 2, 2] j) (lam j) :=
  not_isMaxOn_of_no_events univ _ _ (k := 1) (mem_univ _) (by simp) (by simp) lam hlam

/-- One cell: intercept only, `d = 3`, `e = 3 / 2`. -/
def designOne : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1

theorem offset_instance (β : Fin 1 → ℝ) :
    poissonOffsetLogLik designOne (fun _ => 3) (fun _ => 3 / 2) β =
      GLM.logLik exp id designOne (fun _ => 3 / 2) (fun _ => 3 / (3 / 2)) 1 β +
        (3 * log (3 / 2) - log 6) := by
  rw [poissonOffsetLogLik_eq designOne _ (fun _ => by norm_num)]
  simp [Nat.factorial]

theorem offset_score_instance :
    IsMaxOn (poissonOffsetLogLik designOne (fun _ => 3) (fun _ => 3 / 2)) univ
      (fun _ => log 2) := by
  rw [isMaxOn_poissonOffset_iff designOne _ (fun _ => by norm_num)]
  funext j
  simp [designOne, Matrix.mulVec, dotProduct, exp_log two_pos]

theorem offset_unique_instance {β : Fin 1 → ℝ}
    (hβ : designOne.transpose.mulVec
      (fun i => ((fun _ => 3 : Fin 1 → ℕ) i : ℝ) - 3 / 2 * exp ((designOne.mulVec β) i)) = 0) :
    β = fun _ => log 2 := by
  refine eq_of_poissonOffset_score (d := fun _ => 3) (e := fun _ => 3 / 2) ?_
    (fun _ => by norm_num) hβ ?_
  · intro a b h
    funext j; fin_cases j
    have := congrFun h 0
    simpa [designOne, Matrix.mulVec, dotProduct] using this
  · funext j
    simp [designOne, Matrix.mulVec, dotProduct, exp_log two_pos]

/-! ### Profile likelihood and Breslow -/

/-- Two subjects, one interval of width `2`, both at risk throughout; subject `0` has the event,
covariates `1` and `0`. -/
def dEv : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 1 else 0

def rAll : Fin 2 → Fin 1 → ℝ := fun _ _ => 1

def zCov : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0

theorem breslow_instance (β : ℝ) :
    profileLogLik dEv (fun i k => (fun _ => (2 : ℝ)) k * rAll i k) zCov β =
      breslowLogPL dEv rAll zCov β + (0 - 1 - log 2) := by
  rw [profileLogLik_eq_breslow dEv rAll zCov (fun _ => 2) (fun _ => two_pos)
    (fun _ _ => zero_le_one) (fun _ => ⟨0, one_pos⟩) (fun _ => by simp [dEv]) β]
  simp [dEv]

theorem breslow_value (β : ℝ) : breslowLogPL dEv rAll zCov β = β - log (exp β + 1) := by
  simp [breslowLogPL, dEv, rAll, zCov, Fin.sum_univ_two]

theorem profile_max_instance (lam : Fin 1 → ℝ) (hlam : ∀ k, 0 < lam k) :
    phLogLik dEv (fun i k => 2 * rAll i k) zCov 0 lam ≤
      profileLogLik dEv (fun i k => 2 * rAll i k) zCov 0 :=
  profileLogLik_isMaxOn _ _ _ 0 (fun _ => by simp [dEv]) (fun _ => by
    simp [riskSum, rAll]) hlam

theorem phLogLik_instance :
    phLogLik dEv (fun i k => 2 * rAll i k) zCov 0 (fun _ => 1) = -4 := by
  rw [phLogLik_eq_sum _ _ _ _ (fun _ => one_pos)]
  simp [dEv, rAll, zCov]
  norm_num

/-- The counterexample: subject `1` is censored at time `1`, inside the interval `(0, 2]` that
ends at the event time `2` of subject `0`. Exposures `2` and `1`; at the event time only subject
`0` is at risk. -/
def eCens : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 2 else 1

def rEvent : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 1 else 0

theorem profile_cens (β : ℝ) :
    profileLogLik dEv eCens zCov β = -log (2 * exp β + 1) - 1 + β := by
  have hpos : 0 < 2 * exp β + 1 := by positivity
  simp only [profileLogLik, phLogLik, pwLogLik, riskSum, dEv, eCens, zCov, Fin.sum_univ_two,
    Fin.sum_univ_one]
  norm_num
  exact mul_inv_cancel₀ hpos.ne'

theorem breslow_cens (β : ℝ) : breslowLogPL dEv rEvent zCov β = 0 := by
  simp [breslowLogPL, dEv, rEvent, zCov]

/-- **The hypothesis of `profileLogLik_eq_breslow` cannot be dropped.** With a subject censored
inside an interval, profile minus Breslow is `-log 3 - 1` at `β = 0` and `-log(2e + 1)` at
`β = 1`; these differ. -/
theorem breslow_counterexample :
    profileLogLik dEv eCens zCov 0 - breslowLogPL dEv rEvent zCov 0 ≠
      profileLogLik dEv eCens zCov 1 - breslowLogPL dEv rEvent zCov 1 := by
  rw [profile_cens, profile_cens, breslow_cens, breslow_cens]
  intro h
  have h1 : log (2 * exp 1 + 1) = log 3 + 1 := by
    simp only [exp_zero, mul_one] at h; norm_num at h; linarith
  have h2 : log (2 * exp 1 + 1) = log (3 * exp 1) := by
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]; exact h1
  have h3 := log_injOn_pos (by simp only [Set.mem_Ioi]; positivity)
    (by simp only [Set.mem_Ioi]; positivity) h2
  have : exp 1 = 1 := by linarith
  exact absurd this (by have := one_lt_exp_iff.2 one_pos; linarith)

theorem stratified_instance (β : ℝ) :
    ∑ _j ∈ ({0} : Finset ℕ), profileLogLik dEv (fun i k => 2 * rAll i k) zCov β =
      ∑ _j ∈ ({0} : Finset ℕ), breslowLogPL dEv rAll zCov β +
        ∑ _j ∈ ({0} : Finset ℕ), ∑ k, ((∑ i, dEv i k) * log (∑ i, dEv i k) - ∑ i, dEv i k -
          (∑ i, dEv i k) * log 2) :=
  stratified_profileLogLik_eq_breslow (n := 2) (m := 1) {0} (fun _ => dEv) (fun _ => rAll)
    (fun _ => zCov) (fun _ _ => 2) (fun _ _ => two_pos) (fun _ _ _ => zero_le_one)
    (fun _ _ => ⟨0, one_pos⟩) (fun _ _ => by simp [dEv]) β

theorem collapse_instance (η : Fin 2 → ℝ) :
    ∑ i : Fin 3, (![1, 0, 2] i * η (![0, 0, 1] i) - ![1, 2, 3] i * exp (η (![0, 0, 1] i))) =
      (1 * η 0 - 3 * exp (η 0)) + (2 * η 1 - 3 * exp (η 1)) := by
  rw [poissonKernel_collapse]
  simp [Fin.sum_univ_two, Finset.sum_filter, Fin.sum_univ_three]
  ring

/-! ### Cox -/

open StructuralNested.GTest in
theorem logRank_instance :
    HasDerivAt (coxLogPL ![((1 : ℝ), true)] ![((2 : ℝ), true)]) (1 / 2) 0 := by
  have h := hasDerivAt_coxLogPL ![((1 : ℝ), true)] ![((2 : ℝ), true)]
  convert h using 1
  have hT : eventTimes (times ![((1 : ℝ), true)]) (times ![((2 : ℝ), true)]) = {1, 2} := by
    ext x; simp [eventTimes, times]
  simp only [logRankC, weightedLogRankC, hT]
  rw [Finset.sum_pair (by norm_num)]
  simp [oeC, deathsC, atRiskC]
  norm_num

open ContinuousTime NetworkMetaRegression in
theorem first_failure_instance :
    ∫ t in Ioi 0, (![1, 2] : Fin 2 → ℝ) 0 * (fun _ => (1 : ℝ)) t *
        exp (-((![1, 2] : Fin 2 → ℝ) 0 * cumHazard (fun _ => (1 : ℝ)) t)) *
        ∏ j ∈ (univ : Finset (Fin 2)).erase 0,
          exp (-((![1, 2] : Fin 2 → ℝ) j * cumHazard (fun _ => (1 : ℝ)) t)) = 1 / 3 := by
  rw [integral_first_failure univ continuous_const (fun _ _ => zero_le_one) ?_ _ (mem_univ _)
    (by simp [Fin.sum_univ_two]; norm_num)]
  · simp [Fin.sum_univ_two]; norm_num
  · have : cumHazard (fun _ => (1 : ℝ)) = id := by funext t; simp [cumHazard]
    rw [this]; exact tendsto_id

/-- **Cox's Table 2**: `U(0) = n₁ - ∑ m A` with `n₁ = 21` and the seventeen distinct failure
times; the value lies between `10.25` and `10.26`. -/
theorem cox_table2_score :
    let A : List ℚ := [1/7, 2/9, 3/13, 3/14, 4/15, 4/16, 6/18, 8/21, 8/23, 12/28, 12/29, 12/33,
      14/35, 16/37, 17/38, 19/40, 21/42]
    let M : List ℚ := [2, 2, 1, 1, 1, 1, 2, 2, 1, 4, 1, 3, 2, 2, 1, 2, 2]
    41 / 4 < 21 - (List.zipWith (· * ·) M A).sum ∧ 21 - (List.zipWith (· * ·) M A).sum < 1026 / 100
    := by
  norm_num

theorem ph_instance (t : ℝ) :
    expSurvival (stepCumHazard cuts 2 fun k => 3 * rates k) t =
      phSurvival (stepCumHazard cuts 2 rates) (fun x : ℝ => x) 3 t :=
  congrFun (stepSurvival_mul_eq_phSurvival (K := 2) (c := cuts) rates (fun x : ℝ => x) 3) t

/-- The interaction `φ = (0, log 2)`: the hazard ratio doubles after time `1`. -/
noncomputable def phiInt : ℕ → ℝ := fun j => if j = 0 then 0 else log 2

theorem interaction_instance :
    stepHazard cuts 2 (fun j => rates j * exp (0 + phiInt j)) (3 / 2) /
      stepHazard cuts 2 rates (3 / 2) = 2 := by
  rw [stepHazard_ratio_interaction isCutPoints_cuts 0 _ (by norm_num) (by norm_num [rates])
    mem_one]
  simp [phiInt, exp_log two_pos]

theorem non_ph_instance :
    ¬ (stepHazard cuts 2 (fun j => rates j * exp (0 + phiInt j)) (1 / 2) /
        stepHazard cuts 2 rates (1 / 2) =
      stepHazard cuts 2 (fun j => rates j * exp (0 + phiInt j)) (3 / 2) /
        stepHazard cuts 2 rates (3 / 2)) := by
  rw [stepHazard_ratio_const_iff isCutPoints_cuts 0 _ (j := 0) (k := 1) (by norm_num)
    (by norm_num) (by norm_num [rates]) (by norm_num [rates]) half_mem_zero mem_one]
  simp only [phiInt, ↓reduceIte, one_ne_zero]
  exact (log_pos one_lt_two).ne

end PiecewiseExponentialExamples

end Survival

end CausalInference
