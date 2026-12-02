/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Survival.SurvivalTimeGeneration
public import CausalInference.NetworkMetaRegression.GeneralLikelihoodCensored

/-!
# The piecewise exponential model

Cut points `0 = c 0 < c 1 < ⋯` split follow-up into `K ≥ 1` intervals: the interval `k < K - 1`
is `(c k, c (k + 1)]`, and the last interval `K - 1` is `(c (K - 1), ∞)`. The hazard is the
constant `lam k` on interval `k`.

## Main definitions

* `IsCutPoints c`: `c 0 = 0` and `c` strictly increasing.
* `intervalSet c K k`: the interval `k`.
* `expo c K k t`: the person time spent in interval `k` by a subject followed up to `t`,
  `max 0 (min t (c (k + 1)) - c k)` (and `max 0 (t - c k)` for the last interval).
* `stepHazard c K lam t = ∑_k lam k 1{t ∈ interval k}`;
  `stepCumHazard c K lam t = ∑_k lam k · expo c K k t`.
* `eventCount c K k t δ`: `1` if the event is observed (`δ = true`) at a time in interval `k`.

## Main results

* `existsUnique_mem_intervalSet`: every `t > 0` lies in exactly one interval.
* `stepCumHazard_eq_cumHazard`: the closed form is the integral of the step hazard,
  `ContinuousTime.cumHazard`.
* `hasDerivAt_stepCumHazard`, `curveHazard_stepSurvival`: off the cut points the survival
  curve `exp(-H(t))` has hazard `stepHazard`; `hasDerivAt_stepDistribution`: the distribution
  function `1 - exp(-H(t))` has derivative (density) `h(t) exp(-H(t))` there.
* `isInvertibleCumHazard_step`: with positive rates the cumulative hazard is invertible, so by
  `TimeGeneration.uniformLaw_genTime_gt` the time `H⁻¹(-log U)` with `U` uniform is a law on
  `(0, ∞)` with survival `exp(-H(t))` (`uniformLaw_stepTime_gt`).
* `censoredContribution_step`: **the exact likelihood identity.** For an observation
  `(t, δ)` with `t > 0`, the censored likelihood contribution `f(t)^δ S(t)^(1 - δ)` of
  `NetworkMetaRegression.censoredContribution` equals
  `∏_k lam_k ^ d_k exp(-lam_k e_k)`, with `d_k` the event count and `e_k` the person time in
  interval `k`. `prod_censoredContribution_step` is the same for a sample, with the totals
  `D_k` and `E_k`.
* `stepCumHazard_mul`, `stepSurvival_mul_eq_phSurvival`: rates `ψ lam_k` in every interval
  give the proportional hazards model with the step baseline and hazard ratio `ψ`.
* `stepHazard_ratio_interaction`: with treated rates `lam_k exp(β + φ_k)` the hazard ratio
  in interval `k` is `exp(β + φ_k)`; `stepHazard_ratio_const_iff`: it is the same in two
  intervals iff the interactions `φ` agree there (proportional hazards fail exactly when the
  treatment by interval interaction is not constant).

## References

* T. R. Holford, *The analysis of rates and of survivorship using log-linear models*,
  Biometrics 36 (1980).
* N. Laird, D. Olivier, *Covariance analysis of censored survival data using log-linear
  analysis techniques*, Journal of the American Statistical Association 76 (1981).
* M. J. Crowther, R. D. Riley, J. A. Staessen, J. Wang, F. Gueyffier, P. C. Lambert,
  *Individual patient data meta-analysis of survival data using Poisson regression models*,
  BMC Medical Research Methodology 12 (2012), Equations (2), (7), (8) and (11).
-/

@[expose] public section

open Finset Set Function MeasureTheory Filter Topology

namespace CausalInference

namespace Survival

namespace PiecewiseExponential

open ContinuousTime TimeGeneration

/-- Cut points: `c 0 = 0` and `c` strictly increasing. -/
structure IsCutPoints (c : ℕ → ℝ) : Prop where
  zero : c 0 = 0
  strictMono : StrictMono c

variable {c : ℕ → ℝ} {K : ℕ}

theorem IsCutPoints.nonneg (hc : IsCutPoints c) (k : ℕ) : 0 ≤ c k := by
  rw [← hc.zero]; exact hc.strictMono.monotone (Nat.zero_le k)

/-- The interval `k`: `(c k, c (k + 1)]` for `k + 1 < K`, and `(c k, ∞)` for the last one. -/
def intervalSet (c : ℕ → ℝ) (K k : ℕ) : Set ℝ :=
  if k + 1 < K then Ioc (c k) (c (k + 1)) else Ioi (c k)

theorem measurableSet_intervalSet (c : ℕ → ℝ) (K k : ℕ) : MeasurableSet (intervalSet c K k) := by
  unfold intervalSet; split_ifs
  · exact measurableSet_Ioc
  · exact measurableSet_Ioi

theorem mem_intervalSet {k : ℕ} {t : ℝ} :
    t ∈ intervalSet c K k ↔ c k < t ∧ (k + 1 < K → t ≤ c (k + 1)) := by
  unfold intervalSet; split_ifs with h <;> simp [h]

/-- **The intervals partition `(0, ∞)`.** -/
theorem existsUnique_mem_intervalSet (hc : IsCutPoints c) (hK : 0 < K) {t : ℝ} (ht : 0 < t) :
    ∃! k, k < K ∧ t ∈ intervalSet c K k := by
  classical
  set S := (range K).filter fun j => c j < t
  have hS : S.Nonempty := ⟨0, by simp [S, hK, hc.zero, ht]⟩
  set k := S.max' hS
  have hk : k ∈ S := S.max'_mem hS
  simp only [S, mem_filter, Finset.mem_range] at hk
  refine ⟨k, ⟨hk.1, mem_intervalSet.2 ⟨hk.2, fun h1 => ?_⟩⟩, ?_⟩
  · by_contra hlt
    have : k + 1 ∈ S := by simp [S, h1, not_le.1 hlt]
    have := S.le_max' _ this
    omega
  · rintro j ⟨hj, hjt⟩
    have hk' := mem_intervalSet.1 (show t ∈ intervalSet c K k from
      mem_intervalSet.2 ⟨hk.2, fun h1 => by
        by_contra hlt
        have : k + 1 ∈ S := by simp [S, h1, not_le.1 hlt]
        have := S.le_max' _ this
        omega⟩)
    have hj' := mem_intervalSet.1 hjt
    rcases lt_trichotomy j k with h | h | h
    · have h1 := hj'.2 (by omega)
      have := hc.strictMono.monotone (show j + 1 ≤ k by omega)
      linarith [hk'.1]
    · exact h
    · have h1 := hk'.2 (by omega)
      have := hc.strictMono.monotone (show k + 1 ≤ j by omega)
      linarith [hj'.1]

/-- The person time in interval `k` of a subject followed up to `t`. -/
noncomputable def expo (c : ℕ → ℝ) (K k : ℕ) (t : ℝ) : ℝ :=
  if k + 1 < K then max 0 (min t (c (k + 1)) - c k) else max 0 (t - c k)

/-- The step hazard: `lam k` on interval `k`. -/
noncomputable def stepHazard (c : ℕ → ℝ) (K : ℕ) (lam : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ range K, (intervalSet c K k).indicator (fun _ => lam k) t

/-- The cumulative step hazard `∑_k lam k · expo c K k t`. -/
noncomputable def stepCumHazard (c : ℕ → ℝ) (K : ℕ) (lam : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ range K, lam k * expo c K k t

theorem expo_nonneg (k : ℕ) (t : ℝ) : 0 ≤ expo c K k t := by
  unfold expo; split_ifs <;> exact le_max_left _ _

theorem expo_monotone (k : ℕ) : Monotone (expo c K k) := by
  intro a b h
  unfold expo; split_ifs
  · exact max_le_max le_rfl (sub_le_sub_right (min_le_min_right _ h) _)
  · exact max_le_max le_rfl (sub_le_sub_right h _)

theorem continuous_expo (k : ℕ) : Continuous (expo c K k) := by
  unfold expo; split_ifs <;> fun_prop

theorem expo_of_nonpos (hc : IsCutPoints c) (k : ℕ) {t : ℝ} (ht : t ≤ 0) : expo c K k t = 0 := by
  have := hc.nonneg k
  unfold expo; split_ifs
  · exact max_eq_left (by linarith [min_le_left t (c (k + 1))])
  · exact max_eq_left (by linarith)

/-- On its own interval the person time is `t - c k`. -/
theorem expo_of_mem {k : ℕ} {t : ℝ} (h : t ∈ intervalSet c K k) : expo c K k t = t - c k := by
  obtain ⟨h1, h2⟩ := mem_intervalSet.1 h
  unfold expo; split_ifs with hk
  · rw [min_eq_left (h2 hk)]; exact max_eq_right (by linarith)
  · exact max_eq_right (by linarith)

/-- The step hazard at a time of interval `k` is `lam k`. -/
theorem stepHazard_of_mem (hc : IsCutPoints c) (lam : ℕ → ℝ) {k : ℕ} (hk : k < K) {t : ℝ}
    (ht : t ∈ intervalSet c K k) : stepHazard c K lam t = lam k := by
  have ht0 : 0 < t := lt_of_le_of_lt (hc.nonneg k) (mem_intervalSet.1 ht).1
  obtain ⟨k', _, hu⟩ := existsUnique_mem_intervalSet hc (lt_of_le_of_lt (Nat.zero_le _) hk) ht0
  rw [stepHazard, Finset.sum_eq_single k]
  · exact indicator_of_mem ht _
  · intro j hj hjk
    refine indicator_of_notMem (fun hjt => hjk ?_) _
    rw [hu j ⟨mem_range.1 hj, hjt⟩, hu k ⟨hk, ht⟩]
  · intro h; exact absurd (mem_range.2 hk) h

/-! ### The cumulative hazard is the integral of the step hazard -/

theorem integral_indicator_intervalSet (hc : IsCutPoints c) (k : ℕ) (a : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ u in (0 : ℝ)..t, (intervalSet c K k).indicator (fun _ => a) u = a * expo c K k t := by
  have hck := hc.nonneg k
  rw [intervalIntegral.integral_of_le ht, integral_indicator (measurableSet_intervalSet c K k),
    Measure.restrict_restrict (measurableSet_intervalSet c K k), setIntegral_const,
    smul_eq_mul, mul_comm]
  congr 1
  unfold intervalSet expo; split_ifs
  · rw [Set.Ioc_inter_Ioc, max_eq_left hck, Real.volume_real_Ioc, max_comm, min_comm]
  · rw [inter_comm, Ioc_inter_Ioi, max_eq_right hck, Real.volume_real_Ioc, max_comm]

/-- **The closed form of the cumulative hazard**: `∑_k lam_k e_k(t) = ∫₀ᵗ h`. -/
theorem stepCumHazard_eq_cumHazard (hc : IsCutPoints c) (lam : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    stepCumHazard c K lam t = cumHazard (stepHazard c K lam) t := by
  unfold cumHazard stepHazard
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ => (integral_indicator_intervalSet hc k _ ht).symm
  · intro k _
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 ?_
    exact (integrableOn_const (by simp)).indicator (measurableSet_intervalSet c K k)

/-! ### Hazard and density off the cut points -/

theorem hasDerivAt_expo (hc : IsCutPoints c) (k : ℕ) {t : ℝ} (hk : t ≠ c k) (hk1 : t ≠ c (k + 1)) :
    HasDerivAt (expo c K k) ((intervalSet c K k).indicator (fun _ => (1 : ℝ)) t) t := by
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · -- before the interval: locally zero
    have hnot : t ∉ intervalSet c K k := fun h => by linarith [(mem_intervalSet.1 h).1]
    rw [indicator_of_notMem hnot]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with u hu
    unfold expo; split_ifs
    · exact max_eq_left (by linarith [min_le_left u (c (k + 1)), mem_Iio.1 hu])
    · exact max_eq_left (by linarith [mem_Iio.1 hu])
  · by_cases hK : k + 1 < K
    · rcases lt_or_gt_of_ne hk1 with h1 | h1
      · have hmem : t ∈ intervalSet c K k := mem_intervalSet.2 ⟨hgt, fun _ => h1.le⟩
        rw [indicator_of_mem hmem]
        refine ((hasDerivAt_id t).sub_const (c k)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hgt h1] with u hu
        rw [expo_of_mem (mem_intervalSet.2 ⟨hu.1, fun _ => hu.2.le⟩)]; rfl
      · have hnot : t ∉ intervalSet c K k := fun h => by
          linarith [(mem_intervalSet.1 h).2 hK]
        rw [indicator_of_notMem hnot]
        refine (hasDerivAt_const t (c (k + 1) - c k)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds h1] with u hu
        have hck : c k < c (k + 1) := hc.strictMono (Nat.lt_succ_self k)
        simp only [expo, hK, ↓reduceIte]; rw [min_eq_right (mem_Ioi.1 hu).le]
        exact max_eq_right (by linarith)
    · have hmem : t ∈ intervalSet c K k := mem_intervalSet.2 ⟨hgt, fun h => absurd h hK⟩
      rw [indicator_of_mem hmem]
      refine ((hasDerivAt_id t).sub_const (c k)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with u hu
      rw [expo_of_mem (mem_intervalSet.2 ⟨hu, fun h => absurd h hK⟩)]; rfl

/-- Off the cut points the cumulative step hazard has derivative `stepHazard`. -/
theorem hasDerivAt_stepCumHazard (hc : IsCutPoints c) (lam : ℕ → ℝ) {t : ℝ} (ht : ∀ j, t ≠ c j) :
    HasDerivAt (stepCumHazard c K lam) (stepHazard c K lam t) t := by
  have h := HasDerivAt.fun_sum (u := range K) fun k _ =>
    (hasDerivAt_expo (K := K) hc k (ht k) (ht (k + 1))).const_mul (lam k)
  convert h using 1
  · ext u; simp [stepCumHazard]
  · unfold stepHazard
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hm : t ∈ intervalSet c K k
    · simp [indicator_of_mem hm]
    · simp [indicator_of_notMem hm]

/-- **The hazard of the piecewise exponential survival curve** `exp(-H(t))` is the step
hazard at every time that is not a cut point. -/
theorem curveHazard_stepSurvival (hc : IsCutPoints c) (lam : ℕ → ℝ) {t : ℝ} (ht : ∀ j, t ≠ c j) :
    curveHazard (expSurvival (stepCumHazard c K lam)) t = stepHazard c K lam t :=
  curveHazard_expSurvival (hasDerivAt_stepCumHazard hc lam ht)

/-- **The density.** Off the cut points the distribution function `1 - exp(-H(t))` has
derivative `h(t) exp(-H(t))`. -/
theorem hasDerivAt_stepDistribution (hc : IsCutPoints c) (lam : ℕ → ℝ) {t : ℝ} (ht : ∀ j, t ≠ c j) :
    HasDerivAt (fun s => 1 - expSurvival (stepCumHazard c K lam) s)
      (stepHazard c K lam t * expSurvival (stepCumHazard c K lam) t) t := by
  have h := (hasDerivAt_expSurvival (hasDerivAt_stepCumHazard (K := K) hc lam ht)).const_sub 1
  convert h using 1
  ring

/-! ### The law -/

/-- With positive rates the cumulative step hazard is invertible on `[0, ∞)`. -/
theorem isInvertibleCumHazard_step (hc : IsCutPoints c) (hK : 0 < K) {lam : ℕ → ℝ}
    (hlam : ∀ k < K, 0 < lam k) : IsInvertibleCumHazard (stepCumHazard c K lam) where
  continuousOn := by
    unfold stepCumHazard
    exact (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_expo k)).continuousOn
  strictMonoOn := by
    intro a ha b _ hab
    have hb0 : 0 < b := lt_of_le_of_lt (mem_Ici.1 ha) hab
    obtain ⟨k, ⟨hk, hbk⟩, _⟩ := existsUnique_mem_intervalSet hc hK hb0
    unfold stepCumHazard
    refine Finset.sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left
      (expo_monotone j hab.le) (hlam j (mem_range.1 hj)).le) ⟨k, mem_range.2 hk, ?_⟩
    refine mul_lt_mul_of_pos_left ?_ (hlam k hk)
    rw [expo_of_mem hbk]
    have hck := (mem_intervalSet.1 hbk).1
    unfold expo; split_ifs
    · exact max_lt (by linarith) (by linarith [min_le_left a (c (k + 1))])
    · exact max_lt (by linarith) (by linarith)
  zero := by
    unfold stepCumHazard
    exact Finset.sum_eq_zero fun k _ => by rw [expo_of_nonpos hc k le_rfl, mul_zero]
  tendsto := by
    have hlast : K - 1 < K := Nat.sub_lt hK one_pos
    have hl := hlam _ hlast
    refine tendsto_atTop_mono (fun t => ?_)
      (((tendsto_id.atTop_add (tendsto_const_nhds (x := -c (K - 1)))).const_mul_atTop hl))
    calc lam (K - 1) * (id t + -c (K - 1)) ≤ lam (K - 1) * expo c K (K - 1) t := by
          refine mul_le_mul_of_nonneg_left ?_ hl.le
          have hnK : ¬(K - 1 + 1 < K) := by omega
          simp only [expo, hnK, ↓reduceIte]; exact le_max_of_le_right (by simp [sub_eq_add_neg])
      _ ≤ stepCumHazard c K lam t :=
          Finset.single_le_sum (f := fun k => lam k * expo c K k t)
            (fun j hj => mul_nonneg (hlam j (mem_range.1 hj)).le (expo_nonneg j t))
            (mem_range.2 hlast)

/-- **The piecewise exponential law.** With `U` uniform on `(0, 1)` and positive rates, the
time `H⁻¹(-log U)` has survival `exp(-H(t))` at every `t ≥ 0`, and it is positive. -/
theorem uniformLaw_stepTime_gt (hc : IsCutPoints c) (hK : 0 < K) {lam : ℕ → ℝ}
    (hlam : ∀ k < K, 0 < lam k) {t : ℝ} (ht : 0 ≤ t) :
    uniformLaw {u | t < genTime (stepCumHazard c K lam) 1 u} =
      ENNReal.ofReal (Real.exp (-stepCumHazard c K lam t)) := by
  rw [uniformLaw_genTime_gt (isInvertibleCumHazard_step hc hK hlam) one_pos ht, one_mul]

/-! ### The exact likelihood identity -/

/-- The event count in interval `k` of an observation `(t, δ)`. -/
noncomputable def eventCount (c : ℕ → ℝ) (K k : ℕ) (t : ℝ) (δ : Bool) : ℕ :=
  open Classical in if δ = true ∧ t ∈ intervalSet c K k then 1 else 0

/-- The piecewise exponential density `h(t) exp(-H(t))`. -/
noncomputable def stepDensity (c : ℕ → ℝ) (K : ℕ) (lam : ℕ → ℝ) (t : ℝ) : ℝ :=
  stepHazard c K lam t * Real.exp (-stepCumHazard c K lam t)

theorem eventCount_of_mem {k : ℕ} {t : ℝ} (h : t ∈ intervalSet c K k) :
    eventCount c K k t true = 1 := by
  simp [eventCount, h]

theorem eventCount_of_notMem {k : ℕ} {t : ℝ} (h : t ∉ intervalSet c K k) (δ : Bool) :
    eventCount c K k t δ = 0 := by
  simp [eventCount, h]

theorem eventCount_false (k : ℕ) (t : ℝ) : eventCount c K k t false = 0 := by
  simp [eventCount]

/-- **The exact likelihood identity for one observation.** For `t > 0`,
`f(t)^δ S(t)^(1 - δ) = ∏_k lam_k ^ d_k exp(-lam_k e_k)`. -/
theorem censoredContribution_step (hc : IsCutPoints c) (hK : 0 < K) (lam : ℕ → ℝ) {t : ℝ}
    (ht : 0 < t) (δ : Bool) :
    NetworkMetaRegression.censoredContribution (stepDensity c K lam)
        (fun s => Real.exp (-stepCumHazard c K lam s)) t δ =
      ∏ k ∈ range K, lam k ^ eventCount c K k t δ * Real.exp (-(lam k * expo c K k t)) := by
  classical
  obtain ⟨k, ⟨hk, hkt⟩, hu⟩ := existsUnique_mem_intervalSet hc hK ht
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
  have hpow : ∏ j ∈ range K, lam j ^ eventCount c K j t δ = if δ then lam k else 1 := by
    cases δ
    · simp [eventCount]
    · rw [Finset.prod_eq_single k]
      · simp [eventCount, hkt]
      · intro j hj hjk
        have : t ∉ intervalSet c K j := fun h => hjk (hu j ⟨mem_range.1 hj, h⟩)
        simp [eventCount, this]
      · intro h; exact absurd (mem_range.2 hk) h
  rw [hpow]
  cases δ
  · simp [NetworkMetaRegression.censoredContribution, stepCumHazard]
  · simp [NetworkMetaRegression.censoredContribution, stepDensity, stepHazard_of_mem hc lam hk hkt,
      stepCumHazard]

/-- The total event count `D_k` of a sample in interval `k`. -/
noncomputable def totalEvents {n : ℕ} (c : ℕ → ℝ) (K : ℕ) (obs : Fin n → ℝ × Bool) (k : ℕ) :
    ℕ :=
  ∑ i, eventCount c K k (obs i).1 (obs i).2

/-- The total person time `E_k` of a sample in interval `k`. -/
noncomputable def totalExpo {n : ℕ} (c : ℕ → ℝ) (K : ℕ) (obs : Fin n → ℝ × Bool) (k : ℕ) : ℝ :=
  ∑ i, expo c K k (obs i).1

/-- **The exact likelihood identity for a sample**: with positive observed times, the censored
likelihood is `∏_k lam_k ^ D_k exp(-lam_k E_k)`. -/
theorem prod_censoredContribution_step {n : ℕ} (hc : IsCutPoints c) (hK : 0 < K)
    (lam : ℕ → ℝ) (obs : Fin n → ℝ × Bool) (hobs : ∀ i, 0 < (obs i).1) :
    ∏ i, NetworkMetaRegression.censoredContribution (stepDensity c K lam)
        (fun s => Real.exp (-stepCumHazard c K lam s)) (obs i).1 (obs i).2 =
      ∏ k ∈ range K, lam k ^ totalEvents c K obs k *
        Real.exp (-(lam k * totalExpo c K obs k)) := by
  simp_rw [censoredContribution_step hc hK lam (hobs _)]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Real.exp_sum, totalEvents,
    totalExpo, Finset.mul_sum, ← Finset.sum_neg_distrib]

/-! ### Proportional hazards and non-proportional hazards -/

/-- Multiplying every rate by `ψ` multiplies the cumulative hazard by `ψ`. -/
theorem stepCumHazard_mul (lam : ℕ → ℝ) (ψ t : ℝ) :
    stepCumHazard c K (fun k => ψ * lam k) t = ψ * stepCumHazard c K lam t := by
  simp only [stepCumHazard, Finset.mul_sum, mul_assoc]

/-- **A constant rate ratio is proportional hazards with a step baseline**: the survival with
rates `ψ x * lam k` is `ContinuousTime.phSurvival` with baseline `stepCumHazard c K lam`. -/
theorem stepSurvival_mul_eq_phSurvival {𝒳 : Type*} (lam : ℕ → ℝ) (ψ : 𝒳 → ℝ) (x : 𝒳) :
    expSurvival (stepCumHazard c K fun k => ψ x * lam k) = phSurvival (stepCumHazard c K lam) ψ x
    := by
  funext t
  simp [expSurvival, phSurvival, stepCumHazard_mul]

/-- **Treatment by interval interaction.** With control rates `lam k` and treated rates
`lam k exp(β + φ k)`, the hazard ratio at a time of interval `k` is `exp(β + φ k)`. -/
theorem stepHazard_ratio_interaction (hc : IsCutPoints c) {lam : ℕ → ℝ} (β : ℝ) (φ : ℕ → ℝ)
    {k : ℕ} (hk : k < K) (hlam : lam k ≠ 0) {t : ℝ} (ht : t ∈ intervalSet c K k) :
    stepHazard c K (fun j => lam j * Real.exp (β + φ j)) t / stepHazard c K lam t =
      Real.exp (β + φ k) := by
  rw [stepHazard_of_mem hc _ hk ht, stepHazard_of_mem hc _ hk ht]
  field_simp

/-- **Proportional hazards iff no interaction**: the hazard ratios at a time `s` of interval `j`
and a time `t` of interval `k` are equal iff `φ j = φ k`. -/
theorem stepHazard_ratio_const_iff (hc : IsCutPoints c) {lam : ℕ → ℝ} (β : ℝ) (φ : ℕ → ℝ)
    {j k : ℕ} (hj : j < K) (hk : k < K) (hlj : lam j ≠ 0) (hlk : lam k ≠ 0) {s t : ℝ}
    (hs : s ∈ intervalSet c K j) (ht : t ∈ intervalSet c K k) :
    stepHazard c K (fun i => lam i * Real.exp (β + φ i)) s / stepHazard c K lam s =
        stepHazard c K (fun i => lam i * Real.exp (β + φ i)) t / stepHazard c K lam t ↔
      φ j = φ k := by
  rw [stepHazard_ratio_interaction hc β φ hj hlj hs,
    stepHazard_ratio_interaction hc β φ hk hlk ht, Real.exp_eq_exp, add_right_inj]

end PiecewiseExponential

end Survival

end CausalInference
