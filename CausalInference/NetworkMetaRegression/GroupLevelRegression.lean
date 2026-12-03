/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import CausalInference.IndirectComparison.AdjustedComparisonDiscrepancy

/-!
# Group level against patient level meta-regression of a treatment effect modifier

A treatment effect modifier can be studied across trials, by regressing the trial treatment
effects on the trial proportion of patients with the modifier (group level), or within trials,
by pooling the within trial interactions (patient level). The across trial coefficient equals
the within trial interaction plus the weighted least squares slope of any trial level effect
modifier on the trial mean covariate (`interaction_effectModifier` in
`CausalInference.BiasAnalysis.EcologicalInteraction`). This file compares the precision of the
two analyses and adds the prior for the between trial standard deviation used in the Bayesian
analysis.

## Main definitions

* `withinPooledVar`, `acrossSlopeVar`: the variances of the pooled within trial interaction and of
  the across trial slope in a balanced two arm linear model with a binary modifier.
* `logLogisticPrior s₀ τ = s₀ / (s₀ + τ)²`, the prior density of the between trial standard
  deviation `τ ≥ 0`.

## Main results

* `variance_wlsSlope`: with independent trial estimates of variance `1 / wᵢ`, the weighted least
  squares slope has variance `1 / ∑ wᵢ (xᵢ - x̄_w)²`.
* `subgroup_interaction_var`: in trial `i` with `nᵢ` patients and a proportion `pᵢ` with the
  modifier, the within trial interaction has variance `4 σ² / (nᵢ pᵢ (1 - pᵢ))`.
* `acrossSlopeVar_eq`: the across trial slope has variance `4 σ² / ∑ nᵢ (pᵢ - p̄)²`.
* `sum_within_add_sum_between`: `∑ nᵢ pᵢ (1 - pᵢ) + ∑ nᵢ (pᵢ - p̄)² = N p̄ (1 - p̄)`.
* `withinPooledVar_le_acrossSlopeVar_iff`: the patient level analysis is at least as precise iff
  the between trial spread `∑ nᵢ (pᵢ - p̄)²` is at most the within trial spread
  `∑ nᵢ pᵢ (1 - pᵢ)`; `acrossSlopeVar_div_withinPooledVar` gives the ratio.
* `acrossSlopeVar_div_withinPooledVar_example`: for five trials of `110, 108, 207, 118, 85`
  patients with `8.2, 22.2, 14.5, 18.6, 5.6` per cent of patients with the modifier, the across
  trial slope has more than `38` times the variance of the pooled within trial interaction.
* `integral_logLogisticPrior`, `integral_Ioi_logLogisticPrior`, `integral_logLogisticPrior_median`:
  the prior has distribution function `t / (s₀ + t)`, total mass `1` and median `s₀`.
* `harmonicMean_ne_example`: `k / ∑ σᵢ²` is not the harmonic mean `k / ∑ σᵢ⁻²` of the variances.
* `oddsRatio_strata_example`: the odds ratios `434/338`, `20/36` and `648/608` of the two strata
  and of the whole of one trial.

## References

* J. A. Berlin, J. Santanna, C. H. Schmid, L. A. Szczech and H. I. Feldman, *Individual patient
  versus group level data meta-regressions for the investigation of treatment effect modifiers:
  ecological bias rears its ugly head*, Statistics in Medicine 21 (2002), 371 to 387.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace CausalInference

namespace GroupLevelRegression

open BiasAnalysis.BiasedEstimates AdjustedComparisonDiscrepancy

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Variance of the across trial slope -/

lemma wlsSlope_eq_sum_mul {k : ℕ} (w x y : Fin k → ℝ) (hw : ∑ i, w i ≠ 0) :
    wlsSlope w x y = ∑ i, (w i * (x i - wMean w x) / wSxx w x) * y i := by
  have h0 : ∑ i, w i * (x i - wMean w x) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, wMean]
    field_simp
    ring
  have h : ∑ i, w i * (x i - wMean w x) * (y i - wMean w y) =
      ∑ i, w i * (x i - wMean w x) * y i - wMean w y * ∑ i, w i * (x i - wMean w x) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [wlsSlope, h, h0, mul_zero, sub_zero, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Variance of the group level slope.** If the trial estimates `Yᵢ` are independent with
variance `1 / wᵢ`, `wᵢ > 0`, the weighted least squares slope on `x` has variance
`1 / ∑ wᵢ (xᵢ - x̄_w)²`. -/
theorem variance_wlsSlope {k : ℕ} {w : Fin k → ℝ} (hw : ∀ i, 0 < w i) (x : Fin k → ℝ)
    (hS : 0 < wSxx w x) {Y : Fin k → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 μ) (hind : iIndepFun Y μ)
    (hvar : ∀ i, Var[Y i; μ] = 1 / w i) :
    Var[fun ω => wlsSlope w x (fun i => Y i ω); μ] = 1 / wSxx w x := by
  have hne : ∑ i, w i ≠ 0 := by
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp [wSxx] at hS
      · exact h
    exact (Finset.sum_pos (fun i _ => hw i) ⟨⟨0, hk⟩, Finset.mem_univ _⟩).ne'
  have hfun : (fun ω => wlsSlope w x (fun i => Y i ω)) =
      fun ω => ∑ i ∈ (Finset.univ : Finset (Fin k)),
        (w i * (x i - wMean w x) / wSxx w x) * Y i ω := by
    ext ω; exact wlsSlope_eq_sum_mul w x _ hne
  rw [hfun, variance_sum_const_mul _ _ (fun i _ => hY i) (fun i _ j _ hij => hind.indepFun hij)]
  have hterm : ∀ i, (w i * (x i - wMean w x) / wSxx w x) ^ 2 * Var[Y i; μ] =
      w i * (x i - wMean w x) ^ 2 / wSxx w x ^ 2 := by
    intro i
    rw [hvar]
    have := (hw i).ne'
    field_simp
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_div]
  change wSxx w x / wSxx w x ^ 2 = 1 / wSxx w x
  field_simp

/-- **Instance.** Three independent normal trial estimates of variances `1, 1/2, 1` at covariate
values `0, 1, 2`: the slope has variance `1 / 2`. -/
theorem variance_wlsSlope_example :
    Var[fun ω : Fin 3 → ℝ => wlsSlope ![1, 2, 1] ![0, 1, 2] (fun i => ω i);
      Measure.pi fun i => gaussianReal 0 (![1, 1 / 2, 1] i)] = 1 / 2 := by
  have hS : wSxx ![(1 : ℝ), 2, 1] ![0, 1, 2] = 2 := by
    simp [wSxx, wMean, Fin.sum_univ_three]; norm_num
  have h := variance_wlsSlope (μ := Measure.pi fun i => gaussianReal 0 (![1, 1 / 2, 1] i))
    (w := ![1, 2, 1]) (fun i => by fin_cases i <;> norm_num) ![0, 1, 2] (by rw [hS]; norm_num)
    (Y := fun i ω => ω i) (memLp_eval_pi_gaussianReal _ _) (iIndepFun_eval_pi_gaussianReal _ _)
    (fun i => by rw [variance_eval_pi_gaussianReal]; fin_cases i <;> norm_num)
  rw [h, hS]

/-! ### Within against across trial precision for a binary modifier -/

/-- The variance `4 σ² / ∑ nᵢ pᵢ (1 - pᵢ)` of the inverse variance pooled within trial
interaction (see `subgroup_interaction_var` and `withinPooledVar_eq`). -/
noncomputable def withinPooledVar {k : ℕ} (σsq : ℝ) (n p : Fin k → ℝ) : ℝ :=
  4 * σsq / ∑ i, n i * p i * (1 - p i)

/-- The variance `1 / ∑ wᵢ (pᵢ - p̄_w)²` of the across trial slope with the weights
`wᵢ = nᵢ / (4 σ²)`, the inverse variances of the trial treatment effects. -/
noncomputable def acrossSlopeVar {k : ℕ} (σsq : ℝ) (n p : Fin k → ℝ) : ℝ :=
  1 / wSxx (fun i => n i / (4 * σsq)) p

/-- **The within trial interaction.** In a two arm trial of `n` patients, `n/2` per arm, with a
proportion `p` of patients with the modifier and outcome variance `σ²`, the two subgroup
treatment effects have variances `4 σ² / (n p)` and `4 σ² / (n (1 - p))`; their difference, the
within trial interaction, has variance `4 σ² / (n p (1 - p))`. -/
theorem subgroup_interaction_var {σsq n p : ℝ} (hn : 0 < n) (hp : p ∈ Ioo (0 : ℝ) 1) :
    4 * σsq / (n * p) + 4 * σsq / (n * (1 - p)) = 4 * σsq / (n * p * (1 - p)) := by
  have h1 : 0 < 1 - p := by linarith [hp.2]
  have := hp.1.ne'
  have := h1.ne'
  field_simp
  ring

/-- Pooling the within trial interactions of `subgroup_interaction_var` by inverse variance gives
the variance `withinPooledVar`. -/
theorem withinPooledVar_eq {k : ℕ} (σsq : ℝ) (n p : Fin k → ℝ) :
    1 / ∑ i, 1 / (4 * σsq / (n i * p i * (1 - p i))) = withinPooledVar σsq n p := by
  unfold withinPooledVar
  rw [Finset.sum_congr rfl fun i _ => (one_div_div (4 * σsq) (n i * p i * (1 - p i))),
    ← Finset.sum_div, one_div_div]

lemma wMean_div_const {k : ℕ} (n p : Fin k → ℝ) {c : ℝ} (hc : c ≠ 0) :
    wMean (fun i => n i / c) p = wMean n p := by
  unfold wMean
  rw [show ∑ i, n i / c * p i = (∑ i, n i * p i) / c by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring,
    show ∑ i, n i / c = (∑ i, n i) / c by rw [Finset.sum_div]]
  rw [div_div_div_cancel_right₀ hc]

/-- The across trial slope has variance `4 σ² / ∑ nᵢ (pᵢ - p̄)²`, `p̄` the size weighted mean
proportion. -/
theorem acrossSlopeVar_eq {k : ℕ} {σsq : ℝ} (hσ : 0 < σsq) (n p : Fin k → ℝ) :
    acrossSlopeVar σsq n p = 4 * σsq / ∑ i, n i * (p i - wMean n p) ^ 2 := by
  unfold acrossSlopeVar wSxx
  rw [wMean_div_const n p (by positivity), show
    ∑ i, n i / (4 * σsq) * (p i - wMean n p) ^ 2 =
      (∑ i, n i * (p i - wMean n p) ^ 2) / (4 * σsq) by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring, one_div_div]

/-- **Within plus between.** With `N = ∑ nᵢ > 0` and `p̄ = ∑ nᵢ pᵢ / N`,
`∑ nᵢ pᵢ (1 - pᵢ) + ∑ nᵢ (pᵢ - p̄)² = N p̄ (1 - p̄)`: the variance of a binary modifier splits into
its within trial part, which drives the precision of the patient level analysis, and its
between trial part, which drives that of the group level analysis. -/
theorem sum_within_add_sum_between {k : ℕ} (n p : Fin k → ℝ) (hN : ∑ i, n i ≠ 0) :
    ∑ i, n i * p i * (1 - p i) + ∑ i, n i * (p i - wMean n p) ^ 2 =
      (∑ i, n i) * wMean n p * (1 - wMean n p) := by
  have h := sum_mul_sub_sq n p (wMean n p)
  have hm : ∑ i, n i * p i = wMean n p * ∑ i, n i := by unfold wMean; field_simp
  have hw : ∑ i, n i * p i * (1 - p i) = ∑ i, n i * p i - ∑ i, n i * p i ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, hw, hm]
  ring

/-- **Ratio of the variances.** The across trial slope has `∑ nᵢ pᵢ (1 - pᵢ) / ∑ nᵢ (pᵢ - p̄)²`
times the variance of the pooled within trial interaction. -/
theorem acrossSlopeVar_div_withinPooledVar {k : ℕ} {σsq : ℝ} (hσ : 0 < σsq) (n p : Fin k → ℝ)
    (hw : 0 < ∑ i, n i * p i * (1 - p i)) (hb : 0 < ∑ i, n i * (p i - wMean n p) ^ 2) :
    acrossSlopeVar σsq n p / withinPooledVar σsq n p =
      (∑ i, n i * p i * (1 - p i)) / ∑ i, n i * (p i - wMean n p) ^ 2 := by
  rw [acrossSlopeVar_eq hσ, withinPooledVar]
  field_simp

/-- **When the patient level analysis is more precise.** The pooled within trial interaction has
variance at most that of the across trial slope iff `∑ nᵢ (pᵢ - p̄)² ≤ ∑ nᵢ pᵢ (1 - pᵢ)`. -/
theorem withinPooledVar_le_acrossSlopeVar_iff {k : ℕ} {σsq : ℝ} (hσ : 0 < σsq)
    (n p : Fin k → ℝ) (hw : 0 < ∑ i, n i * p i * (1 - p i))
    (hb : 0 < ∑ i, n i * (p i - wMean n p) ^ 2) :
    withinPooledVar σsq n p ≤ acrossSlopeVar σsq n p ↔
      ∑ i, n i * (p i - wMean n p) ^ 2 ≤ ∑ i, n i * p i * (1 - p i) := by
  rw [acrossSlopeVar_eq hσ, withinPooledVar, div_le_div_iff_of_pos_left (by positivity) hw hb]

/-- **Instance with five trials.** Sizes `110, 108, 207, 118, 85` and proportions with the
modifier `0.082, 0.222, 0.145, 0.186, 0.056`: the variance of the across trial slope exceeds `38`
times that of the pooled within trial interaction. -/
theorem acrossSlopeVar_div_withinPooledVar_example :
    38 < acrossSlopeVar 1 ![110, 108, 207, 118, 85] ![0.082, 0.222, 0.145, 0.186, 0.056] /
      withinPooledVar 1 ![110, 108, 207, 118, 85] ![0.082, 0.222, 0.145, 0.186, 0.056] := by
  rw [acrossSlopeVar_div_withinPooledVar one_pos _ _
    (by simp [Fin.sum_univ_five]; norm_num) (by simp [Fin.sum_univ_five, wMean]; norm_num)]
  simp [Fin.sum_univ_five, wMean]
  norm_num

/-! ### The prior for the between trial standard deviation -/

/-- The log logistic prior density `s₀ / (s₀ + τ)²` of the between trial standard deviation
`τ ≥ 0`. -/
noncomputable def logLogisticPrior (s₀ τ : ℝ) : ℝ := s₀ / (s₀ + τ) ^ 2

lemma hasDerivAt_logLogisticPrior_primitive {s₀ τ : ℝ} (h : 0 < s₀ + τ) :
    HasDerivAt (fun t => -(s₀ / (s₀ + t))) (logLogisticPrior s₀ τ) τ := by
  have h1 : HasDerivAt (fun t => s₀ + t) 1 τ := (hasDerivAt_id τ).const_add s₀
  have h2 := (h1.inv h.ne').const_mul s₀ |>.neg
  convert h2 using 1
  · ext t; simp [div_eq_mul_inv]
  · simp [logLogisticPrior]; field_simp

/-- **Distribution function of the prior.** For `s₀ > 0` and `t ≥ 0`,
`∫₀ᵗ s₀ / (s₀ + τ)² dτ = t / (s₀ + t)`. -/
theorem integral_logLogisticPrior {s₀ t : ℝ} (hs : 0 < s₀) (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, logLogisticPrior s₀ τ = t / (s₀ + t) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(s₀ / (s₀ + t)))
    (fun τ hτ => hasDerivAt_logLogisticPrior_primitive (by
      rw [uIcc_of_le ht] at hτ; linarith [hτ.1]))]
  · field_simp; ring
  · refine (continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      fun τ hτ => ?_).intervalIntegrable
    rw [uIcc_of_le ht] at hτ
    exact pow_ne_zero 2 (by simp only [Pi.add_apply, id]; linarith [hτ.1])

/-- **The median of the prior is `s₀`.** -/
theorem integral_logLogisticPrior_median {s₀ : ℝ} (hs : 0 < s₀) :
    ∫ τ in (0 : ℝ)..s₀, logLogisticPrior s₀ τ = 1 / 2 := by
  rw [integral_logLogisticPrior hs hs.le]
  field_simp
  ring

/-- **The prior is a probability density on `τ ≥ 0`.** -/
theorem integral_Ioi_logLogisticPrior {s₀ : ℝ} (hs : 0 < s₀) :
    ∫ τ in Ioi (0 : ℝ), logLogisticPrior s₀ τ = 1 := by
  have hcont : ContinuousWithinAt (fun t => -(s₀ / (s₀ + t))) (Ici 0) 0 :=
    ((continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (by simp [hs.ne'])).neg).continuousWithinAt
  have hderiv : ∀ τ ∈ Ioi (0 : ℝ), HasDerivAt (fun t => -(s₀ / (s₀ + t)))
      (logLogisticPrior s₀ τ) τ := fun τ hτ =>
    hasDerivAt_logLogisticPrior_primitive (by linarith [mem_Ioi.1 hτ])
  have hlim : Tendsto (fun t => -(s₀ / (s₀ + t))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := s₀)).div_atTop
      (tendsto_atTop_add_const_left _ s₀ tendsto_id)
    simpa using h.neg
  have hpos : ∀ τ ∈ Ioi (0 : ℝ), 0 ≤ logLogisticPrior s₀ τ := fun τ _ => by
    unfold logLogisticPrior; positivity
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (integrableOn_Ioi_deriv_of_nonneg hcont hderiv hpos hlim) hlim]
  field_simp
  simp

/-- **Instance.** For `s₀ = 2` the prior puts mass `1/2` on `[0, 2]` and `3/5` on `[0, 3]`. -/
theorem logLogisticPrior_example :
    ∫ τ in (0 : ℝ)..2, logLogisticPrior 2 τ = 1 / 2 ∧
      ∫ τ in (0 : ℝ)..3, logLogisticPrior 2 τ = 3 / 5 := by
  refine ⟨integral_logLogisticPrior_median (by norm_num), ?_⟩
  rw [integral_logLogisticPrior (by norm_num) (by norm_num)]
  norm_num

/-- **The scale of the prior.** The harmonic mean of the variances `σᵢ²` is `k / ∑ σᵢ⁻²`, not
`k / ∑ σᵢ²`: with variances `1` and `4`, the harmonic mean is `8/5` while `k / ∑ σᵢ² = 2/5`. -/
theorem harmonicMean_ne_example :
    (2 : ℝ) / (1 / 1 + 1 / 4) = 8 / 5 ∧ (2 : ℝ) / (1 + 4) = 2 / 5 ∧
      (2 : ℝ) / (1 + 4) ≠ 2 / (1 / 1 + 1 / 4) := by
  norm_num

/-! ### Odds ratios within one trial -/

/-- The odds ratio `(a / (n - a)) / (c / (m - c))` of `a` events out of `n` against `c` out of
`m`. -/
noncomputable def oddsRatio (a n c m : ℝ) : ℝ := (a / (n - a)) / (c / (m - c))

/-- **Instance.** With `14/40` against `13/44` failures in the stratum without the modifier,
`4/16` against `3/8` in the stratum with it, and `18/56` against `16/52` overall, the odds ratios
are `434/338 ≈ 1.28`, `20/36 ≈ 0.56` and `648/608 ≈ 1.07`; the proportions are `35%`, `29.5%`,
`25%`, `37.5%`, `32.1%` and `30.8%`. -/
theorem oddsRatio_strata_example :
    oddsRatio 14 40 13 44 = 434 / 338 ∧ oddsRatio 4 16 3 8 = 20 / 36 ∧
      oddsRatio 18 56 16 52 = 648 / 608 ∧ (14 + 4 : ℝ) = 18 ∧ (40 + 16 : ℝ) = 56 ∧
      (13 + 3 : ℝ) = 16 ∧ (44 + 8 : ℝ) = 52 ∧ (0.295 : ℝ) < 13 / 44 ∧ (13 / 44 : ℝ) < 0.2955 ∧
      (0.32 : ℝ) < 18 / 56 ∧ (16 / 52 : ℝ) < 0.308 ∧ (24 / 108 : ℝ) < 0.223 := by
  simp only [oddsRatio]
  norm_num

end GroupLevelRegression

end CausalInference
