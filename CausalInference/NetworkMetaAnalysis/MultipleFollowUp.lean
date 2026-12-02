/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Survival.PiecewiseExponential
public import CausalInference.NetworkMetaAnalysis.Consistency

/-!
# Mixed treatment comparisons at multiple follow-up times

Trials report, for each arm, the number healed among those still at risk in consecutive
observation periods. With a piecewise constant hazard, the probability of healing in the
period `(t_a, t_b]` given at risk at `t_a` is `1 - exp(-∑_m c_m h_m)` (Lu et al. 2007,
Equation (4)), and the data are conditionally binomial (Equations (2) and (3)).

## Main definitions

* `periodProb S u = 1 - S(u + 1) / S(u)`: the conditional probability of an event in period `u`.
* `cumHazardRatio w δ`: the ratio of cumulative hazards when the period log hazard ratios are
  `δ_u` and the control arm has period cumulative hazards `w_u`.
* `cutSurvival c K lam u = exp(-H(c u))`: survival to the cut point `c u`.
* `IsAdditive η`: log hazards additive in treatment and period; `oddsRatio p₀ p₁`.
* `UnionEdge E`: the comparisons made at some follow-up time.

## Main results

* `uniformLaw_genTime_mem_Ioc`: for a time with cumulative hazard `H`,
  `P(a < T ≤ b) = exp(-H a) - exp(-H b)`; `periodProb_exp`: the conditional probability is
  `1 - exp(-(H b - H a))`; `stepCumHazard_cut_sub`: for a step hazard,
  `H(c b) - H(c a) = ∑_{m ∈ [a, b)} λ_m (c_{m+1} - c_m)`, Equation (4).
* `prod_cellProb_eq_prod_binomial`, `prod_choose_mul_prod_factorial`: **the multinomial
  likelihood of the healing periods factorizes into conditional binomials** in the numbers at
  risk, both the parameter kernel and the combinatorial coefficient (Equations (2), (3)).
* `uniformLaw_stepTime_mem_period`, `periodProb_cutSurvival`, `prod_cellProb_step`: for the
  piecewise exponential law, the cell probabilities of one subject are `S_u - S_{u+1}` with
  `S_u = exp(-H(c_u))`, the conditional probabilities are `1 - exp(-λ_u (c_{u+1} - c_u))`, and
  the multinomial kernel in these cell probabilities is the product of the binomial kernels.
* `cumHazardRatio_le`, `le_cumHazardRatio`, `cumHazardRatio_const`: the cumulative hazard ratio
  is a weighted mean of the period hazard ratios, so it lies between their extremes and equals
  `e^δ` when the period log hazard ratio is constantly `δ`; `cumHazardRatio_depends_baseline`:
  with nonconstant period effects it depends on the baseline hazards.
* `cloglog_periodProb`: the period probability is a binomial model with complementary log-log
  link and offset `log c`; `isAdditive_iff`: a two-way array of log hazards has proportional
  hazards across periods (`η k u = μ u + d k`) iff all interaction contrasts vanish, the nested
  restriction of a constant log hazard ratio within the time-varying model.
* `oddsRatio_not_const`: a constant hazard ratio does not give a constant odds ratio;
  `tendsto_logistic_ratio`: in the discrete logistic model of Cox (1972), Equation (21), the
  ratio of event probabilities tends to the odds ratio as the baseline probability tends to `0`.
* `consistency_dimension`: for six treatments the 15 contrasts are reduced to five basic
  parameters by 10 independent consistency equations; Lu et al. call the dimension of the set of
  consistency relations five, which is the number of basic parameters.
* `contrast_eq_of_connected`: **identification across follow-up times**: with a log hazard ratio
  constant over time, every contrast is identified when the union over times of the
  comparison graphs is connected, even if no single time is connected;
  `not_identified_of_isolated`: with time-varying effects a contrast at a time whose
  comparison graph separates the two treatments is not identified.

## References

* G. Lu, A. E. Ades, A. J. Sutton, N. J. Cooper, A. H. Briggs, D. M. Caldwell, *Meta-analysis
  of mixed treatment comparisons at multiple follow-up times*, Statistics in Medicine 26 (2007).
* D. R. Cox, *Regression models and life-tables*, Journal of the Royal Statistical Society B 34
  (1972).
-/

@[expose] public section

open Set Finset Real MeasureTheory Filter Topology

namespace CausalInference

namespace NetworkMetaAnalysis

namespace MultipleFollowUp

open Survival TimeGeneration PiecewiseExponential

/-! ### The probability of an event in an observation period -/

/-- **The law of the event period.** For the time `H⁻¹(-log U)` with `U` uniform,
`P(a < T ≤ b) = exp(-H a) - exp(-H b)`. -/
theorem uniformLaw_genTime_mem_Ioc {H : ℝ → ℝ} (hH : IsInvertibleCumHazard H) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    uniformLaw {u | genTime H 1 u ∈ Ioc a b} = ENNReal.ofReal (exp (-H a) - exp (-H b)) := by
  have hb : 0 ≤ b := ha.trans hab
  have hHab : H a ≤ H b := hH.strictMonoOn.monotoneOn ha hb hab
  have hx : 0 < exp (-H b) := exp_pos _
  have hy : exp (-H a) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (hH.nonneg ha))
  rw [uniformLaw, Measure.restrict_apply' measurableSet_Ioo, ← Real.volume_Ico]
  congr 1
  ext u
  simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ioo, Set.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, hu⟩
    rw [lt_genTime_iff hH one_pos hu ha, one_mul, lt_neg, log_lt_iff_lt_exp hu.1] at h1
    rw [← not_lt, lt_genTime_iff hH one_pos hu hb, one_mul, lt_neg,
      log_lt_iff_lt_exp hu.1] at h2
    exact ⟨not_lt.1 h2, h1⟩
  · rintro ⟨h1, h2⟩
    have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨hx.trans_le h1, h2.trans_le hy⟩
    refine ⟨⟨?_, ?_⟩, hu⟩
    · rw [lt_genTime_iff hH one_pos hu ha, one_mul, lt_neg, log_lt_iff_lt_exp hu.1]
      exact h2
    · rw [← not_lt, lt_genTime_iff hH one_pos hu hb, one_mul, lt_neg,
        log_lt_iff_lt_exp hu.1]
      exact not_lt.2 h1

/-- The conditional probability of an event in period `u` given at risk at its start. -/
noncomputable def periodProb (S : ℕ → ℝ) (u : ℕ) : ℝ := 1 - S (u + 1) / S u

/-- **Lu et al., Equation (4).** With survival `exp(-H)`, the conditional probability of an
event in `(a, b]` given survival to `a` is `1 - exp(-(H b - H a))`. -/
theorem periodProb_exp (H : ℝ → ℝ) (a b : ℝ) :
    (exp (-H a) - exp (-H b)) / exp (-H a) = 1 - exp (-(H b - H a)) := by
  rw [sub_div, div_self (exp_pos _).ne', ← exp_sub]
  ring_nf

/-- The person time of interval `k` at a cut point `c j` with `j < K`. -/
theorem expo_cut {c : ℕ → ℝ} {K : ℕ} (hc : IsCutPoints c) {j : ℕ} (hj : j < K) (k : ℕ) :
    expo c K k (c j) = if k < j then c (k + 1) - c k else 0 := by
  have hmono := hc.strictMono.monotone
  have hk1 : c k < c (k + 1) := hc.strictMono (Nat.lt_succ_self k)
  unfold expo
  split_ifs with h1 h2 h2
  · rw [min_eq_right (hmono (by omega : k + 1 ≤ j))]; exact max_eq_right (by linarith)
  · have hjk : c j ≤ c k := hmono (by omega)
    have := min_le_left (c j) (c (k + 1))
    exact max_eq_left (by linarith)
  · omega
  · have hjk : c j ≤ c k := hmono (by omega)
    exact max_eq_left (by linarith)

/-- The cumulative step hazard at the cut point `c j`, `j < K`. -/
theorem stepCumHazard_cut {c : ℕ → ℝ} {K : ℕ} (hc : IsCutPoints c) (lam : ℕ → ℝ) {j : ℕ}
    (hj : j < K) :
    stepCumHazard c K lam (c j) = ∑ m ∈ range j, lam m * (c (m + 1) - c m) := by
  unfold stepCumHazard
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hj.le) fun k hk hkj => by
    rw [expo_cut hc hj, ite_eq_right (by simpa using hkj), mul_zero]]
  exact Finset.sum_congr rfl fun k hk => by
    rw [expo_cut hc hj, ite_eq_left (Finset.mem_range.1 hk)]

/-- **The exponent of Lu et al., Equation (4)**: `H(c b) - H(c a) = ∑_{m ∈ [a, b)} c_m h_m`. -/
theorem stepCumHazard_cut_sub {c : ℕ → ℝ} {K : ℕ} (hc : IsCutPoints c) (lam : ℕ → ℝ)
    {a b : ℕ} (hab : a ≤ b) (hb : b < K) :
    stepCumHazard c K lam (c b) - stepCumHazard c K lam (c a) =
      ∑ m ∈ Ico a b, lam m * (c (m + 1) - c m) := by
  rw [stepCumHazard_cut hc lam hb, stepCumHazard_cut hc lam (hab.trans_lt hb),
    Finset.sum_Ico_eq_sub _ hab]

/-! ### The likelihood factorizes into conditional binomials -/

/-- **The parameter kernel.** With survival values `S u ≠ 0`, cell probabilities
`π_u = S u - S (u + 1)`, and numbers at risk with `n_u = n_{u+1} + r_u`, the multinomial kernel
`∏ π_u^{r_u} · S_U^{n_U}` equals `S_0^{n_0}` times the product of the binomial kernels
`p_u^{r_u} (1 - p_u)^{n_{u+1}}`. -/
theorem prod_cellProb_eq_prod_binomial {S : ℕ → ℝ} {U : ℕ} (hS : ∀ u ≤ U, S u ≠ 0)
    (r n : ℕ → ℕ) (hn : ∀ u < U, n u = n (u + 1) + r u) :
    (∏ u ∈ range U, (S u - S (u + 1)) ^ r u) * S U ^ n U =
      S 0 ^ n 0 * ∏ u ∈ range U, periodProb S u ^ r u * (1 - periodProb S u) ^ n (u + 1) := by
  induction U with
  | zero => simp
  | succ U ih =>
    have ih := ih (fun u hu => hS u (by omega)) fun u hu => hn u (by omega)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, ← ih]
    have hU := hS U (by omega)
    have hterm : periodProb S U ^ r U * (1 - periodProb S U) ^ n (U + 1) =
        (S U - S (U + 1)) ^ r U * S (U + 1) ^ n (U + 1) / S U ^ (n (U + 1) + r U) := by
      unfold periodProb
      rw [sub_sub_cancel, one_sub_div hU, div_pow, div_pow, pow_add]
      field_simp
    rw [hterm, hn U (by omega)]
    field_simp

/-- **The combinatorial coefficient.** With `r_u ≤ n_u` and `n_{u+1} = n_u - r_u`, the
multinomial coefficient `n_0! / (∏ r_u! · n_U!)` is the product of the binomial coefficients
`C(n_u, r_u)`. -/
theorem prod_choose_mul_prod_factorial {U : ℕ} (r n : ℕ → ℕ)
    (hn : ∀ u < U, n u = n (u + 1) + r u) :
    (∏ u ∈ range U, (n u).choose (r u)) * (∏ u ∈ range U, (r u).factorial) *
      (n U).factorial = (n 0).factorial := by
  induction U with
  | zero => simp
  | succ U ih =>
    have ih := ih fun u hu => hn u (by omega)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← ih]
    have h := Nat.choose_mul_factorial_mul_factorial (n := n U) (k := r U)
      (by rw [hn U (by omega)]; omega)
    rw [show n U - r U = n (U + 1) by rw [hn U (by omega)]; omega] at h
    rw [← h]
    ring

/-! ### The binomial kernels of the piecewise exponential law -/

/-- Survival to the cut point `c u` under the step hazard. -/
noncomputable def cutSurvival (c : ℕ → ℝ) (K : ℕ) (lam : ℕ → ℝ) (u : ℕ) : ℝ :=
  exp (-stepCumHazard c K lam (c u))

/-- **The cell probabilities from the law.** With positive rates, the time `H⁻¹(-log U)` falls
in the period `(c u, c (u + 1)]` with probability `S u - S (u + 1)`. -/
theorem uniformLaw_stepTime_mem_period {c : ℕ → ℝ} {K : ℕ} (hc : IsCutPoints c) (hK : 0 < K)
    {lam : ℕ → ℝ} (hlam : ∀ k < K, 0 < lam k) (u : ℕ) :
    uniformLaw {v | genTime (stepCumHazard c K lam) 1 v ∈ Ioc (c u) (c (u + 1))} =
      ENNReal.ofReal (cutSurvival c K lam u - cutSurvival c K lam (u + 1)) :=
  uniformLaw_genTime_mem_Ioc (isInvertibleCumHazard_step hc hK hlam) (hc.nonneg u)
    (hc.strictMono (Nat.lt_succ_self u)).le

/-- **Equation (4) for one period**: `p_u = 1 - exp(-λ_u (c_{u+1} - c_u))` for `u + 1 < K`. -/
theorem periodProb_cutSurvival {c : ℕ → ℝ} {K : ℕ} (hc : IsCutPoints c) (lam : ℕ → ℝ) {u : ℕ}
    (hu : u + 1 < K) :
    periodProb (cutSurvival c K lam) u = 1 - exp (-(lam u * (c (u + 1) - c u))) := by
  have h := stepCumHazard_cut_sub hc lam (Nat.le_succ u) hu
  rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at h
  rw [Nat.succ_eq_add_one] at h
  unfold periodProb cutSurvival
  rw [← exp_sub]
  congr 2
  linarith

/-- `S 0 = 1`. -/
theorem cutSurvival_zero {c : ℕ → ℝ} {K : ℕ} (hc : IsCutPoints c) (hK : 0 < K)
    (lam : ℕ → ℝ) : cutSurvival c K lam 0 = 1 := by
  rw [cutSurvival, stepCumHazard_cut hc lam hK, Finset.sum_range_zero, neg_zero, exp_zero]

/-- **The likelihood of the piecewise exponential law factorizes into binomials.** For one
subject the cell probabilities `S u - S (u + 1)` are those of
`uniformLaw_stepTime_mem_period`; for `r_u` events in period `u` among `n_u` at risk, with
`n_u = n_{u+1} + r_u` and `U < K`, the multinomial kernel equals the product of the binomial
kernels of Equation (3) with `p_u = 1 - exp(-λ_u (c_{u+1} - c_u))`. -/
theorem prod_cellProb_step {c : ℕ → ℝ} {K U : ℕ} (hc : IsCutPoints c) (hU : U < K)
    (lam : ℕ → ℝ) (r n : ℕ → ℕ) (hn : ∀ u < U, n u = n (u + 1) + r u) :
    (∏ u ∈ range U, (cutSurvival c K lam u - cutSurvival c K lam (u + 1)) ^ r u) *
        cutSurvival c K lam U ^ n U =
      ∏ u ∈ range U, (1 - exp (-(lam u * (c (u + 1) - c u)))) ^ r u *
        exp (-(lam u * (c (u + 1) - c u))) ^ n (u + 1) := by
  rw [prod_cellProb_eq_prod_binomial (S := cutSurvival c K lam) (fun u _ => (exp_pos _).ne') r n
    hn,
    cutSurvival_zero hc (by omega), one_pow, one_mul]
  refine Finset.prod_congr rfl fun u hu => ?_
  have hu' : u + 1 < K := by have := Finset.mem_range.1 hu; omega
  rw [periodProb_cutSurvival hc lam hu', sub_sub_cancel]

/-! ### Period and cumulative hazard ratios -/

/-- The cumulative hazard ratio: control arm period cumulative hazards `w u`, period log hazard
ratios `δ u`. -/
noncomputable def cumHazardRatio {P : Type*} (s : Finset P) (w δ : P → ℝ) : ℝ :=
  (∑ u ∈ s, w u * exp (δ u)) / ∑ u ∈ s, w u

theorem cumHazardRatio_le {P : Type*} {s : Finset P} {w δ : P → ℝ} (hw : ∀ u ∈ s, 0 ≤ w u)
    (hpos : 0 < ∑ u ∈ s, w u) {b : ℝ} (hb : ∀ u ∈ s, δ u ≤ b) :
    cumHazardRatio s w δ ≤ exp b := by
  rw [cumHazardRatio, div_le_iff₀ hpos, Finset.mul_sum]
  exact Finset.sum_le_sum fun u hu => by
    rw [mul_comm (exp b)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (hb u hu)) (hw u hu)

theorem le_cumHazardRatio {P : Type*} {s : Finset P} {w δ : P → ℝ} (hw : ∀ u ∈ s, 0 ≤ w u)
    (hpos : 0 < ∑ u ∈ s, w u) {a : ℝ} (ha : ∀ u ∈ s, a ≤ δ u) :
    exp a ≤ cumHazardRatio s w δ := by
  rw [cumHazardRatio, le_div_iff₀ hpos, Finset.mul_sum]
  exact Finset.sum_le_sum fun u hu => by
    rw [mul_comm (exp a)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (ha u hu)) (hw u hu)

/-- Under a constant period log hazard ratio `δ` the cumulative hazard ratio is `e^δ`. -/
theorem cumHazardRatio_const {P : Type*} {s : Finset P} {w : P → ℝ} (hpos : 0 < ∑ u ∈ s, w u)
    (δ : ℝ) : cumHazardRatio s w (fun _ => δ) = exp δ := by
  rw [cumHazardRatio, ← Finset.sum_mul]
  field_simp

/-- **The cumulative hazard ratio depends on the baseline** when the period effects vary: two
periods with log hazard ratios `0` and `log 2`, and baselines `(1, 1)` or `(1, 3)`. -/
theorem cumHazardRatio_depends_baseline :
    cumHazardRatio univ ![1, 1] ![0, log 2] = 3 / 2 ∧
      cumHazardRatio univ ![1, 3] ![0, log 2] = 7 / 4 := by
  simp [cumHazardRatio, Fin.sum_univ_two, exp_log two_pos]
  norm_num

/-! ### The binomial model and its nested restrictions -/

/-- **The complementary log-log link.** The conditional probability `p = 1 - exp(-c e^η)` of
an event in a period of length `c > 0` with log hazard `η` satisfies
`log(-log(1 - p)) = log c + η`. -/
theorem cloglog_periodProb {cl η : ℝ} (hc : 0 < cl) :
    log (-log (1 - (1 - exp (-(cl * exp η))))) = log cl + η := by
  rw [sub_sub_cancel, log_exp, neg_neg, log_mul hc.ne' (exp_pos _).ne', log_exp]

/-- A two-way array of log hazards (treatment `k`, period `u`) is additive, so that the log
hazard ratios are constant across periods. -/
def IsAdditive {K P : Type*} (η : K → P → ℝ) : Prop :=
  ∃ (μ : P → ℝ) (d : K → ℝ), ∀ k u, η k u = μ u + d k

/-- **Proportional hazards across periods as a nested restriction.** The array is additive iff
every interaction contrast `η k u - η b u - η k u' + η b u'` vanishes. -/
theorem isAdditive_iff {K P : Type*} [Nonempty K] [Nonempty P] (η : K → P → ℝ) :
    IsAdditive η ↔ ∀ k b u u', η k u - η b u - η k u' + η b u' = 0 := by
  constructor
  · rintro ⟨μ, d, h⟩ k b u u'
    rw [h, h, h, h]; ring
  · intro h
    obtain ⟨b⟩ := ‹Nonempty K›
    obtain ⟨u'⟩ := ‹Nonempty P›
    refine ⟨fun u => η b u, fun k => η k u' - η b u', fun k u => ?_⟩
    linarith [h k b u u']

/-- The constant odds ratio. -/
noncomputable def oddsRatio (p₀ p₁ : ℝ) : ℝ := p₁ / (1 - p₁) / (p₀ / (1 - p₀))

/-- **A constant hazard ratio does not give a constant odds ratio** (Lu et al., Section 5):
hazard ratio `2` in a period of length `1` gives odds ratio `e + 1` against a baseline hazard `1`
and `e² + 1` against a baseline hazard `2`. -/
theorem oddsRatio_not_const :
    oddsRatio (1 - exp (-1)) (1 - exp (-(2 * 1))) = exp 1 + 1 ∧
      oddsRatio (1 - exp (-2)) (1 - exp (-(2 * 2))) = exp 2 + 1 ∧
      exp 1 + 1 ≠ exp 2 + 1 := by
  have hor : ∀ x : ℝ, 0 < x →
      oddsRatio (1 - exp (-x)) (1 - exp (-(2 * x))) = exp x + 1 := by
    intro x hx
    have h1 : exp (-x) < 1 := exp_lt_one_iff.2 (by linarith)
    have h2 : exp (-(2 * x)) = exp (-x) ^ 2 := by rw [← exp_nat_mul]; ring_nf
    have hpos := exp_pos (-x)
    have hx' : exp x = (exp (-x))⁻¹ := by rw [exp_neg, inv_inv]
    rw [oddsRatio, h2, hx']
    have hne : 1 - exp (-x) ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨by simpa using hor 1 one_pos, hor 2 two_pos, fun h => ?_⟩
  have := exp_injective (add_right_cancel h)
  norm_num at this

/-- **The discrete logistic model** (Cox 1972, Equation (21)): odds ratio `ψ`, baseline event
probability `p`, event probability `ψ p / (1 - p + ψ p)`. As `p → 0` the ratio of the event
probabilities tends to `ψ`, the continuous time hazard ratio. -/
theorem tendsto_logistic_ratio (ψ : ℝ) :
    Tendsto (fun p : ℝ => ψ / (1 - p + ψ * p)) (𝓝 0) (𝓝 ψ) := by
  have : Tendsto (fun p : ℝ => ψ / (1 - p + ψ * p)) (𝓝 0) (𝓝 (ψ / (1 - 0 + ψ * 0))) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.sub tendsto_id).add
      (tendsto_const_nhds.mul tendsto_id)) (by norm_num)
  simpa using this

/-- The event probability over the baseline probability in the discrete logistic model is
`ψ / (1 - p + ψ p)`. -/
theorem logistic_prob_div {ψ p : ℝ} (hp : p ≠ 0) :
    ψ * p / (1 - p + ψ * p) / p = ψ / (1 - p + ψ * p) := by
  rw [div_div, mul_comm (1 - p + ψ * p) p, ← div_div, mul_div_cancel_right₀ _ hp]

/-! ### Consistency equations -/

/-- **The dimension of the consistency relations for six treatments.** The 15 contrasts are
determined by five basic parameters, and the consistency equations cut out a space of
codimension 10. -/
theorem consistency_dimension :
    Module.finrank ℝ (antisymmetricContrasts (Fin 6)) = 15 ∧
      Module.finrank ℝ (consistentContrasts (Fin 6)) = 5 ∧
      Module.finrank ℝ (antisymmetricContrasts (Fin 6)) -
        Module.finrank ℝ (consistentContrasts (Fin 6)) = 10 := by
  have h1 := finrank_consistentContrasts_add_one (K := Fin 6) 0
  have h2 := (consistentContrasts_loop_count (K := Fin 6) 0).1
  simp only [Fintype.card_fin] at h1 h2
  have h5 : Module.finrank ℝ (consistentContrasts (Fin 6)) = 5 := by omega
  refine ⟨by rw [h2]; decide, h5, by rw [h2, h5]; decide⟩

/-! ### Identification across follow-up times -/

/-- Treatments compared at some follow-up time. -/
def UnionEdge {P K : Type*} (E : P → K → K → Prop) (a b : K) : Prop := ∃ u, E u a b ∨ E u b a

/-- **Identification with a constant log hazard ratio.** If the effects `δ` (relative to an
arbitrary reference) are constant over time and two candidate vectors agree on every contrast
observed at some time, they agree on every contrast once the union of the comparison graphs is
connected. -/
theorem contrast_eq_of_connected {P K : Type*} {E : P → K → K → Prop} {δ δ' : K → ℝ}
    (hobs : ∀ u a b, E u a b → δ b - δ a = δ' b - δ' a)
    (hconn : ∀ a b, Relation.ReflTransGen (UnionEdge E) a b) (a b : K) :
    δ b - δ a = δ' b - δ' a := by
  suffices h : δ b - δ' b = δ a - δ' a by linarith
  induction hconn a b with
  | refl => rfl
  | tail _ hcb ih =>
    obtain ⟨u, h | h⟩ := hcb
    · linarith [hobs u _ _ h]
    · linarith [hobs u _ _ h]

/-- **Non identification with time-varying effects.** If at time `u₀` no comparison joins a set
`A` of treatments to its complement, shifting the effects at `u₀` by `1` on `A` leaves every
observed contrast at every time unchanged but changes the contrast at `u₀` between `a ∈ A` and
`b ∉ A`. -/
theorem not_identified_of_isolated {P K : Type*} [DecidableEq P] {E : P → K → K → Prop}
    (δ : P → K → ℝ) {u₀ : P} {A : Set K} [DecidablePred (· ∈ A)]
    (hA : ∀ a b, E u₀ a b → (a ∈ A ↔ b ∈ A)) {a b : K} (ha : a ∈ A) (hb : b ∉ A) :
    let δ' : P → K → ℝ := fun u k => δ u k + if u = u₀ ∧ k ∈ A then 1 else 0
    (∀ u x y, E u x y → δ' u y - δ' u x = δ u y - δ u x) ∧
      δ' u₀ b - δ' u₀ a ≠ δ u₀ b - δ u₀ a := by
  intro δ'
  refine ⟨fun u x y h => ?_, ?_⟩
  · by_cases hu : u = u₀
    · subst hu
      by_cases hx : x ∈ A
      · simp [δ', hx, (hA x y h).1 hx]
      · have hy : y ∉ A := fun hy => hx ((hA x y h).2 hy)
        simp [δ', hx, hy]
    · simp [δ', hu]
  · simp [δ', ha, hb]

end MultipleFollowUp

end NetworkMetaAnalysis

end CausalInference
