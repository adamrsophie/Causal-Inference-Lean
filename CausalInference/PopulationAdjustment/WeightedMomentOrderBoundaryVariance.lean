/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedMomentOrderBoundaryOutcome

/-!
# Weights of infinite second moment: the effective sample size and the second moment

When the population weight `w* = exp(β*ᵀ(φ - t))` has `E[w*] < ∞` but `E[w*²] = ∞`, the weighted
arm mean is still consistent under first moments of the tilts
(`tendstoInMeasure_sampleBalancedArmMean_of_mgf`). This file proves two consequences of
`E[w*²] = ∞`.

**The effective sample size of the sample weights.** The effective sample size fraction
`ess(c) / n` of the entropy balancing weights `c` themselves (at the sample dual minimizer, not
at `β*`) tends to zero in probability (`tendstoInMeasure_ess_balancingWeights_div_zero`). The
fraction is `Dₙ(β̂)² / Qₙ(β̂)` with the sample means `Dₙ(β) = n⁻¹ ∑ᵢ exp(βᵀ(φᵢ - t))` and
`Qₙ(β) = n⁻¹ ∑ᵢ exp(βᵀ(φᵢ - t))²` (`ess_balancingWeights_div_eq`); `Dₙ(β̂) → E[w*]` by the
uniform law of large numbers, and `Qₙ(β̂)` exceeds the sample mean of the truncation
`min(exp(β̂ᵀ(φ - t))², M)`, which converges to `E[min(w*², M)]`, unbounded in `M`.

**The influence function on the exponential law.** For the coin trial over the standard
exponential law with `Y(true) = 1 + 2X`, `Y(false) = X` and `t ≥ 2`, every function
`w*(X) (1{A = true} (Y - μ) - κ (X - t))` is not square integrable
(`not_integrable_sq_influence_momentOrderExpLaw`), for all real `μ` and `κ`.

**The exponential law at `t ≥ 2`.** The effective sample size fraction of the sample weights
tends to zero in probability (`momentOrderExpLaw_ess_balancingWeights_div_tendsto_zero`).

## Main results

* `ess_balancingWeights_div_eq`, `tendstoInMeasure_ess_balancingWeights_div_zero`.
* `exp_le_mul_sq_add_of_ne`, `not_integrable_sq_mul_affine_momentOrderExpLaw`,
  `not_integrable_sq_influence_momentOrderExpLaw`.
* `momentOrderExpLaw_ess_balancingWeights_div_tendsto_zero`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

namespace CausalInference

namespace PopulationAdjustment

open PointTreatment IndirectComparison EffectMeasure

/-! ### The effective sample size of the sample weights -/

section ESS

variable {𝒪 Ω : Type*} [MeasurableSpace 𝒪] [MeasurableSpace Ω] {p : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {O : ℕ → Ω → 𝒪} {f : 𝒪 → Fin p → ℝ} {t : Fin p → ℝ}

omit [MeasurableSpace 𝒪] [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- **The effective sample size fraction of the balancing weights** is
`Dₙ(β̂)² / Qₙ(β̂)` with the sample means `Dₙ(β) = n⁻¹ ∑ᵢ exp(βᵀ(f(Oᵢ) - t))` and
`Qₙ(β) = n⁻¹ ∑ᵢ exp(βᵀ(f(Oᵢ) - t))²` at the dual minimizer `β̂` of the target `s`, for any `t`. -/
theorem ess_balancingWeights_div_eq (f : 𝒪 → Fin p → ℝ) (t s : Fin p → ℝ) {n : ℕ} (hn : 0 < n)
    (ω : Ω) :
    ess (balancingWeights fun j : Fin n => f (O j ω) - s) / n =
      sampleMean (fun z => Real.exp
          (dualMinimizer (fun j : Fin n => f (O j ω) - s) ⬝ᵥ (f z - t))) O n ω ^ 2 /
        sampleMean (fun z => Real.exp
          (dualMinimizer (fun j : Fin n => f (O j ω) - s) ⬝ᵥ (f z - t)) ^ 2) O n ω := by
  set Δ : Fin n → Fin p → ℝ := fun j => f (O j ω) - s with hΔ
  set β := dualMinimizer Δ with hβ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hZ : 0 < partitionFunction Δ β := partitionFunction_pos β
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set K : ℝ := Real.exp (-(β ⬝ᵥ (s - t))) / partitionFunction Δ β with hK
  have hK0 : 0 < K := by rw [hK]; positivity
  set u : Fin n → ℝ := fun i => Real.exp (β ⬝ᵥ (f (O i ω) - t)) with hu
  have hc : ∀ i, balancingWeights Δ i = K * u i := fun i => by
    rw [balancingWeights, entropyWeights, hK, hu]
    have he : Real.exp (β ⬝ᵥ Δ i) =
        Real.exp (β ⬝ᵥ (f (O i ω) - t)) * Real.exp (-(β ⬝ᵥ (s - t))) := by
      rw [← Real.exp_add, hΔ]; congr 1
      simp only [dotProduct_sub]; ring
    rw [← hβ, he]
    field_simp
  have h1 : ∑ i, u i = n * sampleMean (fun z => Real.exp (β ⬝ᵥ (f z - t))) O n ω :=
    sum_fin_eq_natCast_mul_sampleMean (fun z => Real.exp (β ⬝ᵥ (f z - t))) n ω hn
  have h2 : ∑ i, u i ^ 2 = n * sampleMean (fun z => Real.exp (β ⬝ᵥ (f z - t)) ^ 2) O n ω :=
    sum_fin_eq_natCast_mul_sampleMean (fun z => Real.exp (β ⬝ᵥ (f z - t)) ^ 2) n ω hn
  have hs1 : ∑ i, balancingWeights Δ i = K * ∑ i, u i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hc i
  have hs2 : ∑ i, balancingWeights Δ i ^ 2 = K ^ 2 * ∑ i, u i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hc i]; ring
  have hQ : 0 < sampleMean (fun z => Real.exp (β ⬝ᵥ (f z - t)) ^ 2) O n ω := by
    rw [sampleMean]
    exact mul_pos (inv_pos.2 hn') (Finset.sum_pos (fun i _ => by positivity)
      (Finset.nonempty_range_iff.2 hn.ne'))
  rw [ess, hs1, hs2, h1, h2]
  field_simp

/-- **The effective sample size fraction of the sample weights vanishes when the population
weight has an infinite second moment.** Under the margin condition at `t`, reported targets
`tₙ → t` in probability, a minimizer `β*` of the population dual objective with
`E[exp(βᵀ(f - t))] < ∞` for every `β` with `‖β - β*‖ ≤ r`, `r > 0`, and
`E[exp(β*ᵀ(f - t))²] = ∞`, the effective sample size fraction `ess(c) / n` of the entropy
balancing weights `c` at `tₙ` tends to zero in probability. -/
theorem tendstoInMeasure_ess_balancingWeights_div_zero (hO : IsIIDSample O P)
    (hf : Measurable f) {δ : ℝ} (hδ : 0 < δ)
    (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 → δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (f z - t)})
    {tm : ℕ → Ω → Fin p → ℝ} (htm : TendstoInMeasure P tm atTop (fun _ => t))
    {βs : Fin p → ℝ} (hmin : IsMinOn (sharpDualObjective (P.map (O 0)) f t) Set.univ βs)
    {r : ℝ} (hr : 0 < r)
    (hmgf : ∀ β : Fin p → ℝ, ‖β - βs‖ ≤ r →
      Integrable (fun z => Real.exp (β ⬝ᵥ (f z - t))) (P.map (O 0)))
    (hni : ¬ Integrable (fun z => Real.exp (βs ⬝ᵥ (f z - t)) ^ 2) (P.map (O 0))) :
    TendstoInMeasure P (fun n ω => ess (balancingWeights fun j : Fin n => f (O j ω) - tm n ω) / n)
      atTop (fun _ => 0) := by
  have : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  set ν := P.map (O 0) with hν
  obtain ⟨-, hβh⟩ := tendstoInMeasure_dualMinimizer_of_mgf hO hf hδ hmargin htm hmin hr hmgf
  obtain ⟨H, hH, henv⟩ := exists_envelope_of_mgf (G := fun _ => (1 : ℝ)) (ν := ν)
    (fun _ => zero_le_one) hr (fun β hβ => by simpa only [one_mul] using hmgf β hβ)
  set K := Metric.closedBall βs (r / 2) with hK
  have hKc : IsCompact K := isCompact_closedBall βs (r / 2)
  have hKn : K ∈ 𝓝 βs := Metric.closedBall_mem_nhds βs (half_pos hr)
  have hKle : ∀ β ∈ K, ‖β - βs‖ ≤ r / 2 := fun β hβ => by
    rwa [hK, Metric.mem_closedBall, dist_eq_norm] at hβ
  -- the mean of the weights at the sample minimizer
  obtain ⟨hcD, hunifD⟩ := uniform_law_of_large_numbers_real hO hKc
    (ψ := fun z β => Real.exp (β ⬝ᵥ (f z - t)))
    (fun β _ => measurable_exp_dotProduct_sub hf t β)
    (ae_of_all _ fun z => Continuous.continuousOn (by fun_prop)) hH
    (ae_of_all _ fun z β hβ => by
      rw [abs_of_pos (Real.exp_pos _)]
      refine le_trans ?_ (henv β (hKle β hβ) z)
      rw [one_mul]
      exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [norm_nonneg (f z - t)]))
  have hD := hunifD.comp_tendstoInMeasure hKn (hcD.continuousAt hKn) hβh
  set a : ℝ := ∫ z, Real.exp (βs ⬝ᵥ (f z - t)) ∂ν with ha
  have ha0 : 0 < a := by
    rw [ha, integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
      (hmgf βs (by rw [sub_self, norm_zero]; exact hr.le))]
    have : Function.support (fun z => Real.exp (βs ⬝ᵥ (f z - t))) = Set.univ :=
      Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
    rw [this, measure_univ]; exact one_pos
  -- the truncated second moments are unbounded
  have hw2 : Measurable fun z => Real.exp (βs ⬝ᵥ (f z - t)) ^ 2 :=
    (measurable_exp_dotProduct_sub hf t βs).pow_const 2
  have hlin : ∫⁻ z, ENNReal.ofReal (Real.exp (βs ⬝ᵥ (f z - t)) ^ 2) ∂ν = ⊤ := by
    by_contra h
    exact hni ⟨hw2.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun z => sq_nonneg _)).2 (lt_top_iff_ne_top.2 h)⟩
  have hmt : ∀ M : ℕ, Measurable fun z => min (Real.exp (βs ⬝ᵥ (f z - t)) ^ 2) (M : ℝ) :=
    fun M => hw2.min measurable_const
  have hsup : ⨆ M : ℕ, ∫⁻ z, ENNReal.ofReal (min (Real.exp (βs ⬝ᵥ (f z - t)) ^ 2) (M : ℝ)) ∂ν
      = ⊤ := by
    rw [← lintegral_iSup (fun M => (hmt M).ennreal_ofReal) (fun M N hMN z =>
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hMN)))]
    simp only [iSup_ofReal_min_natCast]
    exact hlin
  refine tendstoInMeasure_of_good_events fun η hη κ hκ => ?_
  set L : ℝ := 4 * a ^ 2 / η + 1 with hL
  have hL0 : 0 < L := by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ENNReal.ofReal (2 * L) <
      ∫⁻ z, ENNReal.ofReal (min (Real.exp (βs ⬝ᵥ (f z - t)) ^ 2) (M : ℝ)) ∂ν := by
    rw [← lt_iSup_iff, hsup]; exact ENNReal.ofReal_lt_top
  have hmi : Integrable (fun z => min (Real.exp (βs ⬝ᵥ (f z - t)) ^ 2) (M : ℝ)) ν :=
    (integrable_const (M : ℝ)).mono' (hmt M).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg M))]
      exact min_le_right _ _)
  set c : ℝ := ∫ z, min (Real.exp (βs ⬝ᵥ (f z - t)) ^ 2) (M : ℝ) ∂ν with hc
  have hcL : 2 * L < c := by
    rw [← ofReal_integral_eq_lintegral_ofReal hmi
      (ae_of_all _ fun z => le_min (sq_nonneg _) (Nat.cast_nonneg M))] at hM
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hM
  -- the truncated second moment at the sample minimizer
  obtain ⟨hcQ, hunifQ⟩ := uniform_law_of_large_numbers_real hO hKc
    (ψ := fun z β => min (Real.exp (β ⬝ᵥ (f z - t)) ^ 2) (M : ℝ))
    (fun β _ => ((measurable_exp_dotProduct_sub hf t β).pow_const 2).min measurable_const)
    (ae_of_all _ fun z => Continuous.continuousOn
      (Continuous.min (by fun_prop) continuous_const)) (integrable_const (M : ℝ))
    (ae_of_all _ fun z β _ => by
      rw [abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg M))]
      exact min_le_right _ _)
  have hQ := hunifQ.comp_tendstoInMeasure hKn (hcQ.continuousAt hKn) hβh
  have h1 := hD.withProbTendingToOne_dist_lt ha0
  have h2 := hQ.withProbTendingToOne_dist_lt (half_pos (hL0.trans (by linarith : L < c)))
  refine ⟨_, ((withProbTendingToOne_pos (P := P)).inter (h1.inter h2)).eventually_le hκ,
    Eventually.of_forall fun n ω hω => ?_⟩
  obtain ⟨hn, hd1, hd2⟩ := hω
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hn hd1 hd2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set β := dualMinimizer fun j : Fin n => f (O j ω) - tm n ω with hβ
  set m1 := sampleMean (fun z => Real.exp (β ⬝ᵥ (f z - t))) O n ω with hm1
  set q := sampleMean (fun z => Real.exp (β ⬝ᵥ (f z - t)) ^ 2) O n ω with hq
  set m2 := sampleMean (fun z => min (Real.exp (β ⬝ᵥ (f z - t)) ^ 2) (M : ℝ)) O n ω with hm2
  have hqm : m2 ≤ q := by
    rw [hm2, hq, sampleMean, sampleMean]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => min_le_left _ _)
      (inv_nonneg.2 hn'.le)
  have hm1pos : 0 < m1 := by
    rw [hm1, sampleMean]
    exact mul_pos (inv_pos.2 hn') (Finset.sum_pos (fun i _ => Real.exp_pos _)
      (Finset.nonempty_range_iff.2 hn.ne'))
  have hm1a : m1 < 2 * a := by have := (abs_lt.1 hd1).2; linarith
  have hm2K : L < m2 := by have := (abs_lt.1 hd2).1; linarith
  have hqpos : 0 < q := hL0.trans (hm2K.trans_le hqm)
  rw [ess_balancingWeights_div_eq f t (tm n ω) hn ω, ← hβ, ← hm1, ← hq, dist_zero_right,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), div_lt_iff₀ hqpos]
  have h4 : m1 ^ 2 < 4 * a ^ 2 := by nlinarith
  have h5 : η * L = 4 * a ^ 2 + η := by rw [hL]; field_simp
  nlinarith

end ESS

/-! ### The influence function on the exponential law -/

section Influence

/-- **A pointwise bound for a nonzero slope.** For `α ≠ 0` and `c ≥ 0` there is `B` with
`exp(c u) ≤ exp(c u) (α u + γ)² + B` for every real `u`. -/
theorem exp_le_mul_sq_add_of_ne {c α γ : ℝ} (hc : 0 ≤ c) (hα : α ≠ 0) :
    ∃ B, ∀ u : ℝ, Real.exp (c * u) ≤ Real.exp (c * u) * (α * u + γ) ^ 2 + B := by
  set R : ℝ := (1 + |γ|) / |α| with hR
  have hα' : 0 < |α| := abs_pos.2 hα
  refine ⟨Real.exp (c * R), fun u => ?_⟩
  have he := Real.exp_pos (c * u)
  have hB := Real.exp_pos (c * R)
  by_cases hbig : 1 ≤ |α * u + γ|
  · have h1 : 1 ≤ (α * u + γ) ^ 2 := by
      rw [← sq_abs]; nlinarith
    have := le_mul_of_one_le_right he.le h1
    linarith
  · replace hbig := not_le.1 hbig
    have hu : |u| ≤ R := by
      rw [hR, le_div_iff₀ hα', mul_comm, ← abs_mul]
      have := abs_add_le (α * u + γ) (-γ)
      rw [abs_neg, add_neg_cancel_right] at this
      linarith
    have hb : Real.exp (c * u) ≤ Real.exp (c * R) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu) hc)
    have := mul_nonneg he.le (sq_nonneg (α * u + γ))
    linarith

/-- **The weighted affine function has an infinite second moment on the exponential law at
`t ≥ 2`.** With `w* = exp(β*(X - t))`, `β* = 1 - 1/t`, and `α ≠ 0`,
`E[(w* (α (X - t) + γ))²] = ∞` under the standard exponential law. -/
theorem not_integrable_sq_mul_affine_momentOrderExpLaw {t : ℝ} (ht : 2 ≤ t) {α : ℝ}
    (hα : α ≠ 0) (γ : ℝ) :
    ¬ Integrable (fun y : Fin 1 → ℝ =>
      (Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t)) *
        (α * (y 0 - t) + γ)) ^ 2) momentOrderExpLaw := by
  intro h
  have ht0 : 0 < t := by linarith
  have hc : (0 : ℝ) ≤ 2 * (1 - 1 / t) := by
    have : 1 / t ≤ 1 / 2 := by rw [div_le_div_iff₀ ht0 two_pos]; linarith
    linarith
  obtain ⟨B, hB⟩ := exp_le_mul_sq_add_of_ne (γ := γ) hc hα
  have hdot : ∀ y : Fin 1 → ℝ, featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t) =
      (1 - 1 / t) * (y 0 - t) := fun y => by simp [dotProduct, featureLineVec]
  have hni : ¬ Integrable (fun y => Real.exp (2 * (featureLineVec (1 - 1 / t) ⬝ᵥ
      (y - featureLineVec t)))) momentOrderExpLaw := by
    rw [integrable_exp_directional_momentOrderExpLaw_iff]
    change ¬ 2 * (1 - 1 / t) < 1
    have : 1 / t ≤ 1 / 2 := by rw [div_le_div_iff₀ ht0 two_pos]; linarith
    linarith
  apply hni
  refine (h.add (integrable_const B)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hdot y]
  simp only [Pi.add_apply]
  rw [hdot y, mul_pow, ← Real.exp_nat_mul]
  have := hB (y 0 - t)
  rw [show (2 : ℕ) * ((1 - 1 / t) * (y 0 - t)) = 2 * (1 - 1 / t) * (y 0 - t) by push_cast; ring,
    show 2 * ((1 - 1 / t) * (y 0 - t)) = 2 * (1 - 1 / t) * (y 0 - t) by ring]
  exact this

/-- **Infinite variance of the weighted influence form on the exponential law at `t ≥ 2`.** In
the coin trial over the standard exponential law with `Y(true) = 1 + 2X`, `Y(false) = X` and
`t ≥ 2`, for all real `μ` and `κ` the function
`w*(X) (1{A = true} (Y - μ) - κ (X - t))`, `w* = exp(β*(X - t))`, `β* = 1 - 1/t`, is not square
integrable under the record law. -/
theorem not_integrable_sq_influence_momentOrderExpLaw {t : ℝ} (ht : 2 ≤ t) (μ κ : ℝ) :
    ¬ Integrable (fun z : (Fin 1 → ℝ) × Bool × ℝ =>
      (Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (z.1 - featureLineVec t)) *
        (armIndObs true z * (z.2.2 - μ) - κ * (z.1 0 - t))) ^ 2)
      ((sharpInstLaw momentOrderExpLaw sharpInstOutcome).map
        (sharpInstSample momentOrderExpLaw sharpInstOutcome 0)) := by
  intro h
  have hm : Measurable fun z : (Fin 1 → ℝ) × Bool × ℝ =>
      (Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (z.1 - featureLineVec t)) *
        (armIndObs true z * (z.2.2 - μ) - κ * (z.1 0 - t))) ^ 2 :=
    ((measurable_exp_dotProduct_sub measurable_fst _ _).mul
      (((measurable_armIndObs true).mul (measurable_snd.snd.sub_const μ)).sub
        ((((measurable_pi_apply 0).comp measurable_fst).sub_const t).const_mul κ))).pow_const 2
  rw [map_sharpInstSample measurable_sharpInstOutcome 0, ipdLaw_sharpInstTrial,
    integrable_map_measure hm.aestronglyMeasurable
      (measurable_sharpInstRecord measurable_sharpInstOutcome).aemeasurable] at h
  have hae := h.prod_left_ae
  rw [ae_iff_of_countable] at hae
  have hpos : ∀ b : Bool, halfLaw {b} ≠ 0 := fun b => by
    cases b <;> simp [halfLaw, stratumLaw]
  by_cases hκ : κ = 0
  · refine not_integrable_sq_mul_affine_momentOrderExpLaw ht (α := 2) two_ne_zero
      (1 + 2 * t - μ) ((hae true (hpos true)).congr (ae_of_all _ fun x => ?_))
    simp [sharpInstRecord, armIndObs, Trial.obsOutcome, sharpInstTrial, sharpInstOutcome, hκ]
    ring_nf
  · refine not_integrable_sq_mul_affine_momentOrderExpLaw ht (α := -κ) (neg_ne_zero.2 hκ) 0
      ((hae false (hpos false)).congr (ae_of_all _ fun x => ?_))
    simp [sharpInstRecord, armIndObs, Trial.obsOutcome, sharpInstTrial, sharpInstOutcome]

end Influence

/-! ### The effective sample size on the exponential law -/

/-- **The effective sample size fraction on the exponential law at `t ≥ 2`.** In the coin trial
over the standard exponential law with any measurable outcomes, at targets `tₙ → t` with `t ≥ 2`,
the effective sample size fraction `ess(c) / n` of the entropy balancing weights tends to zero in
probability. -/
theorem momentOrderExpLaw_ess_balancingWeights_div_tendsto_zero {f : Bool → (Fin 1 → ℝ) → ℝ}
    (hf : ∀ a, Measurable (f a)) {t : ℝ} (ht : 2 ≤ t) {tn : ℕ → Fin 1 → ℝ}
    (htn : Tendsto tn atTop (𝓝 (featureLineVec t))) :
    TendstoInMeasure (sharpInstLaw momentOrderExpLaw f)
      (fun n ω => ess (balancingWeights fun j : Fin n =>
        id (sharpInstSample momentOrderExpLaw f j ω).1 - tn n) / n) atTop (fun _ => 0) := by
  have ht0 : 0 < t := by linarith
  obtain ⟨δ, hδ, hmargin⟩ := exists_margin_sharpInst hf (mem_interior_momentOrderExpLaw ht0)
  have hcov : Measurable (sharpInstTrial momentOrderExpLaw f).obsOutcome :=
    measurable_obsOutcome_bool measurable_snd ((hf true).comp measurable_fst)
      ((hf false).comp measurable_fst)
  have hmin' : IsMinOn (sharpDualObjective ((sharpInstLaw momentOrderExpLaw f).map
      (sharpInstSample momentOrderExpLaw f 0)) (fun z => id z.1) (featureLineVec t)) Set.univ
      (featureLineVec (1 - 1 / t)) := by
    rw [map_sharpInstSample hf 0, sharpDualObjective_ipdLaw measurable_fst measurable_snd hcov
      measurable_id _, sharpInstTrial_covLaw]
    exact isMinOn_sharpDualObjective_momentOrderExpLaw ht0
  have hr : (0 : ℝ) < 1 / (2 * t) := by positivity
  have h3 : 1 / (2 * t) < 1 / t := by rw [div_lt_div_iff₀ (by positivity) ht0]; linarith
  refine tendstoInMeasure_ess_balancingWeights_div_zero (isIIDSample_sharpInstSample hf)
    (f := fun z : (Fin 1 → ℝ) × Bool × ℝ => id z.1) (measurable_id.comp measurable_fst) hδ
    hmargin (tm := fun n _ => tn n)
    (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => htn)) hmin' hr (fun β hβ => ?_) ?_
  · have hm : Measurable fun y : Fin 1 → ℝ => Real.exp (β ⬝ᵥ (y - featureLineVec t)) :=
      measurable_exp_dotProduct_sub measurable_id _ β
    simp only [id]
    rw [map_sharpInstSample hf 0, integrable_fst_ipdLaw_iff measurable_fst measurable_snd hcov hm,
      sharpInstTrial_covLaw]
    refine integrable_exp_momentOrderExpLaw_of_le t ?_
    have h1 := apply_zero_le_of_norm_sub_le hβ
    have h2 : featureLineVec (1 - 1 / t) 0 = 1 - 1 / t := rfl
    linarith
  · have hm : Measurable fun y : Fin 1 → ℝ =>
        Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t)) ^ 2 :=
      (measurable_exp_dotProduct_sub measurable_id _ _).pow_const 2
    simp only [id]
    rw [map_sharpInstSample hf 0, integrable_fst_ipdLaw_iff measurable_fst measurable_snd hcov hm,
      sharpInstTrial_covLaw]
    rw [show (fun y : Fin 1 → ℝ =>
        Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t)) ^ 2) = fun y =>
        Real.exp (2 * (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t))) from
        funext fun y => by rw [← Real.exp_nat_mul]; norm_num,
      integrable_exp_directional_momentOrderExpLaw_iff]
    change ¬ 2 * (1 - 1 / t) < 1
    have : 1 / t ≤ 1 / 2 := by rw [div_le_div_iff₀ ht0 two_pos]; linarith
    linarith

end PopulationAdjustment

end CausalInference
