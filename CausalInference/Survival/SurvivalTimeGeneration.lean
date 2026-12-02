/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Survival.ContinuousTime
public import CausalInference.Survival.HazardMixtureGeneral
public import CausalInference.BiasAnalysis.Distributions

/-!
# Generating survival times under proportional hazards

A cumulative baseline hazard `H₀ : ℝ → ℝ` that is continuous and strictly increasing on
`[0, ∞)`, with `H₀ 0 = 0` and `H₀ t → ∞`, maps `[0, ∞)` onto `[0, ∞)`. For a relative hazard
`ρ > 0` (in a proportional hazards model `ρ = exp η` with the linear predictor `η`) and
`u ∈ (0, 1)`, the generated time is

  `T(u) = H₀⁻¹(-log u / ρ)`,

the formula of Bender, Augustin and Blettner (2005), Equation (6), with `ρ = exp(β'x)`.
When `U` is uniform on `(0, 1)`, `P(T(U) > t) = exp(-ρ H₀(t))` for every `t ≥ 0`.

## Main definitions

* `genTime H₀ ρ u`: `H₀⁻¹(-log u / ρ)`, the inverse taken on `[0, ∞)`.
* `uniformLaw`: Lebesgue measure on `(0, 1)`, the law of a standard uniform variable.
* `gompertzCumHazard lam α t = (lam / α) (exp(α t) - 1)`; `gompertzTime`: Bender's Gompertz
  formula `(1 / α) log(1 - α log u / (lam ρ))`.

## Main results

* `lt_genTime_iff`: `t < T(u) ↔ ρ H₀(t) < -log u`; `uniformLaw_genTime_gt`:
  `P(T(U) > t) = exp(-ρ H₀(t))`.
* `uniformLaw_genTime_gt_ph`: with `ρ = exp η` the survival is
  `phSurvival` at the linear predictor; `curveHazard_ph`: the hazard of
  that survival curve is `exp η · h₀(t)` wherever `H₀` has derivative `h₀(t)`, so the hazard
  ratio of two linear predictors is `exp(η₁ - η₀)` at every time.
* `quantile_one_sub_eq_genTime`: the bridge to the generalized inverse
  `BiasAnalysis.Distributions.quantile`. For any law on `ℝ` whose distribution function is
  `1 - exp(-ρ H₀(t))` on `[0, ∞)` and `0` before, `quantile μ (1 - u) = T(u)`. Combined with
  `BiasAnalysis.Distributions.IsUniform.hasLaw_quantile` (inverse transform sampling) this is
  Bender's Equation (5) with `1 - U` in place of `U`.
* Closed forms (Bender et al., Table II): `genTime_exponential` (`-log u / (lam ρ)`),
  `genTime_weibull` (`(-log u / (lam ρ))^(1/ν)`), `genTime_gompertz`
  (`(1/α) log(1 - α log u / (lam ρ))` for `α > 0`), each with its parameter conditions.
* `gompertzCumHazard_hasDerivAt`: the Gompertz hazard is `lam exp(α t)`; Table I of the paper
  prints `exp(α t)` without the scale `lam`, which is the hazard only when `lam = 1`
  (`gompertz_hazard_ne_printed`).
* Gompertz with negative shape. For `α < 0` the cumulative hazard is bounded by `-lam / α`
  (`gompertzCumHazard_lt_bound`) although the hazard `lam exp(α t)` is positive, so the
  condition "the hazard is positive" of Bender's Equation (6) does not make `H₀` invertible
  onto `[0, ∞)` (`gompertz_not_surjective`). The generated time is defined on the event
  `1 - α log u / (lam ρ) > 0` only. That event has probability `1 - exp(lam ρ / α)`
  (`uniformLaw_gompertz_undefined`), and on it `P(T > t) = exp(-ρ H₀(t)) - exp(lam ρ / α)`
  (`uniformLaw_gompertz_gt_neg`). The law is defective: mass `exp(lam ρ / α)` sits at
  `T = ∞`, and adding it back gives `exp(-ρ H₀(t))`.
* `cumHazard_linear_of_exponential`: if the generated times are exponential with rate `μ` for
  one `ρ > 0`, the baseline cumulative hazard is `(μ / ρ) t`: exponential times arise from a
  proportional hazards model only with a constant baseline hazard.

## References

* R. Bender, T. Augustin, M. Blettner, *Generating survival times to simulate Cox proportional
  hazards models*, Statistics in Medicine 24 (2005), Equations (2) to (6), Tables I and II.
* D. R. Cox, *Regression models and life-tables*, Journal of the Royal Statistical Society B 34
  (1972).
-/

@[expose] public section

open Set Function MeasureTheory Filter Topology ProbabilityTheory

namespace CausalInference

namespace Survival

namespace TimeGeneration

open ContinuousTime

/-- The properties of a cumulative baseline hazard used for inversion: continuous and strictly
increasing on `[0, ∞)`, zero at `0`, unbounded. -/
structure IsInvertibleCumHazard (H : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn H (Ici 0)
  strictMonoOn : StrictMonoOn H (Ici 0)
  zero : H 0 = 0
  tendsto : Tendsto H atTop atTop

variable {H : ℝ → ℝ}

theorem IsInvertibleCumHazard.nonneg (hH : IsInvertibleCumHazard H) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ H t := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, hH.zero]
  · rw [← hH.zero]; exact (hH.strictMonoOn self_mem_Ici (le_of_lt h) h).le

/-- Every `y ≥ 0` is a value of `H` on `[0, ∞)` (intermediate value theorem). -/
theorem IsInvertibleCumHazard.exists_eq (hH : IsInvertibleCumHazard H) {y : ℝ} (hy : 0 ≤ y) :
    ∃ t ∈ Ici (0 : ℝ), H t = y := by
  obtain ⟨b, hb, hb0⟩ := ((hH.tendsto.eventually_ge_atTop y).and
    (eventually_ge_atTop 0)).exists
  have hsub := intermediate_value_Icc hb0 (hH.continuousOn.mono Icc_subset_Ici_self)
  obtain ⟨t, ht, hty⟩ := hsub ⟨by rw [hH.zero]; exact hy, hb⟩
  exact ⟨t, ht.1, hty⟩

/-- The generated time `H⁻¹(-log u / ρ)`, the inverse taken on `[0, ∞)`. -/
noncomputable def genTime (H : ℝ → ℝ) (ρ u : ℝ) : ℝ := invFunOn H (Ici 0) (-Real.log u / ρ)

theorem neg_log_div_nonneg {ρ u : ℝ} (hρ : 0 < ρ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 ≤ -Real.log u / ρ :=
  div_nonneg (neg_nonneg.2 (Real.log_nonpos hu.1.le hu.2.le)) hρ.le

theorem genTime_mem (hH : IsInvertibleCumHazard H) {ρ u : ℝ} (hρ : 0 < ρ)
    (hu : u ∈ Ioo (0 : ℝ) 1) : genTime H ρ u ∈ Ici (0 : ℝ) :=
  invFunOn_mem (hH.exists_eq (neg_log_div_nonneg hρ hu))

theorem cumHazard_genTime (hH : IsInvertibleCumHazard H) {ρ u : ℝ} (hρ : 0 < ρ)
    (hu : u ∈ Ioo (0 : ℝ) 1) : H (genTime H ρ u) = -Real.log u / ρ :=
  invFunOn_eq (hH.exists_eq (neg_log_div_nonneg hρ hu))

/-- A time `s ≥ 0` with `H s = -log u / ρ` is the generated time. -/
theorem genTime_eq_of (hH : IsInvertibleCumHazard H) {ρ u s : ℝ} (hρ : 0 < ρ)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hs : 0 ≤ s) (hHs : H s = -Real.log u / ρ) :
    genTime H ρ u = s :=
  hH.strictMonoOn.injOn (genTime_mem hH hρ hu) hs (by rw [cumHazard_genTime hH hρ hu, hHs])

/-- **The Galois property of the generated time.** For `t ≥ 0`,
`t < T(u) ↔ ρ H(t) < -log u`. -/
theorem lt_genTime_iff (hH : IsInvertibleCumHazard H) {ρ u t : ℝ} (hρ : 0 < ρ)
    (hu : u ∈ Ioo (0 : ℝ) 1) (ht : 0 ≤ t) :
    t < genTime H ρ u ↔ ρ * H t < -Real.log u := by
  rw [← hH.strictMonoOn.lt_iff_lt ht (genTime_mem hH hρ hu), cumHazard_genTime hH hρ hu,
    lt_div_iff₀ hρ, mul_comm]

/-- The standard uniform law: Lebesgue measure on `(0, 1)`. -/
noncomputable def uniformLaw : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsProbabilityMeasure uniformLaw :=
  ⟨by simp [uniformLaw, Measure.restrict_apply MeasurableSet.univ]⟩

/-- A set that agrees with `Ioo a b` on `(0, 1)`, with `0 ≤ a ≤ b ≤ 1`, has uniform
probability `b - a`. -/
theorem uniformLaw_of_inter_Ioo {s : Set ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hs : ∀ u ∈ Ioo (0 : ℝ) 1, u ∈ s ↔ a < u ∧ u < b) :
    uniformLaw s = ENNReal.ofReal (b - a) := by
  rw [uniformLaw, Measure.restrict_apply' measurableSet_Ioo, ← Real.volume_Ioo]
  congr 1
  ext u
  simp only [mem_inter_iff, mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩; exact (hs u h2).1 h1
  · rintro ⟨h1, h2⟩
    have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    exact ⟨(hs u hu).2 ⟨h1, h2⟩, hu⟩

/-- A set that agrees with `Ioo 0 a` on `(0, 1)` has uniform probability `a`. -/
theorem uniformLaw_of_inter {s : Set ℝ} {a : ℝ} (ha1 : a ≤ 1)
    (hs : ∀ u ∈ Ioo (0 : ℝ) 1, u ∈ s ↔ u < a) : uniformLaw s = ENNReal.ofReal a := by
  rw [uniformLaw_of_inter_Ioo le_rfl ha1 fun u hu => by rw [hs u hu]; exact
    ⟨fun h => ⟨hu.1, h⟩, fun h => h.2⟩, sub_zero]

/-- **The survival of the generated time.** If `U` is uniform on `(0, 1)` and `H` is an
invertible cumulative hazard, `P(H⁻¹(-log U / ρ) > t) = exp(-ρ H(t))` for `t ≥ 0`. -/
theorem uniformLaw_genTime_gt (hH : IsInvertibleCumHazard H) {ρ t : ℝ} (hρ : 0 < ρ)
    (ht : 0 ≤ t) :
    uniformLaw {u | t < genTime H ρ u} = ENNReal.ofReal (Real.exp (-(ρ * H t))) := by
  refine uniformLaw_of_inter
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hρ.le (hH.nonneg ht)))) fun u hu => ?_
  rw [mem_ofPred_eq, lt_genTime_iff hH hρ hu ht, lt_neg, ← Real.log_lt_iff_lt_exp hu.1]

/-- **Proportional hazards.** With the relative hazard `exp η` the generated time has the
survival `exp(-exp(η) H₀(t))` of `phSurvival`. -/
theorem uniformLaw_genTime_gt_ph {𝒳 : Type*} (hH : IsInvertibleCumHazard H) (η : 𝒳 → ℝ)
    (x : 𝒳) {t : ℝ} (ht : 0 ≤ t) :
    uniformLaw {u | t < genTime H (Real.exp (η x)) u} =
      ENNReal.ofReal (phSurvival H (fun x => Real.exp (η x)) x t) :=
  uniformLaw_genTime_gt hH (Real.exp_pos _) ht

/-- **Bridge to the generalized inverse.** If `μ` has distribution function `1 - exp(-ρ H(t))`
for `t ≥ 0` and `0` for `t < 0`, then `quantile μ (1 - u) = H⁻¹(-log u / ρ)` for
`u ∈ (0, 1)`. -/
theorem quantile_one_sub_eq_genTime (hH : IsInvertibleCumHazard H) {ρ : ℝ} (hρ : 0 < ρ)
    {μ : Measure ℝ} (hF : ∀ t, 0 ≤ t → cdf μ t = 1 - Real.exp (-(ρ * H t)))
    (hF0 : ∀ t, t < 0 → cdf μ t = 0) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    BiasAnalysis.Distributions.quantile μ (1 - u) = genTime H ρ u := by
  have hu' : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hG := genTime_mem hH hρ hu
  have hval : Real.exp (-(ρ * H (genTime H ρ u))) = u := by
    rw [cumHazard_genTime hH hρ hu, mul_div_cancel₀ _ hρ.ne', neg_neg, Real.exp_log hu.1]
  refine le_antisymm ((BiasAnalysis.Distributions.quantile_le_iff hu' _).2 ?_) ?_
  · rw [hF _ hG, hval]
  · set q := BiasAnalysis.Distributions.quantile μ (1 - u)
    have hq := (BiasAnalysis.Distributions.quantile_le_iff (μ := μ) hu' q).1 le_rfl
    rcases lt_or_ge q 0 with hneg | hq0
    · rw [hF0 q hneg] at hq; linarith [hu.2]
    · rw [hF q hq0] at hq
      have h1 : Real.exp (-(ρ * H q)) ≤ Real.exp (-(ρ * H (genTime H ρ u))) := by
        rw [hval]; linarith
      have h2 : H (genTime H ρ u) ≤ H q := by
        have := Real.exp_le_exp.1 h1
        nlinarith
      exact (hH.strictMonoOn.le_iff_le hG hq0).1 h2

/-! ### Closed forms -/

/-- The exponential cumulative hazard `lam t` is invertible for `lam > 0`. -/
theorem isInvertibleCumHazard_exponential {lam : ℝ} (hlam : 0 < lam) :
    IsInvertibleCumHazard fun t => lam * t where
  continuousOn := (continuous_const.mul continuous_id).continuousOn
  strictMonoOn := fun _ _ _ _ h => mul_lt_mul_of_pos_left h hlam
  zero := mul_zero _
  tendsto := tendsto_id.const_mul_atTop hlam

/-- **Exponential baseline** (Bender et al., Table II): `T = -log u / (lam ρ)`. -/
theorem genTime_exponential {lam ρ u : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    genTime (fun t => lam * t) ρ u = -Real.log u / (lam * ρ) := by
  refine genTime_eq_of (isInvertibleCumHazard_exponential hlam) hρ hu
    (div_nonneg (neg_nonneg.2 (Real.log_nonpos hu.1.le hu.2.le)) (by positivity)) ?_
  field_simp

/-- The Weibull cumulative hazard `lam t^ν` is invertible for `lam > 0`, `ν > 0`. -/
theorem isInvertibleCumHazard_weibull {lam ν : ℝ} (hlam : 0 < lam) (hν : 0 < ν) :
    IsInvertibleCumHazard fun t => lam * t ^ ν where
  continuousOn := (continuous_const.mul (Real.continuous_rpow_const hν.le)).continuousOn
  strictMonoOn := fun _ ha _ _ h =>
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha h hν) hlam
  zero := by simp [Real.zero_rpow hν.ne']
  tendsto := (tendsto_rpow_atTop hν).const_mul_atTop hlam

/-- **Weibull baseline** (Bender et al., Table II): `T = (-log u / (lam ρ))^(1/ν)`. -/
theorem genTime_weibull {lam ν ρ u : ℝ} (hlam : 0 < lam) (hν : 0 < ν) (hρ : 0 < ρ)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    genTime (fun t => lam * t ^ ν) ρ u = (-Real.log u / (lam * ρ)) ^ ν⁻¹ := by
  have h0 : 0 ≤ -Real.log u / (lam * ρ) :=
    div_nonneg (neg_nonneg.2 (Real.log_nonpos hu.1.le hu.2.le)) (by positivity)
  refine genTime_eq_of (isInvertibleCumHazard_weibull hlam hν) hρ hu
    (Real.rpow_nonneg h0 _) ?_
  rw [Real.rpow_inv_rpow h0 hν.ne']
  field_simp

/-- The Gompertz cumulative hazard `(lam / α) (exp(α t) - 1)`. -/
noncomputable def gompertzCumHazard (lam α t : ℝ) : ℝ := lam / α * (Real.exp (α * t) - 1)

/-- **The Gompertz hazard is `lam exp(α t)`** for `α ≠ 0`. -/
theorem gompertzCumHazard_hasDerivAt {lam α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    HasDerivAt (gompertzCumHazard lam α) (lam * Real.exp (α * t)) t := by
  have h := ((((hasDerivAt_id t).const_mul α).exp).sub_const 1).const_mul (lam / α)
  simp only [id, mul_one] at h
  change HasDerivAt (fun y => lam / α * (Real.exp (α * y) - 1)) _ t
  convert h using 1
  field_simp

/-- Table I of Bender et al. prints the Gompertz hazard as `exp(α t)`; the hazard of the
cumulative hazard `(lam / α)(exp(α t) - 1)` is `lam exp(α t)`. At `lam = 2`, `α = 1`, `t = 0`
the two differ. -/
theorem gompertz_hazard_ne_printed :
    deriv (gompertzCumHazard 2 1) 0 ≠ Real.exp (1 * 0) := by
  rw [(gompertzCumHazard_hasDerivAt one_ne_zero 0).deriv]
  norm_num

theorem gompertzCumHazard_strictMono {lam α : ℝ} (hlam : 0 < lam) (hα : α ≠ 0) :
    StrictMono (gompertzCumHazard lam α) := by
  intro a b hab
  unfold gompertzCumHazard
  rcases hα.lt_or_gt with hneg | hpos
  · have : Real.exp (α * b) < Real.exp (α * a) := Real.exp_lt_exp.2 (by nlinarith)
    have hd : lam / α < 0 := div_neg_of_pos_of_neg hlam hneg
    nlinarith
  · have : Real.exp (α * a) < Real.exp (α * b) := Real.exp_lt_exp.2 (by nlinarith)
    have hd : 0 < lam / α := div_pos hlam hpos
    nlinarith

/-- The Gompertz cumulative hazard is invertible for `lam > 0`, `α > 0`. -/
theorem isInvertibleCumHazard_gompertz {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    IsInvertibleCumHazard (gompertzCumHazard lam α) where
  continuousOn := by unfold gompertzCumHazard; fun_prop
  strictMonoOn := (gompertzCumHazard_strictMono hlam hα.ne').strictMonoOn _
  zero := by simp [gompertzCumHazard]
  tendsto := by
    refine Tendsto.const_mul_atTop (div_pos hlam hα) ?_
    refine tendsto_atTop_add_const_right _ (-1) ?_
    exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hα)

/-- Bender's Gompertz formula `(1 / α) log(1 - α log u / (lam ρ))`. -/
noncomputable def gompertzTime (lam α ρ u : ℝ) : ℝ :=
  1 / α * Real.log (1 - α * Real.log u / (lam * ρ))

/-- **Gompertz baseline, positive shape** (Bender et al., Table II). -/
theorem genTime_gompertz {lam α ρ u : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hρ : 0 < ρ)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    genTime (gompertzCumHazard lam α) ρ u = gompertzTime lam α ρ u := by
  have hl : 0 ≤ -Real.log u := neg_nonneg.2 (Real.log_nonpos hu.1.le hu.2.le)
  have harg : 1 ≤ 1 - α * Real.log u / (lam * ρ) := by
    have : 0 ≤ -(α * Real.log u) / (lam * ρ) := div_nonneg (by nlinarith) (by positivity)
    rw [neg_div] at this; linarith
  refine genTime_eq_of (isInvertibleCumHazard_gompertz hlam hα) hρ hu
    (mul_nonneg (by positivity) (Real.log_nonneg harg)) ?_
  unfold gompertzCumHazard gompertzTime
  rw [← mul_assoc, mul_one_div_cancel hα.ne', one_mul, Real.exp_log (by linarith)]
  field_simp
  ring

/-! ### Gompertz with negative shape: a defective law -/

/-- For `α < 0` the Gompertz cumulative hazard stays below `-lam / α`. -/
theorem gompertzCumHazard_lt_bound {lam α : ℝ} (hlam : 0 < lam) (hα : α < 0) (t : ℝ) :
    gompertzCumHazard lam α t < -lam / α := by
  unfold gompertzCumHazard
  have hd : lam / α < 0 := div_neg_of_pos_of_neg hlam hα
  have := Real.exp_pos (α * t)
  rw [neg_div]
  nlinarith

/-- **Positive hazard does not give an invertible cumulative hazard.** For `α < 0` the
Gompertz hazard `lam exp(α t)` is positive, yet the value `-lam / α ≥ 0` is never reached. -/
theorem gompertz_not_surjective {lam α : ℝ} (hlam : 0 < lam) (hα : α < 0) :
    (∀ t, 0 < lam * Real.exp (α * t)) ∧ 0 ≤ -lam / α ∧
      ∀ t, gompertzCumHazard lam α t ≠ -lam / α :=
  ⟨fun t => mul_pos hlam (Real.exp_pos _),
    by rw [neg_div]; exact neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos hlam.le hα.le),
    fun t => (gompertzCumHazard_lt_bound hlam hα t).ne⟩

/-- **The undefined event.** For `α < 0` the argument `1 - α log u / (lam ρ)` of Bender's
logarithm is nonpositive with probability `exp(lam ρ / α)`. -/
theorem uniformLaw_gompertz_undefined {lam α ρ : ℝ} (hlam : 0 < lam) (hα : α < 0)
    (hρ : 0 < ρ) :
    uniformLaw {u | 1 - α * Real.log u / (lam * ρ) ≤ 0} =
      ENNReal.ofReal (Real.exp (lam * ρ / α)) := by
  have hc : lam * ρ / α < 0 := div_neg_of_pos_of_neg (by positivity) hα
  have ha1 : Real.exp (lam * ρ / α) ≤ 1 := Real.exp_le_one_iff.2 hc.le
  have hcompl : uniformLaw {u | 1 - α * Real.log u / (lam * ρ) ≤ 0}ᶜ =
      ENNReal.ofReal (1 - Real.exp (lam * ρ / α)) := by
    refine uniformLaw_of_inter_Ioo (Real.exp_pos _).le le_rfl fun u hu => ?_
    have hlp : 0 < lam * ρ := by positivity
    rw [mem_compl_iff, mem_ofPred_eq, not_le, ← Real.lt_log_iff_exp_lt hu.1, sub_pos,
      div_lt_one hlp, div_lt_iff_of_neg hα]
    constructor
    · intro h; exact ⟨by linarith, hu.2⟩
    · intro h; linarith [h.1]
  have hm : MeasurableSet {u : ℝ | 1 - α * Real.log u / (lam * ρ) ≤ 0} := by
    have : Measurable fun u : ℝ => 1 - α * Real.log u / (lam * ρ) := by fun_prop
    exact measurableSet_le this measurable_const
  rw [← compl_compl {u : ℝ | 1 - α * Real.log u / (lam * ρ) ≤ 0},
    prob_compl_eq_one_sub hm.compl, hcompl, ENNReal.ofReal_sub _ (Real.exp_pos _).le,
    ENNReal.ofReal_one, ENNReal.sub_sub_cancel ENNReal.one_ne_top
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal ha1)]

/-- **The defective Gompertz law.** For `α < 0` and `t ≥ 0`, on the event where Bender's
formula is defined, `P(T > t) = exp(-ρ H₀(t)) - exp(lam ρ / α)`. The remaining mass
`exp(lam ρ / α)` is the probability that the formula is undefined
(`uniformLaw_gompertz_undefined`). -/
theorem uniformLaw_gompertz_gt_neg {lam α ρ t : ℝ} (hlam : 0 < lam) (hα : α < 0)
    (hρ : 0 < ρ) (ht : 0 ≤ t) :
    uniformLaw {u | 0 < 1 - α * Real.log u / (lam * ρ) ∧ t < gompertzTime lam α ρ u} =
      ENNReal.ofReal (Real.exp (-(ρ * gompertzCumHazard lam α t))) -
        ENNReal.ofReal (Real.exp (lam * ρ / α)) := by
  have hlp : 0 < lam * ρ := by positivity
  set a := Real.exp (lam * ρ / α)
  set b := Real.exp (-(ρ * gompertzCumHazard lam α t))
  have hb1 : b ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hρ.le
    (by rw [← (show gompertzCumHazard lam α 0 = 0 by simp [gompertzCumHazard])]
        exact (gompertzCumHazard_strictMono hlam hα.ne).monotone ht)))
  have hab : a ≤ b := by
    refine Real.exp_le_exp.2 ?_
    have h1 := gompertzCumHazard_lt_bound hlam hα t
    have h2 : lam * ρ / α = ρ * (-lam / α) * (-1) := by ring
    rw [h2]
    nlinarith
  -- the set is `{u ∈ (0,1) | a < u < b}`, the difference of two initial intervals
  have hA : ∀ u ∈ Ioo (0 : ℝ) 1, (0 < 1 - α * Real.log u / (lam * ρ) ↔ a < u) := by
    intro u hu
    rw [sub_pos, div_lt_one hlp, ← Real.lt_log_iff_exp_lt hu.1, div_lt_iff_of_neg hα]
    constructor <;> intro h <;> linarith
  have hB : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < 1 - α * Real.log u / (lam * ρ) →
      (t < gompertzTime lam α ρ u ↔ u < b) := by
    intro u hu hpos
    unfold gompertzTime
    rw [one_div, ← div_eq_inv_mul, lt_div_iff_of_neg hα, Real.log_lt_iff_lt_exp hpos,
      ← Real.log_lt_iff_lt_exp hu.1]
    unfold gompertzCumHazard
    have hna : 0 < -α := neg_pos.2 hα
    rw [show -(ρ * (lam / α * (Real.exp (α * t) - 1))) =
        (Real.exp (t * α) - 1) * (lam * ρ) / -α by field_simp,
      lt_div_iff₀ hna, sub_lt_comm, lt_div_iff₀ hlp]
    constructor <;> intro h <;> linarith
  rw [← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  refine uniformLaw_of_inter_Ioo (Real.exp_pos _).le hb1 fun u hu => ?_
  rw [mem_ofPred_eq, hA u hu]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (hB u hu ((hA u hu).2 h1)).1 h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (hB u hu ((hA u hu).2 h1)).2 h2⟩

/-! ### Exponential times need a constant baseline -/

/-- **Exponential times arise only from a constant baseline hazard.** If for one `ρ > 0` the
generated survival `exp(-ρ H₀(t))` equals the exponential survival `exp(-μ t)` at every
`t ≥ 0`, then `H₀(t) = (μ / ρ) t` on `[0, ∞)`: the baseline hazard is the constant `μ / ρ`. -/
theorem cumHazard_linear_of_exponential {ρ μ : ℝ} (hρ : 0 < ρ)
    (h : ∀ t, 0 ≤ t → Real.exp (-(ρ * H t)) = Real.exp (-(μ * t))) {t : ℝ} (ht : 0 ≤ t) :
    H t = μ / ρ * t := by
  have := Real.exp_injective (h t ht)
  field_simp
  linarith

end TimeGeneration

end Survival

end CausalInference
