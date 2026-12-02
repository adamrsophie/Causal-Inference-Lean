/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedMomentOrderBoundaryDual
public import CausalInference.PopulationAdjustment.WeightedNormalityRoot

/-!
# Weighted means under first moments of the tilts

The consistency theorems of the weighted arm mean bound the dispersion `∑ᵢ cᵢ²` of the entropy
balancing weights, a second moment argument: they assume `E[exp(2 (1 + ε) β*ᵀ(φ - t))] < ∞`,
the second moment of the population weight `w* = exp(β*ᵀ(φ - t))`. This file proves the
convergence of the weighted means from first moments of the tilts only.

**The ratio.** With the dual minimizer `β̂` of the sample at the target `tₙ`, the weights are
`cᵢ = exp(β̂ᵀ(φᵢ - tₙ)) / Z`. In a ratio `∑ᵢ cᵢ gᵢ / ∑ᵢ cᵢ hᵢ` the normalization `Z` and the
factor `exp(-β̂ᵀ(tₙ - t))` cancel, so the ratio is `Nₙ(β̂) / Dₙ(β̂)` with the sample means
`Nₙ(β) = n⁻¹ ∑ᵢ gᵢ exp(βᵀ(φᵢ - t))` and `Dₙ(β) = n⁻¹ ∑ᵢ hᵢ exp(βᵀ(φᵢ - t))`
(`balancedRatio_eq_sampleMean_div`). If `(1 + |g| + |h|) exp(βᵀ(φ - t))` is integrable for every
`β` in a ball around `β*`, the uniform law of large numbers on the half ball and the consistency
of `β̂` give `Nₙ(β̂) / Dₙ(β̂) → E[g w*] / E[h w*]` (`tendstoInMeasure_balancedRatio_of_mgf`).

**Consequences.**

* The weighted arm mean converges in probability to the tilted arm mean `tiltArmMean` at `β*`
  (`tendstoInMeasure_sampleBalancedArmMean_of_mgf`).
* The population tilt balances the features: `E[(φ - t)ₖ w*] = 0`
  (`integral_feature_mul_exp_eq_zero_of_mgf`), since the weights balance the sample exactly.

## Main results

* `balancedRatio_eq_sampleMean_div`, `tendstoInMeasure_balancedRatio_of_mgf`.
* `tendstoInMeasure_sampleBalancedArmMean_of_mgf`.
* `eq_of_tendstoInMeasure_const`, `integral_feature_mul_exp_eq_zero_of_mgf`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

namespace CausalInference

namespace PopulationAdjustment

open PointTreatment IndirectComparison

/-! ### The ratio as a ratio of sample means -/

section Algebra

variable {𝒪 Ω : Type*} {p : ℕ} {O : ℕ → Ω → 𝒪}

/-- The sum of the first `n` terms is `n` times the sample mean. -/
theorem sum_fin_eq_natCast_mul_sampleMean (F : 𝒪 → ℝ) (n : ℕ) (ω : Ω) (hn : 0 < n) :
    ∑ i : Fin n, F (O i ω) = n * sampleMean F O n ω := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sampleMean, ← Fin.sum_univ_eq_sum_range (fun i => F (O i ω)) n, ← mul_assoc,
    mul_inv_cancel₀ hn', one_mul]

/-- **The weighted ratio is a ratio of sample means at the dual minimizer.** For `n > 0`, the
ratio `∑ᵢ cᵢ g(Oᵢ) / ∑ᵢ cᵢ h(Oᵢ)` of the entropy balancing weights `c` at the target `s` equals
`Nₙ(β̂) / Dₙ(β̂)`, with `β̂` the dual minimizer and the sample means
`Nₙ(β) = n⁻¹ ∑ᵢ g(Oᵢ) exp(βᵀ(f(Oᵢ) - t))`, `Dₙ(β) = n⁻¹ ∑ᵢ h(Oᵢ) exp(βᵀ(f(Oᵢ) - t))`, for any
`t`. -/
theorem balancedRatio_eq_sampleMean_div (f : 𝒪 → Fin p → ℝ) (t s : Fin p → ℝ) (g h : 𝒪 → ℝ)
    {n : ℕ} (hn : 0 < n) (ω : Ω) :
    (∑ i : Fin n, balancingWeights (fun j : Fin n => f (O j ω) - s) i * g (O i ω)) /
        (∑ i : Fin n, balancingWeights (fun j : Fin n => f (O j ω) - s) i * h (O i ω)) =
      sampleMean (fun z => g z * Real.exp
          (dualMinimizer (fun j : Fin n => f (O j ω) - s) ⬝ᵥ (f z - t))) O n ω /
        sampleMean (fun z => h z * Real.exp
          (dualMinimizer (fun j : Fin n => f (O j ω) - s) ⬝ᵥ (f z - t))) O n ω := by
  set Δ : Fin n → Fin p → ℝ := fun j => f (O j ω) - s with hΔ
  set β := dualMinimizer Δ with hβ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hZ : 0 < partitionFunction Δ β := partitionFunction_pos β
  set K : ℝ := Real.exp (-(β ⬝ᵥ (s - t))) / partitionFunction Δ β * n with hK
  have hK0 : K ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hK]; positivity
  have hsum : ∀ F : 𝒪 → ℝ, ∑ i : Fin n, balancingWeights Δ i * F (O i ω) =
      K * sampleMean (fun z => F z * Real.exp (β ⬝ᵥ (f z - t))) O n ω := fun F => by
    rw [hK, mul_assoc, ← sum_fin_eq_natCast_mul_sampleMean _ n ω hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [balancingWeights, entropyWeights]
    have he : Real.exp (β ⬝ᵥ Δ i) =
        Real.exp (β ⬝ᵥ (f (O i ω) - t)) * Real.exp (-(β ⬝ᵥ (s - t))) := by
      rw [← Real.exp_add, hΔ]; congr 1
      simp only [dotProduct_sub]; ring
    rw [← hβ, he]
    field_simp
  rw [hsum g, hsum h, mul_div_mul_left _ _ hK0]

end Algebra

/-! ### Convergence of the ratio -/

section Ratio

variable {𝒪 Ω : Type*} [MeasurableSpace 𝒪] [MeasurableSpace Ω] {p : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {O : ℕ → Ω → 𝒪} {f : 𝒪 → Fin p → ℝ} {t : Fin p → ℝ}

/-- **Convergence of a weighted ratio under first moments of the tilts.** Under the margin
condition at `t`, reported targets `tₙ → t` in probability and a minimizer `β*` of the population
dual objective, let `g, h` be measurable with `(1 + |g| + |h|) exp(βᵀ(f - t))` integrable for every
`β` with `‖β - β*‖ ≤ r`, `r > 0`, and `E[h exp(β*ᵀ(f - t))] ≠ 0`. Then for the entropy balancing
weights `c` at `tₙ`,
`∑ᵢ cᵢ g(Oᵢ) / ∑ᵢ cᵢ h(Oᵢ) → E[g exp(β*ᵀ(f - t))] / E[h exp(β*ᵀ(f - t))]` in probability.
No second moment of the weights and no norm moment of the features is assumed. -/
theorem tendstoInMeasure_balancedRatio_of_mgf (hO : IsIIDSample O P) (hf : Measurable f)
    {δ : ℝ} (hδ : 0 < δ)
    (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 → δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (f z - t)})
    {tm : ℕ → Ω → Fin p → ℝ} (htm : TendstoInMeasure P tm atTop (fun _ => t))
    {βs : Fin p → ℝ} (hmin : IsMinOn (sharpDualObjective (P.map (O 0)) f t) Set.univ βs)
    {g h : 𝒪 → ℝ} (hg : Measurable g) (hh : Measurable h) {r : ℝ} (hr : 0 < r)
    (hmgf : ∀ β : Fin p → ℝ, ‖β - βs‖ ≤ r →
      Integrable (fun z => (1 + |g z| + |h z|) * Real.exp (β ⬝ᵥ (f z - t))) (P.map (O 0)))
    (hden : ∫ z, h z * Real.exp (βs ⬝ᵥ (f z - t)) ∂(P.map (O 0)) ≠ 0) :
    TendstoInMeasure P (fun n ω =>
      (∑ i : Fin n, balancingWeights (fun j : Fin n => f (O j ω) - tm n ω) i * g (O i ω)) /
        ∑ i : Fin n, balancingWeights (fun j : Fin n => f (O j ω) - tm n ω) i * h (O i ω))
      atTop (fun _ => (∫ z, g z * Real.exp (βs ⬝ᵥ (f z - t)) ∂(P.map (O 0))) /
        ∫ z, h z * Real.exp (βs ⬝ᵥ (f z - t)) ∂(P.map (O 0))) := by
  set ν := P.map (O 0) with hν
  set G : 𝒪 → ℝ := fun z => 1 + |g z| + |h z| with hG
  have hG1 : ∀ z, 1 ≤ G z := fun z => by
    simp only [hG]; linarith [abs_nonneg (g z), abs_nonneg (h z)]
  obtain ⟨H, hH, henv⟩ := exists_envelope_of_mgf (fun z => (zero_le_one.trans (hG1 z))) hr hmgf
  have hexp : ∀ β : Fin p → ℝ, ‖β - βs‖ ≤ r →
      Integrable (fun z => Real.exp (β ⬝ᵥ (f z - t))) ν := fun β hβ =>
    (hmgf β hβ).mono' (measurable_exp_dotProduct_sub hf t β).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact le_mul_of_one_le_left (Real.exp_pos _).le (hG1 z))
  obtain ⟨-, hβh⟩ := tendstoInMeasure_dualMinimizer_of_mgf hO hf hδ hmargin htm hmin hr hexp
  set K := Metric.closedBall βs (r / 2) with hK
  have hKc : IsCompact K := isCompact_closedBall βs (r / 2)
  have hKn : K ∈ 𝓝 βs := Metric.closedBall_mem_nhds βs (half_pos hr)
  have hKle : ∀ β ∈ K, ‖β - βs‖ ≤ r / 2 := fun β hβ => by
    rwa [hK, Metric.mem_closedBall, dist_eq_norm] at hβ
  have hdomk : ∀ k : 𝒪 → ℝ, (∀ z, |k z| ≤ G z) → ∀ z, ∀ β ∈ K,
      |k z * Real.exp (β ⬝ᵥ (f z - t))| ≤ H z := fun k hk z β hβ => by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine le_trans ?_ (henv β (hKle β hβ) z)
    rw [mul_assoc]
    refine mul_le_mul (hk z) ?_ (Real.exp_pos _).le (zero_le_one.trans (hG1 z))
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [norm_nonneg (f z - t)])
  have hlaw : ∀ k : 𝒪 → ℝ, Measurable k → (∀ z, |k z| ≤ G z) →
      TendstoInMeasure P (fun n ω => sampleMean (fun z => k z * Real.exp
        (dualMinimizer (fun j : Fin n => f (O j ω) - tm n ω) ⬝ᵥ (f z - t))) O n ω) atTop
        (fun _ => ∫ z, k z * Real.exp (βs ⬝ᵥ (f z - t)) ∂ν) := fun k hk hkG => by
    obtain ⟨hcont, hunif⟩ := uniform_law_of_large_numbers_real hO hKc
      (ψ := fun z β => k z * Real.exp (β ⬝ᵥ (f z - t)))
      (fun β _ => hk.mul (measurable_exp_dotProduct_sub hf t β))
      (ae_of_all _ fun z => Continuous.continuousOn (by fun_prop)) hH
      (ae_of_all _ fun z β hβ => hdomk k hkG z β hβ)
    exact hunif.comp_tendstoInMeasure hKn (hcont.continuousAt hKn) hβh
  have hN := hlaw g hg fun z => by simp only [hG]; linarith [abs_nonneg (h z)]
  have hD := hlaw h hh fun z => by simp only [hG]; linarith [abs_nonneg (g z)]
  have hdiv : ContinuousAt (fun u : ℝ × ℝ => u.1 / u.2)
      ((∫ z, g z * Real.exp (βs ⬝ᵥ (f z - t)) ∂ν),
        ∫ z, h z * Real.exp (βs ⬝ᵥ (f z - t)) ∂ν) :=
    ContinuousAt.div (by fun_prop) (by fun_prop) hden
  refine ((hN.prodMk hD).comp_continuousAt hdiv).congr_withProbTendingToOne
    withProbTendingToOne_pos fun n ω hn => ?_
  exact (balancedRatio_eq_sampleMean_div f t (tm n ω) g h hn ω).symm

end Ratio

/-! ### The weighted arm mean -/

section Arm

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {p : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {O : ℕ → Ω → 𝒳 × Bool × ℝ}

/-- **Convergence of the weighted arm mean under first moments of the tilts.** Under the margin
condition at `t` for the features `φ(X)`, reported targets `tₙ → t` in probability and a
minimizer `β*` of the population dual objective, let `(1 + 1{A = a} |Y|) exp(βᵀ(φ(X) - t))` be
integrable for every `β` with `‖β - β*‖ ≤ r`, `r > 0`, and let arm `a` have positive
probability. Then the weighted arm mean at `tₙ` converges in probability to the tilted arm mean
`E[1{A = a} w* Y] / E[1{A = a} w*]`, `w* = exp(β*ᵀ(φ(X) - t))`. -/
theorem tendstoInMeasure_sampleBalancedArmMean_of_mgf (hO : IsIIDSample O P)
    {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ) {t : Fin p → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)})
    {tm : ℕ → Ω → Fin p → ℝ} (htm : TendstoInMeasure P tm atTop (fun _ => t))
    {βs : Fin p → ℝ}
    (hmin : IsMinOn (sharpDualObjective (P.map (O 0)) (fun z => φ z.1) t) Set.univ βs)
    (a : Bool) {r : ℝ} (hr : 0 < r)
    (hmgf : ∀ β : Fin p → ℝ, ‖β - βs‖ ≤ r → Integrable (fun z : 𝒳 × Bool × ℝ =>
      (1 + armIndObs a z * |z.2.2|) * Real.exp (β ⬝ᵥ (φ z.1 - t))) (P.map (O 0)))
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a}) :
    TendstoInMeasure P (fun n ω => sampleBalancedArmMean φ (tm n ω) O a n ω) atTop
      (fun _ => tiltArmMean (P.map (O 0)) φ t a βs) := by
  set ν := P.map (O 0) with hν
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  have hf : Measurable fun z : 𝒳 × Bool × ℝ => φ z.1 := hφ.comp measurable_fst
  set g : 𝒳 × Bool × ℝ → ℝ := fun z => armIndObs a z * z.2.2 with hg
  set h : 𝒳 × Bool × ℝ → ℝ := fun z => armIndObs a z with hh
  have hI : ∀ z : 𝒳 × Bool × ℝ, 0 ≤ armIndObs a z ∧ armIndObs a z ≤ 1 := fun z => by
    unfold armIndObs; split_ifs <;> norm_num
  have hgm : Measurable g := (measurable_armIndObs a).mul measurable_snd.snd
  have hhm : Measurable h := measurable_armIndObs a
  have hmgf' : ∀ β : Fin p → ℝ, ‖β - βs‖ ≤ r → Integrable (fun z =>
      (1 + |g z| + |h z|) * Real.exp (β ⬝ᵥ (φ z.1 - t))) ν := fun β hβ =>
    ((hmgf β hβ).const_mul 2).mono'
      ((((measurable_const.add (continuous_abs.measurable.comp hgm)).add
        (continuous_abs.measurable.comp hhm))).mul
        (measurable_exp_dotProduct_sub hf t β)).aestronglyMeasurable
      (ae_of_all _ fun z => by
        obtain ⟨h0, h1⟩ := hI z
        have he := Real.exp_pos (β ⬝ᵥ (φ z.1 - t))
        have hga : |g z| = armIndObs a z * |z.2.2| := by
          rw [hg, abs_mul, abs_of_nonneg h0]
        have hha : |h z| ≤ 1 := by rw [hh, abs_of_nonneg h0]; exact h1
        have hy : 0 ≤ armIndObs a z * |z.2.2| := mul_nonneg h0 (abs_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hga]
        calc (1 + armIndObs a z * |z.2.2| + |h z|) * Real.exp (β ⬝ᵥ (φ z.1 - t))
            ≤ (2 * (1 + armIndObs a z * |z.2.2|)) * Real.exp (β ⬝ᵥ (φ z.1 - t)) :=
              mul_le_mul_of_nonneg_right (by linarith) he.le
          _ = _ := by ring)
  have hden : 0 < ∫ z, h z * Real.exp (βs ⬝ᵥ (φ z.1 - t)) ∂ν := by
    have hi : Integrable (fun z => h z * Real.exp (βs ⬝ᵥ (φ z.1 - t))) ν :=
      (hmgf' βs (by rw [sub_self, norm_zero]; exact hr.le)).mono'
        (hhm.mul (measurable_exp_dotProduct_sub hf t βs)).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          linarith [abs_nonneg (g z)])
    rw [integral_pos_iff_support_of_nonneg (fun z => mul_nonneg (hI z).1 (Real.exp_pos _).le)
      hi]
    have hs : {z : 𝒳 × Bool × ℝ | z.2.1 = a} ⊆
        Function.support fun z => h z * Real.exp (βs ⬝ᵥ (φ z.1 - t)) := fun z hz => by
      simp only [Set.mem_ofPred_eq] at hz
      simp only [Function.mem_support, hh, armIndObs, hz, ite_true, one_mul]
      exact (Real.exp_pos _).ne'
    rw [measureReal_def] at hq
    exact lt_of_lt_of_le (ENNReal.toReal_pos_iff.1 hq).1 (measure_mono hs)
  have hlim := tendstoInMeasure_balancedRatio_of_mgf hO hf hδ hmargin htm hmin hgm hhm hr hmgf'
    hden.ne'
  have hval : (∫ z, g z * Real.exp (βs ⬝ᵥ (φ z.1 - t)) ∂ν) /
      (∫ z, h z * Real.exp (βs ⬝ᵥ (φ z.1 - t)) ∂ν) = tiltArmMean ν φ t a βs := by
    simp only [tiltArmMean, tiltWeight, zero_add, hg, hh]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only; ring
  rw [hval] at hlim
  refine hlim.congr_withProbTendingToOne withProbTendingToOne_pos fun n ω hn => ?_
  simp only [sampleBalancedArmMean, weightedArmMean, weightedMean, hg, hh]
  simp_rw [armWeights_eq_mul_armIndObs (z := fun i : Fin n => O i ω), mul_assoc]

end Arm

/-! ### The population tilt balances the features -/

section Balance

variable {𝒪 : Type*} [MeasurableSpace 𝒪] {p : ℕ} {ν : Measure 𝒪} [IsProbabilityMeasure ν]
  {f : 𝒪 → Fin p → ℝ} {t : Fin p → ℝ}

omit [IsProbabilityMeasure ν] in
/-- **A constant limit in probability is unique**: if the constant sequence `L₀` converges in
probability to `L` under a probability measure, then `L = L₀`. -/
theorem eq_of_tendstoInMeasure_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L₀ L : ℝ}
    (h : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => L₀) atTop (fun _ => L)) : L = L₀ := by
  by_contra hne
  have hpos : 0 < dist L₀ L := dist_pos.2 (Ne.symm hne)
  have h1 := h.withProbTendingToOne_dist_lt hpos
  have hempty : {ω : Ω | dist L₀ L < dist L₀ L}ᶜ = Set.univ := by
    ext ω; simp
  simp only [WithProbTendingToOne, hempty, measure_univ] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- **The population tilt balances the features.** Under the margin condition at `t` for a
probability law `ν` of the records, let `β*` minimize the population dual objective and
`E[exp(βᵀ(f - t))] < ∞` for every `β` with `‖β - β*‖ ≤ r`, `r > 0`. Then
`E[(f - t)ₖ exp(β*ᵀ(f - t))] = 0` for every coordinate `k`. The proof applies the convergence of
the weighted ratio to an i.i.d. sample of `ν` at the fixed target `t`, where the weights balance
the sample exactly. -/
theorem integral_feature_mul_exp_eq_zero_of_mgf (hf : Measurable f) {δ : ℝ} (hδ : 0 < δ)
    (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 → δ ≤ ν.real {z | δ ≤ v ⬝ᵥ (f z - t)})
    {βs : Fin p → ℝ} (hmin : IsMinOn (sharpDualObjective ν f t) Set.univ βs) {r : ℝ}
    (hr : 0 < r)
    (hmgf : ∀ β : Fin p → ℝ, ‖β - βs‖ ≤ r → Integrable (fun z => Real.exp (β ⬝ᵥ (f z - t))) ν)
    (k : Fin p) : ∫ z, (f z - t) k * Real.exp (βs ⬝ᵥ (f z - t)) ∂ν = 0 := by
  set P : Measure (ℕ → 𝒪) := Measure.infinitePi fun _ => ν with hP
  set O : ℕ → (ℕ → 𝒪) → 𝒪 := fun i ω => id (ω i) with hOdef
  have hO : IsIIDSample O P := isIIDSample_infinitePi_comp ν measurable_id
  have hmap : P.map (O 0) = ν := by
    rw [hOdef, map_infinitePi_comp_eval ν measurable_id 0, Measure.map_id]
  set g : 𝒪 → ℝ := fun z => (f z - t) k with hg
  have hgm : Measurable g := (measurable_pi_apply k).comp (hf.sub_const t)
  obtain ⟨H, hH, henv⟩ := exists_envelope_of_mgf (G := fun _ => (1 : ℝ)) (ν := ν)
    (fun _ => zero_le_one) hr (fun β hβ => by simpa only [one_mul] using hmgf β hβ)
  have hmgf' : ∀ β : Fin p → ℝ, ‖β - βs‖ ≤ r / 2 → Integrable (fun z =>
      (1 + |g z| + |(fun _ => (1 : ℝ)) z|) * Real.exp (β ⬝ᵥ (f z - t))) (P.map (O 0)) :=
    fun β hβ => by
      rw [hmap]
      refine (hH.const_mul 2).mono' ((measurable_const.add (continuous_abs.measurable.comp hgm)).add
        measurable_const |>.mul
        (measurable_exp_dotProduct_sub hf t β)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
      have h1 := henv β hβ z
      have hgk : |g z| ≤ ‖f z - t‖ := by
        rw [hg, ← Real.norm_eq_abs]; exact norm_le_pi_norm (f z - t) k
      have he := Real.exp_pos (β ⬝ᵥ (f z - t))
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [abs_one] at *
      nlinarith [norm_nonneg (f z - t)]
  have hden : ∫ z, (fun _ => (1 : ℝ)) z * Real.exp (βs ⬝ᵥ (f z - t)) ∂(P.map (O 0)) ≠ 0 := by
    rw [hmap]
    simp only [one_mul]
    refine (integral_pos_iff_support_of_nonneg (fun z => (Real.exp_pos _).le) (hmgf βs
      (by rw [sub_self, norm_zero]; exact hr.le))).2 ?_ |>.ne'
    have : Function.support (fun z => Real.exp (βs ⬝ᵥ (f z - t))) = Set.univ :=
      Set.eq_univ_of_forall fun z => (Real.exp_pos _).ne'
    rw [this, measure_univ]; exact one_pos
  have hlim := tendstoInMeasure_balancedRatio_of_mgf hO hf hδ (by rw [hmap]; exact hmargin)
    (tm := fun _ _ => t) (tendstoInMeasure_const t) (by rw [hmap]; exact hmin) hgm
    measurable_const (half_pos hr) hmgf' hden
  have hfeas := (tendstoInMeasure_dualMinimizer_of_mgf hO hf hδ (by rw [hmap]; exact hmargin)
    (tm := fun _ _ => t) (tendstoInMeasure_const t) (by rw [hmap]; exact hmin) hr
    (by rw [hmap]; exact hmgf)).1
  have h0 := hlim.congr_withProbTendingToOne (Y := fun _ _ => (0 : ℝ)) hfeas fun n ω hω => by
    obtain ⟨-, hc1, hcb⟩ := mem_balancingSet_sub_iff.1 hω
    have hb : ∑ i : Fin n, balancingWeights (fun j : Fin n => f (O j ω) - t) i * g (O i ω) =
        0 := by
      have := congrArg (fun v : Fin p → ℝ => v k - t k) hcb
      simp only [sub_self] at this
      rw [← this, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, hg, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hc1, one_mul]
    rw [hb, zero_div]
  rw [hmap] at h0
  have hL := eq_of_tendstoInMeasure_const h0
  simp only [one_mul] at hL hden
  rw [hmap] at hden
  exact (div_eq_zero_iff.1 hL).resolve_right hden

end Balance

end PopulationAdjustment

end CausalInference
