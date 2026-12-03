/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelNested

/-!
# The deviance difference with an estimated dispersion

Under the hypotheses of Wilks's theorem for nested canonical models
(`GLM.tendstoInDistribution_nestedDeviance`) the deviance difference divided by the dispersion
`φ` converges to `χ²_{dim κ - dim ι}`. This file replaces `φ` by an estimate.

* **Any consistent estimate** (`tendstoInDistribution_nestedDeviance_div`): if `φ̂_n → φ` in
  probability, `Dₙ / φ̂_n ⇒ χ²_{dim κ - dim ι}`, by Slutsky's theorem.
* **The Pearson estimate**
  `φ̂_n = (n - p)⁻¹ ∑_{i < n} (Yᵢ - b'(Xᵢ ⬝ β̂_n))² / b''(Xᵢ ⬝ β̂_n)`, `p = dim κ`, of the full fit
  is consistent (`tendstoInMeasure_pearsonDispersion`) under the hypotheses of the theorem; the
  only moment condition is the square integrable response already assumed there, no fourth
  moment is used. The summand is bounded on `K` by `(2 Y² + 2 M²) / m`, `M` a bound of `|b'|` and
  `m > 0` a lower bound of `b''` on the compact set `L` of linear predictors, so the uniform law of
  large numbers applies, and its mean at the true coefficient is `φ` by the variance condition.
* **Wilks's theorem with the Pearson estimate** (`tendstoInDistribution_nestedDeviance_pearson`),
  with no hypothesis beyond those of `GLM.tendstoInDistribution_nestedDeviance`.

## Main definitions

* `GLM.pearsonTerm`, `GLM.pearsonDispersion`.

## Main results

* `GLM.tendstoInDistribution_nestedDeviance_div`.
* `GLM.tendstoInMeasure_pearsonDispersion`.
* `GLM.tendstoInDistribution_nestedDeviance_pearson`.

## References

* P. McCullagh and J. A. Nelder (1989), *Generalized Linear Models*, 2nd ed., Chapman and Hall.
* A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix ExpDispersion

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {Θ L : Set ℝ} {b : ℝ → ℝ} {K : Set (κ → ℝ)}
  {K' : Set (ι → ℝ)}

/-- The **Pearson contribution** `(y - b'(x ⬝ β))² / b''(x ⬝ β)` of a record. -/
noncomputable def pearsonTerm (b : ℝ → ℝ) (q : (κ → ℝ) × ℝ) (β : κ → ℝ) : ℝ :=
  (q.2 - deriv b (q.1 ⬝ᵥ β)) ^ 2 / deriv (deriv b) (q.1 ⬝ᵥ β)

/-- The **Pearson estimate of the dispersion** from the first `n` records at the canonical fit:
`(n - p)⁻¹ ∑_{i < n} (Yᵢ - b'(Xᵢ ⬝ β̂_n))² / b''(Xᵢ ⬝ β̂_n)`, `p = dim κ`. -/
noncomputable def pearsonDispersion {Ω : Type*} (b : ℝ → ℝ) (Θ : Set ℝ) (K : Set (κ → ℝ))
    (O : ℕ → Ω → (κ → ℝ) × ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ((n : ℝ) - Fintype.card κ)⁻¹ *
    ∑ i ∈ Finset.range n, pearsonTerm b (O i ω) (canonicalFit b Θ K O n ω)

omit [Fintype κ] in
theorem measurable_pearsonTerm [Fintype κ] (b : ℝ → ℝ) :
    Measurable fun p : ((κ → ℝ) × ℝ) × (κ → ℝ) => pearsonTerm b p.1 p.2 := by
  have hdot : Measurable fun p : ((κ → ℝ) × ℝ) × (κ → ℝ) => p.1.1 ⬝ᵥ p.2 :=
    ((continuous_fst.comp continuous_fst).dotProduct continuous_snd).measurable
  exact (((measurable_snd.comp measurable_fst).sub ((measurable_deriv b).comp hdot)).pow_const
    2).div ((measurable_deriv _).comp hdot)

/-- The factor `n / (n - p)` tends to `1`. -/
theorem tendsto_natCast_mul_inv_sub (p : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * ((n : ℝ) - p)⁻¹ - 1) atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) - p) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ => p * ((n : ℝ) - p)⁻¹) atTop (𝓝 0) := by
    simpa using hden.inv_tendsto_atTop.const_mul p
  refine h0.congr' ?_
  filter_upwards [hden.eventually_gt_atTop 0] with n hn
  field_simp
  ring

section Sample

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → (κ → ℝ) × ℝ}
  {R : Measure (κ → ℝ)} [IsProbabilityMeasure R] {η : Kernel (κ → ℝ) ℝ} [IsMarkovKernel η]

/-- **The deviance difference over any consistent estimate of the dispersion** converges to
`χ²_{dim κ - dim ι}`, under the hypotheses of `tendstoInDistribution_nestedDeviance`, for every
almost everywhere measurable `φ̂_n → φ` in probability. -/
theorem tendstoInDistribution_nestedDeviance_div (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = R ⊗ₘ η) (h : FitRegular (R ⊗ₘ η) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (R ⊗ₘ η)) {T : Matrix κ ι ℝ}
    (hT : Function.Injective T.mulVec) (hK' : IsCompact K') (hmaps : MapsTo T.mulVec K' K)
    {γ₀ : ι → ℝ} (hγ₀ : K' ∈ 𝓝 γ₀) (hβ₀ : K ∈ 𝓝 (T *ᵥ γ₀))
    (hmean : ∀ᵐ x ∂R, ∫ y, y ∂(η x) = deriv b (x ⬝ᵥ T *ᵥ γ₀)) {φ : ℝ} (hφ : 0 < φ)
    (hvar : ∀ᵐ x ∂R, ∫ y, (y - deriv b (x ⬝ᵥ T *ᵥ γ₀)) ^ 2 ∂(η x) =
      φ * deriv (deriv b) (x ⬝ᵥ T *ᵥ γ₀))
    {φh : ℕ → Ω → ℝ} (hφh : TendstoInMeasure P φh atTop (fun _ => φ))
    (hφhm : ∀ n, AEMeasurable (φh n) P)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquared (Fintype.card κ - Fintype.card ι)) P') :
    TendstoInDistribution (fun (n : ℕ) ω => nestedDeviance b Θ K K' T O n ω / φh n ω)
      atTop W (fun _ => P) P' := by
  have hD := tendstoInDistribution_nestedDeviance hO hlaw h hY2 hT hK' hmaps hγ₀ hβ₀ hmean hφ
    hvar hW
  have hr : TendstoInMeasure P (fun n ω => φ⁻¹ * φh n ω) atTop (fun _ => 1) := by
    have := hφh.const_mul φ⁻¹
    rwa [inv_mul_cancel₀ hφ.ne'] at this
  have key := hD.div_tendstoInMeasure_const one_ne_zero hr fun n => (hφhm n).const_mul _
  simp only [div_one] at key
  refine TendstoInDistribution.congr (fun n => ae_of_all _ fun ω => ?_) EventuallyEq.rfl key
  simp only
  rw [div_div, ← mul_assoc, mul_inv_cancel₀ hφ.ne', one_mul]

/-- **A positive lower bound of `b''` on the compact set of linear predictors.** -/
theorem FitRegular.exists_deriv_deriv_lower {ν : Measure ((κ → ℝ) × ℝ)}
    (h : FitRegular ν b Θ K L) : ∃ m, 0 < m ∧ ∀ θ ∈ L, m ≤ deriv (deriv b) θ := by
  rcases L.eq_empty_or_nonempty with hL | hL
  · exact ⟨1, one_pos, by simp [hL]⟩
  · obtain ⟨θ, hθ, hmin⟩ := h.isCompact_pred.exists_isMinOn hL
      (h.cumulant.continuousOn_deriv_deriv.mono h.pred_subset)
    exact ⟨_, h.cumulant.deriv_deriv_pos θ (h.pred_subset hθ), fun t ht => hmin ht⟩

/-- **Consistency of the Pearson estimate of the dispersion.** For an i.i.d. sample with law
`R ⊗ η` satisfying `FitRegular` with a square integrable response, `β₀` interior to `K`, a
correct conditional mean `∫ y dη x = b'(x ⬝ β₀)` and conditional variance
`∫ (y - b'(x ⬝ β₀))² dη x = φ b''(x ⬝ β₀)`, the Pearson estimate at the canonical fit converges
to `φ` in probability. The only moment condition is the square integrable response. -/
theorem tendstoInMeasure_pearsonDispersion (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = R ⊗ₘ η) (h : FitRegular (R ⊗ₘ η) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (R ⊗ₘ η)) {β₀ : κ → ℝ} (hβ₀ : K ∈ 𝓝 β₀)
    (hmean : ∀ᵐ x ∂R, ∫ y, y ∂(η x) = deriv b (x ⬝ᵥ β₀)) {φ : ℝ}
    (hvar : ∀ᵐ x ∂R, ∫ y, (y - deriv b (x ⬝ᵥ β₀)) ^ 2 ∂(η x) =
      φ * deriv (deriv b) (x ⬝ᵥ β₀)) :
    TendstoInMeasure P (pearsonDispersion b Θ K O) atTop (fun _ => φ) := by
  have hβK : β₀ ∈ K := mem_of_mem_nhds hβ₀
  have hscore := popScore_compProd_eq_zero h hβK hmean
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  obtain ⟨m, hm0, hm⟩ := h.exists_deriv_deriv_lower
  set H : (κ → ℝ) × ℝ → ℝ := fun q => (2 * q.2 ^ 2 + 2 * M ^ 2) / m with hH
  have hHi : Integrable H (R ⊗ₘ η) :=
    ((hY2.integrable_sq.const_mul 2).add (integrable_const _)).div_const m
  have hdom : ∀ᵐ q ∂(R ⊗ₘ η), ∀ β ∈ K, |pearsonTerm b q β| ≤ H q := by
    filter_upwards [h.pred_mem] with q hq β hβ
    have hL := hq β hβ
    have hpos : 0 < deriv (deriv b) (q.1 ⬝ᵥ β) := hm0.trans_le (hm _ hL)
    have hb' := (hM _ hL).2.2.1
    rw [pearsonTerm, abs_of_nonneg (div_nonneg (sq_nonneg _) hpos.le)]
    have hnum : (q.2 - deriv b (q.1 ⬝ᵥ β)) ^ 2 ≤ 2 * q.2 ^ 2 + 2 * M ^ 2 := by
      have : deriv b (q.1 ⬝ᵥ β) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb' 2
      nlinarith [sq_nonneg (q.2 + deriv b (q.1 ⬝ᵥ β))]
    calc (q.2 - deriv b (q.1 ⬝ᵥ β)) ^ 2 / deriv (deriv b) (q.1 ⬝ᵥ β)
        ≤ (2 * q.2 ^ 2 + 2 * M ^ 2) / deriv (deriv b) (q.1 ⬝ᵥ β) :=
          div_le_div_of_nonneg_right hnum hpos.le
      _ ≤ H q := div_le_div_of_nonneg_left (by positivity) hm0 (hm _ hL)
  have hcont : ∀ᵐ q ∂(R ⊗ₘ η), ContinuousOn (pearsonTerm b q) K := by
    filter_upwards [h.ae_admissible] with q hq
    have hlin : ContinuousOn (fun β : κ → ℝ => q.1 ⬝ᵥ β) K :=
      (continuous_const.dotProduct continuous_id).continuousOn
    have hmaps : MapsTo (fun β : κ → ℝ => q.1 ⬝ᵥ β) K Θ := fun β hβ => hq β hβ
    exact ((continuousOn_const.sub (h.cumulant.continuousOn_deriv.comp hlin hmaps)).pow 2).div
      (h.cumulant.continuousOn_deriv_deriv.comp hlin hmaps)
      fun β hβ => (h.cumulant.deriv_deriv_pos _ (hq β hβ)).ne'
  have hint : Integrable (fun z => pearsonTerm b z β₀) (R ⊗ₘ η) :=
    hHi.mono' ((measurable_pearsonTerm b).comp (measurable_id.prodMk measurable_const)
      ).aestronglyMeasurable (hdom.mono fun q hq => by rw [Real.norm_eq_abs]; exact hq β₀ hβK)
  have hlim : ∫ z, pearsonTerm b z β₀ ∂(R ⊗ₘ η) = φ := by
    rw [Measure.integral_compProd hint]
    have e : (fun x => ∫ y, pearsonTerm b (x, y) β₀ ∂(η x)) =ᵐ[R] fun _ => φ := by
      filter_upwards [hvar, ae_mem_of_compProd h hβK] with x hx hΘ
      simp only [pearsonTerm]
      rw [integral_div, hx, mul_div_assoc, div_self (h.cumulant.deriv_deriv_pos _ hΘ).ne',
        mul_one]
    rw [integral_congr_ae e]
    simp
  rw [← hlaw] at h hY2 hscore hHi hdom hcont hlim
  have hcons := tendstoInMeasure_canonicalFit hO h hβK hscore
  obtain ⟨hc, hu⟩ := uniform_law_of_large_numbers_real hO h.isCompact (ψ := pearsonTerm b)
    (fun β _ => (measurable_pearsonTerm b).comp (measurable_id.prodMk measurable_const))
    hcont hHi hdom
  have hA := hu.comp_tendstoInMeasure hβ₀ (hc.continuousAt hβ₀) hcons
  rw [hlim] at hA
  set A : ℕ → Ω → ℝ := fun n ω =>
    sampleMean (fun z => pearsonTerm b z (canonicalFit b Θ K O n ω)) O n ω with hAdef
  set c : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) - Fintype.card κ)⁻¹ - 1 with hcdef
  have hc0 := tendsto_natCast_mul_inv_sub (Fintype.card κ : ℝ)
  have hAφ : TendstoInMeasure P (fun n ω => A n ω - φ) atTop 0 :=
    TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => rfl) (ae_of_all _ fun ω => by simp)
      (hA.sub (tendstoInMeasure_const (μ := P) φ))
  have hT1 : TendstoInMeasure P (fun n ω => c n * (A n ω - φ)) atTop (fun _ => 0) :=
    tendstoInMeasure_mul_zero (tendstoInMeasure_const_of_tendsto hc0)
      (boundedInProbability_of_tendstoInMeasure hAφ)
  have hT2 : TendstoInMeasure P (fun n (_ : Ω) => c n * φ) atTop 0 :=
    tendstoInMeasure_const_of_tendsto (by simpa using hc0.mul_const φ)
  refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => by simp)
    ((hA.add hT1).add hT2)
  simp only [Pi.add_apply, hAdef, hcdef, pearsonDispersion, sampleMean]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
    ring

omit [IsProbabilityMeasure P] in
/-- The Pearson estimate is almost everywhere measurable. -/
theorem aemeasurable_pearsonDispersion (hO : ∀ i, AEMeasurable (O i) P)
    (hb : IsCumulantFunction Θ b) (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ) :
    AEMeasurable (pearsonDispersion b Θ K O n) P :=
  (Finset.aemeasurable_fun_sum _ fun i _ => (measurable_pearsonTerm b).comp_aemeasurable
    ((hO i).prodMk (aemeasurable_canonicalFit hb hK hne hO n))).const_mul _

/-- **Wilks's theorem with the Pearson estimate of the dispersion.** Under the hypotheses of
`tendstoInDistribution_nestedDeviance`, the deviance difference over the Pearson estimate
`(n - p)⁻¹ ∑_{i < n} (Yᵢ - b'(Xᵢ ⬝ β̂_n))² / b''(Xᵢ ⬝ β̂_n)` of the full fit converges to
`χ²_{dim κ - dim ι}`. -/
theorem tendstoInDistribution_nestedDeviance_pearson (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = R ⊗ₘ η) (h : FitRegular (R ⊗ₘ η) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (R ⊗ₘ η)) {T : Matrix κ ι ℝ}
    (hT : Function.Injective T.mulVec) (hK' : IsCompact K') (hmaps : MapsTo T.mulVec K' K)
    {γ₀ : ι → ℝ} (hγ₀ : K' ∈ 𝓝 γ₀) (hβ₀ : K ∈ 𝓝 (T *ᵥ γ₀))
    (hmean : ∀ᵐ x ∂R, ∫ y, y ∂(η x) = deriv b (x ⬝ᵥ T *ᵥ γ₀)) {φ : ℝ} (hφ : 0 < φ)
    (hvar : ∀ᵐ x ∂R, ∫ y, (y - deriv b (x ⬝ᵥ T *ᵥ γ₀)) ^ 2 ∂(η x) =
      φ * deriv (deriv b) (x ⬝ᵥ T *ᵥ γ₀))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquared (Fintype.card κ - Fintype.card ι)) P') :
    TendstoInDistribution (fun (n : ℕ) ω =>
      nestedDeviance b Θ K K' T O n ω / pearsonDispersion b Θ K O n ω) atTop W (fun _ => P) P' :=
  tendstoInDistribution_nestedDeviance_div hO hlaw h hY2 hT hK' hmaps hγ₀ hβ₀ hmean hφ hvar
    (tendstoInMeasure_pearsonDispersion hO hlaw h hY2 hβ₀ hmean hvar)
    (aemeasurable_pearsonDispersion hO.aemeasurable h.cumulant h.isCompact
      ⟨_, mem_of_mem_nhds hβ₀⟩) hW

end Sample

end GLM

end CausalInference
