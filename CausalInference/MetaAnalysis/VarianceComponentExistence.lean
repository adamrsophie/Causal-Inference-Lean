/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.HeterogeneityUnequalLikelihood

/-!
# Maximum likelihood in the random effects meta-analysis model: existence and positivity

In the random effects model the study estimates are independent with `yᵢ ~ N(β, vᵢ + t)`, with
known within study variances `vᵢ > 0` and the between study variance `t ≥ 0`. The log likelihood
without its constant is `ℓ(β, t) = -½ ∑ [log(vᵢ + t) + (yᵢ - β)² / (vᵢ + t)]` (`mlLogLik`).

* **Profile.** For fixed `t` the maximizer in `β` is the pooled estimate with the weights
  `1 / (vᵢ + t)`, and the profile is `-½ ∑ log(vᵢ + t) - ½ Q(t)` with Cochran's `Q`
  (`mlLogLik_le_profile`, `mlLogLik_ivwEstimate`).
* **Existence for all data.** For at least one study, `ℓ` attains its maximum on
  `ℝ × [0, ∞)` (`exists_isMaxOn_mlLogLik`), whatever the estimates. Equal estimates are not
  excluded: if every `yᵢ = c`, the maximum is at `(c, 0)` (`isMaxOn_mlLogLik_const`), so the
  maximum exists also for constant data.
* **A positivity criterion.** With `b₀` the pooled estimate at `t = 0`, if
  `∑ (yᵢ - b₀)² / vᵢ² > ∑ 1 / vᵢ` then every maximizer has `t > 0`
  (`pos_of_isMaxOn_mlLogLik`): the derivative of `t ↦ ℓ(b₀, t)` at `0` is
  `½ (∑ (yᵢ - b₀)² / vᵢ² - ∑ 1 / vᵢ)` (`hasDerivAt_mlLogLik`).
* **Equal variances.** For `vᵢ = c` and `k` studies, `(β, t)` is a maximizer exactly when
  `β = ȳ` and `t = max 0 (S / k - c)`, with `S = ∑ (yᵢ - ȳ)²`
  (`isMaxOn_mlLogLik_const_iff`); the unclipped value `S / k - c` can be negative.

## Main definitions

* `mlLogLik`, `mlProfile`.

## Main results

* `mlLogLik_le_profile`, `mlLogLik_ivwEstimate`, `tendsto_mlProfile_atTop`,
  `exists_isMaxOn_mlLogLik`, `isMaxOn_mlLogLik_const`.
* `hasDerivAt_mlLogLik`, `pos_of_isMaxOn_mlLogLik`.
* `sum_sq_sub_eq_regSxx_add`, `mlLogLik_equalVar`, `isMaxOn_mlLogLik_const_iff`.

## References

* E. Demidenko, *Mixed Models: Theory and Applications*, Wiley (2004).
-/

@[expose] public section

namespace CausalInference

namespace MetaAnalysis

open Filter Topology Set PopulationAdjustment

variable {ι : Type*} [Fintype ι]

/-- The **log likelihood** of the random effects model without its constant:
`ℓ(β, t) = -½ ∑ [log(vᵢ + t) + (yᵢ - β)² / (vᵢ + t)]`. -/
noncomputable def mlLogLik (v y : ι → ℝ) (β t : ℝ) : ℝ :=
  -(1 / 2) * ∑ i, (Real.log (v i + t) + (y i - β) ^ 2 / (v i + t))

/-- The **profile log likelihood** `-½ ∑ log(vᵢ + t) - ½ Q(t)`. -/
noncomputable def mlProfile (v y : ι → ℝ) (t : ℝ) : ℝ :=
  -(1 / 2) * ∑ i, Real.log (v i + t) - 1 / 2 * cochranQ (fun i => v i + t) y

/-- The log likelihood with the inverse variance weights, for positive variances `vᵢ + t`. -/
theorem mlLogLik_eq {v : ι → ℝ} (y : ι → ℝ) (β : ℝ) {t : ℝ} (hvt : ∀ i, 0 < v i + t) :
    mlLogLik v y β t = -(1 / 2) * ∑ i, Real.log (v i + t) -
      1 / 2 * ∑ i, ivWeight (fun i => v i + t) i * (y i - β) ^ 2 := by
  unfold mlLogLik
  simp only [ivWeight, Finset.sum_add_distrib, mul_add]
  have h : ∑ i, (y i - β) ^ 2 / (v i + t) = ∑ i, 1 / (v i + t) * (y i - β) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      have := (hvt i).ne'
      field_simp
  rw [h]
  ring

/-! ### The profile and existence -/

/-- **The profile bounds the likelihood**: `ℓ(β, t) ≤ -½ ∑ log(vᵢ + t) - ½ Q(t)`. -/
theorem mlLogLik_le_profile [Nonempty ι] {v : ι → ℝ} (y : ι → ℝ) {t : ℝ}
    (hvt : ∀ i, 0 < v i + t) (β : ℝ) : mlLogLik v y β t ≤ mlProfile v y t := by
  rw [mlLogLik_eq y β hvt, mlProfile]
  have := cochranQ_le hvt y β
  linarith

/-- **The pooled estimate attains the profile**, for positive variances `vᵢ + t`. -/
theorem mlLogLik_ivwEstimate {v : ι → ℝ} (y : ι → ℝ) {t : ℝ} (hvt : ∀ i, 0 < v i + t) :
    mlLogLik v y (ivwEstimate (fun i => v i + t) y) t = mlProfile v y t := by
  rw [mlLogLik_eq y _ hvt, mlProfile, cochranQ]

/-- The profile is the restricted log likelihood plus `½ log ∑ 1 / (vᵢ + t)`. -/
theorem mlProfile_eq (v y : ι → ℝ) (t : ℝ) :
    mlProfile v y t =
      restrictedLogLik v y t + 1 / 2 * Real.log (∑ i, ivWeight (fun i => v i + t) i) := by
  rw [mlProfile, restrictedLogLik]
  ring

/-- **The profile tends to `-∞`**: for at least one study, `ℓ_p(t) ≤ -(k/2) log t` for `t ≥ 1`
and every `vᵢ > 0`. -/
theorem tendsto_mlProfile_atTop [Nonempty ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i) (y : ι → ℝ) :
    Tendsto (mlProfile v y) atTop atBot := by
  have hk : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hbound : ∀ t, 1 ≤ t → mlProfile v y t ≤ -(1 / 2 * Real.log t) := by
    intro t ht
    have htpos : 0 < t := by linarith
    have hpos : ∀ i, 0 < v i + t := fun i => by linarith [hv i]
    have hQ := cochranQ_nonneg hpos y
    have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht
    have hsum : (Fintype.card ι : ℝ) * Real.log t ≤ ∑ i, Real.log (v i + t) := by
      have : ∑ _i : ι, Real.log t ≤ ∑ i, Real.log (v i + t) :=
        Finset.sum_le_sum fun i _ => Real.log_le_log htpos (by linarith [hv i])
      simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
    have : Real.log t ≤ (Fintype.card ι : ℝ) * Real.log t := by nlinarith
    rw [mlProfile]
    linarith
  have h1 : Tendsto (fun t => 1 / 2 * Real.log t) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
  refine tendsto_atBot_mono' atTop ?_ (tendsto_neg_atTop_atBot.comp h1)
  filter_upwards [eventually_ge_atTop 1] with t ht
  exact hbound t ht

/-- The profile is continuous on `[0, ∞)`. -/
theorem continuousOn_mlProfile [Nonempty ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i) (y : ι → ℝ) :
    ContinuousOn (mlProfile v y) (Ici 0) := by
  intro t ht
  have ht' : (0 : ℝ) ≤ t := ht
  have hR := ((restrictedLogLik_firstOrder hv y).1 t ht').continuousAt
  have hW : ContinuousAt (fun s => ∑ i, ivWeight (fun i => v i + s) i) t := by
    simp only [ivWeight, one_div]
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((hasDerivAt_id t).const_add (v i)).inv (by simp; linarith [hv i])).continuousAt
  have hWpos : 0 < ∑ i, ivWeight (fun i => v i + t) i :=
    sum_ivWeight_pos fun i => by linarith [hv i]
  have hL := (hW.log hWpos.ne').const_mul (1 / 2 : ℝ)
  have hfun : mlProfile v y = fun s =>
      restrictedLogLik v y s + 1 / 2 * Real.log (∑ i, ivWeight (fun i => v i + s) i) :=
    funext (mlProfile_eq v y)
  rw [hfun]
  exact (hR.add hL).continuousWithinAt

/-- **Existence of the maximum likelihood estimate for all data**: for at least one study and
`vᵢ > 0`, the log likelihood attains its maximum on `ℝ × [0, ∞)`, at `(β̂(t), t)` with `t` a
maximizer of the profile. -/
theorem exists_isMaxOn_mlLogLik [Nonempty ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i) (y : ι → ℝ) :
    ∃ β t, 0 ≤ t ∧ IsMaxOn (fun p : ℝ × ℝ => mlLogLik v y p.1 p.2) (univ ×ˢ Ici 0) (β, t) := by
  have hc : ∀ᶠ x in Filter.cocompact ℝ ⊓ 𝓟 (Ici 0), mlProfile v y x ≤ mlProfile v y 0 := by
    rw [cocompact_eq_atBot_atTop, inf_sup_right, eventually_sup]
    refine ⟨?_, ?_⟩
    · refine eventually_inf_principal.2 ?_
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx hx'
      exact absurd (mem_Ici.1 hx') (not_le.2 hx)
    · refine eventually_inf_principal.2 ?_
      filter_upwards [(tendsto_mlProfile_atTop hv y).eventually
        (eventually_le_atBot (mlProfile v y 0))] with x hx _
      exact hx
  obtain ⟨t, ht, hmax⟩ :=
    (continuousOn_mlProfile hv y).exists_isMaxOn' isClosed_Ici (mem_Ici.2 le_rfl) hc
  refine ⟨ivwEstimate (fun i => v i + t) y, t, ht, fun p hp => ?_⟩
  have hp2 : 0 ≤ p.2 := hp.2
  have h1 := mlLogLik_le_profile y (fun i => by linarith [hv i] : ∀ i, 0 < v i + p.2) p.1
  have h2 := isMaxOn_iff.1 hmax p.2 hp2
  change mlLogLik v y p.1 p.2 ≤ mlLogLik v y (ivwEstimate (fun i => v i + t) y) t
  rw [mlLogLik_ivwEstimate y fun i => by linarith [hv i, mem_Ici.1 ht]]
  exact h1.trans h2

/-- **Equal estimates**: if every `yᵢ = c`, then `(c, 0)` maximizes the log likelihood on
`ℝ × [0, ∞)`. The maximum exists for constant data as well. -/
theorem isMaxOn_mlLogLik_const {v : ι → ℝ} (hv : ∀ i, 0 < v i) (c : ℝ) :
    IsMaxOn (fun p : ℝ × ℝ => mlLogLik v (fun _ => c) p.1 p.2) (univ ×ˢ Ici 0) (c, 0) := by
  intro p hp
  have hp2 : 0 ≤ p.2 := hp.2
  change mlLogLik v (fun _ => c) p.1 p.2 ≤ mlLogLik v (fun _ => c) c 0
  simp only [mlLogLik, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero]
  have : ∀ i, Real.log (v i) + 0 ≤ Real.log (v i + p.2) + (c - p.1) ^ 2 / (v i + p.2) :=
    fun i => add_le_add (Real.log_le_log (hv i) (by linarith)) (div_nonneg (sq_nonneg _)
      (by linarith [hv i]))
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => this i
  simp only [add_zero] at hs
  linarith

/-! ### A positivity criterion -/

/-- **The derivative in the between study variance**:
`∂ℓ/∂t (β, t) = -½ ∑ [1 / (vᵢ + t) - (yᵢ - β)² / (vᵢ + t)²]`. -/
theorem hasDerivAt_mlLogLik {v : ι → ℝ} (y : ι → ℝ) (β : ℝ) {t : ℝ} (hvt : ∀ i, 0 < v i + t) :
    HasDerivAt (mlLogLik v y β)
      (-(1 / 2) * ∑ i, (1 / (v i + t) - (y i - β) ^ 2 / (v i + t) ^ 2)) t := by
  unfold mlLogLik
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ => ?_)
  have hlin : HasDerivAt (fun s => v i + s) 1 t := (hasDerivAt_id t).const_add _
  have h1 := hlin.log (hvt i).ne'
  have h2 := (hlin.inv (hvt i).ne').const_mul ((y i - β) ^ 2)
  convert h1.add h2 using 1
  · funext s
    simp [div_eq_mul_inv]
  · field_simp
    ring

/-- **Positivity of the maximum likelihood estimate.** With `b₀` the pooled estimate at `t = 0`,
if `∑ (yᵢ - b₀)² / vᵢ² > ∑ 1 / vᵢ`, then every maximizer `(β, t)` of the log likelihood on
`ℝ × [0, ∞)` has `t > 0`. -/
theorem pos_of_isMaxOn_mlLogLik [Nonempty ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i) {y : ι → ℝ}
    (hcrit : ∑ i, 1 / v i < ∑ i, (y i - ivwEstimate v y) ^ 2 / v i ^ 2) {β t : ℝ} (ht : 0 ≤ t)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => mlLogLik v y p.1 p.2) (univ ×ˢ Ici 0) (β, t)) :
    0 < t := by
  refine lt_of_le_of_ne ht fun h0 => ?_
  subst h0
  set b₀ := ivwEstimate v y
  have hv0 : ∀ i, 0 < v i + 0 := fun i => by simpa using hv i
  have hd := hasDerivAt_mlLogLik y b₀ hv0
  have hdpos : 0 < -(1 / 2) * ∑ i, (1 / (v i + 0) - (y i - b₀) ^ 2 / (v i + 0) ^ 2) := by
    simp only [add_zero, Finset.sum_sub_distrib]
    linarith
  refine not_isMaxOn_Icc_left_of_hasDerivAt hd hdpos one_pos fun s hs => ?_
  have h1 : mlLogLik v y b₀ s ≤ mlLogLik v y β 0 :=
    isMaxOn_iff.1 hmax (b₀, s) ⟨mem_univ _, hs.1⟩
  have h2 : mlLogLik v y β 0 ≤ mlLogLik v y b₀ 0 := by
    rw [mlLogLik_eq y β hv0, mlLogLik_eq y b₀ hv0]
    have hq := cochranQ_le hv0 y β
    have hb : ivwEstimate (fun i => v i + 0) y = b₀ := by simp [b₀]
    rw [cochranQ, hb] at hq
    linarith
  exact h1.trans h2

/-! ### Equal within study variances -/

/-- `∑ (yᵢ - β)² = S + k (ȳ - β)²` with `S = ∑ (yᵢ - ȳ)²`. -/
theorem sum_sq_sub_eq_regSxx_add [Nonempty ι] (y : ι → ℝ) (β : ℝ) :
    ∑ i, (y i - β) ^ 2 = regSxx y + Fintype.card ι * (regMean y - β) ^ 2 := by
  have hk : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : ∑ i, y i = Fintype.card ι * regMean y := by
    rw [regMean]
    field_simp
  have hexp : ∀ i, (y i - β) ^ 2 = (y i - regMean y) ^ 2 +
      2 * (regMean y - β) * y i - 2 * (regMean y - β) * regMean y + (regMean y - β) ^ 2 :=
    fun i => by ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, regSxx]
  ring

/-- **The log likelihood under equal variances**: for `vᵢ = c` and `u = c + t > 0`,
`ℓ(β, t) = -(k/2) (log u + (S/k) / u) - k (ȳ - β)² / (2 u)`. -/
theorem mlLogLik_equalVar [Nonempty ι] {c : ℝ} (y : ι → ℝ) (β : ℝ) {t : ℝ} (hct : 0 < c + t) :
    mlLogLik (fun _ : ι => c) y β t =
      -((Fintype.card ι : ℝ) / 2) * (Real.log (c + t) + regSxx y / Fintype.card ι / (c + t)) -
        Fintype.card ι * (regMean y - β) ^ 2 / (2 * (c + t)) := by
  have hk : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hu := hct.ne'
  have h := sum_sq_sub_eq_regSxx_add y β
  simp only [mlLogLik, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_div, h]
  field_simp
  ring

/-- **The closed form under equal variances**: for `vᵢ = c > 0` and `k` studies, `(β, t)` with
`t ≥ 0` maximizes the log likelihood on `ℝ × [0, ∞)` exactly when `β = ȳ` and
`t = max 0 (S / k - c)`. -/
theorem isMaxOn_mlLogLik_const_iff [Nonempty ι] {c : ℝ} (hc : 0 < c) (y : ι → ℝ) {β t : ℝ}
    (ht : 0 ≤ t) :
    IsMaxOn (fun p : ℝ × ℝ => mlLogLik (fun _ : ι => c) y p.1 p.2) (univ ×ˢ Ici 0) (β, t) ↔
      β = regMean y ∧ t = max 0 (regSxx y / Fintype.card ι - c) := by
  have hk : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set a := regSxx y / Fintype.card ι with ha
  have hstar : max 0 (a - c) = max c a - c := by
    rw [← max_sub_sub_right, sub_self]
  have hu : 0 < max c a := lt_of_lt_of_le hc (le_max_left _ _)
  have hval : ∀ β' t', 0 ≤ t' → mlLogLik (fun _ : ι => c) y β' t' ≤
      -((Fintype.card ι : ℝ) / 2) * (Real.log (c + t') + a / (c + t')) := by
    intro β' t' ht'
    have hct : 0 < c + t' := by linarith
    rw [mlLogLik_equalVar y β' hct]
    have : 0 ≤ Fintype.card ι * (regMean y - β') ^ 2 / (2 * (c + t')) := by
      have := sq_nonneg (regMean y - β')
      positivity
    linarith
  have hprof : ∀ t', 0 ≤ t' → -((Fintype.card ι : ℝ) / 2) * (Real.log (c + t') + a / (c + t')) ≤
      -((Fintype.card ι : ℝ) / 2) * (Real.log (max c a) + a / max c a) := by
    intro t' ht'
    rcases eq_or_ne (c + t') (max c a) with h | h
    · rw [h]
    · have := log_add_div_lt hc (by linarith : c ≤ c + t') h
      nlinarith
  have hatstar : mlLogLik (fun _ : ι => c) y (regMean y) (max 0 (a - c)) =
      -((Fintype.card ι : ℝ) / 2) * (Real.log (max c a) + a / max c a) := by
    rw [mlLogLik_equalVar y _ (by linarith [hu, hstar]), hstar, add_sub_cancel, sub_self]
    simp [ha]
  constructor
  · intro hmax
    have hge := isMaxOn_iff.1 hmax (regMean y, max 0 (a - c)) ⟨mem_univ _, le_max_left _ _⟩
    simp only at hge
    rw [hatstar] at hge
    have hut : c + t = max c a := by
      by_contra hne
      have := log_add_div_lt hc (by linarith : c ≤ c + t) hne
      have := hval β t ht
      nlinarith
    have ht' : t = max 0 (a - c) := by rw [hstar]; linarith
    refine ⟨?_, ht'⟩
    have hle := hge
    rw [mlLogLik_equalVar y β (by linarith [hu, hut]), hut] at hle
    have hpos : 0 < Fintype.card ι * (regMean y - β) ^ 2 / (2 * max c a) ∨
        (regMean y - β) ^ 2 = 0 := by
      rcases eq_or_ne ((regMean y - β) ^ 2) 0 with h | h
      · exact Or.inr h
      · exact Or.inl (by have := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h); positivity)
    rcases hpos with h | h
    · linarith
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
      linarith
  · rintro ⟨rfl, rfl⟩ p hp
    have hp2 : 0 ≤ p.2 := hp.2
    change mlLogLik (fun _ : ι => c) y p.1 p.2 ≤
      mlLogLik (fun _ : ι => c) y (regMean y) (max 0 (a - c))
    rw [hatstar]
    exact (hval p.1 p.2 hp2).trans (hprof p.2 hp2)

end MetaAnalysis

end CausalInference
