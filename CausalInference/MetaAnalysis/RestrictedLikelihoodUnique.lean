/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.RestrictedLikelihoodUniqueScore
public import CausalInference.MetaAnalysis.RestrictedLikelihoodInterior

/-!
# A unique restricted maximum likelihood estimate with unequal variances

The restricted log likelihood `ℓ_R` of the between study variance has a maximizer on `[0, ∞)`
(`exists_isMaxOn_restrictedLogLik`); it is unique for equal within study variances and for two
studies, and it can fail to be unique for three studies
(`exists_two_isMaxOn_restrictedLogLik`). This file gives conditions, checkable from the data by
finitely many arithmetic comparisons, for a unique maximizer with any number `k ≥ 2` of studies
and unequal variances.

**The scaled score.** Let `0 < v₋ ≤ vᵢ ≤ v₊`. The function `G(t) = (v₊ + t)² ℓ_R'(t)`
(`scaledRestrictedScore`) has the sign of the restricted score, and its derivative satisfies
(`scaledRestrictedScore_deriv_bound`, at `s = v + t`)

`(v₋ + t) G'(t) ≤ (v₊ + t) c(t) ((v₊ + t)/2 - (v₋ + t))`,

with `c(t) > 0` the slope of `Q`. So `G` is strictly decreasing on `[T, ∞)` whenever
`T ≥ max 0 (v₊ - 2 v₋)` (`strictAntiOn_scaledRestrictedScore`). A strictly decreasing `G` has at
most one zero, so the score changes sign at most once, from positive to negative.

**Results.**

* **Spread at most two** (`restrictedScore_sign_of_le_two_mul`,
  `existsUnique_isMaxOn_restrictedLogLik_of_le_two_mul`): if `v₊ ≤ 2 v₋`, then for all data the
  restricted score is positive on `(0, c)` and negative on `(c, ∞)` for some `c ≥ 0`, and `c` is
  the only maximizer of `ℓ_R` on `[0, ∞)`. No condition on the estimates is needed.
* **Any spread, a data condition** (`restrictedScore_sign_of_slope_lt_residualSqSum`): if
  `T ≥ max 0 (v₊ - 2 v₋)` and `c(0) < R(T)`, with `c(0) = ∑ wᵢ - ∑ wᵢ² / ∑ wᵢ` at `wᵢ = 1/vᵢ` and
  `R(T) = ∑ wᵢ² (yᵢ - θ̂)²` at `wᵢ = 1/(vᵢ + T)`, then the score is positive on `[0, T]` and the
  maximizer is unique and larger than `T`. Proof: `R` and `c` are nonincreasing.
* **Locating the maximizer** (`mem_Ioo_of_restrictedScore_sign`): under one sign change, a
  positive score at `a ≥ 0` and a negative score at `b > 0` put the maximizer in `(a, b)`.

The general step from a decreasing scaled score to one sign change is
`restrictedScore_sign_of_strictAntiOn`. The data with two maximizers violate both conditions
(`twoPeak_violates_uniqueness_conditions`), and uniqueness also holds for some data with
`v₊ > 2 v₋` (`example_unique_reml_spread_above_two`).

## Main definitions

* `scaledRestrictedScore`.

## Main results

* `hasDerivAt_scaledRestrictedScore`, `strictAntiOn_scaledRestrictedScore`.
* `restrictedScore_sign_of_strictAntiOn`, `isMaxOn_restrictedLogLik_iff_of_score_sign`.
* `restrictedScore_sign_of_le_two_mul`, `existsUnique_isMaxOn_restrictedLogLik_of_le_two_mul`.
* `restrictedScore_sign_of_slope_lt_residualSqSum`, `mem_Ioo_of_restrictedScore_sign`.

## References

* H. D. Patterson and R. Thompson, *Recovery of inter-block information when block sizes are
  unequal*, Biometrika 58 (1971).
-/

@[expose] public section

namespace CausalInference

namespace MetaAnalysis

open Set

variable {ι : Type*} [Fintype ι]

/-- The restricted score scaled by `(a + t)²`: `G(t) = (a + t)² ℓ_R'(t)`, used with
`a = max vᵢ`. -/
noncomputable def scaledRestrictedScore (a : ℝ) (v y : ι → ℝ) (t : ℝ) : ℝ :=
  (a + t) ^ 2 * restrictedScore v y t

/-- The derivative of the scaled score: `G'(t) = 2 (a + t) ℓ_R'(t) + (a + t)² ℓ_R''(t)`. -/
theorem hasDerivAt_scaledRestrictedScore [Nonempty ι] (a : ℝ) {v : ι → ℝ} (y : ι → ℝ) {t : ℝ}
    (ht : ∀ i, 0 < v i + t) :
    HasDerivAt (scaledRestrictedScore a v y)
      (2 * (a + t) * (1 / 2 * (residualSqSum (fun i => v i + t) y -
          cochranQSlope fun i => v i + t)) +
        (a + t) ^ 2 * (1 / 2 * slopeTraceSq (fun i => v i + t) -
          residualCubeForm (fun i => v i + t) y)) t := by
  have h1 : HasDerivAt (fun u => (a + u) ^ 2) (2 * (a + t)) t := by
    have := ((hasDerivAt_id t).const_add a).fun_pow 2
    simp only [id] at this
    convert this using 1
    norm_num
  have h := h1.mul (hasDerivAt_restrictedScore y ht)
  have hfun : scaledRestrictedScore a v y = fun u => (a + u) ^ 2 * restrictedScore v y u := rfl
  rw [hfun]
  convert h using 1
  rw [restrictedScore_eq_residualSqSum]

/-- **The scaled score is strictly decreasing beyond `v₊ - 2 v₋`**: let `0 < v₋ ≤ vᵢ ≤ v₊` for
`k ≥ 2` studies and `T ≥ 0` with `v₊ - 2 v₋ ≤ T`. Then `t ↦ (v₊ + t)² ℓ_R'(t)` is strictly
decreasing on `[T, ∞)`, for all data `y`. -/
theorem strictAntiOn_scaledRestrictedScore {v : ι → ℝ} (hk : 2 ≤ Fintype.card ι)
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hmin : ∀ i, vmin ≤ v i) (hmax : ∀ i, v i ≤ vmax)
    (y : ι → ℝ) {T : ℝ} (hT : 0 ≤ T) (hTv : vmax - 2 * vmin ≤ T) :
    StrictAntiOn (scaledRestrictedScore vmax v y) (Ici T) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hpos : ∀ t, 0 ≤ t → ∀ i, 0 < v i + t := fun t ht i => by linarith [hmin i]
  have hd := fun t (ht : T ≤ t) => hasDerivAt_scaledRestrictedScore vmax y (hpos t (hT.trans ht))
  refine strictAntiOn_of_deriv_neg (convex_Ici T)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ici, mem_Ioi] at hx
  rw [(hd x hx.le).deriv]
  have hx0 : 0 < x := lt_of_le_of_lt hT hx
  have hs := hpos x hx0.le
  have hb := scaledRestrictedScore_deriv_bound hs (smin := vmin + x) (smax := vmax + x)
    (by linarith)
    (fun i => by linarith [hmin i]) (fun i => by linarith [hmax i]) y
  have hc := cochranQSlope_pos hs (by omega)
  obtain ⟨i0⟩ := hne
  have hvmax : 0 < vmax + x := by linarith [hmin i0, hmax i0]
  have hneg : (vmax + x) * cochranQSlope (fun i => v i + x) * ((vmax + x) / 2 - (vmin + x)) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hvmax hc) (by linarith)
  by_contra hge
  have : 0 ≤ (vmin + x) * (2 * (vmax + x) * (1 / 2 * (residualSqSum (fun i => v i + x) y -
      cochranQSlope fun i => v i + x)) + (vmax + x) ^ 2 * (1 / 2 * slopeTraceSq (fun i => v i + x) -
        residualCubeForm (fun i => v i + x) y)) :=
    mul_nonneg (by linarith) (not_lt.1 hge)
  linarith

/-- **From a decreasing scaled score to one sign change**: let `vᵢ > 0`, `k ≥ 2`, the restricted
score positive on `(0, T]`, and `(v₊ + t)² ℓ_R'(t)` strictly decreasing on
`[T, ∞)`. Then a maximizer `c ≥ T` of `ℓ_R` on `[0, ∞)` exists with restricted score positive on
`(0, c)` and negative on `(c, ∞)` (and `0` at `c` if `c > 0`). -/
theorem restrictedScore_sign_of_strictAntiOn {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hk : 2 ≤ Fintype.card ι) {vmax : ℝ} (y : ι → ℝ) {T : ℝ}
    (hposT : ∀ t, 0 < t → t ≤ T → 0 < restrictedScore v y t)
    (hanti : StrictAntiOn (scaledRestrictedScore vmax v y) (Ici T)) :
    ∃ c, T ≤ c ∧ IsMaxOn (restrictedLogLik v y) (Ici 0) c ∧
      (0 < c → restrictedScore v y c = 0) ∧
      (∀ t, 0 < t → t < c → 0 < restrictedScore v y t) ∧
      (∀ t, c < t → restrictedScore v y t < 0) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨m, hm0, hmaxm, hcrit, hbd⟩ := exists_isMaxOn_restrictedLogLik hv hk y
  have hmT : T ≤ m := by
    by_contra hlt'
    have hlt := not_le.1 hlt'
    have hTpos : 0 < T := lt_of_le_of_lt hm0 hlt
    have hmono : StrictMonoOn (restrictedLogLik v y) (Icc 0 T) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 T)
        ((continuousOn_restrictedLogLik hv y).mono Icc_subset_Ici_self) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hasDerivAt_restrictedLogLik y fun i => add_pos (hv i) hx.1).deriv]
      exact hposT x hx.1 hx.2.le
    have hlt' := hmono ⟨hm0, hlt.le⟩ ⟨hTpos.le, le_rfl⟩ hlt
    exact absurd (hmaxm (show T ∈ Ici (0 : ℝ) from hTpos.le)) (not_le.2 hlt')
  have hGm : scaledRestrictedScore vmax v y m ≤ 0 := by
    rcases hm0.lt_or_eq with h | h
    · simp [scaledRestrictedScore, hcrit h]
    · subst h
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hbd rfl)
  refine ⟨m, hmT, hmaxm, hcrit, fun t ht htm => ?_, fun t hmt => ?_⟩
  · rcases le_or_gt t T with htT | htT
    · exact hposT t ht htT
    · have hG := hanti (mem_Ici.2 htT.le) (mem_Ici.2 hmT) htm
      have hGm0 : scaledRestrictedScore vmax v y m = 0 := by
        simp [scaledRestrictedScore, hcrit (ht.trans htm)]
      rw [hGm0, scaledRestrictedScore] at hG
      exact pos_of_mul_pos_right hG (sq_nonneg _)
  · have hG := hanti (mem_Ici.2 hmT) (mem_Ici.2 (hmT.trans hmt.le)) hmt
    have hlt : scaledRestrictedScore vmax v y t < 0 := lt_of_lt_of_le hG hGm
    rw [scaledRestrictedScore] at hlt
    by_contra hge
    exact absurd hlt (not_lt.2 (mul_nonneg (sq_nonneg _) (not_lt.1 hge)))

/-- **One sign change characterizes the maximizer**: for `vᵢ > 0`, if the restricted score is
positive on `(0, c)` and negative on `(c, ∞)`, `c ≥ 0`, then `t ≥ 0` maximizes `ℓ_R` on `[0, ∞)`
if and only if `t = c`. -/
theorem isMaxOn_restrictedLogLik_iff_of_score_sign [Nonempty ι] {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (y : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hpos : ∀ t, 0 < t → t < c → 0 < restrictedScore v y t)
    (hneg : ∀ t, c < t → restrictedScore v y t < 0) {t : ℝ} (ht : 0 ≤ t) :
    IsMaxOn (restrictedLogLik v y) (Ici 0) t ↔ t = c := by
  have hlt := fun {u : ℝ} (hu : 0 ≤ u) (huc : u ≠ c) =>
    restrictedLogLik_lt_of_score_sign hv y hc hpos hneg hu huc
  constructor
  · intro hmax
    by_contra hne
    exact absurd (hmax (show c ∈ Ici (0 : ℝ) from hc)) (not_le.2 (hlt ht hne))
  · rintro rfl
    intro u hu
    rcases eq_or_ne u t with h | h
    · change restrictedLogLik v y u ≤ restrictedLogLik v y t
      rw [h]
    · exact (hlt hu h).le

/-- **Spread at most two: one sign change of the score and a unique restricted maximum
likelihood estimate**, for every number `k ≥ 2` of studies and all data. Let
`0 < vᵢ`, `v₋ ≤ vᵢ ≤ v₊` and `v₊ ≤ 2 v₋`. Then there is `c ≥ 0` with restricted score positive on
`(0, c)` and negative on `(c, ∞)`, and `t ≥ 0` maximizes the restricted log likelihood on
`[0, ∞)` exactly when `t = c`. Proof: `(v₊ + t)² ℓ_R'(t)` is strictly decreasing on `[0, ∞)`
(`strictAntiOn_scaledRestrictedScore`). -/
theorem restrictedScore_sign_of_le_two_mul {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hk : 2 ≤ Fintype.card ι) {vmin vmax : ℝ} (hmin : ∀ i, vmin ≤ v i) (hmax : ∀ i, v i ≤ vmax)
    (hratio : vmax ≤ 2 * vmin) (y : ι → ℝ) :
    ∃ c, 0 ≤ c ∧ (∀ t, 0 < t → t < c → 0 < restrictedScore v y t) ∧
      (∀ t, c < t → restrictedScore v y t < 0) ∧
      ∀ t, 0 ≤ t → (IsMaxOn (restrictedLogLik v y) (Ici 0) t ↔ t = c) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have i0 : ι := hne.some
  have hvmin : 0 < vmin := by linarith [hv i0, hmax i0]
  obtain ⟨c, hc, -, -, hpos, hneg⟩ := restrictedScore_sign_of_strictAntiOn hv hk y
    (fun t ht htT => absurd htT (not_le.2 ht))
    (strictAntiOn_scaledRestrictedScore hk hvmin hmin hmax y le_rfl (by linarith))
  exact ⟨c, hc, hpos, hneg, fun t ht => isMaxOn_restrictedLogLik_iff_of_score_sign hv y hc hpos
    hneg ht⟩

/-- **A unique restricted maximum likelihood estimate when `max vᵢ ≤ 2 min vᵢ`**: for `k ≥ 2`
studies with positive variances `v₋ ≤ vᵢ ≤ v₊ ≤ 2 v₋` and all data, the restricted log likelihood
has exactly one maximizer on `[0, ∞)`. -/
theorem existsUnique_isMaxOn_restrictedLogLik_of_le_two_mul {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hk : 2 ≤ Fintype.card ι) {vmin vmax : ℝ} (hmin : ∀ i, vmin ≤ v i) (hmax : ∀ i, v i ≤ vmax)
    (hratio : vmax ≤ 2 * vmin) (y : ι → ℝ) :
    ∃! t, 0 ≤ t ∧ IsMaxOn (restrictedLogLik v y) (Ici 0) t := by
  obtain ⟨c, hc, -, -, hiff⟩ := restrictedScore_sign_of_le_two_mul hv hk hmin hmax hratio y
  exact ⟨c, ⟨hc, (hiff c hc).2 rfl⟩, fun t ⟨ht, hmax'⟩ => (hiff t ht).1 hmax'⟩

/-- **Any spread, a data condition**: let `0 < v₋ ≤ vᵢ ≤ v₊` for `k ≥ 2` studies, `T ≥ 0` with
`v₊ - 2 v₋ ≤ T`, and suppose `c(0) < R(T)`: the slope `∑ wᵢ - ∑ wᵢ² / ∑ wᵢ` at `t = 0` is below
`∑ wᵢ² (yᵢ - θ̂)²` at `t = T` (both finite sums of the data). Then the restricted score is positive
on `[0, T]`, there is `c > T` with restricted score positive on `(0, c)` and negative on
`(c, ∞)`, and `c` is the only maximizer of the restricted log likelihood on `[0, ∞)`. Proof: `R`
and `c` are nonincreasing in `t`, so `R(t) ≥ R(T) > c(0) ≥ c(t)` on `[0, T]`; beyond `T` the
scaled score decreases. -/
theorem restrictedScore_sign_of_slope_lt_residualSqSum {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hk : 2 ≤ Fintype.card ι) {vmin vmax : ℝ} (hvmin : 0 < vmin) (hmin : ∀ i, vmin ≤ v i)
    (hmax : ∀ i, v i ≤ vmax) (y : ι → ℝ) {T : ℝ} (hT : 0 ≤ T) (hTv : vmax - 2 * vmin ≤ T)
    (hRc : cochranQSlope v < residualSqSum (fun i => v i + T) y) :
    (∀ t, 0 ≤ t → t ≤ T → 0 < restrictedScore v y t) ∧
      ∃ c, T < c ∧ restrictedScore v y c = 0 ∧
        (∀ t, 0 < t → t < c → 0 < restrictedScore v y t) ∧
        (∀ t, c < t → restrictedScore v y t < 0) ∧
        ∀ t, 0 ≤ t → (IsMaxOn (restrictedLogLik v y) (Ici 0) t ↔ t = c) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hpos0 : ∀ t, 0 ≤ t → t ≤ T → 0 < restrictedScore v y t := by
    intro t ht htT
    have hR := antitoneOn_residualSqSum hv y (mem_Ici.2 ht) (mem_Ici.2 hT) htT
    have hc := antitoneOn_cochranQSlope hv (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 ht) ht
    simp only [add_zero] at hc
    rw [restrictedScore_eq_residualSqSum]
    simp only at hR hc
    linarith
  obtain ⟨c, hcT, hmaxc, hcrit, hpos, hneg⟩ := restrictedScore_sign_of_strictAntiOn hv hk y
    (fun t ht htT => hpos0 t ht.le htT)
    (strictAntiOn_scaledRestrictedScore hk hvmin hmin hmax y hT hTv)
  have hc0 : 0 < c := by
    rcases (hT.trans hcT).lt_or_eq with h | h
    · exact h
    · subst h
      exact absurd ((restrictedLogLik_firstOrder hv y).2.2.2 hmaxc)
        (not_le.2 (hpos0 0 le_rfl hT))
  have hcTlt : T < c := by
    rcases hcT.lt_or_eq with h | h
    · exact h
    · subst h
      exact absurd (hcrit hc0) (hpos0 T hT le_rfl).ne'
  exact ⟨hpos0, c, hcTlt, hcrit hc0, hpos, hneg, fun t ht =>
    isMaxOn_restrictedLogLik_iff_of_score_sign hv y hc0.le hpos hneg ht⟩

/-- **Locating the maximizer from two signs of the score**: under one sign change at a
maximizer `c` (score positive on `(0, c)`, negative on `(c, ∞)`), a positive score at `a ≥ 0`
and a negative score at `b > 0` give `a < c < b`. -/
theorem mem_Ioo_of_restrictedScore_sign [Nonempty ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (y : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) (hmaxc : IsMaxOn (restrictedLogLik v y) (Ici 0) c)
    (hpos : ∀ t, 0 < t → t < c → 0 < restrictedScore v y t)
    (hneg : ∀ t, c < t → restrictedScore v y t < 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hSa : 0 < restrictedScore v y a) (hSb : restrictedScore v y b < 0) : c ∈ Ioo a b := by
  have hfo := restrictedLogLik_firstOrder hv y
  have hcrit : 0 < c → restrictedScore v y c = 0 := fun h => by
    simp only [restrictedScore, hfo.2.1 c h hmaxc, sub_self, mul_zero]
  refine ⟨?_, ?_⟩
  · rcases lt_trichotomy a c with h | h | h
    · exact h
    · subst h
      rcases ha.lt_or_eq with h0 | h0
      · exact absurd (hcrit h0) hSa.ne'
      · subst h0; exact absurd (hfo.2.2.2 hmaxc) (not_le.2 hSa)
    · exact absurd (hneg a h) (not_lt.2 hSa.le)
  · rcases lt_trichotomy c b with h | h | h
    · exact h
    · subst h; exact absurd (hcrit hb) hSb.ne
    · exact absurd (hpos b hb h) (not_lt.2 hSb.le)

end MetaAnalysis

end CausalInference
