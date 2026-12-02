/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.RestrictedLikelihoodUniqueCritical
public import CausalInference.MetaAnalysis.RestrictedLikelihoodTieTwoStudy
public import CausalInference.MetaAnalysis.RestrictedLikelihoodTie

/-!
# The number of local maximizers of the restricted likelihood

For `k ≥ 2` studies with positive within study variances the restricted score has at most
`2k - 3` zeros in `[0, ∞)` (`card_le_of_restrictedScore_eq_zero`). Between two local maximizers
of a continuous function there is an interior minimizer, which is a further zero of the
derivative. Counting both kinds of zeros gives a bound on the number of local maximizers that is
about half the bound on the number of critical points.

* **A minimizer between two maximizers** (`exists_mem_Ioo_isMinOn_of_le`): if `f` is continuous
  on `[a, b]`, `a < b`, `f ≤ f a` on a right neighborhood of `a` and `f ≤ f b` on a left
  neighborhood of `b`, then `f` attains its minimum over `[a, b]` at a point of `(a, b)`. If the
  minimum is attained at an endpoint, a point of the one sided neighborhood is also a minimizer.
  No strictness of the maximizers is used.
* **At most `k - 1` local maximizers on `[0, ∞)`** (`card_le_of_isLocalMaxOn_restrictedLogLik`):
  every finite set of points `t ≥ 0` that are local maximizers of `ℓ_R` relative to `[0, ∞)` (at
  `t = 0` a one sided local maximizer) has at most `k - 1` elements. Proof: list the points as
  `m₀ < m₁ < ⋯ < m_r`. The points `m₁, …, m_r` and one interior minimizer in each gap
  `(m_{j-1}, m_j)` are distinct positive zeros of the score, so `2r ≤ 2k - 3`, that is
  `r + 1 ≤ k - 1`. In particular the local maximizers in `(0, ∞)` number at most `k - 1`
  (`card_le_of_isLocalMax_restrictedLogLik_pos`).
* **Two studies** (`isMaxOn_of_isLocalMaxOn_restrictedLogLik_fin_two`): the restricted likelihood
  of two studies is unimodal on `[0, ∞)`: every local maximizer relative to `[0, ∞)` is the
  global maximizer `max 0 ((y₁ - y₂)² / 2 - (v₁ + v₂) / 2)`.
* **Three studies** (`exists_card_eq_two_isLocalMax_twoPeak`): the bound `k - 1 = 2` is attained
  by `v = (1/10, 1/10, 10)` and `y = (0, 1/2, 10)`, which have exactly two local maximizers in
  `(0, ∞)` in the sense that two exist and no finite set of local maximizers on `[0, ∞)` has
  more than two elements.

## Main results

* `exists_mem_Ioo_isMinOn_of_le`, `card_le_of_isLocalMaxOn_restrictedLogLik`,
  `card_le_of_isLocalMax_restrictedLogLik_pos`, `isMaxOn_of_isLocalMaxOn_restrictedLogLik_fin_two`,
  `exists_card_eq_two_isLocalMax_twoPeak`.
* Instances: `isLocalMaxOn_restrictedLogLik_example_two_iff`, `twoPeak_card_isLocalMaxOn_le`.

## References

* H. D. Patterson and R. Thompson, *Recovery of inter-block information when block sizes are
  unequal*, Biometrika 58 (1971).
-/

@[expose] public section

namespace CausalInference

namespace MetaAnalysis

open Set Filter Topology

/-! ### A minimizer between two maximizers -/

/-- **A minimizer between two one sided maximizers**: let `f` be continuous on `[a, b]` with
`a < b`, with `f ≤ f a` on a right neighborhood of `a` and `f ≤ f b` on a left neighborhood of
`b`. Then some `c ∈ (a, b)` minimizes `f` over `[a, b]`. -/
theorem exists_mem_Ioo_isMinOn_of_le {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (ha : ∀ᶠ x in 𝓝[>] a, f x ≤ f a)
    (hb : ∀ᶠ x in 𝓝[<] b, f x ≤ f b) : ∃ c ∈ Ioo a b, IsMinOn f (Icc a b) c := by
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) hf
  rcases eq_or_lt_of_le hc.1 with hca | hca
  · subst hca
    obtain ⟨x, hxa, hx⟩ := (ha.and (Ioo_mem_nhdsGT hab)).exists
    exact ⟨x, hx, fun z hz => hxa.trans (hmin hz)⟩
  rcases eq_or_lt_of_le hc.2 with hcb | hcb
  · subst hcb
    obtain ⟨x, hxb, hx⟩ := (hb.and (Ioo_mem_nhdsLT hab)).exists
    exact ⟨x, hx, fun z hz => hxb.trans (hmin hz)⟩
  · exact ⟨c, ⟨hca, hcb⟩, hmin⟩

variable {ι : Type*} [Fintype ι]

/-! ### Counting local maximizers -/

/-- The zeros produced by a finite set of local maximizers: for a nonempty finite set `M ⊆ [0, ∞)`
of local maximizers of `ℓ_R` relative to `[0, ∞)`, there is a finite set `Z` of positive zeros of
the restricted score, each at most some element of `M`, with `2 |M| ≤ |Z| + 2`. -/
theorem exists_zeros_of_isLocalMaxOn_restrictedLogLik [Nonempty ι] {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (y : ι → ℝ) (M : Finset ℝ)
    (hM : ∀ t ∈ M, 0 ≤ t ∧ IsLocalMaxOn (restrictedLogLik v y) (Ici 0) t) (hne : M.Nonempty) :
    ∃ Z : Finset ℝ, (∀ z ∈ Z, 0 < z ∧ restrictedScore v y z = 0) ∧
      (∀ z ∈ Z, ∃ m ∈ M, z ≤ m) ∧ 2 * M.card ≤ Z.card + 2 := by
  classical
  set f := restrictedLogLik v y
  have hd : ∀ t, 0 ≤ t → HasDerivAt f (restrictedScore v y t) t := fun t ht =>
    hasDerivAt_restrictedLogLik y fun i => add_pos_of_pos_of_nonneg (hv i) ht
  induction M using Finset.induction_on_max with
  | empty => exact absurd hne (by simp)
  | insert m s hlt ih =>
    have hm := hM m (Finset.mem_insert_self m s)
    have hs : ∀ t ∈ s, 0 ≤ t ∧ IsLocalMaxOn f (Ici 0) t := fun t ht =>
      hM t (Finset.mem_insert_of_mem ht)
    have hms : m ∉ s := fun h => lt_irrefl m (hlt m h)
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨Z, hZ, hZle, hcard⟩ := ih hsne hs
    set a := s.max' hsne
    have has : a ∈ s := s.max'_mem hsne
    have ha0 : 0 ≤ a := (hs a has).1
    have ham : a < m := hlt a has
    have hm0 : 0 < m := ha0.trans_lt ham
    have hmax : IsLocalMax f m := (hm.2).isLocalMax (Ici_mem_nhds hm0)
    have hra : ∀ᶠ x in 𝓝[>] a, f x ≤ f a :=
      nhdsWithin_mono a (Ioi_subset_Ici_self.trans (Ici_subset_Ici.2 ha0)) (hs a has).2
    have hrm : ∀ᶠ x in 𝓝[<] m, f x ≤ f m := nhdsWithin_le_nhds hmax
    have hcont : ContinuousOn f (Icc a m) := fun x hx =>
      (hd x (ha0.trans hx.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hcmin⟩ := exists_mem_Ioo_isMinOn_of_le ham hcont hra hrm
    have hc0 : 0 < c := ha0.trans_lt hc.1
    have hcz : restrictedScore v y c = 0 :=
      (hcmin.isLocalMin (Icc_mem_nhds hc.1 hc.2)).hasDerivAt_eq_zero (hd c hc0.le)
    have hmz : restrictedScore v y m = 0 := hmax.hasDerivAt_eq_zero (hd m hm0.le)
    have hZa : ∀ z ∈ Z, z ≤ a := fun z hz => by
      obtain ⟨t, ht, hzt⟩ := hZle z hz
      exact hzt.trans (s.le_max' t ht)
    have hcZ : c ∉ Z := fun h => absurd (hZa c h) (not_le.2 hc.1)
    have hmZ : m ∉ insert c Z := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hc.2.ne', fun h => absurd (hZa m h) (not_le.2 ham)⟩
    refine ⟨insert m (insert c Z), ?_, ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact ⟨hm0, hmz⟩
      · exact ⟨hc0, hcz⟩
      · exact hZ z hz
    · intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact ⟨z, Finset.mem_insert_self z s, le_rfl⟩
      · exact ⟨m, Finset.mem_insert_self m s, hc.2.le⟩
      · obtain ⟨t, ht, hzt⟩ := hZle z hz
        exact ⟨t, Finset.mem_insert_of_mem ht, hzt⟩
    · rw [Finset.card_insert_of_notMem hms, Finset.card_insert_of_notMem hmZ,
        Finset.card_insert_of_notMem hcZ]
      omega

/-- **At most `k - 1` local maximizers on `[0, ∞)`**: for `k ≥ 2` studies with positive within
study variances and any estimates, every finite set of points `t ≥ 0` that are local maximizers
of the restricted log likelihood relative to `[0, ∞)` has at most `k - 1` elements. The point
`t = 0` counts when it is a one sided local maximizer. -/
theorem card_le_of_isLocalMaxOn_restrictedLogLik {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hk : 2 ≤ Fintype.card ι) (y : ι → ℝ) {M : Finset ℝ}
    (hM : ∀ t ∈ M, 0 ≤ t ∧ IsLocalMaxOn (restrictedLogLik v y) (Ici 0) t) :
    M.card ≤ Fintype.card ι - 1 := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  rcases M.eq_empty_or_nonempty with rfl | hMne
  · simp
  obtain ⟨Z, hZ, -, hcard⟩ := exists_zeros_of_isLocalMaxOn_restrictedLogLik hv y M hM hMne
  have hZk := card_le_of_restrictedScore_eq_zero hv hk y fun z hz => ⟨(hZ z hz).1.le, (hZ z hz).2⟩
  omega

/-- **At most `k - 1` interior local maximizers**: for `k ≥ 2` studies with positive within study
variances, every finite set of local maximizers `t > 0` of the restricted log likelihood has at
most `k - 1` elements. -/
theorem card_le_of_isLocalMax_restrictedLogLik_pos {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hk : 2 ≤ Fintype.card ι) (y : ι → ℝ) {M : Finset ℝ}
    (hM : ∀ t ∈ M, 0 < t ∧ IsLocalMax (restrictedLogLik v y) t) :
    M.card ≤ Fintype.card ι - 1 :=
  card_le_of_isLocalMaxOn_restrictedLogLik hv hk y fun t ht =>
    ⟨(hM t ht).1.le, (hM t ht).2.isLocalMaxOn _⟩

/-! ### Two and three studies -/

/-- **The restricted likelihood of two studies is unimodal on `[0, ∞)`**: for positive variances,
every local maximizer `t ≥ 0` of `ℓ_R` relative to `[0, ∞)` is its global maximizer on `[0, ∞)`,
and equals `max 0 ((y₁ - y₂)² / 2 - (v₁ + v₂) / 2)`. Proof: the global maximizer exists
(`exists_isMaxOn_restrictedLogLik`) and is also a local maximizer, and there is at most
`2 - 1 = 1` local maximizer. -/
theorem isMaxOn_of_isLocalMaxOn_restrictedLogLik_fin_two {v : Fin 2 → ℝ} (hv : ∀ i, 0 < v i)
    (y : Fin 2 → ℝ) {t : ℝ} (ht : 0 ≤ t) (hloc : IsLocalMaxOn (restrictedLogLik v y) (Ici 0) t) :
    IsMaxOn (restrictedLogLik v y) (Ici 0) t ∧
      t = max 0 ((y 0 - y 1) ^ 2 / 2 - (v 0 + v 1) / 2) := by
  classical
  obtain ⟨s, hs, hsmax, -, -⟩ := exists_isMaxOn_restrictedLogLik hv (by simp) y
  have hcard := card_le_of_isLocalMaxOn_restrictedLogLik (M := {t, s}) hv (by simp) y
    (by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact ⟨ht, hloc⟩
      · exact ⟨hs, hsmax.isLocalMaxOn⟩)
  have hts : t = s := by
    by_contra hne
    rw [Finset.card_pair hne] at hcard
    simp at hcard
  subst hts
  exact ⟨hsmax, (isMaxOn_restrictedLogLik_fin_two_iff hv y ht).1 hsmax⟩

/-- **The bound `k - 1` is attained for three studies**: for `v = (1/10, 1/10, 10)` and
`y = (0, 1/2, 10)` there are two local maximizers in `(0, ∞)`, and every finite set of local
maximizers on `[0, ∞)` (relative to `[0, ∞)`) has at most `3 - 1 = 2` elements. -/
theorem exists_card_eq_two_isLocalMax_twoPeak :
    (∃ M : Finset ℝ, M.card = Fintype.card (Fin 3) - 1 ∧
        ∀ t ∈ M, 0 < t ∧ IsLocalMax (restrictedLogLik twoPeakVar twoPeakEst) t) ∧
      ∀ M : Finset ℝ, (∀ t ∈ M, 0 ≤ t ∧
        IsLocalMaxOn (restrictedLogLik twoPeakVar twoPeakEst) (Ici 0) t) →
        M.card ≤ Fintype.card (Fin 3) - 1 := by
  obtain ⟨m₁, -, m₂, h₁, -, h₂, l₁, l₂, -⟩ := restrictedLogLik_twoPeak
  refine ⟨⟨{m₁, m₂}, ?_, ?_⟩, fun M hM =>
    card_le_of_isLocalMaxOn_restrictedLogLik twoPeakVar_pos (by simp) twoPeakEst hM⟩
  · rw [Finset.card_pair (by linarith [h₁.2, h₂.1])]
    simp
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨by linarith [h₁.1], l₁⟩
    · exact ⟨by linarith [h₂.1], l₂⟩

/-! ### Instances -/

/-- **Two studies with numbers**: for `v = (1, 1)` and `y = (0, 4)` a point `t ≥ 0` is a local
maximizer of the restricted log likelihood relative to `[0, ∞)` if and only if `t = 7`, and then
it is the global maximizer on `[0, ∞)`. -/
theorem isLocalMaxOn_restrictedLogLik_example_two_iff {t : ℝ} (ht : 0 ≤ t) :
    IsLocalMaxOn (restrictedLogLik (![1, 1] : Fin 2 → ℝ) ![0, 4]) (Ici 0) t ↔ t = 7 := by
  have hv : ∀ i, 0 < (![1, 1] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> norm_num
  have hval : max 0 (((![0, 4] : Fin 2 → ℝ) 0 - (![0, 4] : Fin 2 → ℝ) 1) ^ 2 / 2 -
      ((![1, 1] : Fin 2 → ℝ) 0 + (![1, 1] : Fin 2 → ℝ) 1) / 2) = 7 := by
    norm_num
  constructor
  · intro h
    rw [(isMaxOn_of_isLocalMaxOn_restrictedLogLik_fin_two hv ![0, 4] ht h).2, hval]
  · intro h
    have := (isMaxOn_restrictedLogLik_fin_two_iff hv ![0, 4] ht).2 (by rw [hval, h])
    exact this.isLocalMaxOn

/-- **Three studies with numbers**: for `v = (1/10, 1/10, 10)` and `y = (0, 1/2, 10)` every
finite set of local maximizers of `ℓ_R` on `[0, ∞)` has at most two elements, while every finite
set of critical points in `[0, ∞)` has at most three. -/
theorem twoPeak_card_isLocalMaxOn_le :
    (∀ M : Finset ℝ, (∀ t ∈ M, 0 ≤ t ∧
        IsLocalMaxOn (restrictedLogLik twoPeakVar twoPeakEst) (Ici 0) t) → M.card ≤ 2) ∧
      ∀ Z : Finset ℝ, (∀ t ∈ Z, 0 ≤ t ∧ restrictedScore twoPeakVar twoPeakEst t = 0) →
        Z.card ≤ 3 :=
  ⟨fun _ hM => card_le_of_isLocalMaxOn_restrictedLogLik twoPeakVar_pos (by simp) twoPeakEst hM,
    fun _ hZ => card_le_of_restrictedScore_eq_zero twoPeakVar_pos (by simp) twoPeakEst hZ⟩

end MetaAnalysis

end CausalInference
