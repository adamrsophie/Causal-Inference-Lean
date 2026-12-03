/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.VarianceComponentExistence

/-!
# Variance components: the extended domain, a nonidentified model, and unimodality

* **The extended domain.** Allowing negative between study variances `t > -min vᵢ`, the log
  likelihood `ℓ(β, t)` of `mlLogLik` is unbounded above when the smallest within study variance
  is attained by one study only (`not_bddAbove_mlLogLik`): at `β = y_{i₀}` the term
  `-½ log(v_{i₀} + t)` tends to `+∞` while the others stay bounded. The strict minimum cannot be
  dropped: for `v = (1, 1)` and `y = (0, 1)` the log likelihood is bounded by `log 4 - 1` on the
  whole extended domain (`mlLogLik_tie_le`).
* **A model with cluster specific means.** In the one way model `y_ij = μ_i + b_i + ε_ij` with
  `n_i` observations in cluster `i`, within cluster sums of squares `W_i`, cluster means `ȳ_i`,
  error variance `σ²` and the variance ratio `d`, the log likelihood is
  `-½ ∑ [log(1 + d n_i) + (W_i + n_i (ȳ_i - μ_i)² / (1 + d n_i)) / σ²]` up to terms free of
  `(μ, d)` (`oneWayLogLik`). Every `d > 0` is strictly worse than `(ȳ, 0)`
  (`oneWayLogLik_lt`), so every maximizer has `d = 0` (`eq_zero_of_isMaxOn_oneWayLogLik`): the
  cluster means absorb the random effects.
* **Unimodality on the line.** If the derivative `f'` of `f` is continuous and `f'' > 0` at every
  zero of `f'`, then `f'` has at most one zero (`subsingleton_deriv_eq_zero`); if moreover `f`
  tends to `+∞` at `±∞`, then `f` has a unique global minimizer and it is the only critical point
  (`existsUnique_isMinOn_of_deriv2_pos`).

## Main definitions

* `oneWayLogLik`.

## Main results

* `not_bddAbove_mlLogLik`, `mlLogLik_tie_le`.
* `oneWayLogLik_lt`, `eq_zero_of_isMaxOn_oneWayLogLik`.
* `exists_pos_of_hasDerivAt_right`, `exists_neg_of_hasDerivAt_left`,
  `subsingleton_deriv_eq_zero`, `existsUnique_isMinOn_of_deriv2_pos`.

## References

* E. Demidenko, *Mixed Models: Theory and Applications*, Wiley (2004).
-/

@[expose] public section

namespace CausalInference

namespace MetaAnalysis

open Filter Topology Set

/-! ### The extended domain -/

section Extended

variable {ι : Type*} [Fintype ι]

/-- **Unboundedness on the extended domain**: if the smallest within study variance `v_{i₀}` is
attained only by the study `i₀`, then `t ↦ ℓ(y_{i₀}, t)` is unbounded above on
`(-v_{i₀}, ∞)`. -/
theorem not_bddAbove_mlLogLik {v : ι → ℝ} {i₀ : ι} (hmin : ∀ i, i ≠ i₀ → v i₀ < v i)
    (y : ι → ℝ) : ¬ BddAbove ((fun t => mlLogLik v y (y i₀) t) '' Ioi (-v i₀)) := by
  classical
  rintro ⟨M, hM⟩
  set C := ∑ i ∈ Finset.univ.erase i₀, (v i - v i₀ + (y i - y i₀) ^ 2 / (v i - v i₀)) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i hi => by
    have := hmin i (Finset.ne_of_mem_erase hi)
    have : 0 < v i - v i₀ := by linarith
    positivity
  set ε := Real.exp (-(2 * |M| + C + 2)) with hε
  have hεpos : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg M])
  have hmem : ε - v i₀ ∈ Ioi (-v i₀) := by simp only [mem_Ioi]; linarith
  have hle := hM ⟨ε - v i₀, hmem, rfl⟩
  have hrest : ∑ i ∈ Finset.univ.erase i₀,
      (Real.log (v i + (ε - v i₀)) + (y i - y i₀) ^ 2 / (v i + (ε - v i₀))) ≤ C := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hδ : 0 < v i - v i₀ := by linarith [hmin i (Finset.ne_of_mem_erase hi)]
    have hpos : 0 < v i + (ε - v i₀) := by linarith
    have h1 : Real.log (v i + (ε - v i₀)) ≤ v i - v i₀ := by
      have := Real.log_le_sub_one_of_pos hpos
      linarith
    have h2 : (y i - y i₀) ^ 2 / (v i + (ε - v i₀)) ≤ (y i - y i₀) ^ 2 / (v i - v i₀) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hδ (by linarith)
    linarith
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i => Real.log (v i + (ε - v i₀)) + (y i - y i₀) ^ 2 / (v i + (ε - v i₀)))
    (Finset.mem_univ i₀)
  have hval : mlLogLik v y (y i₀) (ε - v i₀) ≥ -(1 / 2) * Real.log ε - 1 / 2 * C := by
    simp only [mlLogLik]
    rw [← hsplit]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero, add_sub_cancel]
    linarith
  have hlog : Real.log ε = -(2 * |M| + C + 2) := Real.log_exp _
  simp only at hle
  rw [hlog] at hval
  linarith [le_abs_self M]

/-- **A tie in the smallest variance**: for `v = (1, 1)` and `y = (0, 1)` the log likelihood is
bounded by `log 4 - 1` on the extended domain `t > -1`. -/
theorem mlLogLik_tie_le (β : ℝ) {t : ℝ} (ht : -1 < t) :
    mlLogLik ![1, 1] ![0, 1] β t ≤ Real.log 4 - 1 := by
  have hu : 0 < 1 + t := by linarith
  have hsq : 1 / 2 ≤ (0 - β) ^ 2 + (1 - β) ^ 2 := by nlinarith [sq_nonneg (2 * β - 1)]
  have hlog := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 4 * (1 + t))
  rw [Real.log_mul (by norm_num) hu.ne'] at hlog
  have hval : mlLogLik ![1, 1] ![0, 1] β t =
      -Real.log (1 + t) - ((0 - β) ^ 2 + (1 - β) ^ 2) / (2 * (1 + t)) := by
    simp only [mlLogLik, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp
    ring
  have hfrac : 1 / (4 * (1 + t)) ≤ ((0 - β) ^ 2 + (1 - β) ^ 2) / (2 * (1 + t)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [hval]
  have : (4 * (1 + t))⁻¹ = 1 / (4 * (1 + t)) := by rw [one_div]
  linarith

end Extended

/-! ### A model with cluster specific means -/

section OneWay

variable {κ : Type*} [Fintype κ]

/-- The **log likelihood of the one way model with cluster specific means**, as a function of the
means `μ` and the variance ratio `d`, for cluster sizes `n`, within cluster sums of squares `W`,
cluster means `ȳ` and error variance `σ²`. -/
noncomputable def oneWayLogLik (n W ybar : κ → ℝ) (σ2 : ℝ) (μ : κ → ℝ) (d : ℝ) : ℝ :=
  -(1 / 2) * ∑ i, (Real.log (1 + d * n i) + (W i + n i * (ybar i - μ i) ^ 2 / (1 + d * n i)) / σ2)

/-- **Every positive variance ratio is strictly worse than `(ȳ, 0)`.** -/
theorem oneWayLogLik_lt [Nonempty κ] {n : κ → ℝ} (hn : ∀ i, 0 < n i) (W ybar : κ → ℝ) {σ2 : ℝ}
    (hσ : 0 < σ2) (μ : κ → ℝ) {d : ℝ} (hd : 0 < d) :
    oneWayLogLik n W ybar σ2 μ d < oneWayLogLik n W ybar σ2 ybar 0 := by
  unfold oneWayLogLik
  have hterm : ∀ i,
      Real.log (1 + 0 * n i) + (W i + n i * (ybar i - ybar i) ^ 2 / (1 + 0 * n i)) / σ2 <
        Real.log (1 + d * n i) + (W i + n i * (ybar i - μ i) ^ 2 / (1 + d * n i)) / σ2 := by
    intro i
    have hdn : 0 < d * n i := mul_pos hd (hn i)
    have hlog : 0 < Real.log (1 + d * n i) := Real.log_pos (by linarith)
    have hq : 0 ≤ n i * (ybar i - μ i) ^ 2 / (1 + d * n i) := by
      have := hn i
      have : 0 < 1 + d * n i := by linarith
      positivity
    have : W i / σ2 ≤ (W i + n i * (ybar i - μ i) ^ 2 / (1 + d * n i)) / σ2 :=
      div_le_div_of_nonneg_right (by linarith) hσ.le
    simp only [zero_mul, add_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, div_one, Real.log_one, zero_add]
    linarith
  have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hterm i
  linarith

/-- **The maximizers have `d = 0`**: in the one way model with cluster specific means, every
maximizer of the log likelihood over the means and `d ≥ 0` has `d = 0`. -/
theorem eq_zero_of_isMaxOn_oneWayLogLik [Nonempty κ] {n : κ → ℝ} (hn : ∀ i, 0 < n i)
    (W ybar : κ → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) {μ : κ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hmax : IsMaxOn (fun p : (κ → ℝ) × ℝ => oneWayLogLik n W ybar σ2 p.1 p.2) (univ ×ˢ Ici 0)
      (μ, d)) : d = 0 := by
  refine ((lt_or_eq_of_le hd).resolve_left fun hpos => ?_).symm
  have h1 := oneWayLogLik_lt hn W ybar hσ μ hpos
  have h2 := isMaxOn_iff.1 hmax (ybar, 0) ⟨mem_univ _, le_rfl⟩
  simp only at h2
  linarith

end OneWay

/-! ### Unimodality on the line -/

section Unimodal

/-- A function with `g a = 0` and `g'(a) > 0` is positive somewhere in `(a, b)`. -/
theorem exists_pos_of_hasDerivAt_right {g : ℝ → ℝ} {d a b : ℝ} (hd : HasDerivAt g d a)
    (hpos : 0 < d) (hab : a < b) (hga : g a = 0) : ∃ x ∈ Ioo a b, 0 < g x := by
  have hs := hd.tendsto_slope_zero_right
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (g (a + t) - g a) := hs.eventually (lt_mem_nhds hpos)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < b - a := nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  have ht3' : 0 < t := ht3
  rw [smul_eq_mul, hga, sub_zero] at ht1
  refine ⟨a + t, ⟨by linarith, by linarith⟩, ?_⟩
  exact (mul_pos_iff_of_pos_left (inv_pos.2 ht3')).1 ht1

/-- A function with `g b = 0` and `g'(b) > 0` is negative somewhere in `(a, b)`. -/
theorem exists_neg_of_hasDerivAt_left {g : ℝ → ℝ} {d a b : ℝ} (hd : HasDerivAt g d b)
    (hpos : 0 < d) (hab : a < b) (hgb : g b = 0) : ∃ x ∈ Ioo a b, g x < 0 := by
  have hs := hd.tendsto_slope_zero_left
  have h1 : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < t⁻¹ • (g (b + t) - g b) := hs.eventually (lt_mem_nhds hpos)
  have h2 : ∀ᶠ t in 𝓝[<] (0 : ℝ), a - b < t := nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
  obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  have ht3' : t < 0 := ht3
  rw [smul_eq_mul, hgb, sub_zero] at ht1
  refine ⟨b + t, ⟨by linarith, by linarith⟩, ?_⟩
  by_contra hge
  push Not at hge
  have : t⁻¹ * g (b + t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 ht3'.le) hge
  linarith

/-- **At most one critical point**: if `f'` is continuous and at every zero `x` of `f'` the
derivative `f''(x)` of `f'` exists and is positive, then `f'` has at most one zero. -/
theorem subsingleton_deriv_eq_zero {f' f'' : ℝ → ℝ} (hc : Continuous f')
    (h2 : ∀ x, f' x = 0 → HasDerivAt f' (f'' x) x ∧ 0 < f'' x) :
    {x | f' x = 0}.Subsingleton := by
  suffices hpair : ∀ a b, a < b → f' a = 0 → f' b = 0 → False by
    intro a ha b hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hpair a b h ha hb
    · exact hpair b a h hb ha
  intro a b hab ha hb
  obtain ⟨a', ha', hpa'⟩ := exists_pos_of_hasDerivAt_right (h2 a ha).1 (h2 a ha).2 hab ha
  obtain ⟨b', hb', hnb'⟩ := exists_neg_of_hasDerivAt_left (h2 b hb).1 (h2 b hb).2 ha'.2 hb
  have hab' : a' < b' := hb'.1
  set S := {x | x ∈ Icc a' b' ∧ f' x = 0} with hS
  have hSne : S.Nonempty := by
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc' hab'.le hc.continuousOn
      (show (0 : ℝ) ∈ Icc (f' b') (f' a') from ⟨hnb'.le, hpa'.le⟩)
    exact ⟨c, hc1, hc2⟩
  have hSclosed : IsClosed S := isClosed_Icc.inter (isClosed_eq hc continuous_const)
  have hSbdd : BddBelow S := ⟨a', fun x hx => hx.1.1⟩
  set c := sInf S
  have hcS : c ∈ S := hSclosed.csInf_mem hSne hSbdd
  have hac : a' < c := by
    refine lt_of_le_of_ne hcS.1.1 fun h => ?_
    rw [← h] at hcS
    linarith [hcS.2]
  have hposc : ∀ x ∈ Ico a' c, 0 < f' x := by
    intro x hx
    by_contra hle
    push Not at hle
    obtain ⟨z, hz1, hz2⟩ := intermediate_value_Icc' hx.1 hc.continuousOn
      (show (0 : ℝ) ∈ Icc (f' x) (f' a') from ⟨hle, hpa'.le⟩)
    have hzS : z ∈ S := ⟨⟨hz1.1, hz1.2.trans (hx.2.le.trans hcS.1.2)⟩, hz2⟩
    have := csInf_le hSbdd hzS
    linarith [hz1.2, hx.2]
  obtain ⟨x, hx, hxneg⟩ := exists_neg_of_hasDerivAt_left (h2 c hcS.2).1 (h2 c hcS.2).2 hac hcS.2
  linarith [hposc x ⟨hx.1.le, hx.2⟩]

/-- **A coercive function with positive curvature at its critical points** has a unique global
minimizer, and every critical point is that minimizer. -/
theorem existsUnique_isMinOn_of_deriv2_pos {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hc : Continuous f') (h2 : ∀ x, f' x = 0 → HasDerivAt f' (f'' x) x ∧ 0 < f'' x)
    (hcoer : Tendsto f (cocompact ℝ) atTop) :
    (∃! x, ∀ y, f x ≤ f y) ∧ ∀ x, f' x = 0 → ∀ y, f x ≤ f y := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  obtain ⟨m, hm⟩ := hfc.exists_forall_le hcoer
  have hcrit : ∀ x, (∀ y, f x ≤ f y) → f' x = 0 := fun x hx =>
    IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall hx) (hf x)
  have hsub := subsingleton_deriv_eq_zero hc h2
  refine ⟨⟨m, hm, fun x hx => hsub (hcrit x hx) (hcrit m hm)⟩, fun x hx => ?_⟩
  rw [hsub hx (hcrit m hm)]
  exact hm

end Unimodal

end MetaAnalysis

end CausalInference
