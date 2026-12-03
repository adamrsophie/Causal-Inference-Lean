/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.VarianceComponentExistenceExtended

/-!
# Maximum likelihood for variance components: instances

Numerical instances of `MetaAnalysis.VarianceComponentExistence` and
`MetaAnalysis.VarianceComponentExistenceExtended`.

## Main results

* `isMaxOn_mlLogLik_const_example`: equal estimates `y = (2, 2)` with variances `(1, 2)`: the
  maximum is at `(2, 0)`.
* `exists_pos_isMaxOn_mlLogLik_example`: `y = (0, 4)` with unit variances satisfies the
  positivity criterion (`8 > 2`), so a maximizer exists and has `t > 0`.
* `isMaxOn_mlLogLik_const_iff_example`: equal variances `1`; for `y = (0, 4)` the maximizer is
  `(2, 3)`; for `y = (0, 1)` the unclipped value `S / k - c = -3/4` is negative and the maximizer
  is `(1/2, 0)`.
* `not_bddAbove_mlLogLik_example`: variances `(1, 2)` on the extended domain.
* `oneWayLogLik_example`: two clusters of sizes `2` and `3`.
* `existsUnique_isMinOn_of_deriv2_pos_example`: `f(x) = x²`.
* `eq_zero_of_isMaxOn_oneWayLogLik_example`, `subsingleton_deriv_eq_zero_example`.

## References

* E. Demidenko, *Mixed Models: Theory and Applications*, Wiley (2004).
-/

@[expose] public section

namespace CausalInference

namespace MetaAnalysis

open Filter Topology Set PopulationAdjustment

/-- **Equal estimates**: `(2, 0)` is a maximizer for `y = (2, 2)` and `v = (1, 2)`, with the
maximum `-½ (log 1 + log 2) = -½ log 2`. -/
theorem isMaxOn_mlLogLik_const_example :
    IsMaxOn (fun p : ℝ × ℝ => mlLogLik ![1, 2] (fun _ : Fin 2 => 2) p.1 p.2) (univ ×ˢ Ici 0)
      (2, 0) ∧ mlLogLik ![1, 2] (fun _ : Fin 2 => 2) 2 0 = -(1 / 2) * Real.log 2 :=
  ⟨isMaxOn_mlLogLik_const (fun i => by fin_cases i <;> norm_num) 2,
    by simp [mlLogLik, Fin.sum_univ_two]⟩

/-- **The positivity criterion**: for `y = (0, 4)` and unit variances the pooled estimate is
`2`, `∑ (yᵢ - 2)² = 8 > 2 = ∑ 1`, and a maximizer with `t > 0` exists. -/
theorem exists_pos_isMaxOn_mlLogLik_example :
    ivwEstimate (fun _ : Fin 2 => (1 : ℝ)) ![0, 4] = 2 ∧
      ∃ β t, 0 < t ∧ IsMaxOn (fun p : ℝ × ℝ => mlLogLik (fun _ : Fin 2 => 1) ![0, 4] p.1 p.2)
        (univ ×ˢ Ici 0) (β, t) := by
  have hv : ∀ i : Fin 2, (0 : ℝ) < (fun _ => 1) i := fun _ => one_pos
  have hb : ivwEstimate (fun _ : Fin 2 => (1 : ℝ)) ![0, 4] = 2 := by
    simp [ivwEstimate, weightedMean, ivWeight, Fin.sum_univ_two]
    norm_num
  obtain ⟨β, t, ht, hmax⟩ := exists_isMaxOn_mlLogLik hv ![0, 4]
  refine ⟨hb, β, t, pos_of_isMaxOn_mlLogLik hv ?_ ht hmax, hmax⟩
  rw [hb]
  simp [Fin.sum_univ_two]
  norm_num

/-- **Equal variances**: with `c = 1`, `y = (0, 4)` gives `S = 8`, `S / 2 - 1 = 3` and the
maximizer `(2, 3)`; `y = (0, 1)` gives `S = 1/2`, the negative value `S / 2 - 1 = -3/4` and the
maximizer `(1/2, 0)`. -/
theorem isMaxOn_mlLogLik_const_iff_example :
    IsMaxOn (fun p : ℝ × ℝ => mlLogLik (fun _ : Fin 2 => 1) ![0, 4] p.1 p.2) (univ ×ˢ Ici 0)
        (2, 3) ∧
      regSxx (![0, 1] : Fin 2 → ℝ) / 2 - 1 = -3 / 4 ∧
      IsMaxOn (fun p : ℝ × ℝ => mlLogLik (fun _ : Fin 2 => 1) ![0, 1] p.1 p.2) (univ ×ˢ Ici 0)
        (1 / 2, 0) := by
  have hm4 : regMean (![0, 4] : Fin 2 → ℝ) = 2 := by
    simp [regMean, Fin.sum_univ_two]; norm_num
  have hS4 : regSxx (![0, 4] : Fin 2 → ℝ) = 8 := by
    simp [regSxx, hm4, Fin.sum_univ_two]; norm_num
  have hm1 : regMean (![0, 1] : Fin 2 → ℝ) = 1 / 2 := by
    simp [regMean, Fin.sum_univ_two]
  have hS1 : regSxx (![0, 1] : Fin 2 → ℝ) = 1 / 2 := by
    simp [regSxx, hm1, Fin.sum_univ_two]; norm_num
  refine ⟨(isMaxOn_mlLogLik_const_iff one_pos _ (by norm_num)).2 ⟨hm4.symm, ?_⟩,
    by rw [hS1]; norm_num, (isMaxOn_mlLogLik_const_iff one_pos _ le_rfl).2 ⟨hm1.symm, ?_⟩⟩
  · rw [hS4]; norm_num
  · rw [hS1]; norm_num

/-- **The extended domain**: variances `(1, 2)`, the smallest attained once, so the log
likelihood at `β = y₀ = 0` is unbounded above on `t > -1`; at `t = 0` its value is
`-½ (log 2 + 1/2)`. -/
theorem not_bddAbove_mlLogLik_example :
    ¬ BddAbove ((fun t => mlLogLik ![1, 2] ![0, 1] ((![0, 1] : Fin 2 → ℝ) 0) t) ''
      Ioi (-(![1, 2] : Fin 2 → ℝ) 0)) ∧
      mlLogLik ![1, 2] ![0, 1] 0 0 = -(1 / 2) * (Real.log 2 + 1 / 2) :=
  ⟨not_bddAbove_mlLogLik (i₀ := 0) (fun i hi => by fin_cases i <;> simp_all) _,
    by simp [mlLogLik, Fin.sum_univ_two]⟩

/-- **Two clusters** of sizes `2` and `3`: `d = 1` is strictly worse than `(ȳ, 0)`, and
`(ȳ, 0)` is a maximizer. -/
theorem oneWayLogLik_example (μ : Fin 2 → ℝ) :
    oneWayLogLik ![2, 3] ![1, 1] ![0, 1] 1 μ 1 < oneWayLogLik ![2, 3] ![1, 1] ![0, 1] 1 ![0, 1] 0 ∧
      IsMaxOn (fun p : (Fin 2 → ℝ) × ℝ => oneWayLogLik ![2, 3] ![1, 1] ![0, 1] 1 p.1 p.2)
        (univ ×ˢ Ici 0) (![0, 1], 0) := by
  have hn : ∀ i, (0 : ℝ) < (![2, 3] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> norm_num
  refine ⟨oneWayLogLik_lt hn _ _ one_pos μ one_pos, fun p hp => ?_⟩
  have hp2 : 0 ≤ p.2 := hp.2
  change oneWayLogLik _ _ _ 1 p.1 p.2 ≤ oneWayLogLik _ _ _ 1 ![0, 1] 0
  rcases hp2.lt_or_eq with h | h
  · exact (oneWayLogLik_lt hn _ _ one_pos p.1 h).le
  · rw [← h]
    simp only [oneWayLogLik, Fin.sum_univ_two, zero_mul, add_zero, div_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self]
    nlinarith [sq_nonneg (0 - p.1 0), sq_nonneg (1 - p.1 1)]

/-- **Unimodality**: `f(x) = x²` with `f' = 2x` and `f'' = 2` has the unique minimizer `0`. -/
theorem existsUnique_isMinOn_of_deriv2_pos_example :
    (∃! x : ℝ, ∀ y, x ^ 2 ≤ y ^ 2) ∧ (∀ x : ℝ, 2 * x = 0 → ∀ y, x ^ 2 ≤ y ^ 2) ∧
      {x : ℝ | ∀ y, x ^ 2 ≤ y ^ 2} = {0} := by
  have hset : {x : ℝ | ∀ y, x ^ 2 ≤ y ^ 2} = {0} := Set.ext fun x =>
    ⟨fun h => (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by simpa using h 0) (sq_nonneg x)),
      fun h y => by rw [Set.mem_singleton_iff.1 h, zero_pow two_ne_zero]; exact sq_nonneg y⟩
  have hf : ∀ x : ℝ, HasDerivAt (fun x => x ^ 2) (2 * x) x := fun x => by
    simpa using hasDerivAt_pow 2 x
  have h2 : ∀ x : ℝ, 2 * x = 0 → HasDerivAt (fun x => 2 * x) 2 x ∧ (0 : ℝ) < 2 := fun x _ =>
    ⟨by simpa using (hasDerivAt_id x).const_mul 2, two_pos⟩
  have hcoer : Tendsto (fun x : ℝ => x ^ 2) (cocompact ℝ) atTop := by
    have h := tendsto_norm_cocompact_atTop (E := ℝ)
    have : (fun x : ℝ => x ^ 2) = (fun r => r ^ 2) ∘ fun x : ℝ => ‖x‖ := by
      funext x; simp [Real.norm_eq_abs, sq_abs]
    rw [this]
    exact (tendsto_pow_atTop two_ne_zero).comp h
  exact ⟨(existsUnique_isMinOn_of_deriv2_pos hf (continuous_const.mul continuous_id) h2
    hcoer).1, (existsUnique_isMinOn_of_deriv2_pos hf (continuous_const.mul continuous_id) h2
    hcoer).2, hset⟩

/-- **The maximizers have `d = 0`**: for the two clusters of `oneWayLogLik_example`, every
maximizer over the means and `d ≥ 0` has `d = 0`. -/
theorem eq_zero_of_isMaxOn_oneWayLogLik_example {μ : Fin 2 → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hmax : IsMaxOn (fun p : (Fin 2 → ℝ) × ℝ => oneWayLogLik ![2, 3] ![1, 1] ![0, 1] 1 p.1 p.2)
      (univ ×ˢ Ici 0) (μ, d)) : d = 0 :=
  eq_zero_of_isMaxOn_oneWayLogLik (fun i => by fin_cases i <;> norm_num) _ _ one_pos hd hmax

/-- **One critical point**: `f'(x) = x³ + x` is continuous and has derivative `3x² + 1 > 0`, so
it vanishes only at `0`. -/
theorem subsingleton_deriv_eq_zero_example : {x : ℝ | x ^ 3 + x = 0} = {0} := by
  have hsub : {x : ℝ | x ^ 3 + x = 0}.Subsingleton :=
    subsingleton_deriv_eq_zero (f'' := fun x => 3 * x ^ 2 + 1) (by fun_prop) fun x _ =>
      ⟨by simpa using (hasDerivAt_pow 3 x).fun_add (hasDerivAt_id' x), by positivity⟩
  exact hsub.eq_singleton_of_mem (by norm_num)

end MetaAnalysis

end CausalInference
