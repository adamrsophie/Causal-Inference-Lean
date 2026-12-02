/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.RestrictedLikelihoodUniqueScore
public import Mathlib.Algebra.Polynomial.Roots

/-!
# The number of critical points of the restricted likelihood

The restricted score `ℓ_R'(t)` of the between study variance is a rational function of `t`.
Clearing denominators gives a polynomial (`scoreNumerator`)

`P(X) = ∑ᵢ (∑_{j ≠ i} (yᵢ - yⱼ) Π_{ij}(X))² - (∑ₘ Π_m(X)) (∑_{j ≠ l} Π_{jl}(X))`,

with `Π_I(X) = ∏_{k ∉ I} (X + vₖ)` (`shiftProd`), such that for every `t` with all `vᵢ + t > 0`
(`eval_scoreNumerator`)

`P(t) = (∏ₖ (vₖ + t))² (∑ₖ wₖ)² · 2 ℓ_R'(t)`,  `wₖ = 1 / (vₖ + t)`.

Proof: `∏_{k ≠ i, j} (vₖ + t) = (∏ₖ (vₖ + t)) wᵢ wⱼ`, `∑_{j ≠ i} wⱼ (yᵢ - yⱼ) = (∑ wₖ)(yᵢ - θ̂)` and
`∑_{l ≠ j} wₗ = ∑ wₖ - wⱼ`.

* **Degree** (`natDegree_scoreNumerator_le`): `deg P ≤ 2k - 3` for `k ≥ 2` studies.
* **`P ≠ 0`** (`scoreNumerator_ne_zero`): the restricted score is negative at some `T > 0`
  (`exists_restrictedScore_neg`, from `restrictedScore_neg_of_spread` applied to `vᵢ + T`).
* **At most `2k - 3` critical points** (`card_le_of_restrictedScore_eq_zero`): for positive
  variances and any estimates, the restricted score has at most `2k - 3` zeros in `[0, ∞)`; in
  particular `ℓ_R` has at most `2k - 3` local maximizers in `(0, ∞)`
  (`card_le_of_isLocalMax_restrictedLogLik`).
* **Attained for three studies** (`exists_card_eq_restrictedScore_eq_zero_twoPeak`): for
  `v = (1/10, 1/10, 10)` and `y = (0, 1/2, 10)` the restricted score has `3 = 2 · 3 - 3` zeros in
  `(0, ∞)` (two local maximizers and one local minimizer, `restrictedLogLik_twoPeak`). So for
  three studies the largest number of zeros of the restricted score in `(0, ∞)` over all data
  with positive variances is exactly `3`.

## Main definitions

* `shiftProd`, `scoreNumerator`.

## Main results

* `natDegree_scoreNumerator_le`, `eval_scoreNumerator`, `exists_restrictedScore_neg`,
  `scoreNumerator_ne_zero`, `card_le_of_restrictedScore_eq_zero`,
  `card_le_of_isLocalMax_restrictedLogLik`, `exists_card_eq_restrictedScore_eq_zero_twoPeak`.

## References

* H. D. Patterson and R. Thompson, *Recovery of inter-block information when block sizes are
  unequal*, Biometrika 58 (1971).
-/

@[expose] public section

namespace CausalInference

namespace MetaAnalysis

open Polynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `∏_{k ∈ I} (X + vₖ)`. -/
noncomputable def shiftProd (v : ι → ℝ) (I : Finset ι) : ℝ[X] := ∏ k ∈ I, (X + C (v k))

/-- **The cleared restricted score**: the polynomial
`∑ᵢ (∑_{j ≠ i} (yᵢ - yⱼ) Π_{ij})² - (∑ₘ Π_m) (∑_{j ≠ l} Π_{jl})`, with `Π_I` the product of
`X + vₖ` over `k ∉ I`. At `t` with all `vᵢ + t > 0` it equals
`(∏ (vₖ + t))² (∑ wₖ)² · 2 ℓ_R'(t)` (`eval_scoreNumerator`). -/
noncomputable def scoreNumerator (v y : ι → ℝ) : ℝ[X] :=
  ∑ i, (∑ j ∈ univ.erase i, C (y i - y j) * shiftProd v ((univ.erase i).erase j)) ^ 2 -
    (∑ m, shiftProd v (univ.erase m)) *
      ∑ j, ∑ l ∈ univ.erase j, shiftProd v ((univ.erase j).erase l)

omit [Fintype ι] [DecidableEq ι] in
/-- `∏_{k ∈ I} (X + vₖ)` has degree at most `|I|`. -/
theorem natDegree_shiftProd_le (v : ι → ℝ) (I : Finset ι) :
    (shiftProd v I).natDegree ≤ I.card := by
  refine (natDegree_prod_le _ _).trans ?_
  simp

/-- **Degree of the cleared score**: for `k ≥ 2` studies its degree is at most `2k - 3`. -/
theorem natDegree_scoreNumerator_le (v y : ι → ℝ) (hk : 2 ≤ Fintype.card ι) :
    (scoreNumerator v y).natDegree ≤ 2 * Fintype.card ι - 3 := by
  set k := Fintype.card ι
  have h2 : ∀ i : ι, ∀ j ∈ univ.erase i, ((univ.erase i).erase j).card = k - 2 := by
    intro i j hj
    rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ i), card_univ]
    omega
  have h1 : ∀ m : ι, (univ.erase m).card = k - 1 := by
    intro m; rw [card_erase_of_mem (mem_univ m), card_univ]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_pow_le.trans ?_
    have : (∑ j ∈ univ.erase i, C (y i - y j) * shiftProd v ((univ.erase i).erase j)).natDegree
        ≤ k - 2 := natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (natDegree_C_mul_le _ _).trans ((natDegree_shiftProd_le v _).trans (h2 i j hj).le)
    calc 2 * _ ≤ 2 * (k - 2) := Nat.mul_le_mul_left 2 this
      _ ≤ 2 * k - 3 := by omega
  · refine natDegree_mul_le.trans ?_
    have hA : (∑ m, shiftProd v (univ.erase m)).natDegree ≤ k - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun m _ =>
        (natDegree_shiftProd_le v _).trans (h1 m).le
    have hB : (∑ j, ∑ l ∈ univ.erase j, shiftProd v ((univ.erase j).erase l)).natDegree ≤
        k - 2 := natDegree_sum_le_of_forall_le _ _ fun j _ =>
      natDegree_sum_le_of_forall_le _ _ fun l hl =>
        (natDegree_shiftProd_le v _).trans (h2 j l hl).le
    calc _ ≤ (k - 1) + (k - 2) := Nat.add_le_add hA hB
      _ = 2 * k - 3 := by omega

omit [Fintype ι] [DecidableEq ι] in
/-- `∏_{k ∈ I} (X + vₖ)` at `t` is `∏_{k ∈ I} (vₖ + t)`. -/
theorem eval_shiftProd (v : ι → ℝ) (I : Finset ι) (t : ℝ) :
    (shiftProd v I).eval t = ∏ k ∈ I, (v k + t) := by
  simp [shiftProd, eval_prod, add_comm]

/-- **The cleared score at a point**: wherever all `vᵢ + t > 0`,
`P(t) = (∏ₖ (vₖ + t))² (∑ₖ wₖ)² · 2 ℓ_R'(t)`, `wₖ = 1 / (vₖ + t)`. -/
theorem eval_scoreNumerator [Nonempty ι] {v : ι → ℝ} (y : ι → ℝ) {t : ℝ} (ht : ∀ i, 0 < v i + t) :
    (scoreNumerator v y).eval t = (∏ k, (v k + t)) ^ 2 *
      ((∑ k, ivWeight (fun i => v i + t) k) ^ 2 * (2 * restrictedScore v y t)) := by
  set a : ι → ℝ := fun k => v k + t with ha_def
  set w : ι → ℝ := fun k => ivWeight (fun i => v i + t) k with hw_def
  set P := ∏ k, a k with hP
  have hne : ∀ k, a k ≠ 0 := fun k => (ht k).ne'
  have hw : ∀ k, a k * w k = 1 := fun k => by
    simp only [a, w, ivWeight]; field_simp [hne k]; exact div_self (hne k)
  have h1 : ∀ m, ∏ k ∈ univ.erase m, a k = P * w m := by
    intro m
    have := prod_erase_mul univ a (mem_univ m)
    calc ∏ k ∈ univ.erase m, a k = (∏ k ∈ univ.erase m, a k) * (a m * w m) := by
          rw [hw, mul_one]
      _ = P * w m := by rw [hP, ← this]; ring
  have h2 : ∀ i, ∀ j ∈ univ.erase i, ∏ k ∈ (univ.erase i).erase j, a k = P * w i * w j := by
    intro i j hj
    have := prod_erase_mul (univ.erase i) a hj
    calc ∏ k ∈ (univ.erase i).erase j, a k =
          (∏ k ∈ (univ.erase i).erase j, a k) * (a j * w j) := by rw [hw, mul_one]
      _ = (∏ k ∈ univ.erase i, a k) * w j := by rw [← this]; ring
      _ = P * w i * w j := by rw [h1]
  have hA : ∀ i, ∑ j ∈ univ.erase i, (y i - y j) * ∏ k ∈ (univ.erase i).erase j, a k =
      P * w i * ∑ j, w j * (y i - y j) := by
    intro i
    calc ∑ j ∈ univ.erase i, (y i - y j) * ∏ k ∈ (univ.erase i).erase j, a k
        = ∑ j ∈ univ.erase i, P * w i * (w j * (y i - y j)) :=
          Finset.sum_congr rfl fun j hj => by rw [h2 i j hj]; ring
      _ = ∑ j, P * w i * (w j * (y i - y j)) - P * w i * (w i * (y i - y i)) :=
          sum_erase_eq_sub (mem_univ i)
      _ = P * w i * ∑ j, w j * (y i - y j) := by rw [Finset.mul_sum]; ring
  have hB : ∀ j, ∑ l ∈ univ.erase j, ∏ k ∈ (univ.erase j).erase l, a k =
      P * w j * (∑ l, w l - w j) := by
    intro j
    rw [Finset.sum_congr rfl fun l hl => h2 j l hl, sum_erase_eq_sub (mem_univ j),
      ← Finset.mul_sum, mul_sub]
  have hev : ∀ I, (shiftProd v I).eval t = ∏ k ∈ I, a k := fun I => eval_shiftProd v I t
  simp only [scoreNumerator, eval_sub, eval_mul, eval_finsetSum, eval_pow, eval_C, hev]
  simp only [hA, hB, h1]
  rw [restrictedScore_eq_residualSqSum]
  have hW : (∑ k, w k) ≠ 0 := (sum_ivWeight_pos ht).ne'
  have hD : ∀ i, ∑ j, w j * (y i - y j) =
      (∑ k, w k) * (y i - ivwEstimate (fun i => v i + t) y) := by
    intro i
    have hwx : ∀ x, ivWeight (fun i => v i + t) x = w x := fun _ => rfl
    simp only [ivwEstimate, PopulationAdjustment.weightedMean, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hwx]
    field_simp
  simp only [hD, residualSqSum, cochranQSlope]
  change ∑ i, (P * w i * ((∑ k, w k) * (y i - ivwEstimate (fun i => v i + t) y))) ^ 2 -
      (∑ m, P * w m) * ∑ j, P * w j * (∑ l, w l - w j) =
    P ^ 2 * ((∑ k, w k) ^ 2 * (2 * (1 / 2 * (∑ i, w i ^ 2 *
      (y i - ivwEstimate (fun i => v i + t) y) ^ 2 - (∑ i, w i - (∑ i, w i ^ 2) / ∑ i, w i)))))
  set θ := ivwEstimate (fun i => v i + t) y
  set W := ∑ k, w k
  have e1 : ∑ i, (P * w i * (W * (y i - θ))) ^ 2 =
      P ^ 2 * W ^ 2 * ∑ i, w i ^ 2 * (y i - θ) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ j, P * w j * (W - w j) = P * (W * W - ∑ j, w j ^ 2) := by
    have e : ∀ j, P * w j * (W - w j) = (P * W) * w j - P * w j ^ 2 := fun j => by ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [e1, e2, ← Finset.mul_sum]
  field_simp
  ring

omit [DecidableEq ι] in
/-- **The restricted score is negative far out**: for `vᵢ > 0` and `k ≥ 2` studies there is
`T > 0` with `ℓ_R'(T) < 0`. Proof: the spread condition of `restrictedScore_neg_of_spread` for
the shifted variances `vᵢ + T`, with `T = 2 D + ∑ vᵢ + 1` and `D = ∑ᵢ ∑ⱼ (yᵢ - yⱼ)²`. -/
theorem exists_restrictedScore_neg {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hk : 2 ≤ Fintype.card ι)
    (y : ι → ℝ) : ∃ T, 0 < T ∧ restrictedScore v y T < 0 := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set V := ∑ i, v i
  set D := ∑ i, ∑ j, (y i - y j) ^ 2
  have hV : 0 < V := Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hD : ∀ i j, (y i - y j) ^ 2 ≤ D := fun i j =>
    (Finset.single_le_sum (f := fun j => (y i - y j) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, (y i - y j) ^ 2)
        (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i))
  set T := 2 * D + V + 1
  have hT : 0 < T := by positivity
  have hk' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hk
  have hdiv : (V + T) / Fintype.card ι ≤ (V + T) / 2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hk'
  have hneg := restrictedScore_neg_of_spread (v := fun i => v i + T) (y := y) (vmin := T)
    (vmax := V + T) (D := D) (fun i => by linarith [hv i])
    (fun i => by linarith [Finset.single_le_sum (fun j _ => (hv j).le) (Finset.mem_univ i)])
    hD (by linarith) (le_refl 0)
  refine ⟨T, hT, ?_⟩
  simpa only [restrictedScore, add_zero] using hneg

/-- **The cleared score is not the zero polynomial**, for `vᵢ > 0` and `k ≥ 2` studies. -/
theorem scoreNumerator_ne_zero {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hk : 2 ≤ Fintype.card ι)
    (y : ι → ℝ) : scoreNumerator v y ≠ 0 := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨T, hT, hneg⟩ := exists_restrictedScore_neg hv hk y
  intro h0
  have ht : ∀ i, 0 < v i + T := fun i => add_pos (hv i) hT
  have he := eval_scoreNumerator y ht
  rw [h0, eval_zero] at he
  have hP : 0 < ∏ k, (v k + T) := Finset.prod_pos fun k _ => ht k
  have hW := sum_ivWeight_pos ht
  have : (∏ k, (v k + T)) ^ 2 * ((∑ k, ivWeight (fun i => v i + T) k) ^ 2 *
      (2 * restrictedScore v y T)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) (by linarith))
  linarith

omit [DecidableEq ι] in
/-- **At most `2k - 3` critical points**: for `k ≥ 2` studies with positive within study
variances and any estimates, every finite set of points `t ≥ 0` at which the restricted score
vanishes has at most `2k - 3` elements. Proof: these points are roots of the nonzero polynomial
`scoreNumerator v y` of degree at most `2k - 3`. -/
theorem card_le_of_restrictedScore_eq_zero {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hk : 2 ≤ Fintype.card ι) (y : ι → ℝ) {Z : Finset ℝ}
    (hZ : ∀ t ∈ Z, 0 ≤ t ∧ restrictedScore v y t = 0) :
    Z.card ≤ 2 * Fintype.card ι - 3 := by
  classical
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hP := scoreNumerator_ne_zero hv hk y
  have hsub : Z ⊆ (scoreNumerator v y).roots.toFinset := by
    intro t ht
    obtain ⟨ht0, hS⟩ := hZ t ht
    rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def,
      eval_scoreNumerator y fun i => add_pos_of_pos_of_nonneg (hv i) ht0, hS]
    ring
  calc Z.card ≤ (scoreNumerator v y).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card (scoreNumerator v y).roots := Multiset.toFinset_card_le _
    _ ≤ (scoreNumerator v y).natDegree := card_roots' _
    _ ≤ 2 * Fintype.card ι - 3 := natDegree_scoreNumerator_le v y hk

omit [DecidableEq ι] in
/-- **Local maximizers are critical points**: for `k ≥ 2` studies with positive variances, every
finite set of local maximizers `t > 0` of the restricted log likelihood has at most `2k - 3`
elements. -/
theorem card_le_of_isLocalMax_restrictedLogLik {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hk : 2 ≤ Fintype.card ι) (y : ι → ℝ) {M : Finset ℝ}
    (hM : ∀ t ∈ M, 0 < t ∧ IsLocalMax (restrictedLogLik v y) t) :
    M.card ≤ 2 * Fintype.card ι - 3 := by
  classical
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  exact card_le_of_restrictedScore_eq_zero hv hk y fun t ht =>
    ⟨(hM t ht).1.le, (hM t ht).2.hasDerivAt_eq_zero
      (hasDerivAt_restrictedLogLik y fun i => add_pos (hv i) (hM t ht).1)⟩

/-- **The bound `2k - 3` is attained for three studies**: for `v = (1/10, 1/10, 10)` and
`y = (0, 1/2, 10)` the restricted score has three distinct zeros in `(0, ∞)`
(`restrictedLogLik_twoPeak`), and `3 = 2 · 3 - 3`. -/
theorem exists_card_eq_restrictedScore_eq_zero_twoPeak :
    ∃ Z : Finset ℝ, Z.card = 2 * Fintype.card (Fin 3) - 3 ∧
      ∀ t ∈ Z, 0 < t ∧ restrictedScore twoPeakVar twoPeakEst t = 0 := by
  obtain ⟨m₁, m₀, m₂, h₁, h₀, h₂, -, -, -, z₁, z₀, z₂, -⟩ := restrictedLogLik_twoPeak
  refine ⟨{m₁, m₀, m₂}, ?_, ?_⟩
  · rw [Finset.card_eq_three.2 ⟨m₁, m₀, m₂, by linarith [h₁.2, h₀.1], by linarith [h₁.2, h₂.1],
      by linarith [h₀.2, h₂.1], rfl⟩]
    simp
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by linarith [h₁.1], z₁⟩
    · exact ⟨by linarith [h₀.1], z₀⟩
    · exact ⟨by linarith [h₂.1], z₂⟩

end MetaAnalysis

end CausalInference
