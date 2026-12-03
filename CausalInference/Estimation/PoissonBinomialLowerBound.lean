/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialLower

/-!
# The lower bound of the binomial approximation

Let `P` be the Poisson binomial law of `n` trials with success probabilities `pᵢ`, `nπ = ∑ᵢ pᵢ`,
`D = ∑ᵢ (pᵢ - π)²` and `x = nπ(1 - π)`. With the Stein operator
`Tf(k) = π (n - k) f(k) - (1 - π) k f(k - 1)` and the test function `f(k) = g(k - nπ)`,
`g(t) = t exp(-(t/s)²)`:

* **The expansion.** `E Tf(S) = D E Δf(S + 1) - ∑ⱼ σ̃(j) Δ²f(j + 2)` with the second weights
  `σ̃(j) = ∑ᵢ (pᵢ - π) pᵢ² P₋ᵢ(j) ≥ 0` (a Chebyshev sum inequality) of total
  `∑ᵢ (pᵢ - π) pᵢ² ≤ 2D`.
* **The moments.** `E S = nπ` and `E (S - nπ)² = x - D`, both from the Stein identity.
* **The estimates.** `E Δf(S + 1) ≥ 1 - (3x + 1)/s²`, `|Δ²f| ≤ 10/s` and
  `|Tf| ≤ x + (3/2) s² + 1/2`.
* **The lower bound.** With `s² = 900 (x + 1)`, `E Tf(S) ≥ D/4` while `E Tf = 0` under
  `Bin(n, π)`, so `D ≤ 5404 (x + 1) tvDist (P, Bin(n, π))`. Here `tvDist` is the full `ℓ¹`
  distance `∑ₖ |P(k) - Bin(n, π)(k)|`, twice the supremum distance `d` over sets; in terms of
  `d = tvDist / 2`, `d ≥ (1/21616) min(1, 1/(nπ(1 - π))) D`.

## Main definitions

* `curvWeight p π j`: the second weight `σ̃(j)`.

## Main results

* `sum_sub_mul_nonneg_of_monovary`, `curvWeight_nonneg`, `sum_curvWeight`,
  `sum_sub_mul_sq_le`.
* `sum_steinWeight_mul_eq`: the expansion.
* `sum_coeff_mul_eq`, `sum_coeff_mul_sub_sq_eq`: the moments.
* `sum_coeff_mul_stein_lowerTest_ge`, `abs_stein_lowerTest_le`.
* `sum_sq_le_mul_tvDist_lower`, `mul_min_le_half_tvDist`: the lower bound.

## References

* W. Ehm, *Binomial approximation to the Poisson binomial distribution*, Statistics &
  Probability Letters 11 (1991), 7-16.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace CausalInference

namespace PoissonBinomial

open NetworkMetaRegression

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

omit [DecidableEq ι] in
/-- **Chebyshev's sum inequality**: if `(pᵢ - pₖ)(uᵢ - uₖ) ≥ 0` for every pair and
`nπ = ∑ᵢ pᵢ`, then `∑ᵢ (pᵢ - π) uᵢ ≥ 0`. -/
theorem sum_sub_mul_nonneg_of_monovary {π : ℝ} (hπ : ∑ i, p i = Fintype.card ι * π)
    {u : ι → ℝ} (hu : ∀ i k, 0 ≤ (p i - p k) * (u i - u k)) : 0 ≤ ∑ i, (p i - π) * u i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hdouble : ∑ i, ∑ k, (p i - p k) * (u i - u k) =
      2 * Fintype.card ι * ∑ i, (p i - π) * u i := by
    have e1 : ∑ i, ∑ k, (p i - p k) * (u i - u k) = ∑ i, ∑ k, (p i * u i + p k * u k) -
        ∑ i, ∑ k, (p i * u k + p k * u i) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
    have e2 : ∑ i, ∑ k, (p i * u i + p k * u k) = 2 * Fintype.card ι * ∑ i, p i * u i := by
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      rw [← mul_sum]; ring
    have e3 : ∑ i, ∑ k, (p i * u k + p k * u i) = 2 * (∑ i, p i) * ∑ i, u i := by
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul]; ring
    have e4 : ∑ i, (p i - π) * u i = ∑ i, p i * u i - π * ∑ i, u i := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [e1, e2, e3, e4, hπ]; ring
  have hnn : 0 ≤ ∑ i, ∑ k, (p i - p k) * (u i - u k) :=
    sum_nonneg fun i _ => sum_nonneg fun k _ => hu i k
  rw [hdouble] at hnn
  nlinarith

/-- The second weight `σ̃(j) = ∑ᵢ (pᵢ - π) pᵢ² P₋ᵢ(j)`, `P₋ᵢ` the law of the number of successes
without trial `i`. -/
noncomputable def curvWeight (p : ι → ℝ) (π : ℝ) (j : ℕ) : ℝ :=
  ∑ i, (p i - π) * p i ^ 2 * (trialPoly p (univ.erase i)).coeff j

/-- Removing two distinct trials: `pᵢ² P₋ᵢ(j) - pₖ² P₋ₖ(j)` is `pᵢ - pₖ` times a nonnegative
number. -/
theorem sq_mul_coeff_erase_sub (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {i k : ι} (hik : i ≠ k) (j : ℕ) :
    ∃ w, 0 ≤ w ∧ p i ^ 2 * (trialPoly p (univ.erase i)).coeff j -
      p k ^ 2 * (trialPoly p (univ.erase k)).coeff j = (p i - p k) * w := by
  have hi : trialPoly p (univ.erase i) =
      bernoulliGenPoly (p k) * trialPoly p ((univ.erase i).erase k) := by
    rw [trialPoly, trialPoly, mul_prod_erase (univ.erase i) (fun i => bernoulliGenPoly (p i))
      (mem_erase.2 ⟨hik.symm, mem_univ k⟩)]
  have hk : trialPoly p (univ.erase k) =
      bernoulliGenPoly (p i) * trialPoly p ((univ.erase i).erase k) := by
    rw [erase_right_comm, trialPoly, trialPoly, mul_prod_erase (univ.erase k)
      (fun i => bernoulliGenPoly (p i)) (mem_erase.2 ⟨hik, mem_univ i⟩)]
  set R := trialPoly p ((univ.erase i).erase k)
  have hR : ∀ m, 0 ≤ R.coeff m := coeff_trialPoly_nonneg hp _
  have hc : 0 ≤ p i + p k - p i * p k := by nlinarith [hp i, hp k]
  rw [hi, hk]
  rcases j with _ | j
  · refine ⟨(p i + p k - p i * p k) * R.coeff 0, mul_nonneg hc (hR 0), ?_⟩
    simp only [coeff_bernoulliGenPoly_mul_zero]; ring
  · refine ⟨(p i + p k - p i * p k) * R.coeff (j + 1) + p i * p k * R.coeff j,
      add_nonneg (mul_nonneg hc (hR _)) (mul_nonneg (mul_nonneg (hp i).1 (hp k).1) (hR _)), ?_⟩
    simp only [coeff_bernoulliGenPoly_mul_succ]; ring

/-- **The second weights are nonnegative** (Ehm 1991, proof of Theorem 1, by Chebyshev's
inequality). -/
theorem curvWeight_nonneg (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {π : ℝ}
    (hπ : ∑ i, p i = Fintype.card ι * π) (j : ℕ) : 0 ≤ curvWeight p π j := by
  have h := sum_sub_mul_nonneg_of_monovary hπ
    (u := fun i => p i ^ 2 * (trialPoly p (univ.erase i)).coeff j) fun i k => by
      by_cases hik : i = k
      · simp [hik]
      · obtain ⟨w, hw, he⟩ := sq_mul_coeff_erase_sub hp hik j
        simp only [he, ← mul_assoc]
        exact mul_nonneg (mul_self_nonneg _) hw
  simpa only [curvWeight, mul_assoc] using h

variable (p)

/-- The total of the second weights: `∑ⱼ σ̃(j) = ∑ᵢ (pᵢ - π) pᵢ²`. -/
theorem sum_curvWeight (π : ℝ) :
    ∑ j ∈ range (Fintype.card ι + 1), curvWeight p π j = ∑ i, (p i - π) * p i ^ 2 := by
  simp only [curvWeight]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, sum_coeff_trialPoly p _ (by rw [card_erase_of_mem (mem_univ i), card_univ]; omega),
    mul_one]

variable {p}

omit [DecidableEq ι] in
theorem sum_sub_mul_eq_sum_sq {π : ℝ} (hπ : ∑ i, p i = Fintype.card ι * π) :
    ∑ i, (p i - π) * p i = ∑ i, (p i - π) ^ 2 := by
  have hsum : ∑ i, (p i - π) = 0 := by
    rw [sum_sub_distrib, hπ, sum_const, card_univ, nsmul_eq_mul, sub_self]
  have : ∑ i, (p i - π) * p i = ∑ i, (p i - π) ^ 2 + π * ∑ i, (p i - π) := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [this, hsum, mul_zero, add_zero]

omit [DecidableEq ι] in
/-- `∑ᵢ (pᵢ - π) pᵢ² ≤ 2 ∑ᵢ (pᵢ - π)²` when every `pᵢ, π ≤ 1` and `nπ = ∑ᵢ pᵢ`. -/
theorem sum_sub_mul_sq_le (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {π : ℝ} (hπ1 : π ≤ 1)
    (hπ : ∑ i, p i = Fintype.card ι * π) :
    ∑ i, (p i - π) * p i ^ 2 ≤ 2 * ∑ i, (p i - π) ^ 2 := by
  have hsum : ∑ i, (p i - π) = 0 := by
    rw [sum_sub_distrib, hπ, sum_const, card_univ, nsmul_eq_mul, sub_self]
  have e : ∑ i, (p i - π) * p i ^ 2 = ∑ i, (p i - π) ^ 2 * (p i + π) + π ^ 2 * ∑ i, (p i - π) := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e, hsum, mul_zero, add_zero, mul_sum]
  exact sum_le_sum fun i _ => by
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith [(hp i).2]) (sq_nonneg _)

/-- **The expansion of the Stein identity one step further** (Ehm 1991, display (20)): for every
`Δ : ℕ → ℝ`, `∑ⱼ σ(j) Δ(j) = D ∑ⱼ P(j) Δ(j) - ∑ⱼ σ̃(j) (Δ(j + 1) - Δ(j))` with
`D = ∑ᵢ (pᵢ - π)²`. -/
theorem sum_steinWeight_mul_eq {π : ℝ} (hπ : ∑ i, p i = Fintype.card ι * π) (Δ : ℕ → ℝ) :
    ∑ j ∈ range (Fintype.card ι + 1), steinWeight p π j * Δ j =
      (∑ i, (p i - π) ^ 2) * ∑ j ∈ range (Fintype.card ι + 1), (trialPoly p univ).coeff j * Δ j -
        ∑ j ∈ range (Fintype.card ι + 1), curvWeight p π j * (Δ (j + 1) - Δ j) := by
  set n := Fintype.card ι
  set E := ∑ j ∈ range (n + 1), (trialPoly p univ).coeff j * Δ j
  have hper : ∀ i, ∑ j ∈ range (n + 1), (trialPoly p (univ.erase i)).coeff j * Δ j =
      E - p i * ∑ j ∈ range (n + 1), (trialPoly p (univ.erase i)).coeff j * (Δ (j + 1) - Δ j) :=
    fun i => by
      have h := sum_coeff_bernoulliGenPoly_mul (p i) (trialPoly p (univ.erase i)) Δ
        (coeff_trialPoly_erase_card p i)
      rw [← trialPoly_univ_eq] at h
      rw [show E = _ from h, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
  set P := fun i j => (trialPoly p (univ.erase i)).coeff j
  calc ∑ j ∈ range (n + 1), steinWeight p π j * Δ j
      = ∑ i, (p i - π) * p i * ∑ j ∈ range (n + 1), P i j * Δ j := by
        simp only [steinWeight, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = ∑ i, (p i - π) * p i * (E - p i * ∑ j ∈ range (n + 1), P i j * (Δ (j + 1) - Δ j)) :=
        sum_congr rfl fun i _ => by rw [hper i]
    _ = (∑ i, (p i - π) * p i) * E -
        ∑ i, (p i - π) * p i ^ 2 * ∑ j ∈ range (n + 1), P i j * (Δ (j + 1) - Δ j) := by
        rw [sum_mul, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
    _ = _ := by
        rw [sum_sub_mul_eq_sum_sq hπ]
        congr 1
        simp only [curvWeight, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

omit [DecidableEq ι] in
/-- **The mean of the count**: `∑ₖ P(k) k = nπ`, from the Stein identity with `g ≡ 1`. -/
theorem sum_coeff_mul_eq {π : ℝ} (hπ : ∑ i, p i = Fintype.card ι * π) :
    ∑ k ∈ range (Fintype.card ι + 1), (trialPoly p univ).coeff k * k = Fintype.card ι * π := by
  classical
  have h := sum_coeff_mul_stein p π hπ (fun _ => 1)
  have h1 := sum_coeff_trialPoly p univ (N := Fintype.card ι + 1) (by rw [card_univ]; omega)
  simp only [sub_self, mul_zero, sum_const_zero, mul_one] at h
  have e : ∑ k ∈ range (Fintype.card ι + 1), (trialPoly p univ).coeff k *
      (π * (Fintype.card ι - k) - (1 - π) * k) = Fintype.card ι * π *
        ∑ k ∈ range (Fintype.card ι + 1), (trialPoly p univ).coeff k -
          ∑ k ∈ range (Fintype.card ι + 1), (trialPoly p univ).coeff k * k := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [e, h1] at h
  linarith

omit [DecidableEq ι] in
/-- **The variance of the count through the spread**: `∑ₖ P(k) (k - nπ)² = nπ(1 - π) - D`, from
the Stein identity with `g(k) = k - nπ`. -/
theorem sum_coeff_mul_sub_sq_eq {π : ℝ} (hπ : ∑ i, p i = Fintype.card ι * π) :
    ∑ k ∈ range (Fintype.card ι + 1), (trialPoly p univ).coeff k * (k - Fintype.card ι * π) ^ 2 =
      Fintype.card ι * π * (1 - π) - ∑ i, (p i - π) ^ 2 := by
  classical
  set n := Fintype.card ι
  have h := sum_coeff_mul_stein p π hπ (fun k => (k : ℝ) - n * π)
  have h1 := sum_coeff_trialPoly p univ (N := n + 1) (by rw [card_univ]; omega)
  have hm := sum_coeff_mul_eq hπ
  have hD := sum_steinWeight p hπ
  have hg : ∀ j : ℕ, (((j + 2 : ℕ) : ℝ) - n * π) - (((j + 1 : ℕ) : ℝ) - n * π) = 1 := fun j => by
    push_cast; ring
  simp only [hg, mul_one] at h
  rw [hD] at h
  have e : ∑ k ∈ range (n + 1), (trialPoly p univ).coeff k *
      (π * (n - k) * (((k + 1 : ℕ) : ℝ) - n * π) - (1 - π) * k * ((k : ℝ) - n * π)) =
      n * π * (1 - π) * ∑ k ∈ range (n + 1), (trialPoly p univ).coeff k -
        ∑ k ∈ range (n + 1), (trialPoly p univ).coeff k * (k - n * π) ^ 2 -
          π * (∑ k ∈ range (n + 1), (trialPoly p univ).coeff k * k -
            n * π * ∑ k ∈ range (n + 1), (trialPoly p univ).coeff k) := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by push_cast; ring
  rw [e, h1, hm] at h
  linarith

/-- **The Stein operator on the test function**: for `π ∈ [0, 1]`, `N ≥ 0`, `s ≠ 0` and every real
`y`, with `z = y - Nπ`, `|π (N - y) g(z) - (1 - π) y g(z - 1)| ≤ Nπ(1 - π) + (3/2) s² + 1/2`. -/
theorem abs_stein_lowerTest_le {s : ℝ} (hs : s ≠ 0) {π N : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1)
    (hN : 0 ≤ N) (y : ℝ) :
    |π * (N - y) * lowerTest s (y - N * π) - (1 - π) * y * lowerTest s (y - N * π - 1)| ≤
      N * π * (1 - π) + 3 / 2 * s ^ 2 + 1 / 2 := by
  set z := y - N * π
  have hx : 0 ≤ N * π * (1 - π) := mul_nonneg (mul_nonneg hN h0) (by linarith)
  have e : π * (N - y) * lowerTest s z - (1 - π) * y * lowerTest s (z - 1) =
      N * π * (1 - π) * (lowerTest s z - lowerTest s (z - 1)) - π * (z * lowerTest s z) -
        (1 - π) * (z * lowerTest s (z - 1)) := by
    simp only [z]; ring
  rw [e]
  have hA := abs_lowerTest_sub_le hs z
  have hB := mul_lowerTest_le hs z
  have hB0 := mul_lowerTest_nonneg (s := s) z
  have hC := abs_mul_lowerTest_sub_one_le hs z
  have hq : 0 ≤ 1 - π := by linarith
  have h1' : |N * π * (1 - π) * (lowerTest s z - lowerTest s (z - 1))| ≤ N * π * (1 - π) := by
    rw [abs_mul, abs_of_nonneg hx]; nlinarith [abs_nonneg (lowerTest s z - lowerTest s (z - 1))]
  have h2' : |π * (z * lowerTest s z)| ≤ π * s ^ 2 := by
    rw [abs_mul, abs_of_nonneg h0, abs_of_nonneg hB0]; exact mul_le_mul_of_nonneg_left hB h0
  have h3' : |(1 - π) * (z * lowerTest s (z - 1))| ≤ (1 - π) * (3 / 2 * s ^ 2 + 1 / 2) := by
    rw [abs_mul, abs_of_nonneg hq]; exact mul_le_mul_of_nonneg_left hC hq
  calc |N * π * (1 - π) * (lowerTest s z - lowerTest s (z - 1)) - π * (z * lowerTest s z) -
        (1 - π) * (z * lowerTest s (z - 1))|
      ≤ |N * π * (1 - π) * (lowerTest s z - lowerTest s (z - 1))| + |π * (z * lowerTest s z)| +
          |(1 - π) * (z * lowerTest s (z - 1))| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ N * π * (1 - π) + π * s ^ 2 + (1 - π) * (3 / 2 * s ^ 2 + 1 / 2) := by linarith
    _ ≤ N * π * (1 - π) + 3 / 2 * s ^ 2 + 1 / 2 := by nlinarith [sq_nonneg s]

omit [DecidableEq ι] in
/-- **The Stein operator on the test function from below** (Ehm 1991, displays (20), (21) and
(30)): if every `pᵢ ∈ [0, 1]`, `nπ = ∑ᵢ pᵢ` with `π ∈ [0, 1]` and `s > 0`, then with
`x = nπ(1 - π)` and `D = ∑ᵢ (pᵢ - π)²`,
`D (1 - (3x + 1)/s² - 20/s) ≤ ∑ₖ P(k) (π (n - k) g(k - nπ) - (1 - π) k g(k - 1 - nπ))`. -/
theorem sum_coeff_mul_stein_lowerTest_ge (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {π : ℝ}
    (hπ : ∑ i, p i = Fintype.card ι * π) (h1 : π ≤ 1) {s : ℝ} (hs : 0 < s) :
    (∑ i, (p i - π) ^ 2) * (1 - (3 * (Fintype.card ι * π * (1 - π)) + 1) / s ^ 2 - 20 / s) ≤
      ∑ k ∈ range (Fintype.card ι + 1), (trialPoly p univ).coeff k *
        (π * (Fintype.card ι - k) * lowerTest s (k - Fintype.card ι * π) -
          (1 - π) * k * lowerTest s (k - Fintype.card ι * π - 1)) := by
  classical
  set n := Fintype.card ι
  set D := ∑ i, (p i - π) ^ 2
  set x := (n : ℝ) * π * (1 - π)
  set P := fun k => (trialPoly p univ).coeff k
  set g : ℕ → ℝ := fun k => lowerTest s ((k : ℝ) - 1 - n * π)
  set Δ : ℕ → ℝ := fun j => lowerTest s ((j : ℝ) + 1 - n * π) - lowerTest s ((j : ℝ) - n * π)
  have hD0 : 0 ≤ D := sum_nonneg fun i _ => sq_nonneg _
  have hs2 : 0 < s ^ 2 := by positivity
  have hstein := sum_coeff_mul_stein p π hπ g
  have hlhs : ∀ k ∈ range (n + 1), P k * (π * (n - k) * g (k + 1) - (1 - π) * k * g k) =
      P k * (π * (n - k) * lowerTest s (k - n * π) - (1 - π) * k * lowerTest s (k - n * π - 1)) :=
    fun k _ => by simp only [g]; push_cast; ring_nf
  have hrhs : ∀ j ∈ range (n + 1), steinWeight p π j * (g (j + 2) - g (j + 1)) =
      steinWeight p π j * Δ j := fun j _ => by simp only [g, Δ]; push_cast; ring_nf
  rw [sum_congr rfl hlhs, sum_congr rfl hrhs, sum_steinWeight_mul_eq hπ] at hstein
  refine le_of_le_of_eq ?_ hstein.symm
  -- the mean increment
  have hP1 : ∑ k ∈ range (n + 1), P k = 1 := sum_coeff_trialPoly p univ (by rw [card_univ]; omega)
  have hm := sum_coeff_mul_eq hπ
  have hv := sum_coeff_mul_sub_sq_eq hπ
  have hPnn : ∀ k, 0 ≤ P k := coeff_trialPoly_nonneg hp univ
  have hE : 1 - (3 * (x - D) + 1) / s ^ 2 ≤ ∑ j ∈ range (n + 1), P j * Δ j := by
    have hterm : ∀ j ∈ range (n + 1), P j * (1 - (3 * ((j : ℝ) - n * π) ^ 2 +
        3 * ((j : ℝ) - n * π) + 1) / s ^ 2) ≤ P j * Δ j := fun j _ => by
      refine mul_le_mul_of_nonneg_left ?_ (hPnn j)
      have h := lowerTest_succ_sub_ge hs.ne' ((j : ℝ) - n * π)
      simp only [Δ]
      convert h using 2; ring_nf
    refine le_trans (le_of_eq ?_) (sum_le_sum hterm)
    have e : ∑ j ∈ range (n + 1), P j * (1 - (3 * ((j : ℝ) - n * π) ^ 2 +
        3 * ((j : ℝ) - n * π) + 1) / s ^ 2) = ∑ j ∈ range (n + 1), P j -
          (3 * ∑ j ∈ range (n + 1), P j * ((j : ℝ) - n * π) ^ 2 +
            3 * (∑ j ∈ range (n + 1), P j * j - n * π * ∑ j ∈ range (n + 1), P j) +
              ∑ j ∈ range (n + 1), P j) / s ^ 2 := by
      have e1 : 3 * ∑ j ∈ range (n + 1), P j * ((j : ℝ) - n * π) ^ 2 +
          3 * (∑ j ∈ range (n + 1), P j * j - n * π * ∑ j ∈ range (n + 1), P j) +
            ∑ j ∈ range (n + 1), P j = ∑ j ∈ range (n + 1), (3 * (P j * ((j : ℝ) - n * π) ^ 2) +
              3 * (P j * j - n * π * P j) + P j) := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, ← mul_sum]
      rw [e1, sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e, hP1, hm, hv]
    ring
  -- the second differences
  have hcurv : ∑ j ∈ range (n + 1), curvWeight p π j * (Δ (j + 1) - Δ j) ≤ 10 / s * (2 * D) := by
    calc ∑ j ∈ range (n + 1), curvWeight p π j * (Δ (j + 1) - Δ j)
        ≤ ∑ j ∈ range (n + 1), curvWeight p π j * (10 / s) := sum_le_sum fun j _ => by
          refine mul_le_mul_of_nonneg_left ?_ (curvWeight_nonneg hp hπ j)
          have h := abs_lowerTest_second_diff_le hs ((j : ℝ) + 1 - n * π)
          refine (le_abs_self _).trans (le_of_eq_of_le ?_ h)
          simp only [Δ]; push_cast; ring_nf
      _ = 10 / s * ∑ i, (p i - π) * p i ^ 2 := by rw [← sum_mul, sum_curvWeight, mul_comm]
      _ ≤ 10 / s * (2 * D) := mul_le_mul_of_nonneg_left (sum_sub_mul_sq_le hp h1 hπ)
          (by positivity)
  have hxD : (3 * (x - D) + 1) / s ^ 2 ≤ (3 * x + 1) / s ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) hs2.le
  have e2 : 10 / s * (2 * D) = D * (20 / s) := by ring
  nlinarith [mul_le_mul_of_nonneg_left hE hD0, mul_le_mul_of_nonneg_left hxD hD0]

end General

/-! ### The lower bound for the Poisson binomial law -/

variable {n : ℕ}

/-- **The lower bound of the binomial approximation** (Ehm 1991, Theorem 1, bound (2)): with
`π = (∑ᵢ qᵢ) / n`, `∑ᵢ (qᵢ - π)² ≤ 5404 (nπ(1 - π) + 1) tvDist (P, Bin(n, π))`, where `tvDist`
is the full `ℓ¹` distance `∑ₖ |P(k) - Bin(n, π)(k)|`. Proof: the test function
`g(t) = t exp(-(t/s)²)` with `s² = 900 (nπ(1 - π) + 1)`. -/
theorem sum_sq_le_mul_tvDist_lower (q : Fin n → I) :
    ∑ i, ((q i : ℝ) - meanProb q) ^ 2 ≤
      5404 * ((n : ℝ) * meanProb q * (1 - meanProb q) + 1) *
        tvDist (poissonBinomial q) Bin(n, meanProb q) := by
  set θ := meanProb q
  have hθ0 := θ.2.1
  have hθ1 := θ.2.2
  set x : ℝ := n * θ * (1 - θ)
  have hx : 0 ≤ x := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hθ0) (by linarith)
  set s := Real.sqrt (900 * (x + 1))
  have hs2 : s ^ 2 = 900 * (x + 1) := Real.sq_sqrt (by positivity)
  have hs30 : 30 ≤ s := Real.le_sqrt_of_sq_le (by nlinarith)
  have hs : 0 < s := by linarith
  set T : ℕ → ℝ := fun k => θ * (n - k) * lowerTest s (k - n * θ) -
    (1 - θ) * k * lowerTest s (k - n * θ - 1)
  set D := ∑ i, ((q i : ℝ) - θ) ^ 2
  have hD0 : 0 ≤ D := sum_nonneg fun i _ => sq_nonneg _
  have hp : ∀ i, 0 ≤ (q i : ℝ) ∧ (q i : ℝ) ≤ 1 := fun i => ⟨(q i).2.1, (q i).2.2⟩
  have hπ : ∑ i, (q i : ℝ) = Fintype.card (Fin n) * (θ : ℝ) := by
    rw [Fintype.card_fin]; exact sum_eq_mul_meanProb q
  have hπc : ∑ _i : Fin n, (θ : ℝ) = Fintype.card (Fin n) * (θ : ℝ) := by simp
  -- the Poisson binomial side
  have hlow := sum_coeff_mul_stein_lowerTest_ge hp hπ hθ1 hs
  simp only [Fintype.card_fin] at hlow
  have hfac : 1 / 4 ≤ 1 - (3 * x + 1) / s ^ 2 - 20 / s := by
    rw [hs2]
    have h1 : (3 * x + 1) / (900 * (x + 1)) ≤ 1 / 300 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2 : 20 / s ≤ 2 / 3 := by rw [div_le_iff₀ hs]; nlinarith
    linarith
  have hP : D / 4 ≤ ∑ k ∈ range (n + 1), (poissonBinomial q).real {k} * T k := by
    simp only [poissonBinomial_real_eq_coeff, T]
    refine le_trans ?_ hlow
    nlinarith [mul_le_mul_of_nonneg_left hfac hD0]
  -- the binomial side
  have hB : ∑ k ∈ range (n + 1), Bin(n, θ).real {k} * T k = 0 := by
    have h := sum_coeff_mul_stein (fun _ : Fin n => (θ : ℝ)) θ hπc
      (fun k => lowerTest s ((k : ℝ) - 1 - n * θ))
    have hw : ∀ j, steinWeight (fun _ : Fin n => (θ : ℝ)) θ j = 0 := fun j => by
      simp [steinWeight]
    simp only [hw, zero_mul, sum_const_zero, Fintype.card_fin] at h
    rw [← h]
    refine sum_congr rfl fun k _ => ?_
    rw [← poissonBinomial_const, poissonBinomial_real_eq_coeff]
    simp only [T]; push_cast; ring_nf
  -- the bound on the operator
  have hT : ∀ k, |T k| ≤ 1351 * (x + 1) := fun k => by
    have h := abs_stein_lowerTest_le hs.ne' hθ0 hθ1 (Nat.cast_nonneg n) (k : ℝ)
    rw [hs2] at h
    simp only [T]
    linarith
  have htv := tvDist_poissonBinomial_binomial_eq q θ
  have hdiff : D / 4 ≤ ∑ k ∈ range (n + 1),
      ((poissonBinomial q).real {k} - Bin(n, θ).real {k}) * T k := by
    simp only [sub_mul, sum_sub_distrib, hB, sub_zero]; exact hP
  have hle : ∑ k ∈ range (n + 1), ((poissonBinomial q).real {k} - Bin(n, θ).real {k}) * T k ≤
      1351 * (x + 1) * tvDist (poissonBinomial q) Bin(n, θ) := by
    rw [htv, mul_sum]
    refine sum_le_sum fun k _ => ?_
    calc ((poissonBinomial q).real {k} - Bin(n, θ).real {k}) * T k
        ≤ |((poissonBinomial q).real {k} - Bin(n, θ).real {k}) * T k| := le_abs_self _
      _ = |(poissonBinomial q).real {k} - Bin(n, θ).real {k}| * |T k| := abs_mul _ _
      _ ≤ |(poissonBinomial q).real {k} - Bin(n, θ).real {k}| * (1351 * (x + 1)) :=
          mul_le_mul_of_nonneg_left (hT k) (abs_nonneg _)
      _ = 1351 * (x + 1) * |(poissonBinomial q).real {k} - Bin(n, θ).real {k}| := mul_comm _ _
  linarith

/-- **Theorem 1, bound (2), in the paper's normalization** (Ehm 1991): for `0 < π < 1`, with the
supremum distance `d = tvDist / 2` over sets,
`(1/21616) min(1, 1/(nπ(1 - π))) ∑ᵢ (qᵢ - π)² ≤ d(P, Bin(n, π))`. -/
theorem mul_min_le_half_tvDist (q : Fin n → I) (h0 : 0 < (meanProb q : ℝ))
    (h1 : (meanProb q : ℝ) < 1) :
    1 / 21616 * min 1 (1 / ((n : ℝ) * meanProb q * (1 - meanProb q))) *
        ∑ i, ((q i : ℝ) - meanProb q) ^ 2 ≤
      tvDist (poissonBinomial q) Bin(n, meanProb q) / 2 := by
  set θ := meanProb q
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : (θ : ℝ) = 0 := by change (∑ i, (q i : ℝ)) / ((0 : ℕ) : ℝ) = 0; simp
      linarith
    · exact_mod_cast hn
  set x : ℝ := n * θ * (1 - θ)
  have hx : 0 < x := mul_pos (mul_pos hn h0) (by linarith)
  have hmin : min 1 (1 / x) ≤ 2 / (x + 1) := by
    rcases le_total x 1 with h | h
    · refine (min_le_left _ _).trans ?_
      rw [le_div_iff₀ (by linarith)]; linarith
    · refine (min_le_right _ _).trans ?_
      rw [div_le_div_iff₀ hx (by linarith)]; linarith
  have h := sum_sq_le_mul_tvDist_lower q
  have hD0 : 0 ≤ ∑ i, ((q i : ℝ) - θ) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have htv0 : 0 ≤ tvDist (poissonBinomial q) Bin(n, θ) := by
    rw [tvDist_poissonBinomial_binomial_eq]; exact sum_nonneg fun k _ => abs_nonneg _
  have hD : (∑ i, ((q i : ℝ) - θ) ^ 2) / (x + 1) ≤
      5404 * tvDist (poissonBinomial q) Bin(n, θ) := by
    rw [div_le_iff₀ (by linarith)]; linarith
  calc 1 / 21616 * min 1 (1 / x) * ∑ i, ((q i : ℝ) - θ) ^ 2
      ≤ 1 / 21616 * (2 / (x + 1)) * ∑ i, ((q i : ℝ) - θ) ^ 2 := by gcongr
    _ = 2 / 21616 * ((∑ i, ((q i : ℝ) - θ) ^ 2) / (x + 1)) := by ring
    _ ≤ 2 / 21616 * (5404 * tvDist (poissonBinomial q) Bin(n, θ)) := by gcongr
    _ = tvDist (poissonBinomial q) Bin(n, θ) / 2 := by ring

end PoissonBinomial

end CausalInference
