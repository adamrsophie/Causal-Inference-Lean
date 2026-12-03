/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.AggregateCountBinomial
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# The Stein identity of the Poisson binomial law

Let `S` count the successes of independent trials `i : ι` with success probabilities `pᵢ`,
`n` the number of trials and `nπ = ∑ᵢ pᵢ`. Write `P₋ᵢ` for the law of the count without trial
`i`. Every identity is stated for the coefficients of the generating polynomials, so all sums
are finite.

* `k P(k) = ∑ᵢ pᵢ P₋ᵢ(k - 1)` and `(n - k) P(k) = ∑ᵢ (1 - pᵢ) P₋ᵢ(k)`.
* **The Stein identity.** For every `g : ℕ → ℝ`,
  `E[π (n - S) g(S + 1) - (1 - π) S g(S)] = ∑ⱼ σ(j) (g(j + 2) - g(j + 1))` with
  `σ(j) = ∑ᵢ (pᵢ - π) pᵢ P₋ᵢ(j)`.
* **The weights.** `σ(j) ≥ 0`, by `pᵢ P₋ᵢ(j) - pₖ P₋ₖ(j) = (pᵢ - pₖ) P₋ᵢₖ(j)` and a Chebyshev
  sum argument, and `∑ⱼ σ(j) = ∑ᵢ (pᵢ - π)²`.

## Main definitions

* `trialPoly p s`: the generating polynomial of the successes among the trials of `s`.
* `steinWeight p π j`: the weight `σ(j)`.

## Main results

* `sum_mul_coeff_erase`, `sum_one_sub_mul_coeff_erase`.
* `sum_coeff_mul_stein`.
* `mul_coeff_erase_sub`, `steinWeight_nonneg`, `sum_steinWeight`.

## References

* W. Ehm, *Binomial approximation to the Poisson binomial distribution*, Statistics &
  Probability Letters 11 (1991), 7-16.
-/

@[expose] public section

open Polynomial Finset
open scoped unitInterval

namespace CausalInference

namespace PoissonBinomial

open NetworkMetaRegression

variable {ι : Type*} (p : ι → ℝ)

/-! ### Generating polynomials of subfamilies of trials -/

/-- The generating polynomial `∏_{i ∈ s} (pᵢ z + 1 - pᵢ)` of the number of successes among the
trials of `s`. -/
noncomputable def trialPoly (s : Finset ι) : ℝ[X] := ∏ i ∈ s, bernoulliGenPoly (p i)

theorem natDegree_bernoulliGenPoly_le (a : ℝ) : (bernoulliGenPoly a).natDegree ≤ 1 := by
  unfold bernoulliGenPoly
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
    (by simp))

theorem natDegree_trialPoly_le (s : Finset ι) : (trialPoly p s).natDegree ≤ s.card := by
  unfold trialPoly
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ s, (bernoulliGenPoly (p i)).natDegree ≤ ∑ _i ∈ s, 1 :=
        Finset.sum_le_sum fun i _ => natDegree_bernoulliGenPoly_le _
    _ = s.card := by simp

theorem coeff_trialPoly_of_lt (s : Finset ι) {k : ℕ} (hk : s.card < k) :
    (trialPoly p s).coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt ((natDegree_trialPoly_le p s).trans_lt hk)

/-- Coefficients of `(a z + 1 - a) g(z)`. -/
theorem coeff_bernoulliGenPoly_mul_zero (a : ℝ) (g : ℝ[X]) :
    (bernoulliGenPoly a * g).coeff 0 = (1 - a) * g.coeff 0 := by
  simp [bernoulliGenPoly, add_mul, mul_assoc]

theorem coeff_bernoulliGenPoly_mul_succ (a : ℝ) (g : ℝ[X]) (k : ℕ) :
    (bernoulliGenPoly a * g).coeff (k + 1) = (1 - a) * g.coeff (k + 1) + a * g.coeff k := by
  simp only [bernoulliGenPoly, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]
  ring

variable {p}

theorem coeff_trialPoly_nonneg (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : Finset ι)
    (k : ℕ) :
    0 ≤ (trialPoly p s).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp [trialPoly, coeff_one]; split_ifs <;> norm_num
  | insert a s ha ih =>
    rw [trialPoly, prod_insert ha, ← trialPoly]
    rcases k with _ | k
    · rw [coeff_bernoulliGenPoly_mul_zero]
      exact mul_nonneg (by linarith [(hp a).2]) (ih 0)
    · rw [coeff_bernoulliGenPoly_mul_succ]
      exact add_nonneg (mul_nonneg (by linarith [(hp a).2]) (ih _)) (mul_nonneg (hp a).1 (ih _))

variable (p)

theorem sum_coeff_trialPoly (s : Finset ι) {N : ℕ} (hN : s.card < N) :
    ∑ k ∈ range N, (trialPoly p s).coeff k = 1 := by
  have h := eval_eq_sum_range' ((natDegree_trialPoly_le p s).trans_lt hN) (1 : ℝ)
  simp only [one_pow, mul_one] at h
  rw [← h]
  simp [trialPoly, eval_prod, bernoulliGenPoly]

variable [Fintype ι] [DecidableEq ι]

/-- Removing one trial: `G = (pᵢ z + 1 - pᵢ) G₋ᵢ`. -/
theorem trialPoly_univ_eq (i : ι) :
    trialPoly p univ = bernoulliGenPoly (p i) * trialPoly p (univ.erase i) := by
  rw [trialPoly, trialPoly, mul_prod_erase univ (fun i => bernoulliGenPoly (p i)) (mem_univ i)]

/-- **The masses of the number of successes `k`**: `kP(k) = ∑ᵢ pᵢ P₋ᵢ(k - 1)`, through the
derivative of the generating polynomial. -/
theorem sum_mul_coeff_erase (k : ℕ) :
    ∑ i, p i * (trialPoly p (univ.erase i)).coeff k =
      (k + 1) * (trialPoly p univ).coeff (k + 1) := by
  have h := congrArg (fun g => g.coeff k) (derivative_prod_finset (s := univ)
    (f := fun i => bernoulliGenPoly (p i)))
  have hd : ∀ i, derivative (bernoulliGenPoly (p i)) = C (p i) := fun i => by
    simp [bernoulliGenPoly]
  simp only [coeff_derivative, finsetSum_coeff, hd, coeff_mul_C] at h
  rw [mul_comm]
  change (trialPoly p univ).coeff (k + 1) * (k + 1) = _ at h
  rw [h]
  exact sum_congr rfl fun i _ => by rw [trialPoly, mul_comm]

/-- `(n - k) P(k) = ∑ᵢ (1 - pᵢ) P₋ᵢ(k)`, `n` the number of trials. -/
theorem sum_one_sub_mul_coeff_erase (k : ℕ) :
    ∑ i, (1 - p i) * (trialPoly p (univ.erase i)).coeff k =
      ((Fintype.card ι : ℝ) - k) * (trialPoly p univ).coeff k := by
  rcases k with _ | k
  · simp only [Nat.cast_zero, sub_zero]
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i _ => by rw [trialPoly_univ_eq p i, coeff_bernoulliGenPoly_mul_zero]
  · have hsum : ∑ _i : ι, (trialPoly p univ).coeff (k + 1) =
        Fintype.card ι * (trialPoly p univ).coeff (k + 1) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    have hsplit : ∑ _i : ι, (trialPoly p univ).coeff (k + 1) =
        ∑ i, (1 - p i) * (trialPoly p (univ.erase i)).coeff (k + 1) +
          ∑ i, p i * (trialPoly p (univ.erase i)).coeff k := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by
        rw [trialPoly_univ_eq p i, coeff_bernoulliGenPoly_mul_succ]
    rw [sum_mul_coeff_erase, hsum] at hsplit
    push_cast at hsplit ⊢
    linarith

/-- Shifting a factor `(a z + 1 - a)` onto the test function:
`∑ₘ ((a z + 1 - a) G)ₘ g(m) = ∑ⱼ Gⱼ ((1 - a) g(j) + a g(j + 1))` when `G_M = 0`. -/
theorem sum_coeff_bernoulliGenPoly_mul (a : ℝ) (G : ℝ[X]) (g : ℕ → ℝ) {M : ℕ}
    (hG : G.coeff M = 0) :
    ∑ m ∈ range (M + 1), (bernoulliGenPoly a * G).coeff m * g m =
      ∑ j ∈ range (M + 1), G.coeff j * ((1 - a) * g j + a * g (j + 1)) := by
  rw [sum_range_succ' _ M, coeff_bernoulliGenPoly_mul_zero]
  simp only [coeff_bernoulliGenPoly_mul_succ]
  have h1 : ∑ j ∈ range (M + 1), G.coeff j * ((1 - a) * g j + a * g (j + 1)) =
      ∑ j ∈ range (M + 1), G.coeff j * ((1 - a) * g j) +
        ∑ j ∈ range (M + 1), G.coeff j * (a * g (j + 1)) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [h1, sum_range_succ' (fun j => G.coeff j * ((1 - a) * g j)),
    sum_range_succ (fun j => G.coeff j * (a * g (j + 1))), hG]
  have h2 : ∑ m ∈ range M, ((1 - a) * G.coeff (m + 1) + a * G.coeff m) * g (m + 1) =
      ∑ m ∈ range M, G.coeff (m + 1) * ((1 - a) * g (m + 1)) +
        ∑ m ∈ range M, G.coeff m * (a * g (m + 1)) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [h2]
  ring

/-- The weight `σ(j) = ∑ᵢ (pᵢ - π) pᵢ P₋ᵢ(j)` of the Stein identity, `P₋ᵢ` the law of the number of
successes without trial `i`. -/
noncomputable def steinWeight (π : ℝ) (j : ℕ) : ℝ :=
  ∑ i, (p i - π) * p i * (trialPoly p (univ.erase i)).coeff j

theorem coeff_trialPoly_erase_card (i : ι) :
    (trialPoly p (univ.erase i)).coeff (Fintype.card ι) = 0 := by
  apply coeff_trialPoly_of_lt
  rw [card_erase_of_mem (mem_univ i), card_univ]
  have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  omega

/-- **The Stein identity of the Poisson binomial law** (Ehm 1991, proof of Theorem 1): with `n`
trials and `nπ = ∑ᵢ pᵢ`, for every `g`,
`E[π (n - S) g(S + 1) - (1 - π) S g(S)] = ∑ⱼ σ(j) (g(j + 2) - g(j + 1))`. -/
theorem sum_coeff_mul_stein (π : ℝ) (hπ : ∑ i, p i = Fintype.card ι * π) (g : ℕ → ℝ) :
    ∑ k ∈ range (Fintype.card ι + 1), (trialPoly p univ).coeff k *
        (π * (Fintype.card ι - k) * g (k + 1) - (1 - π) * k * g k) =
      ∑ j ∈ range (Fintype.card ι + 1), steinWeight p π j * (g (j + 2) - g (j + 1)) := by
  set n := Fintype.card ι
  set P := fun k => (trialPoly p univ).coeff k
  set G := fun i j => (trialPoly p (univ.erase i)).coeff j
  set S := fun i => ∑ j ∈ range (n + 1), G i j * g (j + 1)
  set E := ∑ m ∈ range (n + 1), P m * g (m + 1)
  have hE : ∀ i, ∑ j ∈ range (n + 1), G i j * ((1 - p i) * g (j + 1) + p i * g (j + 2)) = E :=
    fun i => by
      have h := sum_coeff_bernoulliGenPoly_mul (p i) (trialPoly p (univ.erase i))
        (fun m => g (m + 1)) (coeff_trialPoly_erase_card p i)
      rw [← trialPoly_univ_eq] at h
      exact h.symm
  -- the shifted mass identity
  have hshift : ∑ k ∈ range (n + 1), (k : ℝ) * P k * g k =
      ∑ k ∈ range (n + 1), ((k : ℝ) + 1) * P (k + 1) * g (k + 1) := by
    rw [sum_range_succ', sum_range_succ (fun k => ((k : ℝ) + 1) * P (k + 1) * g (k + 1))]
    have : P (n + 1) = 0 := coeff_trialPoly_of_lt p univ (by rw [card_univ]; omega)
    simp [this]
  have hL : ∑ k ∈ range (n + 1), P k * (π * (n - k) * g (k + 1) - (1 - π) * k * g k) =
      ∑ i, (π - p i) * S i := by
    have h1 : ∑ k ∈ range (n + 1), P k * (π * (n - k) * g (k + 1) - (1 - π) * k * g k) =
        π * ∑ k ∈ range (n + 1), ((n : ℝ) - k) * P k * g (k + 1) -
          (1 - π) * ∑ k ∈ range (n + 1), (k : ℝ) * P k * g k := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    have h2 : ∑ k ∈ range (n + 1), ((n : ℝ) - k) * P k * g (k + 1) =
        ∑ i, (1 - p i) * S i := by
      simp only [S, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_one_sub_mul_coeff_erase p k, sum_mul]
      exact sum_congr rfl fun i _ => by ring
    have h3 : ∑ k ∈ range (n + 1), ((k : ℝ) + 1) * P (k + 1) * g (k + 1) =
        ∑ i, p i * S i := by
      simp only [S, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      have := sum_mul_coeff_erase p k
      simp only [P]
      rw [← this, sum_mul]
      exact sum_congr rfl fun i _ => by ring
    rw [h1, h2, hshift, h3, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hR : ∑ j ∈ range (n + 1), steinWeight p π j * (g (j + 2) - g (j + 1)) =
      ∑ i, (p i - π) * (E - S i) := by
    simp only [steinWeight, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← hE i]
    simp only [S, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by simp only [G]; ring
  have hsum : ∑ i, (p i - π) = 0 := by
    rw [sum_sub_distrib, hπ, sum_const, card_univ, nsmul_eq_mul, sub_self]
  rw [hL, hR]
  have : ∑ i, (p i - π) * (E - S i) = E * ∑ i, (p i - π) - ∑ i, (p i - π) * S i := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [this, hsum, mul_zero, zero_sub, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

variable {p}

/-- Removing two distinct trials `i ≠ k`: `pᵢ P₋ᵢ(j) - pₖ P₋ₖ(j) = (pᵢ - pₖ) P₋ᵢₖ(j)`. -/
theorem mul_coeff_erase_sub {i k : ι} (hik : i ≠ k) (j : ℕ) :
    p i * (trialPoly p (univ.erase i)).coeff j - p k * (trialPoly p (univ.erase k)).coeff j =
      (p i - p k) * (trialPoly p ((univ.erase i).erase k)).coeff j := by
  have hi : trialPoly p (univ.erase i) =
      bernoulliGenPoly (p k) * trialPoly p ((univ.erase i).erase k) := by
    rw [trialPoly, trialPoly, mul_prod_erase (univ.erase i) (fun i => bernoulliGenPoly (p i))
      (mem_erase.2 ⟨hik.symm, mem_univ k⟩)]
  have hk : trialPoly p (univ.erase k) =
      bernoulliGenPoly (p i) * trialPoly p ((univ.erase i).erase k) := by
    rw [erase_right_comm, trialPoly, trialPoly, mul_prod_erase (univ.erase k)
      (fun i => bernoulliGenPoly (p i)) (mem_erase.2 ⟨hik, mem_univ i⟩)]
  rw [hi, hk]
  rcases j with _ | j
  · simp only [coeff_bernoulliGenPoly_mul_zero]; ring
  · simp only [coeff_bernoulliGenPoly_mul_succ]; ring

/-- **The Stein weights are nonnegative** (Ehm 1991, proof of Theorem 1, a Chebyshev sum
inequality): if every `pᵢ ∈ [0, 1]` and `nπ = ∑ᵢ pᵢ`, then `σ(j) ≥ 0`. -/
theorem steinWeight_nonneg (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {π : ℝ}
    (hπ : ∑ i, p i = Fintype.card ι * π) (j : ℕ) : 0 ≤ steinWeight p π j := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [steinWeight]
  set u := fun i => p i * (trialPoly p (univ.erase i)).coeff j
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hdouble : ∑ i, ∑ k, (p i - p k) * (u i - u k) =
      2 * Fintype.card ι * steinWeight p π j := by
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
    have e4 : steinWeight p π j = ∑ i, p i * u i - π * ∑ i, u i := by
      simp only [steinWeight, u, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e1, e2, e3, e4, hπ]; ring
  have hnn : 0 ≤ ∑ i, ∑ k, (p i - p k) * (u i - u k) := by
    refine sum_nonneg fun i _ => sum_nonneg fun k _ => ?_
    by_cases hik : i = k
    · simp [hik]
    · have : u i - u k = (p i - p k) * (trialPoly p ((univ.erase i).erase k)).coeff j :=
        mul_coeff_erase_sub hik j
      rw [this, ← mul_assoc]
      exact mul_nonneg (mul_self_nonneg _) (coeff_trialPoly_nonneg hp _ _)
  rw [hdouble] at hnn
  nlinarith

variable (p)

/-- **The total Stein weight is the variance of the success probabilities**:
`∑ⱼ σ(j) = ∑ᵢ (pᵢ - π)²` when `nπ = ∑ᵢ pᵢ`. -/
theorem sum_steinWeight {π : ℝ} (hπ : ∑ i, p i = Fintype.card ι * π) :
    ∑ j ∈ range (Fintype.card ι + 1), steinWeight p π j = ∑ i, (p i - π) ^ 2 := by
  simp only [steinWeight]
  rw [sum_comm]
  have hcard : ∀ i : ι, (univ.erase i).card < Fintype.card ι + 1 := fun i => by
    rw [card_erase_of_mem (mem_univ i), card_univ]; omega
  have h1 : ∀ i : ι, ∑ j ∈ range (Fintype.card ι + 1),
      (p i - π) * p i * (trialPoly p (univ.erase i)).coeff j = (p i - π) * p i := fun i => by
    rw [← mul_sum, sum_coeff_trialPoly p _ (hcard i), mul_one]
  rw [sum_congr rfl fun i _ => h1 i]
  have hsum : ∑ i, (p i - π) = 0 := by
    rw [sum_sub_distrib, hπ, sum_const, card_univ, nsmul_eq_mul, sub_self]
  have : ∑ i, (p i - π) * p i = ∑ i, (p i - π) ^ 2 + π * ∑ i, (p i - π) := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [this, hsum, mul_zero, add_zero]

end PoissonBinomial

end CausalInference
