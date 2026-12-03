/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialEhm
public import CausalInference.NetworkMetaRegression.AggregateCountPoissonApproximation

/-!
# Binomial approximation of the Poisson binomial law

Let `P` be the Poisson binomial law of `n` trials with success probabilities `qᵢ`, let
`π = (∑ᵢ qᵢ) / n` and `D = ∑ᵢ (qᵢ - π)²`.

* **Ehm's upper bound.** For every finite set `A` of counts,
  `|P(A) - Bin(n, π)(A)| ≤ (1 - π^{n + 1} - (1 - π)^{n + 1}) / ((n + 1) π (1 - π)) D`, and the
  total variation `tvDist`, the full `ℓ¹` distance of the mass functions, is at most twice this
  bound. Proof: the Stein identity writes `P(a) - b(a)` as `∑ⱼ σ(j) (g_a(j + 2) - g_a(j + 1))`
  with nonnegative weights of total `D`, and the increments of the solutions summed over `A` are
  at most the constant.
* **A lower bound.** `D ≤ n² tvDist (P, Bin(n, π))`, from the Stein identity with the test
  function `g(x) = x - nπ`.

## Main definitions

* `meanProb q`: the mean success probability as a point of `[0, 1]`.

## Main results

* `sum_coeff_sub_binomialMass_le`: the bound for real success probabilities.
* `abs_sum_poissonBinomial_sub_binomial_le`, `tvDist_poissonBinomial_binomial_le`: the bound for
  the Poisson binomial law.
* `ehmConst_le`, `one_sub_pow_sub_pow_le`, `ehmConst_le_min`: the constant is at most
  `min (1 / ((n + 1) π (1 - π))) 1`.
* `sum_sq_eq_sub_variance`, `one_sub_variance_div`, `tvDist_poissonBinomial_binomial_le_variance`:
  the spread `∑ᵢ (qᵢ - π)² = nπ(1 - π) - Var S` and the bound through the variance.
* `sum_sq_le_mul_tvDist`: the lower bound.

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

/-! ### The bound for real success probabilities -/

section General

variable {ι : Type*} [Fintype ι] {p : ι → ℝ}

/-- **Ehm's bound, one side** (Ehm 1991, Theorem 1): if every `pᵢ ∈ [0, 1]`, `nπ = ∑ᵢ pᵢ` with
`0 < π < 1`, then for every set `A ⊆ {0, …, n}`,
`∑_{k ∈ A} (P(k) - b(k)) ≤ (1 - π^{n + 1} - (1 - π)^{n + 1}) / ((n + 1) π (1 - π)) ∑ᵢ (pᵢ - π)²`,
`P` the Poisson binomial mass and `b` the mass of `Bin(n, π)`. -/
theorem sum_coeff_sub_binomialMass_le (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {π : ℝ}
    (hπ : ∑ i, p i = Fintype.card ι * π) (h0 : 0 < π) (h1 : π < 1) {A : Finset ℕ}
    (hA : A ⊆ range (Fintype.card ι + 1)) :
    ∑ a ∈ A, ((trialPoly p univ).coeff a - binomialMass (Fintype.card ι) π a) ≤
      ehmConst (Fintype.card ι) π * ∑ i, (p i - π) ^ 2 := by
  classical
  set n := Fintype.card ι
  have hP1 : ∑ k ∈ range (n + 1), (trialPoly p univ).coeff k = 1 :=
    sum_coeff_trialPoly p univ (by rw [card_univ]; omega)
  have hper : ∀ a ∈ A, (trialPoly p univ).coeff a - binomialMass n π a =
      ∑ j ∈ range (n + 1), steinWeight p π j *
        (steinSolution n π a (j + 2) - steinSolution n π a (j + 1)) := by
    intro a haA
    have ha : a ≤ n := Nat.lt_succ_iff.1 (mem_range.1 (hA haA))
    rw [← sum_coeff_mul_stein p π hπ (steinSolution n π a)]
    rw [sum_congr rfl fun k hk => by
      rw [steinSolution_spec h0 h1 ha (Nat.lt_succ_iff.1 (mem_range.1 hk))]]
    have hP1' : ∑ i ∈ range (Fintype.card ι + 1), (trialPoly p univ).coeff i = 1 := hP1
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, ← sum_mul, hP1', one_mul]
    rw [sum_ite_eq' (range (n + 1)) a]
    simp only [mem_range.2 (Nat.lt_succ_of_le ha), ↓reduceIte]
  have hc := ehmConst_nonneg (n := n) h0 h1
  have hinner : ∀ j, ∑ a ∈ A, (steinSolution n π a (j + 2) - steinSolution n π a (j + 1)) ≤
      ehmConst n π := fun j => by
    calc ∑ a ∈ A, (steinSolution n π a (j + 2) - steinSolution n π a (j + 1))
        ≤ ∑ a ∈ A, (if a = j + 1 then ehmConst n π else 0) := sum_le_sum fun a ha =>
          steinSolution_sub_le h0 h1 (Nat.lt_succ_iff.1 (mem_range.1 (hA ha))) j
      _ ≤ ehmConst n π := by
          rw [sum_ite_eq']; split_ifs <;> linarith
  rw [sum_congr rfl hper, sum_comm, ← sum_steinWeight p hπ, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sum, mul_comm (ehmConst n π)]
  exact mul_le_mul_of_nonneg_left (hinner j) (steinWeight_nonneg hp hπ j)

end General

/-! ### The Poisson binomial law -/

variable {n : ℕ}

/-- The mean success probability `(∑ᵢ qᵢ) / n` as a point of `[0, 1]`. -/
noncomputable def meanProb (q : Fin n → I) : I :=
  ⟨(∑ i, (q i : ℝ)) / n, by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · refine ⟨div_nonneg (sum_nonneg fun i _ => (q i).2.1) (Nat.cast_nonneg _), ?_⟩
      rw [div_le_one (by exact_mod_cast hn)]
      calc ∑ i, (q i : ℝ) ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ => (q i).2.2
        _ = n := by simp⟩

theorem sum_eq_mul_meanProb (q : Fin n → I) : ∑ i, (q i : ℝ) = n * (meanProb q : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · change _ = (n : ℝ) * ((∑ i, (q i : ℝ)) / n)
    field_simp

theorem poissonBinomial_real_eq_coeff (q : Fin n → I) (k : ℕ) :
    (poissonBinomial q).real {k} = (trialPoly (fun i => (q i : ℝ)) univ).coeff k :=
  (measureReal_poissonBinomial_singleton q k).1

theorem binomial_real_eq_binomialMass (θ : I) (k : ℕ) :
    Bin(n, θ).real {k} = binomialMass n θ k := by
  rw [binomial_real_singleton, binomialMass]

/-- Total variation between the Poisson binomial law and a binomial law with the same number of
trials is the finite sum `∑_{k ≤ n} |P(k) - Bin(n, θ)(k)|`. -/
theorem tvDist_poissonBinomial_binomial_eq (q : Fin n → I) (θ : I) :
    tvDist (poissonBinomial q) Bin(n, θ) =
      ∑ k ∈ range (n + 1), |(poissonBinomial q).real {k} - Bin(n, θ).real {k}| := by
  rw [(tvDist_eq_tsum_abs_measureReal_singleton _ _).2]
  refine tsum_eq_sum fun k hk => ?_
  have hk' : n < k := by simpa using hk
  rw [poissonBinomial_real_eq_coeff, binomial_real_eq_binomialMass,
    coeff_trialPoly_of_lt _ _ (by rw [card_univ, Fintype.card_fin]; exact hk'),
    binomialMass_of_lt hk', sub_self, abs_zero]

/-- With mean success probability `0` or `1`, every success probability equals the mean. -/
theorem eq_meanProb_of_not_mem_Ioo (q : Fin n → I)
    (h : ¬ (0 < (meanProb q : ℝ) ∧ (meanProb q : ℝ) < 1)) (i : Fin n) : q i = meanProb q := by
  have hs := sum_eq_mul_meanProb q
  have hθ0 := (meanProb q).2.1
  have hθ1 := (meanProb q).2.2
  rcases not_and_or.1 h with h | h
  · have hθ : (meanProb q : ℝ) = 0 := by linarith [not_lt.1 h]
    rw [hθ, mul_zero] at hs
    have := (sum_eq_zero_iff_of_nonneg fun i _ => (q i).2.1).1 hs i (mem_univ i)
    exact Subtype.ext (this.trans hθ.symm)
  · have hθ : (meanProb q : ℝ) = 1 := by linarith [not_lt.1 h]
    rw [hθ, mul_one] at hs
    have hs' : ∑ i, (1 - (q i : ℝ)) = 0 := by simp [sum_sub_distrib, hs]
    have := (sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (q i).2.2).1 hs' i (mem_univ i)
    exact Subtype.ext (by rw [hθ]; linarith)

/-- **Ehm's bound for sets** (Ehm 1991, Theorem 1): with `π = (∑ᵢ qᵢ) / n`, for every finite set
`A` of counts, `|P(A) - Bin(n, π)(A)| ≤ (1 - π^{n + 1} - (1 - π)^{n + 1}) / ((n + 1) π (1 - π))
∑ᵢ (qᵢ - π)²`. -/
theorem abs_sum_poissonBinomial_sub_binomial_le (q : Fin n → I) (A : Finset ℕ) :
    |∑ k ∈ A, ((poissonBinomial q).real {k} - Bin(n, meanProb q).real {k})| ≤
      ehmConst n (meanProb q) * ∑ i, ((q i : ℝ) - meanProb q) ^ 2 := by
  set θ := meanProb q
  by_cases hθ : 0 < (θ : ℝ) ∧ (θ : ℝ) < 1
  swap
  · have hq : q = fun _ => θ := funext (eq_meanProb_of_not_mem_Ioo q hθ)
    have hD : ∑ i, ((q i : ℝ) - θ) ^ 2 = 0 := by simp [hq]
    rw [hD, mul_zero, hq, poissonBinomial_const]
    simp
  set d := fun k => (poissonBinomial q).real {k} - Bin(n, θ).real {k}
  have hd : ∀ k, d k = (trialPoly (fun i => (q i : ℝ)) univ).coeff k - binomialMass n θ k :=
    fun k => by simp only [d, poissonBinomial_real_eq_coeff, binomial_real_eq_binomialMass]
  have hp : ∀ i, 0 ≤ (q i : ℝ) ∧ (q i : ℝ) ≤ 1 := fun i => ⟨(q i).2.1, (q i).2.2⟩
  have hπ : ∑ i, (q i : ℝ) = Fintype.card (Fin n) * (θ : ℝ) := by
    rw [Fintype.card_fin]; exact sum_eq_mul_meanProb q
  have hcore : ∀ B ⊆ range (n + 1), ∑ k ∈ B, d k ≤
      ehmConst n θ * ∑ i, ((q i : ℝ) - θ) ^ 2 := fun B hB => by
    simp only [hd]
    have := sum_coeff_sub_binomialMass_le hp hπ hθ.1 hθ.2 (A := B)
      (by rw [Fintype.card_fin]; exact hB)
    simpa only [Fintype.card_fin] using this
  have hzero : ∀ k, n < k → d k = 0 := fun k hk => by
    rw [hd, coeff_trialPoly_of_lt _ _ (by rw [card_univ, Fintype.card_fin]; exact hk),
      binomialMass_of_lt hk, sub_self]
  have htot : ∑ k ∈ range (n + 1), d k = 0 := by
    simp only [hd, sum_sub_distrib, sum_binomialMass]
    rw [sum_coeff_trialPoly _ _ (by rw [card_univ, Fintype.card_fin]; omega), sub_self]
  set A' := A.filter (· ≤ n)
  have hA' : A' ⊆ range (n + 1) := fun k hk =>
    mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hk).2)
  have hAA' : ∑ k ∈ A, d k = ∑ k ∈ A', d k := by
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rfl
    · exact hzero k (by omega)
  have hcompl : ∑ k ∈ A', d k + ∑ k ∈ range (n + 1) \ A', d k = 0 := by
    rw [add_comm, sum_sdiff hA', htot]
  rw [hAA', abs_le]
  constructor
  · linarith [hcore (range (n + 1) \ A') sdiff_subset]
  · exact hcore _ hA'

/-- **Ehm's bound in total variation** (Ehm 1991, Theorem 1): with `π = (∑ᵢ qᵢ) / n`,
`tvDist (P, Bin(n, π)) ≤ 2 (1 - π^{n + 1} - (1 - π)^{n + 1}) / ((n + 1) π (1 - π))
∑ᵢ (qᵢ - π)²`, where `tvDist` is the full `ℓ¹` distance `∑ₖ |P(k) - Bin(n, π)(k)|`, twice the
supremum distance over sets. -/
theorem tvDist_poissonBinomial_binomial_le (q : Fin n → I) :
    tvDist (poissonBinomial q) Bin(n, meanProb q) ≤
      2 * ehmConst n (meanProb q) * ∑ i, ((q i : ℝ) - meanProb q) ^ 2 := by
  set θ := meanProb q
  set d := fun k => (poissonBinomial q).real {k} - Bin(n, θ).real {k}
  have hzero : ∀ k, n < k → d k = 0 := fun k hk => by
    simp only [d, poissonBinomial_real_eq_coeff, binomial_real_eq_binomialMass]
    rw [coeff_trialPoly_of_lt _ _ (by rw [card_univ, Fintype.card_fin]; exact hk),
      binomialMass_of_lt hk, sub_self]
  have htot : ∑ k ∈ range (n + 1), d k = 0 := by
    simp only [d, poissonBinomial_real_eq_coeff, binomial_real_eq_binomialMass,
      sum_sub_distrib, sum_binomialMass]
    rw [sum_coeff_trialPoly _ _ (by rw [card_univ, Fintype.card_fin]; omega), sub_self]
  have htv : tvDist (poissonBinomial q) Bin(n, θ) = ∑ k ∈ range (n + 1), |d k| := by
    rw [(tvDist_eq_tsum_abs_measureReal_singleton _ _).2]
    exact tsum_eq_sum fun k hk => by
      have := hzero k (by simpa using hk)
      simp only [d] at this
      rw [this, abs_zero]
  set Ap := (range (n + 1)).filter (fun k => 0 ≤ d k)
  have hsplit : ∑ k ∈ range (n + 1), |d k| = 2 * ∑ k ∈ Ap, d k := by
    rw [← sum_filter_add_sum_filter_not (range (n + 1)) (fun k => 0 ≤ d k)] at htot ⊢
    have h1 : ∑ k ∈ Ap, |d k| = ∑ k ∈ Ap, d k :=
      sum_congr rfl fun k hk => abs_of_nonneg (mem_filter.1 hk).2
    have h2 : ∑ k ∈ (range (n + 1)).filter (fun k => ¬ 0 ≤ d k), |d k| =
        -∑ k ∈ (range (n + 1)).filter (fun k => ¬ 0 ≤ d k), d k := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun k hk => abs_of_neg (not_le.1 (mem_filter.1 hk).2)
    rw [h1, h2]
    linarith
  rw [htv, hsplit, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact (le_abs_self _).trans (abs_sum_poissonBinomial_sub_binomial_le q Ap)

/-- `(1 - π^{n + 1} - (1 - π)^{n + 1}) / ((n + 1) π (1 - π)) ≤ 1 / ((n + 1) π (1 - π))` for
`π ∈ [0, 1]`. -/
theorem ehmConst_le {π : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) :
    ehmConst n π ≤ 1 / ((n + 1) * π * (1 - π)) := by
  have : 0 ≤ (n + 1 : ℝ) * π * (1 - π) := by
    have : 0 ≤ 1 - π := by linarith
    positivity
  unfold ehmConst
  apply div_le_div_of_nonneg_right _ this
  have := pow_nonneg h0 (n + 1)
  have := pow_nonneg (sub_nonneg.2 h1) (n + 1)
  linarith

/-- **A lower bound through the Stein identity**: with `π = (∑ᵢ qᵢ) / n`,
`∑ᵢ (qᵢ - π)² ≤ n² tvDist (P, Bin(n, π))`. Proof: the test function `g(x) = x - nπ` gives
`E[π (n - S) g(S + 1) - (1 - π) S g(S)] = ∑ᵢ (qᵢ - π)²` under the Poisson binomial law, `0` under
the binomial law, and the integrand is bounded by `n²` on `{0, …, n}`. -/
theorem sum_sq_le_mul_tvDist (q : Fin n → I) :
    ∑ i, ((q i : ℝ) - meanProb q) ^ 2 ≤
      (n : ℝ) ^ 2 * tvDist (poissonBinomial q) Bin(n, meanProb q) := by
  set θ := meanProb q
  have hθ0 := θ.2.1
  have hθ1 := θ.2.2
  set g : ℕ → ℝ := fun x => x - n * θ
  set Ag : ℕ → ℝ := fun k => θ * (n - k) * g (k + 1) - (1 - θ) * k * g k
  have hπ : ∑ i, (q i : ℝ) = Fintype.card (Fin n) * (θ : ℝ) := by
    rw [Fintype.card_fin]; exact sum_eq_mul_meanProb q
  have hπc : ∑ _i : Fin n, (θ : ℝ) = Fintype.card (Fin n) * (θ : ℝ) := by simp
  have hstein := sum_coeff_mul_stein (fun i => (q i : ℝ)) θ hπ g
  have hsteinc := sum_coeff_mul_stein (fun _ : Fin n => (θ : ℝ)) θ hπc g
  have hg : ∀ j, g (j + 2) - g (j + 1) = 1 := fun j => by simp only [g]; push_cast; ring
  simp only [hg, mul_one, Fintype.card_fin] at hstein hsteinc
  have hD1 := sum_steinWeight (fun i => (q i : ℝ)) hπ
  have hD2 := sum_steinWeight (fun _ : Fin n => (θ : ℝ)) hπc
  simp only [Fintype.card_fin] at hD1 hD2
  rw [hD1] at hstein
  rw [hD2] at hsteinc
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
    at hsteinc
  have hmass : ∀ k, (trialPoly (fun _ : Fin n => (θ : ℝ)) univ).coeff k = Bin(n, θ).real {k} :=
    fun k => by
      rw [← poissonBinomial_const, poissonBinomial_real_eq_coeff]
  have hbound : ∀ k ∈ range (n + 1), |Ag k| ≤ (n : ℝ) ^ 2 := fun k hk => by
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hk)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    have he : Ag k = θ * (n - k) - (k - n * θ) ^ 2 := by simp only [Ag, g]; push_cast; ring
    rw [he, abs_le]
    constructor <;> nlinarith [mul_nonneg hθ0 (sub_nonneg.2 hkn), mul_nonneg hθ0 hk0,
      mul_nonneg (sub_nonneg.2 hθ1) hk0, mul_le_mul_of_nonneg_left hθ1 (Nat.cast_nonneg n)]
  have hzero : ∀ k, n < k →
      (poissonBinomial q).real {k} - Bin(n, θ).real {k} = 0 := fun k hk => by
    rw [poissonBinomial_real_eq_coeff, binomial_real_eq_binomialMass,
      coeff_trialPoly_of_lt _ _ (by rw [card_univ, Fintype.card_fin]; exact hk),
      binomialMass_of_lt hk, sub_self]
  have htv : tvDist (poissonBinomial q) Bin(n, θ) =
      ∑ k ∈ range (n + 1), |(poissonBinomial q).real {k} - Bin(n, θ).real {k}| := by
    rw [(tvDist_eq_tsum_abs_measureReal_singleton _ _).2]
    exact tsum_eq_sum fun k hk => by rw [hzero k (by simpa using hk), abs_zero]
  have hD : ∑ i, ((q i : ℝ) - θ) ^ 2 = ∑ k ∈ range (n + 1),
      ((poissonBinomial q).real {k} - Bin(n, θ).real {k}) * Ag k := by
    simp only [sub_mul, sum_sub_distrib, poissonBinomial_real_eq_coeff, ← hmass]
    rw [← hstein, hsteinc, sub_zero]
  rw [hD, htv, mul_sum]
  refine sum_le_sum fun k hk => ?_
  calc ((poissonBinomial q).real {k} - Bin(n, θ).real {k}) * Ag k
      ≤ |((poissonBinomial q).real {k} - Bin(n, θ).real {k}) * Ag k| := le_abs_self _
    _ = |(poissonBinomial q).real {k} - Bin(n, θ).real {k}| * |Ag k| := abs_mul _ _
    _ ≤ |(poissonBinomial q).real {k} - Bin(n, θ).real {k}| * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (hbound k hk) (abs_nonneg _)
    _ = (n : ℝ) ^ 2 * |(poissonBinomial q).real {k} - Bin(n, θ).real {k}| := mul_comm _ _

/-! ### The bound through the variance -/

/-- **The spread of the success probabilities through the variance** (Ehm 1991, identity (3)):
`∑ᵢ (qᵢ - π)² = nπ(1 - π) - Var S`. -/
theorem sum_sq_eq_sub_variance (q : Fin n → I) :
    ∑ i, ((q i : ℝ) - meanProb q) ^ 2 = n * meanProb q * (1 - meanProb q) -
      variance (fun k : ℕ => (k : ℝ)) (poissonBinomial q) := by
  rw [(integral_variance_poissonBinomial q).2]
  have hs := sum_eq_mul_meanProb q
  set θ : ℝ := (meanProb q : ℝ)
  have e1 : ∑ i, ((q i : ℝ) - θ) ^ 2 = ∑ i, ((q i : ℝ) ^ 2 - 2 * θ * q i + θ ^ 2) :=
    sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (q i : ℝ) * (1 - q i) = ∑ i, (q i : ℝ) - ∑ i, (q i : ℝ) ^ 2 := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, e2, hs]
  ring

/-- **The Poisson form of the identity** (Ehm 1991, identity (5)): with `λ = nπ ≠ 0`,
`1 - Var S / λ = π + ∑ᵢ (qᵢ - π)² / λ`. -/
theorem one_sub_variance_div (q : Fin n → I) (hlam : (n : ℝ) * meanProb q ≠ 0) :
    1 - variance (fun k : ℕ => (k : ℝ)) (poissonBinomial q) / (n * meanProb q) =
      meanProb q + (∑ i, ((q i : ℝ) - meanProb q) ^ 2) / (n * meanProb q) := by
  have hn := left_ne_zero_of_mul hlam
  have hθ := right_ne_zero_of_mul hlam
  rw [sum_sq_eq_sub_variance]
  field_simp
  ring

/-- **The bound through the variance** (Ehm 1991, Corollary 1, upper bound): for `0 < π < 1`,
`tvDist (P, Bin(n, π)) ≤ 2 (n / (n + 1)) (1 - π^{n + 1} - (1 - π)^{n + 1}) r` with
`r = 1 - Var S / (nπ(1 - π))`. -/
theorem tvDist_poissonBinomial_binomial_le_variance (q : Fin n → I)
    (h0 : 0 < (meanProb q : ℝ)) (h1 : (meanProb q : ℝ) < 1) :
    tvDist (poissonBinomial q) Bin(n, meanProb q) ≤
      2 * (n / (n + 1)) * (1 - (meanProb q : ℝ) ^ (n + 1) - (1 - meanProb q) ^ (n + 1)) *
        (1 - variance (fun k : ℕ => (k : ℝ)) (poissonBinomial q) /
          (n * meanProb q * (1 - meanProb q))) := by
  have hn : (n : ℝ) ≠ 0 := by
    rintro hn
    have := sum_eq_mul_meanProb q
    have hn0 : n = 0 := by exact_mod_cast hn
    subst hn0
    have : (meanProb q : ℝ) = 0 := by
      change (∑ i, (q i : ℝ)) / ((0 : ℕ) : ℝ) = 0
      simp
    linarith
  have hq : 1 - (meanProb q : ℝ) ≠ 0 := by linarith
  have h := tvDist_poissonBinomial_binomial_le q
  rw [sum_sq_eq_sub_variance] at h
  convert h using 1
  unfold ehmConst
  field_simp

/-- **The constant of the bound is at most one** (Ehm 1991, Lemma 2):
`1 - π^{n + 1} - (1 - π)^{n + 1} ≤ (n + 1) π (1 - π)` for `π ∈ [0, 1]`. -/
theorem one_sub_pow_sub_pow_le {π : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) (n : ℕ) :
    1 - π ^ (n + 1) - (1 - π) ^ (n + 1) ≤ (n + 1) * π * (1 - π) := by
  have hq0 : 0 ≤ 1 - π := by linarith
  have hpq := mul_nonneg h0 hq0
  induction n with
  | zero => norm_num; nlinarith
  | succ n ih =>
    have e : 1 - π ^ (n + 1 + 1) - (1 - π) ^ (n + 1 + 1) = (1 - π ^ (n + 1) - (1 - π) ^ (n + 1)) +
        π * (1 - π) * (π ^ n + (1 - π) ^ n) := by ring
    rw [e]
    push_cast at ih ⊢
    rcases n with _ | m
    · norm_num at ih ⊢; nlinarith
    · have hp : π ^ (m + 1) ≤ π := pow_le_of_le_one h0 h1 (by omega)
      have hq : (1 - π) ^ (m + 1) ≤ 1 - π := pow_le_of_le_one hq0 (by linarith) (by omega)
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add hp hq) hpq]

/-- **Comparison of the two constants** (Ehm 1991, Lemma 2): for `0 < π < 1`,
`(1 - π^{n + 1} - (1 - π)^{n + 1}) / ((n + 1) π (1 - π)) ≤ min (1 / ((n + 1) π (1 - π))) 1`. -/
theorem ehmConst_le_min {π : ℝ} (h0 : 0 < π) (h1 : π < 1) :
    ehmConst n π ≤ min (1 / ((n + 1) * π * (1 - π))) 1 := by
  have hpos : 0 < (n + 1 : ℝ) * π * (1 - π) := by
    have : 0 < 1 - π := by linarith
    positivity
  refine le_min (ehmConst_le h0.le h1.le) ?_
  unfold ehmConst
  rw [div_le_one hpos]
  exact one_sub_pow_sub_pow_le h0.le h1.le n

end PoissonBinomial

end CausalInference
