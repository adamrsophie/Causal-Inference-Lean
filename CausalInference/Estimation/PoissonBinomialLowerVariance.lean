/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialLowerBound

/-!
# Binomial approximation through the variance

Let `P` be the Poisson binomial law of `n` trials with success probabilities `qᵢ`, mean success
probability `π ∈ (0, 1)`, `c = 1 - π^{n + 1} - (1 - π)^{n + 1}` and
`r = 1 - Var S / (nπ(1 - π))`. Write `d = tvDist / 2` for the supremum distance over sets
(`tvDist` is the full `ℓ¹` distance).

* **Both bounds through the variance** (Ehm 1991, Corollary 1):
  `(1/43232) c r ≤ d(P, Bin(n, π)) ≤ (n/(n + 1)) c r`.
* **The factor controls the variance ratio**: `r ≤ 4c`, from `∑ᵢ (qᵢ - π)² ≤ (nπ)²` and
  `c ≥ nπ / (1 + nπ)` for `π ≤ 1/2` (and the same with `1 - π`). Hence `r² ≤ 345856 tvDist`.
* **The criterion** (Ehm 1991, Corollary 2): for a sequence of Poisson binomial laws with mean
  success probabilities in `(0, 1)`, `tvDist (P_m, Bin(n_m, π_m)) → 0` if and only if
  `Var S_m / (n_m π_m (1 - π_m)) → 1`. No further hypothesis is needed.
* **Two trials** (Ehm 1991, Remark 2): for `n = 2` the total variation is `(q₁ - q₂)²`, equal to
  the upper bound `2 c (n + 1)⁻¹ (π(1 - π))⁻¹ ∑ᵢ (qᵢ - π)²`, whose constant is `1`.

## Main results

* `mul_le_half_tvDist_and_half_tvDist_le`: Corollary 1.
* `sum_sq_le_sq_mul`, `div_one_add_le_one_sub_pow_sub_pow`, `one_sub_variance_div_le`:
  `r ≤ 4c`.
* `sq_one_sub_variance_div_le_mul_tvDist`, `tendsto_tvDist_zero_iff`: Corollary 2.
* `ehmConst_two`, `tvDist_two_eq`, `tvDist_two_eq_bound`: Remark 2.

## References

* W. Ehm, *Binomial approximation to the Poisson binomial distribution*, Statistics &
  Probability Letters 11 (1991), 7-16.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

namespace CausalInference

namespace PoissonBinomial

open NetworkMetaRegression

variable {n : ℕ}

theorem pos_of_meanProb_pos (q : Fin n → I) (h0 : 0 < (meanProb q : ℝ)) : (0 : ℝ) < n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : (meanProb q : ℝ) = 0 := by
      change (∑ i, (q i : ℝ)) / ((0 : ℕ) : ℝ) = 0; simp
    linarith
  · exact_mod_cast hn

theorem tvDist_poissonBinomial_binomial_nonneg (q : Fin n → I) (θ : I) :
    0 ≤ tvDist (poissonBinomial q) Bin(n, θ) := by
  rw [tvDist_poissonBinomial_binomial_eq]; exact sum_nonneg fun k _ => abs_nonneg _

/-- The spread is `x r`: `∑ᵢ (qᵢ - π)² = nπ(1 - π) (1 - Var S / (nπ(1 - π)))`. -/
theorem sum_sq_eq_mul_one_sub_variance_div (q : Fin n → I) (h0 : 0 < (meanProb q : ℝ))
    (h1 : (meanProb q : ℝ) < 1) :
    ∑ i, ((q i : ℝ) - meanProb q) ^ 2 = n * meanProb q * (1 - meanProb q) *
      (1 - variance (fun k : ℕ => (k : ℝ)) (poissonBinomial q) /
        (n * meanProb q * (1 - meanProb q))) := by
  have hn := pos_of_meanProb_pos q h0
  have hx : (n : ℝ) * meanProb q * (1 - meanProb q) ≠ 0 :=
    (mul_pos (mul_pos hn h0) (by linarith)).ne'
  rw [sum_sq_eq_sub_variance]
  field_simp

/-- **Corollary 1 of Ehm (1991)**: for `0 < π < 1`, with `c = 1 - π^{n + 1} - (1 - π)^{n + 1}`,
`r = 1 - Var S / (nπ(1 - π))` and `d = tvDist / 2`,
`(1/43232) c r ≤ d(P, Bin(n, π)) ≤ (n/(n + 1)) c r`. -/
theorem mul_le_half_tvDist_and_half_tvDist_le (q : Fin n → I) (h0 : 0 < (meanProb q : ℝ))
    (h1 : (meanProb q : ℝ) < 1) :
    1 / 43232 * (1 - (meanProb q : ℝ) ^ (n + 1) - (1 - meanProb q) ^ (n + 1)) *
        (1 - variance (fun k : ℕ => (k : ℝ)) (poissonBinomial q) /
          (n * meanProb q * (1 - meanProb q))) ≤
      tvDist (poissonBinomial q) Bin(n, meanProb q) / 2 ∧
    tvDist (poissonBinomial q) Bin(n, meanProb q) / 2 ≤
      n / (n + 1) * (1 - (meanProb q : ℝ) ^ (n + 1) - (1 - meanProb q) ^ (n + 1)) *
        (1 - variance (fun k : ℕ => (k : ℝ)) (poissonBinomial q) /
          (n * meanProb q * (1 - meanProb q))) := by
  set θ := meanProb q
  set r := 1 - variance (fun k : ℕ => (k : ℝ)) (poissonBinomial q) / (n * θ * (1 - θ))
  set c := 1 - (θ : ℝ) ^ (n + 1) - (1 - θ) ^ (n + 1)
  refine ⟨?_, ?_⟩
  · have hn := pos_of_meanProb_pos q h0
    have hn1 : (1 : ℝ) ≤ n := by
      have : 0 < n := by exact_mod_cast hn
      exact_mod_cast this
    set x : ℝ := n * θ * (1 - θ)
    have hx : 0 < x := mul_pos (mul_pos hn h0) (by linarith)
    have hD := sum_sq_eq_mul_one_sub_variance_div q h0 h1
    have hD0 : 0 ≤ ∑ i, ((q i : ℝ) - θ) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    have hr0 : 0 ≤ r := by
      by_contra h
      have : x * r < 0 := mul_neg_of_pos_of_neg hx (not_le.1 h)
      linarith
    have hc1 : c ≤ 1 := by
      have := pow_nonneg h0.le (n + 1)
      have := pow_nonneg (show (0 : ℝ) ≤ 1 - θ by linarith) (n + 1)
      simp only [c]; linarith
    have hc2 : c ≤ 2 * x := by
      have h := one_sub_pow_sub_pow_le h0.le h1.le n
      have : ((n : ℝ) + 1) * θ * (1 - θ) ≤ 2 * x := by
        simp only [x]; nlinarith [mul_pos h0 (show (0 : ℝ) < 1 - θ by linarith)]
      linarith
    have hc : c ≤ 4 * x / (x + 1) := by
      rw [le_div_iff₀ (by linarith)]
      rcases le_total x 1 with h | h <;> nlinarith
    have hlow := sum_sq_le_mul_tvDist_lower q
    have htv0 := tvDist_poissonBinomial_binomial_nonneg q θ
    rw [hD] at hlow
    have key : c * r ≤ 4 * 5404 * tvDist (poissonBinomial q) Bin(n, θ) := by
      have h1' : c * r ≤ 4 * x / (x + 1) * r := mul_le_mul_of_nonneg_right hc hr0
      have h2' : 4 * x / (x + 1) * r = 4 * (x * r) / (x + 1) := by ring
      have h3' : x * r / (x + 1) ≤ 5404 * tvDist (poissonBinomial q) Bin(n, θ) := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have h4' : 4 * (x * r) / (x + 1) = 4 * (x * r / (x + 1)) := by ring
      linarith
    linarith
  · have h := tvDist_poissonBinomial_binomial_le_variance q h0 h1
    linarith

/-! ### The variance ratio is controlled by the factor -/

/-- `∑ᵢ (qᵢ - π)² ≤ (∑ᵢ qᵢ)²` for nonnegative `qᵢ`. -/
theorem sum_sq_le_sq_mul (q : Fin n → I) :
    ∑ i, ((q i : ℝ) - meanProb q) ^ 2 ≤ ((n : ℝ) * meanProb q) ^ 2 := by
  have hs := sum_eq_mul_meanProb q
  have e : ∑ i, ((q i : ℝ) - meanProb q) ^ 2 =
      ∑ i, (q i : ℝ) ^ 2 - n * (meanProb q : ℝ) ^ 2 := by
    have e1 : ∑ i, ((q i : ℝ) - meanProb q) ^ 2 = ∑ i, (q i : ℝ) ^ 2 -
        2 * meanProb q * ∑ i, (q i : ℝ) + n * (meanProb q : ℝ) ^ 2 := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [mul_sum]
      congr 2
      exact sum_congr rfl fun i _ => by ring
    rw [e1, hs]; ring
  have h := sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun i => (q i : ℝ))
    fun i _ => (q i).2.1
  rw [hs] at h
  have : 0 ≤ (n : ℝ) * (meanProb q : ℝ) ^ 2 := by positivity
  linarith

/-- For `0 ≤ t ≤ 1/2`, `1 - t^{n + 1} - (1 - t)^{n + 1} ≥ nt / (1 + nt)`: from
`t^{n + 1} ≤ t (1 - t)^n` and `(1 - t)^n (1 + nt) ≤ (1 - t²)^n ≤ 1`. -/
theorem div_one_add_le_one_sub_pow_sub_pow {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) (n : ℕ) :
    n * t / (1 + n * t) ≤ 1 - t ^ (n + 1) - (1 - t) ^ (n + 1) := by
  have hq : 0 ≤ 1 - t := by linarith
  have hpow : t ^ (n + 1) ≤ t * (1 - t) ^ n := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (by linarith) n) h0
  have hsum : t ^ (n + 1) + (1 - t) ^ (n + 1) ≤ (1 - t) ^ n := by
    rw [pow_succ (1 - t)]; nlinarith
  have hB : (1 - t) ^ n * (1 + n * t) ≤ 1 := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ t by linarith) n
    have h2 : (1 - t) ^ n * (1 + t) ^ n ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    nlinarith [pow_nonneg hq n]
  have hpos : 0 < 1 + n * t := by positivity
  rw [div_le_iff₀ hpos]
  nlinarith [pow_nonneg hq n]

/-- **The variance ratio is controlled by the factor** (the claim following Corollary 1 of Ehm
1991): for `0 < π < 1`, `1 - Var S / (nπ(1 - π)) ≤ 4 (1 - π^{n + 1} - (1 - π)^{n + 1})`; so the
factor tending to `0` forces `Var S / (nπ(1 - π))` to tend to `1`. -/
theorem one_sub_variance_div_le (q : Fin n → I) (h0 : 0 < (meanProb q : ℝ))
    (h1 : (meanProb q : ℝ) < 1) :
    1 - variance (fun k : ℕ => (k : ℝ)) (poissonBinomial q) /
        (n * meanProb q * (1 - meanProb q)) ≤
      4 * (1 - (meanProb q : ℝ) ^ (n + 1) - (1 - meanProb q) ^ (n + 1)) := by
  set θ := meanProb q
  have hn := pos_of_meanProb_pos q h0
  set x : ℝ := n * θ * (1 - θ)
  have hx : 0 < x := mul_pos (mul_pos hn h0) (by linarith)
  set r := 1 - variance (fun k : ℕ => (k : ℝ)) (poissonBinomial q) / x
  have hD := sum_sq_eq_mul_one_sub_variance_div q h0 h1
  have hvar : 0 ≤ variance (fun k : ℕ => (k : ℝ)) (poissonBinomial q) := variance_nonneg _ _
  have hr1 : r ≤ 1 := by
    have : 0 ≤ variance (fun k : ℕ => (k : ℝ)) (poissonBinomial q) / x := div_nonneg hvar hx.le
    simp only [r]; linarith
  -- `D ≤ (nπ)²` and `D ≤ (n(1 - π))²`
  have hD1 := sum_sq_le_sq_mul q
  have hD2 : ∑ i, ((q i : ℝ) - θ) ^ 2 ≤ ((n : ℝ) * (1 - θ)) ^ 2 := by
    have hσ := sum_sq_le_sq_mul (fun i => σ (q i))
    have hm : (meanProb (fun i => σ (q i)) : ℝ) = 1 - θ := by
      change (∑ i, (1 - (q i : ℝ))) / n = 1 - (∑ i, (q i : ℝ)) / n
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp
    rw [hm] at hσ
    have e : ∑ i, ((σ (q i) : ℝ) - (1 - θ)) ^ 2 = ∑ i, ((q i : ℝ) - θ) ^ 2 :=
      sum_congr rfl fun i _ => by rw [unitInterval.coe_symm_eq]; ring
    rwa [e] at hσ
  rw [hD] at hD1 hD2
  have hc : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → x * r ≤ (n * t) ^ 2 →
      1 - t ^ (n + 1) - (1 - t) ^ (n + 1) = 1 - (θ : ℝ) ^ (n + 1) - (1 - θ) ^ (n + 1) →
      n * t ≤ 2 * x → r ≤ 4 * (1 - (θ : ℝ) ^ (n + 1) - (1 - θ) ^ (n + 1)) := by
    intro t ht0 ht1 hxr hsym hnt
    rw [← hsym]
    have hlow := div_one_add_le_one_sub_pow_sub_pow ht0.le ht1 n
    set a := (n : ℝ) * t
    have ha : 0 < a := mul_pos hn ht0
    -- `r ≤ 2a` and `r ≤ 1`
    have hr2 : r ≤ 2 * a := by
      have : x * r ≤ a * (2 * x) := by nlinarith
      nlinarith
    have : r ≤ 4 * (a / (1 + a)) := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      rcases le_total a (1 / 2) with h | h <;> nlinarith
    linarith
  rcases le_total (θ : ℝ) (1 / 2) with hθ | hθ
  · refine hc θ h0 hθ hD1 rfl ?_
    simp only [x]; nlinarith
  · refine hc (1 - θ) (by linarith) (by linarith) hD2 (by ring_nf) ?_
    simp only [x]; nlinarith

/-- **The squared variance defect is bounded by the total variation**: for `0 < π < 1`,
`(1 - Var S / (nπ(1 - π)))² ≤ 345856 tvDist (P, Bin(n, π))`. -/
theorem sq_one_sub_variance_div_le_mul_tvDist (q : Fin n → I) (h0 : 0 < (meanProb q : ℝ))
    (h1 : (meanProb q : ℝ) < 1) :
    (1 - variance (fun k : ℕ => (k : ℝ)) (poissonBinomial q) /
        (n * meanProb q * (1 - meanProb q))) ^ 2 ≤
      345856 * tvDist (poissonBinomial q) Bin(n, meanProb q) := by
  have hlow := (mul_le_half_tvDist_and_half_tvDist_le q h0 h1).1
  have hrc := one_sub_variance_div_le q h0 h1
  set r := 1 - variance (fun k : ℕ => (k : ℝ)) (poissonBinomial q) /
    (n * meanProb q * (1 - meanProb q))
  set c := 1 - (meanProb q : ℝ) ^ (n + 1) - (1 - meanProb q) ^ (n + 1)
  have hn := pos_of_meanProb_pos q h0
  have hx : 0 < (n : ℝ) * meanProb q * (1 - meanProb q) := mul_pos (mul_pos hn h0) (by linarith)
  have hr0 : 0 ≤ r := by
    have hD := sum_sq_eq_mul_one_sub_variance_div q h0 h1
    have hD0 : 0 ≤ ∑ i, ((q i : ℝ) - meanProb q) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    by_contra h
    have := mul_neg_of_pos_of_neg hx (not_le.1 h)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hrc hr0]

/-- `tvDist (P, Bin(n, π)) ≤ 2 (1 - Var S / (nπ(1 - π)))` for `0 < π < 1`. -/
theorem tvDist_le_two_mul_one_sub_variance_div (q : Fin n → I) (h0 : 0 < (meanProb q : ℝ))
    (h1 : (meanProb q : ℝ) < 1) :
    tvDist (poissonBinomial q) Bin(n, meanProb q) ≤
      2 * (1 - variance (fun k : ℕ => (k : ℝ)) (poissonBinomial q) /
        (n * meanProb q * (1 - meanProb q))) := by
  have hup := (mul_le_half_tvDist_and_half_tvDist_le q h0 h1).2
  have hrc := one_sub_variance_div_le q h0 h1
  set r := 1 - variance (fun k : ℕ => (k : ℝ)) (poissonBinomial q) /
    (n * meanProb q * (1 - meanProb q))
  have hn := pos_of_meanProb_pos q h0
  have hr0 : 0 ≤ r := by
    have := sq_one_sub_variance_div_le_mul_tvDist q h0 h1
    have hx : 0 < (n : ℝ) * meanProb q * (1 - meanProb q) :=
      mul_pos (mul_pos hn h0) (by linarith)
    have hD := sum_sq_eq_mul_one_sub_variance_div q h0 h1
    have hD0 : 0 ≤ ∑ i, ((q i : ℝ) - meanProb q) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    by_contra h
    have := mul_neg_of_pos_of_neg hx (not_le.1 h)
    linarith
  have hc1 : 1 - (meanProb q : ℝ) ^ (n + 1) - (1 - meanProb q) ^ (n + 1) ≤ 1 := by
    have := pow_nonneg h0.le (n + 1)
    have := pow_nonneg (show (0 : ℝ) ≤ 1 - meanProb q by linarith) (n + 1)
    linarith
  have hc0 : 0 ≤ 1 - (meanProb q : ℝ) ^ (n + 1) - (1 - meanProb q) ^ (n + 1) := by
    have := one_sub_pow_sub_pow_le h0.le h1.le n
    have hD0 : 0 ≤ ∑ i, ((q i : ℝ) - meanProb q) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    by_contra h
    nlinarith
  have hfrac : (n : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hfrac0 : 0 ≤ (n : ℝ) / (n + 1) := by positivity
  have : (n : ℝ) / (n + 1) * (1 - (meanProb q : ℝ) ^ (n + 1) - (1 - meanProb q) ^ (n + 1)) * r ≤
      r := by
    have : (n : ℝ) / (n + 1) * (1 - (meanProb q : ℝ) ^ (n + 1) - (1 - meanProb q) ^ (n + 1)) ≤ 1 :=
      by nlinarith
    nlinarith
  linarith

/-- **Corollary 2 of Ehm (1991)**: for a sequence of Poisson binomial laws with `n_m` trials and
mean success probabilities `π_m ∈ (0, 1)`, `tvDist (P_m, Bin(n_m, π_m)) → 0` if and only if
`Var S_m / (n_m π_m (1 - π_m)) → 1`. -/
theorem tendsto_tvDist_zero_iff {N : ℕ → ℕ} (Q : ∀ m, Fin (N m) → I)
    (h0 : ∀ m, 0 < (meanProb (Q m) : ℝ)) (h1 : ∀ m, (meanProb (Q m) : ℝ) < 1) :
    Tendsto (fun m => tvDist (poissonBinomial (Q m)) Bin(N m, meanProb (Q m))) atTop (𝓝 0) ↔
      Tendsto (fun m => variance (fun k : ℕ => (k : ℝ)) (poissonBinomial (Q m)) /
        (N m * meanProb (Q m) * (1 - meanProb (Q m)))) atTop (𝓝 1) := by
  set tv := fun m => tvDist (poissonBinomial (Q m)) Bin(N m, meanProb (Q m))
  set ρ := fun m => variance (fun k : ℕ => (k : ℝ)) (poissonBinomial (Q m)) /
    (N m * meanProb (Q m) * (1 - meanProb (Q m)))
  have hiff : Tendsto ρ atTop (𝓝 1) ↔ Tendsto (fun m => 1 - ρ m) atTop (𝓝 0) := by
    constructor
    · intro h
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
      simpa using this
    · intro h
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
      simpa using this
  rw [hiff]
  constructor
  · intro h
    have hsq : Tendsto (fun m => Real.sqrt (345856 * tv m)) atTop (𝓝 0) := by
      have h' : Tendsto (fun m => 345856 * tv m) atTop (𝓝 0) := by
        simpa using h.const_mul 345856
      have := (Real.continuous_sqrt.tendsto 0).comp h'
      rw [Real.sqrt_zero] at this
      exact this
    refine squeeze_zero' (Eventually.of_forall fun m => ?_) (Eventually.of_forall fun m => ?_) hsq
    · have hupper := tvDist_le_two_mul_one_sub_variance_div (Q m) (h0 m) (h1 m)
      have := tvDist_poissonBinomial_binomial_nonneg (Q m) (meanProb (Q m))
      simp only [ρ]; linarith
    · have hsq' := sq_one_sub_variance_div_le_mul_tvDist (Q m) (h0 m) (h1 m)
      exact Real.le_sqrt_of_sq_le hsq'
  · intro h
    refine squeeze_zero (fun m => tvDist_poissonBinomial_binomial_nonneg (Q m) (meanProb (Q m)))
      (fun m => tvDist_le_two_mul_one_sub_variance_div (Q m) (h0 m) (h1 m)) ?_
    simpa using h.const_mul 2

/-! ### Two trials: the upper bound is attained -/

/-- The constant of the upper bound for two trials is `1`:
`(1 - π³ - (1 - π)³) / (3π(1 - π)) = 1` for `0 < π < 1`. -/
theorem ehmConst_two {π : ℝ} (h0 : 0 < π) (h1 : π < 1) : ehmConst 2 π = 1 := by
  have h : (2 + 1 : ℝ) * π * (1 - π) ≠ 0 := by
    have : 0 < 1 - π := by linarith
    positivity
  unfold ehmConst
  rw [div_eq_one_iff_eq (by exact_mod_cast h)]
  push_cast; ring

theorem poissonBinomial_two_masses (q : Fin 2 → I) :
    (poissonBinomial q).real {0} = (1 - q 0) * (1 - q 1) ∧
      (poissonBinomial q).real {1} = q 0 * (1 - q 1) + q 1 * (1 - q 0) ∧
      (poissonBinomial q).real {2} = q 0 * q 1 := by
  simp only [poissonBinomial_real_eq_coeff, trialPoly, Fin.prod_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_bernoulliGenPoly_mul_zero, coeff_bernoulliGenPoly]; simp
  · rw [coeff_bernoulliGenPoly_mul_succ _ _ 0, coeff_bernoulliGenPoly, coeff_bernoulliGenPoly]
    simp; ring
  · rw [coeff_bernoulliGenPoly_mul_succ _ _ 1, coeff_bernoulliGenPoly, coeff_bernoulliGenPoly]
    simp

/-- **The total variation for two trials**: `tvDist (P, Bin(2, π)) = (q₁ - q₂)²`, with
`π = (q₁ + q₂)/2`. -/
theorem tvDist_two_eq (q : Fin 2 → I) :
    tvDist (poissonBinomial q) Bin(2, meanProb q) = ((q 0 : ℝ) - q 1) ^ 2 := by
  obtain ⟨p0, p1, p2⟩ := poissonBinomial_two_masses q
  have hθ : (meanProb q : ℝ) = ((q 0 : ℝ) + q 1) / 2 := by
    change (∑ i, (q i : ℝ)) / ((2 : ℕ) : ℝ) = _
    rw [Fin.sum_univ_two]; norm_num
  rw [tvDist_poissonBinomial_binomial_eq]
  simp only [sum_range_succ, sum_range_zero, p0, p1, p2, binomial_real_eq_binomialMass,
    binomialMass, hθ]
  norm_num
  have e0 : (1 - (q 0 : ℝ)) * (1 - q 1) - (1 - ((q 0 : ℝ) + q 1) / 2) ^ 2 =
      -(((q 0 : ℝ) - q 1) / 2) ^ 2 := by ring
  have e1 : (q 0 : ℝ) * (1 - q 1) + q 1 * (1 - q 0) -
      2 * (((q 0 : ℝ) + q 1) / 2) * (1 - ((q 0 : ℝ) + q 1) / 2) =
        2 * (((q 0 : ℝ) - q 1) / 2) ^ 2 := by
    ring
  have e2 : (q 0 : ℝ) * q 1 - (((q 0 : ℝ) + q 1) / 2) ^ 2 = -(((q 0 : ℝ) - q 1) / 2) ^ 2 := by ring
  rw [e0, e1, e2, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  ring

/-- **Remark 2 of Ehm (1991): the upper bound is attained for two trials.** For `0 < π < 1`,
`tvDist (P, Bin(2, π)) = 2 (1 - π³ - (1 - π)³)/(3π(1 - π)) ∑ᵢ (qᵢ - π)² = (q₁ - q₂)²`; in terms
of `d = tvDist / 2` the bound (1) holds with equality. -/
theorem tvDist_two_eq_bound (q : Fin 2 → I) (h0 : 0 < (meanProb q : ℝ))
    (h1 : (meanProb q : ℝ) < 1) :
    tvDist (poissonBinomial q) Bin(2, meanProb q) =
      2 * ehmConst 2 (meanProb q) * ∑ i, ((q i : ℝ) - meanProb q) ^ 2 := by
  have hθ : (meanProb q : ℝ) = ((q 0 : ℝ) + q 1) / 2 := by
    change (∑ i, (q i : ℝ)) / ((2 : ℕ) : ℝ) = _
    rw [Fin.sum_univ_two]; norm_num
  rw [tvDist_two_eq, ehmConst_two h0 h1, Fin.sum_univ_two, hθ]
  ring

end PoissonBinomial

end CausalInference
