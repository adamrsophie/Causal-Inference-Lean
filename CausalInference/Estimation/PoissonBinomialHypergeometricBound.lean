/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialHypergeometric
public import CausalInference.Estimation.PoissonBinomialLowerVariance

/-!
# Binomial approximation to the hypergeometric law

Let `H` be the hypergeometric law of the number of red balls among `r` balls drawn without
replacement from `n₁` red and `n₂` black balls, `1 ≤ r ≤ min(n₁, n₂)`, `n = n₁ + n₂` and
`p = n₁/n`. By Theorem A, `H` is a Poisson binomial law with `r` trials; its mean success
probability is `p` and its spread is `∑ᵢ (qᵢ - p)² = rp(1 - p) (r - 1)/(n - 1)`, so the variance
ratio of Corollary 1 is `1 - Var/(rp(1 - p)) = (r - 1)/(n - 1)`. With `d = tvDist / 2`:

* **Upper bound** (Ehm 1991, Theorem 2, bound (6)):
  `d(H, Bin(r, p)) ≤ (r/(r + 1)) (1 - p^{r + 1} - (1 - p)^{r + 1}) (r - 1)/(n - 1)
  ≤ (r - 1)/(n - 1)`.
* **Lower bound** (Ehm 1991, Theorem 2, bound (7), with the constant `1/21616`): if
  `rp(1 - p) ≥ 1`, then `d(H, Bin(r, p)) ≥ (1/21616) (r - 1)/(n - 1)`.

The combinatorial input is Vandermonde's identity and its first two factorial moments,
`∑ₖ k C(n₁, k) C(n₂, r - k) = n₁ C(n - 1, r - 1)` and
`∑ₖ k(k - 1) C(n₁, k) C(n₂, r - k) = n₁(n₁ - 1) C(n - 2, r - 2)`.

## Main results

* `sum_hyperMass`, `sum_hyperMass_mul`, `sum_hyperMass_mul_mul_sub_one`: the moments.
* `meanProb_eq_and_sum_sq_eq`: the mean success probability and the spread.
* `half_tvDist_hypergeometric_le`: bound (6).
* `le_half_tvDist_hypergeometric`: bound (7).

## References

* W. Ehm, *Binomial approximation to the Poisson binomial distribution*, Statistics &
  Probability Letters 11 (1991), 7-16.
-/

@[expose] public section

open Polynomial Finset MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace CausalInference

namespace PoissonBinomial

open NetworkMetaRegression

/-! ### Vandermonde's identity and the factorial moments -/

theorem sum_choose_mul_choose (a b r : ℕ) :
    ∑ k ∈ range (r + 1), ((a.choose k : ℝ) * b.choose (r - k)) = (a + b).choose r := by
  have h := Nat.add_choose_eq a b r
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.choose i * b.choose j)] at h
  rw [h]; push_cast; rfl

theorem sum_mul_choose_mul_choose (m b s : ℕ) :
    ∑ k ∈ range (s + 2), (k : ℝ) * ((m + 1).choose k * b.choose (s + 1 - k)) =
      (m + 1) * (m + b).choose s := by
  rw [sum_range_succ']
  simp only [CharP.cast_eq_zero, zero_mul, add_zero]
  have e : ∀ k ∈ range (s + 1), ((k + 1 : ℕ) : ℝ) * (((m + 1).choose (k + 1) : ℝ) *
      b.choose (s + 1 - (k + 1))) = (m + 1) * ((m.choose k : ℝ) * b.choose (s - k)) := by
    intro k _
    have h := Nat.add_one_mul_choose_eq m k
    have h' : ((m : ℝ) + 1) * m.choose k = ((m + 1).choose (k + 1) : ℝ) * (k + 1) := by
      exact_mod_cast h
    rw [Nat.add_sub_add_right]
    push_cast
    linear_combination (b.choose (s - k) : ℝ) * h'.symm
  rw [sum_congr rfl e, ← mul_sum, sum_choose_mul_choose]

theorem sum_mul_mul_choose_mul_choose (m b s : ℕ) :
    ∑ k ∈ range (s + 3), (k : ℝ) * ((k : ℝ) - 1) * ((m + 2).choose k * b.choose (s + 2 - k)) =
      (m + 2) * (m + 1) * (m + b).choose s := by
  rw [sum_range_succ', sum_range_succ']
  simp only [CharP.cast_eq_zero, zero_mul, add_zero, Nat.cast_one, sub_self, mul_zero,
    zero_add]
  have e : ∀ k ∈ range (s + 1), ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) *
      (((m + 2).choose (k + 1 + 1) : ℝ) * b.choose (s + 2 - (k + 1 + 1))) =
        (m + 2) * (m + 1) * ((m.choose k : ℝ) * b.choose (s - k)) := by
    intro k _
    have h1 : ((m : ℝ) + 1) * m.choose k = ((m + 1).choose (k + 1) : ℝ) * (k + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m k
    have h2 : ((m + 1 : ℕ) + (1 : ℝ)) * ((m + 1).choose (k + 1) : ℝ) =
        ((m + 1 + 1).choose (k + 1 + 1) : ℝ) * ((k + 1 : ℕ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (m + 1) (k + 1)
    have hs : s + 2 - (k + 1 + 1) = s - k := by omega
    rw [hs]
    push_cast at h2 ⊢
    linear_combination (b.choose (s - k) : ℝ) * (-((k : ℝ) + 1) * h2 - ((m : ℝ) + 2) * h1)
  rw [sum_congr rfl e, ← mul_sum, sum_choose_mul_choose]

theorem hyperMass_of_le {n₁ n₂ r k : ℕ} (hk : k ≤ r) :
    hyperMass n₁ n₂ r k = (n₁.choose k : ℝ) * n₂.choose (r - k) / (n₁ + n₂).choose r := by
  simp only [hyperMass, hk, ↓reduceIte]; push_cast; rfl

theorem sum_hyperMass_mul (n₁ n₂ r : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ range (r + 1), hyperMass n₁ n₂ r k * g k =
      (∑ k ∈ range (r + 1), g k * ((n₁.choose k : ℝ) * n₂.choose (r - k))) /
        (n₁ + n₂).choose r := by
  rw [sum_div]
  refine sum_congr rfl fun k hk => ?_
  rw [hyperMass_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk))]
  ring

theorem choose_pos_real {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) : (0 : ℝ) < (n₁ + n₂).choose r := by
  exact_mod_cast Nat.choose_pos (h₁.trans (Nat.le_add_right _ _))

/-- The hypergeometric weights sum to one. -/
theorem sum_hyperMass {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) :
    ∑ k ∈ range (r + 1), hyperMass n₁ n₂ r k = 1 := by
  have h := sum_hyperMass_mul n₁ n₂ r (fun _ => 1)
  simp only [mul_one, one_mul] at h
  rw [h, sum_choose_mul_choose, div_self (choose_pos_real (n₂ := n₂) h₁).ne']

/-- **The mean of the hypergeometric law**: `∑ₖ k H(k) = r n₁/(n₁ + n₂)`. -/
theorem sum_hyperMass_mul_self {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (hr : 1 ≤ r) :
    ∑ k ∈ range (r + 1), hyperMass n₁ n₂ r k * k = r * n₁ / (n₁ + n₂) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n₁ = m + 1 := ⟨n₁ - 1, by omega⟩
  have hC := choose_pos_real (n₂ := n₂) h₁
  rw [sum_hyperMass_mul, sum_mul_choose_mul_choose]
  have h := Nat.add_one_mul_choose_eq (m + n₂) s
  have h' : ((m : ℝ) + n₂ + 1) * (m + n₂).choose s = ((m + n₂ + 1).choose (s + 1) : ℝ) * (s + 1) :=
    by exact_mod_cast h
  have e : m + 1 + n₂ = m + n₂ + 1 := by omega
  rw [e] at hC ⊢
  push_cast at hC ⊢
  rw [div_eq_div_iff hC.ne' (by positivity)]
  linear_combination ((m : ℝ) + 1) * h'

/-- **The second factorial moment of the hypergeometric law**:
`∑ₖ k(k - 1) H(k) = r(r - 1) n₁(n₁ - 1)/(n(n - 1))`, `n = n₁ + n₂ ≥ 2`. -/
theorem sum_hyperMass_mul_mul_sub_one {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂) (hr : 1 ≤ r) :
    ∑ k ∈ range (r + 1), hyperMass n₁ n₂ r k * ((k : ℝ) * ((k : ℝ) - 1)) =
      r * (r - 1) * (n₁ * (n₁ - 1)) / ((n₁ + n₂) * (n₁ + n₂ - 1)) := by
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · obtain rfl : r = 1 := by omega
    simp [sum_range_succ]
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n₁ = m + 2 := ⟨n₁ - 2, by omega⟩
  have hC := choose_pos_real (n₂ := n₂) h₁
  have e0 : ∀ k : ℕ, ((k : ℝ) * ((k : ℝ) - 1)) * ((((m + 2).choose k : ℕ) : ℝ) *
      n₂.choose (s + 2 - k)) = (k : ℝ) * ((k : ℝ) - 1) * ((m + 2).choose k * n₂.choose (s + 2 - k))
    := fun k => by ring
  rw [sum_hyperMass_mul, sum_congr rfl fun k _ => e0 k, sum_mul_mul_choose_mul_choose]
  have h1 : ((m : ℝ) + n₂ + 1) * (m + n₂).choose s = ((m + n₂ + 1).choose (s + 1) : ℝ) * (s + 1) :=
    by exact_mod_cast Nat.add_one_mul_choose_eq (m + n₂) s
  have h2 : ((m + n₂ + 1 : ℕ) + (1 : ℝ)) * ((m + n₂ + 1).choose (s + 1) : ℝ) =
      ((m + n₂ + 1 + 1).choose (s + 1 + 1) : ℝ) * ((s + 1 : ℕ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (m + n₂ + 1) (s + 1)
  have e : m + 2 + n₂ = m + n₂ + 1 + 1 := by omega
  rw [e] at hC ⊢
  push_cast at hC h2 ⊢
  rw [div_eq_div_iff hC.ne' (by ring_nf; positivity)]
  linear_combination ((m : ℝ) + 2) * (m + 1) * (((m : ℝ) + n₂ + 2) * h1 + ((s : ℝ) + 1) * h2)

/-! ### The mean success probability and the spread -/

/-- **The success probabilities of Theorem A**: if the Poisson binomial generating polynomial of
`q₁, …, q_r` has the hypergeometric weights as coefficients, `1 ≤ r ≤ min(n₁, n₂)`, then the mean
success probability is `p = n₁/n` and `∑ᵢ (qᵢ - p)² = rp(1 - p) (r - 1)/(n - 1)`,
`n = n₁ + n₂`. -/
theorem meanProb_eq_and_sum_sq_eq {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂) (hr : 1 ≤ r)
    (q : Fin r → I) (hq : ∀ k, (poissonBinomialPoly q).coeff k = hyperMass n₁ n₂ r k) :
    (meanProb q : ℝ) = n₁ / (n₁ + n₂) ∧
      ∑ i, ((q i : ℝ) - meanProb q) ^ 2 =
        r * meanProb q * (1 - meanProb q) * ((r - 1) / (n₁ + n₂ - 1)) := by
  set θ : ℝ := (meanProb q : ℝ)
  have hπ : ∑ i, (fun i => (q i : ℝ)) i = Fintype.card (Fin r) * θ := by
    rw [Fintype.card_fin]; exact sum_eq_mul_meanProb q
  have htp : trialPoly (fun i => (q i : ℝ)) univ = poissonBinomialPoly q := rfl
  have h1 := sum_coeff_mul_eq hπ
  have h2 := sum_coeff_mul_sub_sq_eq hπ
  simp only [Fintype.card_fin, htp, hq] at h1 h2
  rw [sum_hyperMass_mul_self h₁ hr] at h1
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hn1 : (1 : ℝ) ≤ n₁ := by exact_mod_cast hr.trans h₁
  have hn2 : (1 : ℝ) ≤ n₂ := by exact_mod_cast hr.trans h₂
  have hθ : θ = n₁ / (n₁ + n₂) := by
    have : (r : ℝ) * θ = r * (n₁ / (n₁ + n₂)) := by rw [← h1]; ring
    exact mul_left_cancel₀ hrpos.ne' this
  refine ⟨hθ, ?_⟩
  set μ : ℝ := r * θ
  have hexp : ∀ k : ℕ, hyperMass n₁ n₂ r k * ((k : ℝ) - μ) ^ 2 =
      hyperMass n₁ n₂ r k * ((k : ℝ) * ((k : ℝ) - 1)) + (1 - 2 * μ) * (hyperMass n₁ n₂ r k * k) +
        μ ^ 2 * hyperMass n₁ n₂ r k := fun k => by ring
  simp only [hexp, sum_add_distrib, ← mul_sum] at h2
  rw [sum_hyperMass_mul_mul_sub_one h₁ h₂ hr, sum_hyperMass_mul_self h₁ hr, sum_hyperMass h₁]
    at h2
  have hD : ∑ i, ((q i : ℝ) - θ) ^ 2 = r * θ * (1 - θ) -
      (r * (r - 1) * (n₁ * (n₁ - 1)) / ((n₁ + n₂) * (n₁ + n₂ - 1)) +
        (1 - 2 * μ) * (r * n₁ / (n₁ + n₂)) + μ ^ 2) := by linarith
  rw [hD]
  simp only [μ, hθ]
  have hn : (0 : ℝ) < n₁ + n₂ - 1 := by linarith
  field_simp
  ring

/-! ### Bounds (6) and (7) -/

/-- **Bound (6) of Ehm (1991), Theorem 2**: for `1 ≤ r ≤ min(n₁, n₂)`, `n = n₁ + n₂` and
`p = n₁/n`, `d(H, Bin(r, p)) ≤ (r/(r + 1)) (1 - p^{r + 1} - (1 - p)^{r + 1}) (r - 1)/(n - 1)
≤ (r - 1)/(n - 1)`, with `d = tvDist / 2`. -/
theorem half_tvDist_hypergeometric_le {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂) (hr : 1 ≤ r)
    (θ : I) (hθ : (θ : ℝ) = n₁ / (n₁ + n₂)) :
    tvDist (hypergeometric n₁ n₂ r) Bin(r, θ) / 2 ≤
        r / (r + 1) * (1 - (θ : ℝ) ^ (r + 1) - (1 - θ) ^ (r + 1)) * ((r - 1) / (n₁ + n₂ - 1)) ∧
      tvDist (hypergeometric n₁ n₂ r) Bin(r, θ) / 2 ≤ (r - 1) / (n₁ + n₂ - 1) := by
  obtain ⟨q, hP, hq⟩ := exists_poissonBinomial_eq_hypergeometric h₁ h₂
  obtain ⟨hm, hD⟩ := meanProb_eq_and_sum_sq_eq h₁ h₂ hr q hq
  have hθq : meanProb q = θ := Subtype.ext (by rw [hm, hθ])
  rw [hθq] at hD
  rw [← hP]
  have hn1 : (1 : ℝ) ≤ n₁ := by exact_mod_cast hr.trans h₁
  have hn2 : (1 : ℝ) ≤ n₂ := by exact_mod_cast hr.trans h₂
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hθ0 : (0 : ℝ) < θ := by rw [hθ]; positivity
  have hθ1 : (θ : ℝ) < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
  have hup := tvDist_poissonBinomial_binomial_le q
  rw [hθq, hD] at hup
  set c := 1 - (θ : ℝ) ^ (r + 1) - (1 - θ) ^ (r + 1)
  have hq1 : 0 < 1 - (θ : ℝ) := by linarith
  have hx : 0 < (r : ℝ) * θ * (1 - θ) := by positivity
  have hfirst : tvDist (poissonBinomial q) Bin(r, θ) / 2 ≤
      r / (r + 1) * c * ((r - 1) / (n₁ + n₂ - 1)) := by
    have e : 2 * ehmConst r θ * (r * θ * (1 - θ) * ((r - 1) / (n₁ + n₂ - 1))) =
        2 * (r / (r + 1) * c * ((r - 1) / (n₁ + n₂ - 1))) := by
      unfold ehmConst
      simp only [c]
      field_simp
    linarith
  refine ⟨hfirst, ?_⟩
  have hc1 : c ≤ 1 := by
    have := pow_nonneg hθ0.le (r + 1)
    have := pow_nonneg hq1.le (r + 1)
    simp only [c]; linarith
  have hc0 : 0 ≤ c := by
    have := one_sub_pow_sub_pow_le hθ0.le hθ1.le r
    have hstep : (θ : ℝ) ^ (r + 1) + (1 - θ) ^ (r + 1) ≤ θ + (1 - θ) := by
      have a := pow_le_of_le_one hθ0.le hθ1.le (show r + 1 ≠ 0 by omega)
      have b := pow_le_of_le_one hq1.le (by linarith) (show r + 1 ≠ 0 by omega)
      linarith
    simp only [c]; linarith
  have hfrac : (r : ℝ) / (r + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hR : 0 ≤ ((r : ℝ) - 1) / (n₁ + n₂ - 1) :=
    div_nonneg (by linarith) (by linarith)
  have : (r : ℝ) / (r + 1) * c ≤ 1 :=
    (mul_le_mul hfrac hc1 hc0 zero_le_one).trans (by norm_num)
  nlinarith

/-- **Bound (7) of Ehm (1991), Theorem 2, with the constant `1/21616`**: for
`1 ≤ r ≤ min(n₁, n₂)`, `n = n₁ + n₂`, `p = n₁/n` and `rp(1 - p) ≥ 1`,
`d(H, Bin(r, p)) ≥ (1/21616) (r - 1)/(n - 1)`, with `d = tvDist / 2`. -/
theorem le_half_tvDist_hypergeometric {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂) (hr : 1 ≤ r)
    (θ : I) (hθ : (θ : ℝ) = n₁ / (n₁ + n₂)) (hx : 1 ≤ (r : ℝ) * θ * (1 - θ)) :
    1 / 21616 * (((r : ℝ) - 1) / (n₁ + n₂ - 1)) ≤
      tvDist (hypergeometric n₁ n₂ r) Bin(r, θ) / 2 := by
  obtain ⟨q, hP, hq⟩ := exists_poissonBinomial_eq_hypergeometric h₁ h₂
  obtain ⟨hm, hD⟩ := meanProb_eq_and_sum_sq_eq h₁ h₂ hr q hq
  have hθq : meanProb q = θ := Subtype.ext (by rw [hm, hθ])
  have hn1 : (1 : ℝ) ≤ n₁ := by exact_mod_cast hr.trans h₁
  have hn2 : (1 : ℝ) ≤ n₂ := by exact_mod_cast hr.trans h₂
  have hθ0 : (0 : ℝ) < θ := by rw [hθ]; positivity
  have hθ1 : (θ : ℝ) < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
  have hlow := mul_min_le_half_tvDist q (by rw [hθq]; exact hθ0) (by rw [hθq]; exact hθ1)
  rw [hθq] at hlow hD
  rw [hD, hP, min_eq_right ((div_le_one (by linarith)).2 hx)] at hlow
  have e : 1 / ((r : ℝ) * θ * (1 - θ)) * ((r : ℝ) * θ * (1 - θ) * ((r - 1) / (n₁ + n₂ - 1))) =
      ((r : ℝ) - 1) / (n₁ + n₂ - 1) := by
    field_simp
  calc 1 / 21616 * (((r : ℝ) - 1) / (n₁ + n₂ - 1))
      = 1 / 21616 * (1 / ((r : ℝ) * θ * (1 - θ))) *
          ((r : ℝ) * θ * (1 - θ) * ((r - 1) / (n₁ + n₂ - 1))) := by rw [mul_assoc, e]
    _ ≤ _ := hlow

end PoissonBinomial

end CausalInference
