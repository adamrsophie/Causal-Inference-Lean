/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialConstantEstimates
public import CausalInference.Estimation.PoissonBinomialHypergeometricBound

/-!
# Ehm's lower bound for binomial approximation

The Gaussian Stein test gives the constant `1/124` for the distance `tvDist / 2`.
Centering the Stein operator also bounds the distance in terms of the variance defect.

## Main results

* `mul_min_le_half_tvDist_ehm`: Theorem 1, bound (2), with constant `1/124`.
* `mul_le_half_tvDist_and_half_tvDist_le_ehm`: Corollary 1 with constant `1/124`.
* `le_half_tvDist_hypergeometric_ehm`: Theorem 2, bound (7), with constant `1/124`.

## References

* W. Ehm, *Binomial approximation to the Poisson binomial distribution*, Statistics and
  Probability Letters 11 (1991), 7 to 16.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace CausalInference.PoissonBinomial

open NetworkMetaRegression

variable {n : ℕ}

private theorem lower_stein_expectation (q : Fin n → I) {s : ℝ} (hs : 0 < s) :
    let θ : ℝ := meanProb q
    let x := n * θ * (1 - θ)
    let D := ∑ i, ((q i : ℝ) - θ) ^ 2
    D * (1 - (3 * x + 1) / s ^ 2 - 4 / s) ≤
      ∑ k ∈ range (n + 1), (poissonBinomial q).real {k} * ehmLowerStein s n θ k := by
  intro θ x D
  let p : Fin n → ℝ := fun i => q i
  let z : ℕ → ℝ := fun k => k - n * θ
  let P : ℕ → ℝ := fun k => (trialPoly p univ).coeff k
  let Δ : ℕ → ℝ := fun k => lowerTest s (z k + 1) - lowerTest s (z k)
  let R := range (n + 1)
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i => (q i).2
  have hθ : ∑ i, p i = Fintype.card (Fin n) * θ := by
    simpa only [Fintype.card_fin] using sum_eq_mul_meanProb q
  have hP : ∀ k, 0 ≤ P k := coeff_trialPoly_nonneg hp univ
  have hP1 : ∑ k ∈ R, P k = 1 := sum_coeff_trialPoly p univ (by simp)
  have hm : ∑ k ∈ R, P k * k = n * θ := by
    simpa only [Fintype.card_fin] using sum_coeff_mul_eq hθ
  have hv : ∑ k ∈ R, P k * z k ^ 2 = x - D := by
    simpa only [Fintype.card_fin] using sum_coeff_mul_sub_sq_eq hθ
  have hz : ∑ k ∈ R, P k * z k = 0 := by
    simp only [z, mul_sub, sum_sub_distrib, mul_comm _ ((n : ℝ) * θ), ← mul_sum, hm, hP1, mul_one,
      sub_self]
  have hpol : ∑ k ∈ R, P k * (3 * z k ^ 2 + 3 * z k + 1) = 3 * (x - D) + 1 := by
    simp only [mul_add, mul_comm (P _) 3, ← mul_assoc, sum_add_distrib, mul_one, hP1]
    have hterm : ∀ k, 3 * P k * z k ^ 2 = 3 * (P k * z k ^ 2) := fun k => by ring
    have hterm' : ∀ k, 3 * P k * z k = 3 * (P k * z k) := fun k => by ring
    simp only [hterm, hterm', ← mul_sum, hv, hz, mul_zero, add_zero]
  have hE : 1 - (3 * (x - D) + 1) / s ^ 2 ≤ ∑ j ∈ R, P j * Δ j := by
    have he := sum_le_sum (s := R) fun k _ =>
      mul_le_mul_of_nonneg_left (lowerTest_succ_sub_ge hs.ne' (z k)) (hP k)
    simpa only [Δ, mul_sub, mul_one, ← mul_div_assoc, sum_sub_distrib, ← sum_div, hP1, hpol]
      using he
  have hcurv : ∑ k ∈ R, curvWeight p θ k * (Δ (k + 1) - Δ k) ≤ 2 / s * (2 * D) := by
    have hpoint (k : ℕ) : Δ (k + 1) - Δ k ≤ 2 / s := by
      have h := abs_lowerTest_second_diff_le_two_div hs (z (k + 1))
      have hz1 : z (k + 1) - 1 = z k := by simp only [z, Nat.cast_add, Nat.cast_one]; ring
      have hz2 : z (k + 1) = z k + 1 := by linarith
      apply (le_abs_self _).trans
      simpa only [Δ, ← hz2, hz1] using h
    calc
      _ ≤ ∑ k ∈ R, curvWeight p θ k * (2 / s) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpoint k) (curvWeight_nonneg hp hθ k)
      _ = 2 / s * ∑ i, (p i - θ) * p i ^ 2 := by
        rw [← sum_mul]; change (∑ k ∈ range (n + 1), curvWeight p θ k) * _ = _
        simpa only [Fintype.card_fin] using
          congrArg (fun u : ℝ => u * (2 / s)) (sum_curvWeight p θ) |>.trans (mul_comm _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_sub_mul_sq_le hp (meanProb q).2.2 hθ)
        (by positivity)
  let g : ℕ → ℝ := fun k => lowerTest s (z k - 1)
  have hT := sum_coeff_mul_stein p θ hθ g
  have he₁ (k : ℕ) : g (k + 1) = lowerTest s (z k) := by
    simp only [g, z, Nat.cast_add, Nat.cast_one]; congr 1; ring
  have he₂ (k : ℕ) : g (k + 2) = lowerTest s (z k + 1) := by
    simp only [g, z, Nat.cast_add, Nat.cast_ofNat]; congr 1; ring
  simp only [Fintype.card_fin, he₂, he₁] at hT
  change ∑ k ∈ R, P k * ehmLowerStein s n θ k = ∑ k ∈ R, steinWeight p θ k * Δ k at hT
  have hexp := sum_steinWeight_mul_eq hθ Δ
  simp only [Fintype.card_fin] at hexp
  change ∑ k ∈ R, steinWeight p θ k * Δ k =
    D * (∑ k ∈ R, P k * Δ k) - ∑ k ∈ R, curvWeight p θ k * (Δ (k + 1) - Δ k) at hexp
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have hE' : 1 - (3 * x + 1) / s ^ 2 ≤ ∑ j ∈ R, P j * Δ j := by
    refine le_trans (sub_le_sub_left (div_le_div_of_nonneg_right ?_ (sq_nonneg s)) _) hE
    linarith
  simp only [poissonBinomial_real_eq_coeff]
  change _ ≤ ∑ k ∈ R, P k * ehmLowerStein s n θ k
  rw [hT, hexp]
  calc
    _ = D * (1 - (3 * x + 1) / s ^ 2) - 2 / s * (2 * D) := by ring
    _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left hE' hD0) hcurv

private theorem lower_stein_binomial (θ : I) (s : ℝ) :
    ∑ k ∈ range (n + 1), Bin(n, θ).real {k} * ehmLowerStein s n θ k = 0 := by
  have hθ : ∑ _i : Fin n, (θ : ℝ) = Fintype.card (Fin n) * (θ : ℝ) := by simp
  have h := sum_coeff_mul_stein (fun _ : Fin n => (θ : ℝ)) θ hθ
    (fun k => lowerTest s ((k : ℝ) - n * θ - 1))
  have hw (j : ℕ) : steinWeight (fun _ : Fin n => (θ : ℝ)) θ j = 0 := by simp [steinWeight]
  simp only [hw, zero_mul, sum_const_zero, Fintype.card_fin] at h
  rw [← h]
  refine sum_congr rfl fun k _ => ?_
  rw [← poissonBinomial_const, poissonBinomial_real_eq_coeff, ehmLowerStein]
  push_cast
  ring_nf

private theorem min_one_div_eq_inv_max {x : ℝ} (hx : 0 < x) :
    min 1 (1 / x) = 1 / max 1 x := by
  rcases le_total x 1 with h | h
  · rw [max_eq_left h, div_one, min_eq_left ((le_div_iff₀ hx).2 (by simpa using h))]
  · rw [max_eq_right h, min_eq_right ((div_le_one hx).2 h)]

/-- Centering the Gaussian Stein statistic yields a lower bound with constant `1/70`. -/
theorem mul_min_le_half_tvDist_centered (q : Fin n → I) (h0 : 0 < (meanProb q : ℝ))
    (h1 : (meanProb q : ℝ) < 1) :
    1 / 70 * min 1 (1 / ((n : ℝ) * meanProb q * (1 - meanProb q))) *
        ∑ i, ((q i : ℝ) - meanProb q) ^ 2 ≤
      tvDist (poissonBinomial q) Bin(n, meanProb q) / 2 := by
  let θ := meanProb q
  let x : ℝ := n * θ * (1 - θ)
  let m := max 1 x
  let s := 7 * Real.sqrt m
  let D := ∑ i, ((q i : ℝ) - θ) ^ 2
  let R := range (n + 1)
  let T (k : ℕ) := ehmLowerStein s n θ k
  let δ (k : ℕ) := (poissonBinomial q).real {k} - Bin(n, θ).real {k}
  let d := tvDist (poissonBinomial q) Bin(n, θ) / 2
  have hx : 0 < x := mul_pos (mul_pos (pos_of_meanProb_pos q h0) h0) (sub_pos.mpr h1)
  have hm : 1 ≤ m := le_max_left _ _
  have hD : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨hs, hfac, hT⟩ := ehm_scale_estimates (Nat.cast_nonneg n) h0.le h1.le
  have htv : tvDist (poissonBinomial q) Bin(n, θ) = ∑ k ∈ R, |δ k| :=
    tvDist_poissonBinomial_binomial_eq q θ
  have hδ : ∑ k ∈ R, δ k = 0 := by
    simp only [δ, sum_sub_distrib, poissonBinomial_real_eq_coeff, binomial_real_eq_binomialMass,
      R, sum_binomialMass]
    rw [sum_coeff_trialPoly _ _ (by simp), sub_self]
  have he := lower_stein_expectation q hs
  have he' : (17 / 49) * D ≤ ∑ k ∈ R, δ k * (T k + 10 * m) := by
    have heq : ∑ k ∈ R, δ k * (T k + 10 * m) = ∑ k ∈ R, (poissonBinomial q).real {k} * T k := by
      simp only [mul_add, sum_add_distrib, ← sum_mul _ _ (10 * m), hδ, zero_mul, add_zero]
      simp only [δ, sub_mul, sum_sub_distrib]
      rw [show ∑ k ∈ R, Bin(n, θ).real {k} * T k = 0 from lower_stein_binomial θ s, sub_zero]
    rw [heq]
    exact (mul_le_mul_of_nonneg_right hfac hD).trans (by simpa only [T, mul_comm _ D] using he)
  have hupper : (∑ k ∈ R, δ k * (T k + 10 * m)) ≤ 24 * m * d := by
    calc
      _ ≤ ∑ k ∈ R, 12 * m * |δ k| := sum_le_sum fun k _ => by
        obtain ⟨hl, hu⟩ := hT k
        change -(43 / 2) * m ≤ T k at hl
        change T k ≤ 5 / 4 * m at hu
        have hb : |T k + 10 * m| ≤ 12 * m := abs_le.mpr ⟨by linarith, by linarith⟩
        calc
          _ ≤ |δ k * (T k + 10 * m)| := le_abs_self _
          _ ≤ _ := by
            rw [abs_mul, mul_comm (12 * m)]
            exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = _ := by rw [← mul_sum, ← htv]; unfold d; ring
  change 1 / 70 * min 1 (1 / x) * D ≤ d
  rw [min_one_div_eq_inv_max hx, show 1 / 70 * (1 / m) * D = (D / 70) / m by ring,
    div_le_iff₀ (by linarith)]
  have h := he'.trans hupper
  nlinarith

/-- Ehm's Theorem 1, bound (2), with constant `1/124` for the distance `tvDist / 2`. -/
theorem mul_min_le_half_tvDist_ehm (q : Fin n → I) (h0 : 0 < (meanProb q : ℝ))
    (h1 : (meanProb q : ℝ) < 1) :
    1 / 124 * min 1 (1 / ((n : ℝ) * meanProb q * (1 - meanProb q))) *
        ∑ i, ((q i : ℝ) - meanProb q) ^ 2 ≤
      tvDist (poissonBinomial q) Bin(n, meanProb q) / 2 := by
  refine le_trans ?_ (mul_min_le_half_tvDist_centered q h0 h1)
  have hx := mul_pos (mul_pos (pos_of_meanProb_pos q h0) h0) (sub_pos.mpr h1)
  have hm : 0 ≤ min 1 (1 / ((n : ℝ) * meanProb q * (1 - meanProb q))) := by
    positivity
  have hD : 0 ≤ ∑ i, ((q i : ℝ) - meanProb q) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  gcongr
  norm_num

/-- Ehm's Corollary 1 with lower constant `1/124` and the binomial upper factor. -/
theorem mul_le_half_tvDist_and_half_tvDist_le_ehm (q : Fin n → I)
    (h0 : 0 < (meanProb q : ℝ)) (h1 : (meanProb q : ℝ) < 1) :
    1 / 124 * (1 - (meanProb q : ℝ) ^ (n + 1) - (1 - meanProb q) ^ (n + 1)) *
        (1 - variance (fun k : ℕ => (k : ℝ)) (poissonBinomial q) /
          (n * meanProb q * (1 - meanProb q))) ≤
      tvDist (poissonBinomial q) Bin(n, meanProb q) / 2 ∧
    tvDist (poissonBinomial q) Bin(n, meanProb q) / 2 ≤
      n / (n + 1) * (1 - (meanProb q : ℝ) ^ (n + 1) - (1 - meanProb q) ^ (n + 1)) *
        (1 - variance (fun k : ℕ => (k : ℝ)) (poissonBinomial q) /
          (n * meanProb q * (1 - meanProb q))) := by
  refine ⟨?_, by linarith [tvDist_poissonBinomial_binomial_le_variance q h0 h1]⟩
  let θ := meanProb q
  let x : ℝ := n * θ * (1 - θ)
  let c := 1 - (θ : ℝ) ^ (n + 1) - (1 - θ) ^ (n + 1)
  let r := 1 - variance (fun k : ℕ => (k : ℝ)) (poissonBinomial q) / x
  let D := ∑ i, ((q i : ℝ) - θ) ^ 2
  let d := tvDist (poissonBinomial q) Bin(n, θ) / 2
  change 1 / 124 * c * r ≤ d
  have hn := pos_of_meanProb_pos q h0
  have hx : 0 < x := mul_pos (mul_pos hn h0) (sub_pos.mpr h1)
  have hD : D = x * r := sum_sq_eq_mul_one_sub_variance_div q h0 h1
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_right (hD ▸ hD0) hx
  have hn' : 0 < n := by exact_mod_cast hn
  by_cases hsmall : n < 2
  · obtain rfl : n = 1 := by omega
    have hzero : D = 0 := by
      have hθ : (θ : ℝ) = q 0 := by
        simpa only [Fin.sum_univ_one, Nat.cast_one, one_mul] using (sum_eq_mul_meanProb q).symm
      simp [D, hθ, Fin.sum_univ_one]
    have hr0 : r = 0 := (mul_eq_zero.mp (hD ▸ hzero)).resolve_left hx.ne'
    rw [hr0, mul_zero]
    exact div_nonneg (tvDist_poissonBinomial_binomial_nonneg q θ) (by norm_num)
  have htwo : (2 : ℝ) ≤ n := by exact_mod_cast (le_of_not_gt hsmall)
  have hc1 : c ≤ 1 := by
    dsimp only [c]
    linarith [pow_nonneg h0.le (n + 1), pow_nonneg (sub_nonneg.mpr h1.le) (n + 1)]
  have hc2 : c ≤ (3 / 2) * x := by
    have h := one_sub_pow_sub_pow_le h0.le h1.le n
    have hmul := mul_nonneg (sub_nonneg.mpr htwo)
      (mul_nonneg h0.le (sub_nonneg.mpr h1.le))
    change c ≤ (3 / 2) * ((n : ℝ) * θ * (1 - θ))
    nlinarith
  have hc : c ≤ (3 / 2) * min 1 (1 / x) * x := by
    rcases le_total x 1 with h | h
    · rw [min_eq_left ((le_div_iff₀ hx).2 (by simpa using h)), mul_one]
      exact hc2
    · rw [min_eq_right ((div_le_one hx).2 h), mul_assoc, div_mul_cancel₀ _ hx.ne']
      linarith
  have hmin : 0 ≤ min 1 (1 / x) := by positivity
  have hl : 1 / 70 * min 1 (1 / x) * D ≤ d := mul_min_le_half_tvDist_centered q h0 h1
  calc
    _ ≤ 1 / 124 * ((3 / 2) * min 1 (1 / x) * x) * r := by gcongr
    _ = (3 / 248) * min 1 (1 / x) * D := by rw [hD]; ring
    _ ≤ 1 / 70 * min 1 (1 / x) * D :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) hmin) hD0
    _ ≤ d := hl

/-- Ehm's Theorem 2, bound (7), with constant `1/124` when the binomial variance is at least one. -/
theorem le_half_tvDist_hypergeometric_ehm {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    (hr : 1 ≤ r) (θ : I) (hθ : (θ : ℝ) = n₁ / (n₁ + n₂))
    (hx : 1 ≤ (r : ℝ) * θ * (1 - θ)) :
    1 / 124 * (((r : ℝ) - 1) / (n₁ + n₂ - 1)) ≤
      tvDist (hypergeometric n₁ n₂ r) Bin(r, θ) / 2 := by
  obtain ⟨q, hP, hq⟩ := exists_poissonBinomial_eq_hypergeometric h₁ h₂
  obtain ⟨hm, hD⟩ := meanProb_eq_and_sum_sq_eq h₁ h₂ hr q hq
  have he : meanProb q = θ := Subtype.ext (hm.trans hθ.symm)
  have hn₁ : (1 : ℝ) ≤ n₁ := by exact_mod_cast hr.trans h₁
  have hn₂ : (1 : ℝ) ≤ n₂ := by exact_mod_cast hr.trans h₂
  have h0 : (0 : ℝ) < θ := by rw [hθ]; positivity
  have h1 : (θ : ℝ) < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
  have h := mul_min_le_half_tvDist_ehm q (by rwa [he]) (by rwa [he])
  rw [he] at hD
  rw [he, hD, hP, min_eq_right ((div_le_one (by linarith)).2 hx)] at h
  have hcancel (a b : ℝ) (ha : a ≠ 0) : 1 / 124 * (1 / a) * (a * b) = 1 / 124 * b := by
    field_simp
  rw [hcancel _ _ (by linarith)] at h
  exact h

end CausalInference.PoissonBinomial
