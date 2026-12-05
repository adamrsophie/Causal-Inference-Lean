/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialLowerVariance
public import CausalInference.Estimation.PoissonBinomialFourierIdentities

/-!
# Log-concavity of binomial likelihood ratios

The likelihood ratios of the Poisson binomial law against its matching binomial law
satisfy the adjacent log-concavity inequalities and have contiguous positive support.

## Main results

* `poissonBinomial_likelihood_ratio_log_concave`.

## References

* W. Ehm, *Binomial approximation to the Poisson binomial distribution*, Statistics and
  Probability Letters 11 (1991), 7 to 16.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace CausalInference.PoissonBinomial

open NetworkMetaRegression

/-- A count mass divided by the binomial coefficient on the count support. -/
private noncomputable def scaledCount {n : ℕ} (q : Fin n → I) (k : ℕ) : ℝ :=
  if k ≤ n then (poissonBinomial q).real {k} / n.choose k else 0

private theorem scaledCount_nonneg {n : ℕ} (q : Fin n → I) (k : ℕ) :
    0 ≤ scaledCount q k := by
  unfold scaledCount
  split_ifs
  · exact div_nonneg measureReal_nonneg (Nat.cast_nonneg _)
  · exact le_rfl

private theorem count_mass_eq_choose_mul {n : ℕ} (q : Fin n → I) (k : ℕ) :
    (poissonBinomial q).real {k} = n.choose k * scaledCount q k := by
  by_cases hk : k ≤ n
  · have h : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
    rw [scaledCount, ite_eq_left hk]
    field_simp
  · rw [poissonBinomial_real_singleton_of_lt q (lt_of_not_ge hk), scaledCount, ite_eq_right hk,
      mul_zero]

private theorem scaledCount_pos_iff {n : ℕ} (q : Fin n → I) (k : ℕ) :
    0 < scaledCount q k ↔ 0 < (poissonBinomial q).real {k} := by
  by_cases hk : k ≤ n
  · have h : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
    rw [scaledCount, ite_eq_left hk, div_pos_iff_of_pos_right h]
  · rw [poissonBinomial_real_singleton_of_lt q (lt_of_not_ge hk), scaledCount, ite_eq_right hk]

private theorem scaledCount_cons_zero {n : ℕ} (p : I) (q : Fin n → I) :
    scaledCount (Fin.cons p q) 0 = (1 - (p : ℝ)) * scaledCount q 0 := by
  simpa [scaledCount] using (poissonBinomial_cons_real_singleton p q 0).1

private theorem scaledCount_cons_succ {n k : ℕ} (p : I) (q : Fin n → I) (hk : k ≤ n) :
    ((n : ℝ) + 1) * scaledCount (Fin.cons p q) (k + 1) =
      ((n : ℝ) - k) * (1 - (p : ℝ)) * scaledCount q (k + 1) +
        ((k : ℝ) + 1) * p * scaledCount q k := by
  have hc : (0 : ℝ) < (n + 1).choose (k + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have h := (poissonBinomial_cons_real_singleton p q k).2
  simp only [count_mass_eq_choose_mul] at h
  have ha := Nat.choose_mul_succ_eq n (k + 1)
  rw [Nat.add_sub_add_right] at ha
  have ha' : (n.choose (k + 1) : ℝ) * (n + 1) = ((n + 1).choose (k + 1) : ℝ) * (n - k) := by
    rw [← Nat.cast_sub hk]
    exact_mod_cast ha
  have hb : ((n : ℝ) + 1) * n.choose k = ((n + 1).choose (k + 1) : ℝ) * (k + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  apply (mul_left_cancel₀ hc.ne' :
    ((n + 1).choose (k + 1) : ℝ) * _ = ((n + 1).choose (k + 1) : ℝ) * _ → _)
  linear_combination ((n : ℝ) + 1) * h +
    (1 - (p : ℝ)) * scaledCount q (k + 1) * ha' + (p : ℝ) * scaledCount q k * hb

private theorem scaledCount_contiguous {n : ℕ} (q : Fin n → I) :
    ∀ i j k, i ≤ j → j ≤ k → 0 < scaledCount q i → 0 < scaledCount q k → 0 < scaledCount q j := by
  suffices ∀ i j k, i ≤ j → j ≤ k → 0 < (poissonBinomial q).real {i} →
      0 < (poissonBinomial q).real {k} → 0 < (poissonBinomial q).real {j} by
    simpa only [scaledCount_pos_iff]
  induction n with
  | zero =>
    intro i j k _ hjk _ hk
    have h : k = 0 := by
      by_contra h
      rw [poissonBinomial_real_singleton_of_lt q (by omega)] at hk
      exact lt_irrefl _ hk
    obtain rfl : j = k := by omega
    exact hk
  | succ n ih =>
    let p := q 0
    let v : Fin n → I := fun i => q i.succ
    have hq : Fin.cons p v = q := by
      funext i
      exact Fin.cases (by simp [p]) (fun j => by simp [v]) i
    rw [← hq]
    let A (k : ℕ) := (poissonBinomial v).real {k}
    let B (k : ℕ) := (poissonBinomial (Fin.cons p v)).real {k}
    have h0 : B 0 = (1 - (p : ℝ)) * A 0 := (poissonBinomial_cons_real_singleton p v 0).1
    have hS (k : ℕ) : B (k + 1) = (1 - (p : ℝ)) * A (k + 1) + (p : ℝ) * A k :=
      (poissonBinomial_cons_real_singleton p v k).2
    change ∀ i j k, i ≤ j → j ≤ k → 0 < B i → 0 < B k → 0 < B j
    intro i j k hij hjk hi hk
    by_cases he₁ : i = j
    · simpa [← he₁] using hi
    by_cases he₂ : j = k
    · simpa [he₂] using hk
    have hold (t : ℕ) (ht : 0 < B t) :
        ∃ u, u ≤ t ∧ t ≤ u + 1 ∧ 0 < A u := by
      cases t with
      | zero =>
        rw [h0] at ht
        exact ⟨0, le_rfl, by omega,
          pos_of_mul_pos_right ht (sub_nonneg.mpr p.2.2)⟩
      | succ t =>
        rw [hS] at ht
        rcases lt_or_ge 0 ((1 - (p : ℝ)) * A (t + 1)) with h | h
        · exact ⟨t + 1, le_rfl, by omega, pos_of_mul_pos_right h (sub_nonneg.mpr p.2.2)⟩
        · exact ⟨t, by omega, le_rfl, pos_of_mul_pos_right (by linarith) p.2.1⟩
    have hA (t : ℕ) : 0 ≤ A t := measureReal_nonneg
    obtain ⟨u, hui, _, hu⟩ := hold i hi
    obtain ⟨w, _, hkw, hw⟩ := hold k hk
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hmiddle := ih v u (j' + 1) w (by omega) (by omega) hu hw
    have hbefore := ih v u j' w (by omega) (by omega) hu hw
    rw [hS]
    have h₁ := mul_nonneg (sub_nonneg.mpr p.2.2) (hA (j' + 1))
    have h₂ := mul_nonneg p.2.1 (hA j')
    have hh : (1 - (p : ℝ)) * A (j' + 1) + (p : ℝ) * A j' ≠ 0 := by
      intro he
      have hp₁ : (1 - (p : ℝ)) * A (j' + 1) = 0 := by linarith
      have hp₂ : (p : ℝ) * A j' = 0 := by linarith
      change 0 < A (j' + 1) at hmiddle
      change 0 < A j' at hbefore
      have h₃ := (mul_eq_zero.mp hp₁).resolve_right hmiddle.ne'
      have h₄ := (mul_eq_zero.mp hp₂).resolve_right hbefore.ne'
      linarith
    exact lt_of_le_of_ne (add_nonneg h₁ h₂) (Ne.symm hh)

private theorem weighted_adjacent_le {x y a b c d p q : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (h₁ : a * c ≤ b ^ 2) (h₂ : b * d ≤ c ^ 2)
    (h₃ : a * d ≤ b * c) :
    ((y + 1) * q * b + (x - 1) * p * a) * ((y - 1) * q * d + (x + 1) * p * c) ≤
      (y * q * c + x * p * b) ^ 2 := by
  apply sub_nonneg.mp
  have hx' := sub_nonneg.mpr hx
  have hy' := sub_nonneg.mpr hy
  have hxp : 0 ≤ x + 1 := by linarith
  have hyp : 0 ≤ y + 1 := by linarith
  calc
    _ = (q * c - p * b) ^ 2 +
        (y + 1) * (y - 1) * q ^ 2 * (c ^ 2 - b * d) +
        (x - 1) * (x + 1) * p ^ 2 * (b ^ 2 - a * c) +
        (x - 1) * (y - 1) * p * q * (b * c - a * d) := by ring
    _ ≥ 0 := by
      have h₁' := sub_nonneg.mpr h₁
      have h₂' := sub_nonneg.mpr h₂
      have h₃' := sub_nonneg.mpr h₃
      positivity

private theorem mul_next_le_of_mul_middle_le {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : a * c ≤ b ^ 2) (h₂ : b * d ≤ c ^ 2)
    (hmid : 0 < a → 0 < d → 0 < b ∧ 0 < c) : a * d ≤ b * c := by
  by_cases hp : 0 < a ∧ 0 < d
  · obtain ⟨hb', hc'⟩ := hmid hp.1 hp.2
    apply le_of_mul_le_mul_right _ (mul_pos hb' hc')
    calc
      _ = a * c * (b * d) := by ring
      _ ≤ b ^ 2 * c ^ 2 := mul_le_mul h₁ h₂ (mul_nonneg hb hd) (sq_nonneg _)
      _ = _ := by ring
  · rw [not_and_or] at hp
    rcases hp with h | h
    · rw [le_antisymm (not_lt.mp h) ha, zero_mul]; exact mul_nonneg hb hc
    · rw [le_antisymm (not_lt.mp h) hd, mul_zero]; exact mul_nonneg hb hc

private theorem scaledCount_cons_any {n k : ℕ} (p : I) (q : Fin n → I) (hk : k ≤ n + 1) :
    ((n : ℝ) + 1) * scaledCount (Fin.cons p q) k =
      ((n : ℝ) + 1 - k) * (1 - (p : ℝ)) * scaledCount q k +
        (k : ℝ) * p * (if k = 0 then 0 else scaledCount q (k - 1)) := by
  cases k with
  | zero => rw [scaledCount_cons_zero]; simp; ring
  | succ k =>
    have h := scaledCount_cons_succ p q (show k ≤ n by omega)
    simp only [Nat.cast_succ, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
    convert h using 2
    ring

private theorem scaledCount_adjacent {n : ℕ} (q : Fin n → I) (j : ℕ) :
    scaledCount q j * scaledCount q (j + 2) ≤ scaledCount q (j + 1) ^ 2 := by
  induction n generalizing j with
  | zero =>
    rw [show scaledCount q (j + 2) = 0 by simp [scaledCount], mul_zero]
    exact sq_nonneg _
  | succ n ih =>
    by_cases hj : j + 2 ≤ n + 1
    swap
    · rw [show scaledCount q (j + 2) = 0 by simp [scaledCount, hj], mul_zero]
      exact sq_nonneg _
    let p := q 0
    let v : Fin n → I := fun i => q i.succ
    have he : Fin.cons p v = q := by
      funext i
      exact Fin.cases (by simp [p]) (fun j => by simp [v]) i
    let a := if j = 0 then 0 else scaledCount v (j - 1)
    let b := scaledCount v j
    let c := scaledCount v (j + 1)
    let d := scaledCount v (j + 2)
    let x := (j : ℝ) + 1
    let y := (n : ℝ) - j
    have hx : 1 ≤ x := by unfold x; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hy : 1 ≤ y := by
      have h : (j : ℝ) + 1 ≤ n := by exact_mod_cast (show j + 1 ≤ n by omega)
      dsimp only [y]; linarith
    have ha : 0 ≤ a := by
      dsimp only [a]
      split_ifs <;> first | exact le_rfl | exact scaledCount_nonneg _ _
    have hb : 0 ≤ b := scaledCount_nonneg _ _
    have hc : 0 ≤ c := scaledCount_nonneg _ _
    have hd : 0 ≤ d := scaledCount_nonneg _ _
    have h₁ : a * c ≤ b ^ 2 := by
      by_cases hj0 : j = 0
      · simpa [a, hj0] using sq_nonneg b
      · have h := ih v (j - 1)
        rw [show j - 1 + 2 = j + 1 by omega, show j - 1 + 1 = j by omega] at h
        simpa only [a, hj0, ite_false] using h
    have h₂ : b * d ≤ c ^ 2 := ih v j
    have h₃ := mul_next_le_of_mul_middle_le ha hb hc hd h₁ h₂ (by
      intro hap hdp
      have hj0 : j ≠ 0 := by
        intro he
        simp [a, he] at hap
      have hap' : 0 < scaledCount v (j - 1) := by simpa only [a, hj0, ite_false] using hap
      refine ⟨scaledCount_contiguous v (j - 1) j (j + 2) (by omega) (by omega) hap' hdp,
        scaledCount_contiguous v (j - 1) (j + 1) (j + 2) (by omega) (by omega) hap' hdp⟩)
    have h := weighted_adjacent_le hx hy p.2.1 (sub_nonneg.mpr p.2.2) h₁ h₂ h₃
    have e₁ : ((n : ℝ) + 1) * scaledCount q j =
        (y + 1) * (1 - (p : ℝ)) * b + (x - 1) * p * a := by
      rw [← he, scaledCount_cons_any p v (by omega)]
      simp only [a, b, x, y]
      ring
    have e₂ : ((n : ℝ) + 1) * scaledCount q (j + 1) =
        y * (1 - (p : ℝ)) * c + x * p * b := by
      rw [← he, scaledCount_cons_succ p v (by omega)]
    have e₃ : ((n : ℝ) + 1) * scaledCount q (j + 2) =
        (y - 1) * (1 - (p : ℝ)) * d + (x + 1) * p * c := by
      rw [← he, scaledCount_cons_succ (k := j + 1) p v (by omega)]
      simp only [x, y, c, d, Nat.cast_add, Nat.cast_one]
      ring
    rw [← e₁, ← e₂, ← e₃] at h
    have hN : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
    apply le_of_mul_le_mul_left _ hN
    convert h using 1 <;> ring

/-- Ehm's Theorem 4. For an interior mean success probability, the likelihood ratios against
the matching binomial law satisfy the adjacent log-concavity inequalities and have contiguous
positive support on `0, …, n`. -/
theorem poissonBinomial_likelihood_ratio_log_concave {n : ℕ} (q : Fin n → I)
    (h0 : 0 < (meanProb q : ℝ)) (h1 : (meanProb q : ℝ) < 1) :
    let L (k : ℕ) := (poissonBinomial q).real {k} / (Bin(n, meanProb q)).real {k}
    (∀ j, j + 2 ≤ n → L j * L (j + 2) ≤ L (j + 1) ^ 2) ∧
      (∀ i j k, i ≤ j → j ≤ k → k ≤ n → 0 < L i → 0 < L k → 0 < L j) := by
  intro L
  let θ : ℝ := meanProb q
  let w (j : ℕ) := θ ^ j * (1 - θ) ^ (n - j)
  have hw (j : ℕ) : 0 < w j := mul_pos (pow_pos h0 _) (pow_pos (sub_pos.mpr h1) _)
  have hratio (j : ℕ) (hj : j ≤ n) : L j = scaledCount q j / w j := by
    have hc : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
    simp only [L, binomial_real_eq_binomialMass, binomialMass, count_mass_eq_choose_mul, w, θ]
    field_simp
  constructor
  · intro j hj
    rw [hratio j (by omega), hratio (j + 2) hj, hratio (j + 1) (by omega),
      div_mul_div_comm, div_pow]
    have hpow : w j * w (j + 2) = w (j + 1) ^ 2 := by
      simp only [w, pow_add, pow_one]
      rw [show n - j = n - (j + 2) + 2 by omega,
        show n - (j + 1) = n - (j + 2) + 1 by omega]
      simp only [pow_add, pow_one]
      ring
    rw [hpow]
    exact div_le_div_of_nonneg_right (scaledCount_adjacent q j) (sq_nonneg _)
  · intro i j k hij hjk hkn hi hk
    rw [hratio i (by omega), div_pos_iff_of_pos_right (hw i)] at hi
    rw [hratio k hkn, div_pos_iff_of_pos_right (hw k)] at hk
    rw [hratio j (by omega), div_pos_iff_of_pos_right (hw j)]
    exact scaledCount_contiguous q i j k hij hjk hi hk

end CausalInference.PoissonBinomial
