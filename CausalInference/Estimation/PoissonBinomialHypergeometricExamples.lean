/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialHypergeometricBound

/-!
# Worked examples for the hypergeometric law

* **Two draws from two red and two black balls.** The hypergeometric masses are
  `1/6, 2/3, 1/6`. The generating polynomial `(1 + 4z + z²)/6` has the roots `-2 ± √3`, so
  the success probabilities are `q = 1/(1 - ρ) = (3 ± √3)/6`, and the Poisson binomial law with
  these probabilities is the hypergeometric law. The polynomial `Q` of the derivative
  representation is `6x² + 6x + 1`. The mean is `1`, the second factorial moment is `1/3`, the
  mean success probability is `1/2`, and the spread is `1/6 = 2 (1/4)(1/3)`.
* **Bound (6) is attained.** The total variation to `Bin(2, 1/2)` is `1/3`, so `d = 1/6`, equal
  to `(2/3)(3/4)(1/3)`; the coarser bound is `1/3`.
* **Bound (7)** for four draws from four red and four black balls, where `rp(1 - p) = 1`:
  `d ≥ (1/21616)(3/7)`.

## Main results

* `hyperQ_two_two_two`, `iterate_derivative_two_two_two`, `hyperGen_two_two_two`,
  `bridge_two_two_two`, `hypergeometric_singleton_two_two_two`, `hyperMass_two_two_two`,
  `poissonBinomial_sqrtThree_eq_hypergeometric`,
  `moments_two_two_two`, `meanProb_sqrtThree`, `tvDist_hypergeometric_two_two_two`,
  `bound_six_two_two_two`, `bound_seven_four_four_four`.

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

/-! ### Two draws from two red and two black balls -/

/-- The polynomial `Q` of the derivative representation for `n₁ = n₂ = r = 2` is
`6x² + 6x + 1`, and it splits. -/
theorem hyperQ_two_two_two :
    hyperQ 2 2 2 = C 6 * X ^ 2 + C 6 * X + C 1 ∧ (hyperQ 2 2 2).Splits := by
  refine ⟨?_, splits_hyperQ le_rfl le_rfl⟩
  simp only [hyperQ, sum_range_succ, sum_range_zero]
  norm_num [Nat.choose]
  simp only [map_ofNat]
  ring

theorem hyperMass_two_two_two :
    hyperMass 2 2 2 0 = 1 / 6 ∧ hyperMass 2 2 2 1 = 2 / 3 ∧ hyperMass 2 2 2 2 = 1 / 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [hyperMass, Nat.choose]

theorem sqrt_three_lt_two : Real.sqrt 3 < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- The success probabilities `(3 + √3)/6` and `(3 - √3)/6`. -/
noncomputable def sqrtThreeTrials : Fin 2 → I :=
  ![⟨(3 + Real.sqrt 3) / 6, by positivity, by linarith [sqrt_three_lt_two]⟩,
    ⟨(3 - Real.sqrt 3) / 6, by linarith [sqrt_three_lt_two], by
      linarith [Real.sqrt_nonneg 3]⟩]

theorem sqrtThreeTrials_coeff (k : ℕ) :
    (poissonBinomialPoly sqrtThreeTrials).coeff k = hyperMass 2 2 2 k := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hP : poissonBinomialPoly sqrtThreeTrials = trialPoly (fun i => (sqrtThreeTrials i : ℝ))
    univ := rfl
  rw [hP]
  simp only [trialPoly, Fin.prod_univ_two, sqrtThreeTrials, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rcases k with _ | _ | _ | k
  · rw [coeff_bernoulliGenPoly_mul_zero, coeff_bernoulliGenPoly]
    norm_num [hyperMass, Nat.choose]
    linear_combination (-1 / 36 : ℝ) * h3
  · rw [coeff_bernoulliGenPoly_mul_succ _ _ 0, coeff_bernoulliGenPoly, coeff_bernoulliGenPoly]
    norm_num [hyperMass, Nat.choose]
    linear_combination (1 / 18 : ℝ) * h3
  · rw [coeff_bernoulliGenPoly_mul_succ _ _ 1, coeff_bernoulliGenPoly, coeff_bernoulliGenPoly]
    norm_num [hyperMass, Nat.choose]
    linear_combination (-1 / 36 : ℝ) * h3
  · rw [coeff_bernoulliGenPoly_mul_succ _ _ (k + 2), coeff_bernoulliGenPoly,
      coeff_bernoulliGenPoly]
    simp [hyperMass, show ¬ k + 3 ≤ 2 by omega, show k + 2 + 1 = k + 3 by omega]

/-- **Theorem A for two draws from two red and two black balls**: the Poisson binomial law with
success probabilities `(3 ± √3)/6` is the hypergeometric law. -/
theorem poissonBinomial_sqrtThree_eq_hypergeometric :
    poissonBinomial sqrtThreeTrials = hypergeometric 2 2 2 ∧
      ∃ q : Fin 2 → I, poissonBinomial q = hypergeometric 2 2 2 ∧
        ∀ k, (poissonBinomialPoly q).coeff k = hyperMass 2 2 2 k := by
  refine ⟨Measure.ext_of_singleton fun k => ?_,
    exists_poissonBinomial_eq_hypergeometric le_rfl le_rfl⟩
  rw [hypergeometric_singleton, ← ofReal_measureReal,
    (measureReal_poissonBinomial_singleton sqrtThreeTrials k).1, sqrtThreeTrials_coeff]

/-- The moments for `n₁ = n₂ = r = 2`: the weights sum to `1`, the mean is `1`, and the second
factorial moment is `1/3`. -/
theorem moments_two_two_two :
    ∑ k ∈ range 3, hyperMass 2 2 2 k = 1 ∧
      ∑ k ∈ range 3, hyperMass 2 2 2 k * k = 1 ∧
      ∑ k ∈ range 3, hyperMass 2 2 2 k * ((k : ℝ) * ((k : ℝ) - 1)) = 1 / 3 := by
  refine ⟨sum_hyperMass (n₂ := 2) le_rfl, ?_, ?_⟩
  · rw [sum_hyperMass_mul_self (n₂ := 2) le_rfl (by norm_num)]; norm_num
  · rw [sum_hyperMass_mul_mul_sub_one le_rfl le_rfl (by norm_num)]; norm_num

/-- The mean success probability is `1/2` and the spread is `1/6 = 2 (1/2)(1/2)(1/3)`. -/
theorem meanProb_sqrtThree :
    (meanProb sqrtThreeTrials : ℝ) = 1 / 2 ∧
      ∑ i, ((sqrtThreeTrials i : ℝ) - meanProb sqrtThreeTrials) ^ 2 = 1 / 6 := by
  obtain ⟨hm, hD⟩ := meanProb_eq_and_sum_sq_eq (n₁ := 2) (n₂ := 2) le_rfl le_rfl (by norm_num)
    sqrtThreeTrials sqrtThreeTrials_coeff
  have hm' : (meanProb sqrtThreeTrials : ℝ) = 1 / 2 := by rw [hm]; norm_num
  refine ⟨hm', ?_⟩
  rw [hD, hm']; norm_num

/-- The binomial point `p = 1/2` as an element of `[0, 1]`. -/
noncomputable def halfPoint : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- **The exact total variation** between the hypergeometric law `(1/6, 2/3, 1/6)` and
`Bin(2, 1/2) = (1/4, 1/2, 1/4)` is `1/3`. -/
theorem tvDist_hypergeometric_two_two_two :
    tvDist (hypergeometric 2 2 2) Bin(2, halfPoint) = 1 / 3 := by
  have hθ : meanProb sqrtThreeTrials = halfPoint :=
    Subtype.ext (by rw [meanProb_sqrtThree.1]; rfl)
  rw [← poissonBinomial_sqrtThree_eq_hypergeometric.1, ← hθ, tvDist_poissonBinomial_binomial_eq]
  simp only [sum_range_succ, sum_range_zero, poissonBinomial_real_eq_coeff,
    binomial_real_eq_binomialMass, binomialMass, meanProb_sqrtThree.1]
  have hP : trialPoly (fun i => (sqrtThreeTrials i : ℝ)) univ =
    poissonBinomialPoly sqrtThreeTrials := rfl
  simp only [hP, sqrtThreeTrials_coeff, hyperMass]
  norm_num [Nat.choose, abs_of_neg, abs_of_pos]

/-- **Bound (6) is attained for two draws from two red and two black balls**: `d = 1/6` and the
bound is `(2/3)(1 - 1/8 - 1/8)(1/3) = 1/6`; the coarser bound is `1/3`. -/
theorem bound_six_two_two_two :
    tvDist (hypergeometric 2 2 2) Bin(2, halfPoint) / 2 ≤
        (2 : ℕ) / ((2 : ℕ) + 1) * (1 - ((halfPoint : ℝ)) ^ (2 + 1) - (1 - halfPoint) ^ (2 + 1)) *
          (((2 : ℕ) - 1) / ((2 : ℕ) + (2 : ℕ) - 1)) ∧
      tvDist (hypergeometric 2 2 2) Bin(2, halfPoint) / 2 ≤
        ((2 : ℕ) - 1) / ((2 : ℕ) + (2 : ℕ) - 1) ∧
      tvDist (hypergeometric 2 2 2) Bin(2, halfPoint) / 2 =
        (2 : ℝ) / 3 * (1 - (1 / 2) ^ 3 - (1 / 2) ^ 3) * (1 / 3) := by
  obtain ⟨h1, h2⟩ := half_tvDist_hypergeometric_le (n₁ := 2) (n₂ := 2) (r := 2) le_rfl le_rfl
    (by norm_num) halfPoint (by simp [halfPoint]; norm_num)
  refine ⟨h1, h2, ?_⟩
  rw [tvDist_hypergeometric_two_two_two]; norm_num

/-! ### The steps of Theorem A for `n₁ = n₂ = r = 2` -/

/-- **Rolle and the derivative representation for `n₁ = n₂ = r = 2`**: the second derivative of
`x²(x + 1)²` is `2! · Q = 12x² + 12x + 2`, and it splits, as does the first derivative. -/
theorem iterate_derivative_two_two_two :
    derivative^[2] (X ^ 2 * (X + C 1) ^ 2 : ℝ[X]) = C 12 * X ^ 2 + C 12 * X + C 2 ∧
      (derivative (X ^ 2 * (X + C 1) ^ 2 : ℝ[X])).Splits ∧
      (derivative^[2] (X ^ 2 * (X + C 1) ^ 2 : ℝ[X])).Splits := by
  have hW : (X ^ 2 * (X + C 1) ^ 2 : ℝ[X]).Splits :=
    (Splits.X_pow _).mul ((Splits.X_add_C 1).pow _)
  refine ⟨?_, splits_derivative hW, splits_iterate_derivative hW 2⟩
  rw [iterate_derivative_X_pow_mul_X_add_one_pow le_rfl le_rfl, hyperQ_two_two_two.1]
  simp only [Nat.factorial, Nat.sub_self, pow_zero, mul_one]
  simp only [mul_add, ← mul_assoc, ← C_mul]
  norm_num

/-- **The ingredients of Theorem A for `n₁ = n₂ = r = 2`**: `Q(0) = 1`, `Q ≠ 0`,
`deg Q ≤ 2`, `H = 1 + 4z + z²` has degree `2`, `H(1) = 6`, its coefficient at `1` is `4`,
`H(1/2) = (1/2)² Q(1) = 13/4`, and `H` splits. -/
theorem hyperGen_two_two_two :
    (hyperQ 2 2 2).eval 0 = 1 ∧ hyperQ 2 2 2 ≠ 0 ∧ (hyperQ 2 2 2).natDegree ≤ 2 ∧
      (hyperGen 2 2 2).natDegree = 2 ∧ (hyperGen 2 2 2).eval 1 = 6 ∧
      (hyperGen 2 2 2).coeff 1 = 4 ∧ (hyperGen 2 2 2).eval (1 / 2) = 13 / 4 ∧
      (hyperGen 2 2 2).Splits ∧
      hyperGen 2 2 2 = C (hyperQ 2 2 2).leadingCoeff *
        (1 - X) ^ (2 - Multiset.card (hyperQ 2 2 2).roots) *
          ((hyperQ 2 2 2).roots.map fun ρ => C (1 + ρ) * X - C ρ).prod := by
  have hQ1 : (hyperQ 2 2 2).eval 1 = 13 := by
    rw [hyperQ_two_two_two.1]; simp; norm_num
  have h12 := eval_hyperGen_eq (z := 1 / 2) (by norm_num) 2 2 2
  have hc := coeff_hyperGen 2 2 2 1
  refine ⟨by rw [eval_zero_hyperQ]; norm_num [Nat.choose], hyperQ_ne_zero 2 le_rfl,
    natDegree_hyperQ_le 2 2 2, natDegree_hyperGen le_rfl, ?_, ?_, ?_, splits_hyperGen le_rfl le_rfl,
    hyperGen_eq_prod le_rfl le_rfl⟩
  · rw [eval_one_hyperGen]; norm_num [Nat.choose]
  · rw [hc]; norm_num [Nat.choose]
  · rw [h12]; norm_num; rw [hQ1]; norm_num

/-- **The bridge for `n₁ = n₂ = r = 2`**: the roots of `(1 + 4z + z²)/6` are `≤ 0`, the factor
`z + 1` is `2 (z/2 + 1/2)`, and the polynomial is a Poisson binomial generating polynomial with
two trials. -/
theorem bridge_two_two_two :
    (∀ ρ ∈ (C (1 / 6) * hyperGen 2 2 2).roots, ρ ≤ 0) ∧
      (X - C (-1) : ℝ[X]) = C (1 - -1) * bernoulliGenPoly (1 / (1 - -1)) ∧
      ∃ q : Fin 2 → I, poissonBinomialPoly q = C (1 / 6) * hyperGen 2 2 2 := by
  have hdeg : (C (1 / 6 : ℝ) * hyperGen 2 2 2).natDegree = 2 := by
    rw [natDegree_C_mul (by norm_num), natDegree_hyperGen le_rfl]
  have hs : (C (1 / 6 : ℝ) * hyperGen 2 2 2).Splits :=
    (Splits.C _).mul (splits_hyperGen le_rfl le_rfl)
  have hc : ∀ k, 0 ≤ (C (1 / 6 : ℝ) * hyperGen 2 2 2).coeff k := fun k => by
    rw [coeff_C_mul, coeff_hyperGen]; split_ifs <;> positivity
  have h1 : (C (1 / 6 : ℝ) * hyperGen 2 2 2).eval 1 = 1 := by
    rw [eval_mul, eval_C, eval_one_hyperGen]; norm_num [Nat.choose]
  exact ⟨fun ρ hρ => nonpos_of_mem_roots hc h1 hρ,
    X_sub_C_eq_C_mul_bernoulliGenPoly (by norm_num), exists_poissonBinomialPoly_eq hdeg hs hc h1⟩

/-- The hypergeometric mass at `1`, the weight formula at `k = 1`, and the factorial identity
`C(2, 1) (2! · 2!) = 2! (C(2, 1) C(2, 1))` behind the Leibniz representation. -/
theorem hypergeometric_singleton_two_two_two :
    hypergeometric 2 2 2 {1} = ENNReal.ofReal (2 / 3) ∧
      hyperMass 2 2 2 1 = (Nat.choose 2 1 : ℝ) * Nat.choose 2 1 / Nat.choose 4 2 ∧
      Nat.choose 2 1 * (Nat.descFactorial 2 1 * Nat.descFactorial 2 1) =
        Nat.factorial 2 * (Nat.choose 2 1 * Nat.choose 2 1) := by
  refine ⟨by rw [hypergeometric_singleton, hyperMass_two_two_two.2.1], ?_,
    choose_mul_descFactorial_mul (n₁ := 2) (n₂ := 2) (r := 2) (k := 1) (by norm_num)⟩
  exact hyperMass_of_le (by norm_num)

/-! ### Four draws from four red and four black balls -/

/-- **Bound (7) for four draws from four red and four black balls**: `rp(1 - p) = 1`, so
`d(H, Bin(4, 1/2)) ≥ (1/21616)(3/7)`. -/
theorem bound_seven_four_four_four :
    1 / 21616 * (3 / 7 : ℝ) ≤ tvDist (hypergeometric 4 4 4) Bin(4, halfPoint) / 2 := by
  have h := le_half_tvDist_hypergeometric (n₁ := 4) (n₂ := 4) (r := 4) le_rfl le_rfl
    (by norm_num) halfPoint (by simp [halfPoint]; norm_num) (by simp [halfPoint]; norm_num)
  norm_num at h ⊢
  linarith

end PoissonBinomial

end CausalInference
