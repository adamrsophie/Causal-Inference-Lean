/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialFourierIdentities
public import CausalInference.Estimation.PoissonBinomialEhmBound

/-!
# Worked examples for the Poisson binomial law

* **Three trials with success probabilities `1/2, 1/4, 1/4`.** The Fourier formula with `C = i`
  gives the masses `9/32, 15/32, 7/32, 1/32`; the binomial law `Bin(3, 1/3)` has masses
  `8/27, 12/27, 6/27, 1/27`; the total variation is `7/144`; Ehm's bound is `2 (8/9) (1/24) =
  2/27`; the Stein lower bound reads `1/24 ≤ 9 (7/144)`. The mean is `1`, so the printed moment
  formula fails; two added trials and the factored polynomial are computed.
* **Two trials with success probabilities `3/4, 1/4`.** The total variation `1/4` equals Ehm's
  bound.

## Main results

* `threeTrials_masses`, `binomial_three_masses`, `tvDist_threeTrials`, `tvDist_threeTrials_le`,
  `abs_threeTrials_one_le`, `sum_sq_threeTrials_le`, `steinWeight_threeTrials`,
  `variance_threeTrials`, `tvDist_threeTrials_le_variance`, `ehmConst_three_le_min`.
* `printed_moment_ne_threeTrials`, `tail_cons_cons_threeTrials`,
  `poissonBinomialPoly_threeTrials`, `choose_two_one_eq_sum_cos`.
* `tvDist_twoTrials`.

## References

* M. Fernández and S. Williams, *Closed-Form Expression for the Poisson-Binomial Probability
  Density Function*, IEEE Transactions on Aerospace and Electronic Systems 46 (2010), 803-817.
* W. Ehm, *Binomial approximation to the Poisson binomial distribution*, Statistics &
  Probability Letters 11 (1991), 7-16.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace CausalInference

namespace PoissonBinomial

open NetworkMetaRegression

/-! ### Three trials with success probabilities `1/2, 1/4, 1/4` -/

/-- The success probabilities `(1/2, 1/4, 1/4)`. -/
noncomputable def threeTrials : Fin 3 → I :=
  ![⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩,
    ⟨1 / 4, by norm_num, by norm_num⟩]

/-- For three trials the Fourier root `exp(2πi / 4)` is `i`. -/
theorem fourierRoot_three : fourierRoot 3 = Complex.I := by
  rw [fourierRoot, show 2 * (Real.pi : ℂ) * Complex.I / ((3 : ℕ) + 1) = Real.pi / 2 * Complex.I by
    push_cast; ring, Complex.exp_pi_div_two_mul_I]

/-- **The masses by the Fourier formula**: `P(K = 0, 1, 2, 3) = 9/32, 15/32, 7/32, 1/32`, each
computed from `(1/4) ∑_{l = 0}^{3} i^{-lk} ∏ₘ (1 + (i^l - 1) pₘ)`. -/
theorem threeTrials_masses :
    (poissonBinomial threeTrials).real {0} = 9 / 32 ∧
      (poissonBinomial threeTrials).real {1} = 15 / 32 ∧
      (poissonBinomial threeTrials).real {2} = 7 / 32 ∧
      (poissonBinomial threeTrials).real {3} = 1 / 32 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := poissonBinomial_real_singleton_eq_sum_fourierRoot threeTrials (k := 0)
      (by norm_num)
    rw [fourierRoot_three] at h
    simp only [complexGenFun, Fin.prod_univ_three, threeTrials, sum_range_succ,
      sum_range_zero] at h
    norm_num [pow_succ, Complex.ext_iff] at h
    exact_mod_cast h
  · have h := poissonBinomial_real_singleton_eq_sum_fourierRoot threeTrials (k := 1)
      (by norm_num)
    rw [fourierRoot_three] at h
    simp only [complexGenFun, Fin.prod_univ_three, threeTrials, sum_range_succ,
      sum_range_zero] at h
    norm_num [pow_succ, Complex.ext_iff] at h
    exact_mod_cast h
  · have h := poissonBinomial_real_singleton_eq_sum_fourierRoot threeTrials (k := 2)
      (by norm_num)
    rw [fourierRoot_three] at h
    simp only [complexGenFun, Fin.prod_univ_three, threeTrials, sum_range_succ,
      sum_range_zero] at h
    norm_num [pow_succ, Complex.ext_iff] at h
    exact_mod_cast h
  · have h := poissonBinomial_real_singleton_eq_sum_fourierRoot threeTrials (k := 3)
      (by norm_num)
    rw [fourierRoot_three] at h
    simp only [complexGenFun, Fin.prod_univ_three, threeTrials, sum_range_succ,
      sum_range_zero] at h
    norm_num [pow_succ, Complex.ext_iff] at h
    exact_mod_cast h

theorem meanProb_threeTrials : (meanProb threeTrials : ℝ) = 1 / 3 := by
  change (∑ i, (threeTrials i : ℝ)) / 3 = 1 / 3
  simp only [Fin.sum_univ_three, threeTrials]
  norm_num

/-- The masses of `Bin(3, 1/3)`: `8/27, 12/27, 6/27, 1/27`. -/
theorem binomial_three_masses :
    Bin(3, meanProb threeTrials).real {0} = 8 / 27 ∧
      Bin(3, meanProb threeTrials).real {1} = 12 / 27 ∧
      Bin(3, meanProb threeTrials).real {2} = 6 / 27 ∧
      Bin(3, meanProb threeTrials).real {3} = 1 / 27 := by
  simp only [binomial_real_eq_binomialMass, binomialMass, meanProb_threeTrials]
  norm_num [Nat.choose]

/-- **The exact total variation**: `∑ₖ |P(k) - Bin(3, 1/3)(k)| = 7/144`. -/
theorem tvDist_threeTrials :
    tvDist (poissonBinomial threeTrials) Bin(3, meanProb threeTrials) = 7 / 144 := by
  obtain ⟨p0, p1, p2, p3⟩ := threeTrials_masses
  obtain ⟨b0, b1, b2, b3⟩ := binomial_three_masses
  rw [tvDist_poissonBinomial_binomial_eq]
  simp only [sum_range_succ, sum_range_zero, p0, p1, p2, p3, b0, b1, b2, b3]
  norm_num [abs_of_neg, abs_of_pos]

theorem sum_sq_threeTrials :
    ∑ i, ((threeTrials i : ℝ) - meanProb threeTrials) ^ 2 = 1 / 24 := by
  rw [meanProb_threeTrials]
  simp only [Fin.sum_univ_three, threeTrials]
  norm_num

theorem ehmConst_three : ehmConst 3 (1 / 3) = 8 / 9 := by
  norm_num [ehmConst]

/-- **Ehm's bound for the three trials**: the bound `2 (8/9) (1/24) = 2/27` on the total
variation, against the exact value `7/144`. -/
theorem tvDist_threeTrials_le :
    tvDist (poissonBinomial threeTrials) Bin(3, meanProb threeTrials) ≤ 2 / 27 ∧
      (7 / 144 : ℝ) ≤ 2 / 27 := by
  have h := tvDist_poissonBinomial_binomial_le threeTrials
  rw [sum_sq_threeTrials, meanProb_threeTrials, ehmConst_three] at h
  exact ⟨by linarith, by norm_num⟩

/-- The setwise form of Ehm's bound for the three trials at `A = {1}`:
`|15/32 - 12/27| = 7/288 ≤ 1/27`. -/
theorem abs_threeTrials_one_le :
    |(poissonBinomial threeTrials).real {1} - Bin(3, meanProb threeTrials).real {1}| ≤ 1 / 27 := by
  have h := abs_sum_poissonBinomial_sub_binomial_le threeTrials {1}
  rw [sum_singleton, sum_sq_threeTrials, meanProb_threeTrials, ehmConst_three] at h
  linarith

/-- The Stein lower bound for the three trials: `1/24 ≤ 9 tvDist = 7/16`. -/
theorem sum_sq_threeTrials_le :
    ∑ i, ((threeTrials i : ℝ) - meanProb threeTrials) ^ 2 ≤
      (3 : ℝ) ^ 2 * tvDist (poissonBinomial threeTrials) Bin(3, meanProb threeTrials) ∧
      (1 / 24 : ℝ) ≤ 3 ^ 2 * (7 / 144) := by
  have h := sum_sq_le_mul_tvDist threeTrials
  push_cast at h
  exact ⟨h, by norm_num⟩

/-- The Stein weights of the three trials are nonnegative and sum to `1/24`. -/
theorem steinWeight_threeTrials (j : ℕ) :
    0 ≤ steinWeight (fun i => (threeTrials i : ℝ)) (1 / 3) j ∧
      ∑ j ∈ range 4, steinWeight (fun i => (threeTrials i : ℝ)) (1 / 3) j = 1 / 24 := by
  have hπ : ∑ i, (threeTrials i : ℝ) = Fintype.card (Fin 3) * (1 / 3 : ℝ) := by
    rw [sum_eq_mul_meanProb, meanProb_threeTrials]; simp
  have hp : ∀ i, 0 ≤ (threeTrials i : ℝ) ∧ (threeTrials i : ℝ) ≤ 1 :=
    fun i => ⟨(threeTrials i).2.1, (threeTrials i).2.2⟩
  refine ⟨steinWeight_nonneg hp hπ j, ?_⟩
  have h := sum_steinWeight (fun i => (threeTrials i : ℝ)) hπ
  rw [show (1 / 3 : ℝ) = meanProb threeTrials from meanProb_threeTrials.symm, ← sum_sq_threeTrials]
  simpa [meanProb_threeTrials] using h

/-- **The variance of the three trials** through the spread identity: `Var S = 2/3 - 1/24 = 5/8`. -/
theorem variance_threeTrials :
    variance (fun k : ℕ => (k : ℝ)) (poissonBinomial threeTrials) = 5 / 8 := by
  have h := sum_sq_eq_sub_variance threeTrials
  rw [sum_sq_threeTrials, meanProb_threeTrials] at h
  push_cast at h
  linarith

/-- **The bound through the variance for the three trials**: with `r = 1 - (5/8) / (2/3) = 1/16`,
the bound is `2 (3/4) (64/81) (1/16) = 2/27`. -/
theorem tvDist_threeTrials_le_variance :
    tvDist (poissonBinomial threeTrials) Bin(3, meanProb threeTrials) ≤ 2 / 27 := by
  have h := tvDist_poissonBinomial_binomial_le_variance threeTrials
    (by rw [meanProb_threeTrials]; norm_num) (by rw [meanProb_threeTrials]; norm_num)
  rw [variance_threeTrials, meanProb_threeTrials] at h
  norm_num at h
  linarith

/-- **The constant for three trials at `π = 1/3`** lies below both `9/8` and `1`. -/
theorem ehmConst_three_le_min :
    ehmConst 3 (1 / 3) ≤ min (1 / ((3 + 1) * (1 / 3) * (1 - 1 / 3))) 1 := by
  exact_mod_cast ehmConst_le_min (n := 3) (π := 1 / 3) (by norm_num) (by norm_num)

/-! ### Two trials: the bound is attained -/

/-- The success probabilities `(3/4, 1/4)`. -/
noncomputable def twoTrials : Fin 2 → I :=
  ![⟨3 / 4, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩]

theorem twoTrials_masses :
    (poissonBinomial twoTrials).real {0} = 3 / 16 ∧
      (poissonBinomial twoTrials).real {1} = 10 / 16 ∧
      (poissonBinomial twoTrials).real {2} = 3 / 16 := by
  simp only [poissonBinomial_real_eq_coeff, trialPoly, Fin.prod_univ_two, twoTrials,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_bernoulliGenPoly_mul_zero, coeff_bernoulliGenPoly]; norm_num
  · rw [coeff_bernoulliGenPoly_mul_succ _ _ 0, coeff_bernoulliGenPoly, coeff_bernoulliGenPoly]
    norm_num
  · rw [coeff_bernoulliGenPoly_mul_succ _ _ 1, coeff_bernoulliGenPoly, coeff_bernoulliGenPoly]
    norm_num

theorem meanProb_twoTrials : (meanProb twoTrials : ℝ) = 1 / 2 := by
  change (∑ i, (twoTrials i : ℝ)) / 2 = 1 / 2
  simp only [Fin.sum_univ_two, twoTrials]
  norm_num

/-- **Equality in Ehm's bound for two trials** (Ehm 1991, Remark 2, at `(3/4, 1/4)`): the total
variation `1/4` equals the bound `2 · 1 · (1/8)`. -/
theorem tvDist_twoTrials :
    tvDist (poissonBinomial twoTrials) Bin(2, meanProb twoTrials) = 1 / 4 ∧
      2 * ehmConst 2 (meanProb twoTrials) *
        ∑ i, ((twoTrials i : ℝ) - meanProb twoTrials) ^ 2 = 1 / 4 := by
  obtain ⟨p0, p1, p2⟩ := twoTrials_masses
  refine ⟨?_, ?_⟩
  · rw [tvDist_poissonBinomial_binomial_eq]
    simp only [sum_range_succ, sum_range_zero, p0, p1, p2, binomial_real_eq_binomialMass,
      binomialMass, meanProb_twoTrials]
    norm_num [Nat.choose, abs_of_neg, abs_of_pos]
  · rw [meanProb_twoTrials]
    simp only [Fin.sum_univ_two, twoTrials, ehmConst]
    norm_num

/-- **The printed moment formula fails for the three trials**: their mean is `1`, so the
expression of equation (27) of Fernández and Williams (2010) is not the mean. -/
theorem printed_moment_ne_threeTrials :
    ((3 : ℕ) + 1 : ℂ) ^ (1 - 1) / (2 * Real.pi * Complex.I) ^ 1 *
        iteratedDeriv 1 (circleGenFun threeTrials) 0 ≠
      ((∑ k ∈ range (3 + 1), (k : ℝ) ^ 1 * (poissonBinomial threeTrials).real {k} : ℝ) : ℂ) := by
  obtain ⟨p0, p1, p2, p3⟩ := threeTrials_masses
  refine printed_moment_ne threeTrials (by norm_num) le_rfl ?_
  simp only [sum_range_succ, sum_range_zero, p0, p1, p2, p3]
  norm_num

/-- **Two additional trials** for the three trials: adding two trials with success probability
`c` gives at least two successes with probability `-(3/16) c² + (15/16) c + 1/4`, and the
quadratic root formula recovers `c`. -/
theorem tail_cons_cons_threeTrials (c : I) :
    ∑ t ∈ Ico 2 (3 + 3), (poissonBinomial (Fin.cons c (Fin.cons c threeTrials) :
        Fin (3 + 2) → I)).real {t} = -(3 / 16) * c ^ 2 + 15 / 16 * c + 1 / 4 ∧
      ((c : ℝ) = (-(15 / 32) + Real.sqrt ((15 / 32) ^ 2 + ((∑ t ∈ Ico 2 (3 + 3),
          (poissonBinomial (Fin.cons c (Fin.cons c threeTrials) : Fin (3 + 2) → I)).real {t}) -
            1 / 4) * (-(3 / 16)))) / (-(3 / 16)) ∨
        (c : ℝ) = (-(15 / 32) - Real.sqrt ((15 / 32) ^ 2 + ((∑ t ∈ Ico 2 (3 + 3),
          (poissonBinomial (Fin.cons c (Fin.cons c threeTrials) : Fin (3 + 2) → I)).real {t}) -
            1 / 4) * (-(3 / 16)))) / (-(3 / 16))) := by
  obtain ⟨p0, p1, p2, p3⟩ := threeTrials_masses
  have hT : ∑ t ∈ Ico 2 (3 + 1), (poissonBinomial threeTrials).real {t} = 1 / 4 := by
    rw [show Ico 2 (3 + 1) = {2, 3} by decide, sum_pair (by norm_num), p2, p3]; norm_num
  have h1 := tail_cons_cons c threeTrials (M := 2) le_rfl (by norm_num)
  have h2 := eq_root_of_tail_cons_cons c threeTrials (M := 2) le_rfl (by norm_num)
    (by simp only [show (2 : ℕ) - 2 = 0 from rfl, show (2 : ℕ) - 1 = 1 from rfl, p0, p1]
        norm_num)
  simp only [show 2 - 2 = 0 from rfl, show 2 - 1 = 1 from rfl, p0, p1, hT] at h1 h2
  refine ⟨by rw [h1]; ring, ?_⟩
  convert h2 using 3 <;> norm_num

/-- **The factored generating polynomial of the three trials**: roots `-1, -3, -3` and leading
coefficient `1/32`. -/
theorem poissonBinomialPoly_threeTrials :
    poissonBinomialPoly threeTrials = Polynomial.C (1 / 32) *
      ∏ k : Fin 3, (Polynomial.X - Polynomial.C (-(1 - (threeTrials k : ℝ)) / threeTrials k)) := by
  have h := (poissonBinomialPoly_eq_prod_X_sub threeTrials fun k => by
    fin_cases k <;> simp [threeTrials]).1
  rw [h]
  congr 2
  simp only [Fin.prod_univ_three, threeTrials]
  norm_num

/-- **The binomial coefficient as a cosine sum** at `N = 2`, `m = 1`: `2 = (4/3) ∑_{l = 0}^{2}
cos(0) cos²(πl/3) = (4/3)(1 + 1/4 + 1/4)`. -/
theorem choose_two_one_eq_sum_cos :
    ((2 : ℕ).choose 1 : ℝ) = 2 ^ 2 / (2 + 1) * ∑ l ∈ range (2 + 1),
      Real.cos (Real.pi * l * (2 - 2 * 1) / (2 + 1)) * Real.cos (Real.pi * l / (2 + 1)) ^ 2 ∧
      ((2 : ℕ).choose 1 : ℝ) = 2 := by
  refine ⟨by exact_mod_cast choose_eq_sum_cos (N := 2) (m := 1) (by norm_num), by norm_num⟩

end PoissonBinomial

end CausalInference
