/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.MultipleFollowUp
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The multinomial law of the period counts is a product of conditional binomials

`n₀` subjects are followed over `U` consecutive periods. With survival values `S u` (`S 0 = 1`),
a subject has an event in period `u < U` with probability `π_u = S u - S (u + 1)` and survives
all periods with probability `π_U = S U`. The counts `(r₀, …, r_{U-1}, n_U)` of events per period
and of survivors then have the multinomial probability mass function

`n₀! / (r₀! ⋯ r_{U-1}! n_U!) · π₀^{r₀} ⋯ π_{U-1}^{r_{U-1}} · S_U^{n_U}`.

With the numbers at risk `n_{u+1} = n_u - r_u` and the conditional probabilities
`p_u = 1 - S (u + 1) / S u`, this is equal to the product of the binomial probability mass
functions `C(n_u, r_u) p_u^{r_u} (1 - p_u)^{n_u - r_u}`: the joint law of the period counts is
that of a sequence of binomial draws, each among those still at risk.

## Main definitions

* `binomialPMF n r p = C(n, r) p^r (1 - p)^(n - r)`.
* `multinomialPMF s x π = (∑ x)! / ∏ x_i! · ∏ π_i^{x_i}` over a finite set of cells `s`.
* `periodCounts U r m`: the count vector `(r₀, …, r_{U-1}, m)`.
* `periodCellProb S U`: the cell probabilities `(S 0 - S 1, …, S (U - 1) - S U, S U)`.

## Main results

* `sum_periodCellProb`: the cell probabilities sum to `S 0`.
* `sum_periodCounts`: the counts sum to `n₀`.
* `multinomial_periodCounts`: the multinomial coefficient is `∏ C(n_u, r_u)`.
* `multinomialPMF_eq_prod_binomialPMF`: **the multinomial probability mass function of the period
  counts equals the product of the conditional binomial probability mass functions**.
* `multinomialPMF_step`: the same for the piecewise exponential law, with
  `p_u = 1 - exp(-λ_u (c_{u+1} - c_u))`.

## References

* G. Lu, A. E. Ades, A. J. Sutton, N. J. Cooper, A. H. Briggs, D. M. Caldwell, *Meta-analysis
  of mixed treatment comparisons at multiple follow-up times*, Statistics in Medicine 26 (2007).
-/

@[expose] public section

open Finset Real

namespace CausalInference

namespace NetworkMetaAnalysis

namespace MultipleFollowUp

open Survival TimeGeneration PiecewiseExponential

/-- The binomial probability mass function `C(n, r) p^r (1 - p)^(n - r)`. -/
noncomputable def binomialPMF (n r : ℕ) (p : ℝ) : ℝ :=
  (n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r)

/-- The multinomial probability mass function `(∑ x)! / ∏ x_i! · ∏ π_i^{x_i}` on the cells `s`. -/
noncomputable def multinomialPMF {α : Type*} (s : Finset α) (x : α → ℕ) (q : α → ℝ) : ℝ :=
  (Nat.multinomial s x : ℝ) * ∏ i ∈ s, q i ^ x i

/-- The count vector `(r₀, …, r_{U-1}, m)`: events in each of `U` periods, then survivors. -/
def periodCounts (U : ℕ) (r : ℕ → ℕ) (m : ℕ) (u : ℕ) : ℕ := if u < U then r u else m

/-- The cell probabilities `(S 0 - S 1, …, S (U - 1) - S U, S U)`. -/
def periodCellProb (S : ℕ → ℝ) (U : ℕ) (u : ℕ) : ℝ := if u < U then S u - S (u + 1) else S U

theorem periodCounts_of_lt {U u : ℕ} (r : ℕ → ℕ) (m : ℕ) (hu : u < U) :
    periodCounts U r m u = r u := by simp [periodCounts, hu]

theorem periodCounts_self (U : ℕ) (r : ℕ → ℕ) (m : ℕ) : periodCounts U r m U = m := by
  simp [periodCounts]

theorem periodCellProb_of_lt (S : ℕ → ℝ) {U u : ℕ} (hu : u < U) :
    periodCellProb S U u = S u - S (u + 1) := by simp [periodCellProb, hu]

theorem periodCellProb_self (S : ℕ → ℝ) (U : ℕ) : periodCellProb S U U = S U := by
  simp [periodCellProb]

/-- The cell probabilities sum to `S 0`. -/
theorem sum_periodCellProb (S : ℕ → ℝ) (U : ℕ) :
    ∑ u ∈ range (U + 1), periodCellProb S U u = S 0 := by
  rw [sum_range_succ, periodCellProb_self,
    sum_congr rfl fun u hu => periodCellProb_of_lt S (mem_range.1 hu), sum_range_sub' S U]
  ring

/-- The events up to period `U` and those at risk at `U` add up to `n₀`. -/
theorem sum_add_atRisk {U : ℕ} (r n : ℕ → ℕ) (hn : ∀ u < U, n u = n (u + 1) + r u) :
    ∑ u ∈ range U, r u + n U = n 0 := by
  induction U with
  | zero => simp
  | succ U ih =>
    rw [sum_range_succ, ← ih fun u hu => hn u (by omega), hn U (by omega)]
    ring

/-- The counts sum to `n₀`. -/
theorem sum_periodCounts {U : ℕ} (r n : ℕ → ℕ) (hn : ∀ u < U, n u = n (u + 1) + r u) :
    ∑ u ∈ range (U + 1), periodCounts U r (n U) u = n 0 := by
  rw [sum_range_succ, periodCounts_self,
    sum_congr rfl fun u hu => periodCounts_of_lt r _ (mem_range.1 hu), sum_add_atRisk r n hn]

/-- **The multinomial coefficient is the product of the binomial coefficients**:
`n₀! / (r₀! ⋯ r_{U-1}! n_U!) = ∏ C(n_u, r_u)` when `n_u = n_{u+1} + r_u`. -/
theorem multinomial_periodCounts {U : ℕ} (r n : ℕ → ℕ) (hn : ∀ u < U, n u = n (u + 1) + r u) :
    Nat.multinomial (range (U + 1)) (periodCounts U r (n U)) =
      ∏ u ∈ range U, (n u).choose (r u) := by
  have hspec := Nat.multinomial_spec (range (U + 1)) (periodCounts U r (n U))
  rw [sum_periodCounts r n hn, ← prod_choose_mul_prod_factorial r n hn, prod_range_succ,
    periodCounts_self,
    prod_congr rfl fun u hu => by rw [periodCounts_of_lt r _ (mem_range.1 hu)]] at hspec
  have hpos : 0 < (∏ u ∈ range U, (r u).factorial) * (n U).factorial :=
    Nat.mul_pos (prod_pos fun u _ => Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  rw [hspec]
  ring

/-- **The joint law of the period counts.** If `S 0 = 1`, `S u ≠ 0` for `u ≤ U`, and the numbers
at risk satisfy `n_u = n_{u+1} + r_u`, the multinomial probability of the counts
`(r₀, …, r_{U-1}, n_U)` with cell probabilities `(S 0 - S 1, …, S U)` equals the product of the
binomial probabilities `C(n_u, r_u) p_u^{r_u} (1 - p_u)^{n_u - r_u}`,
`p_u = 1 - S (u + 1) / S u`. -/
theorem multinomialPMF_eq_prod_binomialPMF {S : ℕ → ℝ} {U : ℕ} (hS0 : S 0 = 1)
    (hS : ∀ u ≤ U, S u ≠ 0) (r n : ℕ → ℕ) (hn : ∀ u < U, n u = n (u + 1) + r u) :
    multinomialPMF (range (U + 1)) (periodCounts U r (n U)) (periodCellProb S U) =
      ∏ u ∈ range U, binomialPMF (n u) (r u) (periodProb S u) := by
  have hkernel := prod_cellProb_eq_prod_binomial hS r n hn
  rw [hS0, one_pow, one_mul] at hkernel
  have hcells : ∏ u ∈ range U, periodCellProb S U u ^ periodCounts U r (n U) u =
      ∏ u ∈ range U, (S u - S (u + 1)) ^ r u := prod_congr rfl fun u hu => by
    rw [periodCounts_of_lt r _ (mem_range.1 hu), periodCellProb_of_lt S (mem_range.1 hu)]
  rw [multinomialPMF, multinomial_periodCounts r n hn, prod_range_succ, periodCounts_self,
    periodCellProb_self, hcells, hkernel, Nat.cast_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun u hu => ?_
  rw [binomialPMF, show n u - r u = n (u + 1) by rw [hn u (mem_range.1 hu)]; omega]
  ring

/-- **The piecewise exponential law.** With cut points `c`, rates `λ` and `U < K`, the multinomial
probability of the period counts equals the product of the binomial probabilities with
`p_u = 1 - exp(-λ_u (c_{u+1} - c_u))`. -/
theorem multinomialPMF_step {c : ℕ → ℝ} {K U : ℕ} (hc : IsCutPoints c) (hU : U < K)
    (lam : ℕ → ℝ) (r n : ℕ → ℕ) (hn : ∀ u < U, n u = n (u + 1) + r u) :
    multinomialPMF (range (U + 1)) (periodCounts U r (n U))
        (periodCellProb (cutSurvival c K lam) U) =
      ∏ u ∈ range U, binomialPMF (n u) (r u) (1 - exp (-(lam u * (c (u + 1) - c u)))) := by
  rw [multinomialPMF_eq_prod_binomialPMF (cutSurvival_zero hc (by omega) lam)
    (fun u _ => (exp_pos _).ne') r n hn]
  refine prod_congr rfl fun u hu => ?_
  rw [periodProb_cutSurvival hc lam (by have := mem_range.1 hu; omega)]

end MultipleFollowUp

end NetworkMetaAnalysis

end CausalInference
