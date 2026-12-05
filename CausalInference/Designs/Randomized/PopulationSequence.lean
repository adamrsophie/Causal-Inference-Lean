/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Designs.Randomized.RegressionAdjustment
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finite population sequences under complete randomization

## Main definitions

* `PopulationSequence`: finite populations with specified treatment and control counts.
* `PopulationSequence.IsDesignConsistent`: tail probabilities vanish along the designs.

## Main results

* `Design.prob_abs_sub_expect_le_variance_div_sq`: the variance bounds a design tail probability.
* `PopulationSequence.diff_in_means_consistent`: consistency from the Neyman variance bound.
* `PopulationSequence.fixed_adjustment_consistent`: consistency from adjusted outcomes.

## References

* X. Li and P. Ding (2017), General Forms of Finite Population Central Limit Theorems
  with Applications to Causal Inference, Journal of the American Statistical Association.
-/

@[expose] public section

namespace CausalInference.Randomized

/-- The probability of an absolute deviation from the design mean of at least `ε` is at most
the design variance divided by `ε²`. -/
theorem Design.prob_abs_sub_expect_le_variance_div_sq {ι : Type*} (d : Design ι)
    (f : (ι → Bool) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    d.prob (fun a => ε ≤ |f a - d.expect f|) ≤ d.variance f / ε ^ 2 := by
  apply (le_div_iff₀ (pow_pos hε 2)).2
  rw [Design.prob, mul_comm, ← d.expect_mul_left, Design.variance]
  apply d.expect_mono
  intro a _
  split_ifs with h
  · rw [mul_one, ← sq_abs (f a - d.expect f)]
    exact pow_le_pow_left₀ hε.le h 2
  · simp [sq_nonneg]

open Filter
open scoped Topology

/-- A sequence of finite populations with fixed outcomes, a covariate, and two arm sizes of
at least two. The population and assignment space may change with the index. -/
structure PopulationSequence where
  Unit : ℕ → Type*
  unitFintype : ∀ k, Fintype (Unit k)
  unitDecidableEq : ∀ k, DecidableEq (Unit k)
  outcomes : ∀ k, PotentialOutcomes (Unit k)
  covariate : ∀ k, Unit k → ℝ
  n1 : ℕ → ℕ
  n0 : ℕ → ℕ
  arm_sum : ∀ k, n1 k + n0 k = @Fintype.card (Unit k) (unitFintype k)
  two_le_n1 : ∀ k, 2 ≤ n1 k
  two_le_n0 : ∀ k, 2 ≤ n0 k

attribute [instance] PopulationSequence.unitFintype PopulationSequence.unitDecidableEq

namespace PopulationSequence

variable (P : PopulationSequence)

/-- The complete randomization design for the population at index `k`. -/
noncomputable def design (k : ℕ) : Design (P.Unit k) :=
  completeDesign (P.n1 k) (Nat.le.intro (P.arm_sum k))

/-- A statistic is design consistent for a moving target if every fixed positive absolute
error threshold has a vanishing design probability. -/
def IsDesignConsistent (f : ∀ k, (P.Unit k → Bool) → ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun k => (P.design k).prob (fun a => ε ≤ |f k a - t k|)) atTop (𝓝 0)

/-- The sum of population outcome variances divided by the respective arm sizes. -/
noncomputable def neymanUpper (k : ℕ) : ℝ :=
  (P.outcomes k).varTreated / P.n1 k + (P.outcomes k).varControl / P.n0 k

/-- The difference in means is consistent when the Neyman variance upper bound vanishes. -/
theorem diff_in_means_consistent (h : Tendsto P.neymanUpper atTop (𝓝 0)) :
    P.IsDesignConsistent (fun k => (P.outcomes k).diffInMeans (P.n1 k) (P.n0 k))
      (fun k => (P.outcomes k).ate) := by
  intro ε hε
  refine squeeze_zero (g := fun k => P.neymanUpper k / ε ^ 2)
    (fun k => (P.design k).prob_nonneg _) (fun k => ?_) ?_
  · have hn1 := Nat.lt_of_lt_of_le (by decide : 0 < 2) (P.two_le_n1 k)
    have hn0 := Nat.lt_of_lt_of_le (by decide : 0 < 2) (P.two_le_n0 k)
    have he : (P.design k).expect ((P.outcomes k).diffInMeans (P.n1 k) (P.n0 k)) =
        (P.outcomes k).ate := complete_diffInMeans_unbiased _ (P.arm_sum k) hn1 hn0
    let f := (P.outcomes k).diffInMeans (P.n1 k) (P.n0 k)
    calc
      _ ≤ (P.design k).prob (fun a => ε ≤ |f a - (P.design k).expect f|) := by
        apply (P.design k).prob_mono
        intro a _ ha
        change ε ≤ |f a - (P.outcomes k).ate| at ha
        simpa only [show (P.design k).expect f = (P.outcomes k).ate from he] using ha
      _ ≤ (P.design k).variance f / ε ^ 2 :=
        (P.design k).prob_abs_sub_expect_le_variance_div_sq f hε
      _ ≤ _ := div_le_div_of_nonneg_right
        (neyman_variance_le (P.outcomes k) (P.arm_sum k) hn1 hn0) (sq_nonneg ε)
  · simpa only [zero_div] using h.div_const (ε ^ 2)

/-- Bounded outcome variances and diverging arm sizes make the Neyman upper bound vanish. -/
theorem neymanUpper_tendsto_of_bounded (M : ℝ)
    (hM : ∀ k, (P.outcomes k).varTreated ≤ M ∧ (P.outcomes k).varControl ≤ M)
    (h1 : Tendsto P.n1 atTop atTop) (h0 : Tendsto P.n0 atTop atTop) :
    Tendsto P.neymanUpper atTop (𝓝 0) := by
  have t1 := (tendsto_const_div_atTop_nhds_zero_nat M).comp h1
  have t0 := (tendsto_const_div_atTop_nhds_zero_nat M).comp h0
  refine squeeze_zero (fun k => ?_) (fun k => ?_) (by simpa only [add_zero] using t1.add t0)
  · have hN : 1 < Fintype.card (P.Unit k) := by
      have := P.arm_sum k
      have := P.two_le_n1 k
      omega
    exact add_nonneg (div_nonneg (popVar_nonneg _ hN) (Nat.cast_nonneg _))
      (div_nonneg (popVar_nonneg _ hN) (Nat.cast_nonneg _))
  · exact add_le_add (div_le_div_of_nonneg_right (hM k).1 (Nat.cast_nonneg _))
      (div_le_div_of_nonneg_right (hM k).2 (Nat.cast_nonneg _))

/-- Bounded outcome variances and diverging arm sizes suffice for consistency. -/
theorem diff_in_means_consistent_of_bounded (M : ℝ)
    (hM : ∀ k, (P.outcomes k).varTreated ≤ M ∧ (P.outcomes k).varControl ≤ M)
    (h1 : Tendsto P.n1 atTop atTop) (h0 : Tendsto P.n0 atTop atTop) :
    P.IsDesignConsistent (fun k => (P.outcomes k).diffInMeans (P.n1 k) (P.n0 k))
      (fun k => (P.outcomes k).ate) := by
  exact P.diff_in_means_consistent (P.neymanUpper_tendsto_of_bounded M hM h1 h0)

/-- Use adjusted potential outcomes with the same covariates and complete designs. -/
noncomputable def adjusted (b1 b0 : ℕ → ℝ) : PopulationSequence :=
  { P with outcomes := fun k => (P.outcomes k).adjust (P.covariate k) (b1 k) (b0 k) }

private theorem fixed_adjustment_consistent_of_adjusted (b1 b0 : ℕ → ℝ)
    (h : (P.adjusted b1 b0).IsDesignConsistent
      (fun k => ((P.adjusted b1 b0).outcomes k).diffInMeans (P.n1 k) (P.n0 k))
      (fun k => ((P.adjusted b1 b0).outcomes k).ate)) :
    P.IsDesignConsistent
      (fun k => (P.outcomes k).diffInMeansAdj (P.covariate k) (b1 k) (b0 k) (P.n1 k) (P.n0 k))
      (fun k => (P.outcomes k).ate) := by
  intro ε hε
  refine squeeze_zero (fun k => (P.design k).prob_nonneg _) (fun k => ?_) (h ε hε)
  apply (P.design k).prob_mono
  intro a _ ha
  have : Nonempty (P.Unit k) := Fintype.card_pos_iff.mp (by
    have := P.arm_sum k
    have := P.two_le_n1 k
    omega)
  change ε ≤ |((P.outcomes k).adjust (P.covariate k) (b1 k) (b0 k)).diffInMeans
    (P.n1 k) (P.n0 k) a - ((P.outcomes k).adjust (P.covariate k) (b1 k) (b0 k)).ate|
  rw [ate_adjust, ← diffInMeansAdj_eq_diffInMeans_adjust]
  exact ha

/-- Fixed coefficients, which may vary with the population, give a consistent estimator
when the Neyman variance upper bound for the adjusted outcomes vanishes. -/
theorem fixed_adjustment_consistent (b1 b0 : ℕ → ℝ)
    (h : Tendsto (P.adjusted b1 b0).neymanUpper atTop (𝓝 0)) :
    P.IsDesignConsistent
      (fun k => (P.outcomes k).diffInMeansAdj (P.covariate k) (b1 k) (b0 k) (P.n1 k) (P.n0 k))
      (fun k => (P.outcomes k).ate) :=
  P.fixed_adjustment_consistent_of_adjusted b1 b0
    ((P.adjusted b1 b0).diff_in_means_consistent h)

/-- Bounded adjusted-outcome variances and diverging arm sizes suffice for consistency. -/
theorem fixed_adjustment_consistent_of_bounded (b1 b0 : ℕ → ℝ) (M : ℝ)
    (hM : ∀ k, ((P.adjusted b1 b0).outcomes k).varTreated ≤ M ∧
      ((P.adjusted b1 b0).outcomes k).varControl ≤ M)
    (h1 : Tendsto P.n1 atTop atTop) (h0 : Tendsto P.n0 atTop atTop) :
    P.IsDesignConsistent
      (fun k => (P.outcomes k).diffInMeansAdj (P.covariate k) (b1 k) (b0 k) (P.n1 k) (P.n0 k))
      (fun k => (P.outcomes k).ate) :=
  P.fixed_adjustment_consistent_of_adjusted b1 b0
    ((P.adjusted b1 b0).diff_in_means_consistent_of_bounded M hM h1 h0)

end PopulationSequence

end CausalInference.Randomized
