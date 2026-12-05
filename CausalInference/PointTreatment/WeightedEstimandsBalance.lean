/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PosteriorLimitLogisticLikelihood

/-!
# Exact covariate balance from the logistic score

The intercept score equates the overlap weight totals. Each other score equation equates
the corresponding weighted covariate sums.

## Main definitions and results

* `overlapArmWeight`: an observation's contribution to the overlap weights in an arm.
* `overlapWeight_balance`: exact balance under the score equations.
* `overlapWeight_balance_of_logisticScore`: balance for a stationary logistic fit.

## References

* F. Li, K. L. Morgan and A. M. Zaslavsky (2018), *Balancing Covariates via Propensity Score
  Weighting*, Journal of the American Statistical Association 113, 390 to 400.
-/

@[expose] public section

namespace CausalInference.PointTreatment

open Finset PosteriorLimit

/-- The overlap weight for an observation in arm `a` with treatment `b` and propensity `p`. -/
def overlapArmWeight (b : Bool) (p : ℝ) (a : Bool) : ℝ :=
  if b = a then (if a then 1 - p else p) else 0

/-- Centered treatment score equations, including the intercept, imply exact equality
of the overlap-weighted sample covariate means. -/
theorem overlapWeight_balance {ι κ : Type*} [Fintype ι] (A : ι → Bool)
    (p : ι → ℝ) (X : ι → κ → ℝ) (j₀ : κ) (hintercept : ∀ i, X i j₀ = 1)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (ht : ∃ i, A i = true)
    (hscore : ∀ j, ∑ i, ((if A i then (1 : ℝ) else 0) - p i) * X i j = 0) (j : κ) :
    (∑ i, overlapArmWeight (A i) (p i) true * X i j) /
      (∑ i, overlapArmWeight (A i) (p i) true) =
    (∑ i, overlapArmWeight (A i) (p i) false * X i j) /
      (∑ i, overlapArmWeight (A i) (p i) false) := by
  have hdiff (i : ι) :
      overlapArmWeight (A i) (p i) true - overlapArmWeight (A i) (p i) false =
      (if A i then 1 else 0) - p i := by
    cases A i <;> simp [overlapArmWeight]
  have hsum (k : κ) :
      (∑ i, overlapArmWeight (A i) (p i) true * X i k) =
      ∑ i, overlapArmWeight (A i) (p i) false * X i k := by
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    simp_rw [← sub_mul, hdiff]
    exact hscore k
  have htotal := hsum j₀
  simp only [hintercept, mul_one] at htotal
  obtain ⟨i, hi⟩ := ht
  have hn : 0 < ∑ i, overlapArmWeight (A i) (p i) true := by
    refine sum_pos' (fun k _ => ?_) ⟨i, mem_univ i, ?_⟩
    · cases A k <;> simp [overlapArmWeight, (hp k).2.le]
    · simpa [overlapArmWeight, hi] using sub_pos.mpr (hp i).2
  rw [← htotal, div_left_inj₀ hn.ne']
  exact hsum j

/-- A stationary logistic fit with an intercept balances every included covariate under
overlap weighting. The finiteness of the coefficients gives positive weights in each arm. -/
theorem overlapWeight_balance_of_logisticScore {C κ : Type*} [Fintype κ] {n : ℕ}
    (z : C → κ → ℝ) (c : Fin n → C) (A : Fin n → Bool) (β : κ → ℝ) (j₀ : κ)
    (hintercept : ∀ i, z (c i) j₀ = 1) (ht : ∃ i, A i = true)
    (hscore : logisticScoreSum z (fun i => (c i, if A i then 1 else 0)) β = 0) (j : κ) :
    let p := fun i => Real.sigmoid (z (c i) ⬝ᵥ β)
    (∑ i, overlapArmWeight (A i) (p i) true * z (c i) j) /
      (∑ i, overlapArmWeight (A i) (p i) true) =
    (∑ i, overlapArmWeight (A i) (p i) false * z (c i) j) /
      (∑ i, overlapArmWeight (A i) (p i) false) := by
  dsimp only
  refine overlapWeight_balance A _ (fun i => z (c i)) j₀ hintercept
    (fun _ => ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩) ht (fun k => ?_) j
  have h := congrFun hscore k
  rw [logisticScoreSum, Finset.sum_apply] at h
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h
  cases A i <;> norm_num [logisticDensScore]

end CausalInference.PointTreatment
