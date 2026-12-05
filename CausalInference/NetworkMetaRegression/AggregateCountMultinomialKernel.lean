/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.AggregateCountMultinomial
public import CausalInference.NetworkMetaAnalysis.MultipleFollowUpJoint
public import CausalInference.BiasAnalysis.VarianceCovariance

/-!
# Multinomial laws as a Markov kernel

## Main definitions

* `multinomialKernel` is the count law indexed by the probability simplex.

## Main results

* The multinomial law agrees with the factorial mass function when the counts sum to the
  sample size.
* The count law is measurable in its parameter, and its covariance has the diagonal minus
  outer product form.

## References

* A. Agresti (2013), *Categorical Data Analysis*, third edition, Wiley.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset CausalInference.EffectMeasure
open CausalInference.NetworkMetaAnalysis.MultipleFollowUp
open scoped ENNReal Nat

namespace CausalInference.NetworkMetaRegression

variable {K : Type*} [Fintype K] [DecidableEq K] [MeasurableSpace K] [MeasurableSingletonClass K]

/-- The real mass of a count vector of total size `N` is its multinomial mass function. -/
theorem measureReal_multinomialLaw_singleton_eq_multinomialPMF {N : ℕ} {p : K → ℝ}
    (hp : ∀ k, 0 ≤ p k) (n : K → ℕ) (hn : ∑ k, n k = N) :
    (multinomialLaw N p).real {n} = multinomialPMF univ n p := by
  have hd : (∏ k, ((n k)! : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc : (Nat.multinomial univ n : ℝ) = (N ! : ℝ) / ∏ k, ((n k)! : ℝ) := by
    rw [eq_div_iff hd, mul_comm]
    exact_mod_cast (Nat.multinomial_spec univ n).trans (congrArg Nat.factorial hn)
  rw [measureReal_def, multinomialLaw_singleton hp, ite_eq_left hn, multinomialPMF, hc]
  exact ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (by positivity) (by positivity))
    (prod_nonneg fun k _ => pow_nonneg (hp k) _))

/-- The multinomial law is measurable in the real cell weights. -/
theorem measurable_multinomialLaw (N : ℕ) :
    Measurable (multinomialLaw N : (K → ℝ) → Measure (K → ℕ)) := by
  classical
  apply (Measure.measurable_map _ measurable_categoryCount).comp
  refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
  let S := univ.filter fun ω : Fin N → K => ω ∈ s
  have hS : (↑S : Set (Fin N → K)) = s := by ext ω; simp [S]
  have he (p : K → ℝ) : Measure.pi (fun _ : Fin N => stratumLaw p) s =
      ∑ ω ∈ S, ∏ i, ENNReal.ofReal (p (ω i)) := by
    rw [← hS, ← sum_measure_singleton]
    simp only [Measure.pi_singleton, stratumLaw_singleton]
  simp only [he]
  exact Finset.measurable_sum _ fun ω _ =>
    Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp (measurable_pi_apply _)

/-- The multinomial Markov kernel with parameters on the probability simplex. -/
noncomputable def multinomialKernel (N : ℕ) : Kernel {p : K → ℝ // IsWeights p} (K → ℕ) where
  toFun p := multinomialLaw N p.val
  measurable' := (measurable_multinomialLaw N).comp measurable_subtype_coe

instance isMarkovKernel_multinomialKernel (N : ℕ) :
    IsMarkovKernel (multinomialKernel (K := K) N) :=
  ⟨fun p => isProbabilityMeasure_multinomialLaw p.property⟩

open BiasAnalysis.MeasurementError (covMatrix)

/-- The covariance matrix of the multinomial counts is the sample size times the difference between
the diagonal probability matrix and the outer product of the probabilities. -/
theorem covMatrix_multinomialLaw {N : ℕ} {p : K → ℝ} (hp : IsWeights p) :
    covMatrix (multinomialLaw N p) (fun k n => (n k : ℝ)) =
      (N : ℝ) • (Matrix.diagonal p - Matrix.vecMulVec p p) := by
  ext j k
  change cov[fun n => (n j : ℝ), fun n => (n k : ℝ); multinomialLaw N p] = _
  rw [covariance_multinomialLaw hp]
  by_cases h : j = k
  · subst k
    simp [Matrix.diagonal, Matrix.vecMulVec_apply]
  · simp [Matrix.diagonal, Matrix.vecMulVec_apply, h]

end CausalInference.NetworkMetaRegression
