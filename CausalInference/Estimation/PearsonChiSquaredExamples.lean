/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PearsonChiSquared

/-!
# Three-cell multinomial and Pearson examples

## Main definitions

* `pearsonExampleNull` gives the three null cell probabilities.

## Main results

* Two masses and two covariance entries of a three-cell multinomial law are computed.
* A three-cell i.i.d. sample has the Pearson limit with two degrees of freedom.

## References

* A. Agresti (2013), *Categorical Data Analysis*, third edition, Wiley.
* A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace CausalInference

open EffectMeasure NetworkMetaRegression
open NetworkMetaAnalysis.MultipleFollowUp (multinomialPMF)
open BiasAnalysis.MeasurementError (covMatrix)

/-- The probabilities of the three cells in the multinomial mass and covariance example. -/
noncomputable def pearsonExampleMultinomial : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]

/-- The multinomial example probabilities lie on the simplex. -/
theorem pearsonExampleMultinomial_isWeights : IsWeights pearsonExampleMultinomial := by
  constructor
  · intro k
    fin_cases k <;> norm_num [pearsonExampleMultinomial]
  · norm_num [pearsonExampleMultinomial, Fin.sum_univ_three]

/-- The two exact masses of the multinomial kernel at the three-cell parameter. -/
theorem pearsonExampleMultinomial_masses :
    (multinomialKernel 3 ⟨pearsonExampleMultinomial, pearsonExampleMultinomial_isWeights⟩).real
        {(![1, 1, 1] : Fin 3 → ℕ)} = 1 / 6 ∧
    (multinomialKernel 3 ⟨pearsonExampleMultinomial, pearsonExampleMultinomial_isWeights⟩).real
        {(![2, 1, 0] : Fin 3 → ℕ)} = 1 / 4 := by
  have h₁ : Nat.multinomial Finset.univ (![1, 1, 1] : Fin 3 → ℕ) = 6 := by
    have h := Nat.multinomial_spec Finset.univ (![1, 1, 1] : Fin 3 → ℕ)
    norm_num [Fin.prod_univ_three, Fin.sum_univ_three, Nat.factorial] at h
    exact h
  have h₂ : Nat.multinomial Finset.univ (![2, 1, 0] : Fin 3 → ℕ) = 3 := by
    have h := Nat.multinomial_spec Finset.univ (![2, 1, 0] : Fin 3 → ℕ)
    norm_num [Fin.prod_univ_three, Fin.sum_univ_three, Nat.factorial] at h
    omega
  constructor
  · change (multinomialLaw 3 pearsonExampleMultinomial).real {![1, 1, 1]} = _
    rw [measureReal_multinomialLaw_singleton_eq_multinomialPMF
      pearsonExampleMultinomial_isWeights.1 _ (by norm_num [Fin.sum_univ_three])]
    norm_num [multinomialPMF, h₁, pearsonExampleMultinomial, Fin.prod_univ_three]
  · change (multinomialLaw 3 pearsonExampleMultinomial).real {![2, 1, 0]} = _
    rw [measureReal_multinomialLaw_singleton_eq_multinomialPMF
      pearsonExampleMultinomial_isWeights.1 _ (by norm_num [Fin.sum_univ_three])]
    norm_num [multinomialPMF, h₂, pearsonExampleMultinomial, Fin.prod_univ_three]

/-- The covariance between cells one and two and the variance of cell three. -/
theorem pearsonExampleMultinomial_covariance :
    let C := covMatrix (multinomialLaw 3 pearsonExampleMultinomial) (fun k n => (n k : ℝ))
    C 0 1 = -1 / 2 ∧ C 2 2 = 5 / 12 := by
  dsimp only
  rw [covMatrix_multinomialLaw pearsonExampleMultinomial_isWeights]
  constructor <;>
    norm_num [Matrix.diagonal, Matrix.vecMulVec_apply, pearsonExampleMultinomial]

/-- Null cell probabilities for the Pearson example. -/
noncomputable def pearsonExampleNull : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

/-- All three null probabilities are strictly positive. -/
theorem pearsonExampleNull_pos (k : Fin 3) : 0 < pearsonExampleNull k := by
  fin_cases k <;> norm_num [pearsonExampleNull]

/-- The three null probabilities sum to one. -/
theorem pearsonExampleNull_isWeights : IsWeights pearsonExampleNull :=
  ⟨fun k => (pearsonExampleNull_pos k).le, by
    norm_num [pearsonExampleNull, Fin.sum_univ_three]⟩

/-- The iid sequence of draws from the three-cell null law. -/
noncomputable def pearsonExampleSampleLaw : Measure (ℕ → Fin 3) :=
  have _h := isProbabilityMeasure_stratumLaw pearsonExampleNull_isWeights
  Measure.infinitePi fun _ => stratumLaw pearsonExampleNull

instance : IsProbabilityMeasure pearsonExampleSampleLaw := by
  have _h := isProbabilityMeasure_stratumLaw pearsonExampleNull_isWeights
  unfold pearsonExampleSampleLaw
  infer_instance

/-- With four observations and cell counts `(1, 2, 1)`, Pearson's statistic is `3/2`. -/
theorem pearsonExample_value :
    pearsonStatistic pearsonExampleNull 4 ![1, 2, 1] = 3 / 2 := by
  norm_num [pearsonStatistic, pearsonExampleNull, Fin.sum_univ_three]

/-- Under the specified three-cell categorical null, Pearson's statistic tends to chi-squared
with two degrees of freedom. -/
theorem pearsonExample_tendsto_chiSquared :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → Fin 3) =>
      pearsonStatistic pearsonExampleNull n (categoryCount fun i : Fin n => ω i)) atTop id
      (fun _ => pearsonExampleSampleLaw) (chiSquared 2) := by
  have _h := isProbabilityMeasure_stratumLaw pearsonExampleNull_isWeights
  have h0 : HasLaw (fun ω : ℕ → Fin 3 => ω 0) (stratumLaw pearsonExampleNull)
      pearsonExampleSampleLaw :=
    ⟨(measurable_pi_apply 0).aemeasurable, Measure.infinitePi_map_eval _ 0⟩
  simpa [pearsonExampleSampleLaw] using
    pearsonStatistic_tendsto_chiSquared pearsonExampleNull_pos pearsonExampleNull_isWeights
      (pearson_categorical_iid pearsonExampleNull_isWeights) h0

end CausalInference
