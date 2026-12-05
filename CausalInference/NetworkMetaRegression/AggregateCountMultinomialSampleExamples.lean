/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.AggregateCountMultinomialSample

/-!
# Multinomial sample counts in three categories

## Main results

Four independent observations with probabilities `1/4, 1/4, 1/2` have multinomial counts.
The first count has mean `1` and variance `3/4`. Its covariance with the second count is
`-1/4`, and the count vector `(1, 1, 2)` has probability `3/16`.

## References

* A. Agresti (2013), *Categorical Data Analysis*, third edition, Wiley, Section 1.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory CausalInference.EffectMeasure

namespace CausalInference.NetworkMetaRegression

/-- The probabilities of the three categories, in order. -/
noncomputable def sampleThreeProb : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]

/-- The three category probabilities are nonnegative and sum to one. -/
theorem isWeights_sampleThreeProb : IsWeights sampleThreeProb := by
  refine ⟨fun k ↦ by fin_cases k <;> norm_num [sampleThreeProb], ?_⟩
  rw [Fin.sum_univ_three]
  norm_num [sampleThreeProb]

/-- The product measure of the category law over the observation indices. -/
noncomputable def sampleThreeProduct : Measure (ℕ → Fin 3) :=
  Measure.infinitePi (fun _ : ℕ ↦ stratumLaw sampleThreeProb)

/-- The multinomial count law and numerical moments for four draws in three categories. -/
theorem sampleCategoryCount_three_categories :
    let X := fun (i : ℕ) (ω : ℕ → Fin 3) ↦ ω i
    let C := sampleCategoryCount X 4
    let ν := stratumLaw sampleThreeProb
    HasLaw C (multinomialLaw 4 sampleThreeProb) sampleThreeProduct ∧
    HasLaw C (multinomialLaw 4 fun k ↦ ν.real {k}) sampleThreeProduct ∧
    (∫ ω, (C ω 0 : ℝ) ∂sampleThreeProduct) = 1 ∧
    Var[fun ω ↦ (C ω 0 : ℝ); sampleThreeProduct] = 3 / 4 ∧
    cov[fun ω ↦ (C ω 0 : ℝ), fun ω ↦ (C ω 1 : ℝ); sampleThreeProduct] = -(1 / 4) ∧
    sampleThreeProduct.real {ω | C ω = ![1, 1, 2]} = 3 / 16 := by
  dsimp only
  let ν := stratumLaw sampleThreeProb
  let X (i : ℕ) (ω : ℕ → Fin 3) := ω i
  let : IsProbabilityMeasure ν := isProbabilityMeasure_stratumLaw isWeights_sampleThreeProb
  let : IsProbabilityMeasure sampleThreeProduct := by
    change IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ ν)
    infer_instance
  have hlaw (i : ℕ) : HasLaw (X i) ν sampleThreeProduct :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).hasLaw
  have hX : IsIIDSample X sampleThreeProduct := by
    refine ⟨iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ ↦ id)
      (fun _ ↦ measurable_id), fun i ↦ ?_⟩
    exact ⟨(hlaw i).aemeasurable, (hlaw 0).aemeasurable,
      (hlaw i).map_eq.trans (hlaw 0).map_eq.symm⟩
  have h := hasLaw_sampleCategoryCount (N := 4) hX isWeights_sampleThreeProb (hlaw 0).map_eq
  refine ⟨h, hasLaw_sampleCategoryCount_of_marginal hX (hlaw 0).map_eq, ?_, ?_, ?_, ?_⟩
  · rw [integral_sampleCategoryCount hX isWeights_sampleThreeProb (hlaw 0).map_eq]
    norm_num [sampleThreeProb]
  · rw [variance_sampleCategoryCount hX isWeights_sampleThreeProb (hlaw 0).map_eq]
    norm_num [sampleThreeProb]
  · rw [covariance_sampleCategoryCount hX isWeights_sampleThreeProb (hlaw 0).map_eq]
    norm_num [sampleThreeProb]
  · rw [h.measureReal_eq (measurableSet_singleton ![1, 1, 2])]
    change ((multinomialLaw 4 sampleThreeProb) {![1, 1, 2]}).toReal = _
    rw [multinomialLaw_singleton isWeights_sampleThreeProb.1, Fin.sum_univ_three]
    norm_num [sampleThreeProb, Fin.prod_univ_three, Nat.factorial]

end CausalInference.NetworkMetaRegression
