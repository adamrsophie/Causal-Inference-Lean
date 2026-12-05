/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.ParametricFamily
public import CausalInference.NetworkMetaRegression.AggregateCountMultinomial

/-!
# Multinomial counts of an i.i.d. sample

## Main definitions

* `sampleCategoryCount`: the count vector of the first `N` observations.

## Main results

* `hasLaw_sampleCategoryCount` and `hasLaw_sampleCategoryCount_of_marginal`: the count law
  for categorical weights or for a probability measure on the categories.
* `integral_sampleCategoryCount`, `variance_sampleCategoryCount`, and
  `covariance_sampleCategoryCount`: the first two moments and cross covariance.

## References

* A. Agresti (2013), *Categorical Data Analysis*, third edition, Wiley, Section 1.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory CausalInference.EffectMeasure
open scoped ENNReal

namespace CausalInference.NetworkMetaRegression

variable {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K]

/-- The number of occurrences of each category among the first `N` observations. -/
def sampleCategoryCount [DecidableEq K] (X : ℕ → Ω → K) (N : ℕ) (ω : Ω) : K → ℕ :=
  categoryCount (fun i : Fin N ↦ X i ω)

variable [Fintype K] [DecidableEq K] [MeasurableSingletonClass K]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → K} {p : K → ℝ} {N : ℕ}

/-- The count vector of an i.i.d. sample with category weights `p` has law `Multinomial(N, p)`. -/
theorem hasLaw_sampleCategoryCount (hX : IsIIDSample X P) (_hp : IsWeights p)
    (hlaw : P.map (X 0) = stratumLaw p) :
    HasLaw (sampleCategoryCount X N) (multinomialLaw N p) P := by
  have hm : AEMeasurable (fun ω (i : Fin N) ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ hX.aemeasurable i
  refine ⟨measurable_categoryCount.comp_aemeasurable hm, ?_⟩
  change P.map (categoryCount ∘ (fun ω (i : Fin N) ↦ X i ω)) = _
  rw [← measurable_categoryCount.aemeasurable.map_map_of_aemeasurable hm,
    hX.map_fin_eq_pi, hlaw, multinomialLaw]

/-- For any probability law on the finite categories, its singleton masses are the
multinomial weights of the sample count vector. -/
theorem hasLaw_sampleCategoryCount_of_marginal (hX : IsIIDSample X P)
    {ν : Measure K} [IsProbabilityMeasure ν] (hlaw : P.map (X 0) = ν) :
    HasLaw (sampleCategoryCount X N) (multinomialLaw N fun k ↦ ν.real {k}) P := by
  have hp : IsWeights (fun k ↦ ν.real {k}) := by
    refine ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hν : stratumLaw (fun k ↦ ν.real {k}) = ν := by
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [stratumLaw_singleton, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact hasLaw_sampleCategoryCount hX hp (hlaw.trans hν.symm)

/-- The expected number of observations in category `k` is `N p_k`. -/
theorem integral_sampleCategoryCount (hX : IsIIDSample X P) (hp : IsWeights p)
    (hlaw : P.map (X 0) = stratumLaw p) (k : K) :
    (∫ ω, (sampleCategoryCount X N ω k : ℝ) ∂P) = N * p k := by
  have hf : Measurable (fun n : K → ℕ ↦ (n k : ℝ)) := measurable_of_countable _
  exact ((hasLaw_sampleCategoryCount hX hp hlaw).integral_comp hf.aestronglyMeasurable).trans
    (integral_multinomialLaw hp k)

/-- The variance of the count in category `k` is `N p_k (1 - p_k)`. -/
theorem variance_sampleCategoryCount (hX : IsIIDSample X P) (hp : IsWeights p)
    (hlaw : P.map (X 0) = stratumLaw p) (k : K) :
    Var[fun ω ↦ (sampleCategoryCount X N ω k : ℝ); P] = N * p k * (1 - p k) := by
  have h := hasLaw_sampleCategoryCount (N := N) hX hp hlaw
  have hf : Measurable (fun n : K → ℕ ↦ (n k : ℝ)) := measurable_of_countable _
  change Var[(fun n : K → ℕ ↦ (n k : ℝ)) ∘ sampleCategoryCount X N; P] = _
  rw [← variance_map hf.aemeasurable h.aemeasurable, h.map_eq]
  exact variance_multinomialLaw hp k

/-- The covariance of two sample counts is `N ([j = k] p_k - p_j p_k)`. -/
theorem covariance_sampleCategoryCount (hX : IsIIDSample X P) (hp : IsWeights p)
    (hlaw : P.map (X 0) = stratumLaw p) (j k : K) :
    cov[fun ω ↦ (sampleCategoryCount X N ω j : ℝ),
      fun ω ↦ (sampleCategoryCount X N ω k : ℝ); P] =
      N * ((if j = k then p k else 0) - p j * p k) := by
  have hf (i : K) : Measurable (fun n : K → ℕ ↦ (n i : ℝ)) := measurable_of_countable _
  exact ((hasLaw_sampleCategoryCount hX hp hlaw).covariance_fun_comp
    (hf j).aemeasurable (hf k).aemeasurable).trans (covariance_multinomialLaw hp j k)

end CausalInference.NetworkMetaRegression
