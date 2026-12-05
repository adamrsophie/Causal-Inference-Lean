/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.ParameterUncertaintyCompletionInformation
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Symmetry and entropy bounds for mutual information

For a finite joint probability law, interchanging the two coordinates preserves mutual
information. Either direction of conditioning gives the same entropy reduction.

## Main results

* `mutualInfo_map_swap`: swapping the two coordinates preserves mutual information.
* `mutualInfo_two_sided`: the two entropy differences agree, mutual information lies between
  zero and the smaller marginal entropy, and zero is equivalent to independence.

## References

* G. C. Critchfield and K. E. Willard, *Probabilistic analysis of decision trees using Monte
  Carlo simulation*, Medical Decision Making 6 (1986), 85 to 92.
-/

@[expose] public section

namespace CausalInference.ParameterUncertaintyCompletion

open MeasureTheory ProbabilityTheory InformationTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {P : Measure (α × β)}

private theorem map_swap_fst : (P.map Prod.swap).map Prod.fst = P.map Prod.snd := by
  rw [Measure.map_map measurable_fst measurable_swap]
  rfl

private theorem map_swap_snd : (P.map Prod.swap).map Prod.snd = P.map Prod.fst := by
  rw [Measure.map_map measurable_snd measurable_swap]
  rfl

private theorem marginalProduct_map_swap [IsFiniteMeasure P] :
    marginalProduct (P.map Prod.swap) = (marginalProduct P).map Prod.swap := by
  rw [marginalProduct, map_swap_fst, map_swap_snd, marginalProduct, Measure.prod_swap]

/-- The mutual information of a finite joint probability law is invariant under swapping the
two coordinates. -/
theorem mutualInfo_map_swap [Finite α] [Finite β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [IsProbabilityMeasure P] :
    mutualInfo (P.map Prod.swap) = mutualInfo P := by
  have hprob := isProbabilityMeasure_marginalProduct (P := P)
  have hswap : ∀ (Q : Measure (α × β)), (Q.map Prod.swap).map Prod.swap = Q := by
    intro Q
    rw [Measure.map_map measurable_swap measurable_swap]
    exact Measure.map_id
  rw [mutualInfo, mutualInfo, marginalProduct_map_swap]
  congr 1
  apply le_antisymm (klDiv_map_le P (marginalProduct P) measurable_swap)
  simpa only [hswap] using
    (klDiv_map_le (P.map Prod.swap) ((marginalProduct P).map Prod.swap) measurable_swap)

/-- Both conditioning directions give the same entropy reduction. Mutual information lies
between zero and the smaller marginal entropy and vanishes exactly under independence. -/
theorem mutualInfo_two_sided [Fintype α] [Fintype β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [IsProbabilityMeasure P] :
    mutualInfo P = entropy (P.map Prod.fst) - condEntropy (P.map Prod.swap) ∧
      mutualInfo P = entropy (P.map Prod.snd) - condEntropy P ∧
      0 ≤ mutualInfo P ∧ mutualInfo P ≤ min (entropy (P.map Prod.fst)) (entropy (P.map Prod.snd)) ∧
      (mutualInfo P = 0 ↔ IndepFun Prod.fst Prod.snd P) := by
  have : IsProbabilityMeasure (P.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  have hI := mutualInfo_eq_entropy_sub (P := P.map Prod.swap)
  rw [mutualInfo_map_swap, map_swap_snd] at hI
  refine ⟨hI, mutualInfo_eq_entropy_sub, mutualInfo_nonneg, le_min ?_ mutualInfo_le_entropy,
    mutualInfo_eq_zero_iff⟩
  simpa only [mutualInfo_map_swap, map_swap_snd] using
    (mutualInfo_le_entropy (P := P.map Prod.swap))

end CausalInference.ParameterUncertaintyCompletion
