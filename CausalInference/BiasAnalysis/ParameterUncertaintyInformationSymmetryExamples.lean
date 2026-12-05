/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.ParameterUncertaintyInformationSymmetry
public import CausalInference.BiasAnalysis.ParameterUncertainty

/-!
# Numerical instances of mutual information symmetry

## Main results

* `mutualInfo_swap_ternary_example`: for a uniform ternary input and its squared output,
  both orders have mutual information `H(1/3)` and the input entropy is `log 3`.
* `mutualInfo_swap_independent_coins`: independent fair coins have zero mutual information
  in either order.

## References

* G. C. Critchfield and K. E. Willard, *Probabilistic analysis of decision trees using Monte
  Carlo simulation*, Medical Decision Making 6 (1986), 85 to 92.
-/

@[expose] public section

namespace CausalInference.ParameterUncertaintyCompletion

open MeasureTheory ProbabilityTheory Real

/-- For the uniform ternary input and its squared output, the two orders have information
`H(1/3)`, the input entropy is `log 3`, and the coordinates are dependent. -/
theorem mutualInfo_swap_ternary_example :
    mutualInfo (exampleLaw.map Prod.swap) = binEntropy (1 / 3) ∧
      entropy (exampleLaw.map Prod.fst) = log 3 ∧
      0 < mutualInfo exampleLaw ∧ mutualInfo exampleLaw ≤ log 3 ∧
      ¬ IndepFun Prod.fst Prod.snd exampleLaw := by
  have h := mutualInfo_two_sided (P := exampleLaw)
  have hH : entropy (exampleLaw.map Prod.fst) = log 3 := by
    rw [entropy, Fin.sum_univ_three]
    simp only [exampleLaw_fst, negMulLog, log_div (by norm_num : (1 : ℝ) ≠ 0)
      (by norm_num : (3 : ℝ) ≠ 0), log_one]
    ring
  have hdep := example_sensitivity.2.2.2.2
  have hpos := h.2.2.1.lt_of_ne fun e => hdep (h.2.2.2.2.mp e.symm)
  refine ⟨(mutualInfo_map_swap (P := exampleLaw)).trans example_sensitivity.2.2.1, hH, hpos,
    ?_, hdep⟩
  exact (h.2.2.2.1.trans (min_le_left _ _)).trans_eq hH

/-- For independent fair coins, both orders have zero mutual information. -/
theorem mutualInfo_swap_independent_coins :
    let P := ParameterUncertainty.coin.prod ParameterUncertainty.coin
    mutualInfo P = 0 ∧ mutualInfo (P.map Prod.swap) = 0 := by
  intro P
  have h := mutualInfo_two_sided (P := P)
  have hind : IndepFun Prod.fst Prod.snd P :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have h0 := h.2.2.2.2.mpr hind
  exact ⟨h0, (mutualInfo_map_swap (P := P)).trans h0⟩

end CausalInference.ParameterUncertaintyCompletion
