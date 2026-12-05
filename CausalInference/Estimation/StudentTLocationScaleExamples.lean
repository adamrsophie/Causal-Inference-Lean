/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.StudentTLocationScale

/-!
# A Student t mixture example

## Main results

* `student_t_location_scale_mixture_example`: unit inverse gamma shape and scale give a
  Student t law with two degrees of freedom.

## References

* A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin (2013),
  *Bayesian Data Analysis*, third edition, CRC Press, Section 3.2.
-/

@[expose] public section

namespace CausalInference

open MeasureTheory MetaAnalysis

/-- Unit inverse gamma shape and scale give a probability law with two degrees of freedom,
location 3 and unit scale. -/
theorem student_t_location_scale_mixture_example :
    posteriorPredictive (inverseGammaVarianceLaw 1 1) (studentTNormalVarianceKernel 3) =
      studentTLocationScaleLaw 2 3 1 ∧ IsProbabilityMeasure (studentTLocationScaleLaw 2 3 1) := by
  refine ⟨?_, isProbabilityMeasure_studentTLocationScaleLaw (by norm_num) (by norm_num) 3⟩
  have h := student_t_location_scale_mixture (ν := 2) (σ := 1) (by norm_num) one_pos 3
  norm_num at h
  exact h

end CausalInference
