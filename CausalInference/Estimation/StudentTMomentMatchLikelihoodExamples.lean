/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.StudentTMomentMatchLikelihood

/-!
# Examples of population Student t likelihood

## Main results

* `student_t_population_likelihood_cauchy_example`: a one degree of freedom law strictly
  prefers its own expected log density over the density at two degrees of freedom.

## References

* S. Kullback and R. A. Leibler (1951), *On information and sufficiency*,
  Annals of Mathematical Statistics 22(1), pp. 79 to 86, for the divergence.
-/

@[expose] public section

namespace CausalInference.Estimation

open MeasureTheory

example :
    (∀ x, 0 < studentTLocationScalePDFReal 1 0 1 x) ∧
      Continuous (studentTLocationScalePDFReal 1 0 1) ∧
      Integrable (studentTLocationScalePDFReal 1 0 1) volume ∧
      (∫ x, studentTLocationScalePDFReal 1 0 1 x) = 1 :=
  ⟨student_t_location_scale_pdf_pos one_pos one_pos 0,
    student_t_location_scale_pdf_continuous one_pos one_pos 0,
    student_t_location_scale_pdf_normalized one_pos one_pos 0⟩

example : studentTLocationScaleLaw 1 0 1 ≠ studentTLocationScaleLaw 2 0 1 := by
  intro he
  have h := student_t_location_scale_identifiable (1, 0, 1) ⟨one_pos, one_pos⟩
    (2, 0, 1) ⟨by norm_num, one_pos⟩ he
  have : (1 : ℝ) = 2 := congrArg Prod.fst h
  norm_num at this

/-- Under the unit scale Cauchy law, the expected log density at one degree of freedom
exceeds its value at two degrees of freedom. -/
theorem student_t_population_likelihood_cauchy_example :
    (∫ x, Real.log (studentTLocationScalePDFReal 2 0 1 x) ∂studentTLocationScaleLaw 1 0 1) <
      ∫ x, Real.log (studentTLocationScalePDFReal 1 0 1 x) ∂studentTLocationScaleLaw 1 0 1 := by
  have h := student_t_population_likelihood (θ₀ := (1, 0, 1)) (θ := (2, 0, 1))
    ⟨one_pos, one_pos⟩ ⟨by norm_num, one_pos⟩
  refine lt_of_le_of_ne h.2.2.2.1 fun he => ?_
  have hp := h.2.2.2.2.mp he
  have : (2 : ℝ) = 1 := congrArg Prod.fst hp
  norm_num at this

end CausalInference.Estimation
