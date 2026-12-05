/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.PopulationOverlapMeans
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Examples of standardized mean distance and support overlap

## Main results

* `standardized_mean_distance_disjoint_example` gives zero distance for singular laws.
* `standardized_mean_distance_shared_atom_example` gives distance two with a shared atom.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.PopulationAdjustment

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- The point mass at zero. -/
noncomputable def meanOverlapCenter : Measure ℝ := Measure.dirac 0

/-- The equal mixture on minus one and one. -/
noncomputable def meanOverlapSigns : Measure ℝ :=
  bernoulliMeasure (-1) 1 (⟨1 / 2, by constructor <;> norm_num⟩ : I)

/-- The mixture with mass nine tenths at zero and the residual mass at the given point. -/
noncomputable def meanOverlapShared (x : ℝ) : Measure ℝ :=
  bernoulliMeasure 0 x (⟨9 / 10, by constructor <;> norm_num⟩ : I)

noncomputable instance : IsProbabilityMeasure meanOverlapCenter := by
  unfold meanOverlapCenter
  infer_instance

noncomputable instance : IsProbabilityMeasure meanOverlapSigns := by
  unfold meanOverlapSigns
  infer_instance

noncomputable instance (x : ℝ) : IsProbabilityMeasure (meanOverlapShared x) := by
  unfold meanOverlapShared
  infer_instance

/-- The scalar mean written as a one-coordinate vector. -/
noncomputable def meanOverlapScalar (μ : Measure ℝ) : Fin 1 → ℝ := fun _ => ∫ x, x ∂μ

/-- The mean of a mixture with nine tenths of the mass at zero is one tenth of its other atom. -/
private theorem integral_meanOverlapShared (x : ℝ) :
    ∫ z, z ∂meanOverlapShared x = x / 10 := by
  rw [meanOverlapShared, integral_bernoulliMeasure]
  change (9 / 10 : ℝ) * 0 + (1 - 9 / 10) * x = _
  ring

/-- The point mass and the two symmetric point masses are singular and have identical means. -/
theorem standardized_mean_distance_disjoint_example :
    meanOverlapCenter ⟂ₘ meanOverlapSigns ∧
      standardizedMeanDistance (fun _ : Fin 1 => 1)
        (meanOverlapScalar meanOverlapCenter) (meanOverlapScalar meanOverlapSigns) = 0 := by
  have hmean : (∫ x, x ∂meanOverlapCenter) = ∫ x, x ∂meanOverlapSigns := by
    rw [meanOverlapCenter, integral_dirac, meanOverlapSigns, integral_bernoulliMeasure]
    change (0 : ℝ) = 1 / 2 * (-1) + (1 - 1 / 2) * 1
    norm_num
  refine ⟨?_, standardized_mean_distance_laws_eq_zero _ _ _ (fun _ x => x) (fun _ => ?_)⟩
  · have hs : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton _
    refine ⟨{0}ᶜ, hs.compl, ?_, ?_⟩
    · rw [meanOverlapCenter, Measure.dirac_apply' _ hs.compl]
      simp
    · rw [compl_compl, meanOverlapSigns, bernoulliMeasure_apply _ hs]
      norm_num
  · exact ⟨integrable_dirac (by simp), integrable_bernoulliMeasure _ _ _ _, hmean⟩

/-- Sharing mass nine tenths at zero is compatible with distance two, greater than the
distance for the singular pair. -/
theorem standardized_mean_distance_shared_atom_example :
    (meanOverlapShared (-10)).real {0} = 9 / 10 ∧
      (meanOverlapShared 10).real {0} = 9 / 10 ∧
      standardizedMeanDistance (fun _ : Fin 1 => 1)
        (meanOverlapScalar (meanOverlapShared (-10)))
        (meanOverlapScalar (meanOverlapShared 10)) = 2 ∧
      standardizedMeanDistance (fun _ : Fin 1 => 1)
        (meanOverlapScalar meanOverlapCenter) (meanOverlapScalar meanOverlapSigns) <
      standardizedMeanDistance (fun _ : Fin 1 => 1)
        (meanOverlapScalar (meanOverlapShared (-10)))
        (meanOverlapScalar (meanOverlapShared 10)) := by
  have hmass (x : ℝ) (hx : x ≠ 0) : (meanOverlapShared x).real {0} = 9 / 10 := by
    rw [meanOverlapShared, bernoulliMeasure_real_apply_of_mem_of_notMem _
      (measurableSet_singleton _) (Set.mem_singleton _) (by simpa using hx)]
  have hdist : standardizedMeanDistance (fun _ : Fin 1 => 1)
      (meanOverlapScalar (meanOverlapShared (-10))) (meanOverlapScalar (meanOverlapShared 10)) =
      2 := by
    rw [standardized_mean_distance_formula, Fin.sum_univ_one]
    simp only [meanOverlapScalar, integral_meanOverlapShared, div_one]
    rw [Real.sqrt_sq_eq_abs]
    norm_num
  exact ⟨hmass _ (by norm_num), hmass _ (by norm_num), hdist,
    by rw [standardized_mean_distance_disjoint_example.2, hdist]; norm_num⟩

/-- Unit scaling separates the means minus one and one. -/
theorem standardized_mean_distance_positive_scale_example :
    standardizedMeanDistance (fun _ : Fin 1 => 1) (fun _ => -1) (fun _ => 1) ≠ 0 := by
  intro he
  have h := (standardized_mean_distance_eq_zero_iff (fun _ => zero_lt_one) _ _).1 he
  have h0 := congrFun h 0
  norm_num at h0

end CausalInference.PopulationAdjustment

