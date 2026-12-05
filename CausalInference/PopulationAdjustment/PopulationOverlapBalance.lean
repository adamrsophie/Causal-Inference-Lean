/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.PopulationOverlapPropensity
public import CausalInference.PointTreatment.WeightedEstimandsBalance

/-!
# Balance of the two weighted study populations

## Main definitions

* `overlapCommonDensity` is the product of the densities divided by their sum.

## Main results

* `overlap_weight_mul_density` gives the common density after weighting either arm.
* `study_overlap_weighted_measure` identifies the resulting measure.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.PopulationAdjustment

open MeasureTheory PointTreatment

/-- The common density of the unnormalized overlap measures. It is zero off pooled support. -/
noncomputable def overlapCommonDensity (f₁ f₀ : ℝ) : ℝ :=
  if f₁ + f₀ = 0 then 0 else f₁ * f₀ / (f₁ + f₀)

/-- In either study the complementary arm weight times its own density is the overlap density. -/
theorem overlap_weight_mul_density {f₁ f₀ : ℝ} (h₁ : 0 ≤ f₁) (h₀ : 0 ≤ f₀) (s : Bool) :
    (if s then f₁ else f₀) * overlapArmWeight s (offsetStudyPropensity f₁ f₀) s =
      overlapCommonDensity f₁ f₀ := by
  by_cases h : f₁ + f₀ = 0
  · have h1 : f₁ = 0 := by linarith
    have h0 : f₀ = 0 := by linarith
    subst f₁
    subst f₀
    cases s <;> simp [overlapCommonDensity]
  · cases s <;> simp [overlapArmWeight, overlapCommonDensity, offsetStudyPropensity, h]
    · ring
    · field_simp
      ring

/-- Applying the offset overlap weight to either study law gives the same measure, with
density equal to the product divided by the sum on pooled support. -/
theorem study_overlap_weighted_measure {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    {f₁ f₀ : X → ℝ} (hf₁ : Measurable f₁) (hf₀ : Measurable f₀)
    (h₁ : ∀ x, 0 ≤ f₁ x) (h₀ : ∀ x, 0 ≤ f₀ x) (s : Bool) :
    ((ρ.withDensity fun x => ENNReal.ofReal ((if s then f₁ else f₀) x)).withDensity
      (fun x => ENNReal.ofReal (overlapArmWeight s (offsetStudyPropensity (f₁ x) (f₀ x)) s))) =
      ρ.withDensity (fun x => ENNReal.ofReal (overlapCommonDensity (f₁ x) (f₀ x))) := by
  have hf : Measurable (if s then f₁ else f₀) := by cases s <;> assumption
  have hfn (x : X) : 0 ≤ (if s then f₁ else f₀) x := by cases s <;> first | exact h₁ x | exact h₀ x
  have he : Measurable (fun x => offsetStudyPropensity (f₁ x) (f₀ x)) := by
    unfold offsetStudyPropensity
    fun_prop
  have hw : Measurable (fun x => overlapArmWeight s (offsetStudyPropensity (f₁ x) (f₀ x)) s) := by
    cases s
    · simpa [overlapArmWeight] using he
    · simp only [overlapArmWeight]
      fun_prop
  rw [with_density_real_product ρ hf hw hfn]
  congr 1
  funext x
  cases s
  · exact congrArg ENNReal.ofReal (overlap_weight_mul_density (h₁ x) (h₀ x) false)
  · exact congrArg ENNReal.ofReal (overlap_weight_mul_density (h₁ x) (h₀ x) true)

end CausalInference.PopulationAdjustment

