/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Population overlap and standardized mean distance

## Main definitions

* `standardizedMeanDistance` uses common coordinate scales.
* `standardizedMeanPseudometric` is the induced pseudometric.

## Main results

* `standardized_mean_distance_formula` gives the sum of squares formula.
* `standardized_mean_distance_eq_zero_iff` gives separation for positive scales.
* `standardized_mean_distance_laws_eq_zero` gives zero distance for matching means.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.PopulationAdjustment

open MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- The vector of coordinate means rescaled to Euclidean space. -/
noncomputable def standardizedMeanVector (s m : ι → ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => m i / s i)

/-- The Euclidean distance of means standardized using a common vector of scales. -/
noncomputable def standardizedMeanDistance (s m n : ι → ℝ) : ℝ :=
  dist (standardizedMeanVector s m) (standardizedMeanVector s n)

/-- The pullback of the Euclidean metric by coordinatewise standardization. -/
@[instance_reducible]
noncomputable def standardizedMeanPseudometric (s : ι → ℝ) : PseudoMetricSpace (ι → ℝ) :=
  PseudoMetricSpace.induced (standardizedMeanVector s) inferInstance

/-- The standardized pseudometric has the standardized mean distance as its distance. -/
theorem standardized_mean_pseudometric_dist (s m n : ι → ℝ) :
    (standardizedMeanPseudometric s).toDist.dist m n = standardizedMeanDistance s m n := rfl

/-- The distance is the square root of the sum of the squared standardized differences. -/
theorem standardized_mean_distance_formula (s m n : ι → ℝ) :
    standardizedMeanDistance s m n = √(∑ i, ((m i - n i) / s i) ^ 2) := by
  rw [standardizedMeanDistance, EuclideanSpace.dist_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.dist_eq, sq_abs]
  change (m i / s i - n i / s i) ^ 2 = _
  rw [sub_div]

/-- Positive scales ensure that zero distance is equivalent to equality of the mean vectors. -/
theorem standardized_mean_distance_eq_zero_iff {s : ι → ℝ} (hs : ∀ i, 0 < s i)
    (m n : ι → ℝ) : standardizedMeanDistance s m n = 0 ↔ m = n := by
  rw [standardizedMeanDistance, dist_eq_zero]
  constructor
  · intro he
    funext i
    have h := congrArg (fun x : EuclideanSpace ℝ ι => x i) he
    change m i / s i = n i / s i at h
    exact (div_left_inj₀ (hs i).ne').mp h
  · rintro rfl
    rfl

/-- Two laws with the same integrable covariate means have zero standardized mean distance. -/
theorem standardized_mean_distance_laws_eq_zero {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (s : ι → ℝ) (g : ι → X → ℝ)
    (h : ∀ i, Integrable (g i) μ ∧ Integrable (g i) ν ∧
      (∫ x, g i x ∂μ) = ∫ x, g i x ∂ν) :
    standardizedMeanDistance s (fun i => ∫ x, g i x ∂μ) (fun i => ∫ x, g i x ∂ν) = 0 := by
  have he : (fun i => ∫ x, g i x ∂μ) = (fun i => ∫ x, g i x ∂ν) :=
    funext fun i => (h i).2.2
  rw [he]
  simp [standardizedMeanDistance]

end CausalInference.PopulationAdjustment
