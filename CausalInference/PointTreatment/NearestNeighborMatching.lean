/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.ExactMatching

/-!
# Nearest neighbor matching for the treated

Each treated observation is compared with the observed outcome of its matched control.
The estimator splits into a regression contrast at the treated covariates, a discrepancy
in the control regression, and the contrast of observed residuals.

## Main definitions and results

* `IsNearestControlMatch`: a matched control minimizes the distance to its treated observation.
* `nearestMatchAtt`: the average of the observed paired contrasts.
* `nearestMatchAtt_decomposition`: the regression and residual decomposition.
* `abs_nearestMatchBias_le`: a Lipschitz bound on the control regression discrepancy.

## References

* A. Abadie and G. W. Imbens (2006), *Large Sample Properties of Matching Estimators for
  Average Treatment Effects*, Econometrica 74, 235 to 267.
-/

@[expose] public section

namespace CausalInference.PointTreatment

open Finset
open scoped NNReal

variable {ι 𝒲 : Type*}

/-- Each treated observation is assigned a control attaining the minimum covariate distance. -/
def IsNearestControlMatch [PseudoMetricSpace 𝒲] (s : Finset ι)
    (O : ι → 𝒲 × Bool × ℝ) (j : ι → ι) : Prop :=
  ∀ i ∈ matchArm s O true, j i ∈ matchArm s O false ∧
    ∀ l ∈ matchArm s O false, dist (O i).1 (O (j i)).1 ≤ dist (O i).1 (O l).1

/-- The mean of a quantity over the treated observations. -/
noncomputable def nearestTreatedMean (s : Finset ι) (O : ι → 𝒲 × Bool × ℝ)
    (f : ι → ℝ) : ℝ :=
  (∑ i ∈ matchArm s O true, f i) / (matchArm s O true).card

/-- The matching estimator averages the treated outcome minus its matched control outcome. -/
noncomputable def nearestMatchAtt (s : Finset ι) (O : ι → 𝒲 × Bool × ℝ) (j : ι → ι) : ℝ :=
  nearestTreatedMean s O fun i => (O i).2.2 - (O (j i)).2.2

/-- The change in the imputed contrast when the control regression is evaluated at the
matched controls instead of the treated observations. -/
noncomputable def nearestMatchBias (s : Finset ι) (O : ι → 𝒲 × Bool × ℝ) (j : ι → ι)
    (m₀ : 𝒲 → ℝ) : ℝ :=
  nearestTreatedMean s O fun i => m₀ (O i).1 - m₀ (O (j i)).1

/-- The actual matching estimator is the sum of the regression contrast at the treated
covariates, the control regression discrepancy, and the paired residual contrast. -/
theorem nearestMatchAtt_decomposition (s : Finset ι) (O : ι → 𝒲 × Bool × ℝ) (j : ι → ι)
    (m₁ m₀ : 𝒲 → ℝ) :
    nearestMatchAtt s O j =
      (nearestTreatedMean s O fun i => m₁ (O i).1 - m₀ (O i).1) +
      nearestMatchBias s O j m₀ +
      (nearestTreatedMean s O fun i =>
        ((O i).2.2 - m₁ (O i).1) - ((O (j i)).2.2 - m₀ (O (j i)).1)) := by
  unfold nearestMatchAtt nearestMatchBias nearestTreatedMean
  rw [← add_div, ← add_div, ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- The absolute control regression discrepancy is bounded by the Lipschitz constant
times the mean matching distance. This holds for any assignment, including a nearest match. -/
theorem abs_nearestMatchBias_le [PseudoMetricSpace 𝒲]
    (s : Finset ι) (O : ι → 𝒲 × Bool × ℝ) (j : ι → ι)
    (ht : (matchArm s O true).Nonempty) {m₀ : 𝒲 → ℝ} {L : ℝ≥0}
    (hm : LipschitzWith L m₀) :
    |nearestMatchBias s O j m₀| ≤
      (L : ℝ) * (nearestTreatedMean s O fun i => dist (O i).1 (O (j i)).1) := by
  have hcard : 0 < ((matchArm s O true).card : ℝ) := by exact_mod_cast ht.card_pos
  rw [nearestMatchBias, nearestTreatedMean, nearestTreatedMean, abs_div, abs_of_pos hcard,
    ← mul_div_assoc, mul_sum]
  refine div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)) hcard.le
  simpa only [Real.dist_eq] using hm.dist_le_mul (O i).1 (O (j i)).1

end CausalInference.PointTreatment
