/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.NearestNeighborMatchingRates

/-!
# Uniform examples for nearest neighbor discrepancy

## Main results

* `nearestSampleDistance_uniform_interval_example`: the interval bound is attained at zero.
* `nearestSampleDistance_uniform_square_example`: four uniform controls on the square have
  mean nearest distance from the origin at most one over the square root of five.

## References

* A. Abadie and G. W. Imbens (2006), *Large Sample Properties of Matching Estimators for
  Average Treatment Effects*, Econometrica 74, 235 to 267.
-/

@[expose] public section

namespace CausalInference.PointTreatment

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

/-- Uniform probability on the unit interval has lower mass constant one. -/
theorem nearestInterval_volume_mass : HasIntervalMassLowerBound volume 1 := by
  intro a b hab
  rw [measureReal_def, unitInterval.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), one_mul]

/-- Uniform probability on the cube has lower mass constant one. -/
theorem nearestCube_volume_mass (k : ℕ) :
    HasCubeMassLowerBound (volume : Measure (Fin k → I)) 1 := by
  intro a b t ht _ hlen
  have he : Icc a b = univ.pi (fun i => Icc (a i) (b i)) := by
    ext x
    simp only [mem_Icc, mem_pi, mem_univ, true_implies, Pi.le_def, forall_and]
  rw [he, measureReal_def, volume_pi_pi]
  simp_rw [unitInterval.volume_Icc, hlen]
  simp [ENNReal.toReal_pow, ENNReal.toReal_ofReal ht]

/-- On the product of uniform laws, the interval bound agrees with the exact mean at zero. -/
theorem nearestSampleDistance_uniform_interval_example {M : ℕ} (hM : 0 < M) :
    let v := Measure.pi (fun _ : Fin M => (volume : Measure I))
    (∫ z, nearestSampleDistance hM (0 : I) z ∂v) = 1 / (M + 1) ∧
    (∫ z, nearestSampleDistance hM (0 : I) z ∂v) ≤ 1 / (M + 1) := by
  let v := Measure.pi (fun _ : Fin M => (volume : Measure I))
  have hind : iIndepFun (fun i (z : Fin M → I) => z i) v :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hlaw (i : Fin M) : HasLaw (fun z : Fin M → I => z i) volume v :=
    (measurePreserving_eval (fun _ : Fin M => (volume : Measure I)) i).hasLaw
  exact ⟨integral_nearestSampleDistance_uniform_zero hM hind hlaw,
    by simpa only [one_mul] using
      integral_nearestSampleDistance_interval_le hM hind hlaw zero_lt_one
        nearestInterval_volume_mass 0⟩

/-- Four independent uniform controls on the square give the explicit upper bound
`1 / (5 : ℝ) ^ (2 : ℝ)⁻¹` at the origin. -/
theorem nearestSampleDistance_uniform_square_example :
    let v := Measure.pi (fun _ : Fin 4 => (volume : Measure (Fin 2 → I)))
    (∫ z, nearestSampleDistance (by decide : 0 < 4) (fun _ : Fin 2 => (0 : I)) z ∂v) ≤
      1 / (5 : ℝ) ^ (2 : ℝ)⁻¹ := by
  let v := Measure.pi (fun _ : Fin 4 => (volume : Measure (Fin 2 → I)))
  have hind : iIndepFun (fun i (z : Fin 4 → (Fin 2 → I)) => z i) v :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hlaw (i : Fin 4) : HasLaw (fun z : Fin 4 → (Fin 2 → I) => z i) volume v :=
    (measurePreserving_eval (fun _ : Fin 4 => (volume : Measure (Fin 2 → I))) i).hasLaw
  have h := integral_nearestSampleDistance_cube_le (by decide : 0 < 2)
    (by decide : 0 < 4) hind hlaw zero_lt_one (nearestCube_volume_mass 2) (fun _ => 0)
  norm_num at h ⊢
  exact h

end CausalInference.PointTreatment
