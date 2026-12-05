/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.UnanchoredArmBasedSubgroups
public import CausalInference.NetworkMetaRegression.UnanchoredArmBasedUnrestricted

/-!
# Sensitivity to different slopes in unanchored comparisons

Perturb the slope of the aggregate comparator by a vector and recalibrate its intercept
to keep its study mean fixed. This gives an affine sensitivity function under the
identity link on the outcome mean scale. On every admissible scale the perturbation has
no effect when the target is the aggregate study itself.

## Main definitions

* `armBasedSensitivity`.

## Main results

* `armBased_sensitivity_eq_recalibrated_contrast`, `armBased_sensitivity_identity`,
  `armBased_sensitivity_direction_iff`, `armBased_sensitivity_tipping_point`.
* `armBased_sensitivity_source_invariant`.

## References

* C. O. Chandler and K. J. Ishak (2026), *Anchors away: navigating single-arm indirect
  comparisons with multilevel unanchored meta-regression*, arXiv:2606.20341.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory EffectMeasure IndirectComparison NetworkMetaAnalysis

variable {p : ℕ}

/-- The standardized contrast of the aggregate comparator against the individual data arm,
when the comparator slope is the individual data slope plus `δ`. -/
noncomputable def armBasedSensitivity (F Q : Measure (Fin p → ℝ)) (ginv h : ℝ → ℝ)
    (a θ : ℝ) (β δ : Fin p → ℝ) : ℝ :=
  h (shiftMean Q ginv (fun x => x ⬝ᵥ (β + δ)) (calibratedShift F ginv (β + δ) θ)) -
    h (shiftMean Q ginv (fun x => x ⬝ᵥ β) a)

/-- The two study sensitivity function is the arm based contrast in the recalibrated model,
with the individual data slope and intercept held fixed. -/
theorem armBased_sensitivity_eq_recalibrated_contrast {J K : Type*} {D : ArmBasedDesign J K p}
    {M : ArmBasedModel J K p} {j l : J} (hj : D.treatment l ≠ D.treatment j)
    (Q : Measure (Fin p → ℝ)) (ginv h : ℝ → ℝ) (δ : Fin p → ℝ) :
    let β := M.slope (D.treatment l)
    (M.recalibrate D ginv (D.treatment j) (β + δ)).contrast D ginv h j l Q =
      armBasedSensitivity (D.law j) Q ginv h (M.intercept l)
        (M.mean D ginv j (D.law j)) β δ := by
  classical
  intro β
  rw [ArmBasedModel.contrast, ArmBasedModel.recalibrate_surface_of_ne hj, linkMarginal]
  unfold armBasedSensitivity ArmBasedModel.surface shiftMean
  simp [ArmBasedModel.recalibrate, β]

/-- The identity link shift mean is its intercept plus the dot product with the covariate mean. -/
theorem armBased_shift_mean_identity (F : Measure (Fin p → ℝ)) [IsProbabilityMeasure F]
    (hF : ∀ i, Integrable (fun x => x i) F) (a : ℝ) (β : Fin p → ℝ) :
    shiftMean F id (fun x => x ⬝ᵥ β) a = a + covMean F ⬝ᵥ β := by
  have h := congrFun (armBased_subgroupMeans_identity (fun _ : Fin 1 => F)
    (fun _ => hF) (β, a)) 0
  change subgroupMeans (fun _ : Fin 1 => F) id 0 0 (β, a) 0 = a + covMean F ⬝ᵥ β at h
  simpa only [subgroupMeans, coefMean_eq_shiftMean, zero_add] using h

/-- A shift that preserves the aggregate mean under the identity link is the reported mean
minus the dot product of the comparator slope with the covariate mean. -/
theorem armBased_calibrated_shift_identity (F : Measure (Fin p → ℝ)) [IsProbabilityMeasure F]
    (hF : ∀ i, Integrable (fun x => x i) F) (θ : ℝ) (β : Fin p → ℝ) :
    calibratedShift F id β θ = θ - covMean F ⬝ᵥ β := by
  have he := armBased_shift_mean_identity F hF (θ - covMean F ⬝ᵥ β) β
  rw [sub_add_cancel] at he
  have hi (c : ℝ) : Integrable (fun x => id (c + x ⬝ᵥ β)) F :=
    (integrable_const c).add (integrable_finsetSum _ fun i _ => (hF i).mul_const (β i))
  have e := calibratedShift_eq strictMono_id hi (c := θ - covMean F ⬝ᵥ β)
  rwa [he] at e

/-- On the outcome mean scale under the identity link, the contrast depends affinely on the
slope perturbation. Its directional coefficient is the difference of the covariate means. -/
theorem armBased_sensitivity_identity {F Q : Measure (Fin p → ℝ)}
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q]
    (hF : ∀ i, Integrable (fun x => x i) F) (hQ : ∀ i, Integrable (fun x => x i) Q)
    (a θ : ℝ) (β δ : Fin p → ℝ) :
    armBasedSensitivity F Q id id a θ β δ =
      armBasedSensitivity F Q id id a θ β 0 + (covMean Q - covMean F) ⬝ᵥ δ := by
  simp only [armBasedSensitivity, id_eq, add_zero,
    armBased_shift_mean_identity Q hQ, armBased_calibrated_shift_identity F hF]
  simp only [dotProduct_add, sub_dotProduct]
  ring

/-- The contrast is unchanged exactly for perturbations orthogonal to the difference of
target and aggregate study covariate means. -/
theorem armBased_sensitivity_direction_iff {F Q : Measure (Fin p → ℝ)}
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q]
    (hF : ∀ i, Integrable (fun x => x i) F) (hQ : ∀ i, Integrable (fun x => x i) Q)
    (a θ : ℝ) (β δ : Fin p → ℝ) :
    armBasedSensitivity F Q id id a θ β δ = armBasedSensitivity F Q id id a θ β 0 ↔
      (covMean Q - covMean F) ⬝ᵥ δ = 0 := by
  rw [armBased_sensitivity_identity hF hQ]
  constructor <;> intro h <;> linarith

/-- For one covariate with unequal means, the tipping point is the negative unperturbed
contrast divided by the difference in covariate means. -/
theorem armBased_sensitivity_tipping_point {F Q : Measure (Fin 1 → ℝ)}
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q]
    (hF : Integrable (fun x => x 0) F) (hQ : Integrable (fun x => x 0) Q)
    (hm : covMean Q 0 ≠ covMean F 0) (a θ : ℝ) (β δ : Fin 1 → ℝ) :
    armBasedSensitivity F Q id id a θ β δ = 0 ↔
      δ 0 = -armBasedSensitivity F Q id id a θ β 0 / (covMean Q 0 - covMean F 0) := by
  have hf (i : Fin 1) : Integrable (fun x => x i) F := by simpa [Subsingleton.elim i 0] using hF
  have hq (i : Fin 1) : Integrable (fun x => x i) Q := by simpa [Subsingleton.elim i 0] using hQ
  rw [armBased_sensitivity_identity hf hq, eq_div_iff (sub_ne_zero.2 hm)]
  simp only [dotProduct, Fintype.sum_unique, Fin.default_eq_zero, Pi.sub_apply]
  constructor <;> intro h <;> linarith [mul_comm (δ 0) (covMean Q 0 - covMean F 0)]

/-- In the aggregate study population the perturbation is invisible for any strictly
increasing continuous inverse link and any contrast scale. The reported mean must belong
to the inverse link's range. -/
theorem armBased_sensitivity_source_invariant {F : Measure (Fin p → ℝ)}
    [IsProbabilityMeasure F] {ginv : ℝ → ℝ} (hmono : StrictMono ginv) (hcont : Continuous ginv)
    (hint : ∀ (b : Fin p → ℝ) c, Integrable (fun x => ginv (c + x ⬝ᵥ b)) F)
    {θ : ℝ} (hθ : θ ∈ Set.range ginv) (h : ℝ → ℝ) (a : ℝ) (β δ : Fin p → ℝ) :
    armBasedSensitivity F F ginv h a θ β δ =
      h θ - h (shiftMean F ginv (fun x => x ⬝ᵥ β) a) := by
  have hm : Measurable (fun x : Fin p → ℝ => x ⬝ᵥ (β + δ)) :=
    (by unfold dotProduct; fun_prop : Continuous fun x : Fin p → ℝ => x ⬝ᵥ (β + δ)).measurable
  rw [← range_shiftMean hmono hcont hm (hint (β + δ))] at hθ
  rw [armBasedSensitivity, shiftMean_calibratedShift hθ]

end CausalInference.NetworkMetaRegression
