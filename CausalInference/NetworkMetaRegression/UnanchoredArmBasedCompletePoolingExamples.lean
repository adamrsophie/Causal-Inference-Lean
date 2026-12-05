/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.UnanchoredArmBasedCompletePooling
public import CausalInference.NetworkMetaRegression.UnanchoredArmBasedIdentificationExamples

/-!
# Complete pooling with two studies of one treatment

## Main definitions

* `armBasedRepeatedTreatmentDesign`, `armBasedRepeatedTreatmentModel`.

## Main results

* `armBased_complete_pooling_example`, `armBased_complete_pooling_individual_example`.

## References

* C. O. Chandler and K. J. Ishak (2026), *Anchors away: navigating single-arm indirect
  comparisons with multilevel unanchored meta-regression*, arXiv:2606.20341.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory NetworkMetaAnalysis

/-- Studies zero and one have treatment `false`, and study two has treatment `true`.
All three studies report one mean at the covariate value zero. -/
noncomputable def armBasedRepeatedTreatmentDesign : ArmBasedDesign (Fin 3) Bool 1 :=
  ⟨fun j => decide (j = 2), fun _ => Measure.dirac 0, fun _ => .aggregate⟩

/-- The three no pooling intercepts are one, two and three. The slopes are zero. -/
noncomputable def armBasedRepeatedTreatmentModel : ArmBasedModel (Fin 3) Bool 1 :=
  ⟨fun j => (j.val : ℝ) + 1, 0⟩

/-- At zero slope the study means one and two contradict complete pooling. The no pooling
contrasts are minus two and minus one, while the complete pooling contrasts agree. -/
theorem armBased_complete_pooling_example :
    let D := armBasedRepeatedTreatmentDesign
    let M := armBasedRepeatedTreatmentModel
    let Q := Measure.dirac (0 : Fin 1 → ℝ)
    let C := ArmBasedModel.completePooling D (fun k => if k then 3 else 1) 0
    (∀ a, (ArmBasedModel.completePooling D a 0).data D armBasedDeterministicOutcome measurable_id ≠
      M.data D armBasedDeterministicOutcome measurable_id) ∧
      M.contrast D id id 0 2 Q = -2 ∧ M.contrast D id id 1 2 Q = -1 ∧
      C.contrast D id id 0 2 Q = C.contrast D id id 1 2 Q := by
  intro D M Q C
  have hp (j : Fin 3) : IsProbabilityMeasure (D.calibrationLaw j) := by
    change IsProbabilityMeasure (Measure.dirac (0 : Fin 1 → ℝ))
    infer_instance
  have hi (j : Fin 3) (c : ℝ) :
      Integrable (fun x : Fin 1 → ℝ => id (c + x ⬝ᵥ (0 : Bool → Fin 1 → ℝ) (D.treatment j)))
        (D.calibrationLaw j) := integrable_dirac (by simp)
  have hcal (j : Fin 3) :
      calibratedShift (D.calibrationLaw j) id 0 (M.mean D id j (D.calibrationLaw j)) =
        (j.val : ℝ) + 1 :=
    (ArmBasedModel.intercept_eq_calibrated (M := M) strictMono_id (hp j) (hi j)).symm
  refine ⟨fun a => ArmBasedModel.complete_pooling_data_ne M a 0 (j := 0) (l := 1)
      (by intro e; cases e) (by intro e; cases e) rfl strictMono_id hp hi ?_, ?_, ?_,
      ArmBasedModel.complete_pooling_contrast_eq (ginv := id) _ _ rfl rfl id Q⟩
  · change calibratedShift (D.calibrationLaw 0) id 0 (M.mean D id 0 (D.calibrationLaw 0)) ≠
      calibratedShift (D.calibrationLaw 1) id 0 (M.mean D id 1 (D.calibrationLaw 1))
    rw [hcal, hcal]
    norm_num
  all_goals norm_num [ArmBasedModel.contrast, EffectMeasure.linkMarginal,
    ArmBasedModel.surface, M, Q, armBasedRepeatedTreatmentModel]

/-- The individual data in the binary example identify complete pooling intercept one
and slope one for the treatment labeled `true`. -/
theorem armBased_complete_pooling_individual_example :
    let D := armBasedBinaryPair
    let C := ArmBasedModel.completePooling D (fun k => if k then 1 else 2) (fun _ _ => 1)
    ∀ a β, (ArmBasedModel.completePooling D a β).data D armBasedDeterministicOutcome measurable_id =
      C.data D armBasedDeterministicOutcome measurable_id → a true = 1 ∧ β true 0 = 1 := by
  intro D C a β hd
  have hf : IsFiniteMeasure (D.law true) := by
    change IsFiniteMeasure (binaryLaw (1 / 2))
    let := isProbabilityMeasure_binaryLaw_half
    infer_instance
  have ⟨ha, hb⟩ := ArmBasedModel.complete_pooling_parameters_eq (j := true)
    armBasedDeterministicOutcome_mean strictMono_id hf affineRank_binaryLaw_half rfl hd
  exact ⟨ha, congrFun hb 0⟩

end CausalInference.NetworkMetaRegression
