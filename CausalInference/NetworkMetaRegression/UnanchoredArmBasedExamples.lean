/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.UnanchoredArmBasedPair
public import CausalInference.NetworkMetaRegression.UnanchoredArmBasedSensitivityExamples

/-!
# Three treatments with binary covariates

One study reports individual data and two other studies report aggregate means. Each study
examines a different treatment.

## Main definitions

* `armBasedThreeTreatmentDesign`, `armBasedThreeTreatmentModel`.

## Main results

* `armBased_three_treatment_contrasts`, `armBased_pair_tracked_example`.

## References

* C. O. Chandler and K. J. Ishak (2026), *Anchors away: navigating single-arm indirect
  comparisons with multilevel unanchored meta-regression*, arXiv:2606.20341.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory EffectMeasure NetworkMetaAnalysis
open ArmBasedModel

/-- The binary covariate prevalences are one half, one quarter, and three quarters. Only
study zero reports individual data. -/
noncomputable def armBasedThreeTreatmentDesign : ArmBasedDesign (Fin 3) (Fin 3) 1 :=
  ⟨id, fun j => binaryLaw (![1 / 2, 1 / 4, 3 / 4] j),
    fun j => if j = 0 then .individual else .aggregate⟩

/-- The study intercepts are one, three and six, and all slopes are two. -/
noncomputable def armBasedThreeTreatmentModel : ArmBasedModel (Fin 3) (Fin 3) 1 :=
  ⟨![1, 3, 6], fun _ _ => 2⟩

/-- Every ordered contrast is identified in the target with binary prevalence one half.
The two aggregate means are seven halves and fifteen halves, and the three contrasts
in ascending treatment order are two, five and three. -/
theorem armBased_three_treatment_contrasts :
    let D := armBasedThreeTreatmentDesign
    let M := armBasedThreeTreatmentModel
    let Q := binaryLaw (1 / 2)
    (∀ j l, PointIdentified (sharedClass D id Set.univ)
      (data D armBasedDeterministicOutcome measurable_id) (fun N => N.contrast D id id j l Q)) ∧
    M.mean D id 1 (D.law 1) = 7 / 2 ∧ M.mean D id 2 (D.law 2) = 15 / 2 ∧
    (∀ j l, M.contrast D id id j l Q = M.intercept j - M.intercept l) ∧
    M.contrast D id id 1 0 Q = 2 ∧ M.contrast D id id 2 0 Q = 5 ∧
    M.contrast D id id 2 1 Q = 3 := by
  classical
  intro D M Q
  have hpr (j : Fin 3) : IsProbabilityMeasure (D.law j) := by
    fin_cases j <;> exact isProbabilityMeasure_binaryLaw (by norm_num [Set.mem_Icc])
  have hpc (j : Fin 3) : IsProbabilityMeasure (D.calibrationLaw j) := by
    fin_cases j <;> exact hpr _
  have hF (j : Fin 3) : IsFiniteMeasure (D.law j) := by
    let := hpr j
    infer_instance
  have hne (j : Fin 3) : D.law j ≠ 0 := by
    let := hpr j
    exact IsProbabilityMeasure.ne_zero _
  have hclass : M ∈ sharedClass D id Set.univ :=
    ⟨fun _ _ _ _ => rfl, fun j _ _ _ => by fin_cases j <;> exact integrable_binaryLaw _ _⟩
  have h0 : D.report 0 = .individual := rfl
  have hr : AffineRank (D.law 0) := affineRank_binaryLaw_half
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_binaryLaw_half
  have hQ : ∀ i : Fin 1, Integrable (fun x => x i) Q := fun _ => integrable_binaryLaw _ _
  have hcal (j : Fin 3) :
      (if D.report j = .individual then M.intercept j else
        calibratedShift (D.calibrationLaw j) id (M.slope (D.treatment 0))
          (M.mean D id j (D.calibrationLaw j))) = M.intercept j := by
    split_ifs
    · rfl
    · exact (intercept_eq_calibrated strictMono_id (hpc j) (hclass.2 j trivial ‹_›)).symm
  have hC (j l : Fin 3) : M.contrast D id id j l Q = M.intercept j - M.intercept l := by
    rw [contrast_eq_calibrated (a := 0) strictMono_id hclass trivial trivial trivial
      (fun j _ => hpc j)]
    dsimp only
    rw [hcal j, hcal l]
    simp only [id_eq, armBased_shift_mean_identity Q hQ]
    ring
  refine ⟨fun j l => contrast_identified armBasedDeterministicOutcome_mean strictMono_id
    h0 trivial hr (fun j _ => hF j) (fun j _ => hne j) (fun j _ => hpc j)
    trivial trivial Q id, ?_, ?_, hC, ?_, ?_, ?_⟩
  · change shiftMean (binaryLaw (1 / 4)) id (fun x : Fin 1 → ℝ => x ⬝ᵥ fun _ => (2 : ℝ)) 3 = _
    rw [shiftMean, integral_binaryLaw (by norm_num [Set.mem_Icc])]
    norm_num [dotProduct]
  · change shiftMean (binaryLaw (3 / 4)) id (fun x : Fin 1 → ℝ => x ⬝ᵥ fun _ => (2 : ℝ)) 6 = _
    rw [shiftMean, integral_binaryLaw (by norm_num [Set.mem_Icc])]
    norm_num [dotProduct]
  all_goals rw [hC]; norm_num [M, armBasedThreeTreatmentModel]

/-- The Boolean two treatment specialization identifies the unanchored marginal
contrast on the binary covariate example. -/
theorem armBased_pair_tracked_example :
    PointIdentified (MultilevelModel.unanchoredClass id (binaryLaw (1 / 4)) true false)
      (MultilevelModel.unanchoredData armBasedDeterministicOutcome measurable_id
        (binaryLaw (1 / 2)) (binaryLaw (1 / 4)) true false true false)
      (fun M : MultilevelModel Bool Bool 1 => linkMarginal id (binaryLaw (1 / 2))
        (M.surface id (M.μ true) true) (M.surface id (M.μ false) false)) := by
  let _ : IsProbabilityMeasure (binaryLaw (1 / 2)) := isProbabilityMeasure_binaryLaw_half
  let _ : IsProbabilityMeasure (binaryLaw (1 / 4)) :=
    isProbabilityMeasure_binaryLaw (by norm_num [Set.mem_Icc])
  exact (armBased_pair_shared_identification armBasedDeterministicOutcome_mean strictMono_id
    affineRank_binaryLaw_half).2 (binaryLaw (1 / 2)) id

end CausalInference.NetworkMetaRegression
