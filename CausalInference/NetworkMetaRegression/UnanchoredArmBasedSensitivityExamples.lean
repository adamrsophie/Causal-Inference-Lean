/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.UnanchoredArmBasedSensitivity
public import CausalInference.NetworkMetaRegression.UnanchoredArmBasedIdentificationExamples

/-!
# A binary covariate sensitivity example

## Main results

* `armBased_binary_sensitivity_example`, `armBased_binary_sensitivity_recalibration`.

## References

* C. O. Chandler and K. J. Ishak (2026), *Anchors away: navigating single-arm indirect
  comparisons with multilevel unanchored meta-regression*, arXiv:2606.20341.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory NetworkMetaAnalysis IndirectComparison

private theorem binary_covMean {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    covMean (binaryLaw q) 0 = q := by
  rw [covMean, integral_binaryLaw hq]
  simp

/-- With aggregate prevalence one quarter and target prevalence three quarters, the
sensitivity curve is `1 + δ / 2`. It crosses zero at `δ = -2` and is constantly one in
the aggregate study population. -/
theorem armBased_binary_sensitivity_example (d : ℝ) :
    let F := binaryLaw (1 / 4)
    let Q := binaryLaw (3 / 4)
    let β : Fin 1 → ℝ := fun _ => 1
    let δ : Fin 1 → ℝ := fun _ => d
    armBasedSensitivity F Q id id 1 (9 / 4) β δ = 1 + d / 2 ∧
      (armBasedSensitivity F Q id id 1 (9 / 4) β δ = 0 ↔ d = -2) ∧
      (armBasedSensitivity F Q id id 1 (9 / 4) β δ =
        armBasedSensitivity F Q id id 1 (9 / 4) β 0 ↔ d = 0) ∧
      armBasedSensitivity F F id id 1 (9 / 4) β δ = 1 := by
  intro F Q β δ
  have ef : (1 / 4 : ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc]
  have eq : (3 / 4 : ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc]
  let _ : IsProbabilityMeasure F := isProbabilityMeasure_binaryLaw ef
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_binaryLaw eq
  have hf : ∀ i : Fin 1, Integrable (fun x => x i) F := fun _ => integrable_binaryLaw _ _
  have hq : ∀ i : Fin 1, Integrable (fun x => x i) Q := fun _ => integrable_binaryLaw _ _
  have mf : covMean F 0 = 1 / 4 := binary_covMean ef
  have mq : covMean Q 0 = 3 / 4 := binary_covMean eq
  have h0 : armBasedSensitivity F Q id id 1 (9 / 4) β 0 = 1 := by
    simp only [armBasedSensitivity, add_zero, id_eq, armBased_shift_mean_identity Q hq,
      armBased_calibrated_shift_identity F hf]
    norm_num [dotProduct, β, mf, mq]
  have hdiff : (covMean Q - covMean F) ⬝ᵥ δ = d / 2 := by
    simp only [dotProduct, Fintype.sum_unique, Fin.default_eq_zero, Pi.sub_apply, mq, mf, δ]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [armBased_sensitivity_identity hf hq, h0, hdiff]
  · rw [armBased_sensitivity_tipping_point (hf 0) (hq 0) (by rw [mf, mq]; norm_num), h0, mf, mq]
    norm_num [δ]
  · rw [armBased_sensitivity_direction_iff hf hq, hdiff]
    constructor <;> intro h <;> linarith
  · rw [armBased_sensitivity_source_invariant (F := F) (θ := 9 / 4)
      strictMono_id continuous_id (fun _ _ => integrable_binaryLaw _ _)
      ⟨9 / 4, rfl⟩ id 1 β δ, armBased_shift_mean_identity F hf]
    norm_num [β, dotProduct, mf]

/-- The sensitivity curve for the binary pair uses the observed comparator mean nine
quarters and agrees with the contrast from the recalibrated arm based model. -/
theorem armBased_binary_sensitivity_recalibration (δ : Fin 1 → ℝ) :
    let D := armBasedBinaryPair
    let M := armBasedBinaryPairModel
    let Q := binaryLaw (3 / 4)
    (M.recalibrate D id false ((fun _ => 1) + δ)).contrast D id id false true Q =
      armBasedSensitivity (D.law false) Q id id 1 (9 / 4) (fun _ => 1) δ := by
  intro D M Q
  have e := armBased_sensitivity_eq_recalibrated_contrast (D := D) (M := M) (j := false)
    (l := true) (by decide) Q id id δ
  rw [armBased_binary_pair_identification.2.1] at e
  exact e

end CausalInference.NetworkMetaRegression
