/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.UnanchoredArmBasedSubgroups
public import CausalInference.NetworkMetaRegression.UnanchoredArmBasedIdentificationExamples

/-!
# Examples of subgroup identification and affine solution sets

## Main definitions

* `armBasedTwoSubgroupDesign`.

## Main results

* `armBased_two_subgroups_identify`, `armBased_one_subgroup_dimension`,
  `armBased_one_binary_cross_classification`.

## References

* C. O. Chandler and K. J. Ishak (2026), *Anchors away: navigating single-arm indirect
  comparisons with multilevel unanchored meta-regression*, arXiv:2606.20341.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory NetworkMetaAnalysis IndirectComparison

/-- One study reports the subgroup means at the covariate values zero and one. -/
noncomputable def armBasedTwoSubgroupDesign : ArmBasedDesign Unit Unit 1 :=
  ⟨id, fun _ => binaryLaw (1 / 2), fun _ => .subgroups 1 twoPointSubgroups⟩

private theorem two_moments (w : (Fin 1 → ℝ) × ℝ) :
    armBasedSubgroupMoments twoPointSubgroups w = ![w.2, w.2 + w.1 0] := by
  funext z
  fin_cases z <;> simp [armBasedSubgroupMoments, covMean, twoPointSubgroups, dotProduct]

/-- Subgroup means two and five identify the study intercept two and slope three. -/
theorem armBased_two_subgroups_identify :
    let D := armBasedTwoSubgroupDesign
    let M : ArmBasedModel Unit Unit 1 := ⟨fun _ => 2, fun _ _ => 3⟩
    M.data D armBasedDeterministicOutcome measurable_id () = (![2, 5] : Fin 2 → ℝ) ∧
      ∀ N : ArmBasedModel Unit Unit 1,
        N.data D armBasedDeterministicOutcome measurable_id =
          M.data D armBasedDeterministicOutcome measurable_id →
        N.intercept () = 2 ∧ N.slope () 0 = 3 := by
  intro D M
  have he := armBased_subgroupMeans_identity twoPointSubgroups
    integrable_twoPointSubgroups ((fun _ => (3 : ℝ)), 2)
  refine ⟨?_, fun N hd => ?_⟩
  · rw [two_moments] at he
    have hm : subgroupMeans twoPointSubgroups id 0 0 (fun _ => 3, 2) = ![2, 5] := by
      simpa only [show (2 : ℝ) + 3 = 5 by norm_num] using he
    funext z
    have hz := congrFun hm z
    simp only [subgroupMeans, coefMean_eq_shiftMean, zero_add] at hz
    exact hz
  · have hi : Function.Injective (armBasedSubgroupMoments twoPointSubgroups) := by
      intro u v e
      rw [two_moments, two_moments] at e
      have e0 : u.2 = v.2 := congrFun e 0
      have e1 : u.2 + u.1 0 = v.2 + v.1 0 := congrFun e 1
      rw [e0] at e1
      exact Prod.ext (funext fun i => by fin_cases i; exact add_left_cancel e1) e0
    obtain ⟨h0, h1⟩ := ArmBasedModel.subgroup_parameters_eq (j := ()) rfl
      integrable_twoPointSubgroups hi hd
    exact ⟨h0, congrFun h1 0⟩

/-- One subgroup at covariate zero leaves a one dimensional affine solution set. -/
theorem armBased_one_subgroup_dimension :
    let F := fun _ : Fin 1 => Measure.dirac (0 : Fin 1 → ℝ)
    let w : (Fin 1 → ℝ) × ℝ := (fun _ => 3, 2)
    let S := AffineSubspace.mk' w (LinearMap.ker (armBasedSubgroupMoments F))
    Module.finrank ℝ S.direction = 1 ∧
      ∃ v, v ≠ w ∧ subgroupMeans F id 0 0 v = subgroupMeans F id 0 0 w := by
  intro F w S
  have hf : ∀ (z : Fin 1) (i : Fin 1), Integrable (fun x : Fin 1 → ℝ => x i) (F z) :=
    fun _ _ => integrable_dirac (by simp)
  have hr : LinearMap.range (armBasedSubgroupMoments F) = ⊤ := by
    apply LinearMap.range_eq_top.2
    intro y
    refine ⟨(0, y 0), funext fun z => ?_⟩
    change y 0 + covMean (F z) ⬝ᵥ (0 : Fin 1 → ℝ) = y z
    rw [Subsingleton.elim z 0, dotProduct_zero, add_zero]
  have hd := (armBased_subgroup_fiber_dimension F hf w).2
  rw [hr, finrank_top] at hd
  refine ⟨?_, armBased_subgroup_fewer_not_identified F hf (by decide) w⟩
  simpa [S] using hd

/-- A single binary covariate with both cells distinguishes every slope and intercept
under the exponential inverse link. -/
theorem armBased_one_binary_cross_classification :
    Function.Injective (fun w : (Fin 1 → ℝ) × ℝ => fun b : Fin 1 → Bool =>
      shiftMean (Measure.dirac (armBasedBinaryPattern b)) Real.exp (fun x => x ⬝ᵥ w.1) w.2) :=
  armBased_cross_classified_injective Real.exp_strictMono

end CausalInference.NetworkMetaRegression
