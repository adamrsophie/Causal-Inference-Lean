/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Efficiency.WeightedEffectBoundSubpopulation
public import CausalInference.Efficiency.BoundExamples

/-!
# Efficiency bounds for two covariate cells

The covariate cells are equally probable, with respective effects zero and two. Treatment
probability is one quarter in both cells, and each conditional arm variance is one.

## Main results

* `two_point_subpopulation_bound` computes the bound and trimming objective for the cell
  with effect two.
* `two_point_subpopulation_eif` evaluates the influence function in each arm.
* `two_point_tilted_bound` computes the bound when that cell receives twice the weight.

## References

* K. Hirano, G. W. Imbens and G. Ridder (2003), *Efficient Estimation of Average Treatment
  Effects Using the Estimated Propensity Score*, Econometrica 71, 1161 to 1189.
-/

@[expose] public section

namespace CausalInference.Efficiency.WeightedBoundExample

open MeasureTheory ProbabilityTheory Set Filter PointTreatment
open scoped ProbabilityTheory ENNReal

local notation "W" => (fun ω : Fin 3 → Bool => ω 0)
local notation "A" => (fun ω : Fin 3 → Bool => ω 1)
local notation "μ" => twoPointLaw
local notation "e" => (fun _ : Bool => (1 / 4 : ℝ))

private theorem meanIgnorable_twoPoint (a : Bool) : MeanIgnorable μ A W twoPointOutcome a :=
  twoPoint_ignorable.meanIgnorable (measurable_coord 0) (measurable_coord 1)
    measurable_twoPointOutcome a Integrable.of_finite

private theorem sqRegression_twoPoint :
    IsOutcomeRegression μ A W
      (fun ω => (obsOutcome A twoPointOutcome ω - twoPointRegression (A ω) (W ω)) ^ 2)
      (fun _ _ => 1) := by
  have hign := (ignorable_iff_indicatorIgnorable (measurable_coord 0) (measurable_coord 1)
    measurable_twoPointOutcome).mp twoPoint_ignorable
  apply isOutcomeRegression_sq_of_indicatorIgnorable (measurable_coord 0) (measurable_coord 1)
    measurable_twoPointOutcome (fun _ => MemLp.of_discrete) twoPoint_isPropensityScore
    twoPoint_isOutcomeRegression hign twoPoint_strictOverlapAE.overlapAE (fun _ => measurable_const)
  intro a
  have heq : (fun ω => (twoPointOutcome a ω - twoPointRegression a (W ω)) ^ 2) =
      fun _ => (1 : ℝ) := by
    funext ω
    cases ω 2 <;> simp [twoPointOutcome, boolSign]
  rw [heq, condExp_const (measurable_coord 0).comap_le]

private theorem cate_twoPoint :
    cate μ W twoPointOutcome =ᵐ[μ] fun ω => if W ω then 2 else 0 := by
  have h := twoPoint_isOutcomeRegression.sub_ae_eq_cate (measurable_coord 0)
    (measurable_coord 1) (fun _ => Integrable.of_finite) twoPoint_isPropensityScore
    meanIgnorable_twoPoint twoPoint_strictOverlapAE.overlapAE
  filter_upwards [h] with ω hw
  rw [← hw]
  simp [twoPointRegression]

private theorem individual_twoPoint (ω : Fin 3 → Bool) :
    indivEffect twoPointOutcome ω = if W ω then 2 else 0 := by
  simp [indivEffect, twoPointOutcome, twoPointRegression]

private theorem high_cell_mass : (μ).real (W ⁻¹' ({true} : Set Bool)) = 1 / 2 := by
  rw [← integral_indicator_one ((measurable_coord 0) (measurableSet_singleton true))]
  change (∫ ω, ({true} : Set Bool).indicator (1 : Bool → ℝ) (W ω) ∂μ) = 1 / 2
  rw [integral_twoPoint_coord_eq 0]
  norm_num [Set.indicator_apply]

private theorem high_cell_effect :
    (∫ ω, indivEffect twoPointOutcome ω ∂μ[|W ⁻¹' ({true} : Set Bool)]) = 2 := by
  rw [← tiltedAte_indicator_eq_cond (measurable_coord 0) (measurableSet_singleton true)
    Integrable.of_finite (by rw [high_cell_mass]; norm_num)]
  simp only [tiltedAte, individual_twoPoint]
  rw [integral_twoPoint_coord_eq 0
    (fun w => ({true} : Set Bool).indicator 1 w * (if w then 2 else 0)),
    integral_twoPoint_coord_eq 0 (({true} : Set Bool).indicator 1)]
  norm_num [Set.indicator_apply]

private theorem high_cell_cate :
    cate μ W twoPointOutcome =ᵐ[(μ).restrict (W ⁻¹' ({true} : Set Bool))] fun _ => 2 := by
  filter_upwards [ae_mono Measure.restrict_le_self cate_twoPoint,
    ae_restrict_mem ((measurable_coord 0) (measurableSet_singleton true))] with ω h hw
  have hW : W ω = true := hw
  simp [h, hW]

/-- On the higher effect cell the target equals two, the efficiency bound is thirty two
thirds, and the trimming objective equals the bound at unit arm variance. -/
theorem two_point_subpopulation_bound :
    (∫ ω, indivEffect twoPointOutcome ω ∂μ[|W ⁻¹' ({true} : Set Bool)]) = 2 ∧
    IsLUB (weightedEffectSubmodelBounds μ A twoPointOutcome W (({true} : Set Bool).indicator 1))
      (32 / 3) ∧
    trimmingObjective (twoPointLaw.map W) e {true} = ENNReal.ofReal (32 / 3) := by
  have hp : 0 < (μ).real (W ⁻¹' ({true} : Set Bool)) := by rw [high_cell_mass]; norm_num
  have h := isLUB_submodelBounds_subpopulation (measurable_coord 0) (measurable_coord 1)
    measurable_twoPointOutcome (fun _ => MemLp.of_discrete)
    twoPoint_isPropensityScore twoPoint_isOutcomeRegression sqRegression_twoPoint
    meanIgnorable_twoPoint twoPoint_strictOverlapAE (measurableSet_singleton true) hp
  dsimp only at h
  rw [high_cell_effect] at h
  have hnum : (∫ ω in W ⁻¹' ({true} : Set Bool),
      (1 : ℝ) / (1 / 4) + 1 / (1 - 1 / 4) + (cate μ W twoPointOutcome ω - 2) ^ 2 ∂μ) =
      8 / 3 := by
    have heq := integral_congr_ae (high_cell_cate.mono fun ω hw => show
      (1 : ℝ) / (1 / 4) + 1 / (1 - 1 / 4) + (cate μ W twoPointOutcome ω - 2) ^ 2 =
        16 / 3 by rw [hw]; norm_num)
    rw [heq, integral_const, measureReal_def, Measure.restrict_apply_univ,
      ← measureReal_def, high_cell_mass, smul_eq_mul]
    norm_num
  rw [hnum, high_cell_mass] at h
  have hvar : weightedEffectEfficiencyVariance μ W twoPointOutcome e (fun _ _ => 1)
      (({true} : Set Bool).indicator 1) = 32 / 3 := by
    have hl := isLUB_submodelBounds_weightedEffect (measurable_coord 0) (measurable_coord 1)
      measurable_twoPointOutcome (fun _ => MemLp.of_discrete) twoPoint_isPropensityScore
      twoPoint_isOutcomeRegression sqRegression_twoPoint meanIgnorable_twoPoint
      twoPoint_strictOverlapAE (measurable_one.indicator (measurableSet_singleton true))
      (C := 1) (by intro w; cases w <;> norm_num [Set.indicator_apply])
      (by
        rw [integral_twoPoint_coord_eq 0]
        norm_num [Set.indicator_apply])
    exact hl.unique (by convert h using 1; norm_num)
  have ht := weightedEffectEfficiencyVariance_indicator_eq_trimmingObjective
    (measurable_coord 0) measurable_const twoPoint_strictOverlapAE
    (measurableSet_singleton true) hp (Y := twoPointOutcome) Integrable.of_finite
    (v := fun _ _ => 1) (σ2 := 1) (by norm_num) (fun _ => ae_of_all _ fun _ => rfl) high_cell_cate
  rw [hvar, ENNReal.ofReal_one, one_mul] at ht
  exact ⟨high_cell_effect, by convert h using 1; norm_num, ht.symm⟩

/-- Inside the retained cell the influence function scales the noise by eight in the treated
arm and by negative eight thirds in the control arm. Outside the cell it is zero. -/
theorem two_point_subpopulation_eif (ω : Fin 3 → Bool) :
    weightedEffectEIF e twoPointRegression (({true} : Set Bool).indicator 1)
      (∫ z, indivEffect twoPointOutcome z ∂μ[|W ⁻¹' ({true} : Set Bool)])
      ((μ).real (W ⁻¹' ({true} : Set Bool))) (obsData A twoPointOutcome W ω) =
      if W ω then (if A ω then 8 else -(8 / 3)) * boolSign (ω 2) else 0 := by
  have hr : obsOutcome A twoPointOutcome ω - twoPointRegression (A ω) (W ω) = boolSign (ω 2) := by
    rw [twoPoint_obsOutcome, add_sub_cancel_left]
  rw [high_cell_effect, high_cell_mass, weightedEffectEIF, ateEIF_obsData_eq 2
    (by norm_num [armProb_true]) (by norm_num [armProb_false]),
    weightedResidual_eq, weightedResidual_eq, hr]
  simp only [obsData, armProb_true, armProb_false, respInd_arm_apply]
  by_cases hw : ω 0 = true <;> by_cases ha : ω 1 = true <;>
    norm_num [Set.indicator_apply, twoPointRegression, hw, ha] <;>
    ring

/-- Give the cell with the larger conditional effect twice the weight of the other cell. -/
def doubleHighTilt (w : Bool) : ℝ := if w then 2 else 1

/-- With the fixed two to one tilt the target is four thirds, and the efficiency bound is
five hundred forty four over eighty one. -/
theorem two_point_tilted_bound :
    tiltedAte μ W twoPointOutcome doubleHighTilt = 4 / 3 ∧
    IsLUB (weightedEffectSubmodelBounds μ A twoPointOutcome W doubleHighTilt) (544 / 81) := by
  have hmean : (∫ ω, doubleHighTilt (W ω) ∂μ) = 3 / 2 := by
    rw [integral_twoPoint_coord_eq 0]
    norm_num [doubleHighTilt]
  have htarget : tiltedAte μ W twoPointOutcome doubleHighTilt = 4 / 3 := by
    simp only [tiltedAte, individual_twoPoint, hmean]
    rw [integral_twoPoint_coord_eq 0 (fun w => doubleHighTilt w * (if w then 2 else 0))]
    norm_num [doubleHighTilt]
  have h := isLUB_submodelBounds_weightedEffect (measurable_coord 0) (measurable_coord 1)
    measurable_twoPointOutcome (fun _ => MemLp.of_discrete) twoPoint_isPropensityScore
    twoPoint_isOutcomeRegression sqRegression_twoPoint meanIgnorable_twoPoint
    twoPoint_strictOverlapAE (h := doubleHighTilt) Measurable.of_discrete
    (C := 2) (by intro w; cases w <;> norm_num [doubleHighTilt]) (by rw [hmean]; norm_num)
  have hval : weightedEffectEfficiencyVariance μ W twoPointOutcome e (fun _ _ => 1)
      doubleHighTilt = 544 / 81 := by
    rw [weightedEffectEfficiencyVariance, htarget, hmean]
    have heq := integral_congr_ae (cate_twoPoint.mono fun ω hw => congrArg (fun z : ℝ =>
      doubleHighTilt (W ω) ^ 2 * (1 / (1 / 4) + 1 / (1 - 1 / 4)) +
        doubleHighTilt (W ω) ^ 2 * (z - 4 / 3) ^ 2) hw)
    rw [heq, integral_twoPoint_coord_eq 0 (fun w =>
      doubleHighTilt w ^ 2 * (1 / (1 / 4) + 1 / (1 - 1 / 4)) +
        doubleHighTilt w ^ 2 * ((if w then 2 else 0) - 4 / 3) ^ 2)]
    norm_num [doubleHighTilt]
  exact ⟨htarget, hval ▸ h⟩

end CausalInference.Efficiency.WeightedBoundExample
