/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.UnanchoredArmBasedUnrestricted

/-!
# Identification examples for single arm evidence

## Main definitions

* `armBasedBinaryPair`, `armBasedBinaryPairModel`, `armBasedDeterministicOutcome`.

## Main results

* `armBased_binary_pair_identification`, `armBased_binary_pair_no_sharing`,
  `armBased_binary_pair_pooled`.

## References

* C. O. Chandler and K. J. Ishak (2026), *Anchors away: navigating single-arm indirect
  comparisons with multilevel unanchored meta-regression*, arXiv:2606.20341.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory NetworkMetaAnalysis

/-- Individual data on `true` with covariate prevalence one half, and one mean on `false`
with prevalence one quarter. -/
noncomputable def armBasedBinaryPair : ArmBasedDesign Bool Bool 1 :=
  ⟨id, fun j => binaryLaw (if j then 1 / 2 else 1 / 4),
    fun j => if j then .individual else .aggregate⟩

/-- The study intercepts are one and two, respectively, and the common slope is one. -/
noncomputable def armBasedBinaryPairModel : ArmBasedModel Bool Bool 1 :=
  ⟨fun j => if j then 1 else 2, fun _ _ => 1⟩

/-- The outcome is deterministic at its conditional mean. -/
noncomputable def armBasedDeterministicOutcome : Kernel ℝ ℝ :=
  Kernel.deterministic id measurable_id

instance : IsMarkovKernel armBasedDeterministicOutcome := by
  unfold armBasedDeterministicOutcome
  infer_instance

/-- The deterministic outcome family is indexed by its mean. -/
theorem armBasedDeterministicOutcome_mean (θ : ℝ) :
    ∫ y, y ∂armBasedDeterministicOutcome θ = θ := by
  rw [armBasedDeterministicOutcome, Kernel.deterministic_apply, integral_dirac]
  rfl

private theorem pair_law_probability (j : Bool) :
    IsProbabilityMeasure (armBasedBinaryPair.law j) :=
  isProbabilityMeasure_binaryLaw (by cases j <;> norm_num [Set.mem_Icc])

private theorem pair_law_finite (j : Bool) : IsFiniteMeasure (armBasedBinaryPair.law j) := by
  let := pair_law_probability j
  infer_instance

private theorem pair_calibration_probability (j : Bool) :
    IsProbabilityMeasure (armBasedBinaryPair.calibrationLaw j) := by
  cases j <;> exact pair_law_probability _

/-- The shared slope identifies the binary example's contrast. The observed aggregate mean
is nine quarters, the calibrated intercept is two, and the standardized contrast is one. -/
theorem armBased_binary_pair_identification :
    PointIdentified (ArmBasedModel.sharedClass armBasedBinaryPair id Set.univ)
      (ArmBasedModel.data armBasedBinaryPair armBasedDeterministicOutcome measurable_id)
      (fun M => M.contrast armBasedBinaryPair id id false true (binaryLaw (1 / 2))) ∧
    armBasedBinaryPairModel.mean armBasedBinaryPair id false (armBasedBinaryPair.law false) =
      9 / 4 ∧
    calibratedShift (armBasedBinaryPair.law false) id (fun _ => 1) (9 / 4) = 2 ∧
    armBasedBinaryPairModel.contrast armBasedBinaryPair id id false true (binaryLaw (1 / 2)) =
      1 := by
  have hp := pair_calibration_probability
  have hM : armBasedBinaryPairModel ∈ ArmBasedModel.sharedClass armBasedBinaryPair id Set.univ :=
    ⟨fun _ _ _ _ => rfl, fun u _ _ _ => by cases u <;> exact integrable_binaryLaw _ _⟩
  let f := fun x : Fin 1 → ℝ => x ⬝ᵥ fun _ => (1 : ℝ)
  have hm : armBasedBinaryPairModel.mean armBasedBinaryPair id false
      (armBasedBinaryPair.law false) = 9 / 4 := by
    change shiftMean (binaryLaw (1 / 4)) id f 2 = _
    rw [shiftMean, integral_binaryLaw ⟨by norm_num, by norm_num⟩]
    norm_num [f, dotProduct]
  have hc := ArmBasedModel.intercept_eq_calibrated (M := armBasedBinaryPairModel)
    (D := armBasedBinaryPair) (j := false) (ginv := id) strictMono_id (hp false)
    (fun _ => integrable_binaryLaw _ _)
  change 2 = calibratedShift (armBasedBinaryPair.law false) id (fun _ => 1)
    (armBasedBinaryPairModel.mean armBasedBinaryPair id false (armBasedBinaryPair.law false)) at hc
  rw [hm] at hc
  refine ⟨ArmBasedModel.contrast_identified armBasedDeterministicOutcome_mean strictMono_id
    (a := true) rfl trivial affineRank_binaryLaw_half
    (fun j _ => pair_law_finite j)
    (fun j _ => by
      let := pair_law_probability j
      exact IsProbabilityMeasure.ne_zero _)
    (fun j _ => hp j) trivial trivial _ _, hm, hc.symm, ?_⟩
  classical
  rw [ArmBasedModel.contrast_eq_calibrated (a := true) strictMono_id hM trivial trivial trivial
    (fun j _ => hp j)]
  have hne : (ArmBasedReport.aggregate : ArmBasedReport 1) ≠ .individual := by
    intro e
    cases e
  simp only [show armBasedBinaryPair.report false = .aggregate from rfl,
    show armBasedBinaryPair.report true = .individual from rfl, ite_eq_right hne]
  change id (shiftMean (binaryLaw (1 / 2)) id f
      (calibratedShift (armBasedBinaryPair.law false) id (fun _ => 1)
        (armBasedBinaryPairModel.mean armBasedBinaryPair id false
          (armBasedBinaryPair.law false)))) -
    id (shiftMean (binaryLaw (1 / 2)) id f 1) = 1
  rw [hm, ← hc]
  simp only [id_eq, shiftMean]
  rw [integral_binaryLaw ⟨by norm_num, by norm_num⟩,
    integral_binaryLaw ⟨by norm_num, by norm_num⟩]
  norm_num [f, dotProduct]

/-- Without shared prognostic effects, slope two also fits the binary example's data and
changes the contrast in some target, but not in the aggregate study's population. -/
theorem armBased_binary_pair_no_sharing :
    (∃ (N : ArmBasedModel Bool Bool 1) (x : Fin 1 → ℝ), N.slope false = (fun _ => 2) ∧
      N.data armBasedBinaryPair armBasedDeterministicOutcome measurable_id =
        armBasedBinaryPairModel.data armBasedBinaryPair armBasedDeterministicOutcome
          measurable_id ∧
      N.contrast armBasedBinaryPair id id false true (Measure.dirac x) ≠
        armBasedBinaryPairModel.contrast armBasedBinaryPair id id false true (Measure.dirac x)) ∧
    PointIdentified Set.univ
      (ArmBasedModel.data armBasedBinaryPair armBasedDeterministicOutcome measurable_id)
      (fun M => M.contrast armBasedBinaryPair id id false true
        (armBasedBinaryPair.law false)) := by
  refine ⟨ArmBasedModel.exists_equal_data_different_contrast (k := false) rfl (by decide)
    strictMono_id continuous_id (fun j hj => ?_) (fun j _ => pair_law_probability j)
    (fun _ _ _ _ => integrable_binaryLaw _ _) (fun _ => rfl) (fun e => ?_), ?_⟩
  · change j = false at hj
    subst j
    rfl
  · have := congrFun e 0
    norm_num [armBasedBinaryPairModel] at this
  · exact ArmBasedModel.aggregate_population_contrast_identified
      armBasedDeterministicOutcome_mean strictMono_id rfl rfl
      (pair_law_finite true) affineRank_binaryLaw_half id

/-- With one study per treatment, weight one on the only pair gives an identified pooled
contrast equal to one. -/
theorem armBased_binary_pair_pooled :
    ∃ hw : ∑ q ∈ ArmBasedModel.studyPairs armBasedBinaryPair false true, (fun _ => (1 : ℝ)) q = 1,
    PointIdentified (ArmBasedModel.sharedClass armBasedBinaryPair id Set.univ)
      (ArmBasedModel.data armBasedBinaryPair armBasedDeterministicOutcome measurable_id)
      (fun M => M.pooledContrast armBasedBinaryPair id id false true
        (binaryLaw (1 / 2)) (fun _ => 1) hw) ∧
    armBasedBinaryPairModel.pooledContrast armBasedBinaryPair id id false true
      (binaryLaw (1 / 2)) (fun _ => 1) hw = 1 := by
  classical
  have hpairs : ArmBasedModel.studyPairs armBasedBinaryPair false true = {(false, true)} := by
    ext ⟨b, c⟩
    cases b <;> cases c <;> simp [ArmBasedModel.studyPairs, armBasedBinaryPair]
  have hw : ∑ q ∈ ArmBasedModel.studyPairs armBasedBinaryPair false true,
      (fun _ => (1 : ℝ)) q = 1 := by simp [hpairs]
  refine ⟨hw, ArmBasedModel.pooledContrast_identified armBasedDeterministicOutcome_mean
    strictMono_id (a := true) rfl trivial affineRank_binaryLaw_half (fun j _ => pair_law_finite j)
    (fun j _ => by
      let := pair_law_probability j
      exact IsProbabilityMeasure.ne_zero _)
    (fun j _ => pair_calibration_probability j) trivial trivial _ _ _ hw, ?_⟩
  simp only [ArmBasedModel.pooledContrast, hpairs, Finset.sum_singleton, one_mul,
    armBased_binary_pair_identification.2.2.2]

end CausalInference.NetworkMetaRegression
