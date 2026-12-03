/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.DisconnectedReferencePredictionVariance

/-!
# The predictive variance of reference prediction: a Gaussian instance

Two connected studies and one disconnected study; every baseline and every sampling error is an
independent standard normal variable shifted to the baseline mean `0`, so `τ² = 1`, `s_i = 1` and
`v = 1`.

## Main results

* `refPredExample_model`: the components form an `IsRefPredModel` with all variances `1`.
* `refPredExample_variances`: `Var R̄ = 1`, `Var(μ_new - R̄) = 2`, `Var d̂ = 3`, and the matched
  estimate has variance `4`; the mean baseline plug in misses `1` and the matched plug in `2`.
* `refPredExample_laws`: the prediction error has the law `N(0, 2)` and the estimate the law
  `N(d, 3)`.
* `refPredExample_contrast`: the predicted baseline cancels from a contrast within the
  disconnected trial.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Independent standard normal components indexed by `Option (Fin 2) × Bool`. -/
noncomputable abbrev refPredExampleLaw : Measure (Option (Fin 2) × Bool → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- The components are the coordinates. -/
def refPredExampleZ (a : Option (Fin 2) × Bool) (ω : Option (Fin 2) × Bool → ℝ) : ℝ := ω a

lemma refPredExample_hasLaw (a : Option (Fin 2) × Bool) :
    HasLaw (refPredExampleZ a) (gaussianReal 0 1) refPredExampleLaw :=
  ⟨(measurable_pi_apply a).aemeasurable, (measurePreserving_eval _ a).map_eq⟩

lemma refPredExample_gaussian (a : Option (Fin 2) × Bool) :
    HasGaussianLaw (refPredExampleZ a) refPredExampleLaw :=
  ⟨(refPredExample_hasLaw a).aemeasurable, by rw [(refPredExample_hasLaw a).map_eq]; infer_instance⟩

lemma refPredExample_indep : iIndepFun refPredExampleZ refPredExampleLaw :=
  iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id

lemma refPredExample_integral (a : Option (Fin 2) × Bool) :
    ∫ ω, refPredExampleZ a ω ∂refPredExampleLaw = 0 := by
  rw [(refPredExample_hasLaw a).integral_eq, integral_id_gaussianReal]

theorem refPredExample_model :
    IsRefPredModel refPredExampleLaw refPredExampleZ (fun _ => 1) 1 where
  memLp a := (refPredExample_gaussian a).memLp_two
  cov_eq a b := by
    split_ifs with hab
    · subst hab
      rw [covariance_self (refPredExample_hasLaw a).aemeasurable,
        (refPredExample_hasLaw a).variance_eq, variance_id_gaussianReal]
      rfl
    · exact (refPredExample_indep.indepFun hab).covariance_eq_zero
        (refPredExample_gaussian a).memLp_two (refPredExample_gaussian b).memLp_two
  baseline _ := rfl

theorem refPredExample_variances (d : ℝ) :
    Var[fun ω => (∑ i, refArm refPredExampleZ i ω) / Fintype.card (Fin 2); refPredExampleLaw] =
        1 ∧
      Var[fun ω => refPredExampleZ (none, false) ω -
        (∑ i, refArm refPredExampleZ i ω) / Fintype.card (Fin 2); refPredExampleLaw] = 2 ∧
      Var[fun ω => refPredMeanEstimate (newArm d refPredExampleZ ω)
        (fun i => refArm refPredExampleZ i ω); refPredExampleLaw] = 3 ∧
      Var[fun ω => newArm d refPredExampleZ ω - refArm refPredExampleZ 0 ω;
        refPredExampleLaw] = 4 ∧
      Var[fun ω => refPredMeanEstimate (newArm d refPredExampleZ ω)
          (fun i => refArm refPredExampleZ i ω); refPredExampleLaw] -
        (1 + Var[fun ω => (∑ i, refArm refPredExampleZ i ω) / Fintype.card (Fin 2);
          refPredExampleLaw]) = 1 ∧
      Var[fun ω => newArm d refPredExampleZ ω - refArm refPredExampleZ 0 ω;
        refPredExampleLaw] - (1 + 1) = 2 := by
  have h := refPredExample_model
  refine ⟨?_, ?_, ?_, ?_, h.variance_refPredMeanEstimate_sub_plugIn d,
    (h.variance_matchedEstimate_sub_plugIn d 0).trans (by norm_num)⟩
  · rw [h.variance_refArmMean]; norm_num
  · rw [h.variance_refPredictionError]; norm_num
  · rw [h.variance_refPredMeanEstimate_components]; norm_num
  · rw [h.variance_matchedEstimate]; norm_num

theorem refPredExample_laws (d : ℝ) :
    refPredExampleLaw.map (fun ω => refPredExampleZ (none, false) ω -
        (∑ i, refArm refPredExampleZ i ω) / Fintype.card (Fin 2)) = gaussianReal 0 2 ∧
      refPredExampleLaw.map (fun ω => refPredMeanEstimate (newArm d refPredExampleZ ω)
        (fun i => refArm refPredExampleZ i ω)) = gaussianReal d 3 := by
  have h := refPredExample_model
  constructor
  · rw [h.map_refPredictionError refPredExample_gaussian refPredExample_indep
      (fun _ => refPredExample_integral _) fun _ => refPredExample_integral _]
    congr 1
    ext
    norm_num
  · rw [h.map_refPredMeanEstimate refPredExample_gaussian refPredExample_indep
      (fun _ => refPredExample_integral _) (fun _ => refPredExample_integral _) d]
    congr 1
    ext
    norm_num

theorem refPredExample_contrast (Y Y' : ℝ) (R : Fin 2 → ℝ) :
    refPredMeanEstimate Y R - refPredMeanEstimate Y' R = Y - Y' :=
  refPredMeanEstimate_sub Y Y' R

/-- **Reference prediction against matching with numbers**: with `τ² = s = 1` and two connected
studies, `3 < 4`. -/
theorem refPredExample_lt_matched (d : ℝ) :
    Var[fun ω => refPredMeanEstimate (newArm d refPredExampleZ ω)
        (fun i => refArm refPredExampleZ i ω); refPredExampleLaw] <
      Var[fun ω => newArm d refPredExampleZ ω - refArm refPredExampleZ 0 ω;
        refPredExampleLaw] :=
  refPredExample_model.variance_refPredMeanEstimate_lt_matched (s := 1) (fun _ => rfl)
    (by norm_num) (by simp) d 0

theorem refPredExample_le_matched (d : ℝ) :
    Var[fun ω => refPredMeanEstimate (newArm d refPredExampleZ ω)
        (fun i => refArm refPredExampleZ i ω); refPredExampleLaw] ≤
      Var[fun ω => newArm d refPredExampleZ ω - refArm refPredExampleZ 0 ω;
        refPredExampleLaw] :=
  refPredExample_model.variance_refPredMeanEstimate_le_matched (s := 1) (fun _ => rfl)
    (by norm_num) d 0

end NetworkMetaAnalysis

end CausalInference
