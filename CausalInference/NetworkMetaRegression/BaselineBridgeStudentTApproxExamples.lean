/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.BaselineBridgeStudentTApprox
public import CausalInference.NetworkMetaRegression.BaselineBridgeStudentTExamples

/-!
# Examples of new baseline prediction

## Main results

* `baseline_prediction_dirac_posterior_example`: prediction at fixed mean and variance.
* `baseline_prediction_fixed_variance_example`: a conditional mean law with fixed variance.
* `baseline_reference_six_moment_match_example`: an exact match for six observed baselines.
* `baseline_reference_six_identical_posterior_zero`: six identical baselines do not give a
  proper reference posterior.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089, Section 2.2.1.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory MetaAnalysis Estimation
open scoped ENNReal NNReal ProbabilityTheory

/-- Fixing the posterior mean and variance at three and two gives these predictive moments. -/
theorem baseline_prediction_dirac_posterior_example :
    let P := posteriorPredictive (Measure.dirac ((3 : ℝ), (2 : ℝ)))
      normalReferenceNewObservationKernel
    (∫ x, x ∂P) = 3 ∧ Var[id; P] = 2 := by
  let Q := Measure.dirac ((3 : ℝ), (2 : ℝ))
  have : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have hq : ∀ᵐ p ∂Q, 0 < p.2 := by
    dsimp only [Q]
    rw [ae_dirac_eq]
    norm_num
  have hm : MemLp Prod.fst 2 Q :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_dirac (by simp))
  have hi : Integrable Prod.snd Q := integrable_dirac (by simp)
  have hv : Var[Prod.fst; Q] = 0 := by
    rw [variance_eq_integral measurable_fst.aemeasurable]
    simp [Q]
  obtain ⟨_, hm', hv'⟩ := baseline_predictive_posterior_moments Q hq hm hi
  rw [hv] at hv'
  simpa [Q] using And.intro hm' hv'

/-- At mixing variance two, center three and multiplier one, the predictive law is Gaussian
with variance four and has no finite Student t variance and kurtosis match. -/
theorem baseline_prediction_fixed_variance_example :
    let P := posteriorPredictive (baselineConditionalMeanPosterior (Measure.dirac 2) 3 1)
      normalReferenceNewObservationKernel
    P = gaussianReal 3 4 ∧
      ¬ (Integrable (fun x => (x - 3) ^ 4) P ∧
        ∃! p : ℝ × ℝ, 4 < p.1 ∧ 0 < p.2 ∧
          Var[id; studentTLocationScaleLaw p.1 3 p.2] = Var[id; P] ∧
          lawKurtosis (studentTLocationScaleLaw p.1 3 p.2) = lawKurtosis P) := by
  intro P
  let G := Measure.dirac (2 : ℝ)
  have : IsProbabilityMeasure G := by unfold G; infer_instance
  have hq : ∀ᵐ q ∂G, 0 < q := by
    dsimp only [G]
    rw [ae_dirac_iff (measurableSet_Ioi (a := (0 : ℝ)))]
    norm_num
  have h := baseline_predictive_conditional_mean_mixture (c := 3) G (k := 1) zero_le_one hq
  constructor
  · change posteriorPredictive (baselineConditionalMeanPosterior G 3 1)
      normalReferenceNewObservationKernel = _
    rw [h, show G = Measure.dirac 2 from rfl, Measure.map_dirac' (by fun_prop),
      posteriorPredictive, Measure.dirac_bind (Kernel.measurable _)]
    change gaussianReal 3 (((1 : ℝ) + 1) * 2).toNNReal = _
    norm_num
  · intro hfit
    have hG := ((baseline_predictive_moment_match_iff (c := 3) G (k := 1)
      zero_le_one hq).1 hfit).2
    apply hG
    refine ⟨2, ?_⟩
    dsimp only [G]
    exact (ae_dirac_iff (measurableSet_singleton (2 : ℝ))).2 rfl

/-- Six centered observations with scatter five give predictive variance `35 / 18`,
kurtosis nine and an exact Student t match. -/
theorem baseline_reference_six_moment_match_example :
    let P := (baselineBridgeStudentTProbability (by decide : 2 ≤ 0 + 6) (baselineStudentLimitData 0)
      (baseline_student_limit_scatter_pos 0) : Measure ℝ)
    Var[id; P] = 35 / 18 ∧ lawKurtosis P = 9 ∧
      P = studentTLocationScaleLaw 5 0 (√(7 / 6)) := by
  intro P
  have hp : P = studentTLocationScaleLaw 5 0 (√(7 / 6)) := by
    have h := baseline_bridge_student_t (by decide : 2 ≤ 0 + 6)
      (baseline_student_limit_scatter_pos 0)
    norm_num [(baseline_student_limit_stats 0).1, (baseline_student_limit_stats 0).2] at h
    simpa [Real.sqrt_div (by norm_num : 0 ≤ (7 : ℝ))] using h
  have hs : 0 < √(7 / 6 : ℝ) := by positivity
  have hV : Var[id; P] = 35 / 18 := by
    rw [hp, variance_studentTLocationScaleLaw (by norm_num) hs, Real.sq_sqrt (by positivity)]
    norm_num
  have hK : lawKurtosis P = 9 := by
    rw [hp, kurtosis_studentTLocationScaleLaw (by norm_num) hs]
    norm_num
  have hr := baseline_reference_moment_matched_student_t (by decide : 6 ≤ 0 + 6)
    (baseline_student_limit_scatter_pos 0)
  change 0 < Var[id; P] ∧ 3 < lawKurtosis P ∧
    P = studentTLocationScaleLaw (studentTMomentMatchDF (lawKurtosis P))
      (regMean (baselineStudentLimitData 0)) (studentTMomentMatchScale (Var[id; P]) (lawKurtosis P))
    at hr
  rw [hV, hK, (baseline_student_limit_stats 0).1] at hr
  refine ⟨hV, hK, ?_⟩
  norm_num [studentTMomentMatchScale, studentTMomentMatchDF] at hr
  simpa [Real.sqrt_div (by norm_num : 0 ≤ (7 : ℝ))] using hr

/-- Six identical observations give infinite reference evidence and a zero normalized measure. -/
theorem baseline_reference_six_identical_posterior_zero :
    normalReferencePosterior (fun _ : Fin 6 => 0) = 0 := by
  rw [normalReferencePosterior, normalizedPosterior,
    normal_reference_evidence_eq_top_of_zero_ss (by decide : 1 ≤ 6)
      (by simp [regSxx, regMean])]
  simp

end CausalInference.NetworkMetaRegression
