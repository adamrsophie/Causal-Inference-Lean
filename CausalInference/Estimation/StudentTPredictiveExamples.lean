/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.StudentTPredictiveMoments

/-!
# Gaussian reference prediction examples

## Main definitions

* `studentTReferenceFourData`: the observations 1, 2, 3 and 6.

## Main results

* `student_t_reference_four_stats`: mean 3 and scatter 14.
* `student_t_reference_four_evidence`: the corresponding marginal likelihood.
* `student_t_reference_four_laws`: the predictive Student t and marginal mean laws.
* `student_t_reference_four_variances`: variance `35 / 2` and variance ratio 3.

## References

* A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin (2013),
  *Bayesian Data Analysis*, third edition, CRC Press, Section 3.2.
-/

@[expose] public section

namespace CausalInference.Estimation

open MeasureTheory MetaAnalysis ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

/-- Four observations with nonzero scatter. -/
def studentTReferenceFourData : Fin 4 → ℝ :=
  Fin.cons 1 (Fin.cons 2 (Fin.cons 3 (Fin.cons 6 Fin.elim0)))

/-- The sample mean is 3 and the sum of squared deviations is 14. -/
theorem student_t_reference_four_stats :
    regMean studentTReferenceFourData = 3 ∧ regSxx studentTReferenceFourData = 14 := by
  have hm : regMean studentTReferenceFourData = 3 := by
    norm_num [regMean, studentTReferenceFourData, Fin.sum_univ_succ]
  refine ⟨hm, ?_⟩
  simp only [regSxx, hm]
  norm_num [studentTReferenceFourData, Fin.sum_univ_succ]

private theorem student_t_reference_four_pos : 0 < regSxx studentTReferenceFourData := by
  rw [student_t_reference_four_stats.2]
  norm_num

private theorem student_t_reference_sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The marginal likelihood for observations 1, 2, 3 and 6. -/
theorem student_t_reference_four_evidence :
    ∫⁻ p, normalReferenceLikelihood studentTReferenceFourData p ∂normalReferencePrior =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.Gamma (3 / 2) /
        (2 * (7 : ℝ) ^ (3 / 2 : ℝ))) := by
  have h := normal_reference_evidence (by decide : 2 ≤ 4) student_t_reference_four_pos
  norm_num [student_t_reference_four_stats.2, student_t_reference_sqrt_four] at h ⊢
  exact h

example :
    ∫⁻ p, normalReferenceLikelihood (fun _ : Fin 1 => 7) p ∂normalReferencePrior = ∞ :=
  normal_reference_evidence_one _

example :
    ∫⁻ p, normalReferenceLikelihood (fun _ : Fin 3 => 7) p ∂normalReferencePrior = ∞ :=
  normal_reference_evidence_eq_top_of_zero_ss (by decide : 1 ≤ 3)
    (by norm_num [regSxx, regMean, Fin.sum_univ_succ])

example :
    (0 < ∫⁻ p, normalReferenceLikelihood studentTReferenceFourData p ∂normalReferencePrior) ∧
      (∫⁻ p, normalReferenceLikelihood studentTReferenceFourData p ∂normalReferencePrior) < ∞ :=
  (normal_reference_evidence_proper_iff _).2 ⟨by decide, student_t_reference_four_pos⟩

example :
    (∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (-2 : ℝ) * Real.exp (-1 / q))) = 1 := by
  have h := normal_reference_variance_integral (a := 1) (b := 1) one_pos one_pos
  norm_num [Real.Gamma_one] at h ⊢
  exact h

example :
    normalReferenceLikelihood studentTReferenceFourData (3, 2) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(3 / 2 : ℝ)) / 2 *
        ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * Real.exp (-(7 / 2)))) *
      ENNReal.ofReal (gaussianPDFReal 3 (1 / 2 : ℝ).toNNReal 3) := by
  have h := normal_reference_likelihood_factor (by decide : 1 ≤ 4)
    studentTReferenceFourData 3 (show (0 : ℝ) < 2 by norm_num)
  norm_num [student_t_reference_four_stats.1, student_t_reference_four_stats.2,
    student_t_reference_sqrt_four] at h ⊢
  exact h

example : IsProbabilityMeasure (normalReferencePosterior studentTReferenceFourData) :=
  isProbabilityMeasure_normalReferencePosterior (by decide : 2 ≤ 4) student_t_reference_four_pos

example :
    normalReferencePosterior studentTReferenceFourData =
      ((inverseGammaVarianceLaw (3 / 2) 7) ⊗ₘ normalReferenceMeanKernel 4 3).map Prod.swap := by
  have h := normal_reference_posterior_eq_compProd (by decide : 2 ≤ 4)
    student_t_reference_four_pos
  norm_num [student_t_reference_four_stats.1, student_t_reference_four_stats.2] at h ⊢
  exact h

example : (normalReferencePosterior studentTReferenceFourData).snd =
    inverseGammaVarianceLaw (3 / 2) 7 := by
  have h := normal_reference_posterior_snd (by decide : 2 ≤ 4) student_t_reference_four_pos
  norm_num [student_t_reference_four_stats.2] at h ⊢
  exact h

example : (inverseGammaVarianceLaw 3 2).map (fun q => 2 * q) = inverseGammaVarianceLaw 3 4 := by
  have h := inverse_gamma_variance_map_mul 3 (b := 2) (k := 2) (by norm_num) (by norm_num)
  norm_num at h
  exact h

example :
    posteriorPredictive (normalReferencePosterior studentTReferenceFourData)
      normalReferenceNewObservationKernel =
      posteriorPredictive ((inverseGammaVarianceLaw (3 / 2) 7).map (fun q => (5 / 4) * q))
        (studentTNormalVarianceKernel 3) := by
  have h := normal_reference_predictive_eq_variance_mixture (by decide : 2 ≤ 4)
    student_t_reference_four_pos
  norm_num [student_t_reference_four_stats.1, student_t_reference_four_stats.2] at h ⊢
  exact h

/-- The Student t laws for the new observation and for the unknown mean. -/
theorem student_t_reference_four_laws :
    posteriorPredictive (normalReferencePosterior studentTReferenceFourData)
        normalReferenceNewObservationKernel =
      studentTLocationScaleLaw 3 3 (√(14 / 3) * √(5 / 4)) ∧
    (normalReferencePosterior studentTReferenceFourData).fst =
      studentTLocationScaleLaw 3 3 (√(7 / 6)) := by
  constructor
  · have h := normal_reference_predictive_student_t (by decide : 2 ≤ 4)
      student_t_reference_four_pos
    norm_num [student_t_reference_four_stats.1, student_t_reference_four_stats.2] at h ⊢
    exact h
  · have h := normal_reference_posterior_fst_student_t (by decide : 2 ≤ 4)
      student_t_reference_four_pos
    norm_num [student_t_reference_four_stats.1, student_t_reference_four_stats.2] at h ⊢
    exact h

example : (∫⁻ q, ENNReal.ofReal q ∂inverseGammaVarianceLaw 2 3) = 3 := by
  have h := lintegral_rpow_inverseGammaVarianceLaw (a := 2) (b := 3) (r := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hG : Real.Gamma 2 = 1 := by simp
  norm_num [Real.Gamma_one, hG] at h
  exact h

example : Var[id; studentTLocationScaleLaw 4 3 2] = 8 := by
  have h := variance_studentTLocationScaleLaw (ν := 4) (σ := 2) (by norm_num) (by norm_num) 3
  norm_num at h
  exact h

example : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂studentTLocationScaleLaw 2 3 1 = ∞ :=
  lintegral_sq_studentTLocationScaleLaw_eq_top (by norm_num) le_rfl one_pos 3

/-- Four observations give predictive variance `35 / 2`, three times the Gaussian plug in
predictive variance. -/
theorem student_t_reference_four_variances :
    let V := Var[id; posteriorPredictive (normalReferencePosterior studentTReferenceFourData)
      normalReferenceNewObservationKernel]
    let G := Var[id; normalReferencePlugInGaussian studentTReferenceFourData]
    V = 35 / 2 ∧ G < V ∧ V / G = 3 := by
  have h₁ := variance_normal_reference_predictive (by decide : 4 ≤ 4)
    student_t_reference_four_pos
  have h₂ := normal_reference_predictive_variance_comparison (by decide : 4 ≤ 4)
    student_t_reference_four_pos
  norm_num [student_t_reference_four_stats.2] at h₁
  norm_num at h₂
  exact ⟨h₁, h₂⟩

/-- An increasing sample with two opposite unit observations and all other observations zero. -/
private def studentTReferenceRatioData (n : ℕ) : Fin (n + 4) → ℝ :=
  Fin.cons 1 (Fin.cons (-1) (fun _ => 0))

example :
    Tendsto (fun n =>
      Var[id; posteriorPredictive (normalReferencePosterior (studentTReferenceRatioData n))
        normalReferenceNewObservationKernel] /
          Var[id; normalReferencePlugInGaussian (studentTReferenceRatioData n)]) atTop (𝓝 1) := by
  apply tendsto_normal_reference_predictive_variance_ratio
  intro n
  have hm : regMean (studentTReferenceRatioData n) = 0 := by
    simp [regMean, studentTReferenceRatioData, Fin.sum_univ_succ]
  simp only [regSxx, hm]
  norm_num [studentTReferenceRatioData, Fin.sum_univ_succ]

end CausalInference.Estimation
