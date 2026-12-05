/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.BaselineBridgeRandomSingleArm

/-!
# Two Gaussian studies with and without baseline feedback

## Main definitions

* `baselineBridgeTwoStudyDesign`: two reference cells and one disconnected cell.
* `baselineBridgeTwoStudyPrior` and `baselineBridgeTwoStudyPredictivePrior`: the
  exchangeable and separate Gaussian prior covariance matrices.

## Main results

* `baseline_bridge_two_study_posteriors`: exact joint posterior laws under both priors.
* `baseline_bridge_two_study_mean_changes`: exchangeable fitting changes the connected baseline
  mean and a cross-component contrast mean.
* `baseline_bridge_two_study_predictive_input`: the disconnected prior from baseline synthesis.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open Matrix MeasureTheory ProbabilityTheory MetaAnalysis NetworkMetaAnalysis
open scoped ENNReal Matrix

/-- Parameters are the connected baseline, a reference treatment effect, the disconnected
baseline, and the disconnected treatment effect, in that order. -/
def baselineBridgeTwoStudyDesign : Matrix (Fin 3) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 1, 1, 0, 0; 0, 0, 1, 1]

/-- The baselines share a population mean of variance one and have independent residual
variances one. Both effects have independent unit variance priors. -/
def baselineBridgeTwoStudyPrior : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, 0, 1, 0; 0, 1, 0, 0; 1, 0, 2, 0; 0, 0, 0, 1]

/-- The disconnected baseline instead receives its own predictive variance `13/8`.
The reference prior and both treatment effect priors keep their variances. -/
noncomputable def baselineBridgeTwoStudyPredictivePrior : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, 0, 0, 0; 0, 1, 0, 0; 0, 0, 13 / 8, 0; 0, 0, 0, 1]

private noncomputable def baselineBridgeTwoStudyCov : Matrix (Fin 4) (Fin 4) ℝ :=
  !![14 / 29, -7 / 29, 4 / 29, -2 / 29; -7 / 29, 18 / 29, -2 / 29, 1 / 29;
      4 / 29, -2 / 29, 26 / 29, -13 / 29; -2 / 29, 1 / 29, -13 / 29, 21 / 29]

private noncomputable def baselineBridgeTwoStudySeparatedCov : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, -1 / 4, 0, 0; -1 / 4, 5 / 8, 0, 0;
      0, 0, 26 / 29, -13 / 29; 0, 0, -13 / 29, 21 / 29]

private theorem baseline_bridge_two_study_prior_inverses :
    baselineBridgeTwoStudyPrior⁻¹ =
      !![2 / 3, 0, -1 / 3, 0; 0, 1, 0, 0; -1 / 3, 0, 2 / 3, 0; 0, 0, 0, 1] ∧
    baselineBridgeTwoStudyPredictivePrior⁻¹ =
      !![1 / 2, 0, 0, 0; 0, 1, 0, 0; 0, 0, 8 / 13, 0; 0, 0, 0, 1] := by
  constructor <;> apply inv_eq_right_inv <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [baselineBridgeTwoStudyPrior, baselineBridgeTwoStudyPredictivePrior, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply]

private theorem baseline_bridge_two_study_covariances :
    (designPrecision baselineBridgeTwoStudyDesign 1 baselineBridgeTwoStudyPrior)⁻¹ =
      baselineBridgeTwoStudyCov ∧
    (designPrecision baselineBridgeTwoStudyDesign 1 baselineBridgeTwoStudyPredictivePrior)⁻¹ =
      baselineBridgeTwoStudySeparatedCov := by
  obtain ⟨hS, hT⟩ := baseline_bridge_two_study_prior_inverses
  constructor
  · rw [designPrecision, hS, inv_one, Matrix.mul_one]
    apply inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [baselineBridgeTwoStudyDesign, baselineBridgeTwoStudyCov, Matrix.mul_apply,
        Fin.sum_univ_succ, Matrix.one_apply]
  · rw [designPrecision, hT, inv_one, Matrix.mul_one]
    apply inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [baselineBridgeTwoStudyDesign, baselineBridgeTwoStudySeparatedCov, Matrix.mul_apply,
        Fin.sum_univ_succ, Matrix.one_apply]

private theorem baseline_bridge_two_study_means (c : ℝ) :
    penalizedEstimate baselineBridgeTwoStudyDesign 1 baselineBridgeTwoStudyPrior⁻¹ 0 ![0, 0, c] =
      ![2 * c / 29, -c / 29, 13 * c / 29, 8 * c / 29] ∧
    penalizedEstimate baselineBridgeTwoStudyDesign 1 baselineBridgeTwoStudyPredictivePrior⁻¹
      0 ![0, 0, c] = ![0, 0, 13 * c / 29, 8 * c / 29] := by
  obtain ⟨hS, hT⟩ := baseline_bridge_two_study_covariances
  change (designPrecision baselineBridgeTwoStudyDesign 1 baselineBridgeTwoStudyPrior)⁻¹ *ᵥ _ =
      _ ∧ (designPrecision baselineBridgeTwoStudyDesign 1 baselineBridgeTwoStudyPredictivePrior)⁻¹
      *ᵥ _ = _
  rw [hS, hT]
  simp only [inv_one, one_mulVec, mulVec_zero, add_zero]
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [baselineBridgeTwoStudyDesign, baselineBridgeTwoStudyCov,
      baselineBridgeTwoStudySeparatedCov, mulVec, dotProduct, Fin.sum_univ_succ, vecHead,
      vecTail, Function.swap] <;> ring

/-- With independent unit sampling noise and zero reference cell estimates, both Gaussian
posterior laws are explicit for every disconnected cell estimate `c`. -/
theorem baseline_bridge_two_study_posteriors (c : ℝ) :
    posteriorKernel baselineBridgeTwoStudyDesign 1 baselineBridgeTwoStudyPrior 0 ![0, 0, c] =
      (multivariateGaussian (WithLp.toLp 2 ![2 * c / 29, -c / 29, 13 * c / 29, 8 * c / 29])
        !![14 / 29, -7 / 29, 4 / 29, -2 / 29; -7 / 29, 18 / 29, -2 / 29, 1 / 29;
            4 / 29, -2 / 29, 26 / 29, -13 / 29; -2 / 29, 1 / 29, -13 / 29, 21 / 29]).map
        WithLp.ofLp ∧
    posteriorKernel baselineBridgeTwoStudyDesign 1 baselineBridgeTwoStudyPredictivePrior
      0 ![0, 0, c] =
      (multivariateGaussian (WithLp.toLp 2 ![0, 0, 13 * c / 29, 8 * c / 29])
        !![1 / 2, -1 / 4, 0, 0; -1 / 4, 5 / 8, 0, 0;
            0, 0, 26 / 29, -13 / 29; 0, 0, -13 / 29, 21 / 29]).map WithLp.ofLp := by
  obtain ⟨hmS, hmT⟩ := baseline_bridge_two_study_means c
  obtain ⟨hCS, hCT⟩ := baseline_bridge_two_study_covariances
  constructor
  · rw [posteriorKernel_eq_multivariateGaussian, hmS, hCS]
    rfl
  · rw [posteriorKernel_eq_multivariateGaussian, hmT, hCT]
    rfl

private theorem baseline_bridge_two_study_integral_linear (m : Fin 4 → ℝ)
    (S : Matrix (Fin 4) (Fin 4) ℝ) (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) :
    (∫ x : Fin 4 → ℝ, L (WithLp.toLp 2 x)
      ∂(multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp) = L (WithLp.toLp 2 m) := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  change (∫ x, L x ∂multivariateGaussian (WithLp.toLp 2 m) S) = _
  rw [L.integral_comp_comm IsGaussian.integrable_fun_id, integral_id_multivariateGaussian]

/-- At disconnected estimate 1 the two fits differ in the connected baseline mean and in
the mean of the disconnected treatment effect minus the other reference treatment effect. -/
theorem baseline_bridge_two_study_mean_changes :
    let P := posteriorKernel baselineBridgeTwoStudyDesign 1 baselineBridgeTwoStudyPrior 0 ![0, 0, 1]
    let Q := posteriorKernel baselineBridgeTwoStudyDesign 1 baselineBridgeTwoStudyPredictivePrior
      0 ![0, 0, 1]
    (∫ x, x 0 ∂P) = 2 / 29 ∧ (∫ x, x 0 ∂Q) = 0 ∧
      (∫ x, x 3 - x 1 ∂P) = 9 / 29 ∧ (∫ x, x 3 - x 1 ∂Q) = 8 / 29 ∧
      (∫ x, x 0 ∂P) ≠ (∫ x, x 0 ∂Q) ∧ (∫ x, x 3 - x 1 ∂P) ≠ (∫ x, x 3 - x 1 ∂Q) := by
  dsimp only
  obtain ⟨hp, hq⟩ := baseline_bridge_two_study_posteriors 1
  rw [hp, hq]
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    EuclideanSpace.proj 3 - EuclideanSpace.proj 1
  have hL (x : Fin 4 → ℝ) : x 3 - x 1 = L (WithLp.toLp 2 x) := rfl
  have h0 (x : Fin 4 → ℝ) : x 0 = EuclideanSpace.proj 0 (WithLp.toLp 2 x) := rfl
  simp_rw [h0, hL, baseline_bridge_two_study_integral_linear]
  norm_num [L]

/-- For a reference baseline estimate of zero with variance `2/3`, a unit heterogeneity
variance and a unit Gaussian mean prior variance give predictive variance `13/8`. -/
theorem baseline_bridge_two_study_predictive_input :
    posteriorPredictive
      (normalizedPosterior (gaussianReal 0 1)
        (fun m => ENNReal.ofReal (commonEffectLikelihood (fun _ : Fin 1 => 2 / 3 + 1) m ![0])))
      (baselineBridgeGaussianKernel 1) = gaussianReal 0 (13 / 8 : ℝ).toNNReal := by
  have h := baseline_bridge_predictive (V := 1) one_pos (t := 1) zero_le_one
    (s := fun _ : Fin 1 => 2 / 3) (fun _ => by norm_num) ![0]
  dsimp only at h
  rw [show (1 : ℝ).toNNReal = 1 by norm_num] at h
  rw [h]
  norm_num [posteriorMean, posteriorVariance, posteriorPrecision, ivwEstimate, ivWeight,
    PopulationAdjustment.weightedMean]

end CausalInference.NetworkMetaRegression
