/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.UnanchoredOutcomeModelBridge
public import CausalInference.NetworkMetaRegression.UnanchoredMarginalEffectLinkExamples

/-!
# Numerical unanchored outcome model comparisons

## Main results

* `omitted_identity_marginal_six`: bias `6` on the identity scale.
* `omitted_log_marginal_one`: bias `1` on the log scale with point masses.
* `omitted_log_gaussian_marginal_two`: bias `2` on the log scale with Gaussian factors.
* `omitted_logit_gaussian_marginal_positive`: positive log odds bias with a unit variance.
* `calibrated_marginal_exp_log_two`: the full model recovers the log ratio `log 2`.

## References

* D. M. Phillippo, A. E. Ades, S. Dias, S. Palmer, K. R. Abrams and N. J. Welton, *Methods for
  population-adjusted indirect comparisons in health technology appraisal*, Medical Decision
  Making 38 (2018), 200 to 211.
-/

@[expose] public section

namespace CausalInference.PopulationAdjustment

open MeasureTheory ProbabilityTheory EffectMeasure IndirectComparison NetworkMetaRegression Real

/-- With coefficient `3` and mean shift `2`, the identity-scale bias is `6` and the full
marginal contrast is `2`. -/
theorem omitted_identity_marginal_six :
    let ν := Measure.dirac (1 : ℝ)
    let lB := Measure.dirac (2 : ℝ)
    linkMarginal id ν (fun _ => 1) (fun x => ∫ u, 2 + x + 3 * u ∂lB) = 2 + 6 := by
  intro ν lB
  let lA := Measure.dirac (0 : ℝ)
  have h := linkMarginal_omitted_identity (ν := ν) (lA := lA) (lB := lB) 2 1 3
    (integrable_const 1) (integrable_dirac (by simp)) (integrable_dirac (by simp))
    (integrable_dirac (by simp))
  rw [show (fun x : ℝ => ∫ u, 2 + x + 3 * u ∂lB) =
    (fun x : ℝ => ∫ u, 2 + 1 * x + 3 * u ∂lB) by simp]
  rw [h, show ν.prod lA = Measure.dirac ((1 : ℝ), (0 : ℝ)) from Measure.dirac_prod_dirac]
  norm_num [linkMarginal, lB, lA]

/-- With coefficient `1` and point masses at `0` and `1`, the log-scale bias is `1`.
The full marginal log ratio is `log 2`. -/
theorem omitted_log_marginal_one :
    let ν := Measure.dirac (1 : ℝ)
    let lB := Measure.dirac (1 : ℝ)
    linkMarginal log ν (fun _ => 1) (fun x => ∫ u, exp (log 2 + 0 * x + 1 * u) ∂lB) =
      log 2 + 1 := by
  intro ν lB
  let lA := Measure.dirac (0 : ℝ)
  rw [linkMarginal_omitted_log (lA := lA) (log 2) 0 1 (integrable_const 1)
    (by simp) (integrable_dirac (by simp)) (integrable_dirac (by simp))
    (integrable_dirac (by simp)),
    show ν.prod lA = Measure.dirac ((1 : ℝ), (0 : ℝ)) from Measure.dirac_prod_dirac]
  norm_num [linkMarginal, lA, lB, ν]

/-- A shift of `1` in the mean and `2` in the variance gives log-scale bias `2` at unit
coefficient. The full target contrast is zero. -/
theorem omitted_log_gaussian_marginal_two :
    linkMarginal log (Measure.dirac (0 : ℝ)) (fun _ => 1)
      (fun x => ∫ u, exp (0 + 0 * x + 1 * u) ∂gaussianReal 1 2) = 2 := by
  rw [linkMarginal_omitted_log_gaussian 0 0 1 (integrable_const 1) (by simp)
    (integrable_dirac (by simp)) 0 1 0 2, gaussianReal_zero_var, Measure.dirac_prod_dirac]
  norm_num [linkMarginal]

/-- The logit-scale bias is positive for a unit variance, coefficient `2`, and mean shift `1`. -/
theorem omitted_logit_gaussian_marginal_positive :
    let ν := Measure.dirac (1 : ℝ)
    0 < linkMarginal logit ν (fun _ => 1 / 2)
      (fun x => ∫ u, sigmoid (0 + 1 * x + 2 * u) ∂gaussianReal 1 1) -
      linkMarginal logit (ν.prod (gaussianReal 0 1)) (fun _ => 1 / 2)
        (fun z => sigmoid (0 + 1 * z.1 + 2 * z.2)) := by
  intro ν
  have h := linkMarginal_omitted_logit_gaussian_sign (ν := ν) 0 1 2 0 1 1
    (ma := fun _ => 1 / 2) (integrable_const _) (by
      simp only [integral_const, probReal_univ, one_smul, Set.mem_Ioo]
      norm_num)
  exact h.1.mpr (by norm_num)

/-- Calibration with the standard normal prognostic covariate recovers the target log ratio
`log 2` for the two surfaces `exp x` and `2 exp x`. -/
theorem calibrated_marginal_exp_log_two :
    let M : MultilevelModel Bool Bool 1 :=
      ⟨fun j => if j then 0 else log 2, fun _ => 1, 0, 0⟩
    let S := selfUnanchoredSetting (normalPopulation fun k => M.surface exp (M.μ k) k) true false
    log (shiftMean S.target.covLaw exp (fun x => x ⬝ᵥ M.cellSlope true)
        (calibratedShift stdNormalCovLaw exp (M.cellSlope true)
          (M.armMean exp (M.μ false) stdNormalCovLaw false))) -
      log (shiftMean S.target.covLaw exp (fun x => x ⬝ᵥ M.cellSlope true)
        (M.cellIntercept true true)) = log 2 := by
  intro M S
  have : IsProbabilityMeasure S.sourceA.μ :=
    (inferInstance : IsProbabilityMeasure (normalPopulation _).μ)
  have : IsProbabilityMeasure S.sourceB.μ :=
    (inferInstance : IsProbabilityMeasure (normalPopulation _).μ)
  have : IsProbabilityMeasure S.target.μ :=
    (inferInstance : IsProbabilityMeasure (normalPopulation _).μ)
  have h := tendstoInMeasure_marginalEffect_linkScale_exp_instance (0 : Measure ℝ)
  have hM : M ∈ MultilevelModel.unanchoredClass exp stdNormalCovLaw true false := by
    refine ⟨?_, fun c => ?_⟩
    · rw [MultilevelModel.sharedEffectModifiers_iff]
      intro _ _ _ _
      rfl
    · simpa only [exp_add] using
        (integrable_exp_dotProduct_stdNormalCovLaw (M.cellSlope false)).const_mul (exp c)
  exact (calibrated_unanchored_eq_marginalEffect (S := S) (jA := true) (jB := false)
    log exp_strictMono hM h.1).trans h.2.1

end CausalInference.PopulationAdjustment
