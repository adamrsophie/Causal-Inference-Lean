/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.UnanchoredArmBasedPartialPooling

/-!
# Gaussian baseline pooling examples

## Main results

* `armBased_single_gaussian_kernel_example`, `armBased_proper_prior_variance_example`.
* `armBased_diffuse_pooling_limits_example`, `armBased_single_diffuse_examples`,
  `armBased_diffuse_prior_example`, `armBased_single_study_distinguishes_variances`.

## References

* C. O. Chandler and K. J. Ishak (2026), *Anchors away: navigating single-arm indirect
  comparisons with multilevel unanchored meta-regression*, arXiv:2606.20341.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory MetaAnalysis PopulationAdjustment Filter Topology

/-- A sampling variance of one and heterogeneity variance of four give a marginal variance
of five for an intercept estimate. -/
theorem armBased_single_gaussian_kernel_example :
    let μ := Measure.pi (fun _ : Unit => gaussianReal 0 4)
    let ν := Measure.pi (fun _ : Unit => gaussianReal 0 1)
    HasLaw (fun ω : (Unit → ℝ) × (Unit → ℝ) => fun j => 3 + ω.1 j + ω.2 j)
      (Measure.pi fun _ : Unit => gaussianReal 3 5) (μ.prod ν) := by
  intro μ ν
  have h : IsGaussianRandomEffectsModel (μ.prod ν)
      (fun j ω => ω.1 j) (fun j ω => ω.2 j) 4 (fun _ : Unit => 1) := by
    refine ⟨?_, by norm_num, fun _ => by norm_num⟩
    simp [μ, ν]
  have e := armBased_gaussian_study_kernel h 3
  rw [commonEffectKernel_apply (fun _ => by norm_num)] at e
  norm_num at e
  exact e

/-- Proper unit variance priors with observations six and zero, sampling variances one,
and heterogeneity variance four give a posterior contrast with mean one and variance
five thirds. This variance is below twice the heterogeneity variance. -/
theorem armBased_proper_prior_variance_example :
    armBasedBaselineContrastPosterior 0 1 0 1 4
      (fun _ : Unit => 1) (fun _ => 6) (fun _ : Unit => 1) (fun _ => 0) =
      gaussianReal 1 ((5 / 3 : ℝ).toNNReal) ∧ (5 / 3 : ℝ) < 2 * 4 := by
  refine ⟨?_, by norm_num⟩
  rw [armBased_baseline_contrast_gaussian one_pos one_pos (by norm_num)
    (fun _ => one_pos) (fun _ => one_pos)]
  congr 1
  · norm_num [posteriorMean, posteriorPrecision, ivwEstimate, weightedMean, ivWeight]
  · rw [← Real.toNNReal_add
      (posteriorVariance_pos one_pos (fun _ : Unit => by norm_num)).le
      (posteriorVariance_pos one_pos (fun _ : Unit => by norm_num)).le]
    norm_num [posteriorVariance, posteriorPrecision, ivWeight]

/-- For study estimates zero and six with sampling variances one and two, against one
estimate of one with variance one, the diffuse contrast tends to one at zero
heterogeneity and two at infinite heterogeneity. -/
theorem armBased_diffuse_pooling_limits_example :
    let f := fun τ : ℝ =>
      armBasedDiffuseContrastMoments (τ ^ 2) (![1, 2] : Fin 2 → ℝ) (![0, 6] : Fin 2 → ℝ)
        (fun _ : Unit => 1) (fun _ => 1)
    Tendsto f (𝓝 0) (𝓝 (1, 5 / 3)) ∧ Tendsto (fun τ => (f τ).1) atTop (𝓝 2) := by
  intro f
  have hzero := armBased_diffuse_complete_pooling_limit
    (s := (![1, 2] : Fin 2 → ℝ)) (fun j => by fin_cases j <;> norm_num)
    (s' := fun _ : Unit => 1) (fun _ => one_pos) (![0, 6] : Fin 2 → ℝ) (fun _ => 1)
  have htop := armBased_diffuse_equal_weight_limit (![1, 2] : Fin 2 → ℝ)
    (![0, 6] : Fin 2 → ℝ) (fun _ : Unit => 1) (fun _ => 1)
  refine ⟨?_, ?_⟩
  · have hcalc : armBasedDiffuseContrastMoments 0 (![1, 2] : Fin 2 → ℝ)
        (![0, 6] : Fin 2 → ℝ) (fun _ : Unit => 1) (fun _ => 1) = (1, 5 / 3) := by
      norm_num [armBasedDiffuseContrastMoments, ivwEstimate, weightedMean, ivWeight,
        Fin.sum_univ_two]
    rw [hcalc] at hzero
    exact hzero
  · norm_num [Fin.sum_univ_two] at htop
    exact htop

/-- A single estimate per treatment with sampling variances one and two and heterogeneity
variance four gives diffuse contrast variance eleven. The flat integrated likelihood is one. -/
theorem armBased_single_diffuse_examples :
    (armBasedDiffuseContrastMoments 4 (fun _ : Unit => 1) (fun _ => 6)
      (fun _ : Unit => 2) (fun _ => 0)).2 = 11 ∧
    (∏ k : Bool, ∫ a, gaussianPDFReal a
      ((fun j : Bool => (if j then 1 else 2 : ℝ)) k + 4).toNNReal (if k then 6 else 0)) = 1 := by
  refine ⟨?_, armBased_single_study_flat_likelihood (fun j : Bool => if j then 1 else 2)
    (fun j => if j then 6 else 0) (fun j => by cases j <;> norm_num) (by norm_num)⟩
  have h := (armBased_single_study_variance (t := 4) (s := 1) (s' := 2)
    one_pos (by norm_num) (by norm_num) 6 0).1
  norm_num at h
  exact h

/-- With sampling variance one and heterogeneity variance four in both treatments, the
diffuse prior limit for study estimates six and zero has mean six and variance ten. -/
theorem armBased_diffuse_prior_example :
    Tendsto (fun v : ℝ × ℝ =>
      (posteriorMean 0 v.1 (fun _ : Unit => 5) (fun _ => 6) -
          posteriorMean 0 v.2 (fun _ : Unit => 5) (fun _ => 0),
        posteriorVariance v.1 (fun _ : Unit => 5) + posteriorVariance v.2 (fun _ : Unit => 5)))
      (atTop ×ˢ atTop) (𝓝 (6, 10)) := by
  have ht := armBased_diffuse_contrast_limits (t := 4) (by norm_num)
    (s := fun _ : Unit => 1) (s' := fun _ : Unit => 1) (fun _ => one_pos) (fun _ => one_pos)
    0 0 (fun _ => 6) (fun _ => 0)
  have hcalc : armBasedDiffuseContrastMoments 4 (fun _ : Unit => 1) (fun _ => 6)
      (fun _ : Unit => 1) (fun _ => 0) = (6, 10) := by
    norm_num [armBasedDiffuseContrastMoments, ivwEstimate, weightedMean, ivWeight]
  rw [hcalc] at ht
  norm_num at ht
  exact ht

/-- Different heterogeneity variances give distinct single study laws, even though
the flat integrated likelihood is constant. -/
theorem armBased_single_study_distinguishes_variances :
    gaussianReal 0 5 ≠ gaussianReal 1 6 := by
  intro h
  have e := armBased_single_study_variance_identifiable 0 1 1 4 5 (by norm_num; exact h)
  norm_num at e

end CausalInference.NetworkMetaRegression
