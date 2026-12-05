/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.ConjugacyKernel
public import CausalInference.MetaAnalysis.HierarchicalPredictive

/-!
# Gaussian partial pooling of study baselines

Within each treatment, the Gaussian random effects model integrates the study baselines
out of the likelihood and adds their variance to the sampling variance. For two distinct
treatments with independent priors and evidence, the law of the treatment contrast is the
convolution of the first posterior with the reflection of the second. The finite prior
precisions contribute to the posterior precisions. The diffuse prior limits give the two
inverse variance pooled estimates and the sum of their variances.

## Main definitions

* `armBasedBaselinePosterior`, `armBasedBaselineContrastPosterior`,
  `armBasedDiffuseContrastMoments`.

## Main results

* `armBased_gaussian_study_kernel`, `armBased_baseline_contrast_gaussian`,
  `armBased_diffuse_contrast_limits`.
* `armBased_diffuse_complete_pooling_limit`, `armBased_diffuse_equal_weight_limit`.
* `armBased_single_study_variance`, `armBased_single_study_flat_likelihood`,
  `armBased_single_study_variance_identifiable`.

## References

* C. O. Chandler and K. J. Ishak (2026), *Anchors away: navigating single-arm indirect
  comparisons with multilevel unanchored meta-regression*, arXiv:2606.20341.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory MetaAnalysis PopulationAdjustment Filter Topology
open scoped NNReal

variable {I H : Type*} [Fintype I] [Fintype H]

/-- Integrating the Gaussian study baselines gives the independent study estimates with
variances equal to the sampling variances plus the common heterogeneity variance.
The index type is the set of studies of one treatment. -/
theorem armBased_gaussian_study_kernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {b ε : I → Ω → ℝ} {t : ℝ} {s : I → ℝ}
    (h : IsGaussianRandomEffectsModel P b ε t s) (a : ℝ) :
    HasLaw (fun ω j => a + b j ω + ε j ω)
      (commonEffectKernel (fun j => s j + t) a) P := by
  rw [commonEffectKernel_apply (fun j => add_pos_of_pos_of_nonneg (h.pos j) h.tau_nonneg)]
  exact h.hasLaw_pi a

/-- The normalized Gaussian posterior of a treatment baseline given its study estimates.
The prior has mean `m` and variance `v`, and the study baselines have variance `t`. -/
noncomputable def armBasedBaselinePosterior (m v t : ℝ) (s y : I → ℝ) : Measure ℝ :=
  normalizedPosterior (gaussianReal m v.toNNReal)
    (fun a => ENNReal.ofReal (commonEffectLikelihood (fun j => s j + t) a y))

/-- The posterior of the difference of independent treatment baselines. The index types
can be the two disjoint fibers of the treatment map. -/
noncomputable def armBasedBaselineContrastPosterior (m v m' v' t : ℝ)
    (s y : I → ℝ) (s' y' : H → ℝ) : Measure ℝ :=
  (armBasedBaselinePosterior m v t s y) ∗
    (armBasedBaselinePosterior m' v' t s' y').map (fun x => -x)

/-- With proper normal priors, the contrast is Gaussian, with mean the difference of the
posterior means and variance the sum of the reciprocal posterior precisions. -/
theorem armBased_baseline_contrast_gaussian [Nonempty I] [Nonempty H]
    {m v m' v' t : ℝ} (hv : 0 < v) (hv' : 0 < v') (ht : 0 ≤ t)
    {s : I → ℝ} {s' : H → ℝ} (hs : ∀ j, 0 < s j) (hs' : ∀ j, 0 < s' j)
    (y : I → ℝ) (y' : H → ℝ) :
    armBasedBaselineContrastPosterior m v m' v' t s y s' y' =
      gaussianReal (posteriorMean m v (fun j => s j + t) y -
        posteriorMean m' v' (fun j => s' j + t) y')
        ((posteriorVariance v (fun j => s j + t)).toNNReal +
          (posteriorVariance v' (fun j => s' j + t)).toNNReal) := by
  have h1 : armBasedBaselinePosterior m v t s y =
      gaussianReal (posteriorMean m v (fun j => s j + t) y)
        (posteriorVariance v (fun j => s j + t)).toNNReal :=
    posterior_randomEffects hv ht hs y
  have h2 : armBasedBaselinePosterior m' v' t s' y' =
      gaussianReal (posteriorMean m' v' (fun j => s' j + t) y')
        (posteriorVariance v' (fun j => s' j + t)).toNNReal :=
    posterior_randomEffects hv' ht hs' y'
  rw [armBasedBaselineContrastPosterior, h1, h2, gaussianReal_map_neg,
    gaussianReal_conv_gaussianReal, sub_eq_add_neg]

/-- The diffuse prior limit of the treatment contrast's mean and variance, respectively.
Within each treatment the weights are inverse sampling plus heterogeneity variances. -/
noncomputable def armBasedDiffuseContrastMoments (t : ℝ) (s y : I → ℝ) (s' y' : H → ℝ) :
    ℝ × ℝ :=
  (ivwEstimate (fun j => s j + t) y - ivwEstimate (fun j => s' j + t) y',
    1 / (∑ j, ivWeight (fun j => s j + t) j) +
      1 / (∑ j, ivWeight (fun j => s' j + t) j))

/-- As both prior variances increase without bound, the posterior contrast moments converge
to the difference of the precision weighted estimates and the sum of their variances. -/
theorem armBased_diffuse_contrast_limits [Nonempty I] [Nonempty H] {t : ℝ} (ht : 0 ≤ t)
    {s : I → ℝ} {s' : H → ℝ} (hs : ∀ j, 0 < s j) (hs' : ∀ j, 0 < s' j)
    (m m' : ℝ) (y : I → ℝ) (y' : H → ℝ) :
    Tendsto (fun v : ℝ × ℝ =>
      (posteriorMean m v.1 (fun j => s j + t) y -
          posteriorMean m' v.2 (fun j => s' j + t) y',
        posteriorVariance v.1 (fun j => s j + t) + posteriorVariance v.2 (fun j => s' j + t)))
      (atTop ×ˢ atTop) (𝓝 (armBasedDiffuseContrastMoments t s y s' y')) := by
  have hv j : 0 < s j + t := add_pos_of_pos_of_nonneg (hs j) ht
  have hv' j : 0 < s' j + t := add_pos_of_pos_of_nonneg (hs' j) ht
  exact (((tendsto_posteriorMean_atTop hv m y).comp tendsto_fst).sub
    ((tendsto_posteriorMean_atTop hv' m' y').comp tendsto_snd)).prodMk_nhds
      (((tendsto_posteriorVariance_atTop hv).comp tendsto_fst).add
      ((tendsto_posteriorVariance_atTop hv').comp tendsto_snd))

omit [Fintype I] in
private theorem weights_tendsto_at_zero {s : I → ℝ} (hs : ∀ j, 0 < s j) (j : I) :
    Tendsto (fun τ : ℝ => ivWeight (fun l => s l + τ ^ 2) j) (𝓝 0) (𝓝 (ivWeight s j)) := by
  have hq : Tendsto (fun τ : ℝ => s j + τ ^ 2) (𝓝 0) (𝓝 (s j)) := by
    simpa [ContinuousAt] using (continuousAt_id (x := (0 : ℝ)).pow 2).const_add (s j)
  exact tendsto_const_nhds.div hq (hs j).ne'

private theorem treatment_tendsto_at_zero [Nonempty I] {s : I → ℝ} (hs : ∀ j, 0 < s j)
    (y : I → ℝ) :
    Tendsto (fun τ : ℝ => ivwEstimate (fun j => s j + τ ^ 2) y) (𝓝 0)
      (𝓝 (ivwEstimate s y)) ∧
    Tendsto (fun τ : ℝ => 1 / ∑ j, ivWeight (fun l => s l + τ ^ 2) j)
      (𝓝 0) (𝓝 (1 / ∑ j, ivWeight s j)) := by
  have hW := tendsto_finsetSum Finset.univ fun j _ => weights_tendsto_at_zero hs j
  have hN := tendsto_finsetSum Finset.univ fun j _ => (weights_tendsto_at_zero hs j).mul_const (y j)
  exact ⟨hN.div hW (sum_ivWeight_pos hs).ne', tendsto_const_nhds.div hW (sum_ivWeight_pos hs).ne'⟩

/-- In the diffuse prior limit, as the heterogeneity standard deviation tends to zero, the
contrast moments tend to those using the within study variances alone. -/
theorem armBased_diffuse_complete_pooling_limit [Nonempty I] [Nonempty H]
    {s : I → ℝ} {s' : H → ℝ} (hs : ∀ j, 0 < s j) (hs' : ∀ j, 0 < s' j)
    (y : I → ℝ) (y' : H → ℝ) :
    Tendsto (fun τ : ℝ => armBasedDiffuseContrastMoments (τ ^ 2) s y s' y') (𝓝 0)
      (𝓝 (armBasedDiffuseContrastMoments 0 s y s' y')) := by
  obtain ⟨hm, hv⟩ := treatment_tendsto_at_zero hs y
  obtain ⟨hm', hv'⟩ := treatment_tendsto_at_zero hs' y'
  simpa only [armBasedDiffuseContrastMoments, add_zero] using
    (hm.sub hm').prodMk_nhds (hv.add hv')

private theorem treatment_equal_weight_limit [Nonempty I] (s y : I → ℝ) :
    Tendsto (fun t : ℝ => ivwEstimate (fun j => s j + t) y) atTop
      (𝓝 ((∑ j, y j) / Fintype.card I)) := by
  let w (t : ℝ) (j : I) := 1 / (1 + s j * t⁻¹)
  have hw (j : I) : Tendsto (fun t => w t j) atTop (𝓝 1) := by
    have h := (tendsto_inv_atTop_zero.const_mul (s j)).const_add 1
    simpa [w] using h.inv₀ (by simp)
  have hN := tendsto_finsetSum Finset.univ fun j _ => (hw j).mul_const (y j)
  have hD := tendsto_finsetSum Finset.univ fun j _ => hw j
  have hf : Tendsto (fun t => (∑ j, w t j * y j) / ∑ j, w t j) atTop
      (𝓝 ((∑ j, y j) / Fintype.card I)) := by
    have hc : (∑ _ : I, (1 : ℝ)) = Fintype.card I := by simp
    have hh := hN.div hD (by rw [hc]; exact_mod_cast Fintype.card_ne_zero)
    simp only [one_mul, hc] at hh
    exact hh
  apply hf.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have he (j : I) : w t j = t * ivWeight (fun l => s l + t) j := by
    change 1 / (1 + s j * t⁻¹) = t * (1 / (s j + t))
    have heq : 1 + s j * t⁻¹ = (s j + t) / t := by
      rw [add_div, div_self ht.ne', div_eq_mul_inv, add_comm]
    rw [heq, one_div_div, div_eq_mul_one_div]
  simp_rw [ivwEstimate, weightedMean, he, mul_assoc, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ ht.ne'

/-- After the diffuse prior limit, large heterogeneity gives the unweighted sample mean
within each treatment. -/
theorem armBased_diffuse_equal_weight_limit [Nonempty I] [Nonempty H]
    (s y : I → ℝ) (s' y' : H → ℝ) :
    Tendsto (fun τ : ℝ => (armBasedDiffuseContrastMoments (τ ^ 2) s y s' y').1) atTop
      (𝓝 ((∑ j, y j) / Fintype.card I - (∑ j, y' j) / Fintype.card H)) :=
  ((treatment_equal_weight_limit s y).sub (treatment_equal_weight_limit s' y')).comp
    (tendsto_pow_atTop (by decide))

/-- With one study per treatment, the diffuse posterior variance is the sum of the two
sampling variances plus twice the heterogeneity variance. -/
theorem armBased_single_study_variance {t s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') (ht : 0 ≤ t)
    (y y' : ℝ) :
    let V := (armBasedDiffuseContrastMoments t (fun _ : Unit => s) (fun _ => y)
      (fun _ : Unit => s') (fun _ => y')).2
    V = s + s' + 2 * t ∧ 2 * t ≤ V ∧ 0 < V := by
  intro V
  have hV : V = s + s' + 2 * t := by
    simp only [V, armBasedDiffuseContrastMoments, Finset.univ_unique, Finset.sum_singleton,
      ivWeight, one_div_one_div]
    ring
  exact ⟨hV, by linarith, by linarith [ht]⟩

/-- With a separate flat measure on each treatment baseline and only one study per
treatment, the integrated likelihood is constant in both the data and the heterogeneity.
Each factor integrates a Gaussian location density over the location. -/
theorem armBased_single_study_flat_likelihood {K : Type*} [Fintype K] (s y : K → ℝ)
    (hs : ∀ k, 0 < s k) {t : ℝ} (ht : 0 ≤ t) :
    (∏ k, ∫ a, gaussianPDFReal a (s k + t).toNNReal (y k)) = 1 := by
  refine Finset.prod_eq_one fun k _ => ?_
  have hσ : (s k + t).toNNReal ≠ 0 := by simpa using add_pos_of_pos_of_nonneg (hs k) ht
  have he (a : ℝ) :
      gaussianPDFReal a (s k + t).toNNReal (y k) =
        gaussianPDFReal (y k) (s k + t).toNNReal a := by
    unfold gaussianPDFReal
    rw [show (y k - a) ^ 2 = (a - y k) ^ 2 by ring]
  simp_rw [he]
  exact integral_gaussianPDFReal_eq_one (y k) hσ

/-- With known sampling variance, different heterogeneity variances still give different
conditional data laws, even allowing different treatment baselines. -/
theorem armBased_single_study_variance_identifiable (a a' : ℝ) (s t t' : ℝ≥0)
    (he : gaussianReal a (s + t) = gaussianReal a' (s + t')) : t = t' := by
  have he' := congrArg (fun μ => ProbabilityTheory.variance id μ) he
  simp only [variance_id_gaussianReal, NNReal.coe_add, add_right_inj] at he'
  exact NNReal.eq he'

end CausalInference.NetworkMetaRegression
