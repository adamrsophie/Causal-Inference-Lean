/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.HierarchicalPredictive
public import CausalInference.MetaAnalysis.HierarchicalModelLaws
public import CausalInference.Estimation.GaussianConditioning
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gaussian prediction for a random baseline bridge

## Main definitions

* `baselineBridgeGaussianProbability`: a Gaussian law as a probability measure.
* `baselineBridgeGaussianKernel`: the conditional law of a new baseline at a given mean.

## Main results

* `baseline_bridge_predictive`: the normal predictive law with known heterogeneity.
* `baseline_bridge_predictive_parameters_limit`: the flat prior limit of its parameters.
* `baseline_bridge_flat_variance_bounds` and `baseline_bridge_flat_variance_limit`:
  the variance floor and its large reference sample limit.
* `baseline_bridge_gaussian_probability_continuous`: weak continuity in the parameters.
* `baseline_bridge_predictive_weak_limit`: convergence of the Gaussian predictive laws.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory MetaAnalysis Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

/-- At a given population mean, a new baseline has the normal law with between study variance. -/
noncomputable def baselineBridgeGaussianKernel (t : ℝ≥0) : Kernel ℝ ℝ where
  toFun m := gaussianReal m t
  measurable' := measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)

private theorem baseline_bridge_predictive_gaussian (m : ℝ) (w t : ℝ≥0) :
    posteriorPredictive (gaussianReal m w) (baselineBridgeGaussianKernel t) =
      gaussianReal m (w + t) := by
  let K := (Kernel.deterministic (id : ℝ → ℝ) measurable_id ×ₖ
    Kernel.const ℝ (gaussianReal 0 t)).map (fun q => q.1 + q.2)
  have hK : baselineBridgeGaussianKernel t = K := by
    ext x : 1
    change gaussianReal x t = K x
    dsimp only [K]
    rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.deterministic_apply,
      Kernel.const_apply, Measure.dirac_prod, Measure.map_map (by fun_prop) measurable_prodMk_left]
    simp only [id_eq, Function.comp_def, gaussianReal_map_const_add, zero_add]
  let : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ (by fun_prop)
  have hj := CausalInference.NetworkMetaAnalysis.map_prod_shift_eq_compProd
    (gaussianReal m w) (gaussianReal 0 t) (f := id) measurable_id
  have h := congrArg Measure.snd hj
  change (((gaussianReal m w).prod (gaussianReal 0 t)).map
    (fun q => (q.1, q.1 + q.2))).snd = (gaussianReal m w ⊗ₘ K).snd at h
  rw [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd (by fun_prop)] at h
  rw [hK, posteriorPredictive, ← h]
  change gaussianReal m w ∗ gaussianReal 0 t = _
  rw [gaussianReal_conv_gaussianReal, add_zero]

/-- Independent Gaussian baseline estimation errors add their variances to the between study
variance. A proper normal hyperprior yields a Gaussian predictive law for a new baseline. -/
theorem baseline_bridge_predictive {ι : Type*} [Fintype ι] [Nonempty ι]
    {V t : ℝ} (hV : 0 < V) (ht : 0 ≤ t) {s : ι → ℝ} (hs : ∀ i, 0 < s i) (y : ι → ℝ) :
    let u := fun i => s i + t
    posteriorPredictive
      (normalizedPosterior (gaussianReal 0 V.toNNReal)
        (fun m => ENNReal.ofReal (commonEffectLikelihood u m y)))
      (baselineBridgeGaussianKernel t.toNNReal) =
      gaussianReal (posteriorMean 0 V u y) (t + posteriorVariance V u).toNNReal := by
  dsimp only
  rw [normalizedPosterior, posterior_randomEffects hV ht hs y,
    baseline_bridge_predictive_gaussian, add_comm, ← Real.toNNReal_add ht
      (posteriorVariance_pos hV (fun i => add_pos_of_pos_of_nonneg (hs i) ht)).le]

/-- As the hyperprior variance diverges, the predictive mean tends to the precision weighted
average and the predictive variance tends to heterogeneity plus inverse total precision. -/
theorem baseline_bridge_predictive_parameters_limit {ι : Type*} [Fintype ι] [Nonempty ι]
    {t : ℝ} (ht : 0 ≤ t) {s : ι → ℝ} (hs : ∀ i, 0 < s i) (y : ι → ℝ) :
    let u := fun i => s i + t
    Tendsto (fun V => (posteriorMean 0 V u y, t + posteriorVariance V u)) atTop
      (𝓝 (ivwEstimate u y, t + 1 / ∑ i, ivWeight u i)) := by
  have hu (i : ι) := add_pos_of_pos_of_nonneg (hs i) ht
  exact (tendsto_posteriorMean_atTop hu 0 y).prodMk_nhds
    ((tendsto_posteriorVariance_atTop hu).const_add t)


/-- The Gaussian law as a probability measure, with variance truncated at zero. -/
noncomputable def baselineBridgeGaussianProbability (m v : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal m v.toNNReal, inferInstance⟩

/-- Real Gaussian laws vary continuously in their mean and nonnegative variance. -/
theorem baseline_bridge_gaussian_probability_continuous :
    Continuous (fun p : ℝ × ℝ => baselineBridgeGaussianProbability p.1 p.2) := by
  have hmap (p : ℝ × ℝ) :
      (gaussianReal 0 1).map (fun x => p.1 + √(max p.2 0) * x) =
        gaussianReal p.1 p.2.toNNReal := by
    have he : (fun x => p.1 + √(max p.2 0) * x) =
        (p.1 + ·) ∘ (√(max p.2 0) * ·) := rfl
    rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
    congr 1
    apply NNReal.eq
    change √(max p.2 0) ^ 2 = (p.2.toNNReal : ℝ)
    rw [Real.sq_sqrt (le_max_right _ _), Real.coe_toNNReal']
  rw [continuous_iff_continuousAt]
  intro p
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  change Tendsto (fun q : ℝ × ℝ => ∫ x, g x ∂gaussianReal q.1 q.2.toNNReal) (𝓝 p)
    (𝓝 (∫ x, g x ∂gaussianReal p.1 p.2.toNNReal))
  have hi (q : ℝ × ℝ) : (∫ x, g x ∂gaussianReal q.1 q.2.toNNReal) =
      ∫ x, g (q.1 + √(max q.2 0) * x) ∂gaussianReal 0 1 := by
    rw [← hmap, integral_map (by fun_prop : Measurable (fun x => q.1 + √(max q.2 0) * x)
      ).aemeasurable g.continuous.aestronglyMeasurable]
  simp_rw [hi]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖)
    (Eventually.of_forall fun _ => (g.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => g.norm_coe_le_norm _)
    (integrable_const _) (ae_of_all _ fun x => ?_)
  exact (g.continuous.comp (by fun_prop : Continuous
    (fun q : ℝ × ℝ => q.1 + √(max q.2 0) * x))).continuousAt

/-- Weak convergence to the flat prior Gaussian predictive law. -/
theorem baseline_bridge_predictive_weak_limit {ι : Type*} [Fintype ι] [Nonempty ι]
    {t : ℝ} (ht : 0 ≤ t) {s : ι → ℝ} (hs : ∀ i, 0 < s i) (y : ι → ℝ) :
    let u := fun i => s i + t
    Tendsto (fun V => baselineBridgeGaussianProbability (posteriorMean 0 V u y)
      (t + posteriorVariance V u)) atTop
      (𝓝 (baselineBridgeGaussianProbability (ivwEstimate u y)
        (t + 1 / ∑ i, ivWeight u i))) :=
  Tendsto.comp baseline_bridge_gaussian_probability_continuous.continuousAt
    (baseline_bridge_predictive_parameters_limit ht hs y)

/-- With positive within study variances bounded by `B`, the flat prior predictive variance
lies between heterogeneity and heterogeneity plus `(B + t) / n`. -/
theorem baseline_bridge_flat_variance_bounds {n : ℕ} (hn : 0 < n) {B t : ℝ}
    (ht : 0 ≤ t) {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) (hB : ∀ i, s i ≤ B) :
    let W := ∑ i, ivWeight (fun j => s j + t) i
    t ≤ t + 1 / W ∧ t + 1 / W ≤ t + (B + t) / (n : ℝ) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hu (i : Fin n) := add_pos_of_pos_of_nonneg (hs i) ht
  have hW := sum_ivWeight_pos hu
  have hc : 0 < B + t := (hu ⟨0, hn⟩).trans_le (add_le_add_left (hB ⟨0, hn⟩) _)
  have hsum : (n : ℝ) / (B + t) ≤ ∑ i, ivWeight (fun j => s j + t) i := by
    calc
      _ = ∑ _ : Fin n, 1 / (B + t) := by simp [div_eq_mul_inv, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        one_div_le_one_div_of_le (hu i) (add_le_add_left (hB i) _)
  have hnc : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨le_add_of_nonneg_right (one_div_nonneg.2 hW.le), add_le_add_right ?_ _⟩
  simpa only [one_div, inv_div] using one_div_le_one_div_of_le (div_pos hnc hc) hsum

/-- If within study variances stay uniformly bounded as more reference studies accrue, the
flat prior predictive variance tends to the between study variance. -/
theorem baseline_bridge_flat_variance_limit {B t : ℝ} (ht : 0 ≤ t)
    {s : (n : ℕ) → Fin (n + 1) → ℝ} (hs : ∀ n i, 0 < s n i) (hB : ∀ n i, s n i ≤ B) :
    Tendsto (fun n => t + 1 / ∑ i, ivWeight (fun j => s n j + t) i) atTop (𝓝 t) := by
  have hcast : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have ht0 : Tendsto (fun n : ℕ => t + (B + t) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 t) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero.comp hcast).const_mul (B + t)).const_add t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
    (fun n => (baseline_bridge_flat_variance_bounds (Nat.succ_pos n) ht (hs n) (hB n)).1)
    (fun n => (baseline_bridge_flat_variance_bounds (Nat.succ_pos n) ht (hs n) (hB n)).2)

end CausalInference.NetworkMetaRegression
