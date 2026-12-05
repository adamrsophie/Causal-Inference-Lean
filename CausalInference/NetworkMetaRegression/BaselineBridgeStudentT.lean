/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.StudentTPredictiveMoments
public import CausalInference.NetworkMetaRegression.BaselineBridgeRandom
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Prediction for an exactly observed Gaussian baseline sample

## Main definitions

* `baselineBridgeStudentTProbability`: the predictive probability measure.

## Main results

* `baseline_bridge_student_t`: the exact Student t law under the reference prior.
* `baseline_bridge_student_t_weak_limit`: the weak Gaussian limit as the sample increases.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory MetaAnalysis Estimation Filter Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-- A future baseline under the Gaussian reference posterior for exactly observed study
baselines. -/
noncomputable def baselineBridgeStudentTProbability {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℝ)
    (hQ : 0 < regSxx y) : ProbabilityMeasure ℝ := by
  have := isProbabilityMeasure_normalReferencePosterior hn hQ
  exact ⟨posteriorPredictive (normalReferencePosterior y) normalReferenceNewObservationKernel,
    by unfold posteriorPredictive; infer_instance⟩

/-- Exactly observed study baselines, conditionally independent and identically Gaussian,
give an exact Student t predictive law under the reference prior. -/
theorem baseline_bridge_student_t {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ} (hQ : 0 < regSxx y) :
    (baselineBridgeStudentTProbability hn y hQ : Measure ℝ) =
      studentTLocationScaleLaw ((n : ℝ) - 1) (regMean y)
        (√(regSxx y / ((n : ℝ) - 1)) * √(1 + 1 / (n : ℝ))) :=
  normal_reference_predictive_student_t hn hQ

/-- The inverse gamma law as a probability measure. -/
private noncomputable def baselineInverseGammaProbability {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityMeasure ℝ := by
  have := isProbabilityMeasure_gammaMeasure ha hb
  exact ⟨inverseGammaVarianceLaw a b,
    (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).2 inferInstance⟩

private theorem baseline_inverse_gamma_moments {a b : ℝ} (ha : 2 < a) (hb : 0 < b) :
    let μ := (baselineInverseGammaProbability (by linarith : 0 < a) hb : Measure ℝ)
    Integrable (fun q => q) μ ∧ Integrable (fun q => q ^ 2) μ ∧
      (∫ q, q ∂μ) = b / (a - 1) ∧ (∫ q, q ^ 2 ∂μ) = b ^ 2 / ((a - 1) * (a - 2)) := by
  intro μ
  have ha' : 0 < a := by linarith
  have h1 : (1 : ℝ) < a := by linarith
  have h₁ := lintegral_rpow_inverseGammaVarianceLaw ha' hb h1
  have h₂ := lintegral_rpow_inverseGammaVarianceLaw ha' hb ha
  simp only [Real.rpow_one] at h₁
  simp only [Real.rpow_two] at h₂
  have hpos : ∀ᵐ q ∂μ, 0 ≤ q := by
    change ∀ᵐ q ∂inverseGammaVarianceLaw a b, 0 ≤ q
    rw [inverse_gamma_variance_withDensity, ae_withDensity_iff (by fun_prop)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq _
    exact (mem_Ioi.mp hq).le
  have hI₁ : Integrable (fun q => q) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hpos).1
      (h₁.trans_ne ENNReal.ofReal_ne_top)
  have hI₂ : Integrable (fun q => q ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ sq_nonneg)).1
      (h₂.trans_ne ENNReal.ofReal_ne_top)
  have hG₁ : Real.Gamma a = (a - 1) * Real.Gamma (a - 1) := by
    conv_lhs => rw [show a = (a - 1) + 1 by ring]
    exact Real.Gamma_add_one (by linarith)
  have hG₂ : Real.Gamma (a - 1) = (a - 2) * Real.Gamma (a - 2) := by
    conv_lhs => rw [show a - 1 = (a - 2) + 1 by ring]
    exact Real.Gamma_add_one (by linarith)
  refine ⟨hI₁, hI₂, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae hpos (by fun_prop)]
    change (∫⁻ q, ENNReal.ofReal q ∂inverseGammaVarianceLaw a b).toReal = _
    rw [h₁, ENNReal.toReal_ofReal (by positivity), hG₁]
    field_simp [ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < a - 1))]
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ sq_nonneg) (by fun_prop)]
    change (∫⁻ q, ENNReal.ofReal (q ^ 2) ∂inverseGammaVarianceLaw a b).toReal = _
    rw [h₂, ENNReal.toReal_ofReal (by positivity), hG₁, hG₂]
    field_simp [ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < a - 2))]

private theorem baseline_tendsto_dirac_of_centered_sq {μ : ℕ → ProbabilityMeasure ℝ} {t : ℝ}
    (h : Tendsto (fun n => ∫⁻ q, ENNReal.ofReal ((q - t) ^ 2) ∂(μ n : Measure ℝ))
      atTop (𝓝 0)) : Tendsto μ atTop (𝓝 (diracProba t)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  change limsup (fun n => (μ n : Measure ℝ) F) atTop ≤ Measure.dirac t F
  by_cases ht : t ∈ F
  · rw [Measure.dirac_apply_of_mem ht]
    exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ => prob_le_one)
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hF.isOpen_compl t ht
    let d := ENNReal.ofReal (ε ^ 2)
    have hd : d ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hdt : d ≠ ∞ := ENNReal.ofReal_ne_top
    have hmap : Tendsto (fun n => (∫⁻ q, ENNReal.ofReal ((q - t) ^ 2) ∂(μ n : Measure ℝ)) / d)
        atTop (𝓝 0) := by
      simpa only [ENNReal.zero_div, Function.comp_def] using
        ((ENNReal.continuous_div_const d hd).tendsto 0).comp h
    rw [Measure.dirac_apply' _ hF.measurableSet, Set.indicator_of_notMem ht, ← hmap.limsup_eq]
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    refine Eventually.of_forall fun n => ?_
    refine (measure_mono (t := {q | d ≤ ENNReal.ofReal ((q - t) ^ 2)}) ?_).trans
      (meas_ge_le_lintegral_div (by fun_prop) hd hdt)
    intro q hq
    have hdist : ε ≤ |q - t| := by
      by_contra! hc
      exact (hball (show q ∈ Metric.ball t ε by simpa [Real.dist_eq] using hc)) hq
    apply ENNReal.ofReal_le_ofReal
    exact sq_le_sq.mpr (by simpa [abs_of_pos hε] using hdist)

private theorem baseline_inverse_gamma_tendsto_dirac {a b : ℕ → ℝ} {t : ℝ}
    (ha : ∀ n, 2 < a n) (hb : ∀ n, 0 < b n) (haTop : Tendsto a atTop atTop)
    (hs : Tendsto (fun n => b n / a n) atTop (𝓝 t)) :
    Tendsto (fun n => baselineInverseGammaProbability (by linarith [ha n] : 0 < a n) (hb n))
      atTop (𝓝 (diracProba t)) := by
  let μ := fun n => baselineInverseGammaProbability (by linarith [ha n] : 0 < a n) (hb n)
  have hInv : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp haTop
  have h₁ : Tendsto (fun n => b n / (a n - 1)) atTop (𝓝 t) := by
    have h := hs.div (hInv.const_sub (1 : ℝ)) (by norm_num)
    have h' : Tendsto (fun n => (b n / a n) / (1 - (a n)⁻¹)) atTop (𝓝 t) := by
      change Tendsto (fun n => (b n / a n) / (1 - (a n)⁻¹)) atTop (𝓝 (t / (1 - 0))) at h
      simpa only [sub_zero, div_one] using h
    refine h'.congr fun n => ?_
    have ha₀ : 0 < a n := by linarith [ha n]
    have ha₁ : 0 < a n - 1 := by linarith [ha n]
    field_simp [ha₀.ne', ha₁.ne']
  have h₂ : Tendsto (fun n => b n ^ 2 / ((a n - 1) * (a n - 2))) atTop (𝓝 (t ^ 2)) := by
    have h := (hs.pow 2).div
      ((hInv.const_sub (1 : ℝ)).mul ((hInv.const_mul (2 : ℝ)).const_sub 1)) (by norm_num)
    have h' : Tendsto (fun n => (b n / a n) ^ 2 / ((1 - (a n)⁻¹) * (1 - 2 * (a n)⁻¹)))
        atTop (𝓝 (t ^ 2)) := by
      change Tendsto (fun n => (b n / a n) ^ 2 / ((1 - (a n)⁻¹) * (1 - 2 * (a n)⁻¹)))
        atTop (𝓝 (t ^ 2 / ((1 - 0) * (1 - 2 * 0)))) at h
      simpa only [mul_zero, sub_zero, one_mul, div_one] using h
    refine h'.congr fun n => ?_
    have ha₀ : 0 < a n := by linarith [ha n]
    have ha₁ : 0 < a n - 1 := by linarith [ha n]
    have ha₂ : 0 < a n - 2 := by linarith [ha n]
    field_simp [ha₀.ne', ha₁.ne', ha₂.ne']
  apply baseline_tendsto_dirac_of_centered_sq (μ := μ)
  have he (n : ℕ) :
      (∫⁻ q, ENNReal.ofReal ((q - t) ^ 2) ∂(μ n : Measure ℝ)) =
        ENNReal.ofReal (b n ^ 2 / ((a n - 1) * (a n - 2)) -
          (2 * t) * (b n / (a n - 1)) + t ^ 2) := by
    obtain ⟨hI₁, hI₂, hm₁, hm₂⟩ := baseline_inverse_gamma_moments (ha n) (hb n)
    have hI₁' : Integrable (fun q => (2 * t) * q) (μ n : Measure ℝ) := hI₁.const_mul _
    have hI₂' : Integrable (fun q => q ^ 2) (μ n : Measure ℝ) := hI₂
    have hpoly (q : ℝ) : (q - t) ^ 2 = q ^ 2 - (2 * t) * q + t ^ 2 := by ring
    have hsub : Integrable (fun q => q ^ 2 - (2 * t) * q) (μ n : Measure ℝ) := hI₂'.sub hI₁'
    have hadd : Integrable (fun q => q ^ 2 - (2 * t) * q + t ^ 2) (μ n : Measure ℝ) :=
      hsub.add (integrable_const (t ^ 2))
    have hI : Integrable (fun q => (q - t) ^ 2) (μ n : Measure ℝ) :=
      hadd.congr (ae_of_all _ fun q => (hpoly q).symm)
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun q => sq_nonneg (q - t))]
    congr 1
    calc
      (∫ q, (q - t) ^ 2 ∂(μ n : Measure ℝ)) =
          ∫ q, q ^ 2 - (2 * t) * q + t ^ 2 ∂(μ n : Measure ℝ) :=
        integral_congr_ae (ae_of_all _ hpoly)
      _ = _ := by
        rw [integral_add hsub (integrable_const (t ^ 2)),
          integral_sub hI₂' hI₁', integral_const_mul, integral_const]
        change (∫ q, q ^ 2 ∂(μ n : Measure ℝ)) - (2 * t) * (∫ q, q ∂(μ n : Measure ℝ)) + _ = _
        rw [hm₁, hm₂]
        simp [measureReal_def]
  simp_rw [he]
  have ht₀ : t ^ 2 - (2 * t) * t + t ^ 2 = 0 := by ring
  have h' : Tendsto (fun n => b n ^ 2 / ((a n - 1) * (a n - 2)) -
      (2 * t) * (b n / (a n - 1)) + t ^ 2) atTop (𝓝 (0 : ℝ)) := by
    rw [← ht₀]
    exact (h₂.sub (h₁.const_mul (2 * t))).add_const (t ^ 2)
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp h'

/-- Center and scale a standard Gaussian draw. -/
private noncomputable def baselineGaussianAffine (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 + √(max p.2.1 0) * p.2.2

private theorem baseline_gaussian_affine_map (m q : ℝ) :
    (gaussianReal 0 1).map (fun x => baselineGaussianAffine (m, q, x)) =
      gaussianReal m q.toNNReal := by
  have he : (fun x => baselineGaussianAffine (m, q, x)) =
      (m + ·) ∘ (√(max q 0) * ·) := rfl
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
  congr 1
  apply NNReal.eq
  change √(max q 0) ^ 2 = (q.toNNReal : ℝ)
  rw [Real.sq_sqrt (le_max_right _ _), Real.coe_toNNReal']

private theorem baseline_gaussian_mixture_eq_map (m : ℝ) (μ : ProbabilityMeasure ℝ) :
    posteriorPredictive (μ : Measure ℝ) (studentTNormalVarianceKernel m) =
      ((Measure.dirac m).prod ((μ : Measure ℝ).prod (gaussianReal 0 1))).map
        baselineGaussianAffine := by
  have hC : Continuous baselineGaussianAffine := by unfold baselineGaussianAffine; fun_prop
  rw [Measure.dirac_prod, Measure.map_map hC.measurable measurable_prodMk_left]
  ext s hs
  have hh : Measurable fun p : ℝ × ℝ => baselineGaussianAffine (m, p) :=
    hC.measurable.comp measurable_prodMk_left
  rw [posteriorPredictive, Measure.bind_apply hs (Kernel.aemeasurable _), Function.comp_def,
    Measure.map_apply hh hs, Measure.prod_apply (hs.preimage hh)]
  refine lintegral_congr fun q => ?_
  change gaussianReal m q.toNNReal s = _
  rw [← baseline_gaussian_affine_map m q, Measure.map_apply (by fun_prop) hs]
  rfl

/-- As the number of exactly observed baselines increases, convergence of sample means and
variances gives weak convergence of the predictive law to the Gaussian at those limits. -/
theorem baseline_bridge_student_t_weak_limit (y : (n : ℕ) → Fin (n + 6) → ℝ)
    (hQ : ∀ n, 0 < regSxx (y n)) {c t : ℝ}
    (hc : Tendsto (fun n => regMean (y n)) atTop (𝓝 c))
    (ht : Tendsto (fun n => regSxx (y n) / (((n + 6 : ℕ) : ℝ) - 1)) atTop (𝓝 t)) :
    Tendsto (fun n => baselineBridgeStudentTProbability (by omega : 2 ≤ n + 6) (y n) (hQ n))
      atTop (𝓝 (baselineBridgeGaussianProbability c t)) := by
  let N (n : ℕ) := ((n + 6 : ℕ) : ℝ)
  let a (n : ℕ) := (N n - 1) / 2
  let k (n : ℕ) := 1 + 1 / N n
  let b (n : ℕ) := k n * (regSxx (y n) / 2)
  have hN (n : ℕ) : 6 ≤ N n := by dsimp [N]; exact_mod_cast (by omega : 6 ≤ n + 6)
  have ha (n : ℕ) : 2 < a n := by dsimp [a]; linarith [hN n]
  have hk (n : ℕ) : 0 < k n := by dsimp [k]; have := hN n; positivity
  have hB (n : ℕ) : 0 < b n := mul_pos (hk n) (div_pos (hQ n) (by norm_num))
  have hNTop : Tendsto N atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 6)
  have haTop : Tendsto a atTop atTop := by
    have h := tendsto_atTop_add_const_right atTop (-1 : ℝ) hNTop
    simpa only [a, sub_eq_add_neg] using h.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hk₁ : Tendsto k atTop (𝓝 1) := by
    simpa only [k, one_div, add_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hNTop).const_add (1 : ℝ)
  have hratio : Tendsto (fun n => b n / a n) atTop (𝓝 t) := by
    have h : Tendsto (fun n => k n * (regSxx (y n) / (N n - 1))) atTop (𝓝 t) := by
      simpa only [one_mul] using hk₁.mul ht
    refine h.congr fun n => ?_
    unfold a b
    field_simp [show N n - 1 ≠ 0 by linarith [hN n]]
  let μ := fun n => baselineInverseGammaProbability (by linarith [ha n] : 0 < a n) (hB n)
  have hμ : Tendsto μ atTop (𝓝 (diracProba t)) :=
    baseline_inverse_gamma_tendsto_dirac ha hB haTop hratio
  let G : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have h₁ : Tendsto (fun n => (μ n).prod G) atTop (𝓝 ((diracProba t).prod G)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hμ.prodMk_nhds tendsto_const_nhds)
  have h₂ : Tendsto (fun n => (diracProba (regMean (y n))).prod ((μ n).prod G)) atTop
      (𝓝 ((diracProba c).prod ((diracProba t).prod G))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((continuous_diracProba.continuousAt.tendsto.comp hc).prodMk_nhds h₁)
  have h₃ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h₂
    (show Continuous baselineGaussianAffine by unfold baselineGaussianAffine; fun_prop)
  have he (n : ℕ) :
      ((diracProba (regMean (y n))).prod ((μ n).prod G)).map baselineGaussianAffine =
        baselineBridgeStudentTProbability (by omega : 2 ≤ n + 6) (y n) (hQ n) := by
    apply Subtype.ext
    change ((Measure.dirac (regMean (y n))).prod
      ((μ n : Measure ℝ).prod (gaussianReal 0 1))).map baselineGaussianAffine =
        posteriorPredictive (normalReferencePosterior (y n)) normalReferenceNewObservationKernel
    rw [← baseline_gaussian_mixture_eq_map, normal_reference_predictive_eq_variance_mixture
      (by omega : 2 ≤ n + 6) (hQ n),
      inverse_gamma_variance_map_mul _ (div_pos (hQ n) (by norm_num)) (hk n)]
    rfl
  have he' : ((diracProba c).prod ((diracProba t).prod G)).map baselineGaussianAffine =
      baselineBridgeGaussianProbability c t := by
    apply Subtype.ext
    change ((Measure.dirac c).prod ((Measure.dirac t).prod (gaussianReal 0 1))).map
      baselineGaussianAffine = gaussianReal c t.toNNReal
    have hf : Measurable baselineGaussianAffine := by unfold baselineGaussianAffine; fun_prop
    rw [Measure.dirac_prod, Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left,
      Measure.map_map (hf.comp measurable_prodMk_left) measurable_prodMk_left]
    exact baseline_gaussian_affine_map c t
  rw [he'] at h₃
  exact h₃.congr he

end CausalInference.NetworkMetaRegression
