/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.StudentTPredictivePosterior

/-!
# Student t prediction from a Gaussian sample

## Main definitions

* `normalReferenceNewObservationKernel`: the conditional sampling law of a new observation.

## Main results

* `inverse_gamma_variance_map_mul`: positive rescaling multiplies the inverse gamma scale.
* `normal_reference_predictive_student_t`: the predictive law of a new observation.
* `normal_reference_posterior_fst_student_t`: the marginal posterior of the mean.

## References

* A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin (2013),
  *Bayesian Data Analysis*, third edition, CRC Press, Section 3.2, p. 66.
-/

@[expose] public section

namespace CausalInference.Estimation

open MeasureTheory ProbabilityTheory MetaAnalysis Set
open scoped ENNReal NNReal ProbabilityTheory

/-- A positive rescaling of an inverse gamma variable rescales its scale parameter. -/
theorem inverse_gamma_variance_map_mul (a : ℝ) {b k : ℝ} (hb : 0 < b) (hk : 0 < k) :
    (inverseGammaVarianceLaw a b).map (fun q => k * q) = inverseGammaVarianceLaw a (k * b) := by
  have hm : Measurable (fun q : ℝ => k * q) := by fun_prop
  ext s hs
  rw [Measure.map_apply hm hs, inverse_gamma_variance_withDensity,
    inverse_gamma_variance_withDensity, withDensity_apply _ (hs.preimage hm),
    withDensity_apply _ hs, Measure.restrict_restrict (hs.preimage hm),
    Measure.restrict_restrict hs]
  have himage : (fun x : ℝ => x / k) '' (s ∩ Ioi 0) =
      (fun q : ℝ => k * q) ⁻¹' s ∩ Ioi 0 := by
    ext x
    constructor
    · rintro ⟨q, ⟨hqs, hq⟩, rfl⟩
      refine ⟨?_, div_pos hq hk⟩
      change k * (q / k) ∈ s
      rwa [show k * (q / k) = q by field_simp]
    · rintro ⟨hx, hx'⟩
      refine ⟨k * x, ⟨hx, mul_pos hk hx'⟩, ?_⟩
      change k * x / k = x
      field_simp
  have hd (x : ℝ) : HasDerivWithinAt (fun y : ℝ => y / k) (1 / k) (s ∩ Ioi 0) x :=
    ((hasDerivAt_id x).div_const k).hasDerivWithinAt
  rw [← himage,
    lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ioi) (fun x _ => hd x)
      (fun _ _ _ _ h => (div_left_inj₀ hk.ne').mp h)]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun q hq => ?_
  have hq' : 0 < q := hq.2
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_nonneg (by positivity),
    Real.div_rpow hq'.le hk.le,
    show -b / (q / k) = -(k * b) / q by field_simp]
  rw [Real.mul_rpow hk.le hb.le]
  congr 1
  rw [Real.rpow_sub_one hk.ne', Real.rpow_neg hk.le]
  have hp : k ^ a ≠ 0 := by positivity
  field_simp

/-- The conditional law of a new observation at the mean and variance. -/
noncomputable def normalReferenceNewObservationKernel : Kernel (ℝ × ℝ) ℝ where
  toFun p := gaussianReal p.1 p.2.toNNReal
  measurable' := measurable_gaussianReal.comp
    (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))

instance : IsMarkovKernel normalReferenceNewObservationKernel :=
  ⟨fun _ => by change IsProbabilityMeasure (gaussianReal _ _); infer_instance⟩

private theorem normal_reference_gaussian_prediction (m : ℝ) (w q : ℝ≥0) :
    (gaussianReal m w).bind (fun z => gaussianReal z q) = gaussianReal m (w + q) := by
  have hmeas : Measurable (fun z => gaussianReal z q) :=
    measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)
  calc
    _ = gaussianReal m w ∗ gaussianReal 0 q := by
      ext s hs
      have hi : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hs
      rw [Measure.bind_apply hs hmeas.aemeasurable, ← lintegral_indicator_one hs,
        Measure.lintegral_conv hi]
      refine lintegral_congr fun z => ?_
      have hadd : (gaussianReal 0 q).map (z + ·) = gaussianReal z q := by
        simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := q) z
      rw [← hadd, Measure.map_apply (by fun_prop) hs,
        ← lintegral_indicator_one (hs.preimage (by fun_prop))]
      rfl
    _ = _ := by rw [gaussianReal_conv_gaussianReal, add_zero]

/-- Prediction mixes Gaussian laws with variance `(1 + 1 / n) q` over the posterior of `q`. -/
theorem normal_reference_predictive_eq_variance_mixture {n : ℕ} (hn : 2 ≤ n)
    {y : Fin n → ℝ} (hQ : 0 < regSxx y) :
    posteriorPredictive (normalReferencePosterior y) normalReferenceNewObservationKernel =
      posteriorPredictive
        ((inverseGammaVarianceLaw (((n : ℝ) - 1) / 2) (regSxx y / 2)).map
          (fun q => (1 + 1 / (n : ℝ)) * q))
        (studentTNormalVarianceKernel (regMean y)) := by
  let K := normalReferenceNewObservationKernel
  let L := studentTNormalVarianceKernel (regMean y)
  let M := normalReferenceMeanKernel n (regMean y)
  let μ := inverseGammaVarianceLaw (((n : ℝ) - 1) / 2) (regSxx y / 2)
  let scale := fun q : ℝ => (1 + 1 / (n : ℝ)) * q
  rw [normal_reference_posterior_eq_compProd hn hQ]
  change ((μ ⊗ₘ M).map Prod.swap).bind K = (μ.map scale).bind L
  have hscale : Measurable scale := by dsimp [scale]; fun_prop
  rw [Measure.bind_map measurable_swap.aemeasurable K.aemeasurable,
    Measure.bind_map hscale.aemeasurable L.aemeasurable]
  ext s hs
  have hm₁ : Measurable fun p : ℝ × ℝ => K p.swap s :=
    (K.measurable_coe hs).comp measurable_swap
  have hm₂ : Measurable (fun p : ℝ × ℝ => K p.swap) := K.measurable.comp measurable_swap
  have hm₃ : Measurable (fun q => L (scale q)) := L.measurable.comp hscale
  rw [Measure.bind_apply hs hm₂.aemeasurable, Measure.bind_apply hs hm₃.aemeasurable,
    Measure.lintegral_compProd hm₁]
  refine lintegral_congr fun q => ?_
  change (∫⁻ m, gaussianReal m q.toNNReal s ∂gaussianReal (regMean y) (q / n).toNNReal) =
    gaussianReal (regMean y) (scale q).toNNReal s
  have h := congrArg (fun μ : Measure ℝ => μ s)
    (normal_reference_gaussian_prediction (regMean y) (q / n).toNNReal q.toNNReal)
  have hmeas : Measurable fun m => gaussianReal m q.toNNReal :=
    measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)
  rw [Measure.bind_apply hs hmeas.aemeasurable] at h
  rw [h]
  have hv : (q / (n : ℝ)).toNNReal + q.toNNReal = (scale q).toNNReal := by
    dsimp only [scale]
    by_cases hq : 0 ≤ q
    · rw [← Real.toNNReal_add (by positivity) hq]
      congr 1
      ring
    · have hq' := le_of_not_ge hq
      rw [Real.toNNReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hq' (by positivity)),
        Real.toNNReal_of_nonpos hq',
        Real.toNNReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hq'), add_zero]
  rw [hv]

/-- The predictive law of one new observation is a Student t law with `n - 1` degrees of
freedom and scale equal to the sample standard deviation times `√(1 + 1 / n)`. -/
theorem normal_reference_predictive_student_t {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ}
    (hQ : 0 < regSxx y) :
    posteriorPredictive (normalReferencePosterior y) normalReferenceNewObservationKernel =
      studentTLocationScaleLaw ((n : ℝ) - 1) (regMean y)
        (√(regSxx y / ((n : ℝ) - 1)) * √(1 + 1 / (n : ℝ))) := by
  let ν := (n : ℝ) - 1
  let k := 1 + 1 / (n : ℝ)
  let σ := √(regSxx y / ν) * √k
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hν : 0 < ν := by dsimp [ν]; linarith
  have hk : 0 < k := by dsimp [k]; positivity
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hb : ν * σ ^ 2 / 2 = k * (regSxx y / 2) := by
    dsimp only [σ]
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hk.le]
    field_simp
  rw [normal_reference_predictive_eq_variance_mixture hn hQ,
    inverse_gamma_variance_map_mul _ (by positivity) hk]
  change posteriorPredictive (inverseGammaVarianceLaw (ν / 2) (k * (regSxx y / 2)))
    (studentTNormalVarianceKernel (regMean y)) = studentTLocationScaleLaw ν (regMean y) σ
  rw [← hb, student_t_location_scale_mixture hν hσ]

/-- The marginal mean posterior is Student t with `n - 1` degrees of freedom and scale equal
to the sample standard deviation divided by `√n`. -/
theorem normal_reference_posterior_fst_student_t {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ}
    (hQ : 0 < regSxx y) :
    (normalReferencePosterior y).fst =
      studentTLocationScaleLaw ((n : ℝ) - 1) (regMean y) (√(regSxx y / (n * ((n : ℝ) - 1)))) := by
  let ν := (n : ℝ) - 1
  let k := 1 / (n : ℝ)
  let σ := √(regSxx y / ((n : ℝ) * ν))
  let μ := inverseGammaVarianceLaw (ν / 2) (regSxx y / 2)
  let L := studentTNormalVarianceKernel (regMean y)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hν : 0 < ν := by dsimp [ν]; linarith
  have hk : 0 < k := by dsimp [k]; positivity
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hb : ν * σ ^ 2 / 2 = k * (regSxx y / 2) := by
    dsimp only [σ, k]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hmul : Measurable fun q : ℝ => k * q := by fun_prop
  rw [normal_reference_posterior_eq_compProd hn hQ, Measure.fst,
    Measure.map_map measurable_fst measurable_swap]
  change (μ ⊗ₘ normalReferenceMeanKernel n (regMean y)).snd = _
  rw [Measure.snd_compProd]
  have hc : (normalReferenceMeanKernel n (regMean y)) ∘ₘ μ =
      posteriorPredictive (μ.map (fun q => k * q)) L := by
    change μ.bind (normalReferenceMeanKernel n (regMean y)) = (μ.map (fun q => k * q)).bind L
    rw [Measure.bind_map hmul.aemeasurable L.aemeasurable]
    congr 1
    funext q
    change L (q / (n : ℝ)) = L (k * q)
    congr 1
    simp [k, div_eq_mul_inv, mul_comm]
  rw [hc, show μ = inverseGammaVarianceLaw (ν / 2) (regSxx y / 2) from rfl,
    inverse_gamma_variance_map_mul _ (by positivity) hk, ← hb,
    student_t_location_scale_mixture hν hσ]

end CausalInference.Estimation
