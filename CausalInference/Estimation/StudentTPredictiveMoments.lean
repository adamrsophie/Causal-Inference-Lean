/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.StudentTPredictive
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Moments of the location scale Student t distribution

## Main results

* `lintegral_rpow_inverseGammaVarianceLaw`: finite inverse gamma power moments.
* `variance_studentTLocationScaleLaw`, `lintegral_sq_studentTLocationScaleLaw_eq_top`:
  the finite variance and the infinite second moment cases.
* `variance_normal_reference_predictive`: the finite predictive variance.
* `normal_reference_predictive_variance_comparison`,
  `tendsto_normal_reference_predictive_variance_ratio`: the comparison with a Gaussian
  plug in law.

## Main definitions

* `normalReferencePlugInGaussian`: the Gaussian plug in predictive law.

## References

* A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin (2013),
  *Bayesian Data Analysis*, third edition, CRC Press, Section 3.2.
-/

@[expose] public section

namespace CausalInference.Estimation

open MeasureTheory ProbabilityTheory MetaAnalysis Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

private theorem inverse_gamma_rpow_reduce {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℝ) :
    (∫⁻ q, ENNReal.ofReal (q ^ r) ∂inverseGammaVarianceLaw a b) =
      ENNReal.ofReal (b ^ a / Real.Gamma a) *
        ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (-(a - r) - 1) * Real.exp (-b / q)) := by
  rw [inverse_gamma_variance_withDensity, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (by fun_prop), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
  have hq' : 0 < q := hq
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show b ^ a / Real.Gamma a * (q ^ (-a - 1) * Real.exp (-b / q)) * q ^ r =
      b ^ a / Real.Gamma a * ((q ^ (-a - 1) * q ^ r) * Real.exp (-b / q)) by ring,
    ← Real.rpow_add hq', show -a - 1 + r = -(a - r) - 1 by ring]

/-- An inverse gamma variance has finite power moment `b^r Γ(a - r) / Γ(a)` for `r < a`. -/
theorem lintegral_rpow_inverseGammaVarianceLaw {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : r < a) :
    (∫⁻ q, ENNReal.ofReal (q ^ r) ∂inverseGammaVarianceLaw a b) =
      ENNReal.ofReal (b ^ r * Real.Gamma (a - r) / Real.Gamma a) := by
  rw [inverse_gamma_rpow_reduce ha hb, normal_reference_variance_integral (sub_pos.mpr hr) hb,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.rpow_sub hb]
  have hbr : b ^ r ≠ 0 := by positivity
  field_simp

private theorem lintegral_id_inverseGammaVarianceLaw {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    (∫⁻ q, ENNReal.ofReal q ∂inverseGammaVarianceLaw a b) = ENNReal.ofReal (b / (a - 1)) := by
  have h := lintegral_rpow_inverseGammaVarianceLaw (by linarith : 0 < a) hb ha
  simp only [Real.rpow_one] at h
  have hG : Real.Gamma a = (a - 1) * Real.Gamma (a - 1) := by
    conv_lhs => rw [show a = (a - 1) + 1 by ring]
    exact Real.Gamma_add_one (by linarith)
  rw [h, hG]
  congr 1
  have hg : Real.Gamma (a - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp

private theorem lintegral_id_inverseGammaVarianceLaw_eq_top {a b : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1) (hb : 0 < b) :
    ∫⁻ q, ENNReal.ofReal q ∂inverseGammaVarianceLaw a b = ∞ := by
  have h := inverse_gamma_rpow_reduce ha hb 1
  simp only [Real.rpow_one] at h
  rw [h]
  suffices h : (∫⁻ q in Ioi (0 : ℝ),
      ENNReal.ofReal (q ^ (-(a - 1) - 1) * Real.exp (-b / q))) = ∞ by
    rw [h, ENNReal.mul_top]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hdiv : (∫⁻ q in Ioi (1 : ℝ), ENNReal.ofReal (q ^ (-a))) = ∞ := by
    by_contra h
    have hm : Measurable fun q : ℝ => q ^ (-a) := by fun_prop
    have hn : ∀ᵐ q ∂volume.restrict (Ioi (1 : ℝ)), 0 ≤ q ^ (-a) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      exact Real.rpow_nonneg (by linarith [mem_Ioi.mp hq]) _
    have hi := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp h
    have := (integrableOn_Ioi_rpow_iff (s := -a) zero_lt_one).mp hi
    linarith
  apply top_unique
  calc
    ∞ = ENNReal.ofReal (Real.exp (-b)) * ∫⁻ q in Ioi (1 : ℝ), ENNReal.ofReal (q ^ (-a)) := by
      rw [hdiv, ENNReal.mul_top]
      exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    _ ≤ ∫⁻ q in Ioi (1 : ℝ), ENNReal.ofReal (q ^ (-(a - 1) - 1) * Real.exp (-b / q)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      have hq' : 1 < q := hq
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, show -(a - 1) - 1 = -a by ring, mul_comm]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith) _)
      rw [Real.exp_le_exp, le_div_iff₀ (by linarith : 0 < q)]
      nlinarith
    _ ≤ _ := lintegral_mono_set (Ioi_subset_Ioi zero_le_one)

private theorem lintegral_gaussian_centered_sq (m q : ℝ) :
    (∫⁻ x, ENNReal.ofReal ((x - m) ^ 2) ∂gaussianReal m q.toNNReal) = ENNReal.ofReal q := by
  have hp : MemLp (fun x => x - m) 2 (gaussianReal m q.toNNReal) :=
    (memLp_id_gaussianReal' 2 (by simp)).sub (memLp_const m)
  have hi := (memLp_two_iff_integrable_sq (by fun_prop)).1 hp
  have hv := variance_fun_id_gaussianReal (μ := m) (v := q.toNNReal)
  rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at hv
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg (x - m)), hv,
    Real.coe_toNNReal']
  by_cases hq : 0 ≤ q
  · rw [max_eq_left hq]
  · rw [max_eq_right (le_of_not_ge hq), ENNReal.ofReal_zero,
      ENNReal.ofReal_of_nonpos (le_of_not_ge hq)]

private theorem student_t_centered_sq_eq_inverse_gamma {ν σ : ℝ} (hν : 0 < ν)
    (hσ : 0 < σ) (m : ℝ) :
    (∫⁻ x, ENNReal.ofReal ((x - m) ^ 2) ∂studentTLocationScaleLaw ν m σ) =
      ∫⁻ q, ENNReal.ofReal q ∂inverseGammaVarianceLaw (ν / 2) (ν * σ ^ 2 / 2) := by
  rw [← student_t_location_scale_mixture hν hσ m, posteriorPredictive,
    Measure.lintegral_bind (Kernel.aemeasurable _) (by fun_prop)]
  exact lintegral_congr (lintegral_gaussian_centered_sq m)

/-- For more than two degrees of freedom, the Student t law has finite second moment and
variance `σ² ν / (ν - 2)`. -/
theorem variance_studentTLocationScaleLaw {ν σ : ℝ} (hν : 2 < ν) (hσ : 0 < σ) (m : ℝ) :
    Var[id; studentTLocationScaleLaw ν m σ] = σ ^ 2 * ν / (ν - 2) := by
  have hν0 : 0 < ν := by linarith
  let μ := studentTLocationScaleLaw ν m σ
  let K := studentTNormalVarianceKernel m
  let G := inverseGammaVarianceLaw (ν / 2) (ν * σ ^ 2 / 2)
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_studentTLocationScaleLaw hν0 hσ m
  have hsq := student_t_centered_sq_eq_inverse_gamma hν0 hσ m
  rw [lintegral_id_inverseGammaVarianceLaw (by linarith) (by positivity)] at hsq
  have hc : Integrable (fun x => (x - m) ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun x => sq_nonneg (x - m))).1 (hsq.trans_ne ENNReal.ofReal_ne_top)
  have hp := (memLp_two_iff_integrable_sq (by fun_prop)).2 hc
  have hi : Integrable (fun x => x) μ := by
    convert (hp.integrable (by norm_num)).add (integrable_const m) using 1
    ext x
    exact (sub_add_cancel x m).symm
  have hmix : K ∘ₘ G = μ := student_t_location_scale_mixture hν0 hσ m
  have hm : ∫ x, x ∂μ = m := by
    have hG : IsProbabilityMeasure G := by
      have := isProbabilityMeasure_gammaMeasure (a := ν / 2) (r := ν * σ ^ 2 / 2)
        (by positivity) (by positivity)
      exact (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).2 inferInstance
    rw [← hmix, Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
    · change (∫ q, ∫ x, x ∂gaussianReal m q.toNNReal ∂G) = _
      simp [integral_id_gaussianReal, measureReal_def]
    · rwa [← Measure.comp_eq_comp_const_apply, hmix]
  change Var[id; μ] = _
  rw [variance_eq_integral measurable_id.aemeasurable]
  change (∫ x, (x - ∫ z, z ∂μ) ^ 2 ∂μ) = _
  rw [hm, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg (x - m))
      (by fun_prop)]
  rw [hsq, ENNReal.toReal_ofReal (div_nonneg (by positivity) (by linarith))]
  field_simp

/-- For positive degrees of freedom at most two, the Student t law has infinite second
moment about zero. -/
theorem lintegral_sq_studentTLocationScaleLaw_eq_top {ν σ : ℝ} (hν : 0 < ν) (hν' : ν ≤ 2)
    (hσ : 0 < σ) (m : ℝ) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂studentTLocationScaleLaw ν m σ = ∞ := by
  let μ := studentTLocationScaleLaw ν m σ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_studentTLocationScaleLaw hν hσ m
  have hc := student_t_centered_sq_eq_inverse_gamma hν hσ m
  rw [lintegral_id_inverseGammaVarianceLaw_eq_top (by positivity) (by linarith) (by positivity)]
    at hc
  by_contra hfin
  have hi : Integrable (fun x => x ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ sq_nonneg)).1 hfin
  have hp : MemLp (fun x => x) 2 μ := (memLp_two_iff_integrable_sq (by fun_prop)).2 hi
  have hi' := (memLp_two_iff_integrable_sq (by fun_prop)).1 (hp.sub (memLp_const m))
  have he := (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (ae_of_all _ fun x : ℝ => sq_nonneg (x - m))).2 hi'
  exact he hc

/-- The reference predictive variance for at least four observations with positive scatter. -/
theorem variance_normal_reference_predictive {n : ℕ} (hn : 4 ≤ n) {y : Fin n → ℝ}
    (hQ : 0 < regSxx y) :
    Var[id; posteriorPredictive (normalReferencePosterior y) normalReferenceNewObservationKernel] =
      regSxx y * (1 + 1 / (n : ℝ)) / ((n : ℝ) - 3) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 1 := by linarith
  rw [normal_reference_predictive_student_t (by omega) hQ,
    variance_studentTLocationScaleLaw (by linarith) (by positivity),
    mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hd' : 0 < (n : ℝ) - 3 := by linarith
  rw [show (n : ℝ) - 1 - 2 = (n : ℝ) - 3 by ring]
  field_simp [hd.ne', hd'.ne']

/-- The known variance Gaussian predictive law with the sample variance substituted for the
known variance. -/
noncomputable def normalReferencePlugInGaussian {n : ℕ} (y : Fin n → ℝ) : Measure ℝ :=
  gaussianReal (regMean y) ((regSxx y / ((n : ℝ) - 1)) * (1 + 1 / (n : ℝ))).toNNReal

/-- The Student t prediction has larger variance than the Gaussian plug in law. Their
variance ratio is `(n - 1) / (n - 3)`. -/
theorem normal_reference_predictive_variance_comparison {n : ℕ} (hn : 4 ≤ n) {y : Fin n → ℝ}
    (hQ : 0 < regSxx y) :
    let V := Var[id; posteriorPredictive (normalReferencePosterior y)
      normalReferenceNewObservationKernel]
    let G := Var[id; normalReferencePlugInGaussian y]
    G < V ∧ V / G = ((n : ℝ) - 1) / ((n : ℝ) - 3) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hd₁ : 0 < (n : ℝ) - 1 := by linarith
  have hd₃ : 0 < (n : ℝ) - 3 := by linarith
  let A := regSxx y * (1 + 1 / (n : ℝ))
  have hA : 0 < A := by dsimp [A]; positivity
  dsimp only
  rw [variance_normal_reference_predictive hn hQ, normalReferencePlugInGaussian,
    variance_id_gaussianReal, Real.coe_toNNReal _ (by positivity)]
  have hG : regSxx y / ((n : ℝ) - 1) * (1 + 1 / (n : ℝ)) = A / ((n : ℝ) - 1) := by
    dsimp [A]
    ring
  rw [hG]
  change A / ((n : ℝ) - 1) < A / ((n : ℝ) - 3) ∧
    (A / ((n : ℝ) - 3)) / (A / ((n : ℝ) - 1)) = ((n : ℝ) - 1) / ((n : ℝ) - 3)
  refine ⟨div_lt_div_of_pos_left hA hd₃ (by linarith), ?_⟩
  field_simp [hA.ne', hd₁.ne', hd₃.ne']

/-- Across samples with positive scatter, the ratio of the predictive variances tends to one. -/
theorem tendsto_normal_reference_predictive_variance_ratio
    (y : (n : ℕ) → Fin (n + 4) → ℝ) (hQ : ∀ n, 0 < regSxx (y n)) :
    Tendsto (fun n =>
      Var[id; posteriorPredictive (normalReferencePosterior (y n))
        normalReferenceNewObservationKernel] / Var[id; normalReferencePlugInGaussian (y n)])
      atTop (𝓝 1) := by
  have hd : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => 1 + 2 * ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_inv_atTop_zero.comp hd).const_mul (2 : ℝ)).const_add 1
  apply h.congr
  intro n
  rw [(normal_reference_predictive_variance_comparison (by omega : 4 ≤ n + 4) (hQ n)).2]
  push_cast
  have hd' : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [show (n : ℝ) + 4 - 3 = n + 1 by ring]
  field_simp
  ring

end CausalInference.Estimation
