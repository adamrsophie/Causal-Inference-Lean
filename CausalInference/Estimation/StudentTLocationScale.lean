/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.HierarchicalPredictive
public import Mathlib.Probability.Distributions.Gamma

/-!
# The location and scale Student t law

## Main definitions

* `studentTLocationScalePDFReal` and `studentTLocationScaleLaw`: the density and law.
* `inverseGammaVarianceLaw`: the law of the reciprocal of a gamma precision.
* `studentTNormalVarianceKernel`: a normal law indexed by its variance.

## Main results

* `student_t_location_scale_mixture`: integrating a normal law against an inverse gamma
  variance law gives a Student t law.
* `isProbabilityMeasure_studentTLocationScaleLaw`: the density has total mass one.

## References

* A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin (2013),
  *Bayesian Data Analysis*, third edition, CRC Press, Section 3.2.
-/

@[expose] public section

namespace CausalInference

open MeasureTheory ProbabilityTheory MetaAnalysis
open scoped ENNReal NNReal ProbabilityTheory

/-- The location scale Student t density, expressed using shape `ν / 2` and rate
`ν * σ² / 2` of the gamma precision. -/
noncomputable def studentTLocationScalePDFReal (ν m σ x : ℝ) : ℝ :=
  let a := ν / 2
  let b := ν * σ ^ 2 / 2
  b ^ a / Real.Gamma a / √(2 * Real.pi) *
    (Real.Gamma (a + 1 / 2) / (b + (x - m) ^ 2 / 2) ^ (a + 1 / 2))

/-- The measure with the location scale Student t density. -/
noncomputable def studentTLocationScaleLaw (ν m σ : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (studentTLocationScalePDFReal ν m σ x)

/-- If the precision is gamma with shape `a` and rate `b`, its reciprocal is the
inverse gamma variance with shape `a` and scale `b`. -/
noncomputable def inverseGammaVarianceLaw (a b : ℝ) : Measure ℝ :=
  (gammaMeasure a b).map (fun p => p⁻¹)

/-- The normal law with fixed mean and the variance given by the kernel input. -/
noncomputable def studentTNormalVarianceKernel (m : ℝ) : Kernel ℝ ℝ where
  toFun v := gaussianReal m v.toNNReal
  measurable' := measurable_gaussianReal.comp
    (measurable_const.prodMk measurable_real_toNNReal)

instance (m : ℝ) : IsMarkovKernel (studentTNormalVarianceKernel m) :=
  ⟨fun _ => by change IsProbabilityMeasure (gaussianReal _ _); infer_instance⟩

private theorem student_t_gaussian_precision_pdf (m x : ℝ) {p : ℝ} (hp : 0 < p) :
    gaussianPDFReal m (p⁻¹ : ℝ).toNNReal x =
      (√(2 * Real.pi))⁻¹ * p ^ (1 / 2 : ℝ) * Real.exp (-((x - m) ^ 2 / 2 * p)) := by
  rw [gaussianPDFReal, Real.coe_toNNReal _ (inv_nonneg.2 hp.le),
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_inv,
    mul_inv, inv_inv, Real.sqrt_eq_rpow p]
  congr 1
  congr 1
  field_simp

private theorem student_t_precision_pdf_mul {a b p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (m x : ℝ) :
    gammaPDF a b p * gaussianPDF m (p⁻¹ : ℝ).toNNReal x =
      ENNReal.ofReal (b ^ a / Real.Gamma a / √(2 * Real.pi) *
        (Real.Gamma (a + 1 / 2) / (b + (x - m) ^ 2 / 2) ^ (a + 1 / 2))) *
      gammaPDF (a + 1 / 2) (b + (x - m) ^ 2 / 2) p := by
  have ha' : 0 < a + 1 / 2 := by positivity
  have hb' : 0 < b + (x - m) ^ 2 / 2 := by positivity
  rw [gammaPDF_of_nonneg hp.le, gaussianPDF, gammaPDF_of_nonneg hp.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    student_t_gaussian_precision_pdf m x hp]
  congr 1
  have hpow : p ^ (a - 1) * p ^ (1 / 2 : ℝ) = p ^ (a + 1 / 2 - 1) := by
    rw [← Real.rpow_add hp]
    congr 1
    ring
  have hexp : Real.exp (-(b * p)) * Real.exp (-((x - m) ^ 2 / 2 * p)) =
      Real.exp (-((b + (x - m) ^ 2 / 2) * p)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = b ^ a / Real.Gamma a / √(2 * Real.pi) *
        (p ^ (a - 1) * p ^ (1 / 2 : ℝ)) *
        (Real.exp (-(b * p)) * Real.exp (-((x - m) ^ 2 / 2 * p))) := by ring
    _ = _ := by
      rw [hpow, hexp]
      field_simp [ne_of_gt (Real.Gamma_pos_of_pos ha'),
        ne_of_gt (Real.rpow_pos_of_pos hb' (a + 1 / 2))]

private theorem student_t_zero_volume_ae : ∀ᵐ p : ℝ ∂volume, p ≠ 0 := by
  rw [ae_iff]
  simp

private theorem student_t_precision_density {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m x : ℝ) :
    (∫⁻ p, gaussianPDF m (p⁻¹ : ℝ).toNNReal x ∂gammaMeasure a b) =
      ENNReal.ofReal (b ^ a / Real.Gamma a / √(2 * Real.pi) *
        (Real.Gamma (a + 1 / 2) / (b + (x - m) ^ 2 / 2) ^ (a + 1 / 2))) := by
  let C := ENNReal.ofReal (b ^ a / Real.Gamma a / √(2 * Real.pi) *
    (Real.Gamma (a + 1 / 2) / (b + (x - m) ^ 2 / 2) ^ (a + 1 / 2)))
  have hg (u r : ℝ) : Measurable (gammaPDF u r) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  have hq : Measurable (fun p : ℝ => gaussianPDF m (p⁻¹ : ℝ).toNNReal x) := by
    unfold gaussianPDF gaussianPDFReal
    fun_prop
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ (hg _ _) hq]
  change _ = C
  rw [lintegral_congr_ae (g := fun p => C * gammaPDF (a + 1 / 2) (b + (x - m)^2 / 2) p) ?_,
    lintegral_const_mul _ (hg _ _), lintegral_gammaPDF_eq_one (by positivity) (by positivity),
    mul_one]
  filter_upwards [student_t_zero_volume_ae] with p hp
  by_cases h : 0 < p
  · exact student_t_precision_pdf_mul ha hb h m x
  · have hneg : p < 0 := lt_of_le_of_ne (le_of_not_gt h) hp
    simp only [Pi.mul_apply, gammaPDF_of_neg hneg, zero_mul, mul_zero]

/-- A normal with location `m` and inverse gamma variance of shape `ν / 2` and scale
`ν * σ² / 2` integrates to the location scale Student t law. -/
theorem student_t_location_scale_mixture {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (m : ℝ) :
    posteriorPredictive (inverseGammaVarianceLaw (ν / 2) (ν * σ ^ 2 / 2))
      (studentTNormalVarianceKernel m) = studentTLocationScaleLaw ν m σ := by
  set a := ν / 2
  set b := ν * σ ^ 2 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  let q := fun (p x : ℝ) => gaussianPDF m (p⁻¹ : ℝ).toNNReal x
  have hq : Measurable (Function.uncurry q) := by
    unfold q gaussianPDF gaussianPDFReal Function.uncurry
    fun_prop
  have : IsProbabilityMeasure (gammaMeasure a b) := isProbabilityMeasure_gammaMeasure ha hb
  have hg : Measurable (gammaPDF a b) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  have hpos : ∀ᵐ p ∂gammaMeasure a b, 0 < p := by
    rw [gammaMeasure, ae_withDensity_iff hg]
    filter_upwards [student_t_zero_volume_ae] with p hp hpd
    by_contra! h
    exact hpd (gammaPDF_of_neg (lt_of_le_of_ne h hp))
  change ((gammaMeasure a b).map (fun p => p⁻¹)).bind (studentTNormalVarianceKernel m) = _
  rw [Measure.bind_map (by fun_prop) (Kernel.aemeasurable _)]
  have he : (fun p : ℝ => studentTNormalVarianceKernel m p⁻¹) =ᵐ[gammaMeasure a b]
      likelihoodKernel volume q := by
    filter_upwards [hpos] with p hp
    rw [likelihoodKernel_apply hq]
    exact gaussianReal_of_var_ne_zero _ (by simpa using inv_pos.2 hp)
  rw [Measure.bind_congr_right he]
  change posteriorPredictive (gammaMeasure a b) (likelihoodKernel volume q) = _
  rw [posteriorPredictive_likelihoodKernel hq, studentTLocationScaleLaw]
  congr 1
  funext x
  exact student_t_precision_density ha hb m x

/-- The location scale Student t law has mass one at positive degrees of freedom and scale. -/
theorem isProbabilityMeasure_studentTLocationScaleLaw {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (m : ℝ) : IsProbabilityMeasure (studentTLocationScaleLaw ν m σ) := by
  have := isProbabilityMeasure_gammaMeasure (a := ν / 2) (r := ν * σ ^ 2 / 2)
    (by positivity) (by positivity)
  have : IsProbabilityMeasure (inverseGammaVarianceLaw (ν / 2) (ν * σ ^ 2 / 2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [← student_t_location_scale_mixture hν hσ m, posteriorPredictive]
  infer_instance

end CausalInference
