/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.WeightedEstimandsTrimmingRule

/-!
# Variance minimization by overlap weighting

The conditional variance functional compares covariate tilts on a common covariate law.
Under a common constant arm variance, the overlap tilt attains its minimum.

## Main definitions and results

* `weightedEffectVariance` is the variance functional with two conditional arm variances.
* `weightedEffectVariance_overlap_min` gives the value of the minimum and the comparison.
* `weightedEffectVariance_indicator` identifies the finite indicator objective.
* `weightedEffectVariance_overlap_le_trimmingObjective` compares all positive-mass sets.

## References

* F. Li, K. L. Morgan and A. M. Zaslavsky (2018), *Balancing Covariates via Propensity Score
  Weighting*, Journal of the American Statistical Association 113, 390 to 400.
-/

@[expose] public section

namespace CausalInference.PointTreatment

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {e h : X → ℝ} {v : ℝ}

/-- The expected conditional variance contribution divided by the squared mean tilt. -/
noncomputable def weightedEffectVariance (ν : Measure X) (e v₁ v₀ h : X → ℝ) : ℝ :=
  (∫ x, h x ^ 2 * (v₁ x / e x + v₀ x / (1 - e x)) ∂ν) / (∫ x, h x ∂ν) ^ 2

private theorem overlap_integrable_pos [IsProbabilityMeasure ν] (he : Measurable e)
    (hp : ∀ᵐ x ∂ν, e x ∈ Ioo (0 : ℝ) 1) :
    Integrable (overlapTilt e) ν ∧ 0 < ∫ x, overlapTilt e x ∂ν := by
  have hi : Integrable (overlapTilt e) ν := by
    refine (integrable_const (1 / 4 : ℝ)).mono'
      (he.mul (measurable_const.sub he)).aestronglyMeasurable ?_
    filter_upwards [hp] with x hx
    have hq : 0 < overlapTilt e x := mul_pos hx.1 (sub_pos.mpr hx.2)
    rw [Real.norm_eq_abs, abs_of_pos hq]
    change e x * (1 - e x) ≤ 1 / 4
    nlinarith [sq_nonneg (e x - 1 / 2)]
  refine ⟨hi, (integral_pos_iff_support_of_nonneg_ae ?_ hi).2 ?_⟩
  · filter_upwards [hp] with x hx
    exact (mul_pos hx.1 (sub_pos.mpr hx.2)).le
  · have hq : ∀ᵐ x ∂ν, x ∈ Function.support (overlapTilt e) := by
      filter_upwards [hp] with x hx
      exact (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
    have hs : Function.support (overlapTilt e) =ᵐ[ν] univ := by
      filter_upwards [hq] with x hx
      simp [hx]
    rw [measure_congr hs, measure_univ]
    exact zero_lt_one

omit [MeasurableSpace X] in
private theorem common_variance_integrand (x : X) (hx : e x ∈ Ioo (0 : ℝ) 1) :
    h x ^ 2 * (v / e x + v / (1 - e x)) = v * (h x ^ 2 / overlapTilt e x) := by
  have h₁ := hx.1.ne'
  have h₀ := (sub_pos.mpr hx.2).ne'
  simp only [overlapTilt]
  field_simp
  ring

private theorem sq_integral_le_overlap
    (hp : ∀ᵐ x ∂ν, e x ∈ Ioo (0 : ℝ) 1) (hh : Integrable h ν)
    (hq : Integrable (overlapTilt e) ν) (hqpos : 0 < ∫ x, overlapTilt e x ∂ν)
    (hi : Integrable (fun x => h x ^ 2 / overlapTilt e x) ν) :
    (∫ x, h x ∂ν) ^ 2 ≤
      (∫ x, h x ^ 2 / overlapTilt e x ∂ν) * (∫ x, overlapTilt e x ∂ν) := by
  let c := (∫ x, h x ∂ν) / (∫ x, overlapTilt e x ∂ν)
  have hnonneg : 0 ≤ ∫ x, h x ^ 2 / overlapTilt e x - 2 * c * h x +
      c ^ 2 * overlapTilt e x ∂ν := by
    apply integral_nonneg_of_ae
    filter_upwards [hp] with x hx
    have hq' : 0 < overlapTilt e x := mul_pos hx.1 (sub_pos.mpr hx.2)
    simpa only [Pi.zero_apply] using (show 0 ≤ h x ^ 2 / overlapTilt e x - 2 * c * h x +
        c ^ 2 * overlapTilt e x from by
      have heq : h x ^ 2 / overlapTilt e x - 2 * c * h x +
          c ^ 2 * overlapTilt e x = (h x - c * overlapTilt e x) ^ 2 / overlapTilt e x := by
        field_simp [hq'.ne']
        ring
      rw [heq]
      exact div_nonneg (sq_nonneg _) hq'.le)
  have hi' : Integrable (fun x => h x ^ 2 / overlapTilt e x - 2 * c * h x) ν :=
    hi.sub (hh.const_mul (2 * c))
  have hq' : Integrable (fun x => c ^ 2 * overlapTilt e x) ν := hq.const_mul (c ^ 2)
  have hh' : Integrable (fun x => 2 * c * h x) ν := hh.const_mul (2 * c)
  rw [integral_add hi' hq', integral_sub hi hh', integral_const_mul,
    integral_const_mul] at hnonneg
  dsimp only [c] at hnonneg
  field_simp [hqpos.ne'] at hnonneg
  nlinarith only [hnonneg]

/-- Cauchy Schwarz gives the minimum at the overlap tilt for any integrable tilt of positive
mean with finite conditional variance contribution. -/
theorem weightedEffectVariance_overlap_min [IsProbabilityMeasure ν]
    (he : Measurable e) (hp : ∀ᵐ x ∂ν, e x ∈ Ioo (0 : ℝ) 1) (hv : 0 ≤ v)
    (hh : Integrable h ν) (hhpos : 0 < ∫ x, h x ∂ν)
    (hi : Integrable (fun x => h x ^ 2 * (v / e x + v / (1 - e x))) ν) :
    weightedEffectVariance ν e (fun _ => v) (fun _ => v) (overlapTilt e) =
      v / (∫ x, overlapTilt e x ∂ν) ∧
    weightedEffectVariance ν e (fun _ => v) (fun _ => v) (overlapTilt e) ≤
      weightedEffectVariance ν e (fun _ => v) (fun _ => v) h := by
  obtain ⟨hq, hqpos⟩ := overlap_integrable_pos he hp
  have hrewrite (g : X → ℝ) :
      weightedEffectVariance ν e (fun _ => v) (fun _ => v) g =
        v * (∫ x, g x ^ 2 / overlapTilt e x ∂ν) / (∫ x, g x ∂ν) ^ 2 := by
    unfold weightedEffectVariance
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hp] with x hx
    exact common_variance_integrand x hx
  have hqcancel : (∫ x, overlapTilt e x ^ 2 / overlapTilt e x ∂ν) =
      ∫ x, overlapTilt e x ∂ν := by
    apply integral_congr_ae
    filter_upwards [hp] with x hx
    have hn : overlapTilt e x ≠ 0 := (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
    field_simp
  have hval := hrewrite (overlapTilt e)
  rw [hqcancel] at hval
  have hmin : weightedEffectVariance ν e (fun _ => v) (fun _ => v) (overlapTilt e) =
      v / (∫ x, overlapTilt e x ∂ν) := by
    rw [hval]
    field_simp
  refine ⟨hmin, ?_⟩
  rw [hmin, hrewrite h]
  rcases hv.eq_or_lt with rfl | hv'
  · simp
  have hi' : Integrable (fun x => h x ^ 2 / overlapTilt e x) ν := by
    apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hv'.ne') _).mp
    apply hi.congr
    filter_upwards [hp] with x hx
    exact common_variance_integrand x hx
  have hcs := sq_integral_le_overlap hp hh hq hqpos hi'
  apply (div_le_div_iff₀ hqpos (sq_pos_of_pos hhpos)).2
  simpa only [mul_assoc, mul_right_comm] using mul_le_mul_of_nonneg_left hcs hv

private theorem indicator_variance_ratio {A : Set X} (hA : MeasurableSet A)
    (hp : ∀ᵐ x ∂ν, e x ∈ Ioo (0 : ℝ) 1) :
    weightedEffectVariance ν e (fun _ => v) (fun _ => v) (A.indicator 1) =
      v * ((∫ x in A, trimmingCost e x ∂ν) / ν.real A ^ 2) := by
  rw [weightedEffectVariance, integral_indicator_one hA, ← mul_div_assoc,
    ← integral_const_mul, ← integral_indicator hA]
  congr 1
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  rw [common_variance_integrand x hx]
  by_cases hm : x ∈ A <;> simp [hm, trimmingCost]

/-- A positive-mass indicator with finite cost has variance equal to the common arm variance
times the trimming objective. -/
theorem weightedEffectVariance_indicator [IsFiniteMeasure ν] {A : Set X}
    (he : ∀ x, e x ∈ Ioo (0 : ℝ) 1) (hv : 0 ≤ v) (hA : MeasurableSet A)
    (hApos : 0 < ν.real A) (hi : IntegrableOn (trimmingCost e) A ν) :
    ENNReal.ofReal (weightedEffectVariance ν e (fun _ => v) (fun _ => v) (A.indicator 1)) =
      ENNReal.ofReal v * trimmingObjective ν e A := by
  rw [indicator_variance_ratio hA (ae_of_all _ he),
    trimmingObjective_eq_of_integrableOn he hApos hi, ENNReal.ofReal_mul hv]

/-- The overlap tilt has variance no greater than the scaled trimming objective of any
positive-mass measurable set, including sets with infinite trimming objective. -/
theorem weightedEffectVariance_overlap_le_trimmingObjective [IsProbabilityMeasure ν]
    {A : Set X} (he : Measurable e) (hp : ∀ x, e x ∈ Ioo (0 : ℝ) 1)
    (hv : 0 ≤ v) (hA : MeasurableSet A) (hApos : 0 < ν.real A) :
    ENNReal.ofReal (weightedEffectVariance ν e (fun _ => v) (fun _ => v) (overlapTilt e)) ≤
      ENNReal.ofReal v * trimmingObjective ν e A := by
  have hpae := ae_of_all ν hp
  have hI : Integrable (A.indicator (1 : X → ℝ)) ν := (integrable_const _).indicator hA
  have hmean : 0 < ∫ x, A.indicator (1 : X → ℝ) x ∂ν :=
    (integral_indicator_one hA).symm ▸ hApos
  by_cases hi : IntegrableOn (trimmingCost e) A ν
  · rw [← weightedEffectVariance_indicator hp hv hA hApos hi]
    apply ENNReal.ofReal_le_ofReal
    refine (weightedEffectVariance_overlap_min he hpae hv hI hmean ?_).2
    apply ((integrable_indicator_iff hA).2 (hi.const_mul v)).congr
    filter_upwards with x
    rw [common_variance_integrand x (hp x)]
    by_cases hm : x ∈ A <;> simp [hm, trimmingCost]
  · rcases hv.eq_or_lt with rfl | hv'
    · simp [weightedEffectVariance]
    have hcost : Measurable (trimmingCost e) :=
      measurable_const.div (he.mul (measurable_const.sub he))
    have hn : ∀ᵐ x ∂ν.restrict A, 0 ≤ trimmingCost e x := by
      refine ae_of_all _ fun x => ?_
      exact one_div_nonneg.mpr (mul_pos (hp x).1 (sub_pos.mpr (hp x).2)).le
    have ht : (∫⁻ x in A, ENNReal.ofReal (trimmingCost e x) ∂ν) = ⊤ := by
      by_contra h
      exact hi ((lintegral_ofReal_ne_top_iff_integrable hcost.aestronglyMeasurable hn).mp h)
    rw [trimmingObjective, ht, ENNReal.top_div, ite_eq_right (by finiteness),
      ENNReal.mul_top (by simpa using hv')]
    exact le_top

end CausalInference.PointTreatment
