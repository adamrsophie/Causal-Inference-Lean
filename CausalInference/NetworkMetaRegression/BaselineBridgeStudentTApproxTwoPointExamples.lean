/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.BaselineBridgeStudentTApprox
public import CausalInference.Estimation.StudentTMomentMatchLikelihood
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A two point baseline variance posterior

## Main definitions

* `baselineTwoPointVariance`: variance one with probability eight ninths and variance ten
  with probability one ninth.

## Main results

* `baseline_two_point_moment_match`: the predictive variance is two and kurtosis is nine.
  The matching Student t parameters are five degrees of freedom and scale `√(6 / 5)`.
* `baseline_two_point_not_student_t`: the predictive law is not a Student t law.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089, Section 2.2.1.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory MetaAnalysis Estimation
open scoped ENNReal NNReal ProbabilityTheory

/-- Variance one with probability eight ninths and variance ten with probability one ninth. -/
noncomputable def baselineTwoPointVariance : Measure ℝ :=
  ENNReal.ofReal (8 / 9) • Measure.dirac 1 + ENNReal.ofReal (1 / 9) • Measure.dirac 10

instance : IsProbabilityMeasure baselineTwoPointVariance := by
  constructor
  simp only [baselineTwoPointVariance, add_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem two_point_ae_pos : ∀ᵐ q ∂baselineTwoPointVariance, 0 < q := by
  rw [baselineTwoPointVariance, ae_add_measure_iff,
    Measure.ae_ennreal_smul_measure_iff (by positivity),
    Measure.ae_ennreal_smul_measure_iff (by positivity),
    ae_dirac_eq, ae_dirac_eq]
  norm_num

private theorem two_point_sq_integrable : Integrable (fun q => q ^ 2) baselineTwoPointVariance := by
  rw [baselineTwoPointVariance, integrable_add_measure,
    integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top,
    integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top]
  exact ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩

private theorem two_point_integral (f : ℝ → ℝ) :
    (∫ q, f q ∂baselineTwoPointVariance) = (8 / 9) * f 1 + (1 / 9) * f 10 := by
  rw [baselineTwoPointVariance, integral_add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  rfl

private theorem two_point_predictive_mixture :
    posteriorPredictive (baselineConditionalMeanPosterior baselineTwoPointVariance 0 0)
        normalReferenceNewObservationKernel =
      posteriorPredictive baselineTwoPointVariance (studentTNormalVarianceKernel 0) := by
  simpa [Measure.map_id'] using baseline_predictive_conditional_mean_mixture
    (c := 0) (k := 0) baselineTwoPointVariance le_rfl two_point_ae_pos

private theorem two_point_stats :
    let P := posteriorPredictive (baselineConditionalMeanPosterior baselineTwoPointVariance 0 0)
      normalReferenceNewObservationKernel
    (∫ x, x ∂P) = 0 ∧ Var[id; P] = 2 ∧ Integrable (fun x => x ^ 4) P ∧
      (∫ x, x ^ 4 ∂P) = 36 ∧ lawKurtosis P = 9 := by
  dsimp only
  rw [two_point_predictive_mixture]
  obtain ⟨_, hm, hv, _, hI, h₄⟩ := normal_variance_mixture_moments baselineTwoPointVariance 0
    two_point_ae_pos two_point_sq_integrable
  have hK := (normal_variance_mixture_kurtosis baselineTwoPointVariance 0
    two_point_ae_pos two_point_sq_integrable).1
  rw [hm] at h₄
  norm_num [two_point_integral] at hv hI h₄ hK
  exact ⟨hm, hv, hI, h₄, hK⟩

/-- The two point variance posterior gives predictive fourth central moment 36.
The unique variance and kurtosis match has five degrees of freedom and scale `√(6 / 5)`. -/
theorem baseline_two_point_moment_match :
    let P := posteriorPredictive (baselineConditionalMeanPosterior baselineTwoPointVariance 0 0)
      normalReferenceNewObservationKernel
    (∫ x, x ∂P) = 0 ∧ Var[id; P] = 2 ∧ (∫ x, x ^ 4 ∂P) = 36 ∧ lawKurtosis P = 9 ∧
      ∀ p : ℝ × ℝ, (4 < p.1 ∧ 0 < p.2 ∧
        Var[id; studentTLocationScaleLaw p.1 0 p.2] = Var[id; P] ∧
        lawKurtosis (studentTLocationScaleLaw p.1 0 p.2) = lawKurtosis P) ↔
        p = (5, √(6 / 5)) := by
  intro P
  obtain ⟨hm, hV, _, h₄, hK⟩ := two_point_stats
  have hn : ¬ ∃ a : ℝ, ∀ᵐ q ∂baselineTwoPointVariance, q = a := by
    rintro ⟨a, ha⟩
    rw [baselineTwoPointVariance, ae_add_measure_iff,
      Measure.ae_ennreal_smul_measure_iff (by positivity),
      Measure.ae_ennreal_smul_measure_iff (by positivity),
      ae_dirac_eq, ae_dirac_eq] at ha
    have h₁ : (1 : ℝ) = a := ha.1
    have h₂ : (10 : ℝ) = a := ha.2
    linarith
  have hex := ((baseline_predictive_moment_match_iff (c := 0) baselineTwoPointVariance
    (k := 0) le_rfl two_point_ae_pos).2 ⟨two_point_sq_integrable, hn⟩).2
  obtain ⟨p, hp, huni⟩ := hex
  have heq : p = (5, √(6 / 5)) := by
    have hp' : 4 < p.1 ∧ 0 < p.2 ∧ Var[id; studentTLocationScaleLaw p.1 0 p.2] = 2 ∧
        lawKurtosis (studentTLocationScaleLaw p.1 0 p.2) = 9 := by simpa only [hV, hK] using hp
    obtain ⟨_, hν, hσ⟩ := (student_t_moment_match_iff 0 (by norm_num)).1 hp'
    have hν' : studentTMomentMatchDF 9 = 5 := by norm_num [studentTMomentMatchDF]
    apply Prod.ext
    · exact hν.trans hν'
    · rw [hσ, studentTMomentMatchScale, hν']
      change √((2 : ℝ) * (5 - 2) / 5) = √(6 / 5)
      congr 1
      norm_num
  refine ⟨hm, hV, h₄, hK, fun q => ⟨fun hq => (huni q hq).trans heq, ?_⟩⟩
  intro hq
  rw [hq, ← heq]
  exact hp

private noncomputable def twoPointPDF (x : ℝ) : ℝ :=
  (8 / 9) * gaussianPDFReal 0 1 x + (1 / 9) * gaussianPDFReal 0 10 x

private theorem two_point_predictive_density :
    posteriorPredictive baselineTwoPointVariance (studentTNormalVarianceKernel 0) =
      volume.withDensity (fun x => ENNReal.ofReal (twoPointPDF x)) := by
  have hbind : posteriorPredictive baselineTwoPointVariance (studentTNormalVarianceKernel 0) =
      ENNReal.ofReal (8 / 9) • gaussianReal 0 1 + ENNReal.ofReal (1 / 9) • gaussianReal 0 10 := by
    ext s hs
    rw [posteriorPredictive, Measure.bind_apply hs (Kernel.aemeasurable _),
      baselineTwoPointVariance,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac, add_apply, smul_apply, smul_apply]
    change ENNReal.ofReal (8 / 9) * gaussianReal 0 (1 : ℝ).toNNReal s +
      ENNReal.ofReal (1 / 9) * gaussianReal 0 (10 : ℝ).toNNReal s = _
    norm_num
  rw [hbind, gaussianReal_of_var_ne_zero _ (by norm_num),
    gaussianReal_of_var_ne_zero _ (by norm_num)]
  have hm (q : ℝ≥0) : Measurable (gaussianPDF 0 q) :=
    ENNReal.measurable_ofReal.comp (measurable_gaussianPDFReal _ _)
  have hsm : Measurable (ENNReal.ofReal (1 / 9) • gaussianPDF 0 10) :=
    measurable_const.mul (hm 10)
  rw [← withDensity_smul _ (hm _), ← withDensity_smul _ (hm _),
    ← withDensity_add_right _ hsm]
  congr 1
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gaussianPDF, twoPointPDF]
  rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _))
    (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _)),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8 / 9),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 9)]

private theorem two_point_pdf_gt_matched_pdf :
    studentTLocationScalePDFReal 5 0 (√(6 / 5)) 0 < twoPointPDF 0 := by
  let S := √(2 * Real.pi)
  have hS : 0 < S := by unfold S; positivity
  have hs : √(6 / 5 : ℝ) ^ 2 = 6 / 5 := Real.sq_sqrt (by norm_num)
  have hG : Real.Gamma (5 / 2) = (3 / 4) * √Real.pi := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hG₃ : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hp : (3 : ℝ) ^ (5 / 2 : ℝ) = 9 * √3 := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_two, ← Real.sqrt_eq_rpow]
    norm_num
  have ht : studentTLocationScalePDFReal 5 0 (√(6 / 5)) 0 * S =
      8 / (3 * √3 * √Real.pi) := by
    unfold studentTLocationScalePDFReal
    dsimp only
    rw [hs]
    have hnum : (5 : ℝ) * (6 / 5) / 2 = 3 := by norm_num
    rw [hnum]
    norm_num only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero]
    rw [hG, hG₃, hp]
    change 9 * √3 / ((3 / 4) * √Real.pi) / S * (2 / 27) * S = _
    field_simp [hS.ne', show √Real.pi ≠ 0 by positivity, show √(3 : ℝ) ≠ 0 by positivity]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hlt : (8 : ℝ) / (3 * √3 * √Real.pi) < 8 / 9 := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 3) Real.pi_gt_three
    have h3 : (3 : ℝ) < √3 * √Real.pi := by
      calc
        3 = √(3 : ℝ) * √3 := by rw [← sq, Real.sq_sqrt (by norm_num)]
        _ < _ := mul_lt_mul_of_pos_left h (by positivity)
    apply div_lt_div_of_pos_left (by norm_num) (by norm_num)
    linarith
  have hg : gaussianPDFReal 0 1 0 = S⁻¹ := by
    unfold gaussianPDFReal S
    norm_num
  have hgp : 0 < gaussianPDFReal 0 10 0 := gaussianPDFReal_pos 0 10 0 (by norm_num)
  have hmix : (8 / 9 : ℝ) < twoPointPDF 0 * S := by
    unfold twoPointPDF
    rw [hg, add_mul, mul_assoc, inv_mul_cancel₀ hS.ne', mul_one]
    have : 0 < (1 / 9 : ℝ) * gaussianPDFReal 0 10 0 * S := by positivity
    linarith
  exact lt_of_mul_lt_mul_right (ht ▸ (hlt.trans hmix)) hS.le

/-- The two point variance posterior yields no Student t predictive law at any positive
degrees of freedom and scale. -/
theorem baseline_two_point_not_student_t {ν m σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) :
    posteriorPredictive (baselineConditionalMeanPosterior baselineTwoPointVariance 0 0)
      normalReferenceNewObservationKernel ≠ studentTLocationScaleLaw ν m σ := by
  intro he
  obtain ⟨hm, hV, hI, _, hK⟩ := two_point_stats
  rw [he] at hm hV hI hK
  have hν₄ : 4 < ν := by
    by_contra! hu
    have hfin := (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun _ => by positivity)).2 hI
    exact hfin (by simpa only [sub_zero] using
      lintegral_fourth_studentTLocationScaleLaw_eq_top hν hu hσ m 0)
  have hm' := (fourth_central_moment_studentTLocationScaleLaw hν₄ hσ m).1
  rw [hm] at hm'
  subst m
  obtain ⟨_, hν', hσ'⟩ := (student_t_moment_match_iff 0 (by norm_num)).1 ⟨hν₄, hσ, hV, hK⟩
  rw [studentTMomentMatchDF] at hν'
  norm_num at hν'
  rw [studentTMomentMatchScale, studentTMomentMatchDF] at hσ'
  norm_num at hσ'
  have hscale : σ = √(6 / 5) := by
    simpa [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 6)] using hσ'
  subst ν
  clear hσ'
  subst σ
  rw [two_point_predictive_mixture, two_point_predictive_density, studentTLocationScaleLaw] at he
  have hg : Continuous twoPointPDF := by unfold twoPointPDF gaussianPDFReal; fun_prop
  have ht := student_t_location_scale_pdf_continuous (ν := 5) (σ := √(6 / 5))
    (by norm_num) (by positivity) 0
  have hmass : (∫⁻ x, ENNReal.ofReal (twoPointPDF x)) ≠ ∞ := by
    have := isProbabilityMeasure_studentTLocationScaleLaw (ν := 5) (σ := √(6 / 5))
      (by norm_num) (by positivity) 0
    have hu := measure_univ (μ := studentTLocationScaleLaw 5 0 (√(6 / 5)))
    rw [studentTLocationScaleLaw, ← he, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hu
    exact hu.trans_ne ENNReal.one_ne_top
  have h := (withDensity_eq_iff hg.measurable.ennreal_ofReal.aemeasurable
    ht.measurable.ennreal_ofReal.aemeasurable hmass).1 he
  have hae : twoPointPDF =ᵐ[volume] studentTLocationScalePDFReal 5 0 (√(6 / 5)) := by
    filter_upwards [h] with x hx
    have hnn : 0 ≤ twoPointPDF x := add_nonneg
      (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 x))
      (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 10 x))
    exact (ENNReal.ofReal_eq_ofReal_iff hnn
      (student_t_location_scale_pdf_pos (by norm_num) (by positivity) 0 x).le).1 hx
  have hzero := congrFun (Measure.eq_of_ae_eq hae hg ht) 0
  exact (ne_of_lt two_point_pdf_gt_matched_pdf) hzero.symm

example :
    posteriorPredictive (baselineConditionalMeanPosterior baselineTwoPointVariance 0 0)
      normalReferenceNewObservationKernel ≠ studentTLocationScaleLaw 5 0 (√(6 / 5)) :=
  baseline_two_point_not_student_t (by norm_num) (by positivity)

end CausalInference.NetworkMetaRegression
