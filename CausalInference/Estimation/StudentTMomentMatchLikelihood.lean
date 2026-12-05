/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.StudentTLocationScale
public import CausalInference.Estimation.KullbackLeibler
public import CausalInference.Estimation.MaximumLikelihood

/-!
# Population likelihood for location and scale Student t laws

## Main definitions

* `studentTLocationScaleFamily`: the dominated Student t family.

## Main results

* `student_t_location_scale_identifiable`: identification of all three parameters.
* `student_t_population_likelihood`: finite divergence and unique maximization of expected
  log density when the predictive law is in the family.

## References

* S. Kullback and R. A. Leibler (1951), *On information and sufficiency*,
  Annals of Mathematical Statistics 22(1), pp. 79 to 86, for the divergence.
-/

@[expose] public section

namespace CausalInference.Estimation

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

private noncomputable def tRate (ν σ : ℝ) : ℝ := ν * σ ^ 2 / 2

private noncomputable def tBase (b m x : ℝ) : ℝ := b + (x - m) ^ 2 / 2

private noncomputable def tFactor (ν σ : ℝ) : ℝ :=
  (tRate ν σ) ^ (ν / 2) / Real.Gamma (ν / 2) / √(2 * Real.pi) *
    Real.Gamma (ν / 2 + 1 / 2)

private theorem t_rate_pos {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) : 0 < tRate ν σ := by
  unfold tRate
  positivity

private theorem t_base_pos {b : ℝ} (hb : 0 < b) (m x : ℝ) : 0 < tBase b m x := by
  unfold tBase
  positivity

private theorem t_factor_pos {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) : 0 < tFactor ν σ := by
  have := t_rate_pos hν hσ
  unfold tFactor
  positivity

private theorem t_pdf_form (ν m σ x : ℝ) :
    studentTLocationScalePDFReal ν m σ x =
      tFactor ν σ / tBase (tRate ν σ) m x ^ (ν / 2 + 1 / 2) := by
  unfold studentTLocationScalePDFReal tFactor tBase tRate
  ring

/-- The Student t density is strictly positive at every real observation. -/
theorem student_t_location_scale_pdf_pos {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (m x : ℝ) :
    0 < studentTLocationScalePDFReal ν m σ x := by
  rw [t_pdf_form]
  exact div_pos (t_factor_pos hν hσ) (Real.rpow_pos_of_pos
    (t_base_pos (t_rate_pos hν hσ) m x) _)

/-- The Student t density is continuous in its observation. -/
theorem student_t_location_scale_pdf_continuous {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (m : ℝ) :
    Continuous (studentTLocationScalePDFReal ν m σ) := by
  change Continuous (fun x => studentTLocationScalePDFReal ν m σ x)
  simp_rw [t_pdf_form]
  have hb (x : ℝ) := t_base_pos (t_rate_pos hν hσ) m x
  have hc : Continuous (tBase (tRate ν σ) m) := by unfold tBase; fun_prop
  exact continuous_const.div (hc.rpow_const fun x => Or.inl (hb x).ne')
    (fun x => (Real.rpow_pos_of_pos (hb x) _).ne')

/-- The Student t density is integrable with unit integral. -/
theorem student_t_location_scale_pdf_normalized {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (m : ℝ) :
    Integrable (studentTLocationScalePDFReal ν m σ) volume ∧
      (∫ x, studentTLocationScalePDFReal ν m σ x) = 1 := by
  have : IsProbabilityMeasure (studentTLocationScaleLaw ν m σ) :=
    isProbabilityMeasure_studentTLocationScaleLaw hν hσ m
  have h := measure_univ (μ := studentTLocationScaleLaw ν m σ)
  rw [studentTLocationScaleLaw, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h
  have hm := (student_t_location_scale_pdf_continuous hν hσ m).aestronglyMeasurable (μ := volume)
  have hn := ae_of_all volume fun x => (student_t_location_scale_pdf_pos hν hσ m x).le
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm hn).1 (h.trans_ne ENNReal.one_ne_top)
  exact ⟨hi, by rw [integral_eq_lintegral_of_nonneg_ae hn hm, h, ENNReal.toReal_one]⟩

/-- The parameter consists of degrees of freedom, location and scale, in that order. -/
noncomputable def studentTLocationScaleFamily : ParametricFamily (ℝ × ℝ × ℝ) ℝ where
  ν := volume
  Θ := {θ | 0 < θ.1 ∧ 0 < θ.2.2}
  density θ := studentTLocationScalePDFReal θ.1 θ.2.1 θ.2.2
  measurable_density θ := by unfold studentTLocationScalePDFReal; fun_prop
  density_nonneg θ hθ x := (student_t_location_scale_pdf_pos hθ.1 hθ.2 _ x).le
  integrable_density θ hθ := (student_t_location_scale_pdf_normalized hθ.1 hθ.2 θ.2.1).1
  integral_density θ hθ := (student_t_location_scale_pdf_normalized hθ.1 hθ.2 θ.2.1).2

instance : SigmaFinite studentTLocationScaleFamily.ν := by
  change SigmaFinite (volume : Measure ℝ)
  infer_instance

private theorem t_pdf_mode {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (m x : ℝ) (hx : x ≠ m) :
    studentTLocationScalePDFReal ν m σ x < studentTLocationScalePDFReal ν m σ m := by
  rw [t_pdf_form, t_pdf_form]
  refine div_lt_div_of_pos_left (t_factor_pos hν hσ)
    (Real.rpow_pos_of_pos (t_base_pos (t_rate_pos hν hσ) m m) _) ?_
  apply Real.rpow_lt_rpow (t_base_pos (t_rate_pos hν hσ) m m).le _ (by positivity)
  unfold tBase
  have hsq : 0 < (x - m) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero]
  linarith

private theorem t_log_pdf_form {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (m x : ℝ) :
    Real.log (studentTLocationScalePDFReal ν m σ x) =
      Real.log (tFactor ν σ) - (ν / 2 + 1 / 2) * Real.log (tBase (tRate ν σ) m x) := by
  have hb := t_base_pos (t_rate_pos hν hσ) m x
  rw [t_pdf_form, Real.log_div (t_factor_pos hν hσ).ne' (Real.rpow_pos_of_pos hb _).ne',
    Real.log_rpow hb]

private theorem t_log_pdf_deriv {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (m x : ℝ) :
    deriv (fun y => Real.log (studentTLocationScalePDFReal ν m σ y)) x =
      -((ν / 2 + 1 / 2) * (x - m)) / tBase (tRate ν σ) m x := by
  simp_rw [t_log_pdf_form hν hσ]
  have hd : HasDerivAt (tBase (tRate ν σ) m) (x - m) x := by
    convert ((((hasDerivAt_id x).sub_const m).pow 2).div_const 2).const_add (tRate ν σ) using 1
    · funext y
      simp [tBase, div_eq_mul_inv]
    · norm_num [id_eq]
  have h := ((hd.log (t_base_pos (t_rate_pos hν hσ) m x).ne').const_mul
    (ν / 2 + 1 / 2)).const_sub (Real.log (tFactor ν σ))
  rw [h.deriv]
  ring

private theorem t_pdf_parameter_eq {ν m σ ν' m' σ' : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hν' : 0 < ν') (hσ' : 0 < σ')
    (he : studentTLocationScalePDFReal ν m σ = studentTLocationScalePDFReal ν' m' σ') :
    (ν, m, σ) = (ν', m', σ') := by
  have hm : m = m' := by
    by_contra hn
    have h₁ := t_pdf_mode hν hσ m m' (Ne.symm hn)
    have h₂ := t_pdf_mode hν' hσ' m' m hn
    rw [he] at h₁
    exact (not_lt_of_ge h₂.le) h₁
  subst m'
  let b := tRate ν σ
  let b' := tRate ν' σ'
  let u := ν / 2 + 1 / 2
  let u' := ν' / 2 + 1 / 2
  have hlog : (fun x => Real.log (studentTLocationScalePDFReal ν m σ x)) =
      fun x => Real.log (studentTLocationScalePDFReal ν' m σ' x) := by rw [he]
  have hmul (s : ℝ) (hs : s ≠ 0) : u * (b' + s ^ 2 / 2) = u' * (b + s ^ 2 / 2) := by
    have hh := congrFun (congrArg deriv hlog) (m + s)
    rw [t_log_pdf_deriv hν hσ, t_log_pdf_deriv hν' hσ'] at hh
    change -(u * (m + s - m)) / (b + (m + s - m) ^ 2 / 2) =
      -(u' * (m + s - m)) / (b' + (m + s - m) ^ 2 / 2) at hh
    rw [show (m + s) - m = s by ring] at hh
    have hB : 0 < b + s ^ 2 / 2 := add_pos_of_pos_of_nonneg (t_rate_pos hν hσ) (by positivity)
    have hB' : 0 < b' + s ^ 2 / 2 := add_pos_of_pos_of_nonneg (t_rate_pos hν' hσ') (by positivity)
    have key := (div_eq_div_iff hB.ne' hB'.ne').1 hh
    apply mul_left_cancel₀ hs
    linear_combination -key
  have h₁ := hmul 1 (by norm_num)
  have h₂ := hmul 2 (by norm_num)
  have hu' : (3 / 2 : ℝ) * u = (3 / 2 : ℝ) * u' := by
    linear_combination h₂ - h₁
  have hu : u = u' := by linarith
  have hνeq : ν = ν' := by dsimp only [u, u'] at hu; linarith
  have hu₀ : 0 < u := by unfold u; positivity
  rw [← hu] at h₁
  have hb : b' = b := by
    linarith [mul_left_cancel₀ hu₀.ne' h₁]
  have hσeq : σ = σ' := by
    dsimp only [b, b', tRate] at hb
    rw [← hνeq] at hb
    have heq : σ' ^ 2 = σ ^ 2 := by
      apply mul_left_cancel₀ hν.ne'
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
    · exact h.symm
    · linarith
  rw [hνeq, hσeq]

/-- Equality of Student t laws identifies degrees of freedom, location and positive scale. -/
theorem student_t_location_scale_identifiable :
    PointIdentified studentTLocationScaleFamily.Θ studentTLocationScaleFamily.law id := by
  rw [ParametricFamily.pointIdentified_law_iff]
  rintro ⟨ν, m, σ⟩ ⟨hν, hσ⟩ ⟨ν', m', σ'⟩ ⟨hν', hσ'⟩ h
  change studentTLocationScalePDFReal ν m σ =ᵐ[volume]
    studentTLocationScalePDFReal ν' m' σ' at h
  exact t_pdf_parameter_eq hν hσ hν' hσ'
    (Measure.eq_of_ae_eq h (student_t_location_scale_pdf_continuous hν hσ m)
      (student_t_location_scale_pdf_continuous hν' hσ' m'))

private theorem t_base_power_integrable {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (m : ℝ) :
    Integrable (fun x => tBase (tRate ν σ) m x ^ (ν / 4)) (studentTLocationScaleLaw ν m σ) := by
  let b := tRate ν σ
  let ν' := ν / 2
  let σ' := √(2 * b / ν')
  have hb : 0 < b := t_rate_pos hν hσ
  have hν' : 0 < ν' := by unfold ν'; positivity
  have hσ' : 0 < σ' := by unfold σ'; positivity
  have hb' : tRate ν' σ' = b := by
    rw [tRate, show σ' ^ 2 = (2 * b / ν') by
      exact Real.sq_sqrt (by positivity)]
    field_simp [hν'.ne']
  have hΘ : (ν, m, σ) ∈ studentTLocationScaleFamily.Θ := ⟨hν, hσ⟩
  change Integrable _ (studentTLocationScaleFamily.law (ν, m, σ))
  rw [ParametricFamily.integrable_law_iff hΘ]
  have hI := ((student_t_location_scale_pdf_normalized hν' hσ' m).1).const_mul
    (tFactor ν σ / tFactor ν' σ')
  apply hI.congr
  filter_upwards with x
  have hbx := t_base_pos hb m x
  change tFactor ν σ / tFactor ν' σ' * studentTLocationScalePDFReal ν' m σ' x =
    studentTLocationScalePDFReal ν m σ x * tBase b m x ^ (ν / 4)
  rw [t_pdf_form ν', t_pdf_form ν, hb']
  change tFactor ν σ / tFactor ν' σ' * (tFactor ν' σ' / tBase b m x ^ (ν' / 2 + 1 / 2)) =
    tFactor ν σ / tBase b m x ^ (ν / 2 + 1 / 2) * tBase b m x ^ (ν / 4)
  have he : ν / 4 - (ν / 2 + 1 / 2) = -(ν' / 2 + 1 / 2) := by unfold ν'; ring
  have hp : tBase b m x ^ (ν / 4) / tBase b m x ^ (ν / 2 + 1 / 2) =
      (tBase b m x ^ (ν' / 2 + 1 / 2))⁻¹ := by
    rw [← Real.rpow_sub hbx, he, Real.rpow_neg hbx.le]
  rw [show tFactor ν σ / tBase b m x ^ (ν / 2 + 1 / 2) * tBase b m x ^ (ν / 4) =
    tFactor ν σ * (tBase b m x ^ (ν / 4) / tBase b m x ^ (ν / 2 + 1 / 2)) by ring, hp]
  field_simp [(t_factor_pos hν' hσ').ne',
    (Real.rpow_pos_of_pos hbx (ν' / 2 + 1 / 2)).ne']

private theorem t_log_base_integrable {ν σ ν' σ' : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hν' : 0 < ν') (hσ' : 0 < σ') (m m' : ℝ) :
    Integrable (fun x => Real.log (tBase (tRate ν' σ') m' x)) (studentTLocationScaleLaw ν m σ) := by
  let b := tRate ν σ
  let b' := tRate ν' σ'
  let r := ν / 4
  let D := 2 + (b' + (m - m') ^ 2) / b
  have hb : 0 < b := t_rate_pos hν hσ
  have hb' : 0 < b' := t_rate_pos hν' hσ'
  have hr : 0 < r := by unfold r; positivity
  have hD₂ : 2 ≤ D := le_add_of_nonneg_right (by positivity)
  have hD : 0 < D := by linarith
  have : IsProbabilityMeasure (studentTLocationScaleLaw ν m σ) :=
    isProbabilityMeasure_studentTLocationScaleLaw hν hσ m
  have hI : Integrable (fun x => |Real.log b'| + |Real.log D| + (tBase b m x ^ r) / r)
      (studentTLocationScaleLaw ν m σ) :=
    (integrable_const _).add ((t_base_power_integrable hν hσ m).div_const r)
  have hm : Measurable (tBase b' m') := by unfold tBase; fun_prop
  refine hI.mono' hm.log.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hL : b' ≤ tBase b' m' x := by unfold tBase; linarith [sq_nonneg (x - m')]
  have hU : tBase b' m' x ≤ D * tBase b m x := by
    have hDb : D * b = 2 * b + b' + (m - m') ^ 2 := by
      unfold D
      field_simp [hb.ne']
      ring
    unfold tBase
    rw [mul_add, hDb]
    have hsq := mul_nonneg (show 0 ≤ D - 2 by linarith) (sq_nonneg (x - m))
    nlinarith [sq_nonneg ((x - m) - (m - m'))]
  have hlogL := Real.log_le_log hb' hL
  have hlogU := Real.log_le_log (t_base_pos hb' m' x) hU
  rw [Real.log_mul hD.ne' (t_base_pos hb m x).ne'] at hlogU
  rw [Real.norm_eq_abs, abs_le]
  have hlog := Real.log_le_rpow_div (t_base_pos hb m x).le hr
  have hterm : 0 ≤ tBase b m x ^ r / r := by
    exact div_nonneg (Real.rpow_nonneg (t_base_pos hb m x).le _) hr.le
  constructor
  · linarith [neg_abs_le (Real.log b'), abs_nonneg (Real.log D)]
  · linarith [le_abs_self (Real.log D), abs_nonneg (Real.log b')]

private theorem t_integrable_logLik {θ θ' : ℝ × ℝ × ℝ}
    (hθ : θ ∈ studentTLocationScaleFamily.Θ) (hθ' : θ' ∈ studentTLocationScaleFamily.Θ) :
    Integrable (studentTLocationScaleFamily.logLik θ') (studentTLocationScaleFamily.law θ) := by
  have : IsProbabilityMeasure (studentTLocationScaleLaw θ.1 θ.2.1 θ.2.2) :=
    isProbabilityMeasure_studentTLocationScaleLaw hθ.1 hθ.2 θ.2.1
  have hI := t_log_base_integrable hθ.1 hθ.2 hθ'.1 hθ'.2 θ.2.1 θ'.2.1
  have hi := (integrable_const (Real.log (tFactor θ'.1 θ'.2.2))).sub
    (hI.const_mul (θ'.1 / 2 + 1 / 2))
  exact hi.congr (ae_of_all _ fun x => (t_log_pdf_form hθ'.1 hθ'.2 θ'.2.1 x).symm)

/-- For a predictive law in the Student t family, cross log densities are integrable.
The loss relative to the true parameter equals finite Kullback-Leibler divergence, and the
true parameter is the unique maximizer of expected log density. -/
theorem student_t_population_likelihood {θ₀ θ : ℝ × ℝ × ℝ}
    (h₀ : θ₀ ∈ studentTLocationScaleFamily.Θ) (hθ : θ ∈ studentTLocationScaleFamily.Θ) :
    let F := studentTLocationScaleFamily
    let P := F.law θ₀
    let L := fun p => ∫ x, F.logLik p x ∂P
    Integrable (F.logLik θ) P ∧ klDiv P (F.law θ) ≠ ∞ ∧
      (klDiv P (F.law θ)).toReal = L θ₀ - L θ ∧
      L θ ≤ L θ₀ ∧ (L θ = L θ₀ ↔ θ = θ₀) := by
  intro F P L
  have hp : ∀ᵐ x ∂volume, 0 < F.density θ x :=
    ae_of_all _ fun x => student_t_location_scale_pdf_pos hθ.1 hθ.2 θ.2.1 x
  have hi₀ := t_integrable_logLik h₀ h₀
  have hi := t_integrable_logLik h₀ hθ
  obtain ⟨hfin, hdiv⟩ := ParametricFamily.toReal_klDiv_law h₀ hθ hp hi₀ hi
  obtain ⟨hle, he⟩ := ParametricFamily.integral_logLik_le h₀ hθ
    (ParametricFamily.ae_law_of_ae (F := studentTLocationScaleFamily) hp) hi₀ hi
  refine ⟨hi, hfin, hdiv, hle, ?_⟩
  exact ⟨fun h => student_t_location_scale_identifiable θ hθ θ₀ h₀ (he h),
    fun h => congrArg L h⟩

end CausalInference.Estimation
