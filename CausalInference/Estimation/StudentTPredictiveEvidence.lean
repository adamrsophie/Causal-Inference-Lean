/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.VarianceComponentExistence
public import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Marginal likelihood for an unknown Gaussian mean and variance

The reference measure assigns Lebesgue measure to the mean and density `1 / q` to the
positive variance `q`.

## Main definitions

* `normalReferencePrior`, `normalReferenceLikelihood`.

## Main results

* `normal_reference_prior_univ`: the prior has infinite mass.
* `normal_reference_evidence`: the gamma integral for positive scatter.
* `normal_reference_evidence_zero`, `normal_reference_evidence_one` and
  `normal_reference_evidence_eq_top_of_zero_ss`: the divergent cases.
* `normal_reference_evidence_proper_iff`: positive finite mass occurs exactly with at
  least two observations and positive scatter.

## References

* A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin (2013),
  *Bayesian Data Analysis*, third edition, CRC Press, Section 3.2, p. 64, for the reference measure.
-/

@[expose] public section

namespace CausalInference

namespace Estimation

open MeasureTheory ProbabilityTheory MetaAnalysis Set
open scoped ENNReal

/-- The reference prior `dm dq / q` on the mean and positive variance. -/
noncomputable def normalReferencePrior : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod
    ((volume.restrict (Ioi (0 : ℝ))).withDensity fun q => ENNReal.ofReal q⁻¹)

/-- The likelihood of independent Gaussian observations at a common mean and variance. -/
noncomputable def normalReferenceLikelihood {n : ℕ} (y : Fin n → ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (commonEffectLikelihood (fun _ => p.2) p.1 y)

/-- The likelihood is measurable in the mean and variance. -/
theorem normal_reference_likelihood_measurable {n : ℕ} (y : Fin n → ℝ) :
    Measurable (normalReferenceLikelihood y) := by
  unfold normalReferenceLikelihood commonEffectLikelihood
  simp only [gaussianPDFReal_def]
  fun_prop

private theorem normal_reference_prefactor {q : ℝ} (hq : 0 < q) {n : ℕ}
    (hn : 0 < (n : ℝ)) :
    (√(2 * Real.pi * q))⁻¹ ^ n =
      (2 * Real.pi) ^ (-((n : ℝ) - 1) / 2) / √(n : ℝ) *
        q ^ (-((n : ℝ) - 1) / 2) * (√(2 * Real.pi * (q / n)))⁻¹ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpq : 0 < 2 * Real.pi * q := by positivity
  rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
    ← Real.rpow_mul hpq.le]
  rw [show -(1 / 2 : ℝ) * n = -((n : ℝ) - 1) / 2 - 1 / 2 by ring]
  rw [Real.mul_rpow hpi.le hq.le, Real.rpow_sub hpi, Real.rpow_sub hq]
  rw [show 2 * Real.pi * (q / n) = 2 * Real.pi * q / n by ring,
    Real.sqrt_div hpq.le, inv_div, Real.sqrt_mul hpi.le,
    Real.sqrt_eq_rpow (2 * Real.pi), Real.sqrt_eq_rpow q]
  have hsn : √(n : ℝ) ≠ 0 := by positivity
  have hsπ : (2 * Real.pi) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  have hsq : q ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  field_simp

/-- For positive variance, the likelihood factors into a Gaussian density in the mean and a
factor that depends only on the variance and the scatter of the observations. -/
theorem normal_reference_likelihood_factor {n : ℕ} (hn : 1 ≤ n)
    (y : Fin n → ℝ) (m : ℝ) {q : ℝ} (hq : 0 < q) :
    normalReferenceLikelihood y (m, q) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-((n : ℝ) - 1) / 2) / √(n : ℝ) *
        (q ^ (-((n : ℝ) - 1) / 2) * Real.exp (-(regSxx y / 2) / q))) *
      ENNReal.ofReal (gaussianPDFReal (regMean y) (q / n).toNNReal m) := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [normalReferenceLikelihood, commonEffectLikelihood_eq (fun _ => hq), ← ENNReal.ofReal_mul]
  · simp only [gaussianPDFReal_def, Real.coe_toNNReal _ (div_pos hq hn').le,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ivWeight, ← Finset.mul_sum]
    rw [sum_sq_sub_eq_regSxx_add, Fintype.card_fin, normal_reference_prefactor hq hn']
    rw [show -(1 / 2) * (1 / q * (regSxx y + (n : ℝ) * (regMean y - m) ^ 2)) =
      -(regSxx y / 2) / q + -(m - regMean y) ^ 2 / (2 * (q / n)) by
        field_simp
        ring, Real.exp_add]
    congr 1
    ring
  · positivity

/-- Integrating out the mean gives a constant times the positive variance integral. -/
private theorem normal_reference_evidence_reduce {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ) :
    ∫⁻ p, normalReferenceLikelihood y p ∂normalReferencePrior =
      ENNReal.ofReal ((2 * Real.pi) ^ (-((n : ℝ) - 1) / 2) / √(n : ℝ)) *
        ∫⁻ q in Ioi (0 : ℝ),
          ENNReal.ofReal (q ^ (-((n : ℝ) - 1) / 2 - 1) * Real.exp (-(regSxx y / 2) / q)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [normalReferencePrior, lintegral_prod_symm' _ (normal_reference_likelihood_measurable y)]
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by
    exact (normal_reference_likelihood_measurable y).lintegral_prod_left')]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro q hq
  have hq' : 0 < q := hq
  have hv : (q / (n : ℝ)).toNNReal ≠ 0 := by positivity
  change ENNReal.ofReal q⁻¹ * (∫⁻ m, normalReferenceLikelihood y (m, q)) = _
  simp_rw [normal_reference_likelihood_factor hn y _ hq']
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_gaussianPDFReal_eq_one _ hv,
    mul_one, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.rpow_sub_one hq'.ne']
  ring

private theorem normal_reference_reciprocal_integral (a b : ℝ) :
    (∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (-a - 1) * Real.exp (-b / q))) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (a - 1) * Real.exp (-(b * x))) := by
  have himage : (fun x : ℝ => x⁻¹) '' Ioi 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact inv_pos.2 hq
    · intro hx
      exact ⟨x⁻¹, inv_pos.2 hx, inv_inv x⟩
  have hd : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) (Ioi 0) x :=
    fun x hx => (hasDerivAt_inv (mem_Ioi.mp hx).ne').hasDerivWithinAt
  nth_rw 1 [← himage]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd
    (fun _ _ _ _ h => inv_injective h)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_neg, abs_of_nonneg (by positivity),
    ← Real.rpow_natCast x 2, ← Real.rpow_neg hx'.le, ← Real.rpow_neg_eq_inv_rpow,
    ← mul_assoc, ← Real.rpow_add hx', div_inv_eq_mul]
  congr 3 <;> ring

/-- The positive variance integral with shape `a` and scale `b` equals `Γ(a) / b^a`. -/
theorem normal_reference_variance_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (-a - 1) * Real.exp (-b / q))) =
      ENNReal.ofReal (Real.Gamma a / b ^ a) := by
  have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb
  have hni : (∫ x in Ioi (0 : ℝ), x ^ (a - 1) * Real.exp (-(b * x))) ≠ 0 := by
    rw [hi]
    exact (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos ha)).ne'
  rw [normal_reference_reciprocal_integral,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero hni)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using
        mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hx).le _) (Real.exp_pos _).le),
    hi, one_div, Real.inv_rpow hb.le, div_eq_mul_inv, mul_comm]

private theorem normal_reference_variance_integral_zero {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (-a - 1) * Real.exp (-0 / q))) = ∞ := by
  rw [normal_reference_reciprocal_integral]
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
  apply top_unique
  have htop : (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (x ^ (a - 1))) = ∞ := by
    by_contra h
    have hm : Measurable fun x : ℝ => x ^ (a - 1) := by fun_prop
    have hn : ∀ᵐ x ∂volume.restrict (Ioi (1 : ℝ)), 0 ≤ x ^ (a - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _
    have hi := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp h
    have := (integrableOn_Ioi_rpow_iff (s := a - 1) zero_lt_one).mp hi
    linarith
  rw [← htop]
  exact lintegral_mono_set (Ioi_subset_Ioi zero_le_one)

/-- The reference prior has infinite mass. -/
theorem normal_reference_prior_univ : normalReferencePrior univ = ∞ := by
  have h : (∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal q⁻¹) = ∞ := by
    simpa only [neg_zero, zero_div, Real.exp_zero, mul_one, zero_sub, Real.rpow_neg_one] using
      normal_reference_variance_integral_zero (a := 0) le_rfl
  rw [normalReferencePrior, ← univ_prod_univ, Measure.prod_prod,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h, Real.volume_univ]
  simp

/-- The reference prior integral of the likelihood is the stated gamma expression. -/
theorem normal_reference_evidence {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ} (hQ : 0 < regSxx y) :
    ∫⁻ p, normalReferenceLikelihood y p ∂normalReferencePrior =
      ENNReal.ofReal ((2 * Real.pi) ^ (-((n : ℝ) - 1) / 2) *
        Real.Gamma (((n : ℝ) - 1) / 2) / (√(n : ℝ) * (regSxx y / 2) ^ (((n : ℝ) - 1) / 2))) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [normal_reference_evidence_reduce (by omega) y, neg_div,
    normal_reference_variance_integral (show 0 < ((n : ℝ) - 1) / 2 by linarith) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- With zero scatter the integral diverges even after integrating out the mean. -/
theorem normal_reference_evidence_eq_top_of_zero_ss {n : ℕ} (hn : 1 ≤ n) {y : Fin n → ℝ}
    (hQ : regSxx y = 0) : ∫⁻ p, normalReferenceLikelihood y p ∂normalReferencePrior = ∞ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [normal_reference_evidence_reduce hn y, hQ, zero_div, neg_div,
    normal_reference_variance_integral_zero (show 0 ≤ ((n : ℝ) - 1) / 2 by linarith),
    ENNReal.mul_top]
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

/-- The integral of the empty likelihood is the infinite prior mass. -/
theorem normal_reference_evidence_zero (y : Fin 0 → ℝ) :
    ∫⁻ p, normalReferenceLikelihood y p ∂normalReferencePrior = ∞ := by
  simp [normalReferenceLikelihood, commonEffectLikelihood, normal_reference_prior_univ]

/-- A sample of size one has zero scatter and its likelihood has infinite prior integral. -/
theorem normal_reference_evidence_one (y : Fin 1 → ℝ) :
    ∫⁻ p, normalReferenceLikelihood y p ∂normalReferencePrior = ∞ :=
  normal_reference_evidence_eq_top_of_zero_ss le_rfl (by simp [regSxx, regMean])

/-- The likelihood has positive finite integral exactly for at least two observations with
positive scatter. -/
theorem normal_reference_evidence_proper_iff {n : ℕ} (y : Fin n → ℝ) :
    (0 < ∫⁻ p, normalReferenceLikelihood y p ∂normalReferencePrior) ∧
      (∫⁻ p, normalReferenceLikelihood y p ∂normalReferencePrior) < ∞ ↔
        2 ≤ n ∧ 0 < regSxx y := by
  constructor
  · intro h
    have hn : 2 ≤ n := by
      by_contra! hn
      have h' : n = 0 ∨ n = 1 := by omega
      rcases h' with rfl | rfl
      · simp only [normal_reference_evidence_zero, lt_self_iff_false, and_false] at h
      · simp only [normal_reference_evidence_one, lt_self_iff_false, and_false] at h
    refine ⟨hn, ?_⟩
    by_contra! hQ
    have ht := normal_reference_evidence_eq_top_of_zero_ss (by omega)
      (le_antisymm hQ (regSxx_nonneg y))
    exact (ne_of_lt h.2) ht
  · rintro ⟨hn, hQ⟩
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hGamma := Real.Gamma_pos_of_pos (show 0 < ((n : ℝ) - 1) / 2 by linarith)
    rw [normal_reference_evidence hn hQ]
    exact ⟨ENNReal.ofReal_pos.2 (by positivity), ENNReal.ofReal_lt_top⟩

end Estimation

end CausalInference
