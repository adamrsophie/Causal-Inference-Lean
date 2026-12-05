/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.StudentTPredictiveEvidence
public import CausalInference.Estimation.StudentTLocationScale

/-!
# The Gaussian reference posterior

## Main definitions

* `normalReferencePosterior`, `normalReferenceMeanKernel`.

## Main results

* `inverse_gamma_variance_withDensity`: the inverse gamma density on positive variances.
* `isProbabilityMeasure_normalReferencePosterior`: the reference posterior is proper.
* `normal_reference_posterior_eq_compProd`: the joint posterior factors into the inverse
  gamma variance law and the conditional Gaussian mean law.
* `normal_reference_posterior_snd`: the marginal posterior law of the variance.

## References

* A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin (2013),
  *Bayesian Data Analysis*, third edition, CRC Press, Section 3.2, p. 65.
-/

@[expose] public section

namespace CausalInference.Estimation

open MeasureTheory ProbabilityTheory MetaAnalysis Set
open scoped ENNReal ProbabilityTheory

/-- The inverse gamma variance law has the reciprocal gamma density on positive variances. -/
theorem inverse_gamma_variance_withDensity (a b : ℝ) :
    inverseGammaVarianceLaw a b =
      (volume.restrict (Ioi (0 : ℝ))).withDensity fun q =>
        ENNReal.ofReal (b ^ a / Real.Gamma a * (q ^ (-a - 1) * Real.exp (-b / q))) := by
  ext s hs
  rw [inverseGammaVarianceLaw, Measure.map_apply measurable_inv hs, gammaMeasure,
    withDensity_apply _ (hs.preimage measurable_inv), withDensity_apply _ hs,
    Measure.restrict_restrict hs]
  have hrestrict : (∫⁻ x in (fun q : ℝ => q⁻¹) ⁻¹' s, gammaPDF a b x) =
      ∫⁻ x in (fun q : ℝ => q⁻¹) ⁻¹' s ∩ Ioi 0, gammaPDF a b x := by
    rw [← Measure.restrict_restrict (hs.preimage measurable_inv),
      Measure.restrict_comm (hs.preimage measurable_inv), ← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr_ae
    have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae h0] with x hx
    by_cases hx' : 0 < x
    · exact (Set.indicator_of_mem hx' _).symm
    · rw [gammaPDF_of_neg (lt_of_le_of_ne (le_of_not_gt hx') hx),
        Set.indicator_of_notMem hx']
  have himage : (fun q : ℝ => q⁻¹) '' (s ∩ Ioi 0) = (fun x : ℝ => x⁻¹) ⁻¹' s ∩ Ioi 0 := by
    ext x
    constructor
    · rintro ⟨q, ⟨hqs, hq⟩, rfl⟩
      exact ⟨by simpa using hqs, inv_pos.2 hq⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨x⁻¹, ⟨hx, inv_pos.2 hx'⟩, inv_inv _⟩
  have hd : ∀ x ∈ s ∩ Ioi (0 : ℝ),
      HasDerivWithinAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) (s ∩ Ioi 0) x :=
    fun x hx => (hasDerivAt_inv (mem_Ioi.mp hx.2).ne').hasDerivWithinAt
  rw [hrestrict, ← himage,
    lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ioi) hd
      (fun _ _ _ _ h => inv_injective h)]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun q hq => ?_
  have hq' : 0 < q := hq.2
  rw [gammaPDF_of_nonneg (inv_nonneg.2 hq'.le), ← ENNReal.ofReal_mul (abs_nonneg _),
    abs_neg, abs_of_nonneg (by positivity), ← Real.rpow_natCast q 2, ← Real.rpow_neg hq'.le,
    ← Real.rpow_neg_eq_inv_rpow, ← neg_mul, ← div_eq_mul_inv]
  congr 1
  push_cast
  rw [show q ^ (-(2 : ℝ)) * (b ^ a / Real.Gamma a * q ^ (-(a - 1)) * Real.exp (-b / q)) =
      b ^ a / Real.Gamma a * ((q ^ (-(2 : ℝ)) * q ^ (-(a - 1))) * Real.exp (-b / q)) by ring,
    ← Real.rpow_add hq', show -(2 : ℝ) + -(a - 1) = -a - 1 by ring]

instance (a b : ℝ) : SFinite (inverseGammaVarianceLaw a b) := by
  rw [inverse_gamma_variance_withDensity]
  infer_instance

/-- The reference posterior of the mean and variance. -/
noncomputable def normalReferencePosterior {n : ℕ} (y : Fin n → ℝ) : Measure (ℝ × ℝ) :=
  normalizedPosterior normalReferencePrior (normalReferenceLikelihood y)

/-- At variance `q`, the conditional mean law has variance `q / n` and center `m`. -/
noncomputable def normalReferenceMeanKernel (n : ℕ) (m : ℝ) : Kernel ℝ ℝ :=
  (studentTNormalVarianceKernel m).comap (fun q => q / n) (by fun_prop)

instance (n : ℕ) (m : ℝ) : IsMarkovKernel (normalReferenceMeanKernel n m) := by
  unfold normalReferenceMeanKernel
  infer_instance

/-- The reference posterior is a probability measure for positive scatter and at least two
observations. -/
theorem isProbabilityMeasure_normalReferencePosterior {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ}
    (hQ : 0 < regSxx y) : IsProbabilityMeasure (normalReferencePosterior y) := by
  have h := (normal_reference_evidence_proper_iff y).2 ⟨hn, hQ⟩
  exact isProbabilityMeasure_normalizedPosterior h.1.ne' h.2.ne

private theorem normal_reference_density_normalization {n : ℕ} (hn : 2 ≤ n)
    {y : Fin n → ℝ} (hQ : 0 < regSxx y) {q : ℝ} (hq : 0 < q) :
    let a := ((n : ℝ) - 1) / 2
    let b := regSxx y / 2
    (∫⁻ p, normalReferenceLikelihood y p ∂normalReferencePrior)⁻¹ *
      (ENNReal.ofReal q⁻¹ * ENNReal.ofReal ((2 * Real.pi) ^ (-a) / √(n : ℝ) *
        (q ^ (-a) * Real.exp (-b / q)))) =
      ENNReal.ofReal (b ^ a / Real.Gamma a * (q ^ (-a - 1) * Real.exp (-b / q))) := by
  dsimp only
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hG := Real.Gamma_pos_of_pos (show 0 < ((n : ℝ) - 1) / 2 by linarith)
  rw [normal_reference_evidence hn hQ, neg_div, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.rpow_sub_one hq.ne']
  field_simp

/-- The joint posterior samples the variance from the inverse gamma law, then samples the
mean conditionally from the Gaussian law. Coordinates are in mean, variance order. -/
theorem normal_reference_posterior_eq_compProd {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ}
    (hQ : 0 < regSxx y) :
    normalReferencePosterior y =
      ((inverseGammaVarianceLaw (((n : ℝ) - 1) / 2) (regSxx y / 2)) ⊗ₘ
        normalReferenceMeanKernel n (regMean y)).map Prod.swap := by
  have : IsProbabilityMeasure (normalReferencePosterior y) :=
    isProbabilityMeasure_normalReferencePosterior hn hQ
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  let a := ((n : ℝ) - 1) / 2
  let b := regSxx y / 2
  let E := ∫⁻ p, normalReferenceLikelihood y p ∂normalReferencePrior
  let K := normalReferenceMeanKernel n (regMean y)
  have hE : E⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 ((normal_reference_evidence_proper_iff y).2 ⟨hn, hQ⟩).1.ne'
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [normalReferencePosterior, normalizedPosterior_apply _ _ (hs.prod ht),
    Measure.map_apply measurable_swap (hs.prod ht), Set.preimage_swap_prod]
  change E⁻¹ * (∫⁻ p in s ×ˢ t, normalReferenceLikelihood y p ∂normalReferencePrior) =
    (inverseGammaVarianceLaw a b ⊗ₘ K) (t ×ˢ s)
  rw [normalReferencePrior, ← Measure.prod_restrict,
    lintegral_prod_symm' _ (normal_reference_likelihood_measurable y),
    setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop)
      ((normal_reference_likelihood_measurable y).lintegral_prod_left') ht,
    Measure.compProd_apply_prod ht hs, inverse_gamma_variance_withDensity,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) (K.measurable_coe hs) ht,
    ← lintegral_const_mul' _ _ hE, Measure.restrict_restrict ht]
  refine setLIntegral_congr_fun (ht.inter measurableSet_Ioi) fun q hq => ?_
  have hq' : 0 < q := hq.2
  have hv : (q / (n : ℝ)).toNNReal ≠ 0 := by positivity
  have hK : K q s = ∫⁻ m in s, ENNReal.ofReal (gaussianPDFReal (regMean y) (q / n).toNNReal m) := by
    change gaussianReal (regMean y) (q / n).toNNReal s = _
    rw [gaussianReal_of_var_ne_zero _ hv, withDensity_apply _ hs]
    rfl
  simp only [Pi.mul_apply]
  simp_rw [normal_reference_likelihood_factor (by omega : 1 ≤ n) y _ hq']
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hK, ← mul_assoc, ← mul_assoc,
    mul_assoc E⁻¹ _ (ENNReal.ofReal _)]
  congr 1
  simpa only [neg_div] using normal_reference_density_normalization hn hQ hq'

/-- The marginal posterior of the variance is inverse gamma. -/
theorem normal_reference_posterior_snd {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ}
    (hQ : 0 < regSxx y) :
    (normalReferencePosterior y).snd =
      inverseGammaVarianceLaw (((n : ℝ) - 1) / 2) (regSxx y / 2) := by
  rw [normal_reference_posterior_eq_compProd hn hQ, Measure.snd,
    Measure.map_map measurable_snd measurable_swap]
  exact Measure.fst_compProd _ _

end CausalInference.Estimation
