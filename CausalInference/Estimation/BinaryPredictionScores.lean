/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MissingData.Weighting
public import CausalInference.PointTreatment.CondIndep

/-!
# Brier score for binary predictions

## Main definitions

* `binaryBrierScore` is the expected squared difference from the binary outcome.

## Main results

* `binary_brier_mem_Icc` bounds the score for probability predictions.
* `binary_brier_decomposition` separates probability error from conditional Bernoulli variance.
* `binary_brier_minimized` gives minimization by the conditional probability.
* `binary_brier_at_prevalence` gives the constant prevalence prediction's score.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference

open MeasureTheory ProbabilityTheory MissingData PointTreatment

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The average squared loss of a probability prediction against the binary outcome indicator. -/
noncomputable def binaryBrierScore (μ : Measure Ω) (p : Ω → ℝ) (Y : Ω → Bool) : ℝ :=
  ∫ ω, (p ω - respInd Y ω) ^ 2 ∂μ

private theorem unit_sq_sub_mem {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    (a - b) ^ 2 ∈ Set.Icc 0 1 := by
  have habs : |a - b| ≤ 1 :=
    abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  refine ⟨sq_nonneg _, ?_⟩
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (one_pow _)

private theorem integrable_unit [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hb : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc 0 1) :
    Integrable f μ :=
  Integrable.of_bound hf 1 (hb.mono fun _ hx => by
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2)

/-- The Brier score of probability predictions is between zero and one. -/
theorem binary_brier_mem_Icc [IsProbabilityMeasure μ] {p : Ω → ℝ} {Y : Ω → Bool}
    (hp : AEMeasurable p μ) (hY : Measurable Y) (hb : ∀ᵐ ω ∂μ, p ω ∈ Set.Icc 0 1) :
    binaryBrierScore μ p Y ∈ Set.Icc 0 1 := by
  have hbound := hb.mono fun x hx => unit_sq_sub_mem hx
    ⟨respInd_nonneg Y x, respInd_le_one Y x⟩
  have hi := integrable_unit ((hp.sub (measurable_respInd hY).aemeasurable).pow_const
    2).aestronglyMeasurable hbound
  refine ⟨integral_nonneg fun _ => sq_nonneg _, ?_⟩
  simpa [binaryBrierScore] using integral_mono_ae hi (integrable_const 1)
    (hbound.mono fun _ hx => hx.2)

private theorem binary_brier_expansion [IsProbabilityMeasure μ] {p : Ω → ℝ} {Y : Ω → Bool}
    (hp : AEMeasurable p μ) (hY : Measurable Y) (hb : ∀ᵐ ω ∂μ, p ω ∈ Set.Icc 0 1) :
    binaryBrierScore μ p Y =
      (∫ ω, p ω ^ 2 ∂μ) - 2 * (∫ ω, respInd Y ω * p ω ∂μ) + ∫ ω, respInd Y ω ∂μ := by
  have hsq := integrable_unit (hp.pow_const 2).aestronglyMeasurable
    (hb.mono fun _ hx => ⟨sq_nonneg _, (pow_le_pow_left₀ hx.1 hx.2 2).trans_eq (one_pow _)⟩)
  have hy := integrable_respInd (μ := μ) hY
  have hm : Integrable (fun ω => respInd Y ω * p ω) μ :=
    (integrable_unit hp.aestronglyMeasurable hb).bdd_mul
      (measurable_respInd hY).aestronglyMeasurable
      (c := 1) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (respInd_nonneg _ _)]
        exact respInd_le_one _ _)
  rw [binaryBrierScore, ← integral_const_mul,
    ← integral_sub hsq (hm.const_mul 2),
    ← integral_add (f := fun ω => p ω ^ 2 - 2 * (respInd Y ω * p ω))
      (hsq.sub (hm.const_mul 2)) hy]
  exact integral_congr_ae (ae_of_all _ fun ω => by
    cases h : Y ω
    · simp [respInd_apply, h]
    · simp [respInd_apply, h]
      ring)

private theorem binary_conditional_probability_mem [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Y : Ω → Bool} (hY : Measurable[mΩ] Y) :
    ∀ᵐ ω ∂μ, μ[respInd Y | m] ω ∈ Set.Icc 0 1 := by
  have hlo := condExp_nonneg (m := m) (μ := μ) (ae_of_all _ (respInd_nonneg Y))
  have hhi := condExp_mono (m := m) (integrable_respInd (μ := μ) hY) (integrable_const 1)
    (ae_of_all _ (respInd_le_one Y))
  rw [condExp_const hm] at hhi
  exact hlo.and hhi

/-- Given the prediction information, squared probability error and conditional Bernoulli
variance add to the expected Brier score. -/
theorem binary_brier_decomposition [IsProbabilityMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {p : Ω → ℝ} {Y : Ω → Bool} (hp : StronglyMeasurable[m] p)
    (hY : Measurable[mΩ] Y) (hb : ∀ᵐ ω ∂μ, p ω ∈ Set.Icc 0 1) :
    let q := μ[respInd Y | m]
    binaryBrierScore μ p Y =
      (∫ ω, (p ω - q ω) ^ 2 ∂μ) + ∫ ω, q ω * (1 - q ω) ∂μ := by
  intro q
  have hpm : AEMeasurable[mΩ] p μ := (hp.mono hm).aemeasurable
  have hqm : AEStronglyMeasurable[mΩ] q μ :=
    (stronglyMeasurable_condExp (m := m)).mono hm |>.aestronglyMeasurable
  have hqb : ∀ᵐ ω ∂μ, q ω ∈ Set.Icc 0 1 := binary_conditional_probability_mem hm hY
  have herr := integrable_unit ((hpm.sub hqm.aemeasurable).pow_const 2).aestronglyMeasurable
    (by filter_upwards [hb, hqb] with _ hp' hq; exact unit_sq_sub_mem hp' hq)
  have hnoise : Integrable (fun ω => q ω * (1 - q ω)) μ :=
    integrable_unit (hqm.mul (aestronglyMeasurable_const.sub hqm))
      (hqb.mono fun _ hx =>
        ⟨mul_nonneg hx.1 (sub_nonneg.mpr hx.2),
          (mul_le_of_le_one_right hx.1 (sub_le_self _ hx.1)).trans hx.2⟩)
  have hy := integrable_respInd (μ := μ) hY
  have hcross : Integrable (fun ω => respInd Y ω * p ω) μ := by
    have h := hy.bdd_mul hpm.aestronglyMeasurable (c := 1)
      (hb.mono fun _ hx => by rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
    exact h.congr (ae_of_all _ fun _ => mul_comm _ _)
  obtain ⟨hi, he⟩ := integral_mul_eq_of_condExp_eq hm hy hp hcross (ae_eq_refl q)
  have hsq := integrable_unit (hpm.pow_const 2).aestronglyMeasurable
    (hb.mono fun _ hx => ⟨sq_nonneg _, (pow_le_pow_left₀ hx.1 hx.2 2).trans_eq (one_pow _)⟩)
  have hq : (∫ ω, respInd Y ω ∂μ) = ∫ ω, q ω ∂μ := (integral_condExp hm).symm
  rw [binary_brier_expansion hpm hY hb, he, hq, ← integral_const_mul,
    ← integral_sub hsq (hi.const_mul 2),
    ← integral_add (f := fun ω => p ω ^ 2 - 2 * (q ω * p ω))
      (hsq.sub (hi.const_mul 2)) (integrable_condExp (m := m)),
    ← integral_add (f := fun ω => (p ω - q ω) ^ 2) herr hnoise]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

/-- The conditional probability minimizes expected Brier score among predictions using
the same information. -/
theorem binary_brier_minimized [IsProbabilityMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {p : Ω → ℝ} {Y : Ω → Bool} (hp : StronglyMeasurable[m] p)
    (hY : Measurable[mΩ] Y) (hb : ∀ᵐ ω ∂μ, p ω ∈ Set.Icc 0 1) :
    binaryBrierScore μ μ[respInd Y | m] Y ≤ binaryBrierScore μ p Y := by
  rw [binary_brier_decomposition hm hp hY hb,
    binary_brier_decomposition hm stronglyMeasurable_condExp hY
      (binary_conditional_probability_mem hm hY)]
  simp only [sub_self, zero_pow two_ne_zero, integral_zero, zero_add]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

/-- The score of a constant probability is the mixture of its losses in the two classes. -/
theorem binary_brier_constant [IsProbabilityMeasure μ] {Y : Ω → Bool} (hY : Measurable Y)
    {c : ℝ} (hc : c ∈ Set.Icc 0 1) :
    let q := ∫ ω, respInd Y ω ∂μ
    binaryBrierScore μ (fun _ => c) Y = q * (c - 1) ^ 2 + (1 - q) * c ^ 2 := by
  intro q
  rw [binary_brier_expansion aemeasurable_const hY (ae_of_all _ fun _ => hc),
    integral_const, integral_mul_const]
  simp only [probReal_univ, one_smul]
  change c ^ 2 - 2 * (q * c) + q = _
  ring

/-- A constant prediction at the prevalence has Brier score `q (1 - q)`, at most `q`. -/
theorem binary_brier_at_prevalence [IsProbabilityMeasure μ] {Y : Ω → Bool} (hY : Measurable Y) :
    let q := ∫ ω, respInd Y ω ∂μ
    binaryBrierScore μ (fun _ => q) Y = q * (1 - q) ∧
      binaryBrierScore μ (fun _ => q) Y ≤ q := by
  intro q
  have hq₀ : 0 ≤ q := integral_nonneg (respInd_nonneg Y)
  have hq₁ : q ≤ 1 := by
    simpa using integral_mono (integrable_respInd (μ := μ) hY) (integrable_const 1)
      (respInd_le_one Y)
  have he : binaryBrierScore μ (fun _ => q) Y = q * (1 - q) := by
    rw [binary_brier_constant hY ⟨hq₀, hq₁⟩]
    ring
  exact ⟨he, he ▸ mul_le_of_le_one_right hq₀ (sub_le_self _ hq₀)⟩

end CausalInference

