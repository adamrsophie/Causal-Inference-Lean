/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.SubclassificationBias
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import CausalInference.NetworkMetaAnalysis.ProbitAggregation
public import CausalInference.BiasAnalysis.DistributionsExamples

/-!
# Subclassification on a normal covariate

Let `x` have density `f` in population 1 and `f(x - θ)` in population 2. With subclass
boundaries `xᵢ`, the proportion `Pᵢ(θ) = ∫_{xᵢ₋₁ - θ}^{xᵢ - θ} f` of population 2 in subclass `i`
has derivative `f(xᵢ₋₁) - f(xᵢ)` at `θ = 0` (Cochran, 1968, equation (4.4);
`hasDerivAt_shiftedMass`), which leads to Cochran's small shift approximation
`∑ Mᵢ (fᵢ₋₁ - fᵢ)` for the proportion of bias removed, `Mᵢ` the subclass means.

For the standard normal density `φ`, the first moment of a subclass is
`Mᵢ Pᵢ = φ(xᵢ₋₁) - φ(xᵢ)` (equation (4.6); `integral_mul_stdNormalPDF`,
`integral_Iic_mul_stdNormalPDF`, `integral_Ioi_mul_stdNormalPDF` for the two outer subclasses),
so the approximation becomes `∑ (φᵢ₋₁ - φᵢ)² / Pᵢ` (equation (4.7)). The law of total variance
(`one_sub_within_stdNormal`) identifies it with `1` minus the average within subclass variance
of `x`, the total variance being `1` (equation (6.5)). With two subclasses split at `z` the
proportion is `φ(z)² / (Φ(z) (1 - Φ(z)))`, which is `2 / π` at the median
(`twoSubclass_reduction_median`).

## Main definitions

* `stdNormalPDF`: the standard normal density `φ`.

## Main results

* `hasDerivAt_shiftedMass`: equation (4.4) for every continuous density.
* `integral_mul_stdNormalPDF`, `integral_Iic_mul_stdNormalPDF`, `integral_Ioi_mul_stdNormalPDF`:
  equation (4.6).
* `sum_setIntegral_preimage`, `integral_sq_mul_stdNormalPDF`: the subclass second moments add up
  to `1`.
* `one_sub_within_stdNormal`: for any finite measurable partition of the line into subclasses of
  positive probability, `1 - ∑ Pᵢ σᵢ² = ∑ (Pᵢ Mᵢ)² / Pᵢ`.
* `twoSubclass_one_sub_within`, `twoSubclass_reduction_median`: two subclasses.

## References

* W. G. Cochran, The effectiveness of adjustment by subclassification in removing bias in
  observational studies, *Biometrics* 24 (1968) 295 to 313.
-/

@[expose] public section

namespace CausalInference

namespace Subclassification

open MeasureTheory ProbabilityTheory Filter Set Real Topology

/-! ### The proportion in a subclass under a shift -/

/-- **Equation (4.4).** For a continuous density `f`, the proportion
`∫_{a - θ}^{b - θ} f` of the shifted population in the subclass `(a, b]` has derivative
`f a - f b` at `θ = 0`. -/
theorem hasDerivAt_shiftedMass {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    HasDerivAt (fun θ => ∫ x in (a - θ)..(b - θ), f x) (f a - f b) 0 := by
  have hF : ∀ c : ℝ, HasDerivAt (fun θ => ∫ x in (0 : ℝ)..(c - θ), f x) (-f c) 0 := by
    intro c
    have h1 : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, f x) (f c) ((fun θ : ℝ => c - θ) 0) := by
      simpa using (hf.integral_hasStrictDerivAt 0 c).hasDerivAt
    have h2 : HasDerivAt (fun θ : ℝ => c - θ) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub c
    exact (h1.comp (0 : ℝ) h2).congr_deriv (by ring)
  have e : (fun θ => ∫ x in (a - θ)..(b - θ), f x) =
      fun θ => (∫ x in (0 : ℝ)..(b - θ), f x) - ∫ x in (0 : ℝ)..(a - θ), f x := by
    funext θ
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
  rw [e]
  convert (hF b).sub (hF a) using 1
  ring

/-! ### The standard normal density -/

/-- The standard normal density `φ(x) = e^{-x²/2} / √(2π)`. -/
noncomputable def stdNormalPDF (x : ℝ) : ℝ := (√(2 * π))⁻¹ * exp (-(x ^ 2 / 2))

theorem stdNormalPDF_eq_gaussianPDFReal (x : ℝ) : stdNormalPDF x = gaussianPDFReal 0 1 x := by
  simp only [stdNormalPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

theorem stdNormalPDF_pos (x : ℝ) : 0 < stdNormalPDF x := by
  unfold stdNormalPDF; positivity

theorem stdNormalPDF_zero : stdNormalPDF 0 = (√(2 * π))⁻¹ := by
  simp [stdNormalPDF]

theorem continuous_stdNormalPDF : Continuous stdNormalPDF := by
  unfold stdNormalPDF; fun_prop

/-- `φ' = -x φ`. -/
theorem hasDerivAt_stdNormalPDF (x : ℝ) :
    HasDerivAt stdNormalPDF (-x * stdNormalPDF x) x := by
  have h : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
    exact (((hasDerivAt_pow 2 x).div_const 2).neg).congr_deriv (by push_cast; ring)
  exact ((h.exp).const_mul (√(2 * π))⁻¹).congr_deriv (by simp only [stdNormalPDF]; ring)

theorem tendsto_stdNormalPDF_atTop : Tendsto stdNormalPDF atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => -(x ^ 2 / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos)
  have := (tendsto_exp_atBot.comp h).const_mul (√(2 * π))⁻¹
  rw [mul_zero] at this
  exact this

theorem tendsto_stdNormalPDF_atBot : Tendsto stdNormalPDF atBot (𝓝 0) := by
  have e : stdNormalPDF = stdNormalPDF ∘ fun x => -x := by
    funext x; simp [stdNormalPDF]
  rw [e]
  exact tendsto_stdNormalPDF_atTop.comp tendsto_neg_atBot_atTop

theorem integrable_mul_stdNormalPDF : Integrable fun x => x * stdNormalPDF x := by
  have h := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul (√(2 * π))⁻¹
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [stdNormalPDF]
  ring_nf

theorem integrable_sq_mul_stdNormalPDF : Integrable fun x => x ^ 2 * stdNormalPDF x := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    (s := 2) (by norm_num)).const_mul (√(2 * π))⁻¹
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [stdNormalPDF, rpow_two]
  ring_nf

theorem integrable_stdNormalPDF : Integrable stdNormalPDF := by
  have e : stdNormalPDF = gaussianPDFReal 0 1 := funext stdNormalPDF_eq_gaussianPDFReal
  rw [e]
  exact integrable_gaussianPDFReal 0 1

/-- **Equation (4.6)**: `∫ₐᵇ x φ(x) dx = φ(a) - φ(b)`. -/
theorem integral_mul_stdNormalPDF (a b : ℝ) :
    ∫ x in a..b, x * stdNormalPDF x = stdNormalPDF a - stdNormalPDF b := by
  have h : ∀ x ∈ uIcc a b, HasDerivAt (fun x => -stdNormalPDF x) (x * stdNormalPDF x) x :=
    fun x _ => ((hasDerivAt_stdNormalPDF x).neg).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (integrable_mul_stdNormalPDF.intervalIntegrable)]
  ring

/-- **Equation (4.6), lower subclass**: `∫_{-∞}^b x φ(x) dx = -φ(b)`. -/
theorem integral_Iic_mul_stdNormalPDF (b : ℝ) :
    ∫ x in Iic b, x * stdNormalPDF x = -stdNormalPDF b := by
  have := integral_Iic_of_hasDerivAt_of_tendsto (f := fun x => -stdNormalPDF x) (m := 0)
    (hasDerivAt_stdNormalPDF b).neg.continuousAt.continuousWithinAt
    (fun x _ => ((hasDerivAt_stdNormalPDF x).neg).congr_deriv (by ring))
    integrable_mul_stdNormalPDF.integrableOn (by simpa using tendsto_stdNormalPDF_atBot.neg)
  rw [this]
  ring

/-- **Equation (4.6), upper subclass**: `∫_a^∞ x φ(x) dx = φ(a)`. -/
theorem integral_Ioi_mul_stdNormalPDF (a : ℝ) :
    ∫ x in Ioi a, x * stdNormalPDF x = stdNormalPDF a := by
  have := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun x => -stdNormalPDF x) (m := 0)
    (hasDerivAt_stdNormalPDF a).neg.continuousAt.continuousWithinAt
    (fun x _ => ((hasDerivAt_stdNormalPDF x).neg).congr_deriv (by ring))
    integrable_mul_stdNormalPDF.integrableOn (by simpa using tendsto_stdNormalPDF_atTop.neg)
  rw [this]
  ring

/-- The second moment of the standard normal law is `1`. -/
theorem integral_sq_mul_stdNormalPDF : ∫ x, x ^ 2 * stdNormalPDF x = 1 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  simp only [id] at hv
  rw [integral_id_gaussianReal, integral_gaussianReal_eq_integral_smul one_ne_zero] at hv
  simp only [sub_zero, smul_eq_mul, NNReal.coe_one] at hv
  rw [← hv]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [stdNormalPDF_eq_gaussianPDFReal]
  ring

/-- Set integrals over the subclasses of a finite measurable partition add up. -/
theorem sum_setIntegral_preimage {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] {s : ℝ → I} (hs : Measurable s) {g : ℝ → ℝ}
    (hg : Integrable g) : ∑ i, ∫ x in s ⁻¹' {i}, g x = ∫ x, g x := by
  classical
  have hm : ∀ i, MeasurableSet (s ⁻¹' {i}) := fun i => hs (measurableSet_singleton i)
  simp_rw [← integral_indicator (hm _)]
  rw [← integral_finsetSum _ fun i _ => hg.indicator (hm i)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change ∑ i, (s ⁻¹' {i}).indicator g x = g x
  rw [Finset.sum_eq_single (s x)]
  · simp [indicator]
  · intro i _ hi
    simp [indicator, Ne.symm hi]
  · simp

/-- **The law of total variance for the standard normal** (equation (6.5)). Let `s` split the
line into finitely many measurable subclasses with probabilities `Pᵢ > 0`, first moments
`Aᵢ = Pᵢ Mᵢ` and second moments `Sᵢ`. Then `1` minus the average within subclass variance is
`∑ Aᵢ² / Pᵢ`, the total variance being `1`. -/
theorem one_sub_within_stdNormal {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] {s : ℝ → I} (hs : Measurable s)
    (hP : ∀ i, 0 < ∫ x in s ⁻¹' {i}, stdNormalPDF x) :
    1 - ∑ i, (∫ x in s ⁻¹' {i}, stdNormalPDF x) *
        ((∫ x in s ⁻¹' {i}, x ^ 2 * stdNormalPDF x) / (∫ x in s ⁻¹' {i}, stdNormalPDF x) -
          ((∫ x in s ⁻¹' {i}, x * stdNormalPDF x) / (∫ x in s ⁻¹' {i}, stdNormalPDF x)) ^ 2) =
      betweenMoment (fun i => ∫ x in s ⁻¹' {i}, stdNormalPDF x)
        (fun i => ∫ x in s ⁻¹' {i}, x * stdNormalPDF x) := by
  have h := sum_within_add_between (S := fun i => ∫ x in s ⁻¹' {i}, x ^ 2 * stdNormalPDF x)
    (A := fun i => ∫ x in s ⁻¹' {i}, x * stdNormalPDF x) fun i => (hP i).ne'
  rw [sum_setIntegral_preimage hs integrable_sq_mul_stdNormalPDF,
    integral_sq_mul_stdNormalPDF] at h
  linarith

/-! ### Two subclasses -/

theorem integral_stdNormalPDF : ∫ x, stdNormalPDF x = 1 := by
  simp_rw [stdNormalPDF_eq_gaussianPDFReal]
  exact integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- The proportion of the standard normal law below `z` is `Φ(z)`. -/
theorem setIntegral_Iic_stdNormalPDF (z : ℝ) :
    ∫ x in Iic z, stdNormalPDF x = cdf (gaussianReal 0 1) z := by
  simp_rw [stdNormalPDF_eq_gaussianPDFReal]
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ =>
      gaussianPDFReal_nonneg 0 1 x)]

/-- The proportion of the standard normal law above `z` is `1 - Φ(z)`. -/
theorem setIntegral_Ioi_stdNormalPDF (z : ℝ) :
    ∫ x in Ioi z, stdNormalPDF x = 1 - cdf (gaussianReal 0 1) z := by
  rw [← setIntegral_Iic_stdNormalPDF, ← integral_stdNormalPDF,
    ← integral_add_compl measurableSet_Iic integrable_stdNormalPDF, compl_Iic]
  ring

/-- The two subclasses `x ≤ z` (`false`) and `x > z` (`true`). -/
noncomputable def twoSubclass (z x : ℝ) : Bool := decide (z < x)

theorem twoSubclass_preimage (z : ℝ) :
    twoSubclass z ⁻¹' {false} = Iic z ∧ twoSubclass z ⁻¹' {true} = Ioi z := by
  constructor <;> ext x <;> simp [twoSubclass]

theorem measurable_twoSubclass (z : ℝ) : Measurable (twoSubclass z) :=
  measurable_to_bool (by rw [(twoSubclass_preimage z).2]; exact measurableSet_Ioi)

/-- **Two subclasses.** Splitting the standard normal law at `z`, one minus the average within
subclass variance is `φ(z)² / Φ(z) + φ(z)² / (1 - Φ(z))`. -/
theorem twoSubclass_one_sub_within (z : ℝ) :
    1 - ∑ i, (∫ x in twoSubclass z ⁻¹' {i}, stdNormalPDF x) *
        ((∫ x in twoSubclass z ⁻¹' {i}, x ^ 2 * stdNormalPDF x) /
            (∫ x in twoSubclass z ⁻¹' {i}, stdNormalPDF x) -
          ((∫ x in twoSubclass z ⁻¹' {i}, x * stdNormalPDF x) /
            (∫ x in twoSubclass z ⁻¹' {i}, stdNormalPDF x)) ^ 2) =
      stdNormalPDF z ^ 2 / cdf (gaussianReal 0 1) z +
        stdNormalPDF z ^ 2 / (1 - cdf (gaussianReal 0 1) z) := by
  obtain ⟨h0, h1⟩ := twoSubclass_preimage z
  obtain ⟨hΦ0, hΦ1⟩ := NetworkMetaAnalysis.cdf_gaussianReal_mem_Ioo z
  have hP : ∀ i, 0 < ∫ x in twoSubclass z ⁻¹' {i}, stdNormalPDF x := by
    intro i
    cases i
    · rw [h0, setIntegral_Iic_stdNormalPDF]; exact hΦ0
    · rw [h1, setIntegral_Ioi_stdNormalPDF]; linarith
  rw [one_sub_within_stdNormal (measurable_twoSubclass z) hP, betweenMoment, Fintype.sum_bool,
    h0, h1, setIntegral_Iic_stdNormalPDF, setIntegral_Ioi_stdNormalPDF,
    integral_Iic_mul_stdNormalPDF, integral_Ioi_mul_stdNormalPDF, neg_sq]
  ring

/-- **The median split**: at `z = 0` the value is `2 / π`. -/
theorem twoSubclass_reduction_median :
    stdNormalPDF 0 ^ 2 / cdf (gaussianReal 0 1) 0 +
      stdNormalPDF 0 ^ 2 / (1 - cdf (gaussianReal 0 1) 0) = 2 / π := by
  rw [BiasAnalysis.Distributions.cdf_stdNormal_zero, stdNormalPDF_zero, inv_pow,
    sq_sqrt (by positivity)]
  field_simp
  ring

end Subclassification

end CausalInference
