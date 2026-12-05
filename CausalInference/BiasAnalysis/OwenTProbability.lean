/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.OwenT
public import CausalInference.BiasAnalysis.IndirectComparisonArcsine

/-!
# The Gaussian wedge probability for Owen's T

## Main results

* `measureReal_stdNormalPair_wedge`: the probability of the wedge above a nonnegative threshold.
* `measureReal_stdNormalPair_wedge_abs`: the wedge formula for a reflected threshold.
* `measureReal_stdNormalPair_wedge_max`: the wedge above a negative threshold has the mass
  of the wedge above zero.

## References

* D. B. Owen (1956), Tables for computing bivariate normal probabilities,
  Annals of Mathematical Statistics 27, 1075 to 1090.
-/

@[expose] public section

namespace CausalInference.BiasAnalysis

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open IndirectComparisonBias Distributions

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "φ" => gaussianPDFReal 0 1

private theorem continuous_owenPDF : Continuous φ := by
  unfold gaussianPDFReal
  fun_prop

private theorem continuous_owenCDF : Continuous Φ :=
  continuous_iff_continuousAt.2 fun x =>
    (NetworkMetaRegression.hasDerivAt_cdf_stdNormal x).continuousAt

private noncomputable def gaussianWedgeIntegral (h a : ℝ) : ℝ :=
  ∫ x in Ioi h, (Φ (a * x) - 1 / 2) * φ x

private theorem integral_gaussianWedge_derivative (h a : ℝ) :
    (∫ x in Ioi h, φ (a * x) * x * φ x) = owenKernel h a / (2 * π) := by
  let b := (1 + a ^ 2) / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < 2 * b := by positivity
  have hd (x : ℝ) : HasDerivAt (fun t => -(2 * b)⁻¹ * exp (-b * t ^ 2))
      (x * exp (-b * x ^ 2)) x := by
    convert (((hasDerivAt_pow 2 x).const_mul (-b)).exp.const_mul (-(2 * b)⁻¹)) using 1
    field_simp
    ring
  have ht : Tendsto (fun t : ℝ => -(2 * b)⁻¹ * exp (-b * t ^ 2)) atTop (𝓝 0) := by
    have he := tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.2 hb))
    simpa only [Function.comp_apply, mul_zero] using he.const_mul (-(2 * b)⁻¹)
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto' (a := h) (fun x _ => hd x)
    (integrable_mul_exp_neg_mul_sq hb).integrableOn ht
  have he (x : ℝ) : φ (a * x) * x * φ x = (x * exp (-b * x ^ 2)) / (2 * π) := by
    rw [mul_right_comm, gaussianPDFReal_zero_one_mul, mul_comm _ x, mul_div_assoc]
    congr 2
    dsimp [b]
    ring_nf
  simp_rw [he]
  rw [integral_div, hi, owenKernel]
  congr 1
  have ha : (1 + a ^ 2 : ℝ) ≠ 0 := by positivity
  rw [show 2 * b = 1 + a ^ 2 by dsimp [b]; ring,
    show -b * h ^ 2 = -(h ^ 2 * (1 + a ^ 2) / 2) by dsimp [b]; ring]
  field_simp
  ring

private theorem hasDerivAt_gaussianWedgeIntegral (h a : ℝ) :
    HasDerivAt (gaussianWedgeIntegral h) (owenKernel h a / (2 * π)) a := by
  let μ := (volume : Measure ℝ).restrict (Ioi h)
  let F (t x : ℝ) := (Φ (t * x) - 1 / 2) * φ x
  let D (t x : ℝ) := φ (t * x) * x * φ x
  have hF (t : ℝ) : Continuous (F t) :=
    ((continuous_owenCDF.comp (continuous_const.mul continuous_id)).sub
      continuous_const).mul continuous_owenPDF
  have hD (t : ℝ) : Continuous (D t) :=
    ((continuous_owenPDF.comp (continuous_const.mul continuous_id)).mul
      continuous_id).mul continuous_owenPDF
  have hFin : Integrable (F a) μ := by
    refine ((integrable_gaussianPDFReal 0 1).restrict (s := Ioi h)).mono'
      (hF a).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    change ‖(Φ (a * x) - 1 / 2) * φ x‖ ≤ φ x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    have h := abs_le.mpr
      (show -(1 : ℝ) ≤ Φ (a * x) - 1 / 2 ∧ Φ (a * x) - 1 / 2 ≤ 1 from
        ⟨by linarith [cdf_nonneg (gaussianReal 0 1) (a * x)],
          by linarith [cdf_le_one (gaussianReal 0 1) (a * x)]⟩)
    simpa using mul_le_mul_of_nonneg_right h (gaussianPDFReal_nonneg _ _ x)
  let B (x : ℝ) := (|x| * exp (-(x ^ 2 / 2))) / (2 * π)
  have hB : Integrable B μ := by
    have H := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).norm.div_const (2 * π)
    exact (H.congr (ae_of_all _ fun x => by
      dsimp [B]
      rw [abs_mul, abs_of_pos (exp_pos _),
        show -(1 / 2 : ℝ) * x ^ 2 = -(x ^ 2 / 2) by ring])).restrict
  have hbound : ∀ᵐ x ∂μ, ∀ t ∈ (univ : Set ℝ), ‖D t x‖ ≤ B x := by
    refine ae_of_all _ fun x t _ => ?_
    dsimp [D, B]
    rw [mul_right_comm, gaussianPDFReal_zero_one_mul, abs_mul,
      abs_of_pos (by positivity : 0 < exp (-((t * x) ^ 2 + x ^ 2) / 2) / (2 * π)),
      mul_comm _ |x|, mul_div_assoc]
    gcongr
    nlinarith [sq_nonneg (t * x)]
  have hdiff (x t : ℝ) : HasDerivAt (fun u => F u x) (D t x) t := by
    have hd := (NetworkMetaRegression.hasDerivAt_cdf_stdNormal (t * x)).comp t
      ((hasDerivAt_id t).mul_const x)
    simpa only [F, D, Function.comp_apply, id_eq, one_mul] using
      (hd.sub_const (1 / 2)).mul_const (φ x)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := D) (Filter.univ_mem : univ ∈ 𝓝 a)
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) hFin
    (hD a).aestronglyMeasurable hbound hB (ae_of_all _ fun x t _ => hdiff x t)).2
  change HasDerivAt (gaussianWedgeIntegral h) (∫ x in Ioi h, φ (a * x) * x * φ x) a at hd
  rwa [integral_gaussianWedge_derivative] at hd

private theorem gaussianWedgeIntegral_eq (h a : ℝ) :
    gaussianWedgeIntegral h a = owenT h a := by
  have hf (t : ℝ) : HasDerivAt (owenT h) (owenKernel h t / (2 * π)) t := by
    have hc : Continuous (owenKernel h) := by
      unfold owenKernel
      exact Continuous.div (by fun_prop) (by fun_prop) fun _ => by positivity
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).div_const _
  exact isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
    (fun x _ => (hasDerivAt_gaussianWedgeIntegral h x).differentiableAt.differentiableWithinAt)
    (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
    (fun x _ => (hasDerivAt_gaussianWedgeIntegral h x).deriv.trans (hf x).deriv.symm)
    (mem_univ (0 : ℝ)) (by simp [gaussianWedgeIntegral, owenT_zero_right,
      cdf_stdNormal_zero]) (mem_univ a)

private theorem measurableSet_owenWedge (h a : ℝ) :
    MeasurableSet {p : ℝ × ℝ | h < p.1 ∧ 0 < p.2 ∧ p.2 < a * p.1} :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (by fun_prop)))

/-- For independent standard normals and nonnegative threshold and slope, Owen's T is the
probability of the event `X > h` and `0 < Y < a * X`. -/
theorem measureReal_stdNormalPair_wedge {h a : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) :
    stdNormalPair.real {p : ℝ × ℝ | h < p.1 ∧ 0 < p.2 ∧ p.2 < a * p.1} = owenT h a := by
  let E := {p : ℝ × ℝ | h < p.1 ∧ 0 < p.2 ∧ p.2 < a * p.1}
  have hE : MeasurableSet E := measurableSet_owenWedge h a
  have hs (x : ℝ) : (gaussianReal 0 1).real (Prod.mk x ⁻¹' E) =
      (Ioi h).indicator (fun t => Φ (a * t) - 1 / 2) x := by
    by_cases hx : h < x
    · have hax := mul_nonneg ha (hh.trans hx.le)
      rw [indicator_of_mem hx, show Prod.mk x ⁻¹' E = Iio (a * x) \ Iic 0 by
        ext y
        simp [E, hx, and_comm]]
      rcases hax.eq_or_lt with he | hp
      · simp [← he, cdf_stdNormal_zero, show (Iio (0 : ℝ) \ Iic 0) = ∅ from
          sdiff_eq_empty.mpr Iio_subset_Iic_self]
      · rw [measureReal_sdiff (Iic_subset_Iio.2 hp) measurableSet_Iic,
          ← cdf_stdNormal_eq_measureReal_Iio, ← cdf_eq_real, cdf_stdNormal_zero]
    · rw [indicator_of_notMem (show x ∉ Ioi h from hx), show Prod.mk x ⁻¹' E = ∅ by
        ext y; simp [E, hx], measureReal_empty]
  change stdNormalPair.real E = owenT h a
  rw [← gaussianWedgeIntegral_eq, measureReal_def, Measure.prod_apply hE,
    ← integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
  simp_rw [← measureReal_def, hs]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, gaussianWedgeIntegral,
    ← integral_indicator measurableSet_Ioi]
  congr 1
  funext x
  by_cases hx : x ∈ Ioi h <;> simp [hx, smul_eq_mul, mul_comm]

/-- For independent standard normals and nonnegative slope, the wedge threshold is `|h|`. -/
theorem measureReal_stdNormalPair_wedge_abs (h : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    stdNormalPair.real {p : ℝ × ℝ | |h| < p.1 ∧ 0 < p.2 ∧ p.2 < a * p.1} = owenT h a := by
  rw [measureReal_stdNormalPair_wedge (abs_nonneg h) ha]
  rcases le_total 0 h with hh | hh
  · rw [abs_of_nonneg hh]
  · rw [abs_of_nonpos hh, owenT_neg_left]

/-- A negative threshold imposes no further restriction on the positive wedge. -/
theorem measureReal_stdNormalPair_wedge_max (h : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    stdNormalPair.real {p : ℝ × ℝ | h < p.1 ∧ 0 < p.2 ∧ p.2 < a * p.1} =
      owenT (max h 0) a := by
  rw [← measureReal_stdNormalPair_wedge (le_max_right h 0) ha]
  congr 1
  ext p
  simp only [mem_ofPred_eq, max_lt_iff]
  constructor
  · rintro ⟨hp, hy, hpy⟩
    exact ⟨⟨hp, pos_of_mul_pos_right (hy.trans hpy) ha⟩, hy, hpy⟩
  · rintro ⟨⟨hp, _⟩, hy, hpy⟩
    exact ⟨hp, hy, hpy⟩

end CausalInference.BiasAnalysis
