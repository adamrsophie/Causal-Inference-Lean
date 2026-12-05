/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.SimulationPerformanceCoverageNormal
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Gaussian fixed width coverage variance

## Main results

* `abs_gaussian_square_probability_sub_product_le` bounds symmetric square dependence.
* `abs_fixedWidthNormalOrthants_sub_sq_le` gives the bound in terms of lower orthants.
* `tendsto_fixedWidthNormal_residual_probability` gives the marginal and binomial limits.
* `tendsto_scaled_variance_fixedWidthBiasElimCoverage_gaussian` gives the scaled variance limit.

## References

* T. P. Morris, I. R. White and M. J. Crowther (2019), *Using simulation studies to evaluate
  statistical methods*, Statistics in Medicine 38, 2074 to 2102, Table 6 (coverage estimand).
-/

@[expose] public section

namespace CausalInference.SimulationPerformance

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology NNReal

local notation "G" => gaussianReal (0 : ℝ) (1 : ℝ≥0)
local notation "φ" => gaussianPDFReal (0 : ℝ) (1 : ℝ≥0)

private theorem coverage_std_Icc {l u : ℝ} (h : l ≤ u) :
    (G).real (Icc l u) = cdf G u - cdf G l := by
  let := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have he : Icc l u \ ({l} : Set ℝ) = Iic u \ Iic l := by
    ext x
    simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_Iic, not_le]
    exact ⟨fun ⟨⟨hl, hu⟩, hn⟩ ↦ ⟨hu, lt_of_le_of_ne hl (fun e ↦ hn e.symm)⟩,
      fun ⟨hu, hl⟩ ↦ ⟨⟨hl.le, hu⟩, hl.ne'⟩⟩
  rw [← measureReal_sdiff_null (s₂ := {l}) (by simp [measureReal_def]),
    he, measureReal_sdiff (Iic_subset_Iic.2 h) measurableSet_Iic, cdf_eq_real, cdf_eq_real]

private theorem coverage_std_cdf_derivative (x : ℝ) : HasDerivAt (cdf G) (φ x) x := by
  have hpiece (a b : ℝ) (hab : a ≤ b) :
      (∫ t in a..b, φ t) = cdf G b - cdf G a := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      ← coverage_std_Icc hab, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero]
    exact (ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Icc fun t _ ↦ gaussianPDFReal_nonneg _ _ t)).symm
  have he (y : ℝ) : cdf G y = cdf G x + ∫ t in x..y, φ t := by
    rcases le_total x y with h | h
    · rw [hpiece x y h]
      ring
    · rw [intervalIntegral.integral_symm y x, hpiece y x h]
      ring
  have hc : Continuous φ := by rw [gaussianPDFReal_def]; fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((integrable_gaussianPDFReal 0 1).intervalIntegrable (a := x) (b := x))
    (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt
  exact (hd.const_add (cdf G x)).congr_of_eventuallyEq (Eventually.of_forall he)

private theorem coverage_std_density_lipschitz (x y : ℝ) : |φ y - φ x| ≤ |y - x| := by
  have hd (t : ℝ) : HasDerivAt φ (φ t * (-t)) t := by
    have h := (((hasDerivAt_id t).pow 2).neg.div_const 2).exp.const_mul
      (√(2 * Real.pi))⁻¹
    norm_num only [id_eq, Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSubDiff,
      pow_one, mul_one] at h
    rw [show -(2 * t) / 2 = -t by ring] at h
    rw [gaussianPDFReal_def]
    simpa only [sub_zero, NNReal.coe_one, mul_one, mul_assoc] using h
  have hn (t : ℝ) : ‖φ t * (-t)‖ ≤ 1 := by
    have he : |t| ≤ Real.exp (t ^ 2 / 2) := by
      calc
        |t| ≤ 1 + t ^ 2 / 2 := by rw [← sq_abs]; nlinarith [sq_nonneg (|t| - 1)]
        _ ≤ _ := Real.add_one_le_exp _ |>.trans_eq' (by ring)
    have hf : (√(2 * Real.pi))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      exact Real.le_sqrt_of_sq_le (by linarith [Real.one_le_pi_div_two])
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, neg_div]
    calc
      _ = (√(2 * Real.pi))⁻¹ * (Real.exp (-(t ^ 2 / 2)) * |t|) := by ring
      _ ≤ (√(2 * Real.pi))⁻¹ * (Real.exp (-(t ^ 2 / 2)) * Real.exp (t ^ 2 / 2)) := by
        gcongr
      _ ≤ 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]; exact hf
  simpa [Real.norm_eq_abs] using (convex_univ (𝕜 := ℝ) (E := ℝ))
    |>.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t _ ↦ hn t) (mem_univ x) (mem_univ y)

-- The first derivative at zero cancels because both endpoints have the same density.
private theorem coverage_std_shift_bound (b t : ℝ) :
    |(cdf G (b - t) - cdf G (-b - t)) - (cdf G b - cdf G (-b))| ≤ 2 * t ^ 2 := by
  let F (u : ℝ) := cdf G (b - u) - cdf G (-b - u)
  have hd (u : ℝ) : HasDerivAt F (φ (-b - u) - φ (b - u)) u := by
    have he (v : ℝ) := (coverage_std_cdf_derivative (v - u)).comp u
      ((hasDerivAt_const u v).sub (hasDerivAt_id u))
    convert (he b).sub (he (-b)) using 1 <;> first | rfl | ring
  have hsymm : φ (-b) = φ b := by simp [gaussianPDFReal]
  have hbound (u : ℝ) : ‖φ (-b - u) - φ (b - u)‖ ≤ 2 * |u| := by
    have h₁ := coverage_std_density_lipschitz (-b) (-b - u)
    have h₂ := coverage_std_density_lipschitz b (b - u)
    rw [hsymm, sub_sub_cancel_left, abs_neg] at h₁
    rw [sub_sub_cancel_left, abs_neg] at h₂
    rw [Real.norm_eq_abs, ← sub_sub_sub_cancel_right (φ (-b - u)) (φ (b - u)) (φ b)]
    exact (abs_sub _ _).trans (by linarith)
  have hmem (u : ℝ) (hu : u ∈ Icc (-|t|) |t|) : ‖φ (-b - u) - φ (b - u)‖ ≤ 2 * |t| :=
    (hbound u).trans (mul_le_mul_of_nonneg_left (abs_le.2 hu) (by norm_num))
  have h := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hd u).hasDerivWithinAt) hmem
    (show (0 : ℝ) ∈ Icc (-|t|) |t| from abs_le.1 (by simp))
    (abs_le.1 le_rfl : t ∈ Icc (-|t|) |t|)
  simpa [F, Real.norm_eq_abs, mul_assoc, ← pow_two, sq_abs] using h

private abbrev coverageCorrMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun k l ↦ if k = l then 1 else ρ)

private theorem coverage_pair_affine {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) :
    let d := √(1 - ρ ^ 2)
    let A (z : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![z.1, ρ * z.1 + d * z.2]
    (coverageCorrMatrix ρ).PosSemidef ∧
      multivariateGaussian 0 (coverageCorrMatrix ρ) = ((G).prod G).map A := by
  intro d A
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; ρ, d]
  have hd : d ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (sub_nonneg.2 hρ)
  have hB : B * Bᵀ = coverageCorrMatrix ρ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, coverageCorrMatrix, Matrix.mul_apply, Fin.sum_univ_two, ← pow_two, hd]
  have hpos : (coverageCorrMatrix ρ).PosSemidef := by
    rw [← hB, ← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_self_mul_conjTranspose B
  refine ⟨hpos, ?_⟩
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have he := ((measurePreserving_finTwoArrow G).symm e).map_eq
  rw [← hB, NetworkMetaAnalysis.multivariateGaussian_mul_transpose, ← map_pi_eq_stdGaussian,
    ← he, Measure.map_map (by fun_prop) e.symm.measurable,
    Measure.map_map (by fun_prop) (e.symm.measurable |> Measurable.comp (by fun_prop))]
  congr 1
  funext z
  ext i
  fin_cases i <;> simp [A, e, B, matrixCLM_apply_apply, mulVec, dotProduct, Fin.sum_univ_two]

private theorem coverage_affine_integral {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (v : ℝ) :
    (∫ y, (Icc (-a) a).indicator (1 : ℝ → ℝ) (v + d * y) ∂G) =
      cdf G (a / d - v / d) - cdf G (-(a / d) - v / d) := by
  let l := -(a / d) - v / d
  let u := a / d - v / d
  have hl : l = (-a - v) / d := by simp [l, sub_div, neg_div]
  have hu : u = (a - v) / d := by simp [u, sub_div]
  have hle : l ≤ u := by linarith [div_nonneg ha hd.le]
  have he (y : ℝ) : v + d * y ∈ Icc (-a) a ↔ y ∈ Icc l u := by
    rw [hl, hu, mem_Icc, mem_Icc, div_le_iff₀ hd, le_div_iff₀ hd]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
  have hfun (y : ℝ) : (Icc (-a) a).indicator (1 : ℝ → ℝ) (v + d * y) =
      (Icc l u).indicator (1 : ℝ → ℝ) y := by
    by_cases hy : y ∈ Icc l u
    · simp [hy, (he y).2 hy]
    · rw [indicator_of_notMem (fun h ↦ hy ((he y).1 h)), indicator_of_notMem hy]
  simp_rw [hfun, integral_indicator_one measurableSet_Icc, coverage_std_Icc hle]
  rfl

private theorem coverage_pair_marginal {ρ : ℝ} (hR : (coverageCorrMatrix ρ).PosSemidef)
    (i : Fin 2) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) G
      (multivariateGaussian 0 (coverageCorrMatrix ρ)) := by
  simpa [coverageCorrMatrix] using
    (measurePreserving_eval_multivariateGaussian (μ := 0) hR (i := i)).hasLaw

private theorem coverage_square_quadratic {a ρ : ℝ} (ha : 0 ≤ a) (hρ : |ρ| ≤ 1 / 2) :
    let N := multivariateGaussian 0 (coverageCorrMatrix ρ)
    |N.real {z | z 0 ∈ Icc (-a) a ∧ z 1 ∈ Icc (-a) a} - ((G).real (Icc (-a) a)) ^ 2| ≤
      4 * ρ ^ 2 := by
  intro N
  have hρ₂ : ρ ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.2 hρ) (show 0 ≤ 1 / 2 + |ρ| by positivity)]
  let d := √(1 - ρ ^ 2)
  have hd₂ : d ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  have hd : 0 < d := Real.sqrt_pos.2 (by linarith)
  let A (z : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![z.1, ρ * z.1 + d * z.2]
  let μ := (G).prod G
  obtain ⟨hR, hN⟩ : (coverageCorrMatrix ρ).PosSemidef ∧ N = μ.map A :=
    coverage_pair_affine (by linarith)
  have hA : Measurable A := by dsimp [A]; fun_prop
  let I := (Icc (-a) a).indicator (1 : ℝ → ℝ)
  have hI : Measurable I := measurable_one.indicator measurableSet_Icc
  let J (z : ℝ × ℝ) := I (ρ * z.1 + d * z.2)
  have hJ : Measurable J := hI.comp (by fun_prop)
  let p := (G).real (Icc (-a) a)
  have hp₀ : 0 ≤ p := measureReal_nonneg
  have hp₁ : p ≤ 1 := (measureReal_mono (μ := G) (subset_univ _)).trans_eq (by simp)
  have hb (x : ℝ) : ‖I x‖ ≤ 1 := by by_cases hx : x ∈ Icc (-a) a <;> simp [I, hx]
  have hc (x : ℝ) : ‖I x - p‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ Icc (-a) a <;> simp [I, hx, abs_le] <;> constructor <;> linarith
  have hi : Integrable I G := Integrable.of_bound hI.aestronglyMeasurable 1 (ae_of_all _ hb)
  have hj : Integrable J μ :=
    Integrable.of_bound hJ.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ hb _)
  have hint (f : ℝ → ℝ) (hf : Measurable f) (hbnd : ∀ x, ‖f x‖ ≤ 1) :
      Integrable (fun z : ℝ × ℝ ↦ f z.1 * J z) μ := by
    refine Integrable.of_bound ((hf.comp measurable_fst).mul hJ).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun z ↦ by
      rw [norm_mul, ← one_mul (1 : ℝ)]
      exact mul_le_mul (hbnd _) (hb _) (norm_nonneg _) zero_le_one
  have hmeanI : ∫ x, I x ∂G = p := integral_indicator_one measurableSet_Icc
  have hmeanJ : ∫ z, J z ∂μ = p := by
    have h := (coverage_pair_marginal hR 1).fun_comp (show HasLaw A N μ from
      ⟨hA.aemeasurable, hN.symm⟩)
    exact (h.integral_comp hI.aestronglyMeasurable).trans hmeanI
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 ∈ Icc (-a) a ∧ z 1 ∈ Icc (-a) a}
  have hS : MeasurableSet S :=
    (measurableSet_Icc.preimage (by fun_prop)).inter (measurableSet_Icc.preimage (by fun_prop))
  have hjoint : ∫ z : ℝ × ℝ, I z.1 * J z ∂μ = N.real S := by
    rw [hN, map_measureReal_apply hA hS, ← integral_indicator_one (hS.preimage hA)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have he : z ∈ A ⁻¹' S ↔
        z.1 ∈ Icc (-a) a ∧ ρ * z.1 + d * z.2 ∈ Icc (-a) a := Iff.rfl
    by_cases h₁ : z.1 ∈ Icc (-a) a <;> by_cases h₂ : ρ * z.1 + d * z.2 ∈ Icc (-a) a <;>
      simp only [I, J, Set.indicator, he, h₁, h₂, Pi.one_apply, and_self, and_true, and_false,
        ite_true, ite_false, mul_one, mul_zero]
  let F (x : ℝ) := cdf G (a / d - ρ * x / d) - cdf G (-(a / d) - ρ * x / d)
  have hIc : Integrable (fun x ↦ I x - p) G := hi.sub (integrable_const p)
  have hcenter : ∫ x, (I x - p) ∂G = 0 := by
    rw [integral_sub hi (integrable_const _), hmeanI]
    simp
  have hprod := hint _ (hI.sub_const p) hc
  have hf : Integrable (fun x ↦ (I x - p) * F x) G := by
    simpa only [integral_const_mul, coverage_affine_integral ha hd, F, J, I] using
      hprod.integral_prod_left
  have hFc : Integrable (fun x ↦ (I x - p) * F 0) G := hIc.mul_const _
  have hdiff : N.real S - p ^ 2 = ∫ x, (I x - p) * (F x - F 0) ∂G := by
    calc
      _ = ∫ z : ℝ × ℝ, (I z.1 - p) * J z ∂μ := by
        simp_rw [sub_mul]
        rw [integral_sub (hint I hI hb) (hj.const_mul p), hjoint, integral_const_mul, hmeanJ]
        ring
      _ = ∫ x, (I x - p) * F x ∂G := by
        rw [integral_prod _ hprod]
        simp_rw [integral_const_mul, J, I, coverage_affine_integral ha hd, F]
      _ = _ := by
        simp_rw [mul_sub]
        rw [integral_sub hf hFc, integral_mul_const, hcenter, zero_mul, sub_zero]
  have hdom (x : ℝ) : ‖(I x - p) * (F x - F 0)‖ ≤ (4 * ρ ^ 2) * x ^ 2 := by
    have h := coverage_std_shift_bound (a / d) (ρ * x / d)
    rw [norm_mul, Real.norm_eq_abs (F x - F 0)]
    calc
      _ ≤ 1 * (2 * (ρ * x / d) ^ 2) :=
        mul_le_mul (hc x) (by simpa [F] using h) (abs_nonneg _) zero_le_one
      _ ≤ _ := by
        rw [one_mul, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < d ^ 2), hd₂]
        nlinarith [mul_nonneg (show 0 ≤ 4 * (1 - ρ ^ 2) - 2 by linarith)
          (show 0 ≤ ρ ^ 2 * x ^ 2 by positivity)]
  have hsq : ∫ x : ℝ, x ^ 2 ∂G = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (X := fun x : ℝ ↦ x) measurable_id.aemeasurable,
      integral_id_gaussianReal, NNReal.coe_one] at h
    simpa only [sub_zero] using h
  rw [hdiff, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hq : Integrable (fun x : ℝ ↦ x ^ 2) G :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hDiffI : Integrable (fun x ↦ (I x - p) * (F x - F 0)) G := by
    simp_rw [mul_sub]
    exact hf.sub hFc
  refine (integral_mono hDiffI.norm (hq.const_mul (4 * ρ ^ 2)) hdom).trans_eq ?_
  rw [integral_const_mul, hsq, mul_one]

/-- For a centered Gaussian pair with common standard deviation `d`, the difference between
the symmetric square probability and the product of marginal probabilities is at most `4ρ²`
in absolute value when `|ρ| ≤ 1 / 2`, uniformly in the half width `a`. -/
theorem abs_gaussian_square_probability_sub_product_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {d a ρ : ℝ}
    (hd : 0 < d) (ha : 0 ≤ a) (hρ : |ρ| ≤ 1 / 2)
    (hXY : HasLaw (fun ω ↦ WithLp.toLp 2 ![X ω / d, Y ω / d])
      (multivariateGaussian 0 (Matrix.of fun k l : Fin 2 ↦ if k = l then 1 else ρ)) P) :
    |P.real {ω | |X ω| ≤ a ∧ |Y ω| ≤ a} -
      P.real {ω | |X ω| ≤ a} * P.real {ω | |Y ω| ≤ a}| ≤ 4 * ρ ^ 2 := by
  let b := a / d
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 ∈ Icc (-b) b ∧ z 1 ∈ Icc (-b) b}
  have hS : MeasurableSet S :=
    (measurableSet_Icc.preimage (by fun_prop)).inter (measurableSet_Icc.preimage (by fun_prop))
  have hρ₂ : ρ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.2 hρ) (show 0 ≤ 1 / 2 + |ρ| by positivity)]
  have hR := (coverage_pair_affine hρ₂).1
  have hX := (coverage_pair_marginal hR 0).fun_comp hXY
  have hY := (coverage_pair_marginal hR 1).fun_comp hXY
  have he (x : ℝ) : x / d ∈ Icc (-b) b ↔ |x| ≤ a := by
    change -(a / d) ≤ x / d ∧ x / d ≤ a / d ↔ |x| ≤ a
    rw [← neg_div, div_le_div_iff_of_pos_right hd, div_le_div_iff_of_pos_right hd, abs_le]
  have hx : P.real {ω | |X ω| ≤ a} = (G).real (Icc (-b) b) := by
    have h := hX.measureReal_eq (p := fun x ↦ x ∈ Icc (-b) b) measurableSet_Icc
    change P.real {ω | X ω / d ∈ Icc (-b) b} = _ at h
    simpa only [he, ofPred_mem_eq] using h
  have hy : P.real {ω | |Y ω| ≤ a} = (G).real (Icc (-b) b) := by
    have h := hY.measureReal_eq (p := fun x ↦ x ∈ Icc (-b) b) measurableSet_Icc
    change P.real {ω | Y ω / d ∈ Icc (-b) b} = _ at h
    simpa only [he, ofPred_mem_eq] using h
  have hxy : P.real {ω | |X ω| ≤ a ∧ |Y ω| ≤ a} =
      (multivariateGaussian 0 (coverageCorrMatrix ρ)).real S := by
    have h := hXY.measureReal_eq (p := fun z ↦ z ∈ S) hS
    change P.real {ω | X ω / d ∈ Icc (-b) b ∧ Y ω / d ∈ Icc (-b) b} = _ at h
    simpa only [he, ofPred_mem_eq, coverageCorrMatrix] using h
  rw [hx, hy, hxy, ← pow_two]
  exact coverage_square_quadratic (div_nonneg ha hd.le) hρ

private theorem coverage_square_orthants {ρ a : ℝ} (ha : 0 ≤ a)
    (hR : (coverageCorrMatrix ρ).PosSemidef) :
    let N := multivariateGaussian 0 (coverageCorrMatrix ρ)
    N.real {z | z 0 ∈ Icc (-a) a ∧ z 1 ∈ Icc (-a) a} =
      fixedWidthNormalOrthant ρ a a - fixedWidthNormalOrthant ρ (-a) a -
        fixedWidthNormalOrthant ρ a (-a) + fixedWidthNormalOrthant ρ (-a) (-a) := by
  intro N
  let O (x y : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 ≤ x ∧ z 1 ≤ y}
  have hO (x y : ℝ) : MeasurableSet (O x y) :=
    (measurableSet_le (f := fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (by fun_prop) (g := fun _ ↦ x) measurable_const).inter
      (measurableSet_le (f := fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
        (by fun_prop) (g := fun _ ↦ y) measurable_const)
  have hsub : O (-a) a ∪ O a (-a) ⊆ O a a := by
    rintro z (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact ⟨hx.trans (by linarith), hy⟩
    · exact ⟨hx, hy.trans (by linarith)⟩
  have hinter : O (-a) a ∩ O a (-a) = O (-a) (-a) := by
    ext z
    constructor
    · exact fun h ↦ ⟨h.1.1, h.2.2⟩
    · exact fun h ↦ ⟨⟨h.1, h.2.trans (by linarith)⟩, ⟨h.1.trans (by linarith), h.2⟩⟩
  have hn (i : Fin 2) : ∀ᵐ z ∂N, z i ≠ -a := by
    let := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [ae_iff]
    push Not
    rw [(coverage_pair_marginal hR i).measure_eq (p := fun x ↦ x = -a)
      (measurableSet_singleton _)]
    exact measure_singleton _
  have hcut : {z | z 0 ∈ Icc (-a) a ∧ z 1 ∈ Icc (-a) a} =ᵐ[N]
      O a a \ (O (-a) a ∪ O a (-a)) := by
    filter_upwards [hn 0, hn 1] with z h₀ h₁
    simp only [O, Set.mem_sdiff, mem_union, Set.mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨⟨hxl, hxu⟩, ⟨hyl, hyu⟩⟩
      exact ⟨⟨hxu, hyu⟩, fun h ↦ h.elim (fun hx ↦ h₀ (le_antisymm hx.1 hxl))
        (fun hy ↦ h₁ (le_antisymm hy.2 hyl))⟩
    · rintro ⟨⟨hx, hy⟩, hnot⟩
      exact ⟨⟨le_of_not_ge fun h ↦ hnot (Or.inl ⟨h, hy⟩), hx⟩,
        ⟨le_of_not_ge fun h ↦ hnot (Or.inr ⟨hx, h⟩), hy⟩⟩
  have hadd := measureReal_union_add_inter (μ := N) (s := O (-a) a) (hO a (-a))
  rw [hinter] at hadd
  rw [measureReal_congr hcut, measureReal_sdiff hsub ((hO _ _).union (hO _ _))]
  change N.real (O a a) - N.real (O (-a) a ∪ O a (-a)) =
    N.real (O a a) - N.real (O (-a) a) - N.real (O a (-a)) + N.real (O (-a) (-a))
  linarith

/-- The alternating sum of the four Gaussian lower orthant probabilities differs from the
squared marginal coverage by at most `4ρ²` in absolute value. -/
theorem abs_fixedWidthNormalOrthants_sub_sq_le {ρ a : ℝ} (hρ : |ρ| ≤ 1 / 2) (ha : 0 ≤ a) :
    let p := cdf (gaussianReal 0 1) a - cdf (gaussianReal 0 1) (-a)
    let q := fixedWidthNormalOrthant ρ a a - fixedWidthNormalOrthant ρ (-a) a -
      fixedWidthNormalOrthant ρ a (-a) + fixedWidthNormalOrthant ρ (-a) (-a)
    |q - p ^ 2| ≤ 4 * ρ ^ 2 := by
  intro p q
  have hρ₂ : ρ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.2 hρ) (show 0 ≤ 1 / 2 + |ρ| by positivity)]
  have h := coverage_square_quadratic ha hρ
  dsimp only at h
  rwa [coverage_square_orthants ha (coverage_pair_affine hρ₂).1,
    coverage_std_Icc (by linarith : -a ≤ a)] at h

/-- The CDF difference in the Gaussian residual moment formula and its binomial variance factor
converge to their population counterparts. -/
theorem tendsto_fixedWidthNormal_residual_probability {s : ℝ≥0} (hs : s ≠ 0) {w : ℝ} :
    let a (n : ℕ) := w / √((s : ℝ) * (1 - (n : ℝ)⁻¹))
    let pN (n : ℕ) := cdf (gaussianReal 0 1) (a n) - cdf (gaussianReal 0 1) (-(a n))
    let p := cdf (gaussianReal 0 1) (w / √(s : ℝ)) -
      cdf (gaussianReal 0 1) (-(w / √(s : ℝ)))
    Tendsto pN atTop (𝓝 p) ∧ Tendsto (fun n ↦ pN n * (1 - pN n)) atTop (𝓝 (p * (1 - p))) := by
  intro a pN p
  have hInv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hone : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hvar : Tendsto (fun n : ℕ ↦ (s : ℝ) * (1 - (n : ℝ)⁻¹)) atTop (𝓝 (s : ℝ)) := by
    simpa only [sub_zero, mul_one] using (hone.sub hInv).const_mul (s : ℝ)
  have hsd : Tendsto (fun n : ℕ ↦ √((s : ℝ) * (1 - (n : ℝ)⁻¹))) atTop (𝓝 √(s : ℝ)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hvar
  have hsqrt : √(s : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hs)).ne'
  have ha : Tendsto a atTop (𝓝 (w / √(s : ℝ))) := tendsto_const_nhds.div hsd hsqrt
  have hc (x : ℝ) : ContinuousAt (cdf G) x := (coverage_std_cdf_derivative x).continuousAt
  have hp : Tendsto pN atTop (𝓝 p) := ((hc _).tendsto.comp ha).sub ((hc _).tendsto.comp ha.neg)
  exact ⟨hp, hp.mul (hone.sub hp)⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℕ → Ω → ℝ}

/-- With i.i.d. Gaussian estimates and positive fixed half width, the scaled exact variance tends
to the binomial variance factor for the population interval probability. -/
theorem tendsto_scaled_variance_fixedWidthBiasElimCoverage_gaussian
    (hT : IsIIDSample T P) {m : ℝ} {s : ℝ≥0} (hs : s ≠ 0)
    (hlaw : HasLaw (T 0) (gaussianReal m s) P) {w : ℝ} (hw : 0 < w) :
    let p := cdf (gaussianReal 0 1) (w / √(s : ℝ)) -
      cdf (gaussianReal 0 1) (-(w / √(s : ℝ)))
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Var[fixedWidthBiasElimCoverage w T n; P])
      atTop (𝓝 (p * (1 - p))) := by
  intro p
  let k (n : ℕ) := (n : ℝ) - 1
  let ρ (n : ℕ) := -(1 / k n)
  let a (n : ℕ) := w / √((s : ℝ) * (1 - (n : ℝ)⁻¹))
  let pN (n : ℕ) := cdf G (a n) - cdf G (-(a n))
  let q (n : ℕ) := fixedWidthNormalOrthant (ρ n) (a n) (a n) -
    fixedWidthNormalOrthant (ρ n) (-(a n)) (a n) -
    fixedWidthNormalOrthant (ρ n) (a n) (-(a n)) +
    fixedWidthNormalOrthant (ρ n) (-(a n)) (-(a n))
  have hBern : Tendsto (fun n ↦ pN n * (1 - pN n)) atTop (𝓝 (p * (1 - p))) :=
    (tendsto_fixedWidthNormal_residual_probability hs (w := w)).2
  have hk : Tendsto k atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop
  have hcov : Tendsto (fun n ↦ k n * (q n - pN n ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hk.const_div_atTop 4)
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hk₂ : 2 ≤ k n := by dsimp [k]; linarith
    have hk₀ : 0 < k n := by linarith
    have hρ : |ρ n| ≤ 1 / 2 := by
      rw [show ρ n = -(1 / k n) from rfl, abs_neg, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hk₂
    have ha : 0 ≤ a n := div_nonneg hw.le (Real.sqrt_nonneg _)
    have hq : |q n - pN n ^ 2| ≤ 4 * ρ n ^ 2 := abs_fixedWidthNormalOrthants_sub_sq_le hρ ha
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hk₀]
    calc
      _ ≤ k n * (4 * ρ n ^ 2) := mul_le_mul_of_nonneg_left hq hk₀.le
      _ = _ := by
        dsimp only [ρ]
        field_simp [hk₀.ne']
  have hsum : Tendsto (fun n ↦ pN n * (1 - pN n) + k n * (q n - pN n ^ 2)) atTop
      (𝓝 (p * (1 - p))) := by
    simpa only [add_zero] using hBern.add hcov
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hs' : 0 < (s : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 hs
  have hlaw' : HasLaw (T 0) (gaussianReal m (s : ℝ).toNNReal) P := by simpa using hlaw
  have hv : Var[fixedWidthBiasElimCoverage w T n; P] =
      pN n * (1 - pN n) / n + k n / n * (q n - pN n ^ 2) :=
    (fixedWidthBiasElimCoverage_normal_moments (by omega : 2 ≤ n) hT hs' hlaw' hw.le).2
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [hv]
  field_simp [hn₀]

end CausalInference.SimulationPerformance
