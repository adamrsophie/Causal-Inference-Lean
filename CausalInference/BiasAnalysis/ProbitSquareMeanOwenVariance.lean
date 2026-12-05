/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.ProbitSquareMeanOwen

/-!
# Variance of the normal probability integral transform at fixed standardized mean

## Main results

* `strictMono_variance_cdf_gaussianReal_owen_fixed_h`: strict increase in normal variance.
* `tendsto_variance_cdf_gaussianReal_owen_fixed_h`: the limit is the Bernoulli variance.
* `variance_owen_eq_arcsin_zero_mean`: the centered T and arcsine expressions coincide.
* `variance_cdf_gaussianReal_owen_le_arctan`, `variance_cdf_gaussianReal_owen_le_arctan_sqrt`:
  explicit exponential and arctangent upper bounds.

## References

* D. B. Owen (1956), Tables for computing bivariate normal probabilities,
  Annals of Mathematical Statistics 27, 1075 to 1090.
-/

@[expose] public section

namespace CausalInference.BiasAnalysis.ProbitSquareMean

open MeasureTheory ProbabilityTheory Set Filter Topology Real Distributions
open scoped Real NNReal

local notation "Φ" => cdf (gaussianReal 0 1)

private theorem variance_owen_fixed_h_formula (h : ℝ) (v : ℝ≥0) :
    Var[Φ; gaussianReal (h * √(1 + v)) v] =
      Φ h * (1 - Φ h) - 2 * owenT h (1 / √(1 + 2 * (v : ℝ))) := by
  rw [variance_cdf_gaussianReal_owen]
  rw [mul_div_cancel_right₀ h (by positivity : √(1 + (v : ℝ)) ≠ 0)]

/-- At fixed standardized mean the variance of the transform strictly increases with the
normal variance. -/
theorem strictMono_variance_cdf_gaussianReal_owen_fixed_h (h : ℝ) :
    StrictMono fun v : ℝ≥0 => Var[Φ; gaussianReal (h * √(1 + v)) v] := by
  intro a b hab
  have hab' : (a : ℝ) < b := hab
  have hs : √(1 + 2 * (a : ℝ)) < √(1 + 2 * (b : ℝ)) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have ht := strictMono_owenT h (one_div_lt_one_div_of_lt (by positivity) hs)
  simp only [variance_owen_fixed_h_formula]
  linarith

/-- At fixed standardized mean the variance tends to the Bernoulli variance at parameter Φ(h). -/
theorem tendsto_variance_cdf_gaussianReal_owen_fixed_h (h : ℝ) :
    Tendsto (fun v : ℝ≥0 => Var[Φ; gaussianReal (h * √(1 + v)) v]) atTop
      (𝓝 (Φ h * (1 - Φ h))) := by
  let a (v : ℝ≥0) : ℝ := 1 / √(1 + 2 * (v : ℝ))
  have hv : Tendsto (fun v : ℝ≥0 => (v : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.2 tendsto_id
  have hl : Tendsto (fun v : ℝ≥0 => 1 + 2 * (v : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (hv.const_mul_atTop two_pos)
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [a, one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hl)
  have hu : Tendsto (fun v => arctan (a v) / (2 * π) * exp (-(h ^ 2 / 2))) atTop (𝓝 0) := by
    simpa only [arctan_zero, zero_div, zero_mul, Function.comp_apply] using
      (((continuous_arctan.tendsto 0).comp ha).div_const (2 * π)).mul_const (exp (-(h ^ 2 / 2)))
  have ht : Tendsto (fun v => owenT h (a v)) atTop (𝓝 0) := by
    refine squeeze_zero (fun v => ?_)
      (fun v => owenT_le_exp_mul_arctan h (by dsimp [a]; positivity)) hu
    rw [← owenT_zero_right h]
    exact (strictMono_owenT h).monotone (by dsimp [a]; positivity)
  simp only [variance_owen_fixed_h_formula]
  simpa only [a, mul_zero, sub_zero] using (tendsto_const_nhds (x := Φ h * (1 - Φ h))).sub
    (ht.const_mul 2)

/-- The centered T variance expression is the arcsine of the induced correlation divided by
twice pi. -/
theorem variance_owen_eq_arcsin_zero_mean (v : ℝ≥0) :
    Φ 0 * (1 - Φ 0) - 2 * owenT 0 (1 / √(1 + 2 * (v : ℝ))) =
      arcsin ((v : ℝ) / (1 + v)) / (2 * π) := by
  have h := variance_cdf_gaussianReal_owen 0 v
  dsimp only at h
  rw [zero_div, variance_cdf_gaussianReal_zero] at h
  exact h.symm

private theorem owenT_increment_bound (h : ℝ) {a : ℝ} (ha : a ≤ 1) :
    owenT h 1 - owenT h a ≤ exp (-(h ^ 2 / 2)) * (owenT 0 1 - owenT 0 a) := by
  have hc (z : ℝ) : Continuous (owenKernel z) := by
    unfold owenKernel
    exact Continuous.div (by fun_prop) (by fun_prop) fun _ => by positivity
  have hd (z : ℝ) : owenT z 1 - owenT z a = (∫ x in a..1, owenKernel z x) / (2 * π) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hc z).intervalIntegrable 0 a) ((hc z).intervalIntegrable a 1)
    rw [owenT, owenT, ← sub_div, ← hadd]
    ring
  have hbound (x : ℝ) : owenKernel h x ≤ exp (-(h ^ 2 / 2)) * owenKernel 0 x := by
    simp only [owenKernel, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div, neg_zero,
      exp_zero, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by nlinarith [sq_nonneg (h * x)]))
      (by positivity)
  have hi := intervalIntegral.integral_mono (μ := volume) ha ((hc h).intervalIntegrable a 1)
    ((continuous_const.mul (hc 0)).intervalIntegrable a 1) hbound
  rw [Pi.mul_def, intervalIntegral.integral_const_mul] at hi
  have hj := div_le_div_of_nonneg_right hi (show 0 ≤ 2 * π by positivity)
  rwa [mul_div_assoc, ← hd h, ← hd 0] at hj

private theorem owen_arcsin_corr_eq_arctan (v : ℝ≥0) :
    arcsin ((v : ℝ) / (1 + v)) = arctan ((v : ℝ) / √(1 + 2 * (v : ℝ))) := by
  obtain ⟨h₀, h₁⟩ := probitCorr_mem v
  have hρ : (v : ℝ) / (1 + v) ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, h₁⟩
  have hn : 0 < 1 + (v : ℝ) := by positivity
  have hs : 0 < √(1 + 2 * (v : ℝ)) := by positivity
  have he : 1 - ((v : ℝ) / (1 + v)) ^ 2 = (1 + 2 * (v : ℝ)) / (1 + v) ^ 2 := by
    field_simp
    ring
  rw [arcsin_eq_arctan hρ, he, Real.sqrt_div (by positivity), Real.sqrt_sq hn.le]
  congr 1
  field_simp

/-- An arctangent upper bound multiplied by the Gaussian threshold factor. -/
theorem variance_cdf_gaussianReal_owen_le_arctan (m : ℝ) (v : ℝ≥0) :
    Var[Φ; gaussianReal m v] ≤
      exp (-((m / √(1 + v)) ^ 2 / 2)) *
        (arctan ((v : ℝ) / √(1 + 2 * (v : ℝ))) / (2 * π)) := by
  let h := m / √(1 + v)
  let a : ℝ := 1 / √(1 + 2 * (v : ℝ))
  have hs : 1 ≤ √(1 + 2 * (v : ℝ)) := by
    calc
      1 = √(1 : ℝ) := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith [v.coe_nonneg])
  have ha : a ≤ 1 := (div_le_one (by positivity)).2 hs
  have hcen := variance_owen_eq_arcsin_zero_mean v
  rw [owen_arcsin_corr_eq_arctan] at hcen
  change Var[Φ; gaussianReal m v] ≤
    exp (-(h ^ 2 / 2)) * (arctan ((v : ℝ) / √(1 + 2 * (v : ℝ))) / (2 * π))
  calc
    _ = 2 * (owenT h 1 - owenT h a) := by
      rw [variance_cdf_gaussianReal_owen, owenT_one]
      change Φ h * (1 - Φ h) - 2 * owenT h a = _
      ring
    _ ≤ exp (-(h ^ 2 / 2)) * (2 * (owenT 0 1 - owenT 0 a)) := by
      linarith [owenT_increment_bound h ha]
    _ = _ := by
      rw [← hcen, owenT_one]
      ring

/-- A bound with the arctangent of the square root of the variance times the variance plus two. -/
theorem variance_cdf_gaussianReal_owen_le_arctan_sqrt (m : ℝ) (v : ℝ≥0) :
    Var[Φ; gaussianReal m v] ≤
      exp (-((m / √(1 + v)) ^ 2 / 2)) * (arctan √((v : ℝ) * (v + 2)) / (2 * π)) := by
  have hs : 1 ≤ √(1 + 2 * (v : ℝ)) := by
    calc
      1 = √(1 : ℝ) := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith [v.coe_nonneg])
  have ht : (v : ℝ) ≤ √((v : ℝ) * (v + 2)) := by
    calc
      (v : ℝ) = √((v : ℝ) ^ 2) := (Real.sqrt_sq v.coe_nonneg).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [v.coe_nonneg])
  refine (variance_cdf_gaussianReal_owen_le_arctan m v).trans ?_
  gcongr
  exact (div_le_self v.coe_nonneg hs).trans ht

end CausalInference.BiasAnalysis.ProbitSquareMean
