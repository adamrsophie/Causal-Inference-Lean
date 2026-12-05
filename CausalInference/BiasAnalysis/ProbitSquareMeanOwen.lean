/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.ProbitSquareMean
public import CausalInference.BiasAnalysis.OwenTOrthant

/-!
# Normal probability integral transform moments through Owen's T

## Main results

* `integral_cdf_sq_gaussianReal_owen`, `variance_cdf_gaussianReal_owen`: the second moment
  and variance at arbitrary mean and nonnegative variance.
* `second_moment_owen_eq_arcsin_zero_mean`: the centered second moment in arcsine form.
* `integral_cdf_sq_gaussianReal_owen_var_zero`, `variance_cdf_gaussianReal_owen_var_zero`:
  the second moment and variance for a constant normal variable.

## References

* D. B. Owen (1956), Tables for computing bivariate normal probabilities,
  Annals of Mathematical Statistics 27, 1075 to 1090.
-/

@[expose] public section

namespace CausalInference.BiasAnalysis.ProbitSquareMean

open MeasureTheory ProbabilityTheory Set Real Distributions
open scoped Real NNReal

local notation "Φ" => cdf (gaussianReal 0 1)

private theorem owen_probit_slope (v : ℝ≥0) :
    √((1 - (v : ℝ) / (1 + v)) / (1 + (v : ℝ) / (1 + v))) = 1 / √(1 + 2 * (v : ℝ)) := by
  have hs : (1 + (v : ℝ)) ≠ 0 := by positivity
  have ht : (1 + 2 * (v : ℝ)) ≠ 0 := by positivity
  have hn : 1 - (v : ℝ) / (1 + v) = 1 / (1 + v) := by
    field_simp
    ring
  have hd : 1 + (v : ℝ) / (1 + v) = (1 + 2 * (v : ℝ)) / (1 + v) := by
    field_simp
    ring
  rw [hn, hd, show (1 / (1 + (v : ℝ))) / ((1 + 2 * (v : ℝ)) / (1 + v)) =
    1 / (1 + 2 * (v : ℝ)) by field_simp, Real.sqrt_div (by norm_num), Real.sqrt_one]

private theorem owen_probit_corr_mem (v : ℝ≥0) : (v : ℝ) / (1 + v) ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := probitCorr_mem v
  exact ⟨(by norm_num : (-1 : ℝ) < 0).trans_le h₀, h₁⟩

/-- The normal probability integral transform second moment in terms of Owen's T. -/
theorem integral_cdf_sq_gaussianReal_owen (m : ℝ) (v : ℝ≥0) :
    let h := m / √(1 + v)
    ∫ z, Φ z ^ 2 ∂gaussianReal m v = Φ h - 2 * owenT h (1 / √(1 + 2 * (v : ℝ))) := by
  dsimp only
  rw [integral_cdf_sq_gaussianReal, bivariateNormal_upper_owenT (owen_probit_corr_mem v)]
  simp only [owen_probit_slope]

/-- The variance of the normal probability integral transform in terms of Owen's T. -/
theorem variance_cdf_gaussianReal_owen (m : ℝ) (v : ℝ≥0) :
    let h := m / √(1 + v)
    Var[Φ; gaussianReal m v] = Φ h * (1 - Φ h) - 2 * owenT h (1 / √(1 + 2 * (v : ℝ))) := by
  dsimp only
  rw [variance_cdf_gaussianReal, bivariateNormal_upper_owenT (owen_probit_corr_mem v)]
  simp only [owen_probit_slope]
  ring

/-- The centered second moment in the T formula equals the arcsine expression. -/
theorem second_moment_owen_eq_arcsin_zero_mean (v : ℝ≥0) :
    Φ 0 - 2 * owenT 0 (1 / √(1 + 2 * (v : ℝ))) =
      1 / 4 + arcsin ((v : ℝ) / (1 + v)) / (2 * π) := by
  have h := integral_cdf_sq_gaussianReal_owen 0 v
  dsimp only at h
  rw [zero_div, integral_cdf_sq_gaussianReal_zero] at h
  exact h.symm

/-- At zero variance the second moment is the squared CDF at the constant mean. -/
theorem integral_cdf_sq_gaussianReal_owen_var_zero (m : ℝ) :
    ∫ z, Φ z ^ 2 ∂gaussianReal m 0 = Φ m ^ 2 := by
  rw [integral_cdf_sq_gaussianReal_owen]
  simp only [NNReal.coe_zero, add_zero, mul_zero, Real.sqrt_one, div_one]
  rw [owenT_one]
  ring

/-- At zero normal variance the transform is constant and has variance zero. -/
theorem variance_cdf_gaussianReal_owen_var_zero (m : ℝ) :
    Var[Φ; gaussianReal m 0] = 0 := by
  rw [variance_cdf_gaussianReal_owen]
  simp only [NNReal.coe_zero, add_zero, mul_zero, Real.sqrt_one, div_one]
  rw [owenT_one]
  ring

end CausalInference.BiasAnalysis.ProbitSquareMean
