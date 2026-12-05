/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.ProbitSquareMeanOwenVariance
public import CausalInference.BiasAnalysis.ProbitSquareMeanExamples

/-!
# Instances for the normal probability integral transform

## Main results

* `integral_cdf_sq_gaussianReal_owen_one_one`: the second moment for a normal variable
  with mean and variance both one.
* `variance_cdf_gaussianReal_owen_one_one`: the corresponding variance.

* `variance_owen_centered_unit`: the centered unit-variance T expression equals one twelfth.
* `variance_owen_unit_bounds`: numeric instances of the arctangent bounds.
* `variance_owen_fixed_one_zero_lt_one`: strict increase at standardized mean one.
* `owenT_unit_slope_at_upper_quartile`: exact values at a positive mean.

## References

* D. B. Owen (1956), Tables for computing bivariate normal probabilities,
  Annals of Mathematical Statistics 27, 1075 to 1090.
-/

@[expose] public section

namespace CausalInference.BiasAnalysis.ProbitSquareMean

open MeasureTheory ProbabilityTheory Set Distributions
open scoped Real NNReal

local notation "Φ" => cdf (gaussianReal 0 1)

/-- At unit mean and variance the threshold is the reciprocal square root of two and the
slope is the reciprocal square root of three. -/
theorem integral_cdf_sq_gaussianReal_owen_one_one :
    ∫ z, Φ z ^ 2 ∂gaussianReal 1 1 =
      Φ (1 / √2) - 2 * owenT (1 / √2) (1 / √3) := by
  rw [integral_cdf_sq_gaussianReal_owen]
  norm_num

/-- The variance at unit mean and variance in terms of the same threshold and slope. -/
theorem variance_cdf_gaussianReal_owen_one_one :
    Var[Φ; gaussianReal 1 1] =
      Φ (1 / √2) * (1 - Φ (1 / √2)) - 2 * owenT (1 / √2) (1 / √3) := by
  rw [variance_cdf_gaussianReal_owen]
  norm_num

/-- The centered unit-variance T expression equals the uniform variance one twelfth. -/
theorem variance_owen_centered_unit :
    Φ 0 * (1 - Φ 0) - 2 * owenT 0 (1 / √3) = 1 / 12 := by
  have h := variance_owen_eq_arcsin_zero_mean 1
  simp only [NNReal.coe_one] at h
  rw [arcsin_half_div] at h
  norm_num at h
  rw [one_div, h]
  have := Real.pi_pos
  field_simp
  norm_num

/-- At zero mean and unit variance the two upper bounds are one twelfth and one sixth. -/
theorem variance_owen_unit_bounds :
    Var[Φ; gaussianReal 0 1] ≤ 1 / 12 ∧ Var[Φ; gaussianReal 0 1] ≤ 1 / 6 := by
  have h := variance_cdf_gaussianReal_owen_le_arctan 0 1
  have hs := variance_cdf_gaussianReal_owen_le_arctan_sqrt 0 1
  norm_num at h hs
  have hh : π / 6 / (2 * π) = (1 / 12 : ℝ) := by
    have := Real.pi_pos
    field_simp
    norm_num
  have hhs : π / 3 / (2 * π) = (1 / 6 : ℝ) := by
    have := Real.pi_pos
    field_simp
    norm_num
  exact ⟨h.trans (le_of_eq hh), hs.trans (le_of_eq hhs)⟩

/-- At standardized mean one, increasing the normal variance from zero to one gives a
strictly positive transform variance. -/
theorem variance_owen_fixed_one_zero_lt_one :
    0 < Var[Φ; gaussianReal √2 1] := by
  have h := strictMono_variance_cdf_gaussianReal_owen_fixed_h 1
    (show (0 : ℝ≥0) < 1 by norm_num)
  simpa [variance_cdf_gaussianReal_owen_var_zero, one_add_one_eq_two] using h

/-- At the standard normal upper quartile the mean is positive. The unit-slope T value is
three thirty-seconds, and the transform of the constant normal has second moment nine
sixteenths and variance zero. -/
theorem owenT_unit_slope_at_upper_quartile :
    let m := quantile (gaussianReal 0 1) (3 / 4)
    0 < m ∧ owenT m 1 = 3 / 32 ∧
      (∫ z, Φ z ^ 2 ∂gaussianReal m 0) = 9 / 16 ∧ Var[Φ; gaussianReal m 0] = 0 := by
  let m := quantile (gaussianReal 0 1) (3 / 4)
  change 0 < m ∧ owenT m 1 = 3 / 32 ∧
    (∫ z, Φ z ^ 2 ∂gaussianReal m 0) = 9 / 16 ∧ Var[Φ; gaussianReal m 0] = 0
  have hc : Continuous Φ := continuous_iff_continuousAt.2 fun x =>
    (NetworkMetaRegression.hasDerivAt_cdf_stdNormal x).continuousAt
  have hm : Φ m = 3 / 4 := cdf_quantile (by norm_num : (3 / 4 : ℝ) ∈ Ioo 0 1) hc
  refine ⟨?_, ?_, ?_, variance_cdf_gaussianReal_owen_var_zero m⟩
  · by_contra! hn
    have h := monotone_cdf (gaussianReal 0 1) hn
    rw [hm, cdf_stdNormal_zero] at h
    norm_num at h
  · rw [owenT_one, hm]
    norm_num
  · rw [integral_cdf_sq_gaussianReal_owen_var_zero, hm]
    norm_num

end CausalInference.BiasAnalysis.ProbitSquareMean
