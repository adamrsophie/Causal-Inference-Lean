/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.ProbitSquareMean

/-!
# The second moment of a normal probability integral transform: instances

## Main results

* `integral_cdf_sq_stdNormal`, `variance_cdf_stdNormal`: for `Z ~ N(0, 1)`, `E[Φ(Z)²] = 1/3` and
  `Var Φ(Z) = 1/12`, the moments of the uniform law on `(0, 1)`.
* `integral_cdf_sq_one_one`: for `Z ~ N(1, 1)`, `E[Φ(Z)²]` is the probability that a standard
  bivariate normal pair with correlation `1/2` exceeds `(-1/√2, -1/√2)`.
* `variance_cdf_one_lt_two`: for `m = 0` the variance at `σ = 1` is below that at `σ = 2`.
-/

@[expose] public section

namespace CausalInference

namespace BiasAnalysis

namespace ProbitSquareMean

open MeasureTheory ProbabilityTheory Set Distributions
open scoped Real NNReal

theorem arcsin_half_div : Real.arcsin ((1 : ℝ) / (1 + 1)) = π / 6 := by
  rw [show (1 : ℝ) / (1 + 1) = Real.sin (π / 6) by rw [Real.sin_pi_div_six]; norm_num,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

theorem integral_cdf_sq_stdNormal :
    ∫ z, cdf (gaussianReal 0 1) z ^ 2 ∂gaussianReal 0 1 = 1 / 3 := by
  rw [integral_cdf_sq_gaussianReal_zero]
  simp only [NNReal.coe_one]
  rw [arcsin_half_div]
  field_simp
  ring

theorem variance_cdf_stdNormal : Var[cdf (gaussianReal 0 1); gaussianReal 0 1] = 1 / 12 := by
  rw [variance_cdf_gaussianReal_zero]
  simp only [NNReal.coe_one]
  rw [arcsin_half_div]
  field_simp
  ring

theorem integral_cdf_sq_one_one :
    ∫ z, cdf (gaussianReal 0 1) z ^ 2 ∂gaussianReal 1 1 =
      (bivariateNormal (1 / 2)).real {x | -(1 / √2) < x 0 ∧ -(1 / √2) < x 1} := by
  rw [integral_cdf_sq_gaussianReal]
  norm_num

theorem variance_cdf_one_lt_two :
    Var[cdf (gaussianReal 0 1); gaussianReal 0 ((1 : ℝ) ^ 2).toNNReal] <
      Var[cdf (gaussianReal 0 1); gaussianReal 0 ((2 : ℝ) ^ 2).toNNReal] :=
  strictMonoOn_variance_cdf_gaussianReal_sd (by norm_num : (1 : ℝ) ∈ Ici 0)
    (by norm_num : (2 : ℝ) ∈ Ici 0) one_lt_two

end ProbitSquareMean

end BiasAnalysis

end CausalInference
