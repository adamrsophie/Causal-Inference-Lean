/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.SimulationPerformanceCoverageVariance

/-!
# Examples of Gaussian fixed width coverage variance

## Main results

* `gaussian_square_probability_quarter_bound` gives the bound for correlation `-1 / 4`.
* `fixedWidthNormal_unit_residual_probability_limit` gives the two standard normal marginal limits.
* `fixedWidthCoverage_gaussian_unit_variance_agreement` identifies the common variance limit.

## References

* T. P. Morris, I. R. White and M. J. Crowther (2019), *Using simulation studies to evaluate
  statistical methods*, Statistics in Medicine 38, 2074 to 2102, Table 6 (coverage estimand).
-/

@[expose] public section

namespace CausalInference.SimulationPerformance

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology NNReal

/-- At correlation negative one quarter, the bound is one quarter for symmetric half width two
and common standard deviation two, or half width one in standardized units. -/
theorem gaussian_square_probability_quarter_bound :
    let ρ : ℝ := -1 / 4
    let N := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      (Matrix.of fun k l ↦ if k = l then 1 else ρ)
    let p := cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (-1)
    let q := fixedWidthNormalOrthant ρ 1 1 - fixedWidthNormalOrthant ρ (-1) 1 -
      fixedWidthNormalOrthant ρ 1 (-1) + fixedWidthNormalOrthant ρ (-1) (-1)
    |N.real {z | |2 * z 0| ≤ 2 ∧ |2 * z 1| ≤ 2} -
      N.real {z | |2 * z 0| ≤ 2} * N.real {z | |2 * z 1| ≤ 2}| ≤ 1 / 4 ∧
      |q - p ^ 2| ≤ 1 / 4 := by
  intro ρ N p q
  have hρ : |ρ| ≤ 1 / 2 := by norm_num [ρ]
  have hconst : 4 * ρ ^ 2 = 1 / 4 := by norm_num [ρ]
  have hId : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![2 * z 0 / 2, 2 * z 1 / 2]) = id := by
    funext z
    ext i
    fin_cases i
    · change 2 * z 0 / 2 = z 0
      ring
    · change 2 * z 1 / 2 = z 1
      ring
  have hlaw : HasLaw (fun z : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![2 * z 0 / 2, 2 * z 1 / 2]) N N := hId ▸ HasLaw.id
  constructor
  · rw [← hconst]
    exact abs_gaussian_square_probability_sub_product_le (by norm_num : 0 < (2 : ℝ))
      (by norm_num : 0 ≤ (2 : ℝ)) hρ hlaw
  · rw [← hconst]
    exact abs_fixedWidthNormalOrthants_sub_sq_le hρ (by norm_num : 0 ≤ (1 : ℝ))

/-- For standard normal estimates and half width one, the residual probability tends to
`Φ(1) - Φ(-1)` and the binomial variance factor tends to `p * (1 - p)`. -/
theorem fixedWidthNormal_unit_residual_probability_limit :
    let a (n : ℕ) := 1 / √(1 - (n : ℝ)⁻¹)
    let pN (n : ℕ) := cdf (gaussianReal 0 1) (a n) - cdf (gaussianReal 0 1) (-(a n))
    let p := cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (-1)
    Tendsto pN atTop (𝓝 p) ∧ Tendsto (fun n ↦ pN n * (1 - pN n)) atTop (𝓝 (p * (1 - p))) := by
  simpa only [NNReal.coe_one, one_mul, Real.sqrt_one, div_one] using
    tendsto_fixedWidthNormal_residual_probability (s := 1) one_ne_zero (w := 1)

/-- With standard normal estimates and half width one, the scaled exact variance tends to
the variance of the Gaussian limit distribution. Both equal the binomial variance factor for
the probability between negative one and one. -/
theorem fixedWidthCoverage_gaussian_unit_variance_agreement :
    let p := cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (-1)
    let L := gaussianReal 0 (p * (1 - p)).toNNReal
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (T : ℕ → Ω → ℝ),
      ∃ _ : IsProbabilityMeasure P, IsIIDSample T P ∧
        (∀ i, HasLaw (T i) (gaussianReal 0 1) P) ∧
        fixedWidthPopulationCoverage (P.map (T 0)) 0 1 0 = p ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) *
          (fixedWidthBiasElimCoverage 1 T n ω - p)) atTop id (fun _ ↦ P) L ∧
        Var[id; L] = p * (1 - p) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) * Var[fixedWidthBiasElimCoverage 1 T n; P])
          atTop (𝓝 (Var[id; L])) := by
  intro p L
  obtain ⟨Ω, _, P, T, hP, -, hT, hlaw⟩ := exists_isIIDSample (gaussianReal 0 1)
  let := hP
  have hm : P[T 0] = 0 := by rw [(hlaw 0).integral_eq, integral_id_gaussianReal]
  have hp₀ : 0 ≤ p := sub_nonneg.2 ((monotone_cdf _) (by norm_num))
  have hp₁ : p ≤ 1 := by
    dsimp [p]
    linarith [cdf_le_one (gaussianReal 0 1) 1, cdf_nonneg (gaussianReal 0 1) (-1)]
  have hv : Var[id; L] = p * (1 - p) := by
    dsimp only [L]
    rw [variance_id_gaussianReal, Real.coe_toNNReal _ (mul_nonneg hp₀ (sub_nonneg.2 hp₁))]
  have hCLT := fixedWidthBiasElimCoverage_gaussian_limit hT one_ne_zero (hlaw 0)
    (w := 1) zero_le_one
  refine ⟨Ω, inferInstance, P, T, hP, hT, hlaw, ?_, ?_, hv, ?_⟩
  · simpa only [p, hm, NNReal.coe_one, Real.sqrt_one, div_one] using hCLT.1
  · simpa only [L, p, NNReal.coe_one, Real.sqrt_one, div_one] using hCLT.2
  · rw [hv]
    simpa only [p, NNReal.coe_one, Real.sqrt_one, div_one] using
      tendsto_scaled_variance_fixedWidthBiasElimCoverage_gaussian hT one_ne_zero (hlaw 0)
        (w := 1) zero_lt_one

end CausalInference.SimulationPerformance
