/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.PredictiveCriterion
public import CausalInference.PopulationAdjustment.SimulatedCovariatesMaximalCorrelationExamples

/-!
# Predictive criteria for a normal likelihood with a normal posterior of the mean

Let a data point `z` have the normal density `φ(r(z); η, s)` with known variance `s > 0` and mean
`η = μ(θ, z)`, and let the posterior law of `η` be `N(m, v)` with `v ≥ 0`. Then, for each point:

* the **predictive density** is `φ(r; m, s + v)` (`integral_gaussianPDFReal_gaussianReal`);
* `E log φ(r; η, s) = -log(2π s)/2 - ((r - m)² + v)/(2s)`
  (`integral_log_gaussianPDFReal_gaussianReal`);
* `Var log φ(r; η, s) = v²/(2s²) + v (r - m)²/s²`
  (`variance_log_gaussianPDFReal_gaussianReal`), from the moments `E Z³ = 0`, `E Z⁴ = 3` of
  `Z ~ N(0, 1)`.

Summing over the data gives closed forms of `lppd`, `p_WAIC1` and `p_WAIC2` for every posterior
under which each pointwise mean has a normal law (`lppd_normalDensity`,
`meanLogLik_normalDensity`, `pWaic1_normalDensity`, `pWaic2_normalDensity`), and `p_DIC`
(`pDic_normalDensity`). This covers the normal mean model with a flat or a
conjugate prior (Gelman, Hwang and Vehtari 2014, sections 4.1 and 4.2) and the normal linear
model with a flat prior.

## Main results

* `gaussianReal_eq_map_std`, `log_gaussianPDFReal`, `integral_sq_sub_gaussianReal`,
  `variance_sq_sub_gaussianReal`, `gaussianPDFReal_mul_gaussianPDFReal`,
  `integral_gaussianPDFReal_gaussianReal`, `integral_log_gaussianPDFReal_gaussianReal`,
  `variance_log_gaussianPDFReal_gaussianReal`.
* `predictiveDensity_normalDensity`, `lppd_normalDensity`, `meanLogLik_normalDensity`,
  `pWaic1_normalDensity`, `pWaic2_normalDensity`, `pDic_normalDensity`.

## References

* A. Gelman, J. Hwang and A. Vehtari, *Understanding predictive information criteria for
  Bayesian models*, Statistics and Computing 24 (2014), 997 to 1016.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open MeasureTheory ProbabilityTheory PopulationAdjustment
open scoped NNReal

/-! ### Moments of a normal law -/

section Moments

/-- `N(m, v)` is the image of `N(0, 1)` under `z ↦ m + √v z`. -/
theorem gaussianReal_eq_map_std (m : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    gaussianReal m v.toNNReal = (gaussianReal 0 1).map (fun z => m + √v * z) := by
  have h1 : (gaussianReal 0 1).map (fun z => m + √v * z) =
      ((gaussianReal 0 1).map (fun z => √v * z)).map (fun x => m + x) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [h1, gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt hv, Real.coe_toNNReal _ hv]

/-- Integrals under `N(m, v)` as integrals under `N(0, 1)`. -/
theorem integral_gaussianReal_eq_std (m : ℝ) {v : ℝ} (hv : 0 ≤ v) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (gaussianReal m v.toNNReal)) :
    ∫ x, f x ∂gaussianReal m v.toNNReal = ∫ z, f (m + √v * z) ∂gaussianReal 0 1 := by
  rw [gaussianReal_eq_map_std m hv] at hf ⊢
  exact integral_map (by fun_prop) hf

/-- **The log of the normal density**: `log φ(x; μ, s) = -log(2π s)/2 - (x - μ)²/(2s)`. -/
theorem log_gaussianPDFReal {s : ℝ} (hs : 0 < s) (μ x : ℝ) :
    Real.log (gaussianPDFReal μ s.toNNReal x) =
      -Real.log (2 * Real.pi * s) / 2 - (x - μ) ^ 2 / (2 * s) := by
  have ha : 0 < 2 * Real.pi * s := by positivity
  rw [gaussianPDFReal, Real.coe_toNNReal _ hs.le, Real.log_mul (by positivity)
    (Real.exp_pos _).ne', Real.log_inv, Real.log_sqrt ha.le, Real.log_exp]
  ring

/-- The polynomial moments of `Z ~ N(0, 1)` used below. -/
theorem integrable_pow_std (k : ℕ) : Integrable (fun z : ℝ => z ^ k) (gaussianReal 0 1) :=
  integrable_pow_stdNormal k

/-- `E Z = 0` for `Z ~ N(0, 1)`, written with an explicit first power. -/
lemma integral_pow_one_std : ∫ z, z ^ 1 ∂gaussianReal 0 1 = 0 := by
  simp

/-- `E (a - b Z)² = a² + b²` for `Z ~ N(0, 1)`. -/
theorem integral_sq_sub_mul_std (a b : ℝ) :
    ∫ z, (a - b * z) ^ 2 ∂gaussianReal 0 1 = a ^ 2 + b ^ 2 := by
  obtain ⟨-, m2, -, -⟩ := gaussian_moments
  have e : ∀ z : ℝ, (a - b * z) ^ 2 = a ^ 2 + (-2 * a * b) * z ^ 1 + b ^ 2 * z ^ 2 :=
    fun z => by ring
  simp_rw [e]
  have i := integrable_pow_std
  rw [integral_add (by fun_prop) ((i 2).const_mul _), integral_add (by fun_prop)
      ((i 1).const_mul _), integral_const_mul, integral_const_mul, integral_pow_one_std, m2]
  simp

/-- `E (a - b Z)⁴ = a⁴ + 6 a² b² + 3 b⁴` for `Z ~ N(0, 1)`. -/
theorem integral_pow_four_sub_mul_std (a b : ℝ) :
    ∫ z, (a - b * z) ^ 4 ∂gaussianReal 0 1 = a ^ 4 + 6 * a ^ 2 * b ^ 2 + 3 * b ^ 4 := by
  obtain ⟨-, m2, m3, m4⟩ := gaussian_moments
  have e : ∀ z : ℝ, (a - b * z) ^ 4 = a ^ 4 + (-4 * a ^ 3 * b) * z ^ 1 +
      (6 * a ^ 2 * b ^ 2) * z ^ 2 + (-4 * a * b ^ 3) * z ^ 3 + b ^ 4 * z ^ 4 := fun z => by ring
  simp_rw [e]
  have i := integrable_pow_std
  rw [integral_add (by fun_prop) ((i 4).const_mul _),
    integral_add (by fun_prop) ((i 3).const_mul _),
    integral_add (by fun_prop) ((i 2).const_mul _), integral_add (by fun_prop)
      ((i 1).const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_pow_one_std, m2, m3, m4]
  simp
  ring

/-- `E (y - X)² = (y - m)² + v` for `X ~ N(m, v)`. -/
theorem integral_sq_sub_gaussianReal (m y : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    ∫ x, (y - x) ^ 2 ∂gaussianReal m v.toNNReal = (y - m) ^ 2 + v := by
  rw [integral_gaussianReal_eq_std m hv (by fun_prop)]
  have e : ∀ z, (y - (m + √v * z)) ^ 2 = ((y - m) - √v * z) ^ 2 := fun z => by ring
  simp_rw [e]
  rw [integral_sq_sub_mul_std, Real.sq_sqrt hv]

/-- Every power is integrable under a normal law. -/
theorem integrable_pow_gaussianReal (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal m v) :=
  integrable_pow_of_mem_interior_integrableExpSet
    (by rw [integrableExpSet_fun_id_gaussianReal, interior_univ]; exact Set.mem_univ _) k

/-- `(y - X)⁴` is integrable under a normal law. -/
theorem integrable_pow_four_sub_gaussianReal (m y : ℝ) (v : ℝ≥0) :
    Integrable (fun x => (y - x) ^ 4) (gaussianReal m v) := by
  have i := integrable_pow_gaussianReal m v
  have e : (fun x : ℝ => (y - x) ^ 4) = fun x => y ^ 4 + (-4 * y ^ 3) * x ^ 1 +
      (6 * y ^ 2) * x ^ 2 + (-4 * y) * x ^ 3 + x ^ 4 := funext fun x => by ring
  rw [e]
  exact ((((integrable_const _).add ((i 1).const_mul _)).add ((i 2).const_mul _)).add
    ((i 3).const_mul _)).add (i 4)

/-- `(y - X)²` is square integrable under a normal law. -/
theorem memLp_sq_sub_gaussianReal (m y : ℝ) (v : ℝ≥0) :
    MemLp (fun x => (y - x) ^ 2) 2 (gaussianReal m v) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  exact (integrable_pow_four_sub_gaussianReal m y v).congr (ae_of_all _ fun x => by ring)

/-- `Var (y - X)² = 4 (y - m)² v + 2 v²` for `X ~ N(m, v)`. -/
theorem variance_sq_sub_gaussianReal (m y : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    Var[fun x => (y - x) ^ 2; gaussianReal m v.toNNReal] = 4 * (y - m) ^ 2 * v + 2 * v ^ 2 := by
  rw [variance_eq_sub (memLp_sq_sub_gaussianReal m y _)]
  simp only [Pi.pow_apply]
  have h4 : ∫ x, ((y - x) ^ 2) ^ 2 ∂gaussianReal m v.toNNReal =
      (y - m) ^ 4 + 6 * (y - m) ^ 2 * v + 3 * v ^ 2 := by
    rw [integral_gaussianReal_eq_std m hv (by fun_prop)]
    have e : ∀ z, ((y - (m + √v * z)) ^ 2) ^ 2 = ((y - m) - √v * z) ^ 4 := fun z => by ring
    simp_rw [e]
    rw [integral_pow_four_sub_mul_std]
    have hs : √v ^ 2 = v := Real.sq_sqrt hv
    have hs4 : √v ^ 4 = v ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs]
    rw [hs, hs4]
  rw [h4, integral_sq_sub_gaussianReal m y hv]
  ring

end Moments

/-! ### The normal predictive density and the moments of the log density -/

section Predictive

/-- **Completing the square** for a normal mean with a normal law:
`φ(x; m, v) φ(y; x, s) = φ(y; m, s + v) φ(x; m', v')` with `m' = (m s + y v)/(s + v)` and
`v' = s v/(s + v)`. -/
theorem gaussianPDFReal_mul_gaussianPDFReal {m x y v s : ℝ} (hv : 0 < v) (hs : 0 < s) :
    gaussianPDFReal m v.toNNReal x * gaussianPDFReal x s.toNNReal y =
      gaussianPDFReal m (s + v).toNNReal y *
        gaussianPDFReal ((m * s + y * v) / (s + v)) (s * v / (s + v)).toNNReal x := by
  have hsv : 0 < s + v := by linarith
  have hw : 0 < s * v / (s + v) := by positivity
  simp only [gaussianPDFReal, Real.coe_toNNReal _ hv.le, Real.coe_toNNReal _ hs.le,
    Real.coe_toNNReal _ hsv.le, Real.coe_toNNReal _ hw.le]
  have hc : (√(2 * Real.pi * v))⁻¹ * (√(2 * Real.pi * s))⁻¹ =
      (√(2 * Real.pi * (s + v)))⁻¹ * (√(2 * Real.pi * (s * v / (s + v))))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp
  have he : -(x - m) ^ 2 / (2 * v) + -(y - x) ^ 2 / (2 * s) =
      -(y - m) ^ 2 / (2 * (s + v)) +
        -(x - (m * s + y * v) / (s + v)) ^ 2 / (2 * (s * v / (s + v))) := by
    field_simp
    ring
  calc (√(2 * Real.pi * v))⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * v)) *
        ((√(2 * Real.pi * s))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * s)))
      = ((√(2 * Real.pi * v))⁻¹ * (√(2 * Real.pi * s))⁻¹) *
          Real.exp (-(x - m) ^ 2 / (2 * v) + -(y - x) ^ 2 / (2 * s)) := by
        rw [Real.exp_add]; ring
    _ = _ := by rw [hc, he, Real.exp_add]; ring

/-- **The normal predictive density**: if the mean `η` has law `N(m, v)` with `v ≥ 0`, then
`E φ(y; η, s) = φ(y; m, s + v)` for `s > 0`. -/
theorem integral_gaussianPDFReal_gaussianReal {m v s : ℝ} (hv : 0 ≤ v) (hs : 0 < s) (y : ℝ) :
    ∫ x, gaussianPDFReal x s.toNNReal y ∂gaussianReal m v.toNNReal =
      gaussianPDFReal m (s + v).toNNReal y := by
  rcases hv.lt_or_eq with hv | rfl
  · have hw : 0 < s * v / (s + v) := by positivity
    rw [integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.2 hv).ne']
    simp only [smul_eq_mul, gaussianPDFReal_mul_gaussianPDFReal hv hs]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (Real.toNNReal_pos.2 hw).ne',
      mul_one]
  · simp only [Real.toNNReal_zero, gaussianReal_zero_var, add_zero]
    rw [integral_dirac]

/-- The normal density is integrable in its mean under any finite measure, being bounded and
measurable. -/
theorem integrable_gaussianPDFReal_mean {Θ : Type*} [MeasurableSpace Θ] {π : Measure Θ}
    [IsFiniteMeasure π] {η : Θ → ℝ} (hη : Measurable η) {s : ℝ} (hs : 0 < s) (y : ℝ) :
    Integrable (fun θ => gaussianPDFReal (η θ) s.toNNReal y) π := by
  refine Integrable.of_bound (C := (√(2 * Real.pi * s))⁻¹) ?_ (ae_of_all _ fun θ => ?_)
  · exact ((measurable_uncurry_gaussianPDFReal.comp
      (hη.prodMk (measurable_const.prodMk measurable_const)))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal,
      Real.coe_toNNReal _ hs.le]
    have : Real.exp (-(y - η θ) ^ 2 / (2 * s)) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (y - η θ)])
        (by positivity))
    have hc : 0 ≤ (√(2 * Real.pi * s))⁻¹ := by positivity
    nlinarith

/-- **The posterior mean of the normal log density**: for `η ~ N(m, v)`, `v ≥ 0`, `s > 0`,
`E log φ(y; η, s) = -log(2π s)/2 - ((y - m)² + v)/(2s)`. -/
theorem integral_log_gaussianPDFReal_gaussianReal {m v s : ℝ} (hv : 0 ≤ v) (hs : 0 < s)
    (y : ℝ) :
    ∫ x, Real.log (gaussianPDFReal x s.toNNReal y) ∂gaussianReal m v.toNNReal =
      -Real.log (2 * Real.pi * s) / 2 - ((y - m) ^ 2 + v) / (2 * s) := by
  simp_rw [log_gaussianPDFReal hs]
  have hq : Integrable (fun x => (y - x) ^ 2) (gaussianReal m v.toNNReal) :=
    (memLp_sq_sub_gaussianReal m y _).integrable one_le_two
  rw [integral_sub (integrable_const _) (hq.div_const _), integral_const, integral_div,
    integral_sq_sub_gaussianReal m y hv]
  simp

/-- The normal log density is square integrable in its mean under a normal law. -/
theorem memLp_log_gaussianPDFReal_gaussianReal {m s : ℝ} (v : ℝ≥0) (hs : 0 < s) (y : ℝ) :
    MemLp (fun x => Real.log (gaussianPDFReal x s.toNNReal y)) 2 (gaussianReal m v) := by
  simp_rw [log_gaussianPDFReal hs]
  have e : (fun x => -Real.log (2 * Real.pi * s) / 2 - (y - x) ^ 2 / (2 * s)) =
      fun x => -Real.log (2 * Real.pi * s) / 2 + (-(1 / (2 * s))) * (y - x) ^ 2 :=
    funext fun x => by ring
  rw [e]
  exact (memLp_const _).add ((memLp_sq_sub_gaussianReal m y v).const_mul _)

/-- **The posterior variance of the normal log density**: for `η ~ N(m, v)`, `v ≥ 0`, `s > 0`,
`Var log φ(y; η, s) = v²/(2s²) + v (y - m)²/s²`. -/
theorem variance_log_gaussianPDFReal_gaussianReal {m v s : ℝ} (hv : 0 ≤ v) (hs : 0 < s)
    (y : ℝ) :
    Var[fun x => Real.log (gaussianPDFReal x s.toNNReal y); gaussianReal m v.toNNReal] =
      v ^ 2 / (2 * s ^ 2) + v * (y - m) ^ 2 / s ^ 2 := by
  simp_rw [log_gaussianPDFReal hs]
  have e : (fun x => -Real.log (2 * Real.pi * s) / 2 - (y - x) ^ 2 / (2 * s)) =
      fun x => -Real.log (2 * Real.pi * s) / 2 + (-(1 / (2 * s))) * (y - x) ^ 2 :=
    funext fun x => by ring
  rw [e, variance_const_add (by fun_prop), variance_const_mul,
    variance_sq_sub_gaussianReal m y hv]
  field_simp
  ring

end Predictive


/-! ### Normal pointwise densities under a posterior with normal pointwise means -/

section Pointwise

variable {Θ Y ι : Type*} [MeasurableSpace Θ] [Fintype ι]

/-- The **normal pointwise density** `p(z | θ) = φ(r(z); μ(θ, z), s)`: the response `r(z)` of a
data point `z` is normal with mean `μ(θ, z)` and known variance `s`. -/
noncomputable def normalDensity (μ : Θ → Y → ℝ) (r : Y → ℝ) (s : ℝ) : Θ → Y → ℝ :=
  fun θ z => gaussianPDFReal (μ θ z) s.toNNReal (r z)

variable {π : Measure Θ} {μ : Θ → Y → ℝ} {r : Y → ℝ} {s : ℝ}

omit [MeasurableSpace Θ] in
theorem normalDensity_pos (hs : 0 < s) (θ : Θ) (z : Y) : 0 < normalDensity μ r s θ z :=
  gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.2 hs).ne'

theorem integrable_normalDensity [IsFiniteMeasure π] (hs : 0 < s) {z : Y}
    (hμ : Measurable fun θ => μ θ z) :
    Integrable (fun θ => normalDensity μ r s θ z) π :=
  integrable_gaussianPDFReal_mean hμ hs (r z)

/-- The log density is a polynomial of degree two in the mean, hence measurable. -/
theorem measurable_log_gaussianPDFReal_mean {s : ℝ} (hs : 0 < s) (y : ℝ) :
    Measurable fun x => Real.log (gaussianPDFReal x s.toNNReal y) := by
  simp_rw [log_gaussianPDFReal hs]
  fun_prop

/-- **The predictive density of a normal pointwise density**: if the posterior law of the mean
`μ(θ, z)` is `N(m, v)` with `v > 0`, then `p_post(z) = φ(r(z); m, s + v)`. -/
theorem predictiveDensity_normalDensity (hs : 0 < s) {z : Y} (hμ : Measurable fun θ => μ θ z)
    {m v : ℝ} (hv : 0 ≤ v) (hlaw : π.map (fun θ => μ θ z) = gaussianReal m v.toNNReal) :
    predictiveDensity π (normalDensity μ r s) z = gaussianPDFReal m (s + v).toNNReal (r z) := by
  rw [predictiveDensity, ← integral_gaussianPDFReal_gaussianReal hv hs, ← hlaw,
    integral_map hμ.aemeasurable]
  · rfl
  · exact ((measurable_uncurry_gaussianPDFReal.comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const)))).aestronglyMeasurable

/-- The log density is square integrable under a posterior with a normal law of the mean. -/
theorem memLp_log_normalDensity (hs : 0 < s) {z : Y} (hμ : Measurable fun θ => μ θ z)
    {m v : ℝ} (hlaw : π.map (fun θ => μ θ z) = gaussianReal m v.toNNReal) :
    MemLp (fun θ => Real.log (normalDensity μ r s θ z)) 2 π := by
  have h := memLp_log_gaussianPDFReal_gaussianReal (m := m) v.toNNReal hs (r z)
  rw [← hlaw, memLp_map_measure_iff (measurable_log_gaussianPDFReal_mean hs _).aestronglyMeasurable
    hμ.aemeasurable] at h
  exact h

/-- **The posterior mean of a normal log density**:
`E_π log p(z | θ) = -log(2π s)/2 - ((r(z) - m)² + v)/(2s)`. -/
theorem integral_log_normalDensity (hs : 0 < s) {z : Y} (hμ : Measurable fun θ => μ θ z)
    {m v : ℝ} (hv : 0 ≤ v) (hlaw : π.map (fun θ => μ θ z) = gaussianReal m v.toNNReal) :
    ∫ θ, Real.log (normalDensity μ r s θ z) ∂π =
      -Real.log (2 * Real.pi * s) / 2 - ((r z - m) ^ 2 + v) / (2 * s) := by
  rw [← integral_log_gaussianPDFReal_gaussianReal hv hs, ← hlaw,
    integral_map hμ.aemeasurable (measurable_log_gaussianPDFReal_mean hs _).aestronglyMeasurable]
  rfl

/-- **The posterior variance of a normal log density**:
`Var_π log p(z | θ) = v²/(2s²) + v (r(z) - m)²/s²`. -/
theorem variance_log_normalDensity (hs : 0 < s) {z : Y} (hμ : Measurable fun θ => μ θ z)
    {m v : ℝ} (hv : 0 ≤ v) (hlaw : π.map (fun θ => μ θ z) = gaussianReal m v.toNNReal) :
    Var[fun θ => Real.log (normalDensity μ r s θ z); π] =
      v ^ 2 / (2 * s ^ 2) + v * (r z - m) ^ 2 / s ^ 2 := by
  rw [← variance_log_gaussianPDFReal_gaussianReal hv hs, ← hlaw,
    variance_map (measurable_log_gaussianPDFReal_mean hs _).aemeasurable hμ.aemeasurable]
  rfl

variable {y : ι → Y} {m v : ι → ℝ}

/-- **`lppd` of a normal pointwise density**:
`lppd = ∑ᵢ (-log(2π (s + vᵢ))/2 - (rᵢ - mᵢ)²/(2 (s + vᵢ)))`, when the posterior law of the
mean of point `i` is `N(mᵢ, vᵢ)`, `vᵢ ≥ 0`. -/
theorem lppd_normalDensity (hs : 0 < s) (hμ : ∀ i, Measurable fun θ => μ θ (y i))
    (hv : ∀ i, 0 ≤ v i)
    (hlaw : ∀ i, π.map (fun θ => μ θ (y i)) = gaussianReal (m i) (v i).toNNReal) :
    lppd π (normalDensity μ r s) y = ∑ i, (-Real.log (2 * Real.pi * (s + v i)) / 2 -
      (r (y i) - m i) ^ 2 / (2 * (s + v i))) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [predictiveDensity_normalDensity hs (hμ i) (hv i) (hlaw i)]
  have := hv i
  rw [log_gaussianPDFReal (by linarith)]

/-- **The posterior mean log likelihood of a normal pointwise density**:
`∑ᵢ E_π log p(yᵢ | θ) = ∑ᵢ (-log(2π s)/2 - ((rᵢ - mᵢ)² + vᵢ)/(2s))`. -/
theorem meanLogLik_normalDensity (hs : 0 < s) (hμ : ∀ i, Measurable fun θ => μ θ (y i))
    (hv : ∀ i, 0 ≤ v i)
    (hlaw : ∀ i, π.map (fun θ => μ θ (y i)) = gaussianReal (m i) (v i).toNNReal) :
    meanLogLik π (normalDensity μ r s) y = ∑ i, (-Real.log (2 * Real.pi * s) / 2 -
      ((r (y i) - m i) ^ 2 + v i) / (2 * s)) :=
  Finset.sum_congr rfl fun i _ => integral_log_normalDensity hs (hμ i) (hv i) (hlaw i)

/-- **`p_WAIC1` of a normal pointwise density**:
`p_WAIC1 = ∑ᵢ (vᵢ/s - log(1 + vᵢ/s) + vᵢ (rᵢ - mᵢ)²/(s (s + vᵢ)))`. -/
theorem pWaic1_normalDensity (hs : 0 < s) (hμ : ∀ i, Measurable fun θ => μ θ (y i))
    (hv : ∀ i, 0 ≤ v i)
    (hlaw : ∀ i, π.map (fun θ => μ θ (y i)) = gaussianReal (m i) (v i).toNNReal) :
    pWaic1 π (normalDensity μ r s) y = ∑ i, (v i / s - Real.log (1 + v i / s) +
      v i * (r (y i) - m i) ^ 2 / (s * (s + v i))) := by
  rw [pWaic1, lppd_normalDensity hs hμ hv hlaw,
    meanLogLik_normalDensity hs hμ hv hlaw, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hvi := hv i
  have h1 : Real.log (2 * Real.pi * (s + v i)) =
      Real.log (2 * Real.pi * s) + Real.log (1 + v i / s) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [h1]
  field_simp
  ring

/-- **`p_WAIC2` of a normal pointwise density**:
`p_WAIC2 = ∑ᵢ (vᵢ²/(2s²) + vᵢ (rᵢ - mᵢ)²/s²)`. -/
theorem pWaic2_normalDensity (hs : 0 < s) (hμ : ∀ i, Measurable fun θ => μ θ (y i))
    (hv : ∀ i, 0 ≤ v i)
    (hlaw : ∀ i, π.map (fun θ => μ θ (y i)) = gaussianReal (m i) (v i).toNNReal) :
    pWaic2 π (normalDensity μ r s) y =
      ∑ i, (v i ^ 2 / (2 * s ^ 2) + v i * (r (y i) - m i) ^ 2 / s ^ 2) :=
  Finset.sum_congr rfl fun i _ => variance_log_normalDensity hs (hμ i) (hv i) (hlaw i)

/-- **`p_DIC` of a normal pointwise density at the posterior mean of the pointwise means**: if
`μ(θ̂, yᵢ) = mᵢ` for every `i`, then `p_DIC = ∑ᵢ vᵢ / s`. -/
theorem pDic_normalDensity [IsFiniteMeasure π] (hs : 0 < s)
    (hμ : ∀ i, Measurable fun θ => μ θ (y i))
    (hv : ∀ i, 0 ≤ v i)
    (hlaw : ∀ i, π.map (fun θ => μ θ (y i)) = gaussianReal (m i) (v i).toNNReal) {θhat : Θ}
    (hθ : ∀ i, μ θhat (y i) = m i) :
    pDic π (normalDensity μ r s) y θhat = ∑ i, v i / s := by
  rw [pDic, integral_logLik_eq_meanLogLik
      fun i => (memLp_log_normalDensity hs (hμ i) (hlaw i)).integrable one_le_two,
    meanLogLik_normalDensity hs hμ hv hlaw, logLik, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [normalDensity, hθ i]
  rw [log_gaussianPDFReal hs]
  field_simp
  ring

end Pointwise

end NetworkMetaAnalysis

end CausalInference
