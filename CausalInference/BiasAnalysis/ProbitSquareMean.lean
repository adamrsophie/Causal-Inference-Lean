/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.SimulatedCovariatesAttenuation
public import CausalInference.NetworkMetaAnalysis.ProbitAggregation

/-!
# The second moment of a normal probability integral transform

Let `Z ~ N(m, v)` and `Φ` the standard normal distribution function. With `U₁, U₂` independent
standard normal variables, independent of `Z`, `Φ(Z)² = P(U₁ < Z, U₂ < Z | Z)`, so

`E[Φ(Z)²] = P(U₁ < Z, U₂ < Z)`.

The pair `((Z - U₁)/√(1 + v), (Z - U₂)/√(1 + v))` is bivariate normal with means
`h = m / √(1 + v)`, unit variances and correlation `ρ = v / (1 + v)`, so `E[Φ(Z)²]` is the
probability that a standard bivariate normal pair with correlation `ρ` exceeds `(-h, -h)`.

## Main results

* `integral_cdf_sq_eq_measureReal`: `E[Φ(Z)²] = P(U₁ < Z, U₂ < Z)` for any law of `Z`.
* `map_probitPairMap`: the law of `((Z - U₁)/s, (Z - U₂)/s)` with `s = √(1 + v)`.
* `integral_cdf_sq_gaussianReal`: `E[Φ(Z)²] = P(X₁ > -h, X₂ > -h)` for `(X₁, X₂)` with law
  `bivariateNormal ρ`.
* `variance_cdf_gaussianReal`: `Var Φ(Z) = P(X₁ > -h, X₂ > -h) - Φ(h)²`.
* `integral_cdf_sq_gaussianReal_zero`: for `m = 0`, `E[Φ(Z)²] = 1/4 + arcsin(v/(1+v)) / (2π)`;
  `variance_cdf_gaussianReal_zero`: `Var Φ(Z) = arcsin(v/(1+v)) / (2π)`.
* `strictMono_variance_cdf_gaussianReal_zero`, `variance_cdf_gaussianReal_zero_zero`,
  `tendsto_variance_cdf_gaussianReal_zero`: for `m = 0` the variance is strictly increasing in
  `v`, is `0` at `v = 0` and tends to `1/4` as `v → ∞`;
  `strictMonoOn_variance_cdf_gaussianReal_sd`: the same in the standard deviation `σ ≥ 0`.
-/

@[expose] public section

namespace CausalInference

namespace BiasAnalysis

namespace ProbitSquareMean

open MeasureTheory ProbabilityTheory Set Complex Filter Topology Distributions
  IndirectComparisonBias PopulationAdjustment
open scoped Real NNReal

/-- **The second moment as an orthant probability.** For `Z` with law `μ` and independent
standard normal `U₁, U₂`, `E[Φ(Z)²] = P(U₁ < Z, U₂ < Z)`. -/
theorem integral_cdf_sq_eq_measureReal (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫ z, cdf (gaussianReal 0 1) z ^ 2 ∂μ =
      (μ.prod stdNormalPair).real {p : ℝ × (ℝ × ℝ) | p.2.1 < p.1 ∧ p.2.2 < p.1} := by
  set E := {p : ℝ × (ℝ × ℝ) | p.2.1 < p.1 ∧ p.2.2 < p.1} with hEdef
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_snd.fst measurable_fst).inter
      (measurableSet_lt measurable_snd.snd measurable_fst)
  have hint : ∀ z, cdf (gaussianReal 0 1) z ^ 2 = (stdNormalPair (Prod.mk z ⁻¹' E)).toReal := by
    intro z
    have hslice : Prod.mk z ⁻¹' E = Iio z ×ˢ Iio z := by
      ext q
      simp [hEdef]
    rw [hslice, ← measureReal_def, stdNormalPair, measureReal_prod_prod,
      cdf_stdNormal_eq_measureReal_Iio, sq]
  simp_rw [hint]
  rw [integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _), ← Measure.prod_apply hE, ← measureReal_def]

/-- The characteristic function of `N(m, v)` at a linear functional `ℓ` on `ℝ`. -/
lemma charFunDual_gaussianReal (m : ℝ) (v : ℝ≥0) (ℓ : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal m v) ℓ =
      cexp ((ℓ 1 : ℝ) * m * I - (v : ℝ) * ((ℓ 1 : ℝ) : ℂ) ^ 2 / 2) := by
  have h : ∀ x : ℝ, ℓ x = ℓ 1 * x := fun x => by
    rw [mul_comm, ← smul_eq_mul, ← ℓ.map_smul, smul_eq_mul, mul_one]
  rw [charFunDual_apply, show (fun x : ℝ => cexp (↑(ℓ x) * I)) =
      fun x : ℝ => cexp (↑(ℓ 1) * ↑x * I) from funext fun x => by rw [h x, ofReal_mul],
    ← charFun_apply_real, charFun_gaussianReal]

/-- The linear map `(z, (u₁, u₂)) ↦ ((z - u₁)/s, (z - u₂)/s)`. -/
noncomputable def probitPairMap (s : ℝ) : ℝ × (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[(p.1 - p.2.1) / s, (p.1 - p.2.2) / s]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring }

theorem probitPairMap_apply (s : ℝ) (p : ℝ × (ℝ × ℝ)) :
    probitPairMap s p = !₂[(p.1 - p.2.1) / s, (p.1 - p.2.2) / s] :=
  rfl

/-- The correlation `v / (1 + v)` lies in `[0, 1)`. -/
lemma probitCorr_mem (v : ℝ≥0) : (v : ℝ) / (1 + v) ∈ Ico (0 : ℝ) 1 := by
  have hv := v.coe_nonneg
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith

lemma probitCorr_sq_le (v : ℝ≥0) : ((v : ℝ) / (1 + v)) ^ 2 ≤ 1 := by
  obtain ⟨h0, h1⟩ := probitCorr_mem v
  nlinarith

/-- **The law of the standardized differences.** For `Z ~ N(m, v)` and independent standard
normal `U₁, U₂`, the pair `((Z - U₁)/s, (Z - U₂)/s)` with `s = √(1 + v)` is bivariate normal
with mean `(m/s, m/s)`, unit variances and correlation `v / (1 + v)`. -/
theorem map_probitPairMap (m : ℝ) (v : ℝ≥0) :
    ((gaussianReal m v).prod stdNormalPair).map (probitPairMap √(1 + v)) =
      multivariateGaussian !₂[m / √(1 + v), m / √(1 + v)] (corrMatrix ((v : ℝ) / (1 + v))) := by
  have hv := v.coe_nonneg
  set s := √(1 + (v : ℝ)) with hsdef
  have hs : s ^ 2 = 1 + v := Real.sq_sqrt (by linarith)
  have hs0 : s ≠ 0 := by positivity
  have hsC : (s : ℂ) ^ 2 = 1 + (v : ℂ) := by exact_mod_cast hs
  have hsC0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
  have hvC : (1 + (v : ℂ)) ≠ 0 := by exact_mod_cast (show (1 + (v : ℝ)) ≠ 0 by positivity)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_multivariateGaussian (corrMatrix_posSemidef (probitCorr_sq_le v)),
    charFun_eq_charFunDual_toDualMap, charFunDual_map, charFunDual_prod,
    charFunDual_gaussianReal, charFunDual_stdNormalPair]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, probitPairMap_apply]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, corrMatrix,
    Matrix.mulVec]
  field_simp
  linear_combination ((1 + (v : ℂ)) * ((t 0 : ℂ) ^ 2 + (t 1 : ℂ) ^ 2) +
    2 * (v : ℂ) * (t 0 : ℂ) * (t 1 : ℂ)) * hsC

/-- A multivariate Gaussian law with mean `c` is the centered one shifted by `c`. -/
lemma multivariateGaussian_eq_map_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multivariateGaussian c S = (multivariateGaussian 0 S).map (c + ·) := by
  rw [multivariateGaussian, multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp

/-- **The second moment of `Φ(Z)` for `Z ~ N(m, v)`.** With `h = m / √(1 + v)` and
`(X₁, X₂)` standard bivariate normal with correlation `v / (1 + v)`,
`E[Φ(Z)²] = P(X₁ > -h, X₂ > -h)`. -/
theorem integral_cdf_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ z, cdf (gaussianReal 0 1) z ^ 2 ∂gaussianReal m v =
      (bivariateNormal ((v : ℝ) / (1 + v))).real
        {x | -(m / √(1 + v)) < x 0 ∧ -(m / √(1 + v)) < x 1} := by
  set s := √(1 + (v : ℝ)) with hsdef
  have hs : 0 < s := by positivity
  set A := {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1} with hAdef
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const
        (show Measurable fun x : EuclideanSpace ℝ (Fin 2) => x 0 by fun_prop)).inter
      (measurableSet_lt measurable_const
        (show Measurable fun x : EuclideanSpace ℝ (Fin 2) => x 1 by fun_prop))
  have hpre : {p : ℝ × (ℝ × ℝ) | p.2.1 < p.1 ∧ p.2.2 < p.1} = probitPairMap s ⁻¹' A := by
    ext p
    simp [hAdef, probitPairMap_apply, div_pos_iff_of_pos_right hs, sub_pos]
  rw [integral_cdf_sq_eq_measureReal, hpre,
    ← map_measureReal_apply (probitPairMap s).measurable hA, map_probitPairMap,
    multivariateGaussian_eq_map_add, map_measureReal_apply (by fun_prop) hA, bivariateNormal]
  congr 1
  ext x
  simp only [hAdef, mem_preimage, mem_ofPred_eq, PiLp.add_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma memLp_cdf_stdNormal (μ : Measure ℝ) [IsFiniteMeasure μ] :
    MemLp (cdf (gaussianReal 0 1)) 2 μ :=
  MemLp.of_bound (monotone_cdf _).measurable.aestronglyMeasurable 1
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [cdf_nonneg (gaussianReal 0 1) z], cdf_le_one _ z⟩)

/-- **The variance of `Φ(Z)` for `Z ~ N(m, v)`**:
`Var Φ(Z) = P(X₁ > -h, X₂ > -h) - Φ(h)²` with `h = m / √(1 + v)`. -/
theorem variance_cdf_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Var[cdf (gaussianReal 0 1); gaussianReal m v] =
      (bivariateNormal ((v : ℝ) / (1 + v))).real
          {x | -(m / √(1 + v)) < x 0 ∧ -(m / √(1 + v)) < x 1} -
        cdf (gaussianReal 0 1) (m / √(1 + v)) ^ 2 := by
  rw [variance_eq_sub (memLp_cdf_stdNormal _), NetworkMetaAnalysis.integral_cdf_gaussianReal,
    ← integral_cdf_sq_gaussianReal]
  rfl

/-- **The centered case**: for `Z ~ N(0, v)`, `E[Φ(Z)²] = 1/4 + arcsin(v/(1+v)) / (2π)`. -/
theorem integral_cdf_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ z, cdf (gaussianReal 0 1) z ^ 2 ∂gaussianReal 0 v =
      1 / 4 + Real.arcsin ((v : ℝ) / (1 + v)) / (2 * π) := by
  obtain ⟨h0, h1⟩ := probitCorr_mem v
  rw [integral_cdf_sq_gaussianReal, ← bivariateNormal_orthant ⟨by linarith, h1.le⟩]
  simp

/-- **The variance in the centered case**: `Var Φ(Z) = arcsin(v/(1+v)) / (2π)`. -/
theorem variance_cdf_gaussianReal_zero (v : ℝ≥0) :
    Var[cdf (gaussianReal 0 1); gaussianReal 0 v] =
      Real.arcsin ((v : ℝ) / (1 + v)) / (2 * π) := by
  rw [variance_eq_sub (memLp_cdf_stdNormal _), NetworkMetaAnalysis.integral_cdf_gaussianReal,
    zero_div, Distributions.cdf_stdNormal_zero]
  have := integral_cdf_sq_gaussianReal_zero v
  simp only [Pi.pow_apply] at this ⊢
  rw [this]
  ring

/-- `x ↦ arcsin(x / (1 + x))` is strictly increasing on `[0, ∞)`. -/
lemma strictMonoOn_arcsin_ratio :
    StrictMonoOn (fun x : ℝ => Real.arcsin (x / (1 + x))) (Ici 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) ≤ a := ha
  have hb' : (0 : ℝ) ≤ b := hb
  refine Real.strictMonoOn_arcsin ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_
  · have : 0 ≤ a / (1 + a) := by positivity
    linarith
  · rw [div_le_one (by positivity)]; linarith
  · have : 0 ≤ b / (1 + b) := by positivity
    linarith
  · rw [div_le_one (by positivity)]; linarith
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- **The variance is strictly increasing in `v`** for `m = 0`. -/
theorem strictMono_variance_cdf_gaussianReal_zero :
    StrictMono fun v : ℝ≥0 => Var[cdf (gaussianReal 0 1); gaussianReal 0 v] := by
  intro a b hab
  simp only [variance_cdf_gaussianReal_zero]
  exact div_lt_div_of_pos_right (strictMonoOn_arcsin_ratio a.coe_nonneg b.coe_nonneg hab)
    (by positivity)

/-- At `v = 0` the variance is `0`. -/
theorem variance_cdf_gaussianReal_zero_zero :
    Var[cdf (gaussianReal 0 1); gaussianReal 0 0] = 0 := by
  rw [variance_cdf_gaussianReal_zero]
  simp

/-- **As `v → ∞` the variance tends to `1/4`**, the variance of a fair coin. -/
theorem tendsto_variance_cdf_gaussianReal_zero :
    Tendsto (fun v : ℝ≥0 => Var[cdf (gaussianReal 0 1); gaussianReal 0 v]) atTop
      (𝓝 (1 / 4)) := by
  simp only [variance_cdf_gaussianReal_zero]
  have hv : Tendsto (fun v : ℝ≥0 => (v : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have hinv : Tendsto (fun v : ℝ≥0 => (1 + (v : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ hv)
  have hratio : Tendsto (fun v : ℝ≥0 => (v : ℝ) / (1 + v)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    rw [sub_zero] at h
    refine h.congr fun v => ?_
    have : (1 + (v : ℝ)) ≠ 0 := by positivity
    field_simp
    ring
  have h := ((Real.continuous_arcsin.tendsto 1).comp hratio).div_const (2 * π)
  rw [Real.arcsin_one] at h
  convert h using 1
  · funext v
    rfl
  · have := Real.pi_pos
    field_simp
    norm_num

/-- **The variance in the standard deviation** `σ ≥ 0`: strictly increasing, `0` at `σ = 0`. -/
theorem strictMonoOn_variance_cdf_gaussianReal_sd :
    StrictMonoOn (fun σ : ℝ => Var[cdf (gaussianReal 0 1); gaussianReal 0 (σ ^ 2).toNNReal])
      (Ici 0) := by
  intro a ha b hb hab
  simp only [variance_cdf_gaussianReal_zero, Real.coe_toNNReal _ (sq_nonneg _)]
  have ha' : (0 : ℝ) ≤ a := ha
  exact div_lt_div_of_pos_right (strictMonoOn_arcsin_ratio (sq_nonneg a) (sq_nonneg b)
    (by nlinarith)) (by positivity)

end ProbitSquareMean

end BiasAnalysis

end CausalInference
