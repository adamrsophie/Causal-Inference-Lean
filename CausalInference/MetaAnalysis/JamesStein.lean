/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.SteinLemma
public import CausalInference.Estimation.MeanSquaredError
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The James-Stein estimator of a vector of study effects

Let `X ~ ⊗ᵢ N(θᵢ, σ²)` be `k` independent normal study estimates with common known variance
`σ² > 0`. The **James-Stein estimator** is `δ(X) = (1 - (k - 2) σ² / ‖X‖²) X`. For `k ≥ 3`:

* `E[1/‖X‖²] ≤ 1/σ²` for every `θ` (`lintegral_inv_sumSq_le`), so `1/‖X‖²` is integrable
  (`integrable_inv_sumSq`). Proof: `1/s = ∫₀^∞ e^{-ts} dt`, Tonelli, independence and the bound
  `E[e^{-t Xᵢ²}] ≤ (1 + 2tσ²)^{-1/2}` (`integral_exp_neg_mul_sq_gaussianReal_le`) give
  `E[1/‖X‖²] ≤ ∫₀^∞ (1 + 2tσ²)^{-3/2} dt = 1/σ²`.
* **James and Stein** (`jamesStein_risk`): `E‖δ(X) - θ‖² = k σ² - (k - 2)² σ⁴ E[1/‖X‖²]`, which
  is strictly smaller than `E‖X - θ‖² = k σ²`, for every `θ` (`trace_mseMatrix_jamesStein_lt`
  in terms of the mean squared error matrix): `X` is inadmissible under squared error loss.
  The proof applies Stein's unbiased risk identity to `gᵢ(y) = -c yᵢ/‖y‖²`
  (`stein_identity_inv_sumSq`, `shrinkage_risk_inv_sumSq`).
* At `θ = 0`, Stein's lemma with `g(y) = y/‖y‖²` gives
  `1 = E[X ⬝ᵥ X/‖X‖²] = σ² (k - 2) E[1/‖X‖²]` whenever `E[1/‖X‖²] < ∞`
  (`integral_inv_sumSq_zero_mul`). Hence
  `E[1/‖X‖²] = 1/((k - 2) σ²)` for `k ≥ 3` (`integral_inv_sumSq_zero`), the James-Stein risk at
  `θ = 0` is `k σ² - (k - 2) σ² = 2 σ²` (`jamesStein_risk_zero`), and for `k = 2` the
  expectation is infinite; for `k = 1` it is infinite by comparison with `k = 2`
  (`not_integrable_inv_sumSq`).

The risk is stated with the mean squared error matrix: `E‖T - θ‖² = tr mseMatrix`
(`trace_mseMatrix_eq_integral`).

## Main definitions

* `sumSq y = ∑ᵢ yᵢ²`, `jamesStein σ2 y`.

## Main results

* `lintegral_inv_sumSq_le`, `integrable_inv_sumSq`, `ae_sumSq_ne_zero`,
  `stein_identity_inv_sumSq`, `shrinkage_risk_inv_sumSq`, `jamesStein_risk`,
  `trace_mseMatrix_jamesStein_lt`, `integral_inv_sumSq_zero_mul`, `integral_inv_sumSq_zero`,
  `jamesStein_risk_zero`, `not_integrable_inv_sumSq`.

## References

* C. Stein, *Inadmissibility of the usual estimator for the mean of a multivariate normal
  distribution*, Proceedings of the Third Berkeley Symposium (1956).
* W. James and C. Stein, *Estimation with quadratic loss*, Proceedings of the Fourth Berkeley
  Symposium (1961).
* C. M. Stein, *Estimation of the mean of a multivariate normal distribution*, Annals of
  Statistics 9 (1981).
-/

@[expose] public section

namespace CausalInference

namespace MetaAnalysis

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

/-- The **sum of squares** `‖y‖² = ∑ᵢ yᵢ²` of a vector of study estimates. -/
def sumSq {k : ℕ} (y : Fin k → ℝ) : ℝ := ∑ i, y i ^ 2

theorem sumSq_nonneg {k : ℕ} (y : Fin k → ℝ) : 0 ≤ sumSq y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sq_le_sumSq {k : ℕ} (y : Fin k → ℝ) (i : Fin k) : y i ^ 2 ≤ sumSq y :=
  Finset.single_le_sum (f := fun j ↦ y j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

@[fun_prop]
theorem measurable_sumSq {k : ℕ} : Measurable (sumSq (k := k)) := by
  unfold sumSq
  fun_prop

/-- Changing one coordinate: `‖y with yᵢ := x‖² = ‖y‖² - yᵢ² + x²`. -/
theorem sumSq_update {k : ℕ} (y : Fin k → ℝ) (i : Fin k) (x : ℝ) :
    sumSq (Function.update y i x) = sumSq y - y i ^ 2 + x ^ 2 := by
  have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ Function.update y i x j ^ 2)
    (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun j ↦ y j ^ 2) (Finset.mem_univ i)
  have h3 : ∑ j ∈ Finset.univ.erase i, Function.update y i x j ^ 2 =
      ∑ j ∈ Finset.univ.erase i, y j ^ 2 :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_self] at h1
  unfold sumSq
  linarith

/-- The **James-Stein estimator** `(1 - (k - 2) σ²/‖y‖²) y`. -/
noncomputable def jamesStein {k : ℕ} (σ2 : ℝ) (y : Fin k → ℝ) : Fin k → ℝ :=
  fun i ↦ (1 - ((k : ℝ) - 2) * σ2 / sumSq y) * y i

/-- **The total mean squared error is the trace of the mean squared error matrix**: for square
integrable coordinates, `tr E[(T - θ)(T - θ)ᵀ] = E‖T - θ‖²`. -/
theorem trace_mseMatrix_eq_integral {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {T : ι → Ω → ℝ} (θ : ι → ℝ)
    (hT : ∀ i, Integrable (fun ω ↦ (T i ω - θ i) ^ 2) μ) :
    (mseMatrix μ T θ).trace = ∫ ω, ∑ i, (T i ω - θ i) ^ 2 ∂μ := by
  rw [integral_finsetSum _ fun i _ ↦ hT i]
  simp [Matrix.trace, mseMatrix, sq]

/-! ### The inverse second moment for `k ≥ 3` -/

/-- **A Gaussian bound**: for `X ~ N(m, σ²)` with `σ² > 0` and `t ≥ 0`,
`E[e^{-t X²}] ≤ (1 + 2tσ²)^{-1/2}`. Proof: complete the square,
`t x² + (x - m)²/(2σ²) = a (x - z)² + t m²/(1 + 2tσ²)` with `a = t + 1/(2σ²)`, drop the
nonnegative constant and use `∫ e^{-a u²} du = √(π/a)`. -/
theorem integral_exp_neg_mul_sq_gaussianReal_le {m c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    ∫ x, Real.exp (-t * x ^ 2) ∂gaussianReal m c.toNNReal ≤ (√(1 + 2 * t * c))⁻¹ := by
  have hv : c.toNNReal ≠ 0 := by simp [hc]
  have hvc : ((c.toNNReal : ℝ≥0) : ℝ) = c := Real.coe_toNNReal _ hc.le
  set a := t + 1 / (2 * c) with ha
  have ha0 : 0 < a := by positivity
  set z := m / (1 + 2 * t * c)
  set K := (√(2 * Real.pi * c))⁻¹
  have hpt : ∀ x, gaussianPDFReal m c.toNNReal x * Real.exp (-t * x ^ 2) ≤
      K * Real.exp (-a * (x - z) ^ 2) := fun x ↦ by
    have hid : t * x ^ 2 + (x - m) ^ 2 / (2 * c) =
        a * (x - z) ^ 2 + t * m ^ 2 / (1 + 2 * t * c) := by
      simp only [ha, z]
      field_simp
      ring
    have hnn : 0 ≤ t * m ^ 2 / (1 + 2 * t * c) := by positivity
    have hneg : -(x - m) ^ 2 / (2 * c) = -((x - m) ^ 2 / (2 * c)) := by ring
    rw [gaussianPDFReal, hvc, mul_assoc, ← Real.exp_add, hneg]
    gcongr
    linarith
  have hR : Integrable fun x ↦ K * Real.exp (-a * (x - z) ^ 2) :=
    ((integrable_exp_neg_mul_sq ha0).comp_sub_right z).const_mul K
  have hL : Integrable fun x ↦ gaussianPDFReal m c.toNNReal x * Real.exp (-t * x ^ 2) := by
    refine hR.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le)]
    exact hpt x
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  refine (integral_mono hL hR hpt).trans_eq ?_
  rw [integral_const_mul, integral_sub_right_eq_self (fun x ↦ Real.exp (-a * x ^ 2)) z,
    integral_gaussian]
  have h2 : 2 * a * c = 1 + 2 * t * c := by
    simp only [ha]
    field_simp
    ring
  rw [show Real.pi / a = (2 * Real.pi * c) / (1 + 2 * t * c) by rw [← h2]; field_simp,
    Real.sqrt_div' _ (by positivity)]
  have : 0 < √(2 * Real.pi * c) := by positivity
  field_simp
  simp only [K]
  exact inv_mul_cancel₀ this.ne'

/-- **The inverse second moment is at most `1/σ²` for `k ≥ 3`, for every `θ`.** For
`X ~ ⊗ᵢ N(θᵢ, σ²)`, `σ² > 0`, `E[1/‖X‖²] ≤ 1/σ²`. Proof: `1/s = ∫₀^∞ e^{-ts} dt`, Tonelli,
independence and `integral_exp_neg_mul_sq_gaussianReal_le` give
`E[1/‖X‖²] ≤ ∫₀^∞ (1 + 2tσ²)^{-k/2} dt ≤ ∫₀^∞ (1 + 2tσ²)^{-3/2} dt = 1/σ²`. -/
theorem lintegral_inv_sumSq_le {k : ℕ} (hk : 3 ≤ k) (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) :
    ∫⁻ y, ENNReal.ofReal (1 / sumSq y) ∂sphericalNormal θ σ2 ≤ ENNReal.ofReal (1 / σ2) := by
  set P := sphericalNormal θ σ2
  set B : ℝ → ℝ := fun t ↦ (√(1 + 2 * t * σ2))⁻¹ with hB
  -- the Laplace identity, as an inequality valid also at `s = 0`
  have hlap : ∀ s : ℝ, 0 ≤ s →
      ENNReal.ofReal (1 / s) ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (Real.exp (-s * t)) := by
    intro s hs
    rcases hs.eq_or_lt with h0 | hpos
    · simp [← h0]
    rw [← ofReal_integral_eq_lintegral_ofReal (exp_neg_integrableOn_Ioi 0 hpos)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have := integral_comp_mul_left_Ioi (fun x ↦ Real.exp (-x)) 0 hpos
    simp only [mul_zero, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one] at this
    rw [one_div, ← this]
    congr 1
    funext t
    ring_nf
  -- the Laplace transform of `‖X‖²`
  have hmgf : ∀ t, 0 ≤ t → ∫⁻ y, ENNReal.ofReal (Real.exp (-sumSq y * t)) ∂P ≤
      ENNReal.ofReal (B t ^ 3) := by
    intro t ht
    have hint : Integrable (fun y ↦ Real.exp (-sumSq y * t)) P := by
      refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun y ↦ ?_)
      have := sumSq_nonneg y
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hprod : (fun y : Fin k → ℝ ↦ Real.exp (-sumSq y * t)) =
        fun y ↦ ∏ i, Real.exp (-t * y i ^ 2) := by
      funext y
      rw [← Real.exp_sum, sumSq]
      congr 1
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hprod, show P = Measure.pi _ from rfl,
      integral_fintype_prod_eq_prod (f := fun i x ↦ Real.exp (-t * x ^ 2))]
    have hB0 : 0 ≤ B t := by positivity
    have hB1 : B t ≤ 1 := by
      simp only [hB]
      refine inv_le_one_of_one_le₀ ?_
      rw [Real.one_le_sqrt]
      nlinarith
    calc ∏ i, ∫ x, Real.exp (-t * x ^ 2) ∂gaussianReal (θ i) σ2.toNNReal
        ≤ ∏ _i : Fin k, B t := Finset.prod_le_prod₀
          (fun i _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
          (fun i _ ↦ integral_exp_neg_mul_sq_gaussianReal_le hσ ht)
      _ = B t ^ k := by simp
      _ ≤ B t ^ 3 := pow_le_pow_of_le_one hB0 hB1 hk
  -- `∫₀^∞ (1 + 2tσ²)^{-3/2} dt = 1/σ²`
  set G : ℝ → ℝ := fun t ↦ -(1 / σ2) * (√(1 + 2 * t * σ2))⁻¹
  have hder : ∀ t ∈ Ici (0 : ℝ), HasDerivAt G (B t ^ 3) t := fun t ht ↦ by
    have hu : 0 < 1 + 2 * t * σ2 := by have := ht.out; positivity
    have hs : 0 < √(1 + 2 * t * σ2) := Real.sqrt_pos.2 hu
    have h1 : HasDerivAt (fun t ↦ 1 + 2 * t * σ2) (2 * σ2) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).mul_const σ2 |>.const_add 1
    have := ((h1.sqrt hu.ne').inv hs.ne').const_mul (-(1 / σ2))
    convert this using 1
    simp only [hB]
    field_simp
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ B t ^ 3 := fun t _ ↦ by positivity
  have htend : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 + 2 * t * σ2) atTop atTop := by
      refine tendsto_atTop_add_const_left _ 1 ?_
      exact (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_const hσ
    have := ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)).const_mul
      (-(1 / σ2)))
    simpa [G, Function.comp_def] using this
  have hBint : IntegrableOn (fun t ↦ B t ^ 3) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hder hnn htend
  have hBval : ∫ t in Ioi 0, B t ^ 3 = 1 / σ2 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hder hnn htend]
    simp [G]
  calc ∫⁻ y, ENNReal.ofReal (1 / sumSq y) ∂P
      ≤ ∫⁻ y, (∫⁻ t in Ioi 0, ENNReal.ofReal (Real.exp (-sumSq y * t))) ∂P :=
        lintegral_mono fun y ↦ hlap _ (sumSq_nonneg y)
    _ = ∫⁻ t in Ioi 0, ∫⁻ y, ENNReal.ofReal (Real.exp (-sumSq y * t)) ∂P :=
        lintegral_lintegral_swap (by fun_prop)
    _ ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (B t ^ 3) :=
        setLIntegral_mono' measurableSet_Ioi fun t ht ↦ hmgf t (le_of_lt ht)
    _ = ENNReal.ofReal (1 / σ2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hBint
          (ae_restrict_of_forall_mem measurableSet_Ioi hnn), hBval]

/-- **`1/‖X‖²` is integrable for `k ≥ 3`**, for every `θ` and `σ² > 0`. -/
theorem integrable_inv_sumSq {k : ℕ} (hk : 3 ≤ k) (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) :
    Integrable (fun y ↦ 1 / sumSq y) (sphericalNormal θ σ2) := by
  have hnn : 0 ≤ᵐ[sphericalNormal θ σ2] fun y ↦ 1 / sumSq y :=
    Eventually.of_forall fun y ↦ by have := sumSq_nonneg y; positivity
  refine ⟨(measurable_sumSq.const_div 1).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
  exact (lintegral_inv_sumSq_le hk θ hσ).trans_lt ENNReal.ofReal_lt_top

/-- Each coordinate of `⊗ⱼ N(θⱼ, σ²)` with `σ² > 0` differs almost surely from a given value. -/
theorem ae_ne_sphericalNormal {k : ℕ} (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) (j : Fin k)
    (a : ℝ) : ∀ᵐ y ∂sphericalNormal θ σ2, y j ≠ a := by
  have hv : σ2.toNNReal ≠ 0 := by simp [hσ]
  have h0 : sphericalNormal θ σ2 ((fun w ↦ w j) ⁻¹' {a}) = 0 := by
    rw [sphericalNormal, (measurePreserving_eval _ j).measure_preimage
      (measurableSet_singleton a).nullMeasurableSet]
    exact gaussianReal_absolutelyContinuous _ hv Real.volume_singleton
  rw [ae_iff]
  convert h0 using 2
  ext y
  simp

/-- `‖X‖² ≠ 0` almost surely for `k ≥ 1`. -/
theorem ae_sumSq_ne_zero {k : ℕ} (hk : 0 < k) (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) :
    ∀ᵐ y ∂sphericalNormal θ σ2, sumSq y ≠ 0 := by
  filter_upwards [ae_ne_sphericalNormal θ hσ ⟨0, hk⟩ 0] with y hy
  exact fun h ↦ hy (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm
    (h ▸ sq_le_sumSq y ⟨0, hk⟩) (sq_nonneg _)))

/-! ### Stein's identity for `y ↦ y / ‖y‖²` -/

/-- **The sections of `-c yᵢ/‖y‖²` are absolutely continuous** for `k ≥ 2`: for almost every
`y`, the function `x ↦ -c x/‖y with yᵢ := x‖²` is the integral of its derivative
`x ↦ -c (‖·‖² - 2x²)/‖·‖⁴`, because some other coordinate of `y` is nonzero. -/
theorem ae_section_inv_sumSq {k : ℕ} (hk : 2 ≤ k) (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2)
    (c : ℝ) (i : Fin k) :
    ∀ᵐ y ∂sphericalNormal θ σ2, ∀ x,
      -c * Function.update y i x i / sumSq (Function.update y i x) =
        -c * Function.update y i (θ i) i / sumSq (Function.update y i (θ i)) +
        ∫ t in θ i..x, -c * (sumSq (Function.update y i t) - 2 * Function.update y i t i ^ 2) /
          sumSq (Function.update y i t) ^ 2 := by
  -- a coordinate other than `i`, almost surely nonzero
  obtain ⟨j, hji⟩ : ∃ j : Fin k, j ≠ i := by
    by_cases h : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h⟩
  filter_upwards [ae_ne_sphericalNormal θ hσ j 0] with y hy
  set s := sumSq y - y i ^ 2
  have hs : 0 < s := by
    have h1 : y j ^ 2 + y i ^ 2 ≤ sumSq y := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l ↦ y l ^ 2)
        (Finset.subset_univ {j, i}) fun _ _ _ ↦ sq_nonneg _
      rwa [Finset.sum_pair hji] at this
    have : 0 < y j ^ 2 := by positivity
    linarith
  have hden : ∀ x : ℝ, 0 < x ^ 2 + s := fun x ↦ by positivity
  have hupd : ∀ x, sumSq (Function.update y i x) = x ^ 2 + s := fun x ↦ by
    rw [sumSq_update]; ring
  simp only [hupd, Function.update_self]
  intro z
  have hderiv : ∀ x, HasDerivAt (fun x ↦ -c * x / (x ^ 2 + s))
      (-c * (x ^ 2 + s - 2 * x ^ 2) / (x ^ 2 + s) ^ 2) x := fun x ↦ by
    have := ((hasDerivAt_id x).const_mul (-c)).div (((hasDerivAt_id x).pow 2).add_const s)
      (hden x).ne'
    convert this using 1
    · rfl
    simp only [Pi.pow_apply, id]
    field_simp
    ring
  have hcont : Continuous fun x : ℝ ↦ -c * (x ^ 2 + s - 2 * x ^ 2) / (x ^ 2 + s) ^ 2 :=
    Continuous.div (by fun_prop) (by fun_prop) fun x ↦ (pow_pos (hden x) 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (hcont.intervalIntegrable _ _)]
  ring


/-- **Stein's identity for one coordinate of `-c y/‖y‖²`.** Let `X ~ ⊗ⱼ N(θⱼ, σ²)` on `ℝᵏ`,
`k ≥ 2`, `σ² > 0`, with `E[1/‖X‖²] < ∞`. Then for `gᵢ(y) = -c yᵢ/‖y‖²`, whose partial
derivative is `∂ᵢgᵢ(y) = -c (‖y‖² - 2yᵢ²)/‖y‖⁴`, both `(Xᵢ - θᵢ) gᵢ(X)` and `∂ᵢgᵢ(X)` are
integrable and `E[(Xᵢ - θᵢ) gᵢ(X)] = σ² E[∂ᵢgᵢ(X)]`. -/
theorem stein_identity_inv_sumSq {k : ℕ} (hk : 2 ≤ k) (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2)
    (hinv : Integrable (fun y ↦ 1 / sumSq y) (sphericalNormal θ σ2)) (c : ℝ) (i : Fin k) :
    Integrable (fun y ↦ (y i - θ i) * (-c * y i / sumSq y)) (sphericalNormal θ σ2) ∧
    Integrable (fun y ↦ -c * (sumSq y - 2 * y i ^ 2) / sumSq y ^ 2) (sphericalNormal θ σ2) ∧
    ∫ y, (y i - θ i) * (-c * y i / sumSq y) ∂sphericalNormal θ σ2 =
      σ2 * ∫ y, -c * (sumSq y - 2 * y i ^ 2) / sumSq y ^ 2 ∂sphericalNormal θ σ2 := by
  set P := sphericalNormal θ σ2
  have hsqi := integrable_sq_sub_sphericalNormal θ σ2 i
  have hFint : Integrable (fun y ↦ (y i - θ i) * (-c * y i / sumSq y)) P := by
    refine ((hsqi.add hinv).const_mul (|c| / 2)).mono' (by fun_prop)
      (Eventually.of_forall fun y ↦ ?_)
    change _ ≤ |c| / 2 * ((y i - θ i) ^ 2 + 1 / sumSq y)
    have hR : 0 ≤ |c| / 2 * ((y i - θ i) ^ 2 + 1 / sumSq y) := by
      have := sumSq_nonneg y
      positivity
    rcases (sumSq_nonneg y).eq_or_lt with hS0 | hS
    · rw [← hS0]
      simpa [← hS0] using hR
    set S := sumSq y
    set a := y i - θ i
    have hq : (|y i| / S) ^ 2 ≤ 1 / S := by
      rw [div_pow, sq_abs, div_le_div_iff₀ (by positivity) hS]
      nlinarith [sq_le_sumSq y i]
    have hamgm : |a| * (|y i| / S) ≤ (a ^ 2 + (|y i| / S) ^ 2) / 2 := by
      nlinarith [sq_nonneg (|a| - |y i| / S), sq_abs a]
    calc ‖a * (-c * y i / S)‖ = |c| * (|a| * (|y i| / S)) := by
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_neg, abs_of_pos hS]
          ring
      _ ≤ |c| * ((a ^ 2 + 1 / S) / 2) := by gcongr; linarith
      _ = |c| / 2 * (a ^ 2 + 1 / S) := by ring
  have hDint : Integrable (fun y ↦ -c * (sumSq y - 2 * y i ^ 2) / sumSq y ^ 2) P := by
    refine (hinv.const_mul |c|).mono'
      (by fun_prop :
        Measurable fun y ↦ -c * (sumSq y - 2 * y i ^ 2) / sumSq y ^ 2).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rcases (sumSq_nonneg y).eq_or_lt with hS0 | hS
    · simp [← hS0]
    set S := sumSq y
    have hb := sq_le_sumSq y i
    have hab : |S - 2 * y i ^ 2| ≤ S := abs_le.2 ⟨by linarith, by nlinarith [sq_nonneg (y i)]⟩
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos (pow_pos hS 2),
      div_le_iff₀ (pow_pos hS 2)]
    calc |c| * |S - 2 * y i ^ 2| ≤ |c| * S := by gcongr
      _ = |c| * (1 / S) * S ^ 2 := by field_simp
  refine ⟨hFint, hDint, ?_⟩
  exact stein_lemma_sphericalNormal_coord θ hσ i (by fun_prop) hDint hFint
    (ae_section_inv_sumSq hk θ hσ c i)

/-! ### The risk of the James-Stein estimator -/

/-- `E[1/‖X‖²] > 0` when `1/‖X‖²` is integrable and `k ≥ 1`. -/
theorem integral_inv_sumSq_pos {k : ℕ} (hk : 0 < k) (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2)
    (hinv : Integrable (fun y ↦ 1 / sumSq y) (sphericalNormal θ σ2)) :
    0 < ∫ y, 1 / sumSq y ∂sphericalNormal θ σ2 := by
  have hf0 : 0 ≤ fun y : Fin k → ℝ ↦ 1 / sumSq y := fun y ↦ by
    have := sumSq_nonneg y
    change 0 ≤ 1 / sumSq y
    positivity
  refine (integral_pos_iff_support_of_nonneg hf0 hinv).2 ?_
  have hnull : sphericalNormal θ σ2 (Function.support fun y ↦ 1 / sumSq y)ᶜ = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 (ae_sumSq_ne_zero hk θ hσ))
    simp only [Set.mem_compl_iff, Function.mem_support, not_not, one_div, inv_eq_zero] at hy
    simpa using hy
  have h1 := measure_univ_le_add_compl (μ := sphericalNormal θ σ2)
    (Function.support fun y ↦ 1 / sumSq y)
  rw [hnull, add_zero, measure_univ] at h1
  exact lt_of_lt_of_le one_pos h1

/-- **The risk of a shrinkage estimator of the form `(1 - c/‖X‖²) X`.** For `k ≥ 2`, `σ² > 0`
and `E[1/‖X‖²] < ∞`, the estimator `(1 - c/‖X‖²) X` has integrable squared error and
`E‖(1 - c/‖X‖²) X - θ‖² = k σ² + (c² - 2 (k - 2) σ² c) E[1/‖X‖²]`. Proof: Stein's unbiased
risk identity with `gᵢ(y) = -c yᵢ/‖y‖²`, `‖g(y)‖² = c²/‖y‖²` and
`div g(y) = -c (k - 2)/‖y‖²`. -/
theorem shrinkage_risk_inv_sumSq {k : ℕ} (hk : 2 ≤ k) (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2)
    (hinv : Integrable (fun y ↦ 1 / sumSq y) (sphericalNormal θ σ2)) (c : ℝ) :
    Integrable (fun y ↦ ∑ i, ((1 - c / sumSq y) * y i - θ i) ^ 2) (sphericalNormal θ σ2) ∧
    ∫ y, ∑ i, ((1 - c / sumSq y) * y i - θ i) ^ 2 ∂sphericalNormal θ σ2 =
      k * σ2 + (c ^ 2 - 2 * ((k : ℝ) - 2) * σ2 * c) * ∫ y, 1 / sumSq y ∂sphericalNormal θ σ2 := by
  set P := sphericalNormal θ σ2
  set g : (Fin k → ℝ) → Fin k → ℝ := fun y i ↦ -c * y i / sumSq y
  set D : Fin k → (Fin k → ℝ) → ℝ := fun i y ↦ -c * (sumSq y - 2 * y i ^ 2) / sumSq y ^ 2
  have hst := fun i ↦ stein_identity_inv_sumSq hk θ hσ hinv c i
  have hg2 : ∀ i, Integrable (fun y ↦ g y i ^ 2) P := fun i ↦ by
    refine (hinv.const_mul (c ^ 2)).mono' (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
    rcases (sumSq_nonneg y).eq_or_lt with hS0 | hS
    · simp [g, ← hS0]
    simp only [g, Real.norm_eq_abs, div_pow, mul_pow, neg_sq]
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have := sq_le_sumSq y i
    calc c ^ 2 * y i ^ 2 ≤ c ^ 2 * sumSq y := by gcongr
      _ = c ^ 2 * (1 / sumSq y) * sumSq y ^ 2 := by field_simp
  have hsure := stein_unbiased_risk θ hσ (g := g) (D := D) (fun i ↦ by fun_prop)
    (fun i ↦ (hst i).2.1) (fun i ↦ (hst i).1) hg2 (fun i ↦ ae_section_inv_sumSq hk θ hσ c i)
  have hjs : ∀ y : Fin k → ℝ, ∑ i, ((1 - c / sumSq y) * y i - θ i) ^ 2 =
      ∑ i, (y i + g y i - θ i) ^ 2 := fun y ↦
    Finset.sum_congr rfl fun i _ ↦ by simp only [g]; ring
  have hpt : ∀ y : Fin k → ℝ, (k : ℝ) * σ2 + ∑ i, g y i ^ 2 + 2 * σ2 * ∑ i, D i y =
      k * σ2 + (c ^ 2 - 2 * ((k : ℝ) - 2) * σ2 * c) * (1 / sumSq y) := fun y ↦ by
    rcases (sumSq_nonneg y).eq_or_lt with hS0 | hS
    · simp [g, D, ← hS0]
    have h1 : ∑ i, g y i ^ 2 = c ^ 2 * (1 / sumSq y) := by
      simp only [g, div_pow, mul_pow, neg_sq]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      change c ^ 2 * sumSq y / sumSq y ^ 2 = _
      field_simp
    have h2 : ∑ i, D i y = -c * ((k : ℝ) - 2) * (1 / sumSq y) := by
      simp only [D]
      rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        ← Finset.mul_sum, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change -c * (k * sumSq y - 2 * sumSq y) / sumSq y ^ 2 = _
      field_simp
    rw [h1, h2]
    ring
  simp only [hjs]
  refine ⟨hsure.1, ?_⟩
  rw [hsure.2]
  simp only [hpt]
  rw [integral_add (integrable_const _) (hinv.const_mul _), integral_const, integral_const_mul]
  simp

/-- **James and Stein: the James-Stein estimator dominates the unbiased estimate.** Let
`X ~ ⊗ᵢ N(θᵢ, σ²)` be `k ≥ 3` independent normal study estimates with common known variance
`σ² > 0`. Then `E[1/‖X‖²]` is finite and positive, the squared errors of `X` and of the
James-Stein estimator `δ(X) = (1 - (k - 2) σ²/‖X‖²) X` are integrable,
`E‖X - θ‖² = k σ²`, and
`E‖δ(X) - θ‖² = k σ² - (k - 2)² σ⁴ E[1/‖X‖²] < k σ²`, for every `θ`. -/
theorem jamesStein_risk {k : ℕ} (hk : 3 ≤ k) (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) :
    Integrable (fun y ↦ 1 / sumSq y) (sphericalNormal θ σ2) ∧
    0 < ∫ y, 1 / sumSq y ∂sphericalNormal θ σ2 ∧
    Integrable (fun y ↦ ∑ i, (jamesStein σ2 y i - θ i) ^ 2) (sphericalNormal θ σ2) ∧
    ∫ y, ∑ i, (y i - θ i) ^ 2 ∂sphericalNormal θ σ2 = k * σ2 ∧
    ∫ y, ∑ i, (jamesStein σ2 y i - θ i) ^ 2 ∂sphericalNormal θ σ2 =
      k * σ2 - ((k : ℝ) - 2) ^ 2 * σ2 ^ 2 * ∫ y, 1 / sumSq y ∂sphericalNormal θ σ2 ∧
    k * σ2 - ((k : ℝ) - 2) ^ 2 * σ2 ^ 2 * ∫ y, 1 / sumSq y ∂sphericalNormal θ σ2 < k * σ2 := by
  have hinv := integrable_inv_sumSq hk θ hσ
  have hE := integral_inv_sumSq_pos (by omega) θ hσ hinv
  obtain ⟨hI, hR⟩ := shrinkage_risk_inv_sumSq (by omega) θ hσ hinv (((k : ℝ) - 2) * σ2)
  have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  refine ⟨hinv, hE, hI, integral_sum_sq_sub_sphericalNormal θ hσ.le, ?_, ?_⟩
  · rw [show (fun y ↦ ∑ i, (jamesStein σ2 y i - θ i) ^ 2) =
      fun y ↦ ∑ i, ((1 - ((k : ℝ) - 2) * σ2 / sumSq y) * y i - θ i) ^ 2 from rfl, hR]
    ring
  · have : 0 < ((k : ℝ) - 2) ^ 2 * σ2 ^ 2 * ∫ y, 1 / sumSq y ∂sphericalNormal θ σ2 := by
      positivity
    linarith

/-- **Inadmissibility of the unbiased estimate, stated with the mean squared error matrix.**
For `k ≥ 3` and `σ² > 0`, the total mean squared error of the James-Stein estimator,
`tr E[(δ - θ)(δ - θ)ᵀ]`, is strictly smaller than that of `X`, for every `θ`. -/
theorem trace_mseMatrix_jamesStein_lt {k : ℕ} (hk : 3 ≤ k) (θ : Fin k → ℝ) {σ2 : ℝ}
    (hσ : 0 < σ2) :
    (mseMatrix (sphericalNormal θ σ2) (fun i y ↦ jamesStein σ2 y i) θ).trace <
      (mseMatrix (sphericalNormal θ σ2) (fun i y ↦ y i) θ).trace := by
  obtain ⟨hinv, -, -, h0, h1, h2⟩ := jamesStein_risk hk θ hσ
  have hJi : ∀ i, Integrable (fun y ↦ (jamesStein σ2 y i - θ i) ^ 2) (sphericalNormal θ σ2) := by
    intro i
    have hb := shrinkage_risk_inv_sumSq (by omega) θ hσ hinv (((k : ℝ) - 2) * σ2)
    refine hb.1.mono' (by unfold jamesStein; fun_prop) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (f := fun j ↦ (jamesStein σ2 y j - θ j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [trace_mseMatrix_eq_integral θ hJi,
    trace_mseMatrix_eq_integral θ (integrable_sq_sub_sphericalNormal θ σ2), h1, h0]
  exact h2

/-! ### The inverse second moment at `θ = 0` -/

/-- **Stein's identity for `g(y) = y/‖y‖²` at `θ = 0`.** For `k ≥ 2`, `σ² > 0`, if `1/‖X‖²` is
integrable under `⊗ᵢ N(0, σ²)`, then `σ² (k - 2) E[1/‖X‖²] = 1`. Proof: `X ⬝ᵥ X/‖X‖² = 1`
almost surely, and Stein's lemma turns its expectation into `σ² E[div g(X)]` with
`div g(y) = (k - 2)/‖y‖²`. -/
theorem integral_inv_sumSq_zero_mul {k : ℕ} (hk : 2 ≤ k) {σ2 : ℝ} (hσ : 0 < σ2)
    (hinv : Integrable (fun y ↦ 1 / sumSq y) (sphericalNormal (0 : Fin k → ℝ) σ2)) :
    σ2 * ((k : ℝ) - 2) * ∫ y, 1 / sumSq y ∂sphericalNormal (0 : Fin k → ℝ) σ2 = 1 := by
  set P := sphericalNormal (0 : Fin k → ℝ) σ2
  have hst := fun i ↦ stein_identity_inv_sumSq hk 0 hσ hinv (-1) i
  have hL : ∫ y, ∑ i, (y i - (0 : Fin k → ℝ) i) * (-(-1) * y i / sumSq y) ∂P = 1 := by
    have : (fun y : Fin k → ℝ ↦ ∑ i, (y i - (0 : Fin k → ℝ) i) * (-(-1) * y i / sumSq y))
        =ᵐ[P] fun _ ↦ 1 := by
      filter_upwards [ae_sumSq_ne_zero (by omega) 0 hσ] with y hy
      simp only [Pi.zero_apply, sub_zero, neg_neg, one_mul]
      rw [show (∑ i, y i * (y i / sumSq y)) = sumSq y / sumSq y by
        rw [sumSq, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ ↦ by ring]
      exact div_self hy
    rw [integral_congr_ae this]
    simp
  have hdiv : ∀ y : Fin k → ℝ, ∑ i, -(-1) * (sumSq y - 2 * y i ^ 2) / sumSq y ^ 2 =
      ((k : ℝ) - 2) * (1 / sumSq y) := fun y ↦ by
    rcases (sumSq_nonneg y).eq_or_lt with hS0 | hS
    · simp [← hS0]
    rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      ← Finset.mul_sum, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change -(-1) * (k * sumSq y - 2 * sumSq y) / sumSq y ^ 2 = _
    field_simp
  rw [integral_finsetSum _ fun i _ ↦ (hst i).1] at hL
  simp only [fun i ↦ (hst i).2.2] at hL
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦ (hst i).2.1] at hL
  simp only [hdiv] at hL
  rw [integral_const_mul] at hL
  linarith

/-- **The inverse moment at `θ = 0`**: for `k ≥ 3` and `σ² > 0`, under `⊗ᵢ N(0, σ²)`,
`E[1/‖X‖²] = 1/((k - 2) σ²)`. -/
theorem integral_inv_sumSq_zero {k : ℕ} (hk : 3 ≤ k) {σ2 : ℝ} (hσ : 0 < σ2) :
    ∫ y, 1 / sumSq y ∂sphericalNormal (0 : Fin k → ℝ) σ2 = 1 / (((k : ℝ) - 2) * σ2) := by
  have h := integral_inv_sumSq_zero_mul (by omega) hσ (integrable_inv_sumSq hk 0 hσ)
  have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [eq_div_iff (by positivity)]
  linarith

/-- **The risk of the James-Stein estimator at `θ = 0`**: for `k ≥ 3` and `σ² > 0`,
`E‖δ(X)‖² = k σ² - (k - 2) σ² = 2 σ²`. -/
theorem jamesStein_risk_zero {k : ℕ} (hk : 3 ≤ k) {σ2 : ℝ} (hσ : 0 < σ2) :
    ∫ y, ∑ i, (jamesStein σ2 y i - (0 : Fin k → ℝ) i) ^ 2 ∂sphericalNormal 0 σ2 = 2 * σ2 := by
  rw [(jamesStein_risk hk 0 hσ).2.2.2.2.1, integral_inv_sumSq_zero hk hσ]
  have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  field_simp
  ring

/-- **The inverse second moment is infinite for `k = 1` and `k = 2`** at `θ = 0`: for
`σ² > 0`, `1/‖X‖²` is not integrable under `⊗ᵢ N(0, σ²)` on `ℝᵏ`. For `k = 2`, integrability
would give `1 = σ² (k - 2) E[1/‖X‖²] = 0` (`integral_inv_sumSq_zero_mul`); for `k = 1`,
`1/(X₀² + X₁²) ≤ 1/X₀²` reduces to `k = 2`. (For `k = 0` the function is `1/0 = 0`.) -/
theorem not_integrable_inv_sumSq {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) {σ2 : ℝ} (hσ : 0 < σ2) :
    ¬ Integrable (fun y ↦ 1 / sumSq y) (sphericalNormal (0 : Fin k → ℝ) σ2) := by
  have two : ¬ Integrable (fun y ↦ 1 / sumSq y) (sphericalNormal (0 : Fin 2 → ℝ) σ2) := by
    intro h
    have := integral_inv_sumSq_zero_mul le_rfl hσ h
    norm_num at this
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · intro h
    have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 σ2.toNNReal) 0
    have h1 : Integrable (fun x : ℝ ↦ 1 / x ^ 2) (gaussianReal 0 σ2.toNNReal) := by
      refine (hmp.integrable_comp
        (by fun_prop : Measurable fun x : ℝ ↦ 1 / x ^ 2).aestronglyMeasurable).1 ?_
      convert h using 2
      · simp [sumSq]
      · rfl
    have h2 : Integrable (fun y : Fin 2 → ℝ ↦ 1 / y 0 ^ 2) (sphericalNormal 0 σ2) :=
      integrable_comp_eval (μ := fun _ : Fin 2 ↦ gaussianReal 0 σ2.toNNReal) (i := 0) h1
    refine two (h2.mono' (by fun_prop : Measurable fun y ↦ 1 / sumSq y).aestronglyMeasurable ?_)
    filter_upwards [ae_ne_sphericalNormal 0 hσ 0 0] with y hy
    have hS : y 0 ^ 2 ≤ sumSq y := sq_le_sumSq y 0
    have h0 : 0 < y 0 ^ 2 := by positivity
    rw [Real.norm_of_nonneg (by have := sumSq_nonneg y; positivity)]
    exact one_div_le_one_div_of_le h0 hS
  · exact two

end MetaAnalysis

end CausalInference
