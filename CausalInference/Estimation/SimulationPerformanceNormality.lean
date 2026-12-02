/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.SimulationPerformanceLimits
public import CausalInference.Estimation.DeltaMethodMultivariate
public import CausalInference.Estimation.VectorCLT
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Asymptotic normality of the performance measures of a simulation study

Every Monte Carlo performance measure of a simulation study with `n` replications is
asymptotically linear (`IsAsymptoticallyLinear`) in the i.i.d. records, so it is asymptotically
normal with variance `E φ²`, `φ` its influence function, and its Monte Carlo standard error is
`√(E φ² / n)` to first order. The influence functions follow from the delta method
(`IsAsymptoticallyLinear.comp_hasDerivAt`, `IsAsymptoticallyLinear.comp_of_partials`). Write
`m = E θ̂`, `σ² = Var θ̂`, `ψ(x) = (θ̂(x) - m)² - σ²` and `μ₄ = E(θ̂ - m)⁴`. No normality is
assumed; the moment conditions are stated with each result.

## Main results

* `isAsymptoticallyLinear_biasEstimate`, `isAsymptoticallyLinear_mseEstimate`,
  `isAsymptoticallyLinear_rejectionRate`: the mean based measures, influence functions
  `θ̂ - m`, `(θ̂ - θ)² - MSE` and `1_A - p`.
* `isAsymptoticallyLinear_empiricalVariance`: `EmpSE²` with influence function `ψ`, under a
  finite fourth moment; `integral_sq_psi`: `E ψ² = μ₄ - σ⁴`.
* `isAsymptoticallyLinear_empiricalSE` and `tendstoInDistribution_empiricalSE`:
  `√n (EmpSE - σ) → N(0, (μ₄ - σ⁴) / (4 σ²))` for `σ > 0`.
* `isAsymptoticallyLinear_div`: the quotient of two asymptotically linear estimators, with
  influence function `φ / b - a ψ / b²`.
* `isAsymptoticallyLinear_modelSEEstimate`, `isAsymptoticallyLinear_relErrorModelSE`,
  `isAsymptoticallyLinear_relPrecision`, with their limit laws
  `tendstoInDistribution_relErrorModelSE` and `tendstoInDistribution_relPrecision`.
* `tendstoInDistribution_bias_mse`: joint asymptotic normality of `(Bias^, MSE^)`, with the
  covariance matrix of `(θ̂ - θ, (θ̂ - θ)²)`.
* `isAsymptoticallyLinear_empiricalSE_sub`: the difference of the empirical standard errors of
  two methods on the same simulated data sets, with limit variance `E (φ_A - φ_B)²`.

## References

* T. P. Morris, I. R. White and M. J. Crowther (2019), *Using simulation studies to evaluate
  statistical methods*, Statistics in Medicine 38, 2074 to 2102.
* A. W. van der Vaart (1998), *Asymptotic Statistics*, chapters 2 and 3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal

namespace CausalInference

namespace SimulationPerformance

open BiasAnalysis.MeasurementError (covMatrix)

variable {Ω 𝒪 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒪] {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℕ → Ω → 𝒪}

/-! ### Mean based measures -/

/-- Shifting an asymptotically linear estimator and its target by the same constant keeps the
influence function. -/
lemma IsAsymptoticallyLinear.sub_const' {θhat : ℕ → Ω → ℝ} {θ : ℝ} {φ : 𝒪 → ℝ}
    (h : IsAsymptoticallyLinear θhat θ φ T P) (c : ℝ) :
    IsAsymptoticallyLinear (fun n ω ↦ θhat n ω - c) (θ - c) φ T P := by
  have h' := IsAsymptoticallyLinear.const_add (-c) h
  convert h' using 1
  · funext n ω; ring
  · ring

/-- **The bias estimate is asymptotically linear** at `E θ̂ - θ` with influence function
`θ̂ - E θ̂`, for square integrable estimates. -/
theorem isAsymptoticallyLinear_biasEstimate {est : 𝒪 → ℝ} (hest : Measurable est)
    (h2 : MemLp (fun ω ↦ est (T 0 ω)) 2 P) (θ : ℝ) :
    IsAsymptoticallyLinear (biasEstimate est θ T) (P[fun ω ↦ est (T 0 ω)] - θ)
      (fun x ↦ est x - P[fun ω ↦ est (T 0 ω)]) T P :=
  IsAsymptoticallyLinear.sub_const' (sampleMean_isAsymptoticallyLinear hest h2) θ

/-- **The mean squared error estimate is asymptotically linear** at `E(θ̂ - θ)²` with influence
function `(θ̂ - θ)² - E(θ̂ - θ)²`, for estimates with a finite fourth moment. -/
theorem isAsymptoticallyLinear_mseEstimate {est : 𝒪 → ℝ} (hest : Measurable est)
    (h4 : MemLp (fun ω ↦ est (T 0 ω)) 4 P) (θ : ℝ) :
    IsAsymptoticallyLinear (mseEstimate est θ T) (P[fun ω ↦ (est (T 0 ω) - θ) ^ 2])
      (fun x ↦ (est x - θ) ^ 2 - P[fun ω ↦ (est (T 0 ω) - θ) ^ 2]) T P :=
  sampleMean_isAsymptoticallyLinear ((hest.sub_const θ).pow_const 2)
    (memLp_sq_of_memLp_four (h4.sub (memLp_const θ)))

/-- **A rate estimate is asymptotically linear** at `p = P(T₀ ∈ A)` with influence function
`1_A - p`. -/
theorem isAsymptoticallyLinear_rejectionRate (hT : IsIIDSample T P) {A : Set 𝒪}
    (hA : MeasurableSet A) :
    IsAsymptoticallyLinear (rejectionRate A T) ((P.map (T 0)).real A)
      (fun x ↦ A.indicator 1 x - (P.map (T 0)).real A) T P := by
  have h := sampleMean_isAsymptoticallyLinear (measurable_one.indicator hA)
    (memLp_indicator_comp hT hA 2)
  rw [integral_indicator_comp hT hA] at h
  exact h

/-! ### The empirical variance and the empirical standard error -/

/-- The centered square `ψ(x) = (θ̂(x) - E θ̂)² - Var θ̂`, the influence function of the empirical
variance. -/
noncomputable def psi (P : Measure Ω) (T : ℕ → Ω → 𝒪) (est : 𝒪 → ℝ) (x : 𝒪) : ℝ :=
  (est x - P[fun ω ↦ est (T 0 ω)]) ^ 2 - Var[fun ω ↦ est (T 0 ω); P]

/-- **The plug in variance is asymptotically linear** with influence function `ψ`, for
estimates with a finite fourth moment. -/
theorem isAsymptoticallyLinear_sampleVariance (hT : IsIIDSample T P) {est : 𝒪 → ℝ}
    (hest : Measurable est) (h4 : MemLp (fun ω ↦ est (T 0 ω)) 4 P) :
    IsAsymptoticallyLinear
      (fun n ω ↦ sampleMean (fun x ↦ est x ^ 2) T n ω - sampleMean est T n ω ^ 2)
      (Var[fun ω ↦ est (T 0 ω); P]) (psi P T est) T P := by
  have h2 : MemLp (fun ω ↦ est (T 0 ω)) 2 P := h4.mono_exponent (by norm_num)
  have hsq := sampleMean_isAsymptoticallyLinear (hest.pow_const 2) (memLp_sq_of_memLp_four h4)
  have hm := sampleMean_isAsymptoticallyLinear hest h2
  set a := P[fun ω ↦ est (T 0 ω) ^ 2]
  set m := P[fun ω ↦ est (T 0 ω)]
  set θ : Fin 2 → ℝ := ![a, m]
  have hAL : ∀ i, IsAsymptoticallyLinear (![sampleMean (fun x ↦ est x ^ 2) T, sampleMean est T] i)
      (θ i) (![fun x ↦ est x ^ 2 - a, fun x ↦ est x - m] i) T P := by
    intro i
    fin_cases i
    · exact hsq
    · exact hm
  have hg : DifferentiableAt ℝ (fun v : Fin 2 → ℝ ↦ v 0 - v 1 ^ 2) θ := by fun_prop
  have hd : ∀ i, HasDerivAt (fun t ↦ (Function.update θ i t) 0 - (Function.update θ i t) 1 ^ 2)
      (![1, -2 * m] i) (θ i) := by
    intro i
    fin_cases i
    · convert (hasDerivAt_id' a).sub_const (m ^ 2) using 1
      · funext t
        simp [θ]
      · simp
      · simp [θ]
    · convert ((hasDerivAt_id' m).pow 2).const_sub a using 1
      · funext t
        simp [θ]
      · simp
      · simp [θ]
  have h := IsAsymptoticallyLinear.comp_of_partials hT hAL hg hd
  have hV : Var[fun ω ↦ est (T 0 ω); P] = a - m ^ 2 := by
    have := variance_eq_sub h2
    simpa only [Pi.pow_apply] using this
  convert h using 1
  · rfl
  · rw [hV]
    rfl
  · funext x
    simp only [psi, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hV]
    ring

/-- `√n / (n - 1) → 0`. -/
lemma tendsto_sqrt_div_sub_one : Tendsto (fun n : ℕ ↦ √(n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h := hs.mul (show Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) by
    simpa [sub_eq_add_neg] using tendsto_natCast_div_add_atTop (-1 : ℝ))
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hsq := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  linarith

/-- **The empirical variance is asymptotically linear** at `Var θ̂` with influence function
`ψ = (θ̂ - E θ̂)² - Var θ̂`, for estimates with a finite fourth moment. -/
theorem isAsymptoticallyLinear_empiricalVariance (hT : IsIIDSample T P) {est : 𝒪 → ℝ}
    (hest : Measurable est) (h4 : MemLp (fun ω ↦ est (T 0 ω)) 4 P) :
    IsAsymptoticallyLinear (empiricalVariance est T) (Var[fun ω ↦ est (T 0 ω); P])
      (psi P T est) T P := by
  have hV := isAsymptoticallyLinear_sampleVariance hT hest h4
  refine hV.of_tendstoInMeasure_sqrt_mul_sub ?_
  have hc := (hV.isConsistent hT)
  have h0 : IsConsistent (fun (n : ℕ) (_ : Ω) ↦ √(n : ℝ) / ((n : ℝ) - 1)) 0 P :=
    tendstoInMeasure_const_of_tendsto tendsto_sqrt_div_sub_one
  have hprod := h0.mul hc
  rw [zero_mul] at hprod
  refine TendstoInMeasure.congr' ?_ EventuallyEq.rfl hprod
  filter_upwards [eventually_ge_atTop 2] with n hn
  refine Eventually.of_forall fun ω ↦ ?_
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  simp only [empiricalVariance_eq]
  field_simp
  ring

/-- The second moment of `ψ`: `E ψ² = μ₄ - σ⁴` with `μ₄ = E(θ̂ - E θ̂)⁴`. -/
theorem integral_sq_psi {est : 𝒪 → ℝ} (hest : Measurable est) (hT0 : AEMeasurable (T 0) P)
    (h4 : MemLp (fun ω ↦ est (T 0 ω)) 4 P) :
    P[fun ω ↦ psi P T est (T 0 ω) ^ 2] =
      P[fun ω ↦ (est (T 0 ω) - P[fun ω ↦ est (T 0 ω)]) ^ 4] -
        Var[fun ω ↦ est (T 0 ω); P] ^ 2 := by
  have hc4 : MemLp (fun ω ↦ est (T 0 ω) - P[fun ω ↦ est (T 0 ω)]) 4 P :=
    h4.sub (memLp_const _)
  have hsq2 := memLp_sq_of_memLp_four hc4
  have hi4 : Integrable (fun ω ↦ (est (T 0 ω) - P[fun ω ↦ est (T 0 ω)]) ^ 4) P := by
    refine hsq2.integrable_sq.congr (ae_of_all _ fun ω ↦ ?_)
    simp only
    ring
  have hi2 : Integrable (fun ω ↦ (est (T 0 ω) - P[fun ω ↦ est (T 0 ω)]) ^ 2) P :=
    hsq2.integrable one_le_two
  have hv := (variance_eq_integral (hest.comp_aemeasurable hT0)).symm
  have e : (fun ω ↦ psi P T est (T 0 ω) ^ 2) = fun ω ↦
      ((est (T 0 ω) - P[fun ω ↦ est (T 0 ω)]) ^ 4 - 2 * Var[fun ω ↦ est (T 0 ω); P] *
        (est (T 0 ω) - P[fun ω ↦ est (T 0 ω)]) ^ 2) + Var[fun ω ↦ est (T 0 ω); P] ^ 2 := by
    funext ω
    simp only [psi]
    ring
  rw [e, integral_add _ (integrable_const _), integral_sub hi4 (hi2.const_mul _),
    integral_const_mul]
  · simp only [Function.comp_def] at hv
    rw [hv]
    simp
    ring
  · exact hi4.sub (hi2.const_mul _)

/-- **The empirical standard error is asymptotically linear** at `σ = SD θ̂ > 0` with influence
function `ψ / (2σ)`, for estimates with a finite fourth moment. -/
theorem isAsymptoticallyLinear_empiricalSE (hT : IsIIDSample T P) {est : 𝒪 → ℝ}
    (hest : Measurable est) (h4 : MemLp (fun ω ↦ est (T 0 ω)) 4 P)
    (hv : 0 < Var[fun ω ↦ est (T 0 ω); P]) :
    IsAsymptoticallyLinear (empiricalSE est T) (√(Var[fun ω ↦ est (T 0 ω); P]))
      (fun x ↦ psi P T est x / (2 * √(Var[fun ω ↦ est (T 0 ω); P]))) T P := by
  have h := (isAsymptoticallyLinear_empiricalVariance hT hest h4).comp_hasDerivAt hT
    (Real.hasDerivAt_sqrt hv.ne')
  convert h using 1
  · rfl
  · funext x
    ring

/-- **Asymptotic normality of the empirical standard error.** For estimates with a finite fourth
moment and `σ² = Var θ̂ > 0`, `√n (EmpSE - σ)` converges in distribution to every variable with
law `N(0, (μ₄ - σ⁴) / (4 σ²))`, `μ₄ = E(θ̂ - E θ̂)⁴`. -/
theorem tendstoInDistribution_empiricalSE (hT : IsIIDSample T P) {est : 𝒪 → ℝ}
    (hest : Measurable est) (h4 : MemLp (fun ω ↦ est (T 0 ω)) 4 P)
    (hv : 0 < Var[fun ω ↦ est (T 0 ω); P])
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0
      (((∫ ω, (est (T 0 ω) - P[fun ω ↦ est (T 0 ω)]) ^ 4 ∂P) -
        Var[fun ω ↦ est (T 0 ω); P] ^ 2) / (4 * Var[fun ω ↦ est (T 0 ω); P])).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦
      √n * (empiricalSE est T n ω - √(Var[fun ω ↦ est (T 0 ω); P]))) atTop Y (fun _ ↦ P) P' := by
  set v := Var[fun ω ↦ est (T 0 ω); P]
  have hAL := isAsymptoticallyLinear_empiricalSE hT hest h4 hv
  have hmeas : ∀ n, AEMeasurable (empiricalSE est T n) P := by
    intro n
    have e : empiricalSE est T n = fun ω ↦ √((n : ℝ) / ((n : ℝ) - 1) *
        (sampleMean (fun x ↦ est x ^ 2) T n ω - sampleMean est T n ω ^ 2)) := by
      funext ω
      simp only [empiricalSE, empiricalVariance_eq]
    rw [e]
    exact (((aemeasurable_sampleMean hT (hest.pow_const 2) n).sub
      ((aemeasurable_sampleMean hT hest n).pow_const 2)).const_mul _).sqrt
  refine hAL.tendstoInDistribution hT hmeas ?_
  have hsq : (fun ω ↦ (psi P T est (T 0 ω) / (2 * √v)) ^ 2) =
      fun ω ↦ psi P T est (T 0 ω) ^ 2 * (1 / (4 * v)) := by
    funext ω
    rw [div_pow, mul_pow, Real.sq_sqrt hv.le]
    field_simp
    ring
  rw [hsq, integral_mul_const, integral_sq_psi hest (hT.aemeasurable 0) h4]
  convert hY using 3
  ring

/-! ### Ratios: relative precision and relative error of the model based standard error -/

/-- **Delta method for a quotient.** If `θA` and `θB` are asymptotically linear at `a` and
`b ≠ 0` with influence functions `φ` and `ψ` for the same sample, then `θA / θB` is
asymptotically linear at `a / b` with influence function `φ / b - a ψ / b²`. -/
theorem isAsymptoticallyLinear_div (hT : IsIIDSample T P) {θA θB : ℕ → Ω → ℝ} {a b : ℝ}
    {φ ψ : 𝒪 → ℝ} (hA : IsAsymptoticallyLinear θA a φ T P)
    (hB : IsAsymptoticallyLinear θB b ψ T P) (hb : b ≠ 0) :
    IsAsymptoticallyLinear (fun n ω ↦ θA n ω / θB n ω) (a / b)
      (fun x ↦ φ x / b - a * ψ x / b ^ 2) T P := by
  set θ : Fin 2 → ℝ := ![a, b]
  have hAL : ∀ i, IsAsymptoticallyLinear (![θA, θB] i) (θ i) (![φ, ψ] i) T P := by
    intro i
    fin_cases i
    · exact hA
    · exact hB
  have hg : DifferentiableAt ℝ (fun v : Fin 2 → ℝ ↦ v 0 / v 1) θ :=
    by fun_prop (disch := simpa [θ] using hb)
  have hd : ∀ i, HasDerivAt (fun t ↦ (Function.update θ i t) 0 / (Function.update θ i t) 1)
      (![1 / b, -a / b ^ 2] i) (θ i) := by
    intro i
    fin_cases i
    · convert (hasDerivAt_id' a).div_const b using 1
      · funext t
        simp [θ]
      · simp
      · simp [θ]
    · convert (hasDerivAt_inv (x := b) hb).const_mul a using 1
      · funext t
        simp [θ, div_eq_mul_inv]
      · simp
        ring
      · simp [θ]
  have h := IsAsymptoticallyLinear.comp_of_partials hT hAL hg hd
  convert h using 1
  · rfl
  · rfl
  · funext x
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

omit [IsProbabilityMeasure P] in
/-- The empirical variance is almost everywhere measurable. -/
lemma aemeasurable_empiricalVariance (hT : IsIIDSample T P) {est : 𝒪 → ℝ}
    (hest : Measurable est) (n : ℕ) : AEMeasurable (empiricalVariance est T n) P := by
  have e : empiricalVariance est T n = fun ω ↦ (n : ℝ) / ((n : ℝ) - 1) *
      (sampleMean (fun x ↦ est x ^ 2) T n ω - sampleMean est T n ω ^ 2) := by
    funext ω
    simp only [empiricalVariance_eq]
  rw [e]
  exact ((aemeasurable_sampleMean hT (hest.pow_const 2) n).sub
    ((aemeasurable_sampleMean hT hest n).pow_const 2)).const_mul _

/-- **The relative increase in precision is asymptotically linear.** For two methods on the same
simulated data sets with estimates having finite fourth moments and `Var θ̂_B > 0`, the estimate
`EmpSE_A² / EmpSE_B² - 1` is asymptotically linear at `Var θ̂_A / Var θ̂_B - 1` with influence
function `ψ_A / Var θ̂_B - Var θ̂_A ψ_B / (Var θ̂_B)²`. -/
theorem isAsymptoticallyLinear_relPrecision (hT : IsIIDSample T P) {estA estB : 𝒪 → ℝ}
    (hA : Measurable estA) (hB : Measurable estB) (hA4 : MemLp (fun ω ↦ estA (T 0 ω)) 4 P)
    (hB4 : MemLp (fun ω ↦ estB (T 0 ω)) 4 P) (hv : Var[fun ω ↦ estB (T 0 ω); P] ≠ 0) :
    IsAsymptoticallyLinear (relPrecision estA estB T)
      (Var[fun ω ↦ estA (T 0 ω); P] / Var[fun ω ↦ estB (T 0 ω); P] - 1)
      (fun x ↦ psi P T estA x / Var[fun ω ↦ estB (T 0 ω); P] -
        Var[fun ω ↦ estA (T 0 ω); P] * psi P T estB x / Var[fun ω ↦ estB (T 0 ω); P] ^ 2)
      T P :=
  IsAsymptoticallyLinear.sub_const' (isAsymptoticallyLinear_div hT
    (isAsymptoticallyLinear_empiricalVariance hT hA hA4)
    (isAsymptoticallyLinear_empiricalVariance hT hB hB4) hv) 1

/-- **Asymptotic normality of the relative increase in precision**, with limit variance the
second moment of its influence function. -/
theorem tendstoInDistribution_relPrecision (hT : IsIIDSample T P) {estA estB : 𝒪 → ℝ}
    (hA : Measurable estA) (hB : Measurable estB) (hA4 : MemLp (fun ω ↦ estA (T 0 ω)) 4 P)
    (hB4 : MemLp (fun ω ↦ estB (T 0 ω)) 4 P) (hv : Var[fun ω ↦ estB (T 0 ω); P] ≠ 0)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (∫ ω, (psi P T estA (T 0 ω) /
      Var[fun ω ↦ estB (T 0 ω); P] - Var[fun ω ↦ estA (T 0 ω); P] * psi P T estB (T 0 ω) /
        Var[fun ω ↦ estB (T 0 ω); P] ^ 2) ^ 2 ∂P).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √n * (relPrecision estA estB T n ω -
      (Var[fun ω ↦ estA (T 0 ω); P] / Var[fun ω ↦ estB (T 0 ω); P] - 1))) atTop Y
      (fun _ ↦ P) P' :=
  (isAsymptoticallyLinear_relPrecision hT hA hB hA4 hB4 hv).tendstoInDistribution hT
    (fun n ↦ ((aemeasurable_empiricalVariance hT hA n).div
      (aemeasurable_empiricalVariance hT hB n)).sub_const 1) hY

/-- **The average model based standard error is asymptotically linear.** For model based
standard errors with a finite fourth moment and `E se² > 0`, `ModSE = √(n⁻¹ ∑ se²)` is
asymptotically linear at `√(E se²)` with influence function `(se² - E se²) / (2 √(E se²))`. -/
theorem isAsymptoticallyLinear_modelSEEstimate {se : 𝒪 → ℝ} (hT : IsIIDSample T P)
    (hse : Measurable se) (h4 : MemLp (fun ω ↦ se (T 0 ω)) 4 P)
    (hpos : 0 < P[fun ω ↦ se (T 0 ω) ^ 2]) :
    IsAsymptoticallyLinear (modelSEEstimate se T) (√(P[fun ω ↦ se (T 0 ω) ^ 2]))
      (fun x ↦ (se x ^ 2 - P[fun ω ↦ se (T 0 ω) ^ 2]) / (2 * √(P[fun ω ↦ se (T 0 ω) ^ 2])))
      T P := by
  have h := (sampleMean_isAsymptoticallyLinear (hse.pow_const 2)
    (memLp_sq_of_memLp_four h4)).comp_hasDerivAt hT (Real.hasDerivAt_sqrt hpos.ne')
  convert h using 1
  · rfl
  · funext x
    ring

/-- **The relative error of the model based standard error is asymptotically linear.** With
`σ² = Var θ̂ > 0`, `s² = E se² > 0` and finite fourth moments, `ModSE / EmpSE - 1` is
asymptotically linear at `s / σ - 1` with influence function `φ_M / σ - s φ_E / σ²`, where
`φ_M = (se² - s²) / (2 s)` and `φ_E = ψ / (2 σ)` are the influence functions of `ModSE` and
`EmpSE`. -/
theorem isAsymptoticallyLinear_relErrorModelSE (hT : IsIIDSample T P) {est se : 𝒪 → ℝ}
    (hest : Measurable est) (hse : Measurable se) (h4 : MemLp (fun ω ↦ est (T 0 ω)) 4 P)
    (hse4 : MemLp (fun ω ↦ se (T 0 ω)) 4 P) (hv : 0 < Var[fun ω ↦ est (T 0 ω); P])
    (hpos : 0 < P[fun ω ↦ se (T 0 ω) ^ 2]) :
    IsAsymptoticallyLinear (relErrorModelSE est se T)
      (√(P[fun ω ↦ se (T 0 ω) ^ 2]) / √(Var[fun ω ↦ est (T 0 ω); P]) - 1)
      (fun x ↦ (se x ^ 2 - P[fun ω ↦ se (T 0 ω) ^ 2]) / (2 * √(P[fun ω ↦ se (T 0 ω) ^ 2])) /
          √(Var[fun ω ↦ est (T 0 ω); P]) -
        √(P[fun ω ↦ se (T 0 ω) ^ 2]) *
          (psi P T est x / (2 * √(Var[fun ω ↦ est (T 0 ω); P]))) /
            √(Var[fun ω ↦ est (T 0 ω); P]) ^ 2) T P :=
  IsAsymptoticallyLinear.sub_const' (isAsymptoticallyLinear_div hT
    (isAsymptoticallyLinear_modelSEEstimate hT hse hse4 hpos)
    (isAsymptoticallyLinear_empiricalSE hT hest h4 hv) (Real.sqrt_pos.2 hv).ne') 1

/-- **Asymptotic normality of the relative error of the model based standard error**, with limit
variance the second moment of its influence function. -/
theorem tendstoInDistribution_relErrorModelSE (hT : IsIIDSample T P) {est se : 𝒪 → ℝ}
    (hest : Measurable est) (hse : Measurable se) (h4 : MemLp (fun ω ↦ est (T 0 ω)) 4 P)
    (hse4 : MemLp (fun ω ↦ se (T 0 ω)) 4 P) (hv : 0 < Var[fun ω ↦ est (T 0 ω); P])
    (hpos : 0 < P[fun ω ↦ se (T 0 ω) ^ 2])
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (∫ ω,
      ((se (T 0 ω) ^ 2 - P[fun ω ↦ se (T 0 ω) ^ 2]) / (2 * √(P[fun ω ↦ se (T 0 ω) ^ 2])) /
          √(Var[fun ω ↦ est (T 0 ω); P]) -
        √(P[fun ω ↦ se (T 0 ω) ^ 2]) *
          (psi P T est (T 0 ω) / (2 * √(Var[fun ω ↦ est (T 0 ω); P]))) /
            √(Var[fun ω ↦ est (T 0 ω); P]) ^ 2) ^ 2 ∂P).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √n * (relErrorModelSE est se T n ω -
      (√(P[fun ω ↦ se (T 0 ω) ^ 2]) / √(Var[fun ω ↦ est (T 0 ω); P]) - 1))) atTop Y
      (fun _ ↦ P) P' :=
  (isAsymptoticallyLinear_relErrorModelSE hT hest hse h4 hse4 hv hpos).tendstoInDistribution hT
    (fun n ↦ ((aemeasurable_sampleMean hT (hse.pow_const 2) n).sqrt.div
      (aemeasurable_empiricalVariance hT hest n).sqrt).sub_const 1) hY

/-! ### Joint behavior and paired methods -/

/-- **Joint asymptotic normality of the bias and mean squared error estimates.** For estimates
with a finite fourth moment, `√n ((Bias^, MSE^) - (E θ̂ - θ, E(θ̂ - θ)²))` converges in
distribution to every random vector with law `N(0, Σ)`, where `Σ` is the covariance matrix of
`(θ̂ - E θ̂, (θ̂ - θ)² - E(θ̂ - θ)²)` under one replication. -/
theorem tendstoInDistribution_bias_mse (hT : IsIIDSample T P) {est : 𝒪 → ℝ}
    (hest : Measurable est) (h4 : MemLp (fun ω ↦ est (T 0 ω)) 4 P) (θ : ℝ)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hY : HasLaw Y (multivariateGaussian 0 (covMatrix P fun i ω ↦
      ![fun x ↦ est x - P[fun ω ↦ est (T 0 ω)],
        fun x ↦ (est x - θ) ^ 2 - P[fun ω ↦ (est (T 0 ω) - θ) ^ 2]] i (T 0 ω))) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (WithLp.toLp 2 (fun i ↦ ![biasEstimate est θ T, mseEstimate est θ T] i n ω) -
        WithLp.toLp 2 ![P[fun ω ↦ est (T 0 ω)] - θ, P[fun ω ↦ (est (T 0 ω) - θ) ^ 2]] :
          EuclideanSpace ℝ (Fin 2))) atTop Y (fun _ ↦ P) P' := by
  have h2 : MemLp (fun ω ↦ est (T 0 ω)) 2 P := h4.mono_exponent (by norm_num)
  refine IsAsymptoticallyLinear.tendstoInDistribution_multivariateGaussian hT
    (θhat := ![biasEstimate est θ T, mseEstimate est θ T]) (fun i ↦ ?_) (fun i n ↦ ?_) hY
  · fin_cases i
    · exact isAsymptoticallyLinear_biasEstimate hest h2 θ
    · exact isAsymptoticallyLinear_mseEstimate hest h4 θ
  · fin_cases i
    · exact (aemeasurable_sampleMean hT hest n).sub_const θ
    · exact aemeasurable_sampleMean hT ((hest.sub_const θ).pow_const 2) n

/-- **The difference of the empirical standard errors of two methods.** For two methods on the
same simulated data sets with estimates having finite fourth moments and positive variances,
`EmpSE_A - EmpSE_B` is asymptotically linear at `σ_A - σ_B` with influence function
`ψ_A / (2 σ_A) - ψ_B / (2 σ_B)`; its limit variance `E(ψ_A / (2 σ_A) - ψ_B / (2 σ_B))²` accounts
for the correlation of the two methods. -/
theorem isAsymptoticallyLinear_empiricalSE_sub (hT : IsIIDSample T P) {estA estB : 𝒪 → ℝ}
    (hA : Measurable estA) (hB : Measurable estB) (hA4 : MemLp (fun ω ↦ estA (T 0 ω)) 4 P)
    (hB4 : MemLp (fun ω ↦ estB (T 0 ω)) 4 P) (hvA : 0 < Var[fun ω ↦ estA (T 0 ω); P])
    (hvB : 0 < Var[fun ω ↦ estB (T 0 ω); P]) :
    IsAsymptoticallyLinear (fun n ω ↦ empiricalSE estA T n ω - empiricalSE estB T n ω)
      (√(Var[fun ω ↦ estA (T 0 ω); P]) - √(Var[fun ω ↦ estB (T 0 ω); P]))
      (fun x ↦ psi P T estA x / (2 * √(Var[fun ω ↦ estA (T 0 ω); P])) -
        psi P T estB x / (2 * √(Var[fun ω ↦ estB (T 0 ω); P]))) T P :=
  (isAsymptoticallyLinear_empiricalSE hT hA hA4 hvA).sub
    (isAsymptoticallyLinear_empiricalSE hT hB hB4 hvB)

end SimulationPerformance

end CausalInference
