/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.SimulationPerformanceCompletion
public import CausalInference.Estimation.SimulationPerformanceNormalTheory
public import CausalInference.MetaAnalysis.ConjugateMultivariateNormal
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Gamma

/-!
# The mean of the empirical standard error under normality

For normal estimates the mean of the empirical standard error is known exactly. The square root of
a chi-square variable with `k ≥ 1` degrees of freedom has mean
`E √χ²ₖ = √2 Γ((k + 1)/2) / Γ(k/2)` (`integral_sqrt_chiSquared`): in polar coordinates both
`E ‖G‖` and the total mass `1` of `G ~ N(0, Iₖ)` reduce to the same radial constant times a gamma
integral, and the constant cancels. Since `(n - 1) EmpSE² / σ² ~ χ²ₙ₋₁`, this gives
`E EmpSE = σ c(n)` with `c(n) = √(2/(n - 1)) Γ(n/2) / Γ((n - 1)/2)`
(`integral_empiricalSE_of_gaussian`), and hence `Var EmpSE = σ² (1 - c(n)²)`
(`variance_empiricalSE_of_gaussian`).

The first order value `σ² / (2 (n - 1))` of the variance overstates the exact value for every
`n ≥ 2`. With `x = (n - 1)/2` and `R(x) = (Γ(x + 1/2)/Γ(x))²`, `c(n)² = R(x)/x`, and
`x - 1/4 < R(x) < x - 1/4 + 1/(16 x)`: the two ratios `R(x)/(x - 1/4)` and
`R(x)/(x - 1/4 + 1/(16 x))` are strictly monotone along `x ↦ x + 1` (by `Γ(x + 1) = x Γ(x)`) and
tend to `1` (by log convexity of `Γ`, `x²/(x + 1/2) ≤ R(x) ≤ x`). Hence
`1/(2(n - 1)) - 1/(4(n - 1)²) < 1 - c(n)² < 1/(2(n - 1))` and `2 (n - 1)(1 - c(n)²) → 1`. For
`n = 2`, `1 - c(2)² = 1 - 2/π`, against `1/2`.

## Main definitions

* `seBiasFactor n`: the factor `c(n) = √(2/(n - 1)) Γ(n/2) / Γ((n - 1)/2)`.
* `gammaHalfRatioSq x`: `R(x) = (Γ(x + 1/2)/Γ(x))²`.

## Main results

* `integral_sqrt_chiSquared`: `E √χ²ₖ = √2 Γ((k + 1)/2) / Γ(k/2)` for `k ≥ 1`.
* `integral_empiricalSE_of_gaussian`, `variance_empiricalSE_of_gaussian`.
* `gammaHalfRatioSq_bounds`, `sub_quarter_lt_gammaHalfRatioSq`, `gammaHalfRatioSq_lt`.
* `one_sub_seBiasFactor_sq_bounds`, `variance_empiricalSE_of_gaussian_lt`,
  `tendsto_two_mul_one_sub_seBiasFactor_sq`, `one_sub_seBiasFactor_two_sq`.

## References

* T. P. Morris, I. R. White and M. J. Crowther (2019), *Using simulation studies to evaluate
  statistical methods*, Statistics in Medicine 38, 2074 to 2102.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped Topology ENNReal NNReal

namespace CausalInference

namespace SimulationPerformance

/-! ### The mean of the square root of a chi-square variable -/

/-- The radial profile `(√(2π))^{-k} exp(-y²/2)` of the standard normal density on `ℝᵏ`. -/
noncomputable def stdNormalRadial (k : ℕ) (y : ℝ) : ℝ :=
  ((√(2 * Real.pi)) ^ k)⁻¹ * Real.exp (-(1 / 2) * y ^ 2)

lemma measurable_stdNormalRadial (k : ℕ) : Measurable (stdNormalRadial k) := by
  unfold stdNormalRadial; fun_prop

lemma multivariateGaussianPDF_zero_one {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    MetaAnalysis.multivariateGaussianPDF 0 1 x = stdNormalRadial k ‖x‖ := by
  rw [MetaAnalysis.multivariateGaussianPDF, stdNormalRadial, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- The standard normal law on `ℝᵏ` has density `stdNormalRadial k ‖x‖`. -/
lemma stdGaussian_euclidean_eq_withDensity (k : ℕ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) 1 =
      volume.withDensity fun x ↦ ENNReal.ofReal (stdNormalRadial k ‖x‖) := by
  rw [MetaAnalysis.multivariateGaussian_eq_withDensity Matrix.PosDef.one]
  simp_rw [multivariateGaussianPDF_zero_one]

lemma stdNormalRadial_nonneg (k : ℕ) (y : ℝ) : 0 ≤ stdNormalRadial k y := by
  unfold stdNormalRadial; positivity

lemma integral_stdGaussian_euclidean_eq {k : ℕ} (g : ℝ → ℝ) :
    ∫ x, g ‖x‖ ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) 1 =
      ∫ x : EuclideanSpace ℝ (Fin k), stdNormalRadial k ‖x‖ * g ‖x‖ := by
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin k) ↦ ENNReal.ofReal (stdNormalRadial k ‖x‖) :=
    ((measurable_stdNormalRadial k).comp measurable_norm).ennreal_ofReal
  rw [stdGaussian_euclidean_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    hm (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (stdNormalRadial_nonneg k _)]

/-- The gamma integral `∫₀^∞ y^q exp(-y²/2) dy = 2^{(q + 1)/2} Γ((q + 1)/2) / 2`. -/
lemma integral_pow_mul_exp_neg_half_sq (q : ℕ) :
    ∫ y in Ioi (0 : ℝ), y ^ q * Real.exp (-(1 / 2) * y ^ 2) =
      (1 / 2 : ℝ) ^ (-((q : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((q : ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := q) (b := 1 / 2) two_pos
    (by have : (0 : ℝ) ≤ q := q.cast_nonneg; linarith) (by norm_num)
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  simp only [Real.rpow_natCast]
  norm_cast

/-- **The mean of the square root of a chi-square variable**:
`E √χ²ₖ = √2 Γ((k + 1)/2) / Γ(k/2)` for `k ≥ 1`. -/
theorem integral_sqrt_chiSquared {k : ℕ} (hk : 1 ≤ k) :
    ∫ x, √x ∂chiSquared k = √2 * Real.Gamma (((k : ℝ) + 1) / 2) / Real.Gamma ((k : ℝ) / 2) := by
  set c : ℝ := ((√(2 * Real.pi)) ^ k)⁻¹ with hc
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  set K : ℝ := (k : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin k))).real (Metric.ball 0 1)
    with hK
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hdim]; omega)
  -- the radial reduction of `∫ f(‖x‖) dx`
  have hrad : ∀ f : ℝ → ℝ, ∫ x : EuclideanSpace ℝ (Fin k), f ‖x‖ =
      K * ∫ y in Ioi (0 : ℝ), y ^ (k - 1) * f y := by
    intro f
    rw [integral_fun_norm_addHaar, hdim, nsmul_eq_mul, smul_eq_mul, hK]
    simp only [smul_eq_mul, mul_assoc]
  have hq : ((k - 1 : ℕ) : ℝ) + 1 = k := by
    rw [Nat.cast_sub hk]; push_cast; ring
  -- the two radial integrals
  have hI0 : ∫ y in Ioi (0 : ℝ), y ^ (k - 1) * stdNormalRadial k y =
      c * ((1 / 2 : ℝ) ^ (-(k : ℝ) / 2) * (1 / 2) * Real.Gamma ((k : ℝ) / 2)) := by
    have e : (fun y : ℝ ↦ y ^ (k - 1) * stdNormalRadial k y) =
        fun y ↦ c * (y ^ (k - 1) * Real.exp (-(1 / 2) * y ^ 2)) := by
      funext y; simp only [stdNormalRadial, hc]; ring
    rw [e, integral_const_mul, integral_pow_mul_exp_neg_half_sq, hq]
  have hI1 : ∫ y in Ioi (0 : ℝ), y ^ (k - 1) * (stdNormalRadial k y * y) =
      c * ((1 / 2 : ℝ) ^ (-((k : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((k : ℝ) + 1) / 2)) := by
    have e : (fun y : ℝ ↦ y ^ (k - 1) * (stdNormalRadial k y * y)) =
        fun y ↦ c * (y ^ k * Real.exp (-(1 / 2) * y ^ 2)) := by
      funext y
      have hy' : y ^ (k - 1) * y = y ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
      simp only [stdNormalRadial, hc, ← hy']
      ring
    rw [e, integral_const_mul, integral_pow_mul_exp_neg_half_sq]
  -- total mass one
  have hone : 1 = K * (c * ((1 / 2 : ℝ) ^ (-(k : ℝ) / 2) * (1 / 2) *
      Real.Gamma ((k : ℝ) / 2))) := by
    have h := integral_stdGaussian_euclidean_eq (k := k) fun _ ↦ 1
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
    rwa [hrad, hI0] at h
  -- the mean of the norm
  have hmean : ∫ x, √x ∂chiSquared k = K * (c * ((1 / 2 : ℝ) ^ (-((k : ℝ) + 1) / 2) * (1 / 2) *
      Real.Gamma (((k : ℝ) + 1) / 2))) := by
    rw [chiSquared, integral_map (by fun_prop) (by fun_prop)]
    simp_rw [Real.sqrt_sq (norm_nonneg _)]
    rw [integral_stdGaussian_euclidean_eq (fun y ↦ y),
      hrad (fun y ↦ stdNormalRadial k y * y), hI1]
  have hG : 0 < Real.Gamma ((k : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hhalf : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) = √2 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, inv_inv]
  have hpow : (1 / 2 : ℝ) ^ (-((k : ℝ) + 1) / 2) =
      (1 / 2 : ℝ) ^ (-(k : ℝ) / 2) * √2 := by
    rw [show -((k : ℝ) + 1) / 2 = -(k : ℝ) / 2 + (-(1 / 2)) by ring,
      Real.rpow_add (by norm_num), hhalf]
  rw [hmean, hpow, eq_div_iff hG.ne']
  linear_combination (-(√2 * Real.Gamma (((k : ℝ) + 1) / 2))) * hone

/-! ### The empirical standard error of normal estimates -/

/-- The factor `c(n) = √(2/(n - 1)) Γ(n/2) / Γ((n - 1)/2)`, with `E EmpSE = σ c(n)` for normal
estimates. -/
noncomputable def seBiasFactor (n : ℕ) : ℝ :=
  √(2 / ((n : ℝ) - 1)) * Real.Gamma ((n : ℝ) / 2) / Real.Gamma (((n : ℝ) - 1) / 2)

variable {Ω 𝒪 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒪] {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℕ → Ω → 𝒪}

omit [IsProbabilityMeasure P] in
open MetaAnalysis in
/-- **The mean of the empirical standard error of normal estimates**: if the estimates are
i.i.d. `N(m, σ²)` with `σ² = v > 0`, then `E EmpSE = σ c(n)` for every `n ≥ 2`. -/
theorem integral_empiricalSE_of_gaussian (hT : IsIIDSample T P) {est : 𝒪 → ℝ}
    (hest : Measurable est) {m v : ℝ} (hv : 0 < v)
    (hlaw : HasLaw (fun ω ↦ est (T 0 ω)) (gaussianReal m v.toNNReal) P) {n : ℕ} (hn : 2 ≤ n) :
    P[empiricalSE est T n] = √v * seBiasFactor n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hk : (0 : ℝ) < k := by exact_mod_cast hk1
  have hind : iIndepFun (fun (i : Fin (k + 1)) ω ↦ est (T i ω)) P :=
    (hT.comp hest).indep.precomp Fin.val_injective
  have hY : ∀ i : Fin (k + 1), HasLaw (fun ω ↦ est (T i ω))
      (gaussianReal m (v * (fun _ : Fin (k + 1) ↦ (1 : ℝ)) i).toNNReal) P := by
    intro i
    refine ⟨hest.comp_aemeasurable (hT.aemeasurable i), ?_⟩
    rw [mul_one, ← hlaw.map_eq]
    exact ((hT.ident i).comp hest).map_eq
  have hQ := hasLaw_cochranQ_div (m := k) (by simp) (fun _ ↦ one_pos) hv hind hY
  have he : empiricalSE est T (k + 1) = fun ω ↦ √(v / k) *
      √(cochranQ (fun _ : Fin (k + 1) ↦ (1 : ℝ)) (fun i ↦ est (T i ω)) / v) := by
    funext ω
    rw [empiricalSE, ← Real.sqrt_mul (by positivity), cochranQ_one_eq est hn]
    congr 1
    push_cast
    field_simp
    ring
  have hint : P[fun ω ↦ √(cochranQ (fun _ : Fin (k + 1) ↦ (1 : ℝ)) (fun i ↦ est (T i ω)) / v)] =
      ∫ x, √x ∂chiSquared k :=
    hQ.integral_comp (f := fun x ↦ √x) Real.continuous_sqrt.aestronglyMeasurable
  rw [he, integral_const_mul, hint, integral_sqrt_chiSquared hk1, seBiasFactor]
  have hk' : ((k + 1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
  have hk'' : ((k + 1 : ℕ) : ℝ) / 2 = ((k : ℝ) + 1) / 2 := by push_cast; ring
  rw [hk', hk'', Real.sqrt_div' _ hk.le, Real.sqrt_div' _ hk.le]
  field_simp

/-- **The variance of the empirical standard error of normal estimates**:
`Var EmpSE = σ² (1 - c(n)²)` for every `n ≥ 2`. -/
theorem variance_empiricalSE_of_gaussian (hT : IsIIDSample T P) {est : 𝒪 → ℝ}
    (hest : Measurable est) {m v : ℝ} (hv : 0 < v)
    (hlaw : HasLaw (fun ω ↦ est (T 0 ω)) (gaussianReal m v.toNNReal) P) {n : ℕ} (hn : 2 ≤ n) :
    Var[empiricalSE est T n; P] = v * (1 - seBiasFactor n ^ 2) := by
  obtain ⟨-, hV, -, h4⟩ := moments_of_gaussian (T := T) hv.le hlaw
  rw [variance_empiricalSE hT hest (h4.mono_exponent (by norm_num)) hn,
    integral_empiricalSE_of_gaussian hT hest hv hlaw hn, hV, mul_pow, Real.sq_sqrt hv.le]
  ring

/-! ### Bounds on the ratio of gamma functions -/

/-- `R(x) = (Γ(x + 1/2) / Γ(x))²`; `c(n)² = R(x) / x` for `x = (n - 1)/2`. -/
noncomputable def gammaHalfRatioSq (x : ℝ) : ℝ :=
  (Real.Gamma (x + 1 / 2) / Real.Gamma x) ^ 2

lemma sq_mul_rpow_half {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) ^ 2 = a * b := by
  rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- **Bounds from log convexity**: `x² / (x + 1/2) ≤ R(x) ≤ x` for `x > 0`. -/
lemma gammaHalfRatioSq_bounds {x : ℝ} (hx : 0 < x) :
    x ^ 2 / (x + 1 / 2) ≤ gammaHalfRatioSq x ∧ gammaHalfRatioSq x ≤ x := by
  have hG : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hG1 : 0 < Real.Gamma (x + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG3 : Real.Gamma (x + 1 / 2 + 1) = (x + 1 / 2) * Real.Gamma (x + 1 / 2) :=
    Real.Gamma_add_one (by linarith)
  have hG2 : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx.ne'
  -- `Γ(x + 1/2)² ≤ Γ(x) Γ(x + 1)`
  have hup := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := x) (t := x + 1)
    (a := 1 / 2) (b := 1 / 2) hx (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hup2 := pow_le_pow_left₀ (Real.Gamma_pos_of_pos (by positivity)).le hup 2
  rw [sq_mul_rpow_half hG.le (by positivity), hG2,
    show 1 / 2 * x + 1 / 2 * (x + 1) = x + 1 / 2 by ring] at hup2
  -- `Γ(x + 1)² ≤ Γ(x + 1/2) Γ(x + 3/2)`
  have hlo := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := x + 1 / 2)
    (t := x + 1 / 2 + 1) (a := 1 / 2) (b := 1 / 2) (by linarith) (by linarith) (by norm_num)
    (by norm_num) (by norm_num)
  have hlo2 := pow_le_pow_left₀ (Real.Gamma_pos_of_pos (by positivity)).le hlo 2
  rw [sq_mul_rpow_half hG1.le (by positivity), hG3,
    show 1 / 2 * (x + 1 / 2) + 1 / 2 * (x + 1 / 2 + 1) = x + 1 by ring, hG2] at hlo2
  unfold gammaHalfRatioSq
  rw [div_pow]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- `R(x + 1) = R(x) (x + 1/2)² / x²`. -/
lemma gammaHalfRatioSq_add_one {x : ℝ} (hx : 0 < x) :
    gammaHalfRatioSq (x + 1) = gammaHalfRatioSq x * (x + 1 / 2) ^ 2 / x ^ 2 := by
  unfold gammaHalfRatioSq
  rw [show x + 1 + 1 / 2 = x + 1 / 2 + 1 by ring, Real.Gamma_add_one (by linarith),
    Real.Gamma_add_one hx.ne']
  have hG : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  field_simp

/-- `R(x + j) / (x + j) → 1` as `j → ∞`. -/
lemma tendsto_gammaHalfRatioSq_div {x : ℝ} (hx : 0 < x) :
    Tendsto (fun j : ℕ ↦ gammaHalfRatioSq (x + j) / (x + j)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun j : ℕ ↦ (x + j) / (x + j + 1 / 2)) atTop (𝓝 1) := by
    have h : Tendsto (fun j : ℕ ↦ 1 - (1 / 2) * (x + j + 1 / 2)⁻¹) atTop (𝓝 (1 - 1 / 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _
          tendsto_natCast_atTop_atTop))))
    rw [mul_zero, sub_zero] at h
    refine h.congr' (Eventually.of_forall fun j ↦ ?_)
    have : 0 < x + j + 1 / 2 := by positivity
    field_simp
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun j ↦ ?_)
    (fun j ↦ ?_)
  · have hxj : 0 < x + j := by positivity
    have := (gammaHalfRatioSq_bounds hxj).1
    rw [div_le_div_iff₀ (by positivity) hxj]
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  · have hxj : 0 < x + j := by positivity
    exact (div_le_one hxj).2 (gammaHalfRatioSq_bounds hxj).2

/-- **The lower bound** `R(x) > x - 1/4` for `x ≥ 1/2`: `R(x) / (x - 1/4)` strictly decreases along
`x ↦ x + 1` and tends to `1`. -/
lemma sub_quarter_lt_gammaHalfRatioSq {x : ℝ} (hx : 1 / 2 ≤ x) :
    x - 1 / 4 < gammaHalfRatioSq x := by
  have hx0 : 0 < x := by linarith
  set a : ℕ → ℝ := fun j ↦ gammaHalfRatioSq (x + j) / (x + j - 1 / 4) with ha
  have hstep : ∀ j : ℕ, a (j + 1) < a j := by
    intro j
    have hxj : 0 < x + j := by positivity
    have hR : 0 < gammaHalfRatioSq (x + j) := by
      unfold gammaHalfRatioSq
      have := Real.Gamma_pos_of_pos hxj
      have := Real.Gamma_pos_of_pos (show 0 < x + j + 1 / 2 by positivity)
      positivity
    simp only [ha]
    push_cast
    rw [show x + (j + 1 : ℝ) = x + j + 1 by ring, gammaHalfRatioSq_add_one hxj,
      div_lt_div_iff₀ (by linarith) (by linarith)]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    nlinarith [mul_pos hR hxj, mul_pos (mul_pos hR hxj) hxj]
  have hanti : StrictAnti a := strictAnti_nat_of_succ_lt hstep
  have hlim : Tendsto a atTop (𝓝 1) := by
    have h2 : Tendsto (fun j : ℕ ↦ (x + j) / (x + j - 1 / 4)) atTop (𝓝 1) := by
      have h : Tendsto (fun j : ℕ ↦ 1 + (1 / 4) * (x + j - 1 / 4)⁻¹) atTop (𝓝 (1 + 1 / 4 * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _
            tendsto_natCast_atTop_atTop))))
      rw [mul_zero, add_zero] at h
      refine h.congr' (Eventually.of_forall fun j ↦ ?_)
      have : 0 < x + j - 1 / 4 := by have := j.cast_nonneg (α := ℝ); linarith
      rw [eq_div_iff this.ne', add_mul, mul_assoc, inv_mul_cancel₀ this.ne']
      ring
    have := (tendsto_gammaHalfRatioSq_div hx0).mul h2
    rw [mul_one] at this
    refine this.congr' (Eventually.of_forall fun j ↦ ?_)
    have : 0 < x + j := by positivity
    simp only [ha]
    field_simp
  have h1 : 1 ≤ a 1 := hanti.antitone.le_of_tendsto hlim 1
  have h0 : 1 < a 0 := lt_of_le_of_lt h1 (hanti (Nat.zero_lt_one))
  simp only [ha, Nat.cast_zero, add_zero] at h0
  rwa [one_lt_div (by linarith)] at h0

/-- **The upper bound** `R(x) < x - 1/4 + 1/(16 x)` for `x > 0`: `R(x) / (x - 1/4 + 1/(16 x))`
strictly increases along `x ↦ x + 1` and tends to `1`. -/
lemma gammaHalfRatioSq_lt {x : ℝ} (hx : 0 < x) :
    gammaHalfRatioSq x < x - 1 / 4 + 1 / (16 * x) := by
  have hq : ∀ y : ℝ, 0 < y → 0 < y - 1 / 4 + 1 / (16 * y) := by
    intro y hy
    have : y - 1 / 4 + 1 / (16 * y) = (16 * y ^ 2 - 4 * y + 1) / (16 * y) := by
      field_simp; ring
    rw [this]
    exact div_pos (by nlinarith [sq_nonneg (4 * y - 1 / 2)]) (by positivity)
  set a : ℕ → ℝ := fun j ↦ gammaHalfRatioSq (x + j) / (x + j - 1 / 4 + 1 / (16 * (x + j)))
    with ha
  have hstep : ∀ j : ℕ, a j < a (j + 1) := by
    intro j
    have hxj : 0 < x + j := by positivity
    have hR : 0 < gammaHalfRatioSq (x + j) := by
      unfold gammaHalfRatioSq
      have := Real.Gamma_pos_of_pos hxj
      have := Real.Gamma_pos_of_pos (show 0 < x + j + 1 / 2 by positivity)
      positivity
    simp only [ha]
    push_cast
    rw [show x + (j + 1 : ℝ) = x + j + 1 by ring, gammaHalfRatioSq_add_one hxj]
    set y := x + (j : ℝ)
    have e1 : y - 1 / 4 + 1 / (16 * y) = (16 * y ^ 2 - 4 * y + 1) / (16 * y) := by
      field_simp; ring
    have e2 : y + 1 - 1 / 4 + 1 / (16 * (y + 1)) =
        (16 * y ^ 2 + 28 * y + 13) / (16 * (y + 1)) := by
      field_simp; ring
    rw [e1, e2, div_div_eq_mul_div, div_div_eq_mul_div,
      div_lt_div_iff₀ (by nlinarith [sq_nonneg (4 * y - 1 / 2)]) (by positivity)]
    rw [mul_assoc (_ / _), div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    have hpoly : 0 < y ^ 2 + y / 4 + 1 / 4 := by positivity
    have := mul_pos hR hpoly
    linear_combination 16 * this
  have hmono : StrictMono a := strictMono_nat_of_lt_succ hstep
  have hlim : Tendsto a atTop (𝓝 1) := by
    have h2 : Tendsto (fun j : ℕ ↦ (x + j) / (x + j - 1 / 4 + 1 / (16 * (x + j)))) atTop
        (𝓝 1) := by
      have hu : Tendsto (fun j : ℕ ↦ (x + j)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _
          tendsto_natCast_atTop_atTop)
      have h : Tendsto (fun j : ℕ ↦ (1 - 1 / 4 * (x + j)⁻¹ + 1 / 16 * ((x + j)⁻¹) ^ 2)⁻¹) atTop
          (𝓝 (1 - 1 / 4 * 0 + 1 / 16 * 0 ^ 2)⁻¹) :=
        ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hu)).add
          (tendsto_const_nhds.mul (hu.pow 2))).inv₀ (by norm_num)
      norm_num at h
      refine h.congr' (Eventually.of_forall fun j ↦ ?_)
      have ht : 0 < x + j := by positivity
      have hd := hq (x + j) ht
      field_simp
    have := (tendsto_gammaHalfRatioSq_div hx).mul h2
    rw [mul_one] at this
    refine this.congr' (Eventually.of_forall fun j ↦ ?_)
    have : 0 < x + j := by positivity
    have := hq (x + j) this
    simp only [ha]
    field_simp
  have h1 : a 1 ≤ 1 := hmono.monotone.ge_of_tendsto hlim 1
  have h0 : a 0 < 1 := lt_of_lt_of_le (hmono Nat.zero_lt_one) h1
  simp only [ha, Nat.cast_zero, add_zero] at h0
  rwa [div_lt_one (hq x hx)] at h0

/-! ### Comparison with the first order approximation `σ² / (2 (n - 1))` -/

/-- `c(n)² = R(x) / x` with `x = (n - 1)/2`. -/
lemma seBiasFactor_sq {n : ℕ} (hn : 2 ≤ n) :
    seBiasFactor n ^ 2 = gammaHalfRatioSq (((n : ℝ) - 1) / 2) / (((n : ℝ) - 1) / 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < ((n : ℝ) - 1) / 2 := by linarith
  rw [seBiasFactor, gammaHalfRatioSq, show ((n : ℝ) - 1) / 2 + 1 / 2 = (n : ℝ) / 2 by ring,
    div_pow, mul_pow, Real.sq_sqrt (div_pos two_pos (by linarith)).le]
  field_simp

/-- **Two sided bounds on the exact variance factor**: for every `n ≥ 2`,
`1/(2(n - 1)) - 1/(4(n - 1)²) < 1 - c(n)² < 1/(2(n - 1))`. The first order value
`1/(2(n - 1))` overstates the exact factor `1 - c(n)²`. -/
theorem one_sub_seBiasFactor_sq_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 / (2 * ((n : ℝ) - 1)) - 1 / (4 * ((n : ℝ) - 1) ^ 2) < 1 - seBiasFactor n ^ 2 ∧
      1 - seBiasFactor n ^ 2 < 1 / (2 * ((n : ℝ) - 1)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set x := ((n : ℝ) - 1) / 2 with hxdef
  have hx : 1 / 2 ≤ x := by rw [hxdef]; linarith
  have hx0 : 0 < x := by linarith
  have hk : (n : ℝ) - 1 = 2 * x := by rw [hxdef]; ring
  have hlo := sub_quarter_lt_gammaHalfRatioSq hx
  have hup := gammaHalfRatioSq_lt hx0
  rw [seBiasFactor_sq hn, ← hxdef, hk]
  constructor
  · rw [show 1 / (2 * (2 * x)) - 1 / (4 * (2 * x) ^ 2) = 1 - (x - 1 / 4 + 1 / (16 * x)) / x by
      field_simp; ring]
    gcongr
  · rw [show 1 / (2 * (2 * x)) = 1 - (x - 1 / 4) / x by field_simp; ring]
    gcongr

/-- **The exact variance of the normal theory empirical standard error is smaller than the first
order value**: `Var EmpSE < σ² / (2 (n - 1))` for every `n ≥ 2`. -/
theorem variance_empiricalSE_of_gaussian_lt {Ω 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → 𝒪}
    (hT : IsIIDSample T P) {est : 𝒪 → ℝ}
    (hest : Measurable est) {m v : ℝ} (hv : 0 < v)
    (hlaw : HasLaw (fun ω ↦ est (T 0 ω)) (gaussianReal m v.toNNReal) P) {n : ℕ} (hn : 2 ≤ n) :
    Var[empiricalSE est T n; P] < v / (2 * ((n : ℝ) - 1)) := by
  rw [variance_empiricalSE_of_gaussian hT hest hv hlaw hn, div_eq_mul_one_div]
  exact mul_lt_mul_of_pos_left (one_sub_seBiasFactor_sq_bounds hn).2 hv

/-- **The first order value is asymptotically exact**: `2 (n - 1) (1 - c(n)²) → 1`. -/
theorem tendsto_two_mul_one_sub_seBiasFactor_sq :
    Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) - 1) * (1 - seBiasFactor n ^ 2)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n : ℕ ↦ 1 - 1 / 2 * ((n : ℝ) - 1)⁻¹) atTop (𝓝 (1 - 1 / 2 * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)))
  rw [mul_zero, sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hk : 0 < (n : ℝ) - 1 := by linarith
    have h := (one_sub_seBiasFactor_sq_bounds hn).1
    have e : 1 - 1 / 2 * ((n : ℝ) - 1)⁻¹ =
        2 * ((n : ℝ) - 1) * (1 / (2 * ((n : ℝ) - 1)) - 1 / (4 * ((n : ℝ) - 1) ^ 2)) := by
      field_simp; ring
    rw [e]
    exact (mul_lt_mul_of_pos_left h (by positivity)).le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hk : 0 < (n : ℝ) - 1 := by linarith
    have h := (mul_lt_mul_of_pos_left (one_sub_seBiasFactor_sq_bounds hn).2
      (show 0 < 2 * ((n : ℝ) - 1) by positivity))
    rw [mul_one_div_cancel (by positivity)] at h
    exact h.le

/-- **Two replications**: `c(2)² = 2/π`, so the exact variance factor is `1 - 2/π`, which is
strictly smaller than the first order value `1/2`. -/
theorem one_sub_seBiasFactor_two_sq :
    1 - seBiasFactor 2 ^ 2 = 1 - 2 / Real.pi ∧ 1 - 2 / Real.pi < 1 / 2 ∧
      1 - 2 / Real.pi ≠ 1 / 2 := by
  have hc : seBiasFactor 2 ^ 2 = 2 / Real.pi := by
    rw [seBiasFactor]
    norm_num
    rw [Real.Gamma_one_half_eq, div_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt Real.pi_pos.le]
  have hπ' : 1 / 2 < 2 / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
  refine ⟨by rw [hc], by linarith, by linarith⟩

end SimulationPerformance

end CausalInference
