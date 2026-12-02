/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.LinearModelLikelihoodRatio
public import CausalInference.NetworkMetaAnalysis.LinearModelVariance
public import CausalInference.Estimation.CramerRao

/-!
# Least variance among all unbiased estimators in the Gaussian linear model

Let `y` have independent coordinates `yᵢ ~ N((X β)ᵢ, σ²)`, `σ² > 0`, with `X` of full column rank.
The Gauss-Markov theorem compares `cᵀ β̂` only with linear unbiased estimators. Under normality it
is best among **all** unbiased estimators: every statistic `T(y)`, square integrable under `P_β`
and unbiased for `cᵀ β` at every parameter, has `Var_β(T) ≥ σ² cᵀ (Xᵀ X)⁻¹ c`, and
`cᵀ β̂` attains this bound. No differentiation under the integral sign is assumed.

* **A change of measure bound** (`ParametricFamily.sq_mean_sub_le_variance_mul`): in a dominated
  family with `f(·; θ) > 0`, if the likelihood ratio `L = f(·; θ') / f(·; θ)` and `T` are square
  integrable under `P_θ`, then `T` is `P_θ'`-integrable and
  `(E_θ' T - E_θ T)² ≤ Var_θ(T) (E_θ L² - 1)` (Hammersley 1950; Chapman and Robbins 1951). Proof:
  `E_θ[T (L - 1)] = E_θ' T - E_θ T` and `E_θ[L - 1] = 0`, then `cramer_rao_core`.
* **The Gaussian linear model as a dominated family** (`gaussianLinearFamily`) with density the
  Gaussian likelihood `gaussianLik`, and law `⊗ᵢ N((X β)ᵢ, σ²)` (`gaussianLinearFamily_law`).
* **The second moment of the likelihood ratio** (`integral_ratio_sq_gaussianLinearFamily`):
  `E_β[L²] = exp(‖X (β' - β)‖² / σ²)`, from
  `φ(x; m')² / φ(x; m) = e^{(m' - m)² / σ²} φ(x; 2m' - m)`.
* **The bound** (`le_variance_of_integral_eq_dotProduct`): along `β' = β + t (Xᵀ X)⁻¹ c`,
  `(t κ)² ≤ Var_β(T) (exp(t² κ / σ²) - 1)` with `κ = cᵀ (Xᵀ X)⁻¹ c`, and `t → 0` gives
  `σ² κ ≤ Var_β(T)`.
* **Attainment and uniqueness** (`variance_dotProduct_glsEstimate_pi_gaussian`,
  `ae_eq_of_variance_eq`): `Var_β(cᵀ β̂) = σ² κ`; an unbiased `T` with this variance at `β` equals
  `cᵀ β̂` almost surely under `P_β`. Proof: the bound for `(T + cᵀ β̂) / 2` forces
  `Var(T - cᵀ β̂) = 0`.
* **A general covariance** (`le_variance_of_multivariateGaussian`,
  `variance_dotProduct_glsEstimate_multivariateGaussian`): for `y ~ N(X β, σ² V)` with `V`
  positive definite, every unbiased square integrable `T` has
  `Var_β(T) ≥ σ² cᵀ (Xᵀ V⁻¹ X)⁻¹ c`, attained by the generalized least squares estimate. Proof:
  with `V = L Lᵀ`, `N(μ, σ² L Lᵀ)` is the law of `L z` with `z ~ ⊗ᵢ N((L⁻¹ μ)ᵢ, σ²)`
  (`multivariateGaussian_eq_map_pi`), which reduces to the design `L⁻¹ X`.

## Main definitions

* `gaussianLinearFamily`.

## Main results

* `ParametricFamily.integrable_law_of_memLp_ratio`, `ParametricFamily.sq_mean_sub_le_variance_mul`.
* `gaussianLinearFamily_law`, `integral_ratio_sq_gaussianLinearFamily`,
  `le_variance_of_integral_eq_dotProduct`, `variance_dotProduct_glsEstimate_pi_gaussian`,
  `ae_eq_of_variance_eq`, `integrable_pi_gaussian_of_memLp`, `variance_dotProduct_pi_gaussian`.
* `multivariateGaussian_eq_map_pi`, `le_variance_of_multivariateGaussian`,
  `variance_dotProduct_glsEstimate_multivariateGaussian`.

## References

* J. M. Hammersley, *On estimating restricted parameters*, Journal of the Royal Statistical
  Society Series B 12 (1950).
* D. G. Chapman and H. Robbins, *Minimum variance estimation without regularity assumptions*,
  Annals of Mathematical Statistics 22 (1951).
* C. R. Rao, *Linear Statistical Inference and Its Applications*, second edition, Wiley (1973).
* E. L. Lehmann and G. Casella, *Theory of Point Estimation*, second edition, Springer (1998).
-/

@[expose] public section

namespace CausalInference

open Matrix MeasureTheory ProbabilityTheory Filter Topology

/-! ### A change of measure bound in a dominated family -/

namespace ParametricFamily

variable {P S : Type*} [MeasurableSpace S] {F : ParametricFamily P S} {θ θ' : P}

/-- `E_θ[g L] = E_θ'[g]` for the likelihood ratio `L = f(·; θ') / f(·; θ)`, when `f(·; θ) > 0`. -/
theorem integral_mul_ratio (hθ : θ ∈ F.Θ) (hθ' : θ' ∈ F.Θ) (hpos : ∀ x, 0 < F.density θ x)
    (g : S → ℝ) :
    ∫ x, g x * (F.density θ' x / F.density θ x) ∂F.law θ = ∫ x, g x ∂F.law θ' := by
  rw [integral_law hθ, integral_law hθ']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  field_simp [(hpos x).ne']

/-- `g` is `P_θ'`-integrable exactly when `g L` is `P_θ`-integrable. -/
theorem integrable_law_iff_mul_ratio (hθ : θ ∈ F.Θ) (hθ' : θ' ∈ F.Θ)
    (hpos : ∀ x, 0 < F.density θ x) {g : S → ℝ} :
    Integrable g (F.law θ') ↔
      Integrable (fun x => g x * (F.density θ' x / F.density θ x)) (F.law θ) := by
  rw [integrable_law_iff hθ, integrable_law_iff hθ']
  refine integrable_congr (Eventually.of_forall fun x => ?_)
  simp only
  field_simp [(hpos x).ne']

/-- **Integrability at a second parameter**: if `T` and the likelihood ratio
`L = f(·; θ') / f(·; θ)` are square integrable under `P_θ`, with `f(·; θ) > 0`, then `T` is
`P_θ'`-integrable. -/
theorem integrable_law_of_memLp_ratio (hθ : θ ∈ F.Θ) (hθ' : θ' ∈ F.Θ)
    (hpos : ∀ x, 0 < F.density θ x)
    (hL : MemLp (fun x => F.density θ' x / F.density θ x) 2 (F.law θ)) {T : S → ℝ}
    (hT : MemLp T 2 (F.law θ)) : Integrable T (F.law θ') :=
  (integrable_law_iff_mul_ratio hθ hθ' hpos).2 (hT.integrable_mul hL)

/-- **The change of measure bound** (Hammersley 1950; Chapman and Robbins 1951). In a dominated
family, let `θ, θ' ∈ Θ`, `f(·; θ) > 0`, and let the likelihood ratio `L = f(·; θ') / f(·; θ)` and
the statistic `T` be square integrable under `P_θ`. Then
`(E_θ' T - E_θ T)² ≤ Var_θ(T) (E_θ L² - 1)`. No derivative in the parameter is used. -/
theorem sq_mean_sub_le_variance_mul (hθ : θ ∈ F.Θ) (hθ' : θ' ∈ F.Θ)
    (hpos : ∀ x, 0 < F.density θ x)
    (hL : MemLp (fun x => F.density θ' x / F.density θ x) 2 (F.law θ)) {T : S → ℝ}
    (hT : MemLp T 2 (F.law θ)) :
    (∫ x, T x ∂F.law θ' - ∫ x, T x ∂F.law θ) ^ 2 ≤
      Var[T; F.law θ] * (∫ x, (F.density θ' x / F.density θ x) ^ 2 ∂F.law θ - 1) := by
  have := isProbabilityMeasure_law hθ
  have := isProbabilityMeasure_law hθ'
  set L : S → ℝ := fun x => F.density θ' x / F.density θ x with hLdef
  set s : S → ℝ := fun x => L x - 1 with hsdef
  have hLi : Integrable L (F.law θ) := hL.integrable one_le_two
  have hL2 : Integrable (fun x => L x ^ 2) (F.law θ) := hL.integrable_sq
  have hEL : ∫ x, L x ∂F.law θ = 1 := by
    have h := integral_mul_ratio hθ hθ' hpos (fun _ => 1)
    simp only [one_mul] at h
    rw [h, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hs : MemLp s 2 (F.law θ) := hL.sub (memLp_const 1)
  have hs0 : (F.law θ)[s] = 0 := by
    change ∫ x, (L x - 1) ∂F.law θ = 0
    rw [integral_sub hLi (integrable_const _), hEL, integral_const, probReal_univ, smul_eq_mul,
      mul_one, sub_self]
  have hs2 : (F.law θ)[s ^ 2] = ∫ x, L x ^ 2 ∂F.law θ - 1 := by
    have e : (s ^ 2) = fun x => L x ^ 2 - 2 * L x + 1 := by
      funext x; simp only [Pi.pow_apply, hsdef]; ring
    rw [e, show ∫ x, (fun x => L x ^ 2 - 2 * L x + 1) x ∂F.law θ =
        ∫ x, (L x ^ 2 - 2 * L x + 1) ∂F.law θ from rfl,
      integral_add (f := fun x => L x ^ 2 - 2 * L x) (hL2.sub (hLi.const_mul 2))
        (integrable_const _),
      integral_sub (f := fun x => L x ^ 2) (g := fun x => 2 * L x) hL2 (hLi.const_mul 2),
      integral_const_mul, hEL, integral_const, probReal_univ,
      smul_eq_mul, mul_one]
    ring
  have hTs : (F.law θ)[T * s] = ∫ x, T x ∂F.law θ' - ∫ x, T x ∂F.law θ := by
    change ∫ x, T x * (L x - 1) ∂F.law θ = _
    simp only [mul_sub, mul_one]
    rw [integral_sub (f := fun x => T x * L x) (hT.integrable_mul hL) (hT.integrable one_le_two),
      integral_mul_ratio hθ hθ' hpos T]
  rw [← hTs, ← hs2]
  rcases (integral_nonneg fun x => sq_nonneg (s x) : 0 ≤ (F.law θ)[s ^ 2]).eq_or_lt with h0 | hpos2
  · have hz : s ^ 2 =ᵐ[F.law θ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (s x)) hs.integrable_sq).1 h0.symm
    have hTz : (F.law θ)[T * s] = 0 := by
      rw [integral_eq_zero_of_ae]
      filter_upwards [hz] with x hx
      simp only [Pi.pow_apply, Pi.zero_apply, pow_eq_zero_iff two_ne_zero] at hx
      simp [hx]
    rw [hTz, ← h0]
    simp
  · have h := (cramer_rao_core hT hs hs0 hpos2).1
    rwa [div_le_iff₀ hpos2] at h

end ParametricFamily

namespace NetworkMetaAnalysis

/-! ### The Gaussian linear model as a dominated family -/

section Family

variable {n p : Type*} [Fintype n] [Fintype p]

/-- A positive variance is a nonzero `ℝ≥0` variance. -/
theorem toNNReal_ne_zero_of_pos {σ2 : ℝ} (hσ : 0 < σ2) : σ2.toNNReal ≠ 0 := by
  rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hσ

/-- **The Gaussian linear model with known variance** as a dominated family: sample space `ℝⁿ`
with Lebesgue measure, parameter `β ∈ ℝ^p`, and density the Gaussian likelihood
`y ↦ ∏ᵢ φ(yᵢ; (X β)ᵢ, σ²)` (`gaussianLik`), for `σ² > 0`. -/
noncomputable def gaussianLinearFamily (X : Matrix n p ℝ) {σ2 : ℝ} (hσ : 0 < σ2) :
    ParametricFamily (p → ℝ) (n → ℝ) where
  ν := Measure.pi fun _ => volume
  Θ := Set.univ
  density b y := gaussianLik X y b σ2
  measurable_density b := Finset.measurable_prod _ fun i _ =>
    (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)
  density_nonneg b _ y := Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _
  integrable_density b _ := Integrable.fintype_prod
    (f := fun i => gaussianPDFReal ((X *ᵥ b) i) σ2.toNNReal) fun i => integrable_gaussianPDFReal _ _
  integral_density b _ := by
    change ∫ y, ∏ i, gaussianPDFReal ((X *ᵥ b) i) σ2.toNNReal (y i)
      ∂Measure.pi (fun _ => volume) = 1
    rw [integral_fintype_prod_eq_prod (f := fun i => gaussianPDFReal ((X *ᵥ b) i) σ2.toNNReal)]
    exact Finset.prod_eq_one fun i _ =>
      integral_gaussianPDFReal_eq_one _ (toNNReal_ne_zero_of_pos hσ)

variable {X : Matrix n p ℝ} {σ2 : ℝ} (hσ : 0 < σ2)
include hσ

/-- **The law of the family is `⊗ᵢ N((X β)ᵢ, σ²)`**: both measures agree on boxes, by Fubini for a
product of indicators. -/
theorem gaussianLinearFamily_law (b : p → ℝ) :
    (gaussianLinearFamily X hσ).law b =
      Measure.pi fun i => gaussianReal ((X *ᵥ b) i) σ2.toNNReal := by
  set F := gaussianLinearFamily X hσ
  have hv := toNNReal_ne_zero_of_pos hσ
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hlaw_i : ∀ i, gaussianReal ((X *ᵥ b) i) σ2.toNNReal (s i) = ENNReal.ofReal
      (∫ x, (s i).indicator (gaussianPDFReal ((X *ᵥ b) i) σ2.toNNReal) x) := fun i => by
    rw [gaussianReal_apply_eq_integral _ hv, integral_indicator (hs i)]
  have hprod : (Set.univ.pi s).indicator (fun x : n → ℝ => F.density b x) =
      fun x => ∏ i, (s i).indicator (gaussianPDFReal ((X *ᵥ b) i) σ2.toNNReal) (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ =>
        (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [Set.mem_univ_pi] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  have hint := (F.integrable_density b (Set.mem_univ b)).integrableOn (s := Set.univ.pi s)
  rw [ParametricFamily.law, withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (F.density_nonneg b (Set.mem_univ b))),
    ← integral_indicator (MeasurableSet.univ_pi hs)]
  change ENNReal.ofReal (∫ x, (Set.univ.pi s).indicator
    (fun x : n → ℝ => F.density b x) x ∂Measure.pi fun _ => volume) = _
  rw [hprod, integral_fintype_prod_eq_prod
      (f := fun i => (s i).indicator (gaussianPDFReal ((X *ᵥ b) i) σ2.toNNReal)),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun x =>
      Set.indicator_nonneg (fun y _ => gaussianPDFReal_nonneg _ _ y) x]
  exact Finset.prod_congr rfl fun i _ => (hlaw_i i).symm

/-- The density of the family is positive. -/
theorem gaussianLinearFamily_density_pos (b : p → ℝ) (y : n → ℝ) :
    0 < (gaussianLinearFamily X hσ).density b y :=
  Finset.prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ (toNNReal_ne_zero_of_pos hσ)

omit hσ in
/-- **Completing the square**: `φ(x; m')² / φ(x; m) = exp((m' - m)² / v) φ(x; 2m' - m)` for the
Gaussian density with variance `v > 0`. -/
theorem gaussianPDFReal_sq_div_eq {m m' v : ℝ} (hv : 0 < v) (x : ℝ) :
    gaussianPDFReal m' v.toNNReal x ^ 2 / gaussianPDFReal m v.toNNReal x =
      Real.exp ((m' - m) ^ 2 / v) * gaussianPDFReal (2 * m' - m) v.toNNReal x := by
  have hpos := gaussianPDFReal_pos m v.toNNReal x (toNNReal_ne_zero_of_pos hv)
  rw [div_eq_iff hpos.ne']
  simp only [gaussianPDFReal, Real.coe_toNNReal _ hv.le]
  set c := (√(2 * Real.pi * v))⁻¹
  calc (c * Real.exp (-(x - m') ^ 2 / (2 * v))) ^ 2
      = c ^ 2 * Real.exp (-(x - m') ^ 2 / (2 * v) + -(x - m') ^ 2 / (2 * v)) := by
        rw [Real.exp_add]; ring
    _ = c ^ 2 * Real.exp ((m' - m) ^ 2 / v + -(x - (2 * m' - m)) ^ 2 / (2 * v) +
        -(x - m) ^ 2 / (2 * v)) := by
        congr 2
        field_simp
        ring
    _ = Real.exp ((m' - m) ^ 2 / v) * (c * Real.exp (-(x - (2 * m' - m)) ^ 2 / (2 * v))) *
        (c * Real.exp (-(x - m) ^ 2 / (2 * v))) := by
        rw [Real.exp_add, Real.exp_add]; ring

/-- The density times the squared likelihood ratio is a product of rescaled Gaussian densities. -/
theorem density_mul_ratio_sq (b b' : p → ℝ) (y : n → ℝ) :
    (gaussianLinearFamily X hσ).density b y *
        ((gaussianLinearFamily X hσ).density b' y / (gaussianLinearFamily X hσ).density b y) ^ 2 =
      ∏ i, (Real.exp (((X *ᵥ b') i - (X *ᵥ b) i) ^ 2 / σ2) *
        gaussianPDFReal (2 * (X *ᵥ b') i - (X *ᵥ b) i) σ2.toNNReal (y i)) := by
  have hf := gaussianLinearFamily_density_pos (X := X) hσ b y
  have e : (gaussianLinearFamily X hσ).density b y *
      ((gaussianLinearFamily X hσ).density b' y / (gaussianLinearFamily X hσ).density b y) ^ 2 =
      (gaussianLinearFamily X hσ).density b' y ^ 2 / (gaussianLinearFamily X hσ).density b y := by
    field_simp
  rw [e]
  change (∏ i, gaussianPDFReal ((X *ᵥ b') i) σ2.toNNReal (y i)) ^ 2 /
    ∏ i, gaussianPDFReal ((X *ᵥ b) i) σ2.toNNReal (y i) = _
  rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => gaussianPDFReal_sq_div_eq hσ (y i)

/-- **The likelihood ratio is square integrable**, and **its second moment** is
`E_β[L²] = exp(‖X (β' - β)‖² / σ²)`, for `L = f(·; β') / f(·; β)`. -/
theorem integral_ratio_sq_gaussianLinearFamily (b b' : p → ℝ) :
    MemLp (fun y => (gaussianLinearFamily X hσ).density b' y /
        (gaussianLinearFamily X hσ).density b y) 2 ((gaussianLinearFamily X hσ).law b) ∧
      ∫ y, ((gaussianLinearFamily X hσ).density b' y /
          (gaussianLinearFamily X hσ).density b y) ^ 2 ∂(gaussianLinearFamily X hσ).law b =
        Real.exp ((X *ᵥ (b' - b)) ⬝ᵥ (X *ᵥ (b' - b)) / σ2) := by
  set F := gaussianLinearFamily X hσ
  have hv := toNNReal_ne_zero_of_pos hσ
  have hm : Measurable fun y => F.density b' y / F.density b y :=
    (F.measurable_density b').div (F.measurable_density b)
  have hprodInt : Integrable (fun y : n → ℝ => ∏ i, (Real.exp (((X *ᵥ b') i - (X *ᵥ b) i) ^ 2 /
      σ2) * gaussianPDFReal (2 * (X *ᵥ b') i - (X *ᵥ b) i) σ2.toNNReal (y i)))
      (Measure.pi fun _ => volume) :=
    Integrable.fintype_prod (f := fun i t => Real.exp (((X *ᵥ b') i - (X *ᵥ b) i) ^ 2 / σ2) *
      gaussianPDFReal (2 * (X *ᵥ b') i - (X *ᵥ b) i) σ2.toNNReal t) fun i =>
        (integrable_gaussianPDFReal _ _).const_mul _
  have hsqInt : Integrable (fun y => (F.density b' y / F.density b y) ^ 2) (F.law b) := by
    rw [ParametricFamily.integrable_law_iff (Set.mem_univ b)]
    exact hprodInt.congr (Eventually.of_forall fun y => (density_mul_ratio_sq hσ b b' y).symm)
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hsqInt, ?_⟩
  rw [ParametricFamily.integral_law (Set.mem_univ b)]
  refine (integral_congr_ae (Eventually.of_forall fun y =>
    density_mul_ratio_sq hσ b b' y)).trans ?_
  change ∫ y, _ ∂Measure.pi (fun _ => volume) = _
  rw [integral_fintype_prod_eq_prod (f := fun i t => Real.exp (((X *ᵥ b') i - (X *ᵥ b) i) ^ 2 /
    σ2) * gaussianPDFReal (2 * (X *ᵥ b') i - (X *ᵥ b) i) σ2.toNNReal t)]
  simp only [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, mul_one]
  rw [← Real.exp_sum, ← Finset.sum_div]
  congr 2
  simp only [dotProduct, mulVec_sub, Pi.sub_apply, sq]

end Family

/-! ### The bound -/

section Bound

/-- **From the change of measure bound to the information bound**: if `b > 0` and
`(t a)² ≤ V (exp(t² b) - 1)` for every `t > 0`, then `a² ≤ V b`. Proof:
`exp u - 1 ≤ u exp u`, divide by `t²` and let `t → 0`. -/
theorem sq_le_mul_of_forall_sq_le_mul_exp {a b V : ℝ} (hb : 0 < b)
    (h : ∀ t : ℝ, 0 < t → (t * a) ^ 2 ≤ V * (Real.exp (t ^ 2 * b) - 1)) : a ^ 2 ≤ V * b := by
  have hV : 0 ≤ V := by
    have h1 := h 1 one_pos
    have he : 0 < Real.exp (1 ^ 2 * b) - 1 := by
      have := Real.add_one_lt_exp (by positivity : (1 : ℝ) ^ 2 * b ≠ 0)
      linarith
    by_contra hV
    have : V * (Real.exp (1 ^ 2 * b) - 1) < 0 := mul_neg_of_neg_of_pos (not_le.1 hV) he
    nlinarith [sq_nonneg (1 * a)]
  have hk : ∀ t : ℝ, 0 < t → a ^ 2 ≤ V * b * Real.exp (t ^ 2 * b) := by
    intro t ht
    set u := t ^ 2 * b
    have hu : Real.exp u - 1 ≤ u * Real.exp u := by
      have h1 : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
      have h2 : Real.exp u * (1 - Real.exp (-u)) = Real.exp u - 1 := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [← h2, mul_comm u]
      exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
    have h3 := (h t ht).trans (mul_le_mul_of_nonneg_left hu hV)
    have ht2 : 0 < t ^ 2 := by positivity
    have h4 : t ^ 2 * a ^ 2 ≤ t ^ 2 * (V * b * Real.exp u) := by
      calc t ^ 2 * a ^ 2 = (t * a) ^ 2 := by ring
        _ ≤ V * (u * Real.exp u) := h3
        _ = t ^ 2 * (V * b * Real.exp u) := by simp only [u]; ring
    exact le_of_mul_le_mul_left h4 ht2
  have hlim : Tendsto (fun t : ℝ => V * b * Real.exp (t ^ 2 * b)) (𝓝[>] 0) (𝓝 (V * b)) := by
    have hc : Continuous fun t : ℝ => V * b * Real.exp (t ^ 2 * b) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => hk t ht)

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p] {X : Matrix n p ℝ} {σ2 : ℝ}

/-- `Xᵀ X` is invertible for `X` of full column rank. -/
theorem isUnit_transpose_mul_self (hX : Function.Injective X.mulVec) : IsUnit (Xᵀ * X) := by
  classical
  have := (isUnit_transpose_mul_mul_iff (W := (1 : Matrix n n ℝ)) PosDef.one).2 hX
  rwa [Matrix.mul_one] at this

/-- `cᵀ (Xᵀ X)⁻¹ c ≥ 0`. -/
theorem dotProduct_inv_gram_nonneg (hX : Function.Injective X.mulVec) (c : p → ℝ) :
    0 ≤ c ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ c) := by
  classical
  have h := (posDef_inv_gram_inv (V := (1 : Matrix n n ℝ)) PosDef.one hX).posSemidef
  simp only [inv_one, Matrix.mul_one] at h
  simpa only [star_trivial] using h.dotProduct_mulVec_nonneg c

/-- **The variance bound for every unbiased estimator in the Gaussian linear model.** Let
`P_β = ⊗ᵢ N((X β)ᵢ, σ²)` with `σ² > 0` and `X` of full column rank, and let `T` be unbiased for
`cᵀ β` at every `β` and square integrable under `P_β`. Then
`σ² cᵀ (Xᵀ X)⁻¹ c ≤ Var_β(T)`. Square integrability is assumed only at the parameter `β` where the
variance is evaluated; `T` is then integrable under every `P_β'`
(`ParametricFamily.integrable_law_of_memLp_ratio`). -/
theorem le_variance_of_integral_eq_dotProduct (hX : Function.Injective X.mulVec) (hσ : 0 < σ2)
    {c : p → ℝ} {T : (n → ℝ) → ℝ}
    (hunb : ∀ β', ∫ y, T y ∂Measure.pi (fun i => gaussianReal ((X *ᵥ β') i) σ2.toNNReal) =
      c ⬝ᵥ β') (β : p → ℝ)
    (hT : MemLp T 2 (Measure.pi fun i => gaussianReal ((X *ᵥ β) i) σ2.toNNReal)) :
    σ2 * (c ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ c)) ≤
      Var[T; Measure.pi fun i => gaussianReal ((X *ᵥ β) i) σ2.toNNReal] := by
  set F := gaussianLinearFamily X hσ
  simp only [← gaussianLinearFamily_law hσ] at hunb hT ⊢
  set d := (Xᵀ * X)⁻¹ *ᵥ c
  set κ := c ⬝ᵥ d
  have hG := isUnit_transpose_mul_self hX
  have hXd : (Xᵀ * X) *ᵥ d = c := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hG), one_mulVec]
  have hκ0 : 0 ≤ κ := dotProduct_inv_gram_nonneg hX c
  rcases hκ0.eq_or_lt with h0 | hκ
  · rw [← h0, mul_zero]; exact variance_nonneg _ _
  have hnorm : ∀ t : ℝ, (X *ᵥ ((β + t • d) - β)) ⬝ᵥ (X *ᵥ ((β + t • d) - β)) = t ^ 2 * κ := by
    intro t
    rw [add_sub_cancel_left, mulVec_smul, smul_dotProduct, dotProduct_smul, mulVec_dotProduct_eq,
      mulVec_mulVec, hXd, smul_eq_mul, smul_eq_mul, dotProduct_comm d c]
    ring
  have hb : 0 < κ / σ2 := div_pos hκ hσ
  have key := sq_le_mul_of_forall_sq_le_mul_exp (a := κ) (V := Var[T; F.law β]) hb
    fun t _ => by
      obtain ⟨hL, hL2⟩ := integral_ratio_sq_gaussianLinearFamily (X := X) hσ β (β + t • d)
      have h := ParametricFamily.sq_mean_sub_le_variance_mul (Set.mem_univ β)
        (Set.mem_univ (β + t • d)) (gaussianLinearFamily_density_pos (X := X) hσ β) hL hT
      rw [hL2, hnorm, hunb, hunb, dotProduct_add, dotProduct_smul, smul_eq_mul,
        add_sub_cancel_left] at h
      convert h using 3
      rw [mul_div_assoc]
  have h1 : κ * κ ≤ κ * (Var[T; F.law β] / σ2) := by
    calc κ * κ = κ ^ 2 := by ring
      _ ≤ Var[T; F.law β] * (κ / σ2) := key
      _ = κ * (Var[T; F.law β] / σ2) := by ring
  have h2 := le_of_mul_le_mul_left h1 hκ
  rw [le_div_iff₀ hσ] at h2
  linarith

/-- **The least squares estimate attains the bound**: under `P_β = ⊗ᵢ N((X β)ᵢ, σ²)` with
`σ² > 0` and `X` of full column rank, `cᵀ β̂` (with `β̂ = (Xᵀ X)⁻¹ Xᵀ y`) is square integrable,
unbiased for `cᵀ β`, and has variance `σ² cᵀ (Xᵀ X)⁻¹ c`. -/
theorem variance_dotProduct_glsEstimate_pi_gaussian [DecidableEq n]
    (hX : Function.Injective X.mulVec) (hσ : 0 < σ2) (c β : p → ℝ) :
    MemLp (fun y => c ⬝ᵥ glsEstimate X 1 y) 2
        (Measure.pi fun i => gaussianReal ((X *ᵥ β) i) σ2.toNNReal) ∧
      ∫ y, c ⬝ᵥ glsEstimate X 1 y ∂Measure.pi (fun i => gaussianReal ((X *ᵥ β) i) σ2.toNNReal) =
        c ⬝ᵥ β ∧
      Var[fun y => c ⬝ᵥ glsEstimate X 1 y;
        Measure.pi fun i => gaussianReal ((X *ᵥ β) i) σ2.toNNReal] =
        σ2 * (c ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ c)) := by
  set V : Matrix n n ℝ := σ2 • 1
  have hV : V.PosDef := PosDef.one.smul hσ
  have h := isLinearModel_pi_gaussian X (v := fun _ => σ2) fun _ => hσ
  rw [← smul_one_eq_diagonal] at h
  set P := Measure.pi fun i => gaussianReal ((X *ᵥ β) i) σ2.toNNReal
  have := h.isProbabilityMeasure β
  set a := (glsMatrix X V)ᵀ *ᵥ c with ha
  have hfun : (fun y => c ⬝ᵥ glsEstimate X 1 y) = fun y => a ⬝ᵥ y := by
    funext y
    rw [← glsEstimate_smul hσ.ne' X 1 y, glsEstimate, dotProduct_mulVec, ← mulVec_transpose]
  have hmem : ∀ i, MemLp (fun y : n → ℝ => y i) 2 P := h.memLp β
  have hmemT : MemLp (fun y : n → ℝ => a ⬝ᵥ y) 2 P :=
    memLp_finsetSum _ fun i _ => (hmem i).const_mul (a i)
  have hXa : Xᵀ *ᵥ a = c := by
    rw [mulVec_mulVec, ← transpose_mul, glsMatrix_mul_self hV hX, transpose_one, one_mulVec]
  have hGV : glsMatrix X V * V * (glsMatrix X V)ᵀ = σ2 • (Xᵀ * X)⁻¹ := by
    rw [glsMatrix_mul_mul_transpose hV hX]
    simp only [V, inv_smul_of_ne_zero hσ.ne', inv_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, inv_smul_of_ne_zero (inv_ne_zero hσ.ne'), inv_inv]
  refine ⟨by rw [hfun]; exact hmemT, ?_, ?_⟩
  · rw [hfun]
    change ∫ y, ∑ i, a i * y i ∂P = _
    rw [integral_finsetSum _ fun i _ => ((hmem i).integrable one_le_two).const_mul (a i)]
    have hint : ∀ i, ∫ y : n → ℝ, y i ∂P = (X *ᵥ β) i := h.integral_eq β
    simp only [integral_const_mul, hint]
    change a ⬝ᵥ (X *ᵥ β) = _
    rw [dotProduct_comm, mulVec_dotProduct_eq, hXa, dotProduct_comm]
  · rw [hfun]
    have e := BiasAnalysis.VarianceCovariance.variance_linearization_cov
      (fun i (y : n → ℝ) => y i) hmem a
    rw [BiasAnalysis.VarianceCovariance.quadraticVariance_eq_dotProduct, h.covMatrix_eq] at e
    refine e.trans ?_
    rw [ha, mulVec_dotProduct_eq, transpose_transpose, mulVec_mulVec, mulVec_mulVec,
      show (σ2 • 1 : Matrix n n ℝ) = V from rfl, hGV, smul_mulVec, dotProduct_smul, smul_eq_mul]

omit [DecidableEq p] in
/-- **The variance of a linear statistic**: under `P_β = ⊗ᵢ N((X β)ᵢ, σ²)` with `σ² > 0`,
`Var_β(aᵀ y) = σ² aᵀ a`. -/
theorem variance_dotProduct_pi_gaussian (hσ : 0 < σ2) (a : n → ℝ) (β : p → ℝ) :
    Var[fun y => a ⬝ᵥ y; Measure.pi fun i => gaussianReal ((X *ᵥ β) i) σ2.toNNReal] =
      σ2 * (a ⬝ᵥ a) := by
  classical
  have h := isLinearModel_pi_gaussian X (v := fun _ => σ2) fun _ => hσ
  rw [← smul_one_eq_diagonal] at h
  have e := BiasAnalysis.VarianceCovariance.variance_linearization_cov
    (fun i (y : n → ℝ) => y i) (h.memLp β) a
  rw [BiasAnalysis.VarianceCovariance.quadraticVariance_eq_dotProduct, h.covMatrix_eq] at e
  refine e.trans ?_
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

omit [DecidableEq p] in
/-- **Integrability at every parameter**: a statistic square integrable under one
`P_β = ⊗ᵢ N((X β)ᵢ, σ²)` is integrable under every `P_β'`. -/
theorem integrable_pi_gaussian_of_memLp (hσ : 0 < σ2) {T : (n → ℝ) → ℝ} {β : p → ℝ}
    (hT : MemLp T 2 (Measure.pi fun i => gaussianReal ((X *ᵥ β) i) σ2.toNNReal)) (β' : p → ℝ) :
    Integrable T (Measure.pi fun i => gaussianReal ((X *ᵥ β') i) σ2.toNNReal) := by
  rw [← gaussianLinearFamily_law hσ] at hT ⊢
  exact ParametricFamily.integrable_law_of_memLp_ratio (Set.mem_univ β) (Set.mem_univ β')
    (gaussianLinearFamily_density_pos hσ β) (integral_ratio_sq_gaussianLinearFamily hσ β β').1 hT

/-- **Uniqueness of the estimator attaining the bound**: under `P_β = ⊗ᵢ N((X β)ᵢ, σ²)` with
`σ² > 0` and `X` of full column rank, if `T` is unbiased for `cᵀ β` at every parameter, square
integrable under `P_β`, and `Var_β(T) = σ² cᵀ (Xᵀ X)⁻¹ c`, then `T = cᵀ β̂` `P_β`-almost surely.
Proof: `U = (T + cᵀ β̂) / 2` is unbiased, so the bound gives `Cov_β(T, cᵀ β̂) ≥ σ² cᵀ (Xᵀ X)⁻¹ c`,
hence `Var_β(T - cᵀ β̂) ≤ 0`, and `T - cᵀ β̂` is almost surely its mean `0`. -/
theorem ae_eq_of_variance_eq [DecidableEq n] (hX : Function.Injective X.mulVec) (hσ : 0 < σ2)
    {c : p → ℝ} {T : (n → ℝ) → ℝ}
    (hunb : ∀ β', ∫ y, T y ∂Measure.pi (fun i => gaussianReal ((X *ᵥ β') i) σ2.toNNReal) =
      c ⬝ᵥ β') (β : p → ℝ)
    (hT : MemLp T 2 (Measure.pi fun i => gaussianReal ((X *ᵥ β) i) σ2.toNNReal))
    (hvar : Var[T; Measure.pi fun i => gaussianReal ((X *ᵥ β) i) σ2.toNNReal] =
      σ2 * (c ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ c))) :
    T =ᵐ[Measure.pi fun i => gaussianReal ((X *ᵥ β) i) σ2.toNNReal]
      fun y => c ⬝ᵥ glsEstimate X 1 y := by
  set P := Measure.pi fun i => gaussianReal ((X *ᵥ β) i) σ2.toNNReal
  set B := σ2 * (c ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ c))
  set T₀ : (n → ℝ) → ℝ := fun y => c ⬝ᵥ glsEstimate X 1 y
  have h0 := variance_dotProduct_glsEstimate_pi_gaussian hX hσ c
  obtain ⟨hT0, -, hV0⟩ := h0 β
  have hU : MemLp (fun y => 2⁻¹ * (T y + T₀ y)) 2 P := (hT.add hT0).const_mul _
  have hUunb : ∀ β', ∫ y, 2⁻¹ * (T y + T₀ y)
      ∂Measure.pi (fun i => gaussianReal ((X *ᵥ β') i) σ2.toNNReal) = c ⬝ᵥ β' := by
    intro β'
    rw [integral_const_mul, integral_add (integrable_pi_gaussian_of_memLp hσ hT β')
      (((h0 β').1).integrable one_le_two), hunb β', (h0 β').2.1]
    ring
  have hbound := le_variance_of_integral_eq_dotProduct hX hσ hUunb β hU
  rw [variance_const_mul, variance_fun_add hT hT0, hvar, hV0] at hbound
  have hsub := variance_fun_sub hT hT0
  rw [hvar, hV0] at hsub
  have hz : Var[fun y => T y - T₀ y; P] = 0 :=
    le_antisymm (by rw [hsub]; nlinarith) (variance_nonneg _ _)
  have hmean : ∫ y, (T y - T₀ y) ∂P = 0 := by
    rw [integral_sub (hT.integrable one_le_two) (hT0.integrable one_le_two), hunb β,
      (h0 β).2.1, sub_self]
  filter_upwards [ae_eq_integral_of_variance_eq_zero (hT.sub hT0) hz] with y hy
  simp only [Pi.sub_apply] at hy
  change T y - T₀ y = ∫ y, (T y - T₀ y) ∂P at hy
  rw [hmean] at hy
  linarith

end Bound

/-! ### A general covariance, by whitening -/

section Whitening

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
  {X : Matrix n p ℝ} {σ2 : ℝ}

/-- **A Gaussian vector is a linear image of independent coordinates**: for `L` invertible and
`σ² > 0`, `N(μ, σ² L Lᵀ)` is the law of `L z` under `z ~ ⊗ᵢ N((L⁻¹ μ)ᵢ, σ²)`. -/
theorem multivariateGaussian_eq_map_pi (hσ : 0 < σ2) {L : Matrix n n ℝ} (hL : IsUnit L.det)
    (μ : n → ℝ) :
    multivariateGaussian (WithLp.toLp 2 μ) (σ2 • (L * Lᵀ)) =
      (Measure.pi fun i => gaussianReal ((L⁻¹ *ᵥ μ) i) σ2.toNNReal).map
        fun z => WithLp.toLp 2 (L *ᵥ z) := by
  set Q := Measure.pi fun i => gaussianReal ((L⁻¹ *ᵥ μ) i) σ2.toNNReal
  have hind : iIndepFun (fun i (z : n → ℝ) => z i) Q :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hY : ∀ i, HasLaw (fun z : n → ℝ => z i)
      (gaussianReal ((L⁻¹ *ᵥ μ) i) ((fun _ => σ2) i).toNNReal) Q := fun i =>
    (measurePreserving_eval (fun i => gaussianReal ((L⁻¹ *ᵥ μ) i) σ2.toNNReal) i).hasLaw
  have hlaw := hasLaw_toLp_of_iIndepFun (s := fun _ => σ2) (fun _ => hσ) hind hY
  rw [← smul_one_eq_diagonal] at hlaw
  have h2 := HasLaw.matrixCLM_multivariateGaussian (PosDef.one.smul hσ).posSemidef hlaw L
  have hm : matrixCLM L (WithLp.toLp 2 (L⁻¹ *ᵥ μ)) = WithLp.toLp 2 μ := by
    rw [matrixCLM_apply, WithLp.ofLp_toLp, mulVec_mulVec, mul_nonsing_inv _ hL, one_mulVec]
  have hc : L * (σ2 • (1 : Matrix n n ℝ)) * Lᵀ = σ2 • (L * Lᵀ) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [hm, hc] at h2
  exact h2.map_eq.symm

/-- The map `z ↦ L z` into `EuclideanSpace ℝ n` is a measurable embedding for `L` invertible. -/
theorem measurableEmbedding_toLp_mulVec {L : Matrix n n ℝ} (hL : IsUnit L.det) :
    MeasurableEmbedding fun z : n → ℝ => WithLp.toLp 2 (L *ᵥ z) := by
  have hm : Measurable fun z : n → ℝ => WithLp.toLp 2 (L *ᵥ z) :=
    (matrixCLM L).continuous.measurable.comp (by fun_prop)
  have hinv : Function.LeftInverse (fun y : EuclideanSpace ℝ n => L⁻¹ *ᵥ WithLp.ofLp y)
      fun z : n → ℝ => WithLp.toLp 2 (L *ᵥ z) := fun z => by
    simp only [mulVec_mulVec, nonsing_inv_mul _ hL, one_mulVec]
  have hrange : Set.range (fun z : n → ℝ => WithLp.toLp 2 (L *ᵥ z)) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ⟨L⁻¹ *ᵥ WithLp.ofLp y, ?_⟩
    simp only [mulVec_mulVec, mul_nonsing_inv _ hL, one_mulVec, WithLp.toLp_ofLp]
  refine MeasurableEmbedding.of_measurable_inverse hm (by rw [hrange]; exact MeasurableSet.univ)
    ?_ hinv
  refine Measurable.of_eval fun i => ?_
  simp only [mulVec, dotProduct]
  fun_prop

/-- **The variance bound for a general covariance**: let `y ~ N(X β, σ² V)` with `V` positive
definite, `σ² > 0` and `X` of full column rank, and let `T` be unbiased for `cᵀ β` at every `β`
and square integrable at `β`. Then `σ² cᵀ (Xᵀ V⁻¹ X)⁻¹ c ≤ Var_β(T)`. Proof: with `V = L Lᵀ`,
`T(L z)` is an unbiased statistic of `z ~ ⊗ᵢ N(((L⁻¹ X) β)ᵢ, σ²)`, and
`(L⁻¹ X)ᵀ (L⁻¹ X) = Xᵀ V⁻¹ X`. -/
theorem le_variance_of_multivariateGaussian {V : Matrix n n ℝ} (hV : V.PosDef)
    (hX : Function.Injective X.mulVec) (hσ : 0 < σ2) {c : p → ℝ}
    {T : EuclideanSpace ℝ n → ℝ}
    (hunb : ∀ β', ∫ y, T y ∂multivariateGaussian (WithLp.toLp 2 (X *ᵥ β')) (σ2 • V) = c ⬝ᵥ β')
    (β : p → ℝ) (hT : MemLp T 2 (multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (σ2 • V))) :
    σ2 * (c ⬝ᵥ ((Xᵀ * V⁻¹ * X)⁻¹ *ᵥ c)) ≤
      Var[T; multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (σ2 • V)] := by
  obtain ⟨L, hL, rfl⟩ := exists_mul_transpose_eq_of_posDef hV
  set g : (n → ℝ) → EuclideanSpace ℝ n := fun z => WithLp.toLp 2 (L *ᵥ z)
  have hg := measurableEmbedding_toLp_mulVec hL
  have hlaw : ∀ β' : p → ℝ, multivariateGaussian (WithLp.toLp 2 (X *ᵥ β')) (σ2 • (L * Lᵀ)) =
      (Measure.pi fun i => gaussianReal (((L⁻¹ * X) *ᵥ β') i) σ2.toNNReal).map g := fun β' => by
    rw [multivariateGaussian_eq_map_pi hσ hL, mulVec_mulVec]
  have hunb' : ∀ β', ∫ z, T (g z)
      ∂Measure.pi (fun i => gaussianReal (((L⁻¹ * X) *ᵥ β') i) σ2.toNNReal) = c ⬝ᵥ β' :=
    fun β' => by rw [← hg.integral_map, ← hlaw, hunb]
  rw [hlaw] at hT ⊢
  have hT' := (memLp_map_measure_iff hT.aestronglyMeasurable hg.measurable.aemeasurable).1 hT
  rw [variance_map hT.aestronglyMeasurable.aemeasurable hg.measurable.aemeasurable,
    gram_mul_transpose]
  exact le_variance_of_integral_eq_dotProduct (injective_inv_mul hL hX) hσ hunb' β hT'

/-- **The generalized least squares estimate attains the bound**: under `y ~ N(X β, σ² V)` with
`V` positive definite, `σ² > 0` and `X` of full column rank, `cᵀ β̂` with
`β̂ = (Xᵀ V⁻¹ X)⁻¹ Xᵀ V⁻¹ y` is unbiased for `cᵀ β` and has variance `σ² cᵀ (Xᵀ V⁻¹ X)⁻¹ c`. -/
theorem variance_dotProduct_glsEstimate_multivariateGaussian {V : Matrix n n ℝ} (hV : V.PosDef)
    (hX : Function.Injective X.mulVec) (hσ : 0 < σ2) (c β : p → ℝ) :
    ∫ y, c ⬝ᵥ glsEstimate X V (WithLp.ofLp y)
        ∂multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (σ2 • V) = c ⬝ᵥ β ∧
      Var[fun y => c ⬝ᵥ glsEstimate X V (WithLp.ofLp y);
        multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (σ2 • V)] =
        σ2 * (c ⬝ᵥ ((Xᵀ * V⁻¹ * X)⁻¹ *ᵥ c)) := by
  obtain ⟨L, hL, rfl⟩ := exists_mul_transpose_eq_of_posDef hV
  set g : (n → ℝ) → EuclideanSpace ℝ n := fun z => WithLp.toLp 2 (L *ᵥ z)
  have hg := measurableEmbedding_toLp_mulVec hL
  have hlaw : multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (σ2 • (L * Lᵀ)) =
      (Measure.pi fun i => gaussianReal (((L⁻¹ * X) *ᵥ β) i) σ2.toNNReal).map g := by
    rw [multivariateGaussian_eq_map_pi hσ hL, mulVec_mulVec]
  have hcomp : (fun z => c ⬝ᵥ glsEstimate X (L * Lᵀ) (WithLp.ofLp (g z))) =
      fun z => c ⬝ᵥ glsEstimate (L⁻¹ * X) 1 z := by
    funext z
    simp only [g, glsEstimate_mul_transpose, mulVec_mulVec,
      nonsing_inv_mul _ hL, one_mulVec]
  obtain ⟨hm, hmean, hvar⟩ :=
    variance_dotProduct_glsEstimate_pi_gaussian (injective_inv_mul hL hX) hσ c β
  have hmeas : Measurable fun y : EuclideanSpace ℝ n =>
      c ⬝ᵥ glsEstimate X (L * Lᵀ) (WithLp.ofLp y) := by
    simp only [glsEstimate, dotProduct, mulVec]
    fun_prop
  rw [hlaw, hg.integral_map, variance_map hmeas.aemeasurable hg.measurable.aemeasurable,
    gram_mul_transpose]
  refine ⟨?_, ?_⟩
  · change ∫ z, c ⬝ᵥ glsEstimate X (L * Lᵀ) (WithLp.ofLp (g z)) ∂_ = _
    rw [hcomp, hmean]
  · change Var[(fun z => c ⬝ᵥ glsEstimate X (L * Lᵀ) (WithLp.ofLp (g z))); _] = _
    rw [hcomp, hvar]

end Whitening

end NetworkMetaAnalysis

end CausalInference
