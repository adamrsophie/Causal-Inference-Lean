/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.PredictiveCriterionGaussian
public import CausalInference.NetworkMetaAnalysis.LinearModelProjection
public import CausalInference.Estimation.GaussianLinearImage

/-!
# Predictive criteria in the normal linear model with a flat prior

The data are `yᵢ ~ N(xᵢᵀ β, s)` independent, `s > 0` known, with a design `X` of full column
rank `k`. Under a flat prior the posterior of `β` is `N(β̂, s (Xᵀ X)⁻¹)` (`flatPosterior`), with
`β̂` the least squares estimate; as in `InformationCriterion`, this Gaussian law is the posterior
taken as given. A data point is the pair `(xᵢ, yᵢ)` (`linearData`) and the pointwise density is
`φ(yᵢ; xᵢᵀ β, s)` (`linearDensity`). With the **leverages** `hᵢ = (X (Xᵀ X)⁻¹ Xᵀ)ᵢᵢ`
(`leverage`, `0 ≤ hᵢ ≤ 1`, `∑ hᵢ = k`) and the residuals `eᵢ = yᵢ - ŷᵢ`:

* the posterior law of `xᵢᵀ β` is `N(ŷᵢ, s hᵢ)` (`map_flatPosterior`);
* `p_DIC = k` exactly (`pDic_flatPosterior`, and `effectiveParameters_flatPosterior` for the
  deviance information criterion of `InformationCriterion`);
* `lppd = ∑ᵢ (-log(2π s (1 + hᵢ))/2 - eᵢ²/(2 s (1 + hᵢ)))` (`lppd_flatPosterior`);
* `p_WAIC1 = ∑ᵢ (hᵢ - log(1 + hᵢ) + hᵢ eᵢ²/(s (1 + hᵢ)))` (`pWaic1_flatPosterior`);
* `p_WAIC2 = ∑ᵢ (hᵢ²/2 + hᵢ eᵢ²/s)` (`pWaic2_flatPosterior`).

**Expectations over the data.** If the data have mean `X β` and covariance `s I` (second moments
only, `IsLinearModel`), then `E eᵢ² = s (1 - hᵢ)` and `E (ŷᵢ - xᵢᵀ β)² = s hᵢ`
(`integral_residual_sq`, `integral_fitted_sub_sq`), and:

* `E p_WAIC2 = k - ∑ hᵢ²/2` and `E p_WAIC1 = ∑ᵢ (hᵢ - log(1 + hᵢ) + hᵢ (1 - hᵢ)/(1 + hᵢ))`
  (`integral_pWaic2_flatPosterior`, `integral_pWaic1_flatPosterior`); both lie within
  `2 k maxᵢ hᵢ` below `k` (`pWaic_expectation_bounds`), so they tend to `k` along designs whose
  largest leverage tends to `0` (`tendsto_integral_pWaic_flatPosterior`);
* for new data `ỹᵢ ~ N(xᵢᵀ β, s)`, `E elppd = ∑ᵢ (-log(2π s (1 + hᵢ))/2 - 1/2)`
  (`integral_elppd_flatPosterior`), and the bias of the within sample density is
  `E lppd - E elppd = ∑ᵢ hᵢ/(1 + hᵢ)` (`integral_lppd_sub_elppd_flatPosterior`), which is
  strictly below `k` whenever some leverage is positive and at least `k (1 - maxᵢ hᵢ)`;
* for the plug-in density at `β̂` the bias is exactly `k`:
  `E log p(y | β̂) - E ∑ᵢ E log p(ỹᵢ | β̂) = k` (`integral_logLik_sub_elpdPlugIn`). This is the
  correction of AIC; for the Bayesian `lppd` the exact correction is `∑ hᵢ/(1 + hᵢ)`.

## Main definitions

* `leverage`, `flatPosterior`, `linearDensity`, `linearData`, `newDataLaw`.

## References

* A. Gelman, J. Hwang and A. Vehtari, *Understanding predictive information criteria for
  Bayesian models*, Statistics and Computing 24 (2014), 997 to 1016.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory BiasAnalysis.MeasurementError Filter Topology

/-! ### Leverages -/

section Leverage

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
  {X : Matrix n p ℝ}

/-- The **leverage** `hᵢ = Hᵢᵢ` of observation `i`, the diagonal of the hat matrix. -/
noncomputable def leverage (X : Matrix n p ℝ) (i : n) : ℝ := hatMatrix X i i

/-- `hᵢ = xᵢᵀ (Xᵀ X)⁻¹ xᵢ`. -/
theorem leverage_eq_dotProduct (X : Matrix n p ℝ) (i : n) :
    leverage X i = X i ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ X i) := by
  simp only [leverage, hatMatrix, glsMatrix_one, Matrix.mul_apply, transpose_apply, dotProduct,
    mulVec, Finset.mul_sum]

/-- **The leverages sum to the number of coefficients**: `∑ hᵢ = tr H = k`. -/
theorem sum_leverage (hX : Function.Injective X.mulVec) :
    ∑ i, leverage X i = Fintype.card p := by
  rw [← trace_hatMatrix hX]
  rfl

/-- `hᵢ = ∑ⱼ Hᵢⱼ²`, since the hat matrix is symmetric and idempotent. -/
theorem leverage_eq_sum_sq (hX : Function.Injective X.mulVec) (i : n) :
    leverage X i = ∑ j, hatMatrix X i j ^ 2 := by
  have h := congrFun (congrFun (hatMatrix_mul_self hX) i) i
  rw [Matrix.mul_apply] at h
  rw [leverage, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : hatMatrix X j i = hatMatrix X i j := by
    rw [← transpose_apply (hatMatrix X), transpose_hatMatrix]
  rw [hs, sq]

/-- **`0 ≤ hᵢ ≤ 1`**. -/
theorem leverage_mem_Icc (hX : Function.Injective X.mulVec) (i : n) :
    leverage X i ∈ Set.Icc 0 1 := by
  have h := leverage_eq_sum_sq hX i
  have h0 : 0 ≤ leverage X i := h ▸ Finset.sum_nonneg fun j _ => sq_nonneg _
  have hge : leverage X i ^ 2 ≤ leverage X i := by
    have h1 : hatMatrix X i i ^ 2 ≤ ∑ j, hatMatrix X i j ^ 2 :=
      Finset.single_le_sum (f := fun j => hatMatrix X i j ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← h] at h1
    exact h1
  refine ⟨h0, ?_⟩
  nlinarith

end Leverage

/-! ### The flat prior posterior and its pointwise laws -/

section Posterior

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
  {X : Matrix n p ℝ}

/-- **The image of a normal vector under a linear functional**: for `S` positive semidefinite,
the image of `N(b, S)` under `β ↦ tᵀ β` is `N(tᵀ b, tᵀ S t)`. -/
theorem map_dotProduct_multivariateGaussian {S : Matrix p p ℝ} (hS : S.PosSemidef)
    (b t : p → ℝ) :
    (multivariateGaussian (WithLp.toLp 2 b) S).map (fun β => t ⬝ᵥ WithLp.ofLp β) =
      gaussianReal (t ⬝ᵥ b) (t ⬝ᵥ S *ᵥ t).toNNReal := by
  have hfun : (fun β : EuclideanSpace ℝ p => t ⬝ᵥ WithLp.ofLp β) =
      ⇑(innerSL ℝ (WithLp.toLp 2 t : EuclideanSpace ℝ p)) := by
    funext β
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [hfun, IsGaussian.map_eq_gaussianReal]
  congr 1
  · rw [(innerSL ℝ _).integral_comp_id_comm IsGaussian.integrable_id]
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  · congr 1
    have hL : ⇑(innerSL ℝ (WithLp.toLp 2 t : EuclideanSpace ℝ p)) =
        fun u => inner ℝ (WithLp.toLp 2 t : EuclideanSpace ℝ p) u := by
      funext u
      simp
    rw [hL, ← covarianceBilin_self IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS]

/-- The **flat prior posterior** `N(β̂, s (Xᵀ X)⁻¹)` of the normal linear model with known
variance `s`. -/
noncomputable def flatPosterior (X : Matrix n p ℝ) (s : ℝ) (y : n → ℝ) :
    Measure (EuclideanSpace ℝ p) :=
  multivariateGaussian (WithLp.toLp 2 (glsEstimate X 1 y)) (s • (Xᵀ * X)⁻¹)

instance (X : Matrix n p ℝ) (s : ℝ) (y : n → ℝ) : IsProbabilityMeasure (flatPosterior X s y) := by
  unfold flatPosterior
  infer_instance

/-- The **pointwise density of the linear model**: a data point `z = (x, t)` has density
`φ(t; xᵀ β, s)`. -/
noncomputable def linearDensity (s : ℝ) : EuclideanSpace ℝ p → (p → ℝ) × ℝ → ℝ :=
  normalDensity (fun β z => z.1 ⬝ᵥ WithLp.ofLp β) (fun z => z.2) s

/-- The **data points** `(xᵢ, yᵢ)` of the linear model. -/
def linearData (X : Matrix n p ℝ) (y : n → ℝ) : n → (p → ℝ) × ℝ := fun i => (X i, y i)

omit [DecidableEq n] in
theorem posSemidef_flatCov (hX : Function.Injective X.mulVec) {s : ℝ} (hs : 0 ≤ s) :
    (s • (Xᵀ * X)⁻¹).PosSemidef := by
  classical
  have h := posDef_inv_gram_inv (V := (1 : Matrix n n ℝ)) PosDef.one hX
  simp only [inv_one, Matrix.mul_one] at h
  exact h.posSemidef.smul hs

omit [DecidableEq p] in
theorem measurable_dotProduct_ofLp (t : p → ℝ) :
    Measurable fun β : EuclideanSpace ℝ p => t ⬝ᵥ WithLp.ofLp β := by
  have : (fun β : EuclideanSpace ℝ p => t ⬝ᵥ WithLp.ofLp β) =
      ⇑(innerSL ℝ (WithLp.toLp 2 t : EuclideanSpace ℝ p)) := by
    funext β
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [this]
  exact (innerSL ℝ _).continuous.measurable

/-- **The posterior law of a linear predictor**: under the flat prior posterior, `xᵢᵀ β` has
law `N(ŷᵢ, s hᵢ)`. -/
theorem map_flatPosterior (hX : Function.Injective X.mulVec) {s : ℝ} (hs : 0 ≤ s) (y : n → ℝ)
    (i : n) :
    (flatPosterior X s y).map (fun β => X i ⬝ᵥ WithLp.ofLp β) =
      gaussianReal ((X *ᵥ glsEstimate X 1 y) i) (s * leverage X i).toNNReal := by
  rw [flatPosterior, map_dotProduct_multivariateGaussian (posSemidef_flatCov hX hs),
    leverage_eq_dotProduct, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rfl

/-! ### Closed forms given the data -/

variable (hX : Function.Injective X.mulVec) {s : ℝ} (hs : 0 < s) (y : n → ℝ)
include hX hs

theorem lawHyp_flatPosterior :
    ∀ i, (flatPosterior X s y).map (fun β => (linearData X y i).1 ⬝ᵥ WithLp.ofLp β) =
      gaussianReal ((X *ᵥ glsEstimate X 1 y) i) (s * leverage X i).toNNReal :=
  fun i => map_flatPosterior hX hs.le y i

omit [Fintype n] [DecidableEq n] [DecidableEq p] hX hs in
theorem measurable_linearData (y : n → ℝ) :
    ∀ i, Measurable fun β : EuclideanSpace ℝ p => (linearData X y i).1 ⬝ᵥ WithLp.ofLp β :=
  fun _ => measurable_dotProduct_ofLp _

theorem leverage_nonneg_mul (i : n) : 0 ≤ s * leverage X i :=
  mul_nonneg hs.le (leverage_mem_Icc hX i).1

/-- **`lppd` in the normal linear model with a flat prior**:
`lppd = ∑ᵢ (-log(2π s (1 + hᵢ))/2 - eᵢ²/(2 s (1 + hᵢ)))`. -/
theorem lppd_flatPosterior :
    lppd (flatPosterior X s y) (linearDensity s) (linearData X y) =
      ∑ i, (-Real.log (2 * Real.pi * (s * (1 + leverage X i))) / 2 -
        (y i - (X *ᵥ glsEstimate X 1 y) i) ^ 2 / (2 * (s * (1 + leverage X i)))) := by
  rw [linearDensity, lppd_normalDensity hs (measurable_linearData y)
    (leverage_nonneg_mul hX hs) (lawHyp_flatPosterior hX hs y)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [linearData, mul_add, mul_one]

/-- **`p_WAIC1` in the normal linear model with a flat prior**:
`p_WAIC1 = ∑ᵢ (hᵢ - log(1 + hᵢ) + hᵢ eᵢ²/(s (1 + hᵢ)))`. -/
theorem pWaic1_flatPosterior :
    pWaic1 (flatPosterior X s y) (linearDensity s) (linearData X y) =
      ∑ i, (leverage X i - Real.log (1 + leverage X i) +
        leverage X i * (y i - (X *ᵥ glsEstimate X 1 y) i) ^ 2 / (s * (1 + leverage X i))) := by
  rw [linearDensity, pWaic1_normalDensity hs (measurable_linearData y)
    (leverage_nonneg_mul hX hs) (lawHyp_flatPosterior hX hs y)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [linearData]
  field_simp

/-- **`p_WAIC2` in the normal linear model with a flat prior**:
`p_WAIC2 = ∑ᵢ (hᵢ²/2 + hᵢ eᵢ²/s)`. -/
theorem pWaic2_flatPosterior :
    pWaic2 (flatPosterior X s y) (linearDensity s) (linearData X y) =
      ∑ i, (leverage X i ^ 2 / 2 +
        leverage X i * (y i - (X *ᵥ glsEstimate X 1 y) i) ^ 2 / s) := by
  rw [linearDensity, pWaic2_normalDensity hs (measurable_linearData y)
    (leverage_nonneg_mul hX hs) (lawHyp_flatPosterior hX hs y)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [linearData]
  field_simp

/-- **`p_DIC = k` in the normal linear model with a flat prior**, at the posterior mean `β̂`. -/
theorem pDic_flatPosterior :
    pDic (flatPosterior X s y) (linearDensity s) (linearData X y)
      (WithLp.toLp 2 (glsEstimate X 1 y)) = Fintype.card p := by
  rw [linearDensity, pDic_normalDensity hs (measurable_linearData y)
    (leverage_nonneg_mul hX hs) (lawHyp_flatPosterior hX hs y) fun i => rfl,
    ← sum_leverage hX]
  exact Finset.sum_congr rfl fun i _ => by field_simp

omit hX hs in
/-- The posterior mean of `flatPosterior` is the least squares estimate. -/
theorem posteriorMean_flatPosterior :
    posteriorMean (flatPosterior X s y) = WithLp.toLp 2 (glsEstimate X 1 y) := by
  ext i
  simp only [posteriorMean, PiLp.toLp_apply, flatPosterior]
  have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : p => ℝ) i).integral_comp_comm
    (IsGaussian.integrable_id (μ := multivariateGaussian (WithLp.toLp 2 (glsEstimate X 1 y))
      (s • (Xᵀ * X)⁻¹)))
  simp only [PiLp.proj_apply, id] at h
  rw [h]
  simp

/-- **The deviance information criterion of `InformationCriterion` for the linear model**: with
the deviance `D(β) = -2 log p(y | β)`, `p_D = k` under the flat prior posterior. -/
theorem effectiveParameters_flatPosterior :
    effectiveParameters (flatPosterior X s y)
      (fun β => -2 * logLik (linearDensity s) (linearData X y) β) = Fintype.card p := by
  rw [effectiveParameters_eq_pDic, posteriorMean_flatPosterior, pDic_flatPosterior hX hs]

end Posterior


/-! ### Expectations over the data -/

section Expectation

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
  {X : Matrix n p ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : (p → ℝ) → Measure Ω}
  {Yr : n → Ω → ℝ} {s : ℝ}

omit [DecidableEq p] in
/-- **The second moment of a coordinate of a linear image** in a linear model with covariance
`s I`: `E ((A y)ₖ - c)² = s (A Aᵀ)ₖₖ + ((A X β)ₖ - c)²`. -/
theorem IsLinearModel.integral_mulVec_sub_sq (h : IsLinearModel n P Yr X (s • 1)) {m : Type*}
    (A : Matrix m n ℝ) (β : p → ℝ) (k : m) (c : ℝ) :
    ∫ ω, ((A *ᵥ fun i => Yr i ω) k - c) ^ 2 ∂P β =
      s * (A * Aᵀ) k k + (((A * X) *ᵥ β) k - c) ^ 2 := by
  have := h.isProbabilityMeasure β
  set Z : Ω → ℝ := fun ω => (A *ᵥ fun i => Yr i ω) k
  have hZ : MemLp Z 2 (P β) := memLp_matrix_mulVec (h.memLp β) A k
  have hmean : ∫ ω, Z ω ∂P β = ((A * X) *ᵥ β) k := h.integral_mulVec A β k
  have hvar : Var[Z; P β] = s * (A * Aᵀ) k k := by
    have hc := congrFun (congrFun (h.covMatrix_mulVec A β) k) k
    simp only [covMatrix, Matrix.of_apply] at hc
    rw [← covariance_self hZ.aemeasurable]
    simp only [Z]
    rw [hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  have hZc : MemLp (fun ω => Z ω - c) 2 (P β) := hZ.sub (memLp_const c)
  have hv := variance_eq_sub hZc
  rw [variance_sub_const hZ.aestronglyMeasurable, hvar] at hv
  have hint : ∫ ω, (Z ω - c) ∂P β = ((A * X) *ᵥ β) k - c := by
    rw [integral_sub (hZ.integrable one_le_two) (integrable_const c), hmean]
    simp
  rw [hint] at hv
  simp only [Pi.pow_apply] at hv
  change ∫ ω, (Z ω - c) ^ 2 ∂P β = _
  linarith

variable (h : IsLinearModel n P Yr X (s • 1)) (hX : Function.Injective X.mulVec)
include h hX

/-- **The mean squared residual**: `E eᵢ² = s (1 - hᵢ)`. -/
theorem integral_residual_sq (β : p → ℝ) (k : n) :
    ∫ ω, (Yr k ω - (X *ᵥ glsEstimate X 1 fun i => Yr i ω) k) ^ 2 ∂P β =
      s * (1 - leverage X k) := by
  have e := h.integral_mulVec_sub_sq (residualMaker X) β k 0
  simp only [sub_zero, residualMaker_mulVec, Pi.sub_apply, residualMaker_mul_design hX,
    zero_mulVec, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at e
  rw [e, transpose_residualMaker, residualMaker_mul_self hX, residualMaker, leverage]
  simp

/-- **The mean squared error of a fitted value**: `E (ŷᵢ - xᵢᵀ β)² = s hᵢ`. -/
theorem integral_fitted_sub_sq (β : p → ℝ) (k : n) :
    ∫ ω, ((X *ᵥ glsEstimate X 1 fun i => Yr i ω) k - (X *ᵥ β) k) ^ 2 ∂P β =
      s * leverage X k := by
  have e := h.integral_mulVec_sub_sq (hatMatrix X) β k ((X *ᵥ β) k)
  simp only [hatMatrix_mulVec, hatMatrix_mul_design hX, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at e
  rw [e, transpose_hatMatrix, hatMatrix_mul_self hX, leverage]

omit hX in
theorem integrable_residual_sq (β : p → ℝ) (k : n) :
    Integrable (fun ω => (Yr k ω - (X *ᵥ glsEstimate X 1 fun i => Yr i ω) k) ^ 2) (P β) := by
  have := h.isProbabilityMeasure β
  refine (memLp_matrix_mulVec (h.memLp β) (residualMaker X) k).integrable_sq.congr
    (ae_of_all _ fun ω => ?_)
  simp only [residualMaker_mulVec, Pi.sub_apply]

omit hX in
theorem integrable_fitted_sub_sq (β : p → ℝ) (k : n) :
    Integrable (fun ω => ((X *ᵥ glsEstimate X 1 fun i => Yr i ω) k - (X *ᵥ β) k) ^ 2)
      (P β) := by
  have := h.isProbabilityMeasure β
  refine ((memLp_matrix_mulVec (h.memLp β) (hatMatrix X) k).sub
    (memLp_const ((X *ᵥ β) k))).integrable_sq.congr (ae_of_all _ fun ω => ?_)
  simp only [hatMatrix_mulVec, Pi.sub_apply]

omit [DecidableEq n] h hX in
/-- The integral of `∑ᵢ (aᵢ + bᵢ Qᵢ)` for integrable `Qᵢ` under a probability measure. -/
theorem integral_sum_const_add_mul {μ : Measure Ω} [IsProbabilityMeasure μ] (a b : n → ℝ)
    {Q : n → Ω → ℝ} (hQ : ∀ i, Integrable (Q i) μ) :
    ∫ ω, ∑ i, (a i + b i * Q i ω) ∂μ = ∑ i, (a i + b i * ∫ ω, Q i ω ∂μ) := by
  have hi : ∀ i, Integrable (fun ω => a i + b i * Q i ω) μ :=
    fun i => (integrable_const _).add ((hQ i).const_mul _)
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add (integrable_const _) ((hQ i).const_mul _), integral_const_mul]
  simp

/-- **The expected `p_WAIC2`**: `E p_WAIC2 = k - ∑ hᵢ²/2`. -/
theorem integral_pWaic2_flatPosterior (hs : 0 < s) (β : p → ℝ) :
    ∫ ω, pWaic2 (flatPosterior X s fun i => Yr i ω) (linearDensity s)
        (linearData X fun i => Yr i ω) ∂P β =
      Fintype.card p - ∑ i, leverage X i ^ 2 / 2 := by
  have := h.isProbabilityMeasure β
  simp_rw [pWaic2_flatPosterior hX hs]
  have e : ∀ ω, ∑ i, (leverage X i ^ 2 / 2 +
      leverage X i * (Yr i ω - (X *ᵥ glsEstimate X 1 fun j => Yr j ω) i) ^ 2 / s) =
      ∑ i, (leverage X i ^ 2 / 2 + (leverage X i / s) *
        (Yr i ω - (X *ᵥ glsEstimate X 1 fun j => Yr j ω) i) ^ 2) :=
    fun ω => Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  rw [integral_sum_const_add_mul _ _ (integrable_residual_sq h β), ← sum_leverage hX,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_residual_sq h hX]
  field_simp
  ring

/-- **The expected `p_WAIC1`**: `E p_WAIC1 = ∑ᵢ (hᵢ - log(1 + hᵢ) + hᵢ (1 - hᵢ)/(1 + hᵢ))`. -/
theorem integral_pWaic1_flatPosterior (hs : 0 < s) (β : p → ℝ) :
    ∫ ω, pWaic1 (flatPosterior X s fun i => Yr i ω) (linearDensity s)
        (linearData X fun i => Yr i ω) ∂P β =
      ∑ i, (leverage X i - Real.log (1 + leverage X i) +
        leverage X i * (1 - leverage X i) / (1 + leverage X i)) := by
  have := h.isProbabilityMeasure β
  simp_rw [pWaic1_flatPosterior hX hs]
  have e : ∀ ω, ∑ i, (leverage X i - Real.log (1 + leverage X i) +
      leverage X i * (Yr i ω - (X *ᵥ glsEstimate X 1 fun j => Yr j ω) i) ^ 2 /
        (s * (1 + leverage X i))) =
      ∑ i, ((leverage X i - Real.log (1 + leverage X i)) +
        (leverage X i / (s * (1 + leverage X i))) *
          (Yr i ω - (X *ᵥ glsEstimate X 1 fun j => Yr j ω) i) ^ 2) :=
    fun ω => Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  rw [integral_sum_const_add_mul _ _ (integrable_residual_sq h β)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : 0 < 1 + leverage X i := by linarith [(leverage_mem_Icc hX i).1]
  rw [integral_residual_sq h hX]
  field_simp

/-- **The expected `lppd`**: `E lppd = ∑ᵢ (-log(2π s (1 + hᵢ))/2 - (1 - hᵢ)/(2 (1 + hᵢ)))`. -/
theorem integral_lppd_flatPosterior (hs : 0 < s) (β : p → ℝ) :
    ∫ ω, lppd (flatPosterior X s fun i => Yr i ω) (linearDensity s)
        (linearData X fun i => Yr i ω) ∂P β =
      ∑ i, (-Real.log (2 * Real.pi * (s * (1 + leverage X i))) / 2 -
        (1 - leverage X i) / (2 * (1 + leverage X i))) := by
  have := h.isProbabilityMeasure β
  simp_rw [lppd_flatPosterior hX hs]
  have e : ∀ ω, ∑ i, (-Real.log (2 * Real.pi * (s * (1 + leverage X i))) / 2 -
      (Yr i ω - (X *ᵥ glsEstimate X 1 fun j => Yr j ω) i) ^ 2 /
        (2 * (s * (1 + leverage X i)))) =
      ∑ i, (-Real.log (2 * Real.pi * (s * (1 + leverage X i))) / 2 +
        (-1 / (2 * (s * (1 + leverage X i)))) *
          (Yr i ω - (X *ᵥ glsEstimate X 1 fun j => Yr j ω) i) ^ 2) :=
    fun ω => Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  rw [integral_sum_const_add_mul _ _ (integrable_residual_sq h β)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : 0 < 1 + leverage X i := by linarith [(leverage_mem_Icc hX i).1]
  rw [integral_residual_sq h hX]
  field_simp
  ring

omit h hX in
/-- The law of a **new data point** `(xᵢ, ỹᵢ)` with `ỹᵢ ~ N(xᵢᵀ β, s)`. -/
noncomputable def newDataLaw (X : Matrix n p ℝ) (β : p → ℝ) (s : ℝ) :
    n → Measure ((p → ℝ) × ℝ) :=
  fun i => (gaussianReal ((X *ᵥ β) i) s.toNNReal).map fun t => (X i, t)

omit h in
/-- **`elppd` given the data**: for new data `ỹᵢ ~ N(xᵢᵀ β, s)`,
`elppd = ∑ᵢ (-log(2π s (1 + hᵢ))/2 - ((xᵢᵀ β - ŷᵢ)² + s)/(2 s (1 + hᵢ)))`. -/
theorem elppd_flatPosterior (hs : 0 < s) (β : p → ℝ) (y : n → ℝ) :
    elppd (flatPosterior X s y) (linearDensity s) (newDataLaw X β s) =
      ∑ i, (-Real.log (2 * Real.pi * (s * (1 + leverage X i))) / 2 -
        (((X *ᵥ β) i - (X *ᵥ glsEstimate X 1 y) i) ^ 2 + s) /
          (2 * (s * (1 + leverage X i)))) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hl := (leverage_mem_Icc hX i).1
  have hsv : 0 < s * (1 + leverage X i) := by positivity
  have hpd : ∀ t : ℝ, predictiveDensity (flatPosterior X s y) (linearDensity s) (X i, t) =
      gaussianPDFReal ((X *ᵥ glsEstimate X 1 y) i) (s * (1 + leverage X i)).toNNReal t := by
    intro t
    rw [linearDensity, predictiveDensity_normalDensity hs (measurable_dotProduct_ofLp (X i))
      (leverage_nonneg_mul hX hs i) (map_flatPosterior hX hs.le y i)]
    simp only [mul_add, mul_one]
  rw [newDataLaw, (measurableEmbedding_prodMk_left (X i)).integral_map]
  simp_rw [hpd, log_gaussianPDFReal hsv]
  have hq : Integrable (fun t => (t - (X *ᵥ glsEstimate X 1 y) i) ^ 2)
      (gaussianReal ((X *ᵥ β) i) s.toNNReal) := by
    refine ((memLp_sq_sub_gaussianReal ((X *ᵥ β) i) ((X *ᵥ glsEstimate X 1 y) i)
      s.toNNReal).integrable one_le_two).congr (ae_of_all _ fun t => ?_)
    simp only
    ring
  rw [integral_sub (integrable_const _) (hq.div_const _), integral_const, integral_div]
  have h2 : ∫ t, (t - (X *ᵥ glsEstimate X 1 y) i) ^ 2 ∂gaussianReal ((X *ᵥ β) i) s.toNNReal =
      ((X *ᵥ β) i - (X *ᵥ glsEstimate X 1 y) i) ^ 2 + s := by
    have := integral_sq_sub_gaussianReal ((X *ᵥ β) i) ((X *ᵥ glsEstimate X 1 y) i) hs.le
    calc ∫ t, (t - (X *ᵥ glsEstimate X 1 y) i) ^ 2 ∂gaussianReal ((X *ᵥ β) i) s.toNNReal
        = ∫ t, ((X *ᵥ glsEstimate X 1 y) i - t) ^ 2 ∂gaussianReal ((X *ᵥ β) i) s.toNNReal := by
          congr 1; funext t; ring
      _ = _ := by rw [this]; ring
  rw [h2]
  simp

/-- **The expected `elppd`**: for new data `ỹᵢ ~ N(xᵢᵀ β, s)` and the data in a linear model
with covariance `s I`, `E elppd = ∑ᵢ (-log(2π s (1 + hᵢ))/2 - 1/2)`. -/
theorem integral_elppd_flatPosterior (hs : 0 < s) (β : p → ℝ) :
    ∫ ω, elppd (flatPosterior X s fun i => Yr i ω) (linearDensity s) (newDataLaw X β s) ∂P β =
      ∑ i, (-Real.log (2 * Real.pi * (s * (1 + leverage X i))) / 2 - 1 / 2) := by
  have := h.isProbabilityMeasure β
  simp_rw [elppd_flatPosterior hX hs β]
  have e : ∀ ω, ∑ i, (-Real.log (2 * Real.pi * (s * (1 + leverage X i))) / 2 -
      (((X *ᵥ β) i - (X *ᵥ glsEstimate X 1 fun j => Yr j ω) i) ^ 2 + s) /
        (2 * (s * (1 + leverage X i)))) =
      ∑ i, ((-Real.log (2 * Real.pi * (s * (1 + leverage X i))) / 2 -
          s / (2 * (s * (1 + leverage X i)))) +
        (-1 / (2 * (s * (1 + leverage X i)))) *
          ((X *ᵥ glsEstimate X 1 fun j => Yr j ω) i - (X *ᵥ β) i) ^ 2) :=
    fun ω => Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  rw [integral_sum_const_add_mul _ _ (integrable_fitted_sub_sq h β)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : 0 < 1 + leverage X i := by linarith [(leverage_mem_Icc hX i).1]
  rw [integral_fitted_sub_sq h hX]
  field_simp
  ring

/-- **The bias of the within sample `lppd`**: `E lppd - E elppd = ∑ᵢ hᵢ/(1 + hᵢ)`. -/
theorem integral_lppd_sub_elppd_flatPosterior (hs : 0 < s) (β : p → ℝ) :
    (∫ ω, lppd (flatPosterior X s fun i => Yr i ω) (linearDensity s)
        (linearData X fun i => Yr i ω) ∂P β) -
      ∫ ω, elppd (flatPosterior X s fun i => Yr i ω) (linearDensity s) (newDataLaw X β s) ∂P β =
      ∑ i, leverage X i / (1 + leverage X i) := by
  rw [integral_lppd_flatPosterior h hX hs, integral_elppd_flatPosterior h hX hs,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : 0 < 1 + leverage X i := by linarith [(leverage_mem_Icc hX i).1]
  field_simp
  ring

omit h hX in
/-- The log likelihood at the least squares estimate:
`log p(y | β̂) = ∑ᵢ (-log(2π s)/2 - eᵢ²/(2s))`. -/
theorem logLik_flatPosterior_glsEstimate (hs : 0 < s) (y : n → ℝ) :
    logLik (linearDensity s) (linearData X y) (WithLp.toLp 2 (glsEstimate X 1 y)) =
      ∑ i, (-Real.log (2 * Real.pi * s) / 2 -
        (y i - (X *ᵥ glsEstimate X 1 y) i) ^ 2 / (2 * s)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [linearDensity, normalDensity, linearData]
  rw [log_gaussianPDFReal hs]
  rfl

omit h hX in
/-- The expected log density of new data at the least squares estimate:
`∑ᵢ E log p(ỹᵢ | β̂) = ∑ᵢ (-log(2π s)/2 - ((xᵢᵀ β - ŷᵢ)² + s)/(2s))`. -/
theorem elpdPlugIn_glsEstimate (hs : 0 < s) (β : p → ℝ) (y : n → ℝ) :
    elpdPlugIn (linearDensity s) (WithLp.toLp 2 (glsEstimate X 1 y)) (newDataLaw X β s) =
      ∑ i, (-Real.log (2 * Real.pi * s) / 2 -
        (((X *ᵥ β) i - (X *ᵥ glsEstimate X 1 y) i) ^ 2 + s) / (2 * s)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [newDataLaw, (measurableEmbedding_prodMk_left (X i)).integral_map]
  simp only [linearDensity, normalDensity]
  simp_rw [log_gaussianPDFReal hs]
  have hq : Integrable (fun t => (t - X i ⬝ᵥ WithLp.ofLp (WithLp.toLp 2 (glsEstimate X 1 y))) ^ 2)
      (gaussianReal ((X *ᵥ β) i) s.toNNReal) := by
    refine ((memLp_sq_sub_gaussianReal ((X *ᵥ β) i) ((X *ᵥ glsEstimate X 1 y) i)
      s.toNNReal).integrable one_le_two).congr (ae_of_all _ fun t => ?_)
    simp only
    rw [show X i ⬝ᵥ WithLp.ofLp (WithLp.toLp 2 (glsEstimate X 1 y)) =
      (X *ᵥ glsEstimate X 1 y) i from rfl]
    ring
  rw [integral_sub (integrable_const _) (hq.div_const _), integral_const, integral_div]
  have h2 : ∫ t, (t - X i ⬝ᵥ WithLp.ofLp (WithLp.toLp 2 (glsEstimate X 1 y))) ^ 2
      ∂gaussianReal ((X *ᵥ β) i) s.toNNReal =
      ((X *ᵥ β) i - (X *ᵥ glsEstimate X 1 y) i) ^ 2 + s := by
    have := integral_sq_sub_gaussianReal ((X *ᵥ β) i) ((X *ᵥ glsEstimate X 1 y) i) hs.le
    calc ∫ t, (t - X i ⬝ᵥ WithLp.ofLp (WithLp.toLp 2 (glsEstimate X 1 y))) ^ 2
          ∂gaussianReal ((X *ᵥ β) i) s.toNNReal
        = ∫ t, ((X *ᵥ glsEstimate X 1 y) i - t) ^ 2 ∂gaussianReal ((X *ᵥ β) i) s.toNNReal := by
          congr 1; funext t; rw [show X i ⬝ᵥ WithLp.ofLp (WithLp.toLp 2 (glsEstimate X 1 y)) =
            (X *ᵥ glsEstimate X 1 y) i from rfl]; ring
      _ = _ := by rw [this]; ring
  rw [h2]
  simp

/-- **The plug-in bias is exactly `k`**: in a linear model with covariance `s I`,
`E log p(y | β̂) - E ∑ᵢ E log p(ỹᵢ | β̂) = k` for new data `ỹᵢ ~ N(xᵢᵀ β, s)`. This is the
correction of AIC, exact in this model. -/
theorem integral_logLik_sub_elpdPlugIn (hs : 0 < s) (β : p → ℝ) :
    (∫ ω, logLik (linearDensity s) (linearData X fun i => Yr i ω)
        (WithLp.toLp 2 (glsEstimate X 1 fun i => Yr i ω)) ∂P β) -
      ∫ ω, elpdPlugIn (linearDensity s) (WithLp.toLp 2 (glsEstimate X 1 fun i => Yr i ω))
        (newDataLaw X β s) ∂P β = Fintype.card p := by
  have := h.isProbabilityMeasure β
  simp_rw [logLik_flatPosterior_glsEstimate hs, elpdPlugIn_glsEstimate hs β]
  have e1 : ∀ ω, ∑ i, (-Real.log (2 * Real.pi * s) / 2 -
      (Yr i ω - (X *ᵥ glsEstimate X 1 fun j => Yr j ω) i) ^ 2 / (2 * s)) =
      ∑ i, (-Real.log (2 * Real.pi * s) / 2 + (-1 / (2 * s)) *
        (Yr i ω - (X *ᵥ glsEstimate X 1 fun j => Yr j ω) i) ^ 2) :=
    fun ω => Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∀ ω, ∑ i, (-Real.log (2 * Real.pi * s) / 2 -
      (((X *ᵥ β) i - (X *ᵥ glsEstimate X 1 fun j => Yr j ω) i) ^ 2 + s) / (2 * s)) =
      ∑ i, ((-Real.log (2 * Real.pi * s) / 2 - s / (2 * s)) + (-1 / (2 * s)) *
        ((X *ᵥ glsEstimate X 1 fun j => Yr j ω) i - (X *ᵥ β) i) ^ 2) :=
    fun ω => Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e1, e2]
  rw [integral_sum_const_add_mul _ _ (integrable_residual_sq h β),
    integral_sum_const_add_mul _ _ (integrable_fitted_sub_sq h β), ← sum_leverage hX,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_residual_sq h hX, integral_fitted_sub_sq h hX]
  field_simp
  ring

end Expectation

/-! ### Small leverages -/

section Bounds

/-- For `0 ≤ h ≤ 1`: `0 ≤ log(1 + h) - h (1 - h)/(1 + h) ≤ 2 h²`. -/
theorem log_one_add_sub_bounds {h : ℝ} (h0 : 0 ≤ h) :
    0 ≤ Real.log (1 + h) - h * (1 - h) / (1 + h) ∧
      Real.log (1 + h) - h * (1 - h) / (1 + h) ≤ 2 * h ^ 2 := by
  have h1 : 0 < 1 + h := by linarith
  have lo := Real.one_sub_inv_le_log_of_pos h1
  have up := Real.log_le_sub_one_of_pos h1
  have e1 : 1 - (1 + h)⁻¹ = h / (1 + h) := by field_simp; ring
  rw [e1] at lo
  constructor
  · have : h * (1 - h) / (1 + h) ≤ h / (1 + h) :=
      div_le_div_of_nonneg_right (by nlinarith) h1.le
    linarith
  · have : h - h * (1 - h) / (1 + h) ≤ 2 * h ^ 2 := by
      have e : h - h * (1 - h) / (1 + h) = 2 * h ^ 2 / (1 + h) := by field_simp; ring
      rw [e]
      exact div_le_self (by positivity) (by linarith)
    linarith

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
  {X : Matrix n p ℝ}

/-- **The expected effective numbers of parameters are close to `k` when all leverages are
small**: if `hᵢ ≤ δ` for every `i`, then
`0 ≤ k - E p_WAIC2 = ∑ hᵢ²/2 ≤ δ k/2`,
`0 ≤ k - E p_WAIC1 ≤ 2 δ k` and `0 ≤ k - ∑ hᵢ/(1 + hᵢ) ≤ δ k`, with the expectations of
`integral_pWaic2_flatPosterior`, `integral_pWaic1_flatPosterior` and the bias of
`integral_lppd_sub_elppd_flatPosterior`. -/
theorem pWaic_expectation_bounds (hX : Function.Injective X.mulVec) {δ : ℝ}
    (hδ : ∀ i, leverage X i ≤ δ) :
    (0 ≤ ∑ i, leverage X i ^ 2 / 2 ∧ ∑ i, leverage X i ^ 2 / 2 ≤ δ * Fintype.card p / 2) ∧
    (0 ≤ (Fintype.card p : ℝ) - ∑ i, (leverage X i - Real.log (1 + leverage X i) +
        leverage X i * (1 - leverage X i) / (1 + leverage X i)) ∧
      (Fintype.card p : ℝ) - ∑ i, (leverage X i - Real.log (1 + leverage X i) +
        leverage X i * (1 - leverage X i) / (1 + leverage X i)) ≤ 2 * δ * Fintype.card p) ∧
    (0 ≤ (Fintype.card p : ℝ) - ∑ i, leverage X i / (1 + leverage X i) ∧
      (Fintype.card p : ℝ) - ∑ i, leverage X i / (1 + leverage X i) ≤
        δ * Fintype.card p) := by
  have hl := fun i => (leverage_mem_Icc hX i).1
  have hsq : ∑ i, leverage X i ^ 2 ≤ δ * Fintype.card p := by
    rw [← sum_leverage hX, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [hl i, hδ i]
  have hsq0 : 0 ≤ ∑ i, leverage X i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have e1 : (Fintype.card p : ℝ) - ∑ i, (leverage X i - Real.log (1 + leverage X i) +
      leverage X i * (1 - leverage X i) / (1 + leverage X i)) =
      ∑ i, (Real.log (1 + leverage X i) -
        leverage X i * (1 - leverage X i) / (1 + leverage X i)) := by
    rw [← sum_leverage hX, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : (Fintype.card p : ℝ) - ∑ i, leverage X i / (1 + leverage X i) =
      ∑ i, leverage X i ^ 2 / (1 + leverage X i) := by
    rw [← sum_leverage hX, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : 0 < 1 + leverage X i := by linarith [hl i]
    field_simp
    ring
  refine ⟨⟨by positivity, by rw [← Finset.sum_div]; linarith⟩, ?_, ?_⟩
  · rw [e1]
    refine ⟨Finset.sum_nonneg fun i _ => (log_one_add_sub_bounds (hl i)).1, ?_⟩
    calc _ ≤ ∑ i, 2 * leverage X i ^ 2 :=
          Finset.sum_le_sum fun i _ => (log_one_add_sub_bounds (hl i)).2
      _ ≤ 2 * δ * Fintype.card p := by rw [← Finset.mul_sum]; linarith
  · rw [e2]
    refine ⟨Finset.sum_nonneg fun i _ => by have := hl i; positivity, ?_⟩
    calc _ ≤ ∑ i, leverage X i ^ 2 := Finset.sum_le_sum fun i _ => by
          have := hl i
          exact div_le_self (sq_nonneg _) (by linarith)
      _ ≤ δ * Fintype.card p := hsq

/-- **Along designs whose largest leverage tends to `0`**, the expected `p_WAIC2`, the expected
`p_WAIC1` and the exact bias `∑ hᵢ/(1 + hᵢ)` of `lppd` all tend to the number `k` of
coefficients. -/
theorem tendsto_integral_pWaic_flatPosterior {N : ℕ → Type*} [∀ j, Fintype (N j)]
    [∀ j, DecidableEq (N j)] (Xs : (j : ℕ) → Matrix (N j) p ℝ)
    (hXs : ∀ j, Function.Injective (Xs j).mulVec) {δ : ℕ → ℝ}
    (hδ : ∀ j i, leverage (Xs j) i ≤ δ j) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun j => (Fintype.card p : ℝ) - ∑ i, leverage (Xs j) i ^ 2 / 2) atTop
        (𝓝 (Fintype.card p)) ∧
      Tendsto (fun j => ∑ i, (leverage (Xs j) i - Real.log (1 + leverage (Xs j) i) +
        leverage (Xs j) i * (1 - leverage (Xs j) i) / (1 + leverage (Xs j) i))) atTop
          (𝓝 (Fintype.card p)) ∧
      Tendsto (fun j => ∑ i, leverage (Xs j) i / (1 + leverage (Xs j) i)) atTop
        (𝓝 (Fintype.card p)) := by
  have hb := fun j => pWaic_expectation_bounds (hXs j) (hδ j)
  have hk : ∀ c : ℝ, Tendsto (fun j => c * δ j * Fintype.card p) atTop (𝓝 0) := fun c => by
    simpa using ((hδ0.const_mul c).mul_const (Fintype.card p : ℝ))
  have key : ∀ (f : ℕ → ℝ) (c : ℝ), (∀ j, 0 ≤ f j ∧ f j ≤ c * δ j * Fintype.card p) →
      Tendsto (fun j => (Fintype.card p : ℝ) - f j) atTop (𝓝 (Fintype.card p)) := by
    intro f c hf
    have : Tendsto f atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hk c)
        (fun j => (hf j).1) fun j => (hf j).2
    simpa using (tendsto_const_nhds (x := (Fintype.card p : ℝ))).sub this
  refine ⟨key _ (1 / 2) fun j => ⟨(hb j).1.1, by linarith [(hb j).1.2]⟩, ?_, ?_⟩
  · refine (key (fun j => (Fintype.card p : ℝ) - ∑ i, (leverage (Xs j) i -
      Real.log (1 + leverage (Xs j) i) + leverage (Xs j) i * (1 - leverage (Xs j) i) /
        (1 + leverage (Xs j) i))) 2 fun j => (hb j).2.1).congr fun j => by ring
  · exact (key (fun j => (Fintype.card p : ℝ) - ∑ i, leverage (Xs j) i /
      (1 + leverage (Xs j) i)) 1 fun j => ⟨(hb j).2.2.1, by linarith [(hb j).2.2.2]⟩).congr
      fun j => by ring

end Bounds

end NetworkMetaAnalysis

end CausalInference
