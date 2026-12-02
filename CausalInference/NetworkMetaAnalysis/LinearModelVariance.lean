/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.LinearModelProjection

/-!
# The linear model: unbiased estimation of the scale

Let the data have mean `X β` and covariance matrix `σ² V` for a known positive definite `V` and
an unknown scale `σ² > 0` (`IsLinearModel n P Y X (σ2 • V)`), with `X` of full column rank and
`n > p`. The weighted residual sum of squares `RSS_V = (y - X β̂)ᵀ V⁻¹ (y - X β̂)` of the
generalized least squares fit with weight `V` (`residualSS`) has mean `σ² (n - p)`
(`IsLinearModel.integral_residualSS`), so the **residual mean square**
`RSS_V / (n - p)` (`residualMeanSquare`) is unbiased for `σ²`
(`IsLinearModel.integral_residualMeanSquare`). Only first and second moments are used.

Proof: `RSS_V = yᵀ K y` with `K = Rᵀ V⁻¹ R`, `R = I - X G` the residual map
(`residualSS_eq_dotProduct`); for any square integrable vector with mean `μ` and covariance `S`,
`E[yᵀ K y] = tr(K S) + μᵀ K μ` (`integral_dotProduct_mulVec`); here `R X = 0` and
`R V Rᵀ = V - X (Xᵀ V⁻¹ X)⁻¹ Xᵀ`, so `tr(K V) = n - p`.

The estimate does not depend on the scale of the weight: `glsEstimate X (c • V) = glsEstimate X V`
for `c ≠ 0` (`glsEstimate_smul`).

## Main definitions

* `residualMeanSquare`.

## Main results

* `glsEstimate_smul`, `residualSS_eq_dotProduct`, `integral_dotProduct_mulVec`,
  `trace_residual_mul`, `IsLinearModel.integral_residualSS`,
  `IsLinearModel.integral_residualMeanSquare`.

## References

* G. A. F. Seber and A. J. Lee, *Linear Regression Analysis*, second edition, Wiley (2003).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory BiasAnalysis.MeasurementError

section Algebra

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
  {X : Matrix n p ℝ} {V : Matrix n n ℝ}

/-- The **residual mean square** `RSS_V / (n - p)`. -/
noncomputable def residualMeanSquare (X : Matrix n p ℝ) (V : Matrix n n ℝ) (y : n → ℝ) : ℝ :=
  residualSS X V y / ((Fintype.card n : ℝ) - Fintype.card p)

omit [DecidableEq p] in
/-- `(c • A)⁻¹ = c⁻¹ • A⁻¹` for `c ≠ 0`, with no invertibility hypothesis on `A`. -/
theorem inv_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (A : Matrix n n ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · exact Matrix.inv_smul' (k := Units.mk0 c hc) (h := hA)
  · have hcA : ¬IsUnit (c • A).det := by
      rw [det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff, not_and_or, not_not, not_not]
      exact Or.inr (not_not.1 (mt isUnit_iff_ne_zero.2 hA))
    rw [nonsing_inv_apply_not_isUnit _ hA, nonsing_inv_apply_not_isUnit _ hcA, smul_zero]

/-- **The estimate does not see the scale of the weight**: `glsMatrix X (c • V) = glsMatrix X V`
for `c ≠ 0`. -/
theorem glsMatrix_smul {c : ℝ} (hc : c ≠ 0) (X : Matrix n p ℝ) (V : Matrix n n ℝ) :
    glsMatrix X (c • V) = glsMatrix X V := by
  rw [glsMatrix, glsMatrix, inv_smul_of_ne_zero hc]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [inv_smul_of_ne_zero (inv_ne_zero hc)]
  simp only [Matrix.smul_mul, smul_smul, inv_inv, inv_mul_cancel₀ hc,
    one_smul]

/-- `glsEstimate X (c • V) = glsEstimate X V` for `c ≠ 0`. -/
theorem glsEstimate_smul {c : ℝ} (hc : c ≠ 0) (X : Matrix n p ℝ) (V : Matrix n n ℝ)
    (y : n → ℝ) : glsEstimate X (c • V) y = glsEstimate X V y := by
  rw [glsEstimate, glsEstimate, glsMatrix_smul hc]

/-- The **residual map** `R = I - X G`: `R y = y - X β̂`. -/
theorem residual_mulVec (X : Matrix n p ℝ) (V : Matrix n n ℝ) (y : n → ℝ) :
    (1 - X * glsMatrix X V) *ᵥ y = y - X *ᵥ glsEstimate X V y := by
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, glsEstimate]

/-- **The weighted residual sum of squares as a quadratic form**: `RSS_V = yᵀ (Rᵀ V⁻¹ R) y`. -/
theorem residualSS_eq_dotProduct (X : Matrix n p ℝ) (V : Matrix n n ℝ) (y : n → ℝ) :
    residualSS X V y = y ⬝ᵥ (((1 - X * glsMatrix X V)ᵀ * V⁻¹ * (1 - X * glsMatrix X V)) *ᵥ y) := by
  rw [residualSS, glsObjective, ← residual_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    mulVec_dotProduct_eq]

/-- `R X = 0` for a design of full column rank and `V` positive definite. -/
theorem residual_mul_design (hV : V.PosDef) (hX : Function.Injective X.mulVec) :
    (1 - X * glsMatrix X V) * X = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, glsMatrix_mul_self hV hX, Matrix.mul_one,
    sub_self]

/-- **The trace of the residual quadratic form**: `tr(Rᵀ V⁻¹ R V) = n - p`. Proof:
`R V Rᵀ = V - X (Xᵀ V⁻¹ X)⁻¹ Xᵀ` and `tr(V⁻¹ X (Xᵀ V⁻¹ X)⁻¹ Xᵀ) = tr(I_p)`. -/
theorem trace_residual_mul (hV : V.PosDef) (hX : Function.Injective X.mulVec) :
    ((1 - X * glsMatrix X V)ᵀ * V⁻¹ * (1 - X * glsMatrix X V) * V).trace =
      (Fintype.card n : ℝ) - Fintype.card p := by
  set G := glsMatrix X V
  set C := (Xᵀ * V⁻¹ * X)⁻¹
  have hVG : V * Gᵀ = X * C := mul_transpose_glsMatrix hV
  have hGV : G * V = C * Xᵀ := by
    have h := congrArg Matrix.transpose hVG
    rwa [transpose_mul, transpose_transpose, transpose_eq_of_posDef hV, transpose_mul,
      transpose_nonsing_inv, transpose_gram_inv hV] at h
  have hGVG : G * V * Gᵀ = C := glsMatrix_mul_mul_transpose hV hX
  have hRVR : (1 - X * G) * V * (1 - X * G)ᵀ = V - X * C * Xᵀ := by
    have h1 : X * (G * V) = X * (C * Xᵀ) := by rw [hGV]
    have h2 : V * (Gᵀ * Xᵀ) = X * (C * Xᵀ) := by
      rw [← Matrix.mul_assoc, hVG, Matrix.mul_assoc]
    have h3 : X * (G * (V * (Gᵀ * Xᵀ))) = X * (C * Xᵀ) := by
      rw [show G * (V * (Gᵀ * Xᵀ)) = G * V * Gᵀ * Xᵀ by simp only [Matrix.mul_assoc], hGVG]
    rw [transpose_sub, transpose_one, transpose_mul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [h3, h1, h2]
    abel
  have hdet : IsUnit (Xᵀ * V⁻¹ * X).det :=
    (isUnit_iff_isUnit_det _).1 (isUnit_gram_inv hV hX)
  have hVdet : IsUnit V.det := (isUnit_iff_isUnit_det _).1 hV.isUnit
  calc ((1 - X * G)ᵀ * V⁻¹ * (1 - X * G) * V).trace
      = ((1 - X * G)ᵀ * (V⁻¹ * (1 - X * G) * V)).trace := by simp only [Matrix.mul_assoc]
    _ = (V⁻¹ * (1 - X * G) * V * (1 - X * G)ᵀ).trace := Matrix.trace_mul_comm _ _
    _ = (V⁻¹ * ((1 - X * G) * V * (1 - X * G)ᵀ)).trace := by simp only [Matrix.mul_assoc]
    _ = (Fintype.card n : ℝ) - ((V⁻¹ * X * C) * Xᵀ).trace := by
        rw [hRVR, Matrix.mul_sub, nonsing_inv_mul _ hVdet, trace_sub, trace_one]
        simp only [Matrix.mul_assoc]
    _ = (Fintype.card n : ℝ) - Fintype.card p := by
        rw [Matrix.trace_mul_comm, show Xᵀ * (V⁻¹ * X * C) = (Xᵀ * V⁻¹ * X) * C by
          simp only [Matrix.mul_assoc], mul_nonsing_inv _ hdet, trace_one]

end Algebra

/-! ### The mean of a quadratic form -/

section Quadratic

variable {n : Type*} [Fintype n] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {Y : n → Ω → ℝ}

/-- **The mean of a quadratic form**: for square integrable coordinates with means `m` and
covariance matrix `S`, `E[yᵀ K y] = tr(K S) + mᵀ K m`. -/
theorem integral_dotProduct_mulVec (hY : ∀ i, MemLp (Y i) 2 μ) (K : Matrix n n ℝ) :
    ∫ ω, (fun i => Y i ω) ⬝ᵥ (K *ᵥ fun i => Y i ω) ∂μ =
      (K * covMatrix μ Y).trace +
        (fun i => ∫ ω, Y i ω ∂μ) ⬝ᵥ (K *ᵥ fun i => ∫ ω, Y i ω ∂μ) := by
  have hprod : ∀ i k, ∫ ω, Y i ω * Y k ω ∂μ =
      cov[Y i, Y k; μ] + (∫ ω, Y i ω ∂μ) * ∫ ω, Y k ω ∂μ := fun i k => by
    rw [covariance_eq_sub (hY i) (hY k)]
    simp only [Pi.mul_apply]
    ring
  have hquad : ∀ ω, (fun i => Y i ω) ⬝ᵥ (K *ᵥ fun i => Y i ω) =
      ∑ i, ∑ k, K i k * (Y i ω * Y k ω) := fun ω => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hint : ∀ i k, Integrable (fun ω => K i k * (Y i ω * Y k ω)) μ := fun i k =>
    ((hY i).integrable_mul (hY k)).const_mul _
  simp only [hquad]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint i k]
  simp only [integral_finsetSum _ fun k _ => hint _ k, integral_const_mul, hprod, mul_add,
    Finset.sum_add_distrib]
  congr 1
  · simp only [trace, diag, Matrix.mul_apply, covMatrix, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [covariance_comm]
  · simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

end Quadratic

/-! ### Unbiasedness of the residual mean square -/

section Model

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
  {Ω : Type*} [MeasurableSpace Ω] {P : (p → ℝ) → Measure Ω} {Y : n → Ω → ℝ}
  {X : Matrix n p ℝ} {V : Matrix n n ℝ} {σ2 : ℝ}

/-- **The mean of the weighted residual sum of squares**: if the data have mean `X β` and
covariance `σ² V` with `V` positive definite and `X` of full column rank, then
`E[RSS_V] = σ² (n - p)`. Only second moments are assumed. -/
theorem IsLinearModel.integral_residualSS (h : IsLinearModel n P Y X (σ2 • V)) (hV : V.PosDef)
    (hX : Function.Injective X.mulVec) (β : p → ℝ) :
    ∫ ω, residualSS X V (fun i => Y i ω) ∂P β =
      σ2 * ((Fintype.card n : ℝ) - Fintype.card p) := by
  have := h.isProbabilityMeasure β
  set K := (1 - X * glsMatrix X V)ᵀ * V⁻¹ * (1 - X * glsMatrix X V)
  simp only [residualSS_eq_dotProduct]
  rw [integral_dotProduct_mulVec (h.memLp β) K, h.covMatrix_eq,
    show (fun i => ∫ ω, Y i ω ∂P β) = X *ᵥ β from funext (h.integral_eq β)]
  have hK : K *ᵥ (X *ᵥ β) = 0 := by
    simp only [K, mulVec_mulVec, Matrix.mul_assoc, residual_mul_design hV hX, Matrix.mul_zero,
      zero_mulVec]
  rw [hK, dotProduct_zero, add_zero, Matrix.mul_smul, trace_smul, trace_residual_mul hV hX,
    smul_eq_mul]

/-- **The residual mean square is unbiased for the scale**: under the hypotheses of
`IsLinearModel.integral_residualSS` and `n > p`, `E[RSS_V / (n - p)] = σ²`. -/
theorem IsLinearModel.integral_residualMeanSquare (h : IsLinearModel n P Y X (σ2 • V))
    (hV : V.PosDef) (hX : Function.Injective X.mulVec)
    (hnp : Fintype.card p < Fintype.card n) (β : p → ℝ) :
    ∫ ω, residualMeanSquare X V (fun i => Y i ω) ∂P β = σ2 := by
  have hnp' : (0 : ℝ) < (Fintype.card n : ℝ) - Fintype.card p := by
    have : (Fintype.card p : ℝ) < Fintype.card n := by exact_mod_cast hnp
    linarith
  simp only [residualMeanSquare]
  rw [integral_div, h.integral_residualSS hV hX, mul_div_cancel_right₀ _ hnp'.ne']

end Model

end NetworkMetaAnalysis

end CausalInference
