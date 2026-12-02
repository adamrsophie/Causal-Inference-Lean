/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.LinearModelVariance
public import CausalInference.MetaAnalysis.CochranQLaw
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# The Gaussian linear model: exact laws

The data vector `Y` has the multivariate Gaussian law `N(X β, σ² V)` with a known positive
definite weight `V`, an unknown scale `σ² > 0` and a design `X` of full column rank. For the
generalized least squares estimate `β̂ = (Xᵀ V⁻¹ X)⁻¹ Xᵀ V⁻¹ Y` (`glsEstimate`):

* `β̂ ~ N(β, σ² (Xᵀ V⁻¹ X)⁻¹)` (`hasLaw_glsEstimate`);
* `β̂` is independent of the residual vector `Y - X β̂`, hence of the weighted residual sum of
  squares (`indepFun_glsEstimate_residual`);
* `RSS_V / σ² ~ χ²_{n-p}` (`hasLaw_residualSS_div`).

The model with independent coordinates `Yᵢ ~ N(μᵢ, sᵢ)` is the case `V` diagonal
(`hasLaw_toLp_of_iIndepFun`).

The laws are computed by **whitening**: if `V = L Lᵀ` with `L` invertible
(`exists_mul_transpose_eq_of_posDef`), then the fit with weight `V` is the ordinary least squares
fit of `L⁻¹ Y` on `L⁻¹ X` (`glsEstimate_mul_transpose`, `residualSS_mul_transpose`), and
`L⁻¹ Y = L⁻¹ X β + σ Z` with `Z ~ N(0, I)` (`HasLaw.map_stdGaussian_of_mul_transpose`).

## Main results

* `exists_mul_transpose_eq_of_posDef`, `glsMatrix_mul_transpose`, `residualSS_mul_transpose`.
* `multivariateGaussian_mul_transpose`, `HasLaw.map_stdGaussian_of_mul_transpose`,
  `hasLaw_toLp_of_iIndepFun`.
* `hasLaw_glsEstimate`, `indepFun_glsEstimate_residual`, `hasLaw_residualSS_div`.

## References

* W. G. Cochran, The distribution of quadratic forms in a normal system, with applications to
  the analysis of covariance, *Mathematical Proceedings of the Cambridge Philosophical Society*
  30 (1934), 178 to 191.
* G. A. F. Seber and A. J. Lee, *Linear Regression Analysis*, second edition, Wiley (2003).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory MetaAnalysis
open scoped RealInnerProductSpace MatrixOrder

/-! ### Whitening -/

section Whitening

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

/-- **A positive definite matrix factors** as `V = L Lᵀ` with `L` invertible (take the positive
square root). -/
theorem exists_mul_transpose_eq_of_posDef {V : Matrix n n ℝ} (hV : V.PosDef) :
    ∃ L : Matrix n n ℝ, IsUnit L.det ∧ L * Lᵀ = V := by
  have hnn : 0 ≤ V := nonneg_iff_posSemidef.2 hV.posSemidef
  set S := CFC.sqrt V
  have hSS : S * S = V := CFC.sqrt_mul_sqrt_self V hnn
  have hST : Sᵀ = S := by
    have h : IsSelfAdjoint S := (CFC.sqrt_nonneg V).isSelfAdjoint
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact h
  refine ⟨S, ?_, by rw [hST, hSS]⟩
  have hd := (isUnit_iff_isUnit_det _).1 hV.isUnit
  rw [← hSS, det_mul] at hd
  exact isUnit_of_mul_isUnit_left hd

variable (X : Matrix n p ℝ) (L : Matrix n n ℝ)

/-- `(L Lᵀ)⁻¹ = (L⁻¹)ᵀ L⁻¹`. -/
theorem inv_mul_transpose_self : (L * Lᵀ)⁻¹ = (L⁻¹)ᵀ * L⁻¹ := by
  rw [Matrix.mul_inv_rev, transpose_nonsing_inv]

/-- **Whitening the estimate matrix**: `G(X, L Lᵀ) = G(L⁻¹ X, I) L⁻¹`. -/
theorem glsMatrix_mul_transpose : glsMatrix X (L * Lᵀ) = glsMatrix (L⁻¹ * X) 1 * L⁻¹ := by
  rw [glsMatrix, glsMatrix_one, inv_mul_transpose_self, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- **Whitening the estimate**: the fit with weight `L Lᵀ` is the ordinary least squares fit of
`L⁻¹ y` on `L⁻¹ X`. -/
theorem glsEstimate_mul_transpose (y : n → ℝ) :
    glsEstimate X (L * Lᵀ) y = glsEstimate (L⁻¹ * X) 1 (L⁻¹ *ᵥ y) := by
  rw [glsEstimate, glsEstimate, glsMatrix_mul_transpose, mulVec_mulVec]

omit [DecidableEq p] in
/-- **Whitening the objective**: `(y - X b)ᵀ (L Lᵀ)⁻¹ (y - X b) = ‖L⁻¹ y - L⁻¹ X b‖²`. -/
theorem glsObjective_mul_transpose (y : n → ℝ) (b : p → ℝ) :
    glsObjective X (L * Lᵀ) y b = glsObjective (L⁻¹ * X) 1 (L⁻¹ *ᵥ y) b := by
  rw [glsObjective, glsObjective_one, inv_mul_transpose_self, ← mulVec_mulVec,
    ← mulVec_dotProduct_eq, ← mulVec_mulVec, mulVec_sub]

/-- **Whitening the residual sum of squares**. -/
theorem residualSS_mul_transpose (y : n → ℝ) :
    residualSS X (L * Lᵀ) y = residualSS (L⁻¹ * X) 1 (L⁻¹ *ᵥ y) := by
  rw [residualSS, residualSS, glsEstimate_mul_transpose, glsObjective_mul_transpose]

variable {X L}

omit [DecidableEq p] in
/-- The whitened design keeps full column rank. -/
theorem injective_inv_mul (hL : IsUnit L.det) (hX : Function.Injective X.mulVec) :
    Function.Injective (L⁻¹ * X).mulVec := by
  intro a b h
  apply hX
  have h' := congrArg (L *ᵥ ·) h
  simpa only [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hL, Matrix.one_mul] using h'

/-- `RSS(X β + w) = RSS(w)` for the ordinary least squares fit. -/
theorem residualSS_one_add (hX : Function.Injective X.mulVec) (β : p → ℝ)
    (w : n → ℝ) : residualSS X 1 (X *ᵥ β + w) = residualSS X 1 w := by
  rw [(residualSS_one_eq hX _).1, (residualSS_one_eq hX w).1, residualMaker_mulVec_add hX]

/-- `RSS(c w) = c² RSS(w)` for the ordinary least squares fit. -/
theorem residualSS_one_smul (hX : Function.Injective X.mulVec) (c : ℝ) (w : n → ℝ) :
    residualSS X 1 (c • w) = c ^ 2 * residualSS X 1 w := by
  rw [(residualSS_one_eq hX _).1, (residualSS_one_eq hX w).1, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

end Whitening

/-! ### Gaussian vectors as images of a standard Gaussian vector -/

section Law

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **`N(μ, A Aᵀ)` is the law of `μ + A Z`** for a standard Gaussian vector `Z`. -/
theorem multivariateGaussian_mul_transpose (μ : EuclideanSpace ℝ n) (A : Matrix n n ℝ) :
    multivariateGaussian μ (A * Aᵀ) =
      (stdGaussian (EuclideanSpace ℝ n)).map (fun z => μ + matrixCLM A z) := by
  have h := multivariateGaussian_map_matrixCLM PosSemidef.one (0 : EuclideanSpace ℝ n) A
  rw [map_zero, multivariateGaussian_zero_one, Matrix.mul_one] at h
  have htr : multivariateGaussian μ (A * Aᵀ) =
      (multivariateGaussian 0 (A * Aᵀ)).map (fun x => μ + x) := by
    simp only [multivariateGaussian]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    simp
  rw [htr, ← h, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The law of a statistic of a Gaussian vector**: if `Y ~ N(μ, σ² L Lᵀ)`, then `T(Y)` has the
law of `T(μ + σ L Z)` for a standard Gaussian vector `Z`. -/
theorem _root_.ProbabilityTheory.HasLaw.map_stdGaussian_of_mul_transpose
    {Y : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n} {σ2 : ℝ} (hσ : 0 ≤ σ2) {L : Matrix n n ℝ}
    (hY : HasLaw Y (multivariateGaussian μ (σ2 • (L * Lᵀ))) P) {E : Type*} [MeasurableSpace E]
    {T : EuclideanSpace ℝ n → E} (hT : Measurable T) :
    HasLaw (fun ω => T (Y ω))
      ((stdGaussian (EuclideanSpace ℝ n)).map fun z => T (μ + matrixCLM (√σ2 • L) z)) P := by
  have e : σ2 • (L * Lᵀ) = (√σ2 • L) * (√σ2 • L)ᵀ := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hσ]
  rw [e, multivariateGaussian_mul_transpose] at hY
  have h := (hasLaw_map hT.aemeasurable).fun_comp hY
  rwa [Measure.map_map hT (by fun_prop)] at h

/-- The whitened data: `L⁻¹ (X β + σ L z) = L⁻¹ X β + σ z`. -/
theorem inv_mulVec_whiten {p : Type*} [Fintype p] {L : Matrix n n ℝ} (hL : IsUnit L.det)
    (X : Matrix n p ℝ) (β : p → ℝ) (s : ℝ) (z : EuclideanSpace ℝ n) :
    L⁻¹ *ᵥ WithLp.ofLp (WithLp.toLp 2 (X *ᵥ β) + matrixCLM (s • L) z) =
      (L⁻¹ * X) *ᵥ β + s • WithLp.ofLp z := by
  rw [WithLp.ofLp_add, WithLp.ofLp_toLp, matrixCLM_apply, WithLp.ofLp_toLp, mulVec_add,
    mulVec_mulVec, smul_mulVec, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hL,
    one_mulVec]

/-- **Independent Gaussian coordinates form a Gaussian vector with diagonal covariance**: if the
`Yᵢ` are independent with `Yᵢ ~ N(μᵢ, sᵢ)`, `sᵢ > 0`, then `Y ~ N(μ, diag s)`. -/
theorem hasLaw_toLp_of_iIndepFun {Y : n → Ω → ℝ} {μ s : n → ℝ} (hs : ∀ i, 0 < s i)
    (hind : iIndepFun Y P) (hY : ∀ i, HasLaw (Y i) (gaussianReal (μ i) (s i).toNNReal) P) :
    HasLaw (fun ω => WithLp.toLp 2 fun i => Y i ω)
      (multivariateGaussian (WithLp.toLp 2 μ) (diagonal s)) P := by
  set D : Matrix n n ℝ := diagonal fun i => √(s i)
  have hD : D * Dᵀ = diagonal s := by
    rw [diagonal_transpose, diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hs i).le
  have hpi := hind.hasLaw_pi hY
  set ν := Measure.pi fun i => gaussianReal (μ i) (s i).toNNReal
  have hstd := pi_gaussianReal_map_standardize (μ := μ) hs
  have hlaw : multivariateGaussian (WithLp.toLp 2 μ) (diagonal s) = ν.map (WithLp.toLp 2) := by
    rw [← hD, multivariateGaussian_mul_transpose, ← hstd,
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    ext i
    simp only [Function.comp_apply, standardize, PiLp.add_apply, matrixCLM_apply_apply, D,
      mulVec_diagonal]
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.2 (hs i)).ne']
    ring
  rw [hlaw]
  exact (hasLaw_map (by fun_prop)).fun_comp hpi

end Law

/-! ### The exact laws -/

section Exact

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ n}
  {X : Matrix n p ℝ} {V : Matrix n n ℝ} {β : p → ℝ} {σ2 : ℝ}

/-- `G V = (Xᵀ V⁻¹ X)⁻¹ Xᵀ` for an invertible weight. -/
theorem glsMatrix_mul_weight (hV : V.PosDef) (X : Matrix n p ℝ) :
    glsMatrix X V * V = (Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ := by
  rw [glsMatrix, Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hV.isUnit),
    Matrix.mul_one]

/-- **The law of the estimate**: if `Y ~ N(X β, σ² V)` with `V` positive definite and `X` of full
column rank, then `β̂ ~ N(β, σ² (Xᵀ V⁻¹ X)⁻¹)`. -/
theorem hasLaw_glsEstimate (hV : V.PosDef) (hX : Function.Injective X.mulVec) (hσ : 0 ≤ σ2)
    (hY : HasLaw Y (multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (σ2 • V)) P) :
    HasLaw (fun ω => WithLp.toLp 2 (glsEstimate X V (WithLp.ofLp (Y ω))))
      (multivariateGaussian (WithLp.toLp 2 β) (σ2 • (Xᵀ * V⁻¹ * X)⁻¹)) P := by
  have h := HasLaw.matrixCLM_multivariateGaussian (hV.posSemidef.smul hσ) hY (glsMatrix X V)
  have hm : matrixCLM (glsMatrix X V) (WithLp.toLp 2 (X *ᵥ β)) = WithLp.toLp 2 β := by
    rw [matrixCLM_apply, WithLp.ofLp_toLp, mulVec_mulVec, glsMatrix_mul_self hV hX, one_mulVec]
  have hc : glsMatrix X V * (σ2 • V) * (glsMatrix X V)ᵀ = σ2 • (Xᵀ * V⁻¹ * X)⁻¹ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, glsMatrix_mul_mul_transpose hV hX]
  rw [hm, hc] at h
  exact h

/-- **The estimate is independent of the residual vector**, and so of the weighted residual sum
of squares: under `Y ~ N(X β, σ² V)`, the pair `(β̂, Y - X β̂) = (G Y, (I - X G) Y)` is jointly
Gaussian with cross covariance `G (σ² V) (I - X G)ᵀ = 0`. -/
theorem indepFun_glsEstimate_residual (hV : V.PosDef) (hX : Function.Injective X.mulVec)
    (hσ : 0 ≤ σ2) (hY : HasLaw Y (multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (σ2 • V)) P) :
    IndepFun (fun ω => glsEstimate X V (WithLp.ofLp (Y ω)))
        (fun ω => WithLp.ofLp (Y ω) - X *ᵥ glsEstimate X V (WithLp.ofLp (Y ω))) P ∧
      IndepFun (fun ω => glsEstimate X V (WithLp.ofLp (Y ω)))
        (fun ω => residualSS X V (WithLp.ofLp (Y ω))) P := by
  set G := glsMatrix X V
  set B : Matrix n n ℝ := 1 - X * G
  set C := (Xᵀ * V⁻¹ * X)⁻¹
  have hS : (σ2 • V).PosSemidef := hV.posSemidef.smul hσ
  set Lc : EuclideanSpace ℝ n →L[ℝ] (p → ℝ) × (n → ℝ) := LinearMap.toContinuousLinearMap
    ((G.mulVecLin.prod B.mulVecLin).comp (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap)
  have hG : HasGaussianLaw (fun ω => ((fun j => (G *ᵥ WithLp.ofLp (Y ω)) j),
      fun k => (B *ᵥ WithLp.ofLp (Y ω)) k)) P := hY.hasGaussianLaw.map_fun Lc
  have hGB : G * (σ2 • V) * Bᵀ = 0 := by
    have hGV : G * V = C * Xᵀ := glsMatrix_mul_weight hV X
    have hGVG : G * V * Gᵀ = C := glsMatrix_mul_mul_transpose hV hX
    rw [Matrix.mul_smul, Matrix.smul_mul, transpose_sub, transpose_one, transpose_mul,
      Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hGVG, hGV, sub_self, smul_zero]
  have hcov : ∀ j k, cov[fun ω => (G *ᵥ WithLp.ofLp (Y ω)) j,
      fun ω => (B *ᵥ WithLp.ofLp (Y ω)) k; P] = 0 := by
    intro j k
    have e : cov[fun ω => (G *ᵥ WithLp.ofLp (Y ω)) j, fun ω => (B *ᵥ WithLp.ofLp (Y ω)) k; P] =
        cov[fun x : EuclideanSpace ℝ n => ⟪WithLp.toLp 2 fun i => G j i, x⟫,
          fun x => ⟪WithLp.toLp 2 fun i => B k i, x⟫; P.map Y] := by
      rw [covariance_map (by fun_prop) (by fun_prop) hY.aemeasurable]
      congr 1 <;> funext ω <;> simp [mulVec, dotProduct, PiLp.inner_apply, mul_comm]
    rw [e, hY.map_eq, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS]
    have h0 : (G * (σ2 • V) * Bᵀ) j k = 0 := by rw [hGB]; rfl
    rw [← h0, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    simp only [dotProduct, mulVec, Matrix.mul_apply, transpose_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hi := hG.indepFun_of_covariance_eval hcov
  have e2 : (fun ω => WithLp.ofLp (Y ω) - X *ᵥ glsEstimate X V (WithLp.ofLp (Y ω))) =
      fun ω k => (B *ᵥ WithLp.ofLp (Y ω)) k := by
    funext ω
    rw [residual_mulVec]
  have e3 : (fun ω => residualSS X V (WithLp.ofLp (Y ω))) =
      (fun r : n → ℝ => r ⬝ᵥ (V⁻¹ *ᵥ r)) ∘ fun ω k => (B *ᵥ WithLp.ofLp (Y ω)) k := by
    funext ω
    simp only [Function.comp_apply]
    rw [residual_mulVec]
    rfl
  refine ⟨by rw [e2]; exact hi, ?_⟩
  rw [e3]
  exact hi.comp measurable_id (by fun_prop)

/-- **The chi-square law of the weighted residual sum of squares** (Cochran 1934): if
`Y ~ N(X β, σ² V)` with `V` positive definite, `σ² > 0`, `X` of full column rank and
`n = p + m`, then `RSS_V / σ² ~ χ²ₘ`. Proof: whitening gives `RSS_V / σ² = Zᵀ M Z` with `M` the
residual maker of the whitened design, symmetric idempotent of rank `n - p`. -/
theorem hasLaw_residualSS_div {m : ℕ} (hcard : Fintype.card n = Fintype.card p + m)
    (hV : V.PosDef) (hX : Function.Injective X.mulVec) (hσ : 0 < σ2)
    (hY : HasLaw Y (multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (σ2 • V)) P) :
    HasLaw (fun ω => residualSS X V (WithLp.ofLp (Y ω)) / σ2) (chiSquared m) P := by
  obtain ⟨L, hL, rfl⟩ := exists_mul_transpose_eq_of_posDef hV
  set Xt := L⁻¹ * X
  have hXt : Function.Injective Xt.mulVec := injective_inv_mul hL hX
  have hT : Measurable fun y : EuclideanSpace ℝ n =>
      residualSS X (L * Lᵀ) (WithLp.ofLp y) / σ2 := by
    simp only [residualSS_eq_dotProduct]
    fun_prop
  have h := hY.map_stdGaussian_of_mul_transpose hσ.le hT
  have hfun : (fun z : EuclideanSpace ℝ n =>
      residualSS X (L * Lᵀ) (WithLp.ofLp (WithLp.toLp 2 (X *ᵥ β) + matrixCLM (√σ2 • L) z)) / σ2) =
      quadForm (residualMaker Xt) := by
    funext z
    rw [residualSS_mul_transpose, inv_mulVec_whiten hL, residualSS_one_add hXt,
      residualSS_one_smul hXt, Real.sq_sqrt hσ.le, mul_div_cancel_left₀ _ hσ.ne',
      (residualSS_one_eq hXt _).2, quadForm]
  have hrank : (residualMaker Xt).rank = m := by
    rw [(rank_residualMaker hXt).2, hcard]
    omega
  rw [hfun, ← multivariateGaussian_zero_one, multivariateGaussian_map_quadForm_of_idempotent
    (transpose_residualMaker Xt) (residualMaker_mul_self hXt) hrank] at h
  exact h

end Exact

end NetworkMetaAnalysis

end CausalInference
