/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.GaussMarkov
public import CausalInference.MetaAnalysis.Egger
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Trace

/-!
# The linear model: the hat matrix, the residual maker and the analysis of variance

Ordinary least squares is generalized least squares with the identity weight: its estimate is
`glsEstimate X 1 y = (Xᵀ X)⁻¹ Xᵀ y` (`glsMatrix_one`). For a design `X` of full column rank:

* **The hat matrix** `H = X (Xᵀ X)⁻¹ Xᵀ` (`hatMatrix`) maps the data to the fitted values
  `X β̂`; it is symmetric and idempotent, `H X = X`, and as a map of `ℝⁿ` it is the orthogonal
  projection onto the column space of `X` (`toEuclideanLin_hatMatrix`).
* **The residual maker** `M = I - H` (`residualMaker`) maps the data to the residuals; it is
  symmetric and idempotent, `M X = 0`, `H M = 0`.
* **Traces and ranks.** `tr H = rank H = p` and `tr M = rank M = n - p`. The rank of an
  idempotent matrix is its trace (`rank_eq_trace_of_mul_self`), by Mathlib's trace of a
  projection (`LinearMap.IsProj.trace`).
* **Sums of squares.** The weighted residual sum of squares is the objective at the estimate
  (`residualSS`); for the identity weight it is `yᵀ M y = ‖M y‖²`. With an intercept in the
  column space, `TSS = ESS + RSS` (`totalSS_eq_add`), and the coefficient of determination
  `R² = ESS / TSS` (`rSquared`) equals `1 - RSS / TSS`, lies in `[0, 1]`, equals `1` exactly when
  `y` lies in the column space and `0` exactly when the fitted values are constant.

## Main definitions

* `hatMatrix`, `residualMaker`, `residualSS`, `totalSS`, `explainedSS`, `rSquared`.

## Main results

* `glsMatrix_one`, `hatMatrix_mulVec`, `residualMaker_mulVec`, `transpose_hatMatrix`,
  `hatMatrix_mul_self`, `hatMatrix_mul_design`, `residualMaker_mul_design`,
  `transpose_design_mul_residualMaker`, `hatMatrix_mul_residualMaker`.
* `toEuclideanLin_hatMatrix`: the hat matrix is the orthogonal projection onto the column space.
* `rank_eq_trace_of_mul_self`, `trace_hatMatrix`, `trace_residualMaker`, `rank_hatMatrix`,
  `rank_residualMaker`.
* `residualSS_one_eq`, `totalSS_eq_add`, `rSquared_eq_one_sub`, `rSquared_mem_Icc`,
  `rSquared_eq_one_iff`, `rSquared_eq_zero_iff`.

## References

* G. A. F. Seber and A. J. Lee, *Linear Regression Analysis*, second edition, Wiley (2003).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix

/-! ### Ordinary least squares as generalized least squares with the identity weight -/

section Hat

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
  {X : Matrix n p ℝ}

/-- **Ordinary least squares**: the generalized least squares matrix with the identity weight is
`(Xᵀ X)⁻¹ Xᵀ`. -/
theorem glsMatrix_one (X : Matrix n p ℝ) : glsMatrix X 1 = (Xᵀ * X)⁻¹ * Xᵀ := by
  simp [glsMatrix]

omit [DecidableEq p] in
/-- The least squares objective with the identity weight is `‖y - X β‖²`. -/
theorem glsObjective_one (X : Matrix n p ℝ) (y : n → ℝ) (β : p → ℝ) :
    glsObjective X 1 y β = (y - X *ᵥ β) ⬝ᵥ (y - X *ᵥ β) := by
  simp [glsObjective]

/-- The **hat matrix** `H = X (Xᵀ X)⁻¹ Xᵀ`, which maps the data to the fitted values. -/
noncomputable def hatMatrix (X : Matrix n p ℝ) : Matrix n n ℝ := X * glsMatrix X 1

/-- The **residual maker** `M = I - H`, which maps the data to the residuals. -/
noncomputable def residualMaker (X : Matrix n p ℝ) : Matrix n n ℝ := 1 - hatMatrix X

/-- The **weighted residual sum of squares**: the generalized least squares objective at the
estimate, `(y - X β̂)ᵀ V⁻¹ (y - X β̂)`. -/
noncomputable def residualSS (X : Matrix n p ℝ) (V : Matrix n n ℝ) (y : n → ℝ) : ℝ :=
  glsObjective X V y (glsEstimate X V y)

/-- The fitted values are `H y = X β̂`. -/
theorem hatMatrix_mulVec (X : Matrix n p ℝ) (y : n → ℝ) :
    hatMatrix X *ᵥ y = X *ᵥ glsEstimate X 1 y := by
  rw [hatMatrix, ← mulVec_mulVec, glsEstimate]

/-- The residuals are `M y = y - X β̂`. -/
theorem residualMaker_mulVec (X : Matrix n p ℝ) (y : n → ℝ) :
    residualMaker X *ᵥ y = y - X *ᵥ glsEstimate X 1 y := by
  rw [residualMaker, sub_mulVec, one_mulVec, hatMatrix_mulVec]

variable (hX : Function.Injective X.mulVec)
include hX

/-- `(Xᵀ X)⁻¹ Xᵀ X = 1` for a design of full column rank. -/
theorem glsMatrix_one_mul_self : glsMatrix X 1 * X = 1 :=
  glsMatrix_mul_self PosDef.one hX

/-- **`H X = X`**: the hat matrix fixes the columns of the design. -/
theorem hatMatrix_mul_design : hatMatrix X * X = X := by
  rw [hatMatrix, Matrix.mul_assoc, glsMatrix_one_mul_self hX, Matrix.mul_one]

omit hX in
/-- **The hat matrix is symmetric.** -/
theorem transpose_hatMatrix (X : Matrix n p ℝ) : (hatMatrix X)ᵀ = hatMatrix X := by
  have hG : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  rw [hatMatrix, glsMatrix_one, transpose_mul, transpose_mul, transpose_transpose, hG,
    Matrix.mul_assoc]

/-- `Xᵀ H = Xᵀ`. -/
theorem transpose_design_mul_hatMatrix : Xᵀ * hatMatrix X = Xᵀ := by
  have := congrArg Matrix.transpose (hatMatrix_mul_design hX)
  rwa [transpose_mul, transpose_hatMatrix] at this

/-- **The hat matrix is idempotent**: `H H = H`. -/
theorem hatMatrix_mul_self : hatMatrix X * hatMatrix X = hatMatrix X := by
  rw [hatMatrix, Matrix.mul_assoc, ← Matrix.mul_assoc (glsMatrix X 1), glsMatrix_one_mul_self hX,
    Matrix.one_mul]

omit hX in
/-- **The residual maker is symmetric.** -/
theorem transpose_residualMaker (X : Matrix n p ℝ) : (residualMaker X)ᵀ = residualMaker X := by
  rw [residualMaker, transpose_sub, transpose_one, transpose_hatMatrix]

/-- **`H M = 0`**: fitted values and residuals live in orthogonal subspaces. -/
theorem hatMatrix_mul_residualMaker : hatMatrix X * residualMaker X = 0 := by
  rw [residualMaker, Matrix.mul_sub, Matrix.mul_one, hatMatrix_mul_self hX, sub_self]

/-- `M H = 0`. -/
theorem residualMaker_mul_hatMatrix : residualMaker X * hatMatrix X = 0 := by
  rw [residualMaker, Matrix.sub_mul, Matrix.one_mul, hatMatrix_mul_self hX, sub_self]

/-- **The residual maker is idempotent**: `M M = M`. -/
theorem residualMaker_mul_self : residualMaker X * residualMaker X = residualMaker X := by
  rw [show residualMaker X * residualMaker X = (1 - hatMatrix X) * residualMaker X from rfl,
    Matrix.sub_mul, Matrix.one_mul, hatMatrix_mul_residualMaker hX, sub_zero]

/-- **`M X = 0`**: the residual maker annihilates the columns of the design. -/
theorem residualMaker_mul_design : residualMaker X * X = 0 := by
  rw [residualMaker, Matrix.sub_mul, Matrix.one_mul, hatMatrix_mul_design hX, sub_self]

/-- `Xᵀ M = 0`: the residuals are orthogonal to the columns of the design. -/
theorem transpose_design_mul_residualMaker : Xᵀ * residualMaker X = 0 := by
  rw [residualMaker, Matrix.mul_sub, Matrix.mul_one, transpose_design_mul_hatMatrix hX, sub_self]

/-- `M (X β + w) = M w`. -/
theorem residualMaker_mulVec_add (β : p → ℝ) (w : n → ℝ) :
    residualMaker X *ᵥ (X *ᵥ β + w) = residualMaker X *ᵥ w := by
  rw [mulVec_add, mulVec_mulVec, residualMaker_mul_design hX, zero_mulVec, zero_add]

/-- `β̂(X β + w) = β + (Xᵀ X)⁻¹ Xᵀ w`. -/
theorem glsEstimate_one_add (β : p → ℝ) (w : n → ℝ) :
    glsEstimate X 1 (X *ᵥ β + w) = β + glsMatrix X 1 *ᵥ w := by
  rw [glsEstimate, mulVec_add, mulVec_mulVec, glsMatrix_one_mul_self hX, one_mulVec]

end Hat

/-! ### The hat matrix as an orthogonal projection -/

section Projection

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
  {X : Matrix n p ℝ}

/-- **The hat matrix is the orthogonal projection onto the column space**: as a map of the
Euclidean space `ℝⁿ`, `H` is the orthogonal projection onto the range of `X`. Proof: `H z` lies
in the range of `X` and `z - H z = M z` is orthogonal to every `X v`. -/
theorem toEuclideanLin_hatMatrix (hX : Function.Injective X.mulVec)
    (z : EuclideanSpace ℝ n) :
    Matrix.toEuclideanLin (hatMatrix X) z =
      (LinearMap.range (Matrix.toEuclideanLin X)).starProjection z := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · refine ⟨WithLp.toLp 2 (glsEstimate X 1 (WithLp.ofLp z)), ?_⟩
    change WithLp.toLp 2 (X *ᵥ WithLp.ofLp (WithLp.toLp 2 (glsEstimate X 1 (WithLp.ofLp z)))) =
      WithLp.toLp 2 (hatMatrix X *ᵥ WithLp.ofLp z)
    rw [WithLp.ofLp_toLp, hatMatrix_mulVec]
  · rintro _ ⟨v, rfl⟩
    have hM : WithLp.ofLp z - hatMatrix X *ᵥ WithLp.ofLp z = residualMaker X *ᵥ WithLp.ofLp z := by
      rw [residualMaker, sub_mulVec, one_mulVec]
    change inner ℝ (z - WithLp.toLp 2 (hatMatrix X *ᵥ WithLp.ofLp z))
      (WithLp.toLp 2 (X *ᵥ WithLp.ofLp v)) = 0
    have h0 : (residualMaker X *ᵥ WithLp.ofLp z) ⬝ᵥ (X *ᵥ WithLp.ofLp v) = 0 := by
      rw [dotProduct_comm, mulVec_dotProduct_eq, mulVec_mulVec,
        transpose_design_mul_residualMaker hX, zero_mulVec, dotProduct_zero]
    rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_sub, WithLp.ofLp_toLp,
      WithLp.ofLp_toLp, hM, star_trivial]
    rw [dotProduct_comm]; exact h0

end Projection

/-! ### Traces and ranks -/

section TraceRank

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

omit [DecidableEq n] in
/-- **The rank of an idempotent matrix is its trace**: if `A A = A`, then `rank A = tr A`.
Proof: the map of `A` is the projection onto its range along its kernel, whose trace is the
dimension of the range (`LinearMap.IsProj.trace`). -/
theorem rank_eq_trace_of_mul_self {A : Matrix n n ℝ} (hA : A * A = A) :
    (A.rank : ℝ) = A.trace := by
  classical
  have hidem : IsIdempotentElem (Matrix.toLin' A) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hA]
  rw [← Matrix.trace_toLin'_eq,
    LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range _ hidem), Matrix.rank]
  rfl

variable {X : Matrix n p ℝ} (hX : Function.Injective X.mulVec)
include hX

/-- **`tr H = p`.** Proof: `tr (X (Xᵀ X)⁻¹ Xᵀ) = tr ((Xᵀ X)⁻¹ Xᵀ X) = tr I`. -/
theorem trace_hatMatrix : (hatMatrix X).trace = Fintype.card p := by
  rw [hatMatrix, Matrix.trace_mul_comm, glsMatrix_one_mul_self hX, trace_one]

/-- **`tr M = n - p`.** -/
theorem trace_residualMaker :
    (residualMaker X).trace = (Fintype.card n : ℝ) - Fintype.card p := by
  rw [residualMaker, trace_sub, trace_one, trace_hatMatrix hX]

/-- **`rank H = p`.** -/
theorem rank_hatMatrix : (hatMatrix X).rank = Fintype.card p := by
  have h := rank_eq_trace_of_mul_self (hatMatrix_mul_self hX)
  rw [trace_hatMatrix hX] at h
  exact_mod_cast h

/-- **`rank M = n - p`**, and `p ≤ n` for a design of full column rank. -/
theorem rank_residualMaker :
    Fintype.card p ≤ Fintype.card n ∧
      (residualMaker X).rank = Fintype.card n - Fintype.card p := by
  have hle : Fintype.card p ≤ Fintype.card n := by
    rw [← rank_hatMatrix hX]
    exact Matrix.rank_le_card_height _
  refine ⟨hle, ?_⟩
  have h := rank_eq_trace_of_mul_self (residualMaker_mul_self hX)
  rw [trace_residualMaker hX, ← Nat.cast_sub hle] at h
  exact_mod_cast h

end TraceRank

/-! ### Sums of squares -/

section SumsOfSquares

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
  {X : Matrix n p ℝ}

/-- **The residual sum of squares as a quadratic form**: `RSS = ‖M y‖² = yᵀ M y`. -/
theorem residualSS_one_eq (hX : Function.Injective X.mulVec) (y : n → ℝ) :
    residualSS X 1 y = (residualMaker X *ᵥ y) ⬝ᵥ (residualMaker X *ᵥ y) ∧
      residualSS X 1 y = y ⬝ᵥ (residualMaker X *ᵥ y) := by
  have h1 : residualSS X 1 y = (residualMaker X *ᵥ y) ⬝ᵥ (residualMaker X *ᵥ y) := by
    rw [residualSS, glsObjective_one, residualMaker_mulVec]
  refine ⟨h1, ?_⟩
  rw [h1, dotProduct_mulVec, ← mulVec_transpose, transpose_residualMaker, dotProduct_comm,
    mulVec_mulVec, residualMaker_mul_self hX]

/-- The residual sum of squares is nonnegative. -/
theorem residualSS_one_nonneg (X : Matrix n p ℝ) (y : n → ℝ) : 0 ≤ residualSS X 1 y := by
  rw [residualSS, glsObjective_one]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- The **total sum of squares** `TSS = ∑ (yᵢ - ȳ)²`. -/
noncomputable def totalSS (y : n → ℝ) : ℝ := ∑ i, (y i - MetaAnalysis.regMean y) ^ 2

/-- The **explained sum of squares** `ESS = ∑ (ŷᵢ - ȳ)²` of the least squares fit. -/
noncomputable def explainedSS (X : Matrix n p ℝ) (y : n → ℝ) : ℝ :=
  ∑ i, ((X *ᵥ glsEstimate X 1 y) i - MetaAnalysis.regMean y) ^ 2

/-- The **coefficient of determination** `R² = ESS / TSS`. -/
noncomputable def rSquared (X : Matrix n p ℝ) (y : n → ℝ) : ℝ := explainedSS X y / totalSS y

variable (hX : Function.Injective X.mulVec) (hint : ∃ v, X *ᵥ v = fun _ => 1)
include hX

/-- The residuals are orthogonal to every vector of the column space. -/
theorem dotProduct_residual_eq_zero (y : n → ℝ) (v : p → ℝ) :
    (X *ᵥ v) ⬝ᵥ (y - X *ᵥ glsEstimate X 1 y) = 0 := by
  rw [← residualMaker_mulVec, mulVec_dotProduct_eq, mulVec_mulVec,
    transpose_design_mul_residualMaker hX, zero_mulVec, dotProduct_zero]

include hint

/-- **The analysis of variance decomposition**: with an intercept in the column space,
`TSS = ESS + RSS`. Proof: `y - ȳ 1 = (ŷ - ȳ 1) + (y - ŷ)`, and the residual is orthogonal to the
column space, which contains `ŷ` and `1`. -/
theorem totalSS_eq_add (y : n → ℝ) : totalSS y = explainedSS X y + residualSS X 1 y := by
  obtain ⟨v, hv⟩ := hint
  set b := glsEstimate X 1 y
  set m := MetaAnalysis.regMean y
  have hc : X *ᵥ b - (fun _ => m) = X *ᵥ (b - m • v) := by
    rw [mulVec_sub, mulVec_smul, hv]
    ext i
    simp
  have horth : (X *ᵥ b - fun _ => m) ⬝ᵥ (y - X *ᵥ b) = 0 := by
    rw [hc]; exact dotProduct_residual_eq_zero hX y _
  have hdec : (y - fun _ => m) = (X *ᵥ b - fun _ => m) + (y - X *ᵥ b) := by abel
  have htss : totalSS y = (y - fun _ => m) ⬝ᵥ (y - fun _ => m) := by
    simp [totalSS, dotProduct, sq, m]
  have hess : explainedSS X y = (X *ᵥ b - fun _ => m) ⬝ᵥ (X *ᵥ b - fun _ => m) := by
    simp [explainedSS, dotProduct, sq, m, b]
  rw [htss, hess, residualSS, glsObjective_one, hdec, add_dotProduct, dotProduct_add,
    dotProduct_add, horth, dotProduct_comm (y - X *ᵥ b), horth]
  ring

/-- **The two forms of `R²`**: with an intercept and `TSS > 0`, `R² = 1 - RSS / TSS`. -/
theorem rSquared_eq_one_sub (y : n → ℝ) (htss : 0 < totalSS y) :
    rSquared X y = 1 - residualSS X 1 y / totalSS y := by
  rw [rSquared, eq_sub_iff_add_eq, ← add_div, ← totalSS_eq_add hX hint, div_self htss.ne']

/-- **`R²` lies in `[0, 1]`** (intercept, `TSS > 0`). -/
theorem rSquared_mem_Icc (y : n → ℝ) (htss : 0 < totalSS y) : rSquared X y ∈ Set.Icc 0 1 := by
  have he : 0 ≤ explainedSS X y := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h := totalSS_eq_add hX hint y
  have hr := residualSS_one_nonneg X y
  exact ⟨div_nonneg he htss.le, (div_le_one htss).2 (by linarith)⟩

/-- **`R² = 1` exactly when `y` lies in the column space** (intercept, `TSS > 0`). -/
theorem rSquared_eq_one_iff (y : n → ℝ) (htss : 0 < totalSS y) :
    rSquared X y = 1 ↔ y ∈ LinearMap.range X.mulVecLin := by
  rw [rSquared_eq_one_sub hX hint y htss, sub_eq_self, div_eq_zero_iff, or_iff_left htss.ne',
    residualSS, glsObjective_one, dotProduct_self_eq_zero, sub_eq_zero]
  constructor
  · intro h; exact ⟨_, h.symm⟩
  · rintro ⟨v, rfl⟩
    rw [mulVecLin_apply, ← add_zero (X *ᵥ v), glsEstimate_one_add hX, mulVec_zero, add_zero,
      add_zero]

omit hX hint in
/-- **`R² = 0` exactly when the fitted values are constant** equal to `ȳ` (`TSS > 0`). -/
theorem rSquared_eq_zero_iff (y : n → ℝ) (htss : 0 < totalSS y) :
    rSquared X y = 0 ↔ X *ᵥ glsEstimate X 1 y = fun _ => MetaAnalysis.regMean y := by
  rw [rSquared, div_eq_zero_iff, or_iff_left htss.ne', explainedSS,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
  simp only [Finset.mem_univ, true_implies, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

end SumsOfSquares

end NetworkMetaAnalysis

end CausalInference
