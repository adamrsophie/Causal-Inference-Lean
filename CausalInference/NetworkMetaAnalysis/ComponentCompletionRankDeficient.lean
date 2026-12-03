/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ComponentInteraction
public import CausalInference.NetworkMetaAnalysis.LinearModelRankDeficient
public import CausalInference.NetworkMetaAnalysis.LinearModelTests

/-!
# Generalized least squares for a design of any rank

For a design `X` of any rank and a positive definite covariance `V`, the weighted Gram matrix
`G = Xᵀ V⁻¹ X` is symmetric, and its inverse on its range `G⁺ = f(G)`, `f(λ) = λ⁻¹` with
`f(0) = 0` by the functional calculus, gives the fit `b⁺ = G⁺ Xᵀ V⁻¹ y` (`glsPinvFit`).

* `b⁺` solves the weighted normal equations `G b = Xᵀ V⁻¹ y`
  (`transpose_mul_mul_mulVec_glsPinvFit`); every solution has the fitted values `X b⁺`
  (`mulVec_eq_mulVec_glsPinvFit`). The **Q statistic** `Q = (y - X b⁺)ᵀ V⁻¹ (y - X b⁺)`
  (`glsPinvQ`) is the minimum of the objective `(y - X b)ᵀ V⁻¹ (y - X b)`
  (`glsPinvQ_le_glsObjective`) and its value at every solution of the normal equations
  (`glsPinvQ_eq_glsObjective`).
* The **hat matrix** `H = X G⁺ Xᵀ V⁻¹` (`glsPinvHat`) maps the data to the fitted values; it
  satisfies `H X = X`, `H H = H`, `V⁻¹ H = Hᵀ V⁻¹`, and its rank and trace are `rank X`
  (`rank_glsPinvHat`, `trace_glsPinvHat`). Two designs with the same column space have the same
  hat matrix (`glsPinvHat_eq_of_range_eq`), hence the same Q statistic.
* For a design of full column rank the fit is the generalized least squares estimate and `Q`
  is the statistic `networkQ` (`glsPinvFit_eq_glsEstimate`, `glsPinvQ_eq_networkQ`). For a
  rank deficient design the Gram matrix is singular, the matrix inverse takes the value `0`, and
  `networkQ X V y = yᵀ V⁻¹ y` whatever the design (`networkQ_of_not_injective`).
* **Estimability.** A linear function `cᵀ β` takes one value at all solutions of the normal
  equations (`IsEstimable`) exactly when `c` lies in the row space of `X` (`IsLinearEstimable`)
  (`isEstimable_iff_isLinearEstimable`).

## Main definitions

* `glsPinvFit`, `glsPinvHat`, `glsPinvQ`.

## Main results

* `transpose_mul_mul_mulVec_glsPinvFit`, `mulVec_eq_mulVec_glsPinvFit`, `glsPinvQ_eq_glsObjective`,
  `glsPinvQ_le_glsObjective`.
* `glsPinvHat_mul_design`, `glsPinvHat_mul_self`, `inv_mul_glsPinvHat`, `rank_glsPinvHat`,
  `trace_glsPinvHat`, `glsPinvHat_eq_of_range_eq`.
* `glsPinvFit_eq_glsEstimate`, `glsPinvQ_eq_networkQ`, `networkQ_of_not_injective`.
* `isEstimable_iff_isLinearEstimable`.

## References

* C. R. Rao, *Linear Statistical Inference and its Applications*, second edition, Wiley (1973).
* G. A. F. Seber and A. J. Lee, *Linear Regression Analysis*, second edition, Wiley (2003).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix

variable {n p q : Type*} [Fintype n] [Fintype p] [Fintype q] [DecidableEq n] [DecidableEq p]
  [DecidableEq q]

/-- The **fit of a design of any rank**: `b⁺ = G⁺ Xᵀ V⁻¹ y` with `G = Xᵀ V⁻¹ X` and `G⁺ = f(G)`
for `f(λ) = λ⁻¹` (`f(0) = 0`) by the functional calculus. -/
noncomputable def glsPinvFit (X : Matrix n p ℝ) (V : Matrix n n ℝ) (y : n → ℝ) : p → ℝ :=
  cfc (fun t : ℝ => t⁻¹) (Xᵀ * V⁻¹ * X) *ᵥ (Xᵀ *ᵥ (V⁻¹ *ᵥ y))

/-- The **hat matrix of a design of any rank**: `H = X G⁺ Xᵀ V⁻¹`. -/
noncomputable def glsPinvHat (X : Matrix n p ℝ) (V : Matrix n n ℝ) : Matrix n n ℝ :=
  X * cfc (fun t : ℝ => t⁻¹) (Xᵀ * V⁻¹ * X) * Xᵀ * V⁻¹

/-- The **Q statistic of a design of any rank**: the objective `(y - X b⁺)ᵀ V⁻¹ (y - X b⁺)` at the
fit `b⁺`. -/
noncomputable def glsPinvQ (X : Matrix n p ℝ) (V : Matrix n n ℝ) (y : n → ℝ) : ℝ :=
  glsObjective X V y (glsPinvFit X V y)

/-- The fitted values are `H y = X b⁺`. -/
theorem mulVec_glsPinvFit (X : Matrix n p ℝ) (V : Matrix n n ℝ) (y : n → ℝ) :
    X *ᵥ glsPinvFit X V y = glsPinvHat X V *ᵥ y := by
  simp only [glsPinvFit, glsPinvHat, mulVec_mulVec, Matrix.mul_assoc]

section Algebra

variable {V : Matrix n n ℝ} (hV : V.PosDef)
include hV

omit [DecidableEq p] in
theorem transpose_inv_of_posDef : (V⁻¹)ᵀ = V⁻¹ := transpose_eq_of_posDef hV.inv

omit hV in
theorem transpose_cfc_inv_gram (X : Matrix n p ℝ) :
    (cfc (fun t : ℝ => t⁻¹) (Xᵀ * V⁻¹ * X))ᵀ = cfc (fun t : ℝ => t⁻¹) (Xᵀ * V⁻¹ * X) := by
  have h : IsSelfAdjoint (cfc (fun t : ℝ => t⁻¹) (Xᵀ * V⁻¹ * X)) := IsSelfAdjoint.cfc
  have := h.star_eq
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this

omit [Fintype p] [DecidableEq p] in
theorem isHermitian_gram (X : Matrix n p ℝ) : (Xᵀ * V⁻¹ * X).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
    transpose_transpose, transpose_inv_of_posDef hV, Matrix.mul_assoc]

/-- **`X G⁺ G = X`** for a design of any rank: `G (G⁺ G - 1) = 0` and `G` has the kernel of
`X`. -/
theorem design_mul_cfc_inv_mul_gram (X : Matrix n p ℝ) :
    X * cfc (fun t : ℝ => t⁻¹) (Xᵀ * V⁻¹ * X) * (Xᵀ * V⁻¹ * X) = X := by
  set G := Xᵀ * V⁻¹ * X
  set Gp := cfc (fun t : ℝ => t⁻¹) G
  have h1 := (cfc_inv_spec (isHermitian_gram hV X)).1
  have hz : X * (Gp * G - 1) = 0 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    have hk : (Gp * G - 1) *ᵥ v ∈ LinearMap.ker G.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc,
        h1, Matrix.mul_one, sub_self, zero_mulVec]
    rw [ker_transpose_mul_mul hV.inv, LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec] at hk
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, zero_mulVec]
    exact hk
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hz
  rw [Matrix.mul_assoc, hz]

/-- **The hat matrix fixes the design**: `H X = X`. -/
theorem glsPinvHat_mul_design (X : Matrix n p ℝ) : glsPinvHat X V * X = X := by
  have := design_mul_cfc_inv_mul_gram hV X
  simp only [glsPinvHat, Matrix.mul_assoc] at this ⊢
  exact this

/-- **The hat matrix is idempotent**: `H H = H`. -/
theorem glsPinvHat_mul_self (X : Matrix n p ℝ) :
    glsPinvHat X V * glsPinvHat X V = glsPinvHat X V := by
  have h : glsPinvHat X V * glsPinvHat X V =
      (glsPinvHat X V * X) * (cfc (fun t : ℝ => t⁻¹) (Xᵀ * V⁻¹ * X) * Xᵀ * V⁻¹) := by
    simp only [glsPinvHat, Matrix.mul_assoc]
  rw [h, glsPinvHat_mul_design hV]
  simp only [glsPinvHat, Matrix.mul_assoc]

/-- **`V⁻¹` makes the hat matrix symmetric**: `V⁻¹ H = Hᵀ V⁻¹`. -/
theorem inv_mul_glsPinvHat (X : Matrix n p ℝ) :
    V⁻¹ * glsPinvHat X V = (glsPinvHat X V)ᵀ * V⁻¹ := by
  simp only [glsPinvHat, transpose_mul, transpose_transpose, transpose_inv_of_posDef hV]
  rw [transpose_cfc_inv_gram]
  simp only [Matrix.mul_assoc]

/-- `Xᵀ V⁻¹ H = Xᵀ V⁻¹`. -/
theorem transpose_mul_inv_mul_glsPinvHat (X : Matrix n p ℝ) :
    Xᵀ * V⁻¹ * glsPinvHat X V = Xᵀ * V⁻¹ := by
  rw [Matrix.mul_assoc, inv_mul_glsPinvHat hV, ← Matrix.mul_assoc, ← transpose_mul,
    glsPinvHat_mul_design hV]

/-- **The fit solves the weighted normal equations**: `Xᵀ V⁻¹ X b⁺ = Xᵀ V⁻¹ y`. -/
theorem transpose_mul_mul_mulVec_glsPinvFit (X : Matrix n p ℝ) (y : n → ℝ) :
    (Xᵀ * V⁻¹ * X) *ᵥ glsPinvFit X V y = Xᵀ *ᵥ (V⁻¹ *ᵥ y) := by
  rw [← mulVec_mulVec, mulVec_glsPinvFit, mulVec_mulVec, mulVec_mulVec,
    transpose_mul_inv_mul_glsPinvHat hV]

/-- **All solutions of the normal equations have the fitted values of the fit**. -/
theorem mulVec_eq_mulVec_glsPinvFit {X : Matrix n p ℝ} {y : n → ℝ} {b : p → ℝ}
    (hb : (Xᵀ * V⁻¹ * X) *ᵥ b = Xᵀ *ᵥ (V⁻¹ *ᵥ y)) : X *ᵥ b = X *ᵥ glsPinvFit X V y :=
  mulVec_eq_of_normal_eq hV.inv (by rw [hb, mulVec_mulVec])
    (by rw [transpose_mul_mul_mulVec_glsPinvFit hV, mulVec_mulVec])

/-- **The Q statistic is the objective at every solution of the normal equations.** -/
theorem glsPinvQ_eq_glsObjective {X : Matrix n p ℝ} {y : n → ℝ} {b : p → ℝ}
    (hb : (Xᵀ * V⁻¹ * X) *ᵥ b = Xᵀ *ᵥ (V⁻¹ *ᵥ y)) : glsPinvQ X V y = glsObjective X V y b := by
  rw [glsPinvQ, glsObjective, glsObjective, mulVec_eq_mulVec_glsPinvFit hV hb]

/-- The residual maker `R = 1 - H` satisfies `Rᵀ V⁻¹ = V⁻¹ R`. -/
theorem transpose_one_sub_glsPinvHat_mul_inv (X : Matrix n p ℝ) :
    (1 - glsPinvHat X V)ᵀ * V⁻¹ = V⁻¹ * (1 - glsPinvHat X V) := by
  rw [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, inv_mul_glsPinvHat hV]

/-- **The Q statistic as a quadratic form**: `Q = yᵀ V⁻¹ (1 - H) y`. -/
theorem glsPinvQ_eq_dotProduct (X : Matrix n p ℝ) (y : n → ℝ) :
    glsPinvQ X V y = y ⬝ᵥ ((V⁻¹ * (1 - glsPinvHat X V)) *ᵥ y) := by
  have hR : (1 - glsPinvHat X V) * (1 - glsPinvHat X V) = 1 - glsPinvHat X V := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, glsPinvHat_mul_self hV]
    abel
  have hres : y - X *ᵥ glsPinvFit X V y = (1 - glsPinvHat X V) *ᵥ y := by
    rw [mulVec_glsPinvFit, sub_mulVec, one_mulVec]
  have e : ∀ w, ((1 - glsPinvHat X V) *ᵥ y) ⬝ᵥ w = y ⬝ᵥ ((1 - glsPinvHat X V)ᵀ *ᵥ w) :=
    fun w => by
      have := transpose_mulVec_dotProduct (1 - glsPinvHat X V)ᵀ y w
      rwa [transpose_transpose] at this
  rw [glsPinvQ, glsObjective, hres, e, mulVec_mulVec, mulVec_mulVec,
    transpose_one_sub_glsPinvHat_mul_inv hV, Matrix.mul_assoc, hR]

/-- **The Q statistic is the minimum of the objective**: for every `b`,
`Q ≤ (y - X b)ᵀ V⁻¹ (y - X b)`. -/
theorem glsPinvQ_le_glsObjective (X : Matrix n p ℝ) (y : n → ℝ) (b : p → ℝ) :
    glsPinvQ X V y ≤ glsObjective X V y b := by
  set r := y - X *ᵥ glsPinvFit X V y
  set d := X *ᵥ glsPinvFit X V y - X *ᵥ b
  have hsplit : y - X *ᵥ b = r + d := by simp only [r, d]; abel
  have hrX : Xᵀ *ᵥ (V⁻¹ *ᵥ r) = 0 := by
    rw [mulVec_sub, mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      ← mulVec_mulVec, transpose_mul_mul_mulVec_glsPinvFit hV, mulVec_mulVec, sub_self]
  have hd : d = X *ᵥ (glsPinvFit X V y - b) := by rw [mulVec_sub]
  have hcross : d ⬝ᵥ (V⁻¹ *ᵥ r) = 0 := by
    have e := transpose_mulVec_dotProduct Xᵀ (glsPinvFit X V y - b) (V⁻¹ *ᵥ r)
    rw [transpose_transpose] at e
    rw [hd, e, hrX, dotProduct_zero]
  have hcross' : r ⬝ᵥ (V⁻¹ *ᵥ d) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_inv_of_posDef hV, dotProduct_comm]
    exact hcross
  have hdd : 0 ≤ d ⬝ᵥ (V⁻¹ *ᵥ d) := by
    simpa using hV.inv.posSemidef.dotProduct_mulVec_nonneg d
  rw [glsObjective, hsplit, glsPinvQ, glsObjective]
  change r ⬝ᵥ (V⁻¹ *ᵥ r) ≤ _
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hcross', hcross]
  linarith

/-- **The rank of the hat matrix is the rank of the design.** -/
theorem rank_glsPinvHat (X : Matrix n p ℝ) : (glsPinvHat X V).rank = X.rank := by
  refine le_antisymm ?_ ?_
  · have h : glsPinvHat X V = X * (cfc (fun t : ℝ => t⁻¹) (Xᵀ * V⁻¹ * X) * Xᵀ * V⁻¹) := by
      simp only [glsPinvHat, Matrix.mul_assoc]
    rw [h]
    exact rank_mul_le_left _ _
  · conv_lhs => rw [← glsPinvHat_mul_design hV X]
    exact rank_mul_le_left _ _

/-- **The trace of the hat matrix is the rank of the design.** -/
theorem trace_glsPinvHat (X : Matrix n p ℝ) : (glsPinvHat X V).trace = X.rank := by
  rw [← rank_eq_trace_of_mul_self (glsPinvHat_mul_self hV X), rank_glsPinvHat hV]

/-! ### Nested column spaces -/

variable {X₀ : Matrix n p ℝ} {X₁ : Matrix n q ℝ}

omit [Fintype n] [DecidableEq n] [DecidableEq p] [DecidableEq q] hV in
/-- Nested column spaces have ordered ranks. -/
theorem rank_le_of_range_le (hle : LinearMap.range X₀.mulVecLin ≤ LinearMap.range X₁.mulVecLin) :
    X₀.rank ≤ X₁.rank :=
  Submodule.finrank_mono hle

omit [DecidableEq p] in
/-- **The larger hat matrix fixes the smaller design**: `H₁ X₀ = X₀` when the column space of
`X₀` lies in that of `X₁`. -/
theorem glsPinvHat_mul_of_range_le
    (hle : LinearMap.range X₀.mulVecLin ≤ LinearMap.range X₁.mulVecLin) :
    glsPinvHat X₁ V * X₀ = X₀ := by
  classical
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  obtain ⟨w, hw⟩ := hle ⟨v, rfl⟩
  rw [mulVecLin_apply, mulVecLin_apply] at hw
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, ← hw, mulVec_mulVec,
    glsPinvHat_mul_design hV]

/-- `H₁ H₀ = H₀` for nested column spaces. -/
theorem glsPinvHat_mul_glsPinvHat_of_range_le
    (hle : LinearMap.range X₀.mulVecLin ≤ LinearMap.range X₁.mulVecLin) :
    glsPinvHat X₁ V * glsPinvHat X₀ V = glsPinvHat X₀ V := by
  have h : glsPinvHat X₀ V = X₀ * (cfc (fun t : ℝ => t⁻¹) (X₀ᵀ * V⁻¹ * X₀) * X₀ᵀ * V⁻¹) := by
    simp only [glsPinvHat, Matrix.mul_assoc]
  rw [h, ← Matrix.mul_assoc, glsPinvHat_mul_of_range_le hV hle]

/-- **Nested projections commute**: `H₀ H₁ = H₀` for nested column spaces. -/
theorem glsPinvHat_mul_glsPinvHat_of_range_le'
    (hle : LinearMap.range X₀.mulVecLin ≤ LinearMap.range X₁.mulVecLin) :
    glsPinvHat X₀ V * glsPinvHat X₁ V = glsPinvHat X₀ V := by
  have h : V⁻¹ * (glsPinvHat X₀ V * glsPinvHat X₁ V) = V⁻¹ * glsPinvHat X₀ V := by
    rw [← Matrix.mul_assoc, inv_mul_glsPinvHat hV, Matrix.mul_assoc, inv_mul_glsPinvHat hV,
      ← Matrix.mul_assoc, ← transpose_mul, glsPinvHat_mul_glsPinvHat_of_range_le hV hle,
      ← inv_mul_glsPinvHat hV]
  have := congrArg (fun A => V * A) h
  simp only [← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hV.isUnit),
    Matrix.one_mul] at this
  exact this

/-- **Designs with the same column space have the same hat matrix.** -/
theorem glsPinvHat_eq_of_range_eq
    (h : LinearMap.range X₀.mulVecLin = LinearMap.range X₁.mulVecLin) :
    glsPinvHat X₀ V = glsPinvHat X₁ V := by
  rw [← glsPinvHat_mul_glsPinvHat_of_range_le' hV h.le,
    glsPinvHat_mul_glsPinvHat_of_range_le hV h.ge]

/-- **Designs with the same column space have the same Q statistic.** -/
theorem glsPinvQ_eq_of_range_eq
    (h : LinearMap.range X₀.mulVecLin = LinearMap.range X₁.mulVecLin) (y : n → ℝ) :
    glsPinvQ X₀ V y = glsPinvQ X₁ V y := by
  rw [glsPinvQ_eq_dotProduct hV, glsPinvQ_eq_dotProduct hV, glsPinvHat_eq_of_range_eq hV h]

/-! ### Full column rank -/

/-- **For a design of full column rank the fit is the generalized least squares estimate.** -/
theorem glsPinvFit_eq_glsEstimate {X : Matrix n p ℝ} (hX : Function.Injective X.mulVec)
    (y : n → ℝ) : glsPinvFit X V y = glsEstimate X V y := by
  have hG := isUnit_gram_inv hV hX
  have hsol : (Xᵀ * V⁻¹ * X) *ᵥ glsEstimate X V y = Xᵀ *ᵥ (V⁻¹ *ᵥ y) := by
    rw [glsEstimate, glsMatrix, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hG), Matrix.one_mul, mulVec_mulVec]
  exact (hX (mulVec_eq_mulVec_glsPinvFit hV hsol)).symm

/-- **For a design of full column rank the Q statistic is `networkQ`.** -/
theorem glsPinvQ_eq_networkQ {X : Matrix n p ℝ} (hX : Function.Injective X.mulVec)
    (y : n → ℝ) : glsPinvQ X V y = networkQ X V y := by
  rw [glsPinvQ, networkQ, glsPinvFit_eq_glsEstimate hV hX]

/-- **What `networkQ` returns for a rank deficient design**: the Gram matrix is singular, its
matrix inverse is `0` by convention, the estimate is `0`, and `networkQ X V y = yᵀ V⁻¹ y`. -/
theorem networkQ_of_not_injective {X : Matrix n p ℝ} (hX : ¬ Function.Injective X.mulVec)
    (y : n → ℝ) : networkQ X V y = y ⬝ᵥ (V⁻¹ *ᵥ y) := by
  have hG : ¬ IsUnit (Xᵀ * V⁻¹ * X).det := by
    rw [← isUnit_iff_isUnit_det, isUnit_transpose_mul_mul_iff hV.inv]
    exact hX
  rw [networkQ, glsObjective, glsEstimate, glsMatrix, nonsing_inv_apply_not_isUnit _ hG]
  simp

end Algebra

omit [DecidableEq n] [DecidableEq p] in
/-- **The two forms of estimability agree**: `cᵀ β` takes one value at all solutions of the
normal equations `Xᵀ X b = Xᵀ y` for every data vector `y` exactly when `c = Xᵀ a` for some
vector `a`. -/
theorem isEstimable_iff_isLinearEstimable (X : Matrix n p ℝ) (c : p → ℝ) :
    IsEstimable X c ↔ IsLinearEstimable X c := by
  classical
  rw [isEstimable_iff]
  rfl

end NetworkMetaAnalysis

end CausalInference
