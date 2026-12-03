/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ComponentEstimation
public import CausalInference.MetaAnalysis.CochranQLaw
public import CausalInference.NetworkMetaAnalysis.LinearModelProjection

/-!
# Component network meta-analysis: the test of additivity

For a design `X` and a positive definite covariance `V`, the **Q statistic** is the generalized
least squares objective `Q = (y - X β̂)ᵀ V⁻¹ (y - X β̂)` at the estimate `β̂` (`networkQ`); when
`X` has full column rank it is the minimum of the objective (`networkQ_le_glsObjective`), and
the **hat matrix** `H = X (Xᵀ V⁻¹ X)⁻¹ Xᵀ V⁻¹` maps the data to the fitted means
(`mulVec_glsEstimate_eq_glsHatMatrix`). With `V = 1` it is the ordinary least squares hat matrix
(`hatMatrix_eq_glsHatMatrix_one`).

**Nested models.** Let `X₁ = X₂ M` with `X₂` of full column rank, so the column space of `X₁`
lies in that of `X₂`. Then
`Q₁ = Q₂ + Q_diff` with `Q_diff = (X₂ β̂₂ - X₁ β̂₁)ᵀ V⁻¹ (X₂ β̂₂ - X₁ β̂₁) ≥ 0`
(`networkQ_eq_add_of_mul`, `networkQ_le_of_mul`), and fitting the smaller model to the fitted
means of the larger one gives the fit of the smaller model, `H₁ H₂ = H₁`
(`glsEstimate_glsHatMatrix_of_mul`). The additive component model is nested in the standard model,
`X_a = X_red M` (`networkQ_componentDesign_eq_add`).

**The chi-square law.** If both designs have full column rank and `y ~ N(X₁ β, V)`, then
`Q_diff ~ χ²` with `p₂ - p₁` degrees of freedom (`multivariateGaussian_map_qDiff`), which is the
difference `rank X₂ - rank X₁` of the ranks of the two designs
(`multivariateGaussian_map_qDiff_rank`). With the symmetric square root `L` of `V`, `y = X₁ β + L z`
for a standard Gaussian `z`, and `Q_diff = zᵀ P z` for the symmetric idempotent matrix
`P = L Fᵀ V⁻¹ F L` with `F = H₂ - H₁`, whose rank is its trace `p₂ - p₁`
(`rank_eq_trace_of_mul_self`). For the additive model against the standard model of a
connected network with an additive design of full column rank this is the test of additivity
with `(|K| - 1) - |Comp|` degrees of freedom, the rank of the standard design minus that of the
additive design (`multivariateGaussian_map_qDiff_componentDesign`).

## Main definitions

* `networkQ`: the generalized least squares objective at the estimate, the Q statistic of a
  design of full column rank.
* `glsHatMatrix`: the matrix of the fitted means.

## Main results

* `networkQ_le_glsObjective`, `networkQ_eq_add_of_mul`, `networkQ_le_of_mul`,
  `glsEstimate_glsHatMatrix_of_mul`, `networkQ_componentDesign_eq_add`,
  `hatMatrix_eq_glsHatMatrix_one`.
* `multivariateGaussian_map_qDiff`,
  `multivariateGaussian_map_qDiff_rank`, `multivariateGaussian_map_qDiff_componentDesign`.

## References

* G. Rücker, M. Petropoulou and G. Schwarzer, *Network meta-analysis of multicomponent
  interventions*, Biometrical Journal 62 (2020).
* G. Rücker, S. Schmitz and G. Schwarzer, *Component network meta-analysis compared to a
  matching method in a disconnected network: a case study*, Biometrical Journal 63 (2021).
* A. A. Veroniki, D. M. Wolfe, B. Hutton, G. Schwarzer, D. I. McIsaac, S. E. Straus, D. Jackson
  and A. C. Tricco, *Analysing complex interventions using component network meta-analysis*,
  BMJ 393 (2026).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory

variable {n p q : Type*} [Fintype n] [Fintype p] [Fintype q] [DecidableEq n] [DecidableEq p]
  [DecidableEq q]

/-- The **Q statistic** of a design `X` of full column rank: the generalized least squares
objective `(y - X β̂)ᵀ V⁻¹ (y - X β̂)` at the estimate `β̂ = glsEstimate X V y`, its minimum over
`β` (`networkQ_le_glsObjective`). For a design that is not of full column rank `Xᵀ V⁻¹ X` is
singular, `glsEstimate` is `0` and `networkQ X V y = yᵀ V⁻¹ y` (`networkQ_of_not_injective`),
which is not the Q statistic of the model; the statistic for a design of any rank is `glsPinvQ`,
equal to `networkQ` at full column rank (`glsPinvQ_eq_networkQ`). -/
noncomputable def networkQ (X : Matrix n p ℝ) (V : Matrix n n ℝ) (y : n → ℝ) : ℝ :=
  glsObjective X V y (glsEstimate X V y)

/-- The **hat matrix** `H = X (Xᵀ V⁻¹ X)⁻¹ Xᵀ V⁻¹` of the design `X`. -/
noncomputable def glsHatMatrix (X : Matrix n p ℝ) (V : Matrix n n ℝ) : Matrix n n ℝ :=
  X * glsMatrix X V

theorem mulVec_glsEstimate_eq_glsHatMatrix (X : Matrix n p ℝ) (V : Matrix n n ℝ)
    (y : n → ℝ) : X *ᵥ glsEstimate X V y = glsHatMatrix X V *ᵥ y := by
  rw [glsEstimate, glsHatMatrix, mulVec_mulVec]

/-- The ordinary least squares hat matrix `X (Xᵀ X)⁻¹ Xᵀ` is the generalized least squares hat
matrix at `V = 1`. -/
theorem hatMatrix_eq_glsHatMatrix_one (X : Matrix n p ℝ) : hatMatrix X = glsHatMatrix X 1 :=
  rfl

/-- **The Q statistic is the minimum of the objective** for a design of full column rank. -/
theorem networkQ_le_glsObjective {X : Matrix n p ℝ} {V : Matrix n n ℝ} (hV : V.PosDef)
    (hX : Function.Injective X.mulVec) (y : n → ℝ) (β : p → ℝ) :
    networkQ X V y ≤ glsObjective X V y β := by
  rw [glsObjective_eq_add hV hX y β, networkQ, le_add_iff_nonneg_right,
    dotProduct_transpose_mul_mul_mulVec]
  simpa using hV.inv.posSemidef.dotProduct_mulVec_nonneg (X *ᵥ (β - glsEstimate X V y))

section Nested

variable {V : Matrix n n ℝ} {X₁ : Matrix n p ℝ} {X₂ : Matrix n q ℝ} {M : Matrix q p ℝ}

/-- **The decomposition of the Q statistic of nested models**: if `X₁ = X₂ M` with `X₂` of full
column rank, then `Q₁ = Q₂ + (X₂ β̂₂ - X₁ β̂₁)ᵀ V⁻¹ (X₂ β̂₂ - X₁ β̂₁)`. -/
theorem networkQ_eq_add_of_mul (hV : V.PosDef)
    (hX₂ : Function.Injective X₂.mulVec) (hM : X₁ = X₂ * M) (y : n → ℝ) :
    networkQ X₁ V y = networkQ X₂ V y +
      (X₂ *ᵥ glsEstimate X₂ V y - X₁ *ᵥ glsEstimate X₁ V y) ⬝ᵥ
        (V⁻¹ *ᵥ (X₂ *ᵥ glsEstimate X₂ V y - X₁ *ᵥ glsEstimate X₁ V y)) := by
  have h := glsObjective_eq_add hV hX₂ y (M *ᵥ glsEstimate X₁ V y)
  have hfit : X₂ *ᵥ (M *ᵥ glsEstimate X₁ V y) = X₁ *ᵥ glsEstimate X₁ V y := by
    rw [mulVec_mulVec, ← hM]
  have hobj : glsObjective X₂ V y (M *ᵥ glsEstimate X₁ V y) = networkQ X₁ V y := by
    rw [networkQ, glsObjective, glsObjective, hfit]
  rw [hobj, dotProduct_transpose_mul_mul_mulVec, mulVec_sub, hfit] at h
  rw [h, networkQ]
  congr 1
  rw [← neg_sub, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

/-- **The larger model fits at least as well**: `Q₂ ≤ Q₁` when `X₁ = X₂ M` with `X₂` of full
column rank. -/
theorem networkQ_le_of_mul (hV : V.PosDef) (hX₂ : Function.Injective X₂.mulVec)
    (hM : X₁ = X₂ * M) (y : n → ℝ) : networkQ X₂ V y ≤ networkQ X₁ V y := by
  rw [networkQ_eq_add_of_mul hV hX₂ hM y, le_add_iff_nonneg_right]
  simpa using hV.inv.posSemidef.dotProduct_mulVec_nonneg
    (X₂ *ᵥ glsEstimate X₂ V y - X₁ *ᵥ glsEstimate X₁ V y)

omit [DecidableEq p] in
/-- The normal equations of the larger model kill the smaller design:
`X₁ᵀ V⁻¹ (y - X₂ β̂₂) = 0`. -/
theorem transpose_mulVec_residual_of_mul {p : Type*} {X₁ : Matrix n p ℝ} {M : Matrix q p ℝ}
    (hV : V.PosDef) (hX₂ : Function.Injective X₂.mulVec)
    (hM : X₁ = X₂ * M) (y : n → ℝ) :
    X₁ᵀ *ᵥ (V⁻¹ *ᵥ (y - X₂ *ᵥ glsEstimate X₂ V y)) = 0 := by
  have hnorm : X₂ᵀ *ᵥ (V⁻¹ *ᵥ (y - X₂ *ᵥ glsEstimate X₂ V y)) = 0 := by
    have hG := isUnit_gram_inv hV hX₂
    rw [mulVec_sub, mulVec_sub, glsEstimate, glsMatrix]
    simp only [mulVec_mulVec, ← Matrix.mul_assoc]
    rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hG), Matrix.one_mul, sub_self]
  rw [hM, transpose_mul, ← mulVec_mulVec, hnorm, mulVec_zero]

/-- **The smaller model fitted to the fitted means of the larger one** (`H₁ H₂ = H₁`): when
`X₁ = X₂ M`, the generalized least squares estimate of `X₁` from the fitted means `X₂ β̂₂` is the
estimate from the data. -/
theorem glsEstimate_glsHatMatrix_of_mul (hV : V.PosDef) (hX₂ : Function.Injective X₂.mulVec)
    (hM : X₁ = X₂ * M) (y : n → ℝ) :
    glsEstimate X₁ V (X₂ *ᵥ glsEstimate X₂ V y) = glsEstimate X₁ V y := by
  have h := transpose_mulVec_residual_of_mul hV hX₂ hM y
  rw [mulVec_sub, mulVec_sub, sub_eq_zero] at h
  change glsMatrix X₁ V *ᵥ (X₂ *ᵥ glsEstimate X₂ V y) = glsMatrix X₁ V *ᵥ y
  simp only [glsMatrix, ← mulVec_mulVec]
  rw [h]

end Nested


/-! ### The chi-square law of the difference of the Q statistics -/

section Law

variable {V : Matrix n n ℝ}

/-- `V⁻¹` makes the hat matrix symmetric: `V⁻¹ H = Hᵀ V⁻¹`. -/
theorem inv_mul_glsHatMatrix (hV : V.PosDef) (X : Matrix n p ℝ) :
    V⁻¹ * glsHatMatrix X V = (glsHatMatrix X V)ᵀ * V⁻¹ := by
  have hVt : (V⁻¹)ᵀ = V⁻¹ := transpose_eq_of_posDef hV.inv
  have hSt : ((Xᵀ * (V⁻¹ * X))⁻¹)ᵀ = (Xᵀ * (V⁻¹ * X))⁻¹ := by
    rw [← Matrix.mul_assoc, transpose_nonsing_inv, transpose_gram_inv hV]
  simp only [glsHatMatrix, glsMatrix, transpose_mul, transpose_transpose, hVt, Matrix.mul_assoc]
  rw [hSt]

/-- The hat matrix fixes the design: `H X = X`. -/
theorem glsHatMatrix_mul_design (hV : V.PosDef) {X : Matrix n p ℝ}
    (hX : Function.Injective X.mulVec) : glsHatMatrix X V * X = X := by
  rw [glsHatMatrix, Matrix.mul_assoc, glsMatrix_mul_self hV hX, Matrix.mul_one]

/-- The hat matrix is idempotent. -/
theorem glsHatMatrix_mul_self (hV : V.PosDef) {X : Matrix n p ℝ}
    (hX : Function.Injective X.mulVec) :
    glsHatMatrix X V * glsHatMatrix X V = glsHatMatrix X V := by
  have : glsHatMatrix X V * glsHatMatrix X V = (glsHatMatrix X V * X) * glsMatrix X V := by
    simp only [glsHatMatrix, Matrix.mul_assoc]
  rw [this, glsHatMatrix_mul_design hV hX, glsHatMatrix]

/-- The trace of the hat matrix is the number of parameters. -/
theorem trace_glsHatMatrix (hV : V.PosDef) {X : Matrix n p ℝ} (hX : Function.Injective X.mulVec) :
    (glsHatMatrix X V).trace = Fintype.card p := by
  rw [glsHatMatrix, Matrix.trace_mul_comm, glsMatrix_mul_self hV hX, Matrix.trace_one]

variable {X₁ : Matrix n p ℝ} {X₂ : Matrix n q ℝ} {M : Matrix q p ℝ}

omit [Fintype p] [DecidableEq p] in
theorem glsHatMatrix_mul_design_of_mul (hV : V.PosDef) (hX₂ : Function.Injective X₂.mulVec)
    (hM : X₁ = X₂ * M) : glsHatMatrix X₂ V * X₁ = X₁ := by
  rw [hM, ← Matrix.mul_assoc, glsHatMatrix_mul_design hV hX₂]

theorem glsHatMatrix_mul_glsHatMatrix_of_mul (hV : V.PosDef) (hX₂ : Function.Injective X₂.mulVec)
    (hM : X₁ = X₂ * M) : glsHatMatrix X₂ V * glsHatMatrix X₁ V = glsHatMatrix X₁ V := by
  change glsHatMatrix X₂ V * (X₁ * glsMatrix X₁ V) = X₁ * glsMatrix X₁ V
  rw [← Matrix.mul_assoc, glsHatMatrix_mul_design_of_mul hV hX₂ hM]

/-- **Nested projections commute**: `H₁ H₂ = H₁` when `X₁ = X₂ M`. -/
theorem glsHatMatrix_mul_glsHatMatrix_of_mul' (hV : V.PosDef) (hX₂ : Function.Injective X₂.mulVec)
    (hM : X₁ = X₂ * M) : glsHatMatrix X₁ V * glsHatMatrix X₂ V = glsHatMatrix X₁ V := by
  have hdet : IsUnit V⁻¹.det := (isUnit_iff_isUnit_det _).1 hV.inv.isUnit
  have h : V⁻¹ * (glsHatMatrix X₁ V * glsHatMatrix X₂ V) = V⁻¹ * glsHatMatrix X₁ V := by
    rw [← Matrix.mul_assoc, inv_mul_glsHatMatrix hV X₁, Matrix.mul_assoc,
      inv_mul_glsHatMatrix hV X₂,
      ← Matrix.mul_assoc, ← transpose_mul, glsHatMatrix_mul_glsHatMatrix_of_mul hV hX₂ hM,
      ← inv_mul_glsHatMatrix hV]
  have := congrArg (fun A => V * A) h
  simp only [← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hV.isUnit),
    Matrix.one_mul] at this
  exact this

open scoped MatrixOrder in
/-- **The chi-square law of the test of nested models**: if `X₁ = X₂ M` with both designs of
full column rank, `V` is positive definite and `y ~ N(X₁ β, V)`, then the difference
`Q₁ - Q₂` of the Q statistics has the chi-square law with `p₂ - p₁` degrees of freedom. -/
theorem multivariateGaussian_map_qDiff (hV : V.PosDef) (hX₁ : Function.Injective X₁.mulVec)
    (hX₂ : Function.Injective X₂.mulVec) (hM : X₁ = X₂ * M) (β : p → ℝ) :
    (multivariateGaussian (WithLp.toLp 2 (X₁ *ᵥ β)) V).map
        (fun y => networkQ X₁ V (WithLp.ofLp y) - networkQ X₂ V (WithLp.ofLp y)) =
      chiSquared (Fintype.card q - Fintype.card p) := by
  set H₁ := glsHatMatrix X₁ V
  set H₂ := glsHatMatrix X₂ V
  obtain ⟨F, hF⟩ : ∃ F, F = H₂ - H₁ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = Fᵀ * V⁻¹ * F := ⟨_, rfl⟩
  have hVinv : V * V⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hV.isUnit)
  have hVinv' : V⁻¹ * V = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hV.isUnit)
  have hVt : (V⁻¹)ᵀ = V⁻¹ := transpose_eq_of_posDef hV.inv
  -- the difference of the Q statistics is a quadratic form in the data
  have hQ : ∀ y, networkQ X₁ V y - networkQ X₂ V y = y ⬝ᵥ (A *ᵥ y) := by
    intro y
    rw [networkQ_eq_add_of_mul hV hX₂ hM y, add_sub_cancel_left,
      mulVec_glsEstimate_eq_glsHatMatrix, mulVec_glsEstimate_eq_glsHatMatrix, ← sub_mulVec,
      hA, hF, dotProduct_transpose_mul_mul_mulVec]
  -- algebra of the projections
  have hFF : F * F = F := by
    simp only [hF, Matrix.sub_mul, Matrix.mul_sub, glsHatMatrix_mul_self hV hX₂,
      glsHatMatrix_mul_self hV hX₁, H₁, H₂, glsHatMatrix_mul_glsHatMatrix_of_mul hV hX₂ hM,
      glsHatMatrix_mul_glsHatMatrix_of_mul' hV hX₂ hM]
    abel
  have hFsym : V⁻¹ * F = Fᵀ * V⁻¹ := by
    rw [hF, Matrix.mul_sub, transpose_sub, Matrix.sub_mul, inv_mul_glsHatMatrix hV,
      inv_mul_glsHatMatrix hV]
  have hAF : A = V⁻¹ * F := by
    rw [hA, ← hFsym, Matrix.mul_assoc, hFF]
  have hFX : F * X₁ = 0 := by
    rw [hF, Matrix.sub_mul, glsHatMatrix_mul_design_of_mul hV hX₂ hM,
      glsHatMatrix_mul_design hV hX₁,
      sub_self]
  have hAt : Aᵀ = A := by
    rw [hA, transpose_mul, transpose_mul, transpose_transpose, hVt, Matrix.mul_assoc]
  have hAV : A * V * A = A := by
    rw [hAF, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc V, hVinv, Matrix.one_mul, hFF]
  have hAμ : A *ᵥ (X₁ *ᵥ β) = 0 := by
    rw [mulVec_mulVec, hAF, Matrix.mul_assoc, hFX, Matrix.mul_zero, zero_mulVec]
  -- the square root of the covariance
  set L := CFC.sqrt V with hLdef
  have hL : L.PosSemidef := nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg V)
  have hLL : L * L = V := by
    rw [← sq]; exact CFC.sq_sqrt V (nonneg_iff_posSemidef.2 hV.posSemidef)
  have hLt : Lᵀ = L := by
    have := hL.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨P, hP⟩ : ∃ P, P = L * A * L := ⟨_, rfl⟩
  have hPt : Pᵀ = P := by
    rw [hP, transpose_mul, transpose_mul, hLt, hAt, Matrix.mul_assoc]
  have hPP : P * P = P := by
    have : P * P = L * (A * (L * L) * A) * L := by simp only [hP, Matrix.mul_assoc]
    rw [this, hLL, hAV, hP]
  have htrace : P.trace = (Fintype.card q : ℝ) - Fintype.card p := by
    have h1 : P.trace = (A * V).trace := by
      rw [hP, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hLL]
    rw [h1, hAF, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hVinv,
      Matrix.mul_one, hF, Matrix.trace_sub, trace_glsHatMatrix hV hX₂, trace_glsHatMatrix hV hX₁]
  have hrank : P.rank = Fintype.card q - Fintype.card p := by
    have hr := rank_eq_trace_of_mul_self hPP
    rw [htrace] at hr
    have hle : Fintype.card p ≤ Fintype.card q := by
      have : (0 : ℝ) ≤ (Fintype.card q : ℝ) - Fintype.card p := hr ▸ Nat.cast_nonneg _
      exact_mod_cast sub_nonneg.1 this
    exact_mod_cast (show (P.rank : ℝ) = ((Fintype.card q - Fintype.card p : ℕ) : ℝ) by
      rw [Nat.cast_sub hle, hr])
  -- the law
  have hpt : ∀ z : EuclideanSpace ℝ n,
      (fun y : EuclideanSpace ℝ n => networkQ X₁ V (WithLp.ofLp y) -
        networkQ X₂ V (WithLp.ofLp y))
        (WithLp.toLp 2 (X₁ *ᵥ β) + Matrix.toEuclideanCLM (𝕜 := ℝ) L z) = quadForm P z := by
    intro z
    simp only [hQ, quadForm]
    have hz : WithLp.ofLp (WithLp.toLp 2 (X₁ *ᵥ β) + Matrix.toEuclideanCLM (𝕜 := ℝ) L z) =
        X₁ *ᵥ β + L *ᵥ WithLp.ofLp z := rfl
    rw [hz, mulVec_add, hAμ, zero_add, add_dotProduct]
    have hcross : (X₁ *ᵥ β) ⬝ᵥ (A *ᵥ (L *ᵥ WithLp.ofLp z)) = 0 := by
      rw [dotProduct_comm, mulVec_dotProduct_eq, hAt, hAμ, dotProduct_zero]
    rw [hcross, zero_add, mulVec_dotProduct_eq, hLt, mulVec_mulVec, mulVec_mulVec, hP,
      Matrix.mul_assoc]
  have hmeas : Measurable (fun y : EuclideanSpace ℝ n => networkQ X₁ V (WithLp.ofLp y) -
      networkQ X₂ V (WithLp.ofLp y)) := by
    have : (fun y : EuclideanSpace ℝ n => networkQ X₁ V (WithLp.ofLp y) -
        networkQ X₂ V (WithLp.ofLp y)) = quadForm A := by
      funext y; rw [hQ, quadForm]
    rw [this]
    exact (continuous_quadForm A).measurable
  rw [multivariateGaussian, Measure.map_map hmeas (by fun_prop)]
  have hcomp : ((fun y : EuclideanSpace ℝ n => networkQ X₁ V (WithLp.ofLp y) -
      networkQ X₂ V (WithLp.ofLp y)) ∘
      fun x => WithLp.toLp 2 (X₁ *ᵥ β) + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt V) x) =
      quadForm P := funext hpt
  rw [hcomp, ← multivariateGaussian_zero_one]
  exact MetaAnalysis.multivariateGaussian_map_quadForm_of_idempotent hPt hPP hrank

/-- **The degrees of freedom are the difference of the ranks**: under the hypotheses of
`multivariateGaussian_map_qDiff`, `Q₁ - Q₂ ~ χ²` with `rank X₂ - rank X₁` degrees of freedom. -/
theorem multivariateGaussian_map_qDiff_rank (hV : V.PosDef) (hX₁ : Function.Injective X₁.mulVec)
    (hX₂ : Function.Injective X₂.mulVec) (hM : X₁ = X₂ * M) (β : p → ℝ) :
    (multivariateGaussian (WithLp.toLp 2 (X₁ *ᵥ β)) V).map
        (fun y => networkQ X₁ V (WithLp.ofLp y) - networkQ X₂ V (WithLp.ofLp y)) =
      chiSquared (X₂.rank - X₁.rank) := by
  rw [(rank_eq_card_iff_injective_mulVec X₁).2 hX₁, (rank_eq_card_iff_injective_mulVec X₂).2 hX₂]
  exact multivariateGaussian_map_qDiff hV hX₁ hX₂ hM β

end Law

/-! ### The additive model against the standard model -/

section Component

variable {E K Comp : Type*} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
  [Fintype Comp] [DecidableEq Comp]

/-- **The decomposition of the Q statistic of the additive model**: in a connected network,
`Q_a = Q_std + (X_red d̂ - X_a γ̂)ᵀ V⁻¹ (X_red d̂ - X_a γ̂)`, where `γ̂` is the value of
`glsEstimate` for `X_a`; it is the least squares estimate when `X_a` has full column rank
(`networkQ_le_glsObjective`). -/
theorem networkQ_componentDesign_eq_add {tail head : E → K} {C : Matrix K Comp ℝ}
    {V : Matrix E E ℝ} (hV : V.PosDef) (hG : (comparisonGraph tail head).Connected) (r : K)
    (y : E → ℝ) :
    networkQ (componentDesign tail head C) V y = networkQ (reducedDesign tail head r) V y +
      (reducedDesign tail head r *ᵥ glsEstimate (reducedDesign tail head r) V y -
          componentDesign tail head C *ᵥ glsEstimate (componentDesign tail head C) V y) ⬝ᵥ
        (V⁻¹ *ᵥ (reducedDesign tail head r *ᵥ glsEstimate (reducedDesign tail head r) V y -
          componentDesign tail head C *ᵥ glsEstimate (componentDesign tail head C) V y)) :=
  networkQ_eq_add_of_mul hV ((reducedDesign_injective_iff tail head r).2 hG)
    (componentDesign_eq_reducedDesign_mul tail head r C) y

/-- **The test of additivity**: in a connected network with an additive design of full column
rank, if the data follow the additive model, `y ~ N(X_a γ, V)`, then `Q_a - Q_std` has the
chi-square law with `(|K| - 1) - |Comp|` degrees of freedom, the rank of the standard design
minus the rank of the additive design. -/
theorem multivariateGaussian_map_qDiff_componentDesign {tail head : E → K}
    {C : Matrix K Comp ℝ} {V : Matrix E E ℝ} (hV : V.PosDef)
    (hG : (comparisonGraph tail head).Connected) (r : K)
    (hX : Function.Injective (componentDesign tail head C).mulVec) (γ : Comp → ℝ) :
    (multivariateGaussian (WithLp.toLp 2 (componentDesign tail head C *ᵥ γ)) V).map
        (fun y => networkQ (componentDesign tail head C) V (WithLp.ofLp y) -
          networkQ (reducedDesign tail head r) V (WithLp.ofLp y)) =
      chiSquared ((Fintype.card K - 1) - Fintype.card Comp) := by
  rw [multivariateGaussian_map_qDiff hV hX ((reducedDesign_injective_iff tail head r).2 hG)
    (componentDesign_eq_reducedDesign_mul tail head r C) γ]
  have hcard : Fintype.card {k // k ≠ r} = Fintype.card K - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [hcard]

end Component

end NetworkMetaAnalysis

end CausalInference
