/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ComponentDisconnected

/-!
# Component network meta-analysis: estimation

**Weighted least squares.** When the additive design `X_a = B C` has full column rank and the
covariance `V` of the comparisons is positive definite, the generalized least squares estimate
`γ̂ = (X_aᵀ V⁻¹ X_a)⁻¹ X_aᵀ V⁻¹ y` of the component effects induces the treatment estimates
`C γ̂`. In a linear model with the additive design these are unbiased for `C γ`
(`IsLinearModel.integral_treatmentEstimate`) with covariance `C (X_aᵀ V⁻¹ X_a)⁻¹ Cᵀ`
(`IsLinearModel.covMatrix_treatmentEstimate`), and for every linear function `w · θ` of the
treatment levels, `w · C γ̂` has the least variance among the linear unbiased estimators
(`IsLinearModel.variance_treatmentEstimate_le`, from `gauss_markov`).

**The additive model is more precise when additivity holds.** For a design `X` of full column
rank and a matrix `A` with `A X = M`, `A V Aᵀ - M (Xᵀ V⁻¹ X)⁻¹ Mᵀ = (A - M G) V (A - M G)ᵀ`
with `G` the generalized least squares matrix (`mul_mul_transpose_sub_eq_of_mul_eq`), so the
difference is positive semidefinite (`posSemidef_mul_mul_transpose_sub_of_mul_eq`). With
`X = X_a = X_red M` and `A` the least squares matrix of the standard model, the covariance of the
standard estimate of the basic parameters exceeds that of the additive estimate `M γ̂` by a
positive semidefinite matrix when the data follow the additive model
(`IsLinearModel.posSemidef_covMatrix_standard_sub_additive`).

**Bias when additivity fails.** If the data follow the standard model with basic parameters `d`,
the additive estimate `M γ̂` of the basic parameters has mean `M G_a X_red d`, so its bias is
`M G_a X_red d - d`; it is unbiased for `d` exactly when `d = M γ` for some `γ`, that is when
additivity holds (`IsLinearModel.integral_additiveEstimate_eq_iff`). A concrete network with an
interaction and its bias is in `ComponentExamples.lean`.

## Main results

* `IsLinearModel.integral_treatmentEstimate`, `IsLinearModel.covMatrix_treatmentEstimate`,
  `IsLinearModel.variance_treatmentEstimate_le`.
* `mul_mul_transpose_sub_eq_of_mul_eq`, `posSemidef_mul_mul_transpose_sub_of_mul_eq`,
  `IsLinearModel.posSemidef_covMatrix_standard_sub_additive`.
* `IsLinearModel.integral_additiveEstimate`, `IsLinearModel.integral_additiveEstimate_eq_iff`.

## References

* G. Rücker, M. Petropoulou and G. Schwarzer, *Network meta-analysis of multicomponent
  interventions*, Biometrical Journal 62 (2020).
* A. A. Veroniki, D. M. Wolfe, B. Hutton, G. Schwarzer, D. I. McIsaac, S. E. Straus, D. Jackson
  and A. C. Tricco, *Analysing complex interventions using component network meta-analysis*,
  BMJ 393 (2026).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory BiasAnalysis.MeasurementError

/-! ### A generalized Gauss-Markov decomposition -/

section Decomposition

variable {n p q : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
  {X : Matrix n p ℝ} {V : Matrix n n ℝ}

/-- **The Gauss-Markov decomposition for a linear target**: if `A X = M`, then
`A V Aᵀ - M (Xᵀ V⁻¹ X)⁻¹ Mᵀ = (A - M G) V (A - M G)ᵀ` for the generalized least squares
matrix `G`. -/
theorem mul_mul_transpose_sub_eq_of_mul_eq (hV : V.PosDef) (hX : Function.Injective X.mulVec)
    {A : Matrix q n ℝ} {M : Matrix q p ℝ} (hA : A * X = M) :
    A * V * Aᵀ - M * (Xᵀ * V⁻¹ * X)⁻¹ * Mᵀ =
      (A - M * glsMatrix X V) * V * (A - M * glsMatrix X V)ᵀ := by
  set G := glsMatrix X V
  set S := (Xᵀ * V⁻¹ * X)⁻¹
  have hVt : Vᵀ = V := transpose_eq_of_posDef hV
  have hSt : Sᵀ = S := by rw [transpose_nonsing_inv, transpose_gram_inv hV]
  have hVG : V * Gᵀ = X * S := mul_transpose_glsMatrix hV
  have hGX : G * X = 1 := glsMatrix_mul_self hV hX
  have hGVG : G * V * Gᵀ = S := glsMatrix_mul_mul_transpose hV hX
  have hAVG : A * V * Gᵀ = M * S := by rw [Matrix.mul_assoc, hVG, ← Matrix.mul_assoc, hA]
  have hGVA : G * V * Aᵀ = S * Mᵀ := by
    have : (A * V * Gᵀ)ᵀ = G * V * Aᵀ := by
      rw [transpose_mul, transpose_mul, transpose_transpose, hVt, Matrix.mul_assoc]
    rw [← this, hAVG, transpose_mul, hSt]
  have hexp : (A - M * G) * V * (A - M * G)ᵀ =
      A * V * Aᵀ - A * V * Gᵀ * Mᵀ - M * (G * V * Aᵀ) + M * (G * V * Gᵀ) * Mᵀ := by
    rw [transpose_sub, transpose_mul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hexp, hAVG, hGVA, hGVG]
  simp only [Matrix.mul_assoc]
  abel

/-- The covariance of a linear image `A γ̂` of the generalized least squares estimate:
`(A G) V (A G)ᵀ = A (Xᵀ V⁻¹ X)⁻¹ Aᵀ`. -/
theorem mul_glsMatrix_mul_mul_transpose (hV : V.PosDef) (hX : Function.Injective X.mulVec)
    (A : Matrix q p ℝ) :
    A * glsMatrix X V * V * (A * glsMatrix X V)ᵀ = A * (Xᵀ * V⁻¹ * X)⁻¹ * Aᵀ := by
  rw [transpose_mul, ← glsMatrix_mul_mul_transpose hV hX]
  simp only [Matrix.mul_assoc]

/-- **Gauss-Markov for a linear target**: for `A X = M`, `A V Aᵀ - M (Xᵀ V⁻¹ X)⁻¹ Mᵀ` is
positive semidefinite. -/
theorem posSemidef_mul_mul_transpose_sub_of_mul_eq (hV : V.PosDef)
    (hX : Function.Injective X.mulVec) {A : Matrix q n ℝ} {M : Matrix q p ℝ} (hA : A * X = M) :
    (A * V * Aᵀ - M * (Xᵀ * V⁻¹ * X)⁻¹ * Mᵀ).PosSemidef := by
  rw [mul_mul_transpose_sub_eq_of_mul_eq hV hX hA]
  simpa [conjTranspose_eq_transpose_of_trivial] using
    hV.posSemidef.mul_mul_conjTranspose_same (A - M * glsMatrix X V)

end Decomposition

/-! ### The treatment estimates of the additive model -/

namespace IsLinearModel

variable {E K Comp : Type*} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
  [Fintype Comp] [DecidableEq Comp] {Ω : Type*} [MeasurableSpace Ω]
  {P : (Comp → ℝ) → Measure Ω} {Y : E → Ω → ℝ} {tail head : E → K} {C : Matrix K Comp ℝ}
  {V : Matrix E E ℝ}

omit [Fintype K] [DecidableEq K] in
theorem treatmentEstimate_eq (C : Matrix K Comp ℝ) (X : Matrix E Comp ℝ) (V : Matrix E E ℝ)
    (y : E → ℝ) : C *ᵥ glsEstimate X V y = (C * glsMatrix X V) *ᵥ y := by
  rw [glsEstimate, mulVec_mulVec]

/-- **The treatment estimates are unbiased**: `E[C γ̂] = C γ`. -/
theorem integral_treatmentEstimate (h : IsLinearModel E P Y (componentDesign tail head C) V)
    (hV : V.PosDef) (hX : Function.Injective (componentDesign tail head C).mulVec)
    (γ : Comp → ℝ) (k : K) :
    ∫ ω, (C *ᵥ glsEstimate (componentDesign tail head C) V (fun i => Y i ω)) k ∂P γ =
      (C *ᵥ γ) k := by
  simp only [treatmentEstimate_eq]
  rw [h.integral_mulVec, Matrix.mul_assoc, glsMatrix_mul_self hV hX, Matrix.mul_one]

/-- **The covariance of the treatment estimates** is `C (X_aᵀ V⁻¹ X_a)⁻¹ Cᵀ`. -/
theorem covMatrix_treatmentEstimate (h : IsLinearModel E P Y (componentDesign tail head C) V)
    (hV : V.PosDef) (hX : Function.Injective (componentDesign tail head C).mulVec)
    (γ : Comp → ℝ) :
    covMatrix (P γ)
        (fun k ω => (C *ᵥ glsEstimate (componentDesign tail head C) V (fun i => Y i ω)) k) =
      C * ((componentDesign tail head C)ᵀ * V⁻¹ * componentDesign tail head C)⁻¹ * Cᵀ := by
  simp only [treatmentEstimate_eq]
  rw [h.covMatrix_mulVec, mul_glsMatrix_mul_mul_transpose hV hX]

/-- **The treatment estimates are best linear unbiased**: for treatment weights `w`, the estimate
`w · C γ̂` is unbiased for `w · C γ` with variance `(Cᵀ w)ᵀ (X_aᵀ V⁻¹ X_a)⁻¹ (Cᵀ w)`, and every
linear unbiased estimator `a · y` of `w · C γ` has at least this variance. -/
theorem variance_treatmentEstimate_le
    (h : IsLinearModel E P Y (componentDesign tail head C) V) (hV : V.PosDef)
    (hX : Function.Injective (componentDesign tail head C).mulVec) (w : K → ℝ) {a : E → ℝ}
    (ha : ∀ γ, ∫ ω, a ⬝ᵥ (fun i => Y i ω) ∂P γ = w ⬝ᵥ (C *ᵥ γ)) (γ : Comp → ℝ) :
    ∫ ω, w ⬝ᵥ (C *ᵥ glsEstimate (componentDesign tail head C) V (fun i => Y i ω)) ∂P γ =
        w ⬝ᵥ (C *ᵥ γ) ∧
      Var[fun ω => w ⬝ᵥ (C *ᵥ glsEstimate (componentDesign tail head C) V (fun i => Y i ω));
          P γ] =
        (Cᵀ *ᵥ w) ⬝ᵥ (((componentDesign tail head C)ᵀ * V⁻¹ * componentDesign tail head C)⁻¹ *ᵥ
          (Cᵀ *ᵥ w)) ∧
      (Cᵀ *ᵥ w) ⬝ᵥ (((componentDesign tail head C)ᵀ * V⁻¹ * componentDesign tail head C)⁻¹ *ᵥ
          (Cᵀ *ᵥ w)) ≤ Var[fun ω => a ⬝ᵥ (fun i => Y i ω); P γ] := by
  have hw : ∀ v : Comp → ℝ, w ⬝ᵥ (C *ᵥ v) = (Cᵀ *ᵥ w) ⬝ᵥ v := fun v => by
    rw [dotProduct_comm, mulVec_dotProduct_eq, dotProduct_comm]
  simp only [hw] at ha ⊢
  obtain ⟨h1, h2, h3, -⟩ := h.variance_dotProduct_ge hV hX (Cᵀ *ᵥ w) ha γ
  exact ⟨h1, h2, h3⟩

/-! ### Additive against standard estimates -/

variable {r : K}

/-- **When additivity holds the additive estimates are at least as precise as the standard
ones**: if the data follow the additive model, the covariance of the standard estimate of the
basic parameters minus the covariance of the additive estimate `M γ̂` is positive semidefinite,
where `M` is the component shift. -/
theorem posSemidef_covMatrix_standard_sub_additive
    (h : IsLinearModel E P Y (componentDesign tail head C) V) (hV : V.PosDef)
    (hG : (comparisonGraph tail head).Connected)
    (hX : Function.Injective (componentDesign tail head C).mulVec) (γ : Comp → ℝ) :
    (covMatrix (P γ) (fun k ω => glsEstimate (reducedDesign tail head r) V (fun i => Y i ω) k) -
      covMatrix (P γ) (fun k ω => (componentShift r C *ᵥ
        glsEstimate (componentDesign tail head C) V (fun i => Y i ω)) k)).PosSemidef := by
  have hXr : Function.Injective (reducedDesign tail head r).mulVec :=
    (reducedDesign_injective_iff tail head r).2 hG
  have hA : glsMatrix (reducedDesign tail head r) V * componentDesign tail head C =
      componentShift r C := by
    rw [componentDesign_eq_reducedDesign_mul tail head r, ← Matrix.mul_assoc,
      glsMatrix_mul_self hV hXr, Matrix.one_mul]
  have hcov₁ : covMatrix (P γ)
      (fun k ω => glsEstimate (reducedDesign tail head r) V (fun i => Y i ω) k) =
      glsMatrix (reducedDesign tail head r) V * V *
        (glsMatrix (reducedDesign tail head r) V)ᵀ := h.covMatrix_mulVec _ γ
  have hcov₂ : covMatrix (P γ) (fun k ω => (componentShift r C *ᵥ
      glsEstimate (componentDesign tail head C) V (fun i => Y i ω)) k) =
      componentShift r C * ((componentDesign tail head C)ᵀ * V⁻¹ *
        componentDesign tail head C)⁻¹ * (componentShift r C)ᵀ := by
    simp only [treatmentEstimate_eq]
    rw [h.covMatrix_mulVec, mul_glsMatrix_mul_mul_transpose hV hX]
  rw [hcov₁, hcov₂]
  exact posSemidef_mul_mul_transpose_sub_of_mul_eq hV hX hA

end IsLinearModel

/-! ### The bias of the additive estimate under the standard model -/

namespace IsLinearModel

variable {E K Comp : Type*} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
  [Fintype Comp] [DecidableEq Comp] {Ω : Type*} [MeasurableSpace Ω] {r : K}
  {P : ({k // k ≠ r} → ℝ) → Measure Ω} {Y : E → Ω → ℝ} {tail head : E → K}
  {C : Matrix K Comp ℝ} {V : Matrix E E ℝ}

/-- **The mean of the additive estimate under the standard model**: if the data follow the
standard model with basic parameters `d`, the additive estimate `M γ̂` of the basic parameters
has mean `M G_a X_red d`, so its bias is `M G_a X_red d - d`. -/
theorem integral_additiveEstimate (h : IsLinearModel E P Y (reducedDesign tail head r) V)
    (d : {k // k ≠ r} → ℝ) (k : {k // k ≠ r}) :
    ∫ ω, (componentShift r C *ᵥ glsEstimate (componentDesign tail head C) V
        (fun i => Y i ω)) k ∂P d =
      ((componentShift r C * glsMatrix (componentDesign tail head C) V *
        reducedDesign tail head r) *ᵥ d) k := by
  simp only [treatmentEstimate_eq]
  rw [h.integral_mulVec]

/-- **The additive estimate is unbiased exactly under additivity**: under the standard model,
the additive estimate `M γ̂` is unbiased for the basic parameters `d` exactly when `d = M γ` for
some component effects `γ`. -/
theorem integral_additiveEstimate_eq_iff (h : IsLinearModel E P Y (reducedDesign tail head r) V)
    (hV : V.PosDef) (hX : Function.Injective (componentDesign tail head C).mulVec)
    (d : {k // k ≠ r} → ℝ) :
    (∀ k, ∫ ω, (componentShift r C *ᵥ glsEstimate (componentDesign tail head C) V
        (fun i => Y i ω)) k ∂P d = d k) ↔ ∃ γ, d = componentShift r C *ᵥ γ := by
  simp only [h.integral_additiveEstimate]
  constructor
  · intro hd
    refine ⟨(glsMatrix (componentDesign tail head C) V * reducedDesign tail head r) *ᵥ d,
      funext fun k => ?_⟩
    rw [← hd k, mulVec_mulVec, Matrix.mul_assoc]
  · rintro ⟨γ, rfl⟩ k
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      ← componentDesign_eq_reducedDesign_mul tail head r, glsMatrix_mul_self hV hX,
      Matrix.mul_one]

end IsLinearModel

end NetworkMetaAnalysis

end CausalInference
