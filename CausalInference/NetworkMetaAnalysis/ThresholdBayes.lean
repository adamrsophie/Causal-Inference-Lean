/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ThresholdInfluence
public import CausalInference.MetaAnalysis.Conjugacy

/-!
# Influence with a normal prior: the penalized estimate

With a normal prior `N(m₀, P₀⁻¹)` on the parameters of the linear model `y ~ N(X β, V)`, the
estimate used for a decision is the minimizer of the generalized least squares objective plus
the prior penalty,
`(y - X β)ᵀ V⁻¹ (y - X β) + (β - m₀)ᵀ P₀ (β - m₀)` (`penalizedObjective`), namely
`β̃(y) = (Xᵀ V⁻¹ X + P₀)⁻¹ (Xᵀ V⁻¹ y + P₀ m₀)` (`penalizedEstimate`). It is affine in the data
with linear part `H = (Xᵀ V⁻¹ X + P₀)⁻¹ Xᵀ V⁻¹` (`penalizedMatrix`), so the threshold analysis of
`ThresholdDecision.lean` applies with the influence columns of `H` (Phillippo et al. 2018).

For the common effect model with one parameter, `X` a column of ones, `V = diag(s)`,
`P₀ = 1 / σ₀²`, the penalized estimate is `posteriorMean` of the conjugate normal model of
`MetaAnalysis/Conjugacy.lean` (`penalizedEstimate_ones_eq_posteriorMean`). For a general design
this file works with the estimate and its objective only.

## Main definitions

* `penalizedMatrix X V P₀`, `penalizedEstimate X V P₀ m₀ y`, `penalizedObjective X V P₀ m₀ y`.

## Main results

* `penalizedEstimate_eq_affine`: `β̃(y) = H y + (Xᵀ V⁻¹ X + P₀)⁻¹ P₀ m₀`.
* `penalizedEstimate_add_smul_single`, `penalizedEstimate_add_perturbation`,
  `isBest_penalizedEstimate_iff`: moving data point `m` by `β` moves the estimate by `β` times
  column `m` of `H`, and the recommendation is unchanged exactly on the invariant set.
* `penalizedEstimate_zero`, `penalizedMatrix_zero`: with `P₀ = 0` they are `glsEstimate` and
  `glsMatrix`.
* `penalizedObjective_eq_add`, `penalizedObjective_le`: completing the square; for
  `Xᵀ V⁻¹ X + P₀` positive definite (`posDef_gram_add`) the penalized estimate is the unique
  minimizer.
* `penalizedEstimate_ones_eq_posteriorMean`: the bridge to the scalar posterior mean.

## References

* D. M. Phillippo, S. Dias, A. E. Ades, V. Didelez and N. J. Welton, *Sensitivity of treatment
  recommendations to bias in network meta-analysis*, Journal of the Royal Statistical Society
  Series A 181 (2018).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix

section Penalized

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
  (X : Matrix n p ℝ) (V : Matrix n n ℝ) (P0 : Matrix p p ℝ)

/-- The **influence matrix with a prior**: `H = (Xᵀ V⁻¹ X + P₀)⁻¹ Xᵀ V⁻¹`. -/
noncomputable def penalizedMatrix : Matrix p n ℝ := (Xᵀ * V⁻¹ * X + P0)⁻¹ * Xᵀ * V⁻¹

/-- The **penalized estimate** `(Xᵀ V⁻¹ X + P₀)⁻¹ (Xᵀ V⁻¹ y + P₀ m₀)`. -/
noncomputable def penalizedEstimate (m0 : p → ℝ) (y : n → ℝ) : p → ℝ :=
  (Xᵀ * V⁻¹ * X + P0)⁻¹ *ᵥ (Xᵀ *ᵥ (V⁻¹ *ᵥ y) + P0 *ᵥ m0)

/-- The **penalized objective** `(y - X β)ᵀ V⁻¹ (y - X β) + (β - m₀)ᵀ P₀ (β - m₀)`. -/
noncomputable def penalizedObjective (m0 : p → ℝ) (y : n → ℝ) (β : p → ℝ) : ℝ :=
  glsObjective X V y β + (β - m0) ⬝ᵥ (P0 *ᵥ (β - m0))

/-- **The penalized estimate is affine in the data**, with linear part `penalizedMatrix`. -/
theorem penalizedEstimate_eq_affine (m0 : p → ℝ) (y : n → ℝ) :
    penalizedEstimate X V P0 m0 y =
      penalizedMatrix X V P0 *ᵥ y + (Xᵀ * V⁻¹ * X + P0)⁻¹ *ᵥ (P0 *ᵥ m0) := by
  simp only [penalizedEstimate, penalizedMatrix, mulVec_add, mulVec_mulVec, Matrix.mul_assoc]

/-- **Moving one data point with a prior.** If data point `m` moves by `β`, the penalized
estimate moves by `β` times column `m` of `H`. -/
theorem penalizedEstimate_add_smul_single (m0 : p → ℝ) (y : n → ℝ) (m : n) (β : ℝ) :
    penalizedEstimate X V P0 m0 (y + β • Pi.single m 1) =
      penalizedEstimate X V P0 m0 y + β • fun j => penalizedMatrix X V P0 j m := by
  rw [penalizedEstimate_eq_affine, penalizedEstimate_eq_affine, mulVec_add, mulVec_smul,
    mulVec_single_one]
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, col_apply]
  ring

/-- **A perturbation vector moves the penalized estimate by `H δ`.** -/
theorem penalizedEstimate_add_perturbation (m0 : p → ℝ) (y δ : n → ℝ) :
    penalizedEstimate X V P0 m0 (y + δ) =
      penalizedEstimate X V P0 m0 y + penalizedMatrix X V P0 *ᵥ δ := by
  rw [penalizedEstimate_eq_affine, penalizedEstimate_eq_affine, mulVec_add]
  abel

/-- **The recommendation with a prior.** `k` stays strictly best after the move `β` of data point
`m` exactly when `β` lies in the invariant set of column `m` of `H`. -/
theorem isBest_penalizedEstimate_iff (m0 : p → ℝ) (y : n → ℝ) (m : n) (k : p) (β : ℝ) :
    IsBest (penalizedEstimate X V P0 m0 (y + β • Pi.single m 1)) k ↔
      β ∈ decisionInvariantSet (penalizedEstimate X V P0 m0 y)
        (fun j => penalizedMatrix X V P0 j m) k := by
  rw [penalizedEstimate_add_smul_single]
  rfl

/-- With no prior precision the influence matrix is the generalized least squares matrix. -/
theorem penalizedMatrix_zero : penalizedMatrix X V 0 = glsMatrix X V := by
  simp [penalizedMatrix, glsMatrix]

/-- With no prior precision the penalized estimate is the generalized least squares
estimate. -/
theorem penalizedEstimate_zero (m0 : p → ℝ) (y : n → ℝ) :
    penalizedEstimate X V 0 m0 y = glsEstimate X V y := by
  simp [penalizedEstimate, glsEstimate, glsMatrix, mulVec_mulVec, Matrix.mul_assoc]

variable {X V P0}

/-- **The normal equations with a prior**: `(Xᵀ V⁻¹ X + P₀) β̃ = Xᵀ V⁻¹ y + P₀ m₀`. -/
theorem gram_add_mulVec_penalizedEstimate (hM : IsUnit (Xᵀ * V⁻¹ * X + P0)) (m0 : p → ℝ)
    (y : n → ℝ) :
    (Xᵀ * V⁻¹ * X + P0) *ᵥ penalizedEstimate X V P0 m0 y = Xᵀ *ᵥ (V⁻¹ *ᵥ y) + P0 *ᵥ m0 := by
  rw [penalizedEstimate, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hM),
    one_mulVec]

/-- A solution of the normal equations with a prior is the penalized estimate. -/
theorem penalizedEstimate_eq_of_normal (hM : IsUnit (Xᵀ * V⁻¹ * X + P0)) {m0 : p → ℝ}
    {y : n → ℝ} {b : p → ℝ} (hb : (Xᵀ * V⁻¹ * X + P0) *ᵥ b = Xᵀ *ᵥ (V⁻¹ *ᵥ y) + P0 *ᵥ m0) :
    penalizedEstimate X V P0 m0 y = b := by
  rw [penalizedEstimate, ← hb, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hM),
    one_mulVec]

omit [Fintype p] [DecidableEq p] in
/-- For `V` and `P₀` positive definite, `Xᵀ V⁻¹ X + P₀` is positive definite, whatever the rank
of `X`. -/
theorem posDef_gram_add (hV : V.PosDef) (hP : P0.PosDef) : (Xᵀ * V⁻¹ * X + P0).PosDef := by
  have h : (Xᵀ * V⁻¹ * X).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hV.inv.posSemidef.conjTranspose_mul_mul_same X
  exact PosDef.posSemidef_add h hP

/-- **Completing the square with a prior.** For `V` positive definite, `P₀` symmetric and
`Xᵀ V⁻¹ X + P₀` invertible, the penalized objective at `β` is its value at `β̃` plus
`(β - β̃)ᵀ (Xᵀ V⁻¹ X + P₀) (β - β̃)`. -/
theorem penalizedObjective_eq_add (hV : V.PosDef) (hP : P0ᵀ = P0)
    (hM : IsUnit (Xᵀ * V⁻¹ * X + P0)) (m0 : p → ℝ) (y : n → ℝ) (β : p → ℝ) :
    penalizedObjective X V P0 m0 y β =
      penalizedObjective X V P0 m0 y (penalizedEstimate X V P0 m0 y) +
        (β - penalizedEstimate X V P0 m0 y) ⬝ᵥ
          ((Xᵀ * V⁻¹ * X + P0) *ᵥ (β - penalizedEstimate X V P0 m0 y)) := by
  set b := penalizedEstimate X V P0 m0 y
  have hW : (V⁻¹)ᵀ = V⁻¹ := transpose_eq_of_posDef hV.inv
  have hn := gram_add_mulVec_penalizedEstimate hM m0 y
  -- the cross terms vanish by the normal equations
  have hsymm : ∀ u w : p → ℝ, u ⬝ᵥ (P0 *ᵥ w) = w ⬝ᵥ (P0 *ᵥ u) := fun u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP, dotProduct_comm]
  have hsymmV : ∀ u w : n → ℝ, u ⬝ᵥ (V⁻¹ *ᵥ w) = w ⬝ᵥ (V⁻¹ *ᵥ u) := fun u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hW, dotProduct_comm]
  have hXt : ∀ (u : p → ℝ) (w : n → ℝ), (X *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (Xᵀ *ᵥ w) := fun u w =>
    mulVec_dotProduct_eq X u w
  have hG : ∀ u : p → ℝ, (X *ᵥ u) ⬝ᵥ (V⁻¹ *ᵥ (X *ᵥ u)) = u ⬝ᵥ ((Xᵀ * V⁻¹ * X) *ᵥ u) :=
    fun u => (dotProduct_transpose_mul_mul_mulVec X V⁻¹ u).symm
  have hcross : Xᵀ *ᵥ (V⁻¹ *ᵥ (y - X *ᵥ b)) = P0 *ᵥ (b - m0) := by
    have e : Xᵀ *ᵥ (V⁻¹ *ᵥ (y - X *ᵥ b)) = Xᵀ *ᵥ (V⁻¹ *ᵥ y) - (Xᵀ * V⁻¹ * X) *ᵥ b := by
      rw [mulVec_sub, mulVec_sub]; simp only [mulVec_mulVec, Matrix.mul_assoc]
    have e2 : (Xᵀ * V⁻¹ * X) *ᵥ b + P0 *ᵥ b = Xᵀ *ᵥ (V⁻¹ *ᵥ y) + P0 *ᵥ m0 := by
      rw [← add_mulVec]; exact hn
    rw [e, mulVec_sub]
    funext i
    have := congrFun e2 i
    simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
    linarith
  unfold penalizedObjective glsObjective
  rw [show y - X *ᵥ β = (y - X *ᵥ b) - X *ᵥ (β - b) by rw [mulVec_sub]; abel,
    show β - m0 = (b - m0) + (β - b) by abel]
  have h1 : (X *ᵥ (β - b)) ⬝ᵥ (V⁻¹ *ᵥ (y - X *ᵥ b)) = (β - b) ⬝ᵥ (P0 *ᵥ (b - m0)) := by
    rw [hXt, hcross]
  have h2 : (y - X *ᵥ b) ⬝ᵥ (V⁻¹ *ᵥ (X *ᵥ (β - b))) = (β - b) ⬝ᵥ (P0 *ᵥ (b - m0)) := by
    rw [hsymmV, h1]
  have h3 := hG (β - b)
  have h4 : (b - m0) ⬝ᵥ (P0 *ᵥ (β - b)) = (β - b) ⬝ᵥ (P0 *ᵥ (b - m0)) := hsymm _ _
  rw [add_mulVec]
  generalize X *ᵥ (β - b) = xu at h1 h2 h3 ⊢
  generalize y - X *ᵥ b = r at h1 h2 ⊢
  generalize β - b = u at h1 h2 h3 h4 ⊢
  generalize b - m0 = w at h1 h2 h4 ⊢
  simp only [mulVec_sub, mulVec_add, dotProduct_sub, sub_dotProduct, dotProduct_add,
    add_dotProduct]
  rw [h1, h2, h3, h4]
  ring

/-- **The penalized estimate is the unique minimizer** of the penalized objective when `V` is
positive definite, `P₀` symmetric and `Xᵀ V⁻¹ X + P₀` positive definite (for instance `P₀`
positive definite, `posDef_gram_add`). -/
theorem penalizedObjective_le (hV : V.PosDef) (hP : P0ᵀ = P0)
    (hM : (Xᵀ * V⁻¹ * X + P0).PosDef) (m0 : p → ℝ) (y : n → ℝ) (β : p → ℝ) :
    penalizedObjective X V P0 m0 y (penalizedEstimate X V P0 m0 y) ≤
        penalizedObjective X V P0 m0 y β ∧
      (penalizedObjective X V P0 m0 y β =
          penalizedObjective X V P0 m0 y (penalizedEstimate X V P0 m0 y) ↔
        β = penalizedEstimate X V P0 m0 y) := by
  rw [penalizedObjective_eq_add hV hP hM.isUnit m0 y β]
  have h0 := hM.posSemidef.dotProduct_mulVec_nonneg (β - penalizedEstimate X V P0 m0 y)
  rw [star_trivial] at h0
  refine ⟨by linarith, ⟨fun h => ?_, fun h => by rw [h, sub_self]; simp⟩⟩
  by_contra hne
  have := hM.dotProduct_mulVec_pos (sub_ne_zero.2 hne)
  rw [star_trivial] at this
  linarith

end Penalized

/-! ### The common effect model -/

section Ones

open MetaAnalysis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **The bridge to the conjugate normal model.** With `X` a column of ones, `V = diag(s)`,
`sᵢ > 0`, prior precision `1 / σ₀²` and prior mean `θ₀`, the penalized estimate is the
posterior mean `posteriorMean θ₀ σ₀² s y` of `MetaAnalysis/Conjugacy.lean`. -/
theorem penalizedEstimate_ones_eq_posteriorMean {θ0 σ02 : ℝ} (hσ0 : 0 < σ02) {s : ι → ℝ}
    (hs : ∀ i, 0 < s i) (y : ι → ℝ) :
    penalizedEstimate (Matrix.of fun (_ : ι) (_ : Unit) => (1 : ℝ)) (diagonal s)
        (Matrix.of fun _ _ => 1 / σ02) (fun _ => θ0) y =
      fun _ => posteriorMean θ0 σ02 s y := by
  have hinv := inv_diagonal_eq (fun i => (hs i).ne')
  have hW := sum_ivWeight_pos hs
  have hA := posteriorPrecision_pos hσ0 hs
  have hgram : ((Matrix.of fun (_ : ι) (_ : Unit) => (1 : ℝ))ᵀ * (diagonal s)⁻¹ *
      (Matrix.of fun (_ : ι) (_ : Unit) => (1 : ℝ)) + Matrix.of fun _ _ => 1 / σ02) =
      Matrix.of fun _ _ => posteriorPrecision σ02 s := by
    ext u v
    rw [hinv]
    simp [Matrix.mul_apply, diagonal_apply, posteriorPrecision, ivWeight, add_comm]
  have hunit : IsUnit ((Matrix.of fun (_ : ι) (_ : Unit) => (1 : ℝ))ᵀ * (diagonal s)⁻¹ *
      (Matrix.of fun (_ : ι) (_ : Unit) => (1 : ℝ)) + Matrix.of fun _ _ => 1 / σ02) := by
    rw [hgram, isUnit_iff_isUnit_det, det_unique]
    exact (isUnit_iff_ne_zero).2 hA.ne'
  refine penalizedEstimate_eq_of_normal hunit ?_
  rw [hgram]
  ext u
  have hsum : (∑ i, ivWeight s i) * ivwEstimate s y = ∑ i, ivWeight s i * y i := by
    rw [ivwEstimate_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  simp only [mulVec, dotProduct, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton,
    Pi.add_apply, transpose_apply, hinv, diagonal_apply]
  rw [posteriorMean, mul_div_cancel₀ _ hA.ne', hsum]
  simp [ivWeight, Finset.sum_ite_eq, div_eq_mul_inv, add_comm, mul_comm]

end Ones

end NetworkMetaAnalysis

end CausalInference
