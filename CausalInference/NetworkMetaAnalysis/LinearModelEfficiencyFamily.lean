/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.LinearModelEfficiency
public import CausalInference.Estimation.CramerRaoVector

/-!
# Score and Fisher information of the Gaussian linear model

The Gaussian linear model with known variance, `y ~ ⊗ᵢ N((X β)ᵢ, σ²)` with `β ∈ ℝ^q`
(`gaussianLinearFamily`), is a dominated family with a vector parameter. This file computes its
score and Fisher information and identifies the variance bound of
`le_variance_of_integral_eq_dotProduct` with the Cramér-Rao bound of the family.

* **The score** (`scoreVec_gaussianLinearFamily`) is `s(β; y) = Xᵀ (y - X β) / σ²`: along every
  coordinate line, the derivative of the likelihood is the likelihood times this score
  (`hasDerivAt_density_update`).
* **The Fisher information** (`fisherInfoMatrix_gaussianLinearFamily`) is `I(β) = Xᵀ X / σ²`, for
  every design `X`; the covariance of `Xᵀ (y - X β)` is `σ² Xᵀ X`.
* **The Cramér-Rao bound without interchange** (`cramer_rao_gradient_gaussianLinearFamily`): for
  `X` of full column rank and every `T` unbiased for `cᵀ β` and square integrable at `β`, the
  gradient of the mean is `c` and `∇g(β)ᵀ I(β)⁻¹ ∇g(β) = σ² cᵀ (Xᵀ X)⁻¹ c ≤ Var_β(T)`. This is the
  conclusion of `ParametricFamily.cramer_rao_gradient`, here with no hypothesis on the
  differentiation of the mean of `T` under the integral sign.

## Main results

* `hasDerivAt_density_update`, `scoreVec_gaussianLinearFamily`,
  `fisherInfoMatrix_gaussianLinearFamily`, `gradMean_gaussianLinearFamily`,
  `cramer_rao_gradient_gaussianLinearFamily`.

## References

* C. R. Rao, *Linear Statistical Inference and Its Applications*, second edition, Wiley (1973).
* E. L. Lehmann and G. Casella, *Theory of Point Estimation*, second edition, Springer (1998).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory Filter Topology

variable {n : Type*} [Fintype n] {q : ℕ} {X : Matrix n (Fin q) ℝ} {σ2 : ℝ}

/-- Moving one coordinate: `β` with `β_j := t` is `β + (t - β_j) e_j`. -/
theorem update_eq_add_smul_single (β : Fin q → ℝ) (j : Fin q) (t : ℝ) :
    Function.update β j t = β + (t - β j) • Pi.single j 1 := by
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

/-- **The least squares objective along a coordinate line**: with `r = y - X β`,
`‖y - X (β with β_j := t)‖² = ‖r‖² - 2 (t - β_j) (Xᵀ r)_j + (t - β_j)² ‖X e_j‖²`. -/
theorem glsObjective_update [DecidableEq n] (y : n → ℝ) (β : Fin q → ℝ) (j : Fin q) (t : ℝ) :
    glsObjective X 1 y (Function.update β j t) =
      (y - X *ᵥ β) ⬝ᵥ (y - X *ᵥ β) - 2 * (t - β j) * (Xᵀ *ᵥ (y - X *ᵥ β)) j +
        (t - β j) ^ 2 * ((X *ᵥ Pi.single j 1) ⬝ᵥ (X *ᵥ Pi.single j 1)) := by
  set r := y - X *ᵥ β
  set u := X *ᵥ Pi.single j 1
  have hur : u ⬝ᵥ r = (Xᵀ *ᵥ r) j := by
    rw [mulVec_dotProduct_eq, single_one_dotProduct]
  have hy : y - X *ᵥ Function.update β j t = r - (t - β j) • u := by
    rw [update_eq_add_smul_single, mulVec_add, mulVec_smul]
    simp only [r, u]
    abel
  rw [glsObjective_one, hy]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm r u, hur]
  ring

/-- **The derivative of the likelihood along a coordinate line**: for `σ² > 0`,
`∂_j f(y; β) = f(y; β) (Xᵀ (y - X β))_j / σ²`. -/
theorem hasDerivAt_density_update (hσ : 0 < σ2) (β : Fin q → ℝ) (y : n → ℝ) (j : Fin q) :
    HasDerivAt (fun t => (gaussianLinearFamily X hσ).density (Function.update β j t) y)
      ((gaussianLinearFamily X hσ).density β y * ((Xᵀ *ᵥ (y - X *ᵥ β)) j / σ2)) (β j) := by
  classical
  set C := (√(2 * Real.pi * σ2))⁻¹ ^ Fintype.card n
  have hf : ∀ b, (gaussianLinearFamily X hσ).density b y =
      C * Real.exp (-glsObjective X 1 y b / (2 * σ2)) := fun b => gaussianLik_eq X y b hσ
  have h1 : HasDerivAt (fun t : ℝ => t - β j) 1 (β j) := (hasDerivAt_id _).sub_const _
  have hQ : HasDerivAt (fun t => glsObjective X 1 y (Function.update β j t))
      (-(2 * (Xᵀ *ᵥ (y - X *ᵥ β)) j)) (β j) := by
    have h := (((h1.const_mul 2).mul_const ((Xᵀ *ᵥ (y - X *ᵥ β)) j)).const_sub
      ((y - X *ᵥ β) ⬝ᵥ (y - X *ᵥ β))).add
      ((h1.pow 2).mul_const ((X *ᵥ Pi.single j 1) ⬝ᵥ (X *ᵥ Pi.single j 1)))
    convert h using 1
    · funext t
      rw [glsObjective_update]
      simp only [Pi.add_apply, Pi.pow_apply]
    · simp
  have hE := ((hQ.neg.div_const (2 * σ2)).exp).const_mul C
  simp only [hf]
  convert hE using 1
  rw [Pi.neg_apply, Function.update_eq_self]
  field_simp

/-- **The score of the Gaussian linear model** is `s(β; y) = Xᵀ (y - X β) / σ²`. -/
theorem scoreVec_gaussianLinearFamily (hσ : 0 < σ2) (β : Fin q → ℝ) (y : n → ℝ) :
    (gaussianLinearFamily X hσ).scoreVec β y = σ2⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β)) := by
  classical
  funext j
  have hpos := gaussianLinearFamily_density_pos (X := X) hσ β y
  simp only [ParametricFamily.scoreVec, ParametricFamily.partialDeriv,
    (hasDerivAt_density_update hσ β y j).deriv, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- **The Fisher information of the Gaussian linear model** is `I(β) = Xᵀ X / σ²`, for every
design `X` and `σ² > 0`. Proof: `I(β)_{jk} = σ⁻⁴ E[(Xᵀ r)_j (Xᵀ r)_k]` with `r = y - X β`, and the
covariance matrix of `Xᵀ y` is `Xᵀ (σ² I) X`. -/
theorem fisherInfoMatrix_gaussianLinearFamily (hσ : 0 < σ2) (β : Fin q → ℝ) :
    (gaussianLinearFamily X hσ).fisherInfoMatrix β = σ2⁻¹ • (Xᵀ * X) := by
  classical
  have h := isLinearModel_pi_gaussian X (v := fun _ => σ2) fun _ => hσ
  rw [← smul_one_eq_diagonal] at h
  have hcov := h.covMatrix_mulVec Xᵀ β
  have hmean : ∀ k, ∫ y, (Xᵀ *ᵥ fun i => y i) k
      ∂Measure.pi (fun i => gaussianReal ((X *ᵥ β) i) σ2.toNNReal) = ((Xᵀ * X) *ᵥ β) k :=
    fun k => h.integral_mulVec Xᵀ β k
  ext j k
  have hjk := congrFun (congrFun hcov j) k
  simp only [BiasAnalysis.MeasurementError.covMatrix, Matrix.of_apply, covariance, hmean] at hjk
  simp only [ParametricFamily.fisherInfoMatrix, Matrix.of_apply, scoreVec_gaussianLinearFamily,
    gaussianLinearFamily_law, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  have e : ∀ y : n → ℝ, σ2⁻¹ * (Xᵀ *ᵥ (y - X *ᵥ β)) j * (σ2⁻¹ * (Xᵀ *ᵥ (y - X *ᵥ β)) k) =
      (σ2⁻¹ * σ2⁻¹) * (((Xᵀ *ᵥ fun i => y i) j - ((Xᵀ * X) *ᵥ β) j) *
        ((Xᵀ *ᵥ fun i => y i) k - ((Xᵀ * X) *ᵥ β) k)) := fun y => by
    rw [mulVec_sub, ← mulVec_mulVec]
    simp only [Pi.sub_apply]
    ring
  simp only [e, integral_const_mul, hjk]
  rw [transpose_transpose, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul]
  field_simp

/-- **The gradient of the mean of an unbiased estimator**: if `E_β'[T] = cᵀ β'` for every `β'`,
then `∇g(β) = c`. -/
theorem gradMean_gaussianLinearFamily (hσ : 0 < σ2) {c : Fin q → ℝ} {T : (n → ℝ) → ℝ}
    (hunb : ∀ β', (gaussianLinearFamily X hσ).mean T β' = c ⬝ᵥ β') (β : Fin q → ℝ) :
    (gaussianLinearFamily X hσ).gradMean T β = c := by
  funext j
  simp only [ParametricFamily.gradMean, hunb]
  have hd : HasDerivAt (fun t => c ⬝ᵥ Function.update β j t) (c j) (β j) := by
    have h := ((hasDerivAt_id (β j)).sub_const (β j)).const_mul (c j) |>.const_add (c ⬝ᵥ β)
    convert h using 1
    · funext t
      rw [update_eq_add_smul_single, dotProduct_add, dotProduct_smul, dotProduct_single_one,
        smul_eq_mul, id]
      ring
    · ring
  exact hd.deriv

/-- **The Cramér-Rao bound of the Gaussian linear model, with no interchange hypothesis**: for
`X` of full column rank, `σ² > 0`, and every `T` unbiased for `cᵀ β` at every `β` and square
integrable at `β`, `∇g(β)ᵀ I(β)⁻¹ ∇g(β) = σ² cᵀ (Xᵀ X)⁻¹ c ≤ Var_β(T)`, where `g(β) = E_β[T]` and
`I(β)` is the Fisher information matrix of `gaussianLinearFamily`. -/
theorem cramer_rao_gradient_gaussianLinearFamily
    (hX : Function.Injective X.mulVec) (hσ : 0 < σ2) {c : Fin q → ℝ} {T : (n → ℝ) → ℝ}
    (hunb : ∀ β', (gaussianLinearFamily X hσ).mean T β' = c ⬝ᵥ β') (β : Fin q → ℝ)
    (hT : MemLp T 2 ((gaussianLinearFamily X hσ).law β)) :
    (gaussianLinearFamily X hσ).gradMean T β ⬝ᵥ
        (((gaussianLinearFamily X hσ).fisherInfoMatrix β)⁻¹ *ᵥ
          (gaussianLinearFamily X hσ).gradMean T β) = σ2 * (c ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ c)) ∧
      σ2 * (c ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ c)) ≤ Var[T; (gaussianLinearFamily X hσ).law β] := by
  classical
  refine ⟨?_, ?_⟩
  · rw [gradMean_gaussianLinearFamily hσ hunb, fisherInfoMatrix_gaussianLinearFamily hσ,
      inv_smul_of_ne_zero (inv_ne_zero hσ.ne'), inv_inv, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  · rw [gaussianLinearFamily_law] at hT ⊢
    refine le_variance_of_integral_eq_dotProduct hX hσ (fun β' => ?_) β hT
    rw [← gaussianLinearFamily_law hσ]
    exact hunb β'

end NetworkMetaAnalysis

end CausalInference
