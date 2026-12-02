/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.RepeatedMeasures

/-!
# Repeated measurements: numerical instances

One contrast measured at two time points: design `X = (1, 1)ᵀ`, working covariance
`D = diag(1, 2)` (the squared standard errors), true covariance `V± = [[1, ±1/2], [±1/2, 2]]`.
The working estimate is `A_D y = (2/3) y₁ + (1/3) y₂` with naive variance `2/3`.

## Main definitions

* `X`, `D`, `V s`: the design, the working covariance and the true covariance.

## Main results

* `wls_instance`: `A_D = (2/3, 1/3)` and the naive variance is `2/3`.
* `naive_under_instance`: with correlation `+1/2` the true variance is `8/9 > 2/3`.
* `naive_over_instance`: with correlation `-1/2` the true variance is `4/9 < 2/3`. So the naive
  variance errs in either direction.
* `gls_instance`: with correlation `+1/2` the generalized least squares variance is `7/8 < 8/9`,
  and the working estimate is not the generalized least squares estimate.
* `ols_instance`: ordinary least squares `(1/2, 1/2)` has true variance `1` against `7/8` for
  generalized least squares, with correlation `+1/2`.
* `mvn_instance`: data `(1, 4)` and covariance `D`: the likelihood is maximized at `2`.
* `model_instance`: in any linear model with covariance `V₊` the working estimate is unbiased
  with variance `8/9`.
* `nested_instance`, `binned_instance`, `not_additive_instance`, `weighted_instance`.

## References

* H. A. Dakin et al., Statistics in Medicine 30 (2011).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

namespace CausalInference

namespace NetworkMetaAnalysis

namespace RepeatedMeasuresExamples

open RepeatedMeasures BiasAnalysis.MeasurementError

/-- A symmetric `2 × 2` matrix with `a > 0` and `a c > b²` is positive definite. -/
theorem posDef_symm_two {a b c : ℝ} (ha : 0 < a) (hdet : b ^ 2 < a * c) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    by_cases h1 : x 1 = 0
    · have h0 : x 0 ≠ 0 := fun h0 => hx (by ext i; fin_cases i <;> simp [h0, h1])
      rw [h1]
      have := pow_pos (abs_pos.2 h0) 2
      rw [sq_abs] at this
      nlinarith
    · have hpos : 0 < (a * c - b ^ 2) * x 1 ^ 2 := mul_pos (by linarith) (by positivity)
      nlinarith [sq_nonneg (a * x 0 + b * x 1)]

/-- The design: one contrast, two time points. -/
def X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ => 1

/-- The working covariance. -/
def D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]

/-- The true covariance with correlation of sign `s`. -/
noncomputable def V (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, s / 2; s / 2, 2]

theorem D_posDef : D.PosDef := posDef_symm_two one_pos (by norm_num)

theorem V_posDef {s : ℝ} (hs : s ^ 2 = 1) : (V s).PosDef :=
  posDef_symm_two one_pos (by nlinarith)

theorem X_injective : Function.Injective X.mulVec := by
  intro u v h
  ext i; fin_cases i
  simpa [X, mulVec, dotProduct] using congrFun h 0

theorem D_inv : D⁻¹ = !![1, 0; 0, 1 / 2] :=
  inv_eq_left_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [D])

theorem gram_D_inv : (Xᵀ * D⁻¹ * X)⁻¹ = !![2 / 3] := by
  rw [D_inv]
  refine inv_eq_left_inv ?_
  ext i j; fin_cases i; fin_cases j
  simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

theorem wls_instance :
    glsMatrix X D = !![2 / 3, 1 / 3] ∧ (Xᵀ * D⁻¹ * X)⁻¹ = !![2 / 3] := by
  refine ⟨?_, gram_D_inv⟩
  rw [glsMatrix, gram_D_inv, D_inv]
  ext i j; fin_cases i; fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

theorem wls_variance (s : ℝ) :
    glsMatrix X D * V s * (glsMatrix X D)ᵀ = !![(6 + 2 * s) / 9] := by
  rw [wls_instance.1]
  ext i j; fin_cases i; fin_cases j
  simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem naive_under_instance :
    glsMatrix X D * V 1 * (glsMatrix X D)ᵀ = !![8 / 9] ∧
      (Xᵀ * D⁻¹ * X)⁻¹ + glsMatrix X D * (V 1 - D) * (glsMatrix X D)ᵀ = !![8 / 9] ∧
      (2 / 3 : ℝ) < 8 / 9 := by
  have h := wls_variance 1
  norm_num at h
  exact ⟨h, by rw [← wls_mul_mul_transpose_eq D_posDef X_injective, h], by norm_num⟩

theorem naive_over_instance :
    glsMatrix X D * V (-1) * (glsMatrix X D)ᵀ = !![4 / 9] ∧
      (Xᵀ * D⁻¹ * X)⁻¹ + glsMatrix X D * (V (-1) - D) * (glsMatrix X D)ᵀ = !![4 / 9] ∧
      (4 / 9 : ℝ) < 2 / 3 := by
  have h := wls_variance (-1)
  norm_num at h
  exact ⟨h, by rw [← wls_mul_mul_transpose_eq D_posDef X_injective, h], by norm_num⟩

theorem V_one_inv : (V 1)⁻¹ = !![8 / 7, -2 / 7; -2 / 7, 4 / 7] :=
  inv_eq_left_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V] <;> norm_num)

theorem gram_V_inv : (Xᵀ * (V 1)⁻¹ * X)⁻¹ = !![7 / 8] := by
  rw [V_one_inv]
  refine inv_eq_left_inv ?_
  ext i j; fin_cases i; fin_cases j
  simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

theorem gls_instance :
    (Xᵀ * (V 1)⁻¹ * X)⁻¹ = !![7 / 8] ∧
      (glsMatrix X D * V 1 * (glsMatrix X D)ᵀ - (Xᵀ * (V 1)⁻¹ * X)⁻¹).PosSemidef ∧
      glsMatrix X D ≠ glsMatrix X (V 1) := by
  have h := wls_mul_mul_transpose_eq_gls_add (V_posDef (s := 1) (by norm_num)) D_posDef
    X_injective
  refine ⟨gram_V_inv, h.2.1, fun he => ?_⟩
  have := h.2.2.2 he
  rw [naive_under_instance.1, gram_V_inv] at this
  have := congrFun (congrFun this 0) 0
  norm_num at this

theorem ols_instance :
    glsMatrix X 1 = !![1 / 2, 1 / 2] ∧ glsMatrix X 1 * V 1 * (glsMatrix X 1)ᵀ = !![1] ∧
      (glsMatrix X 1 * V 1 * (glsMatrix X 1)ᵀ - (Xᵀ * (V 1)⁻¹ * X)⁻¹).PosSemidef := by
  have h := ols_mul_mul_transpose_eq (V_posDef (s := 1) (by norm_num)) X_injective
  have hA : glsMatrix X 1 = !![1 / 2, 1 / 2] := by
    rw [h.1]
    have hg : (Xᵀ * X)⁻¹ = !![1 / 2] := by
      refine inv_eq_left_inv ?_
      ext i j; fin_cases i; fin_cases j
      simp [X, Matrix.mul_apply]
    rw [hg]
    ext i j; fin_cases i; fin_cases j <;> simp [X, Matrix.mul_apply]
  refine ⟨hA, ?_, h.2.2⟩
  rw [hA]
  ext i j; fin_cases i; fin_cases j
  simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

theorem mvn_instance (β : Fin 1 → ℝ) :
    mvnLogLik X D ![1, 4] β ≤ mvnLogLik X D ![1, 4] ![2] := by
  have h := (mvnLogLik_le D_posDef X_injective ![1, 4] β).1
  have he : glsEstimate X D ![1, 4] = ![2] := by
    rw [glsEstimate, wls_instance.1]
    ext i; fin_cases i
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  rwa [he] at h

theorem model_instance {Ω : Type*} [MeasurableSpace Ω] {P : (Fin 1 → ℝ) → Measure Ω}
    {Y : Fin 2 → Ω → ℝ} (h : IsLinearModel (Fin 2) P Y X (V 1)) (β : Fin 1 → ℝ) :
    ∫ ω, glsEstimate X D (fun i => Y i ω) 0 ∂P β = β 0 ∧
      covMatrix (P β) (fun k ω => glsEstimate X D (fun i => Y i ω) k) = !![8 / 9] := by
  refine ⟨integral_wls h D_posDef X_injective β 0, ?_⟩
  rw [covMatrix_wls h D_posDef X_injective, ← wls_mul_mul_transpose_eq D_posDef X_injective]
  exact naive_under_instance.1

theorem nested_instance (y : Fin 2 → ℝ) (β : Fin 1 → ℝ) :
    glsObjective (1 : Matrix (Fin 2) (Fin 2) ℝ) D y (glsEstimate 1 D y) ≤ glsObjective X D y β :=
  glsObjective_le_of_nested (A := X) (Matrix.one_mul X).symm D_posDef
    (fun u v h => by simpa using h) y β

theorem binned_instance :
    IsBinnedCourse (fun i : Fin 4 => (i : ℕ) / 2) fun (k : Fin 2) (i : Fin 4) =>
      (i : ℝ) + (k : ℝ) * (((i : ℕ) / 2 : ℕ) : ℝ) :=
  ⟨fun i => (i : ℝ), fun k c => (k : ℝ) * (c : ℝ), fun _ _ => rfl⟩

theorem binned_iff_instance :
    ∀ k k' i i', (fun i : Fin 4 => (i : ℕ) / 2) i = (fun i : Fin 4 => (i : ℕ) / 2) i' →
      (fun (k : Fin 2) (i : Fin 4) => (i : ℝ) + (k : ℝ) * (((i : ℕ) / 2 : ℕ) : ℝ)) k i -
        (fun (k : Fin 2) (i : Fin 4) => (i : ℝ) + (k : ℝ) * (((i : ℕ) / 2 : ℕ) : ℝ)) k' i -
        (fun (k : Fin 2) (i : Fin 4) => (i : ℝ) + (k : ℝ) * (((i : ℕ) / 2 : ℕ) : ℝ)) k i' +
        (fun (k : Fin 2) (i : Fin 4) => (i : ℝ) + (k : ℝ) * (((i : ℕ) / 2 : ℕ) : ℝ)) k' i' = 0 :=
  (isBinnedCourse_iff _ _).1 binned_instance

theorem not_additive_instance :
    ¬ IsAdditiveCourse fun (k : Fin 2) (i : Fin 4) =>
      (i : ℝ) + (k : ℝ) * (((i : ℕ) / 2 : ℕ) : ℝ) := by
  intro h
  have hb := (isBinnedCourse_iff (fun _ : Fin 4 => (0 : Fin 1)) _).1
    (isBinnedCourse_of_isAdditiveCourse _ h) 1 0 2 0 rfl
  norm_num at hb

theorem constant_instance :
    IsAdditiveCourse fun (k : Fin 2) (_ : Fin 4) => (3 : ℝ) + k :=
  isAdditiveCourse_of_isConstantCourse ⟨3, fun k => (k : ℝ), fun _ _ => rfl⟩

theorem weighted_instance (θ : Fin 2 → Fin 3 → ℝ) :
    IsConsistent (∑ t, (1 / 2 : ℝ) • fun a b => θ t b - θ t a) :=
  isConsistent_weighted_sum Finset.univ _ fun t _ => isConsistent_sub (θ t)

theorem average_instance :
    let e : Fin 2 → Fin 3 → Fin 3 → ℝ := fun t a b =>
      (if t = 0 then 1 else -1) *
        ((if a = 0 ∧ b = 1 then 1 else 0) - (if a = 1 ∧ b = 0 then 1 else 0))
    IsConsistent (∑ t, (1 / 2 : ℝ) • e t) ∧ ¬ IsConsistent (e 0) :=
  consistent_average_not_pointwise

end RepeatedMeasuresExamples

end NetworkMetaAnalysis

end CausalInference
