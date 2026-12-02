/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.LinearModelEfficiencyFamily
public import CausalInference.NetworkMetaAnalysis.LinearModelExamples

/-!
# Examples for the variance bound of the Gaussian linear model

The design `X3` has rows `(1, 0)`, `(1, 1)`, `(1, 2)`, so `(Xᵀ X)⁻¹ = [[5/6, -1/2], [-1/2, 1/2]]`.
For the slope `c = (0, 1)` and `σ² > 0`:

* every unbiased square integrable estimator of the slope has variance at least `σ² / 2`
  (`le_variance_slope_X3`), and the least squares slope has variance exactly `σ² / 2`
  (`variance_slope_X3`);
* the estimator `slopeArctan y = β̂₁ + arctan(y₀ - 2 y₁ + y₂)` is unbiased and square integrable
  (`integral_slopeArctan`, `memLp_slopeArctan`), not linear in `y` (`not_linear_slopeArctan`), and
  its variance is strictly above `σ² / 2` (`lt_variance_slopeArctan`). Proof: the
  contrast `(1, -2, 1)` is orthogonal to the columns of `X3`, so the reflection
  `y ↦ 2 X β - y` preserves `P_β` and changes the sign of the contrast, hence
  `E_β[arctan(y₀ - 2 y₁ + y₂)] = 0`; equality in the bound would force
  `y₀ - 2 y₁ + y₂ = 0` almost surely, against `Var_β(y₀ - 2 y₁ + y₂) = 6 σ²`;
* the Fisher information is `σ⁻² [[3, 3], [3, 5]]` and the score at `β = 0` is
  `σ⁻² (y₀ + y₁ + y₂, y₁ + 2 y₂)` (`fisherInfoMatrix_X3`, `scoreVec_X3`);
* the change of measure bound along `β' = β + (0, 1)` gives `1 ≤ (σ² / 2) (e^{5 / σ²} - 1)`
  (`one_le_mul_exp_X3`);
* with the covariance `σ² diag(1, 2, 1)`, the bound for the slope is again `σ² / 2`, attained by
  the generalized least squares slope (`le_variance_slope_X3_diag`, `variance_slope_X3_diag`).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

namespace LinearModelEfficiencyExamples

open Matrix MeasureTheory ProbabilityTheory LinearModelExamples
open scoped NNReal

/-! ### The limit step -/

/-- The instance `a = b = V = 1` of `sq_le_mul_of_forall_sq_le_mul_exp`: `t² ≤ e^{t²} - 1` for
every `t > 0` gives `1 ≤ 1`. -/
theorem sq_le_mul_of_forall_sq_le_mul_exp_one : (1 : ℝ) ^ 2 ≤ 1 * 1 :=
  sq_le_mul_of_forall_sq_le_mul_exp one_pos fun t _ => by
    have := Real.add_one_le_exp (t ^ 2 * 1)
    linarith

/-! ### Reflection about the mean -/

/-- **Reflection about the mean** preserves a product of Gaussian laws:
`y ↦ 2 m - y` maps `⊗ᵢ N(mᵢ, v)` to itself. -/
theorem map_reflect_pi_gaussianReal {n : Type*} [Fintype n] (m : n → ℝ) (v : ℝ≥0) :
    (Measure.pi fun i => gaussianReal (m i) v).map (fun y i => 2 * m i - y i) =
      Measure.pi fun i => gaussianReal (m i) v := by
  have h := Measure.pi_map_pi (μ := fun i => gaussianReal (m i) v)
    (f := fun i x => 2 * m i - x) fun i => by fun_prop
  refine h.trans ?_
  congr 1
  funext i
  rw [gaussianReal_map_const_sub]
  congr 1
  ring

/-! ### The design `X3` and the slope -/

variable {σ2 : ℝ}

/-- `cᵀ b = b₁` for `c = (0, 1)`. -/
theorem slope_dotProduct (b : Fin 2 → ℝ) : ![0, 1] ⬝ᵥ b = b 1 := by
  simp [dotProduct, Fin.sum_univ_succ]

/-- The bound for the slope: `σ² cᵀ (Xᵀ X)⁻¹ c = σ² / 2`. -/
theorem slope_bound_X3 : σ2 * (![0, 1] ⬝ᵥ ((X3ᵀ * X3)⁻¹ *ᵥ ![0, 1])) = σ2 / 2 := by
  rw [inv_gram_X3]
  norm_num [mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- **The slope bound**: every estimator of the slope that is unbiased at every `β` and square
integrable at `β` has `Var_β(T) ≥ σ² / 2`. -/
theorem le_variance_slope_X3 (hσ : 0 < σ2) {T : (Fin 3 → ℝ) → ℝ}
    (hunb : ∀ β', ∫ y, T y ∂Measure.pi (fun i => gaussianReal ((X3 *ᵥ β') i) σ2.toNNReal) =
      ![0, 1] ⬝ᵥ β') (β : Fin 2 → ℝ)
    (hT : MemLp T 2 (Measure.pi fun i => gaussianReal ((X3 *ᵥ β) i) σ2.toNNReal)) :
    σ2 / 2 ≤ Var[T; Measure.pi fun i => gaussianReal ((X3 *ᵥ β) i) σ2.toNNReal] :=
  slope_bound_X3 (σ2 := σ2) ▸ le_variance_of_integral_eq_dotProduct injective_X3 hσ hunb β hT

/-- **The least squares slope attains the bound**: it is unbiased with variance `σ² / 2`. -/
theorem variance_slope_X3 (hσ : 0 < σ2) (β : Fin 2 → ℝ) :
    ∫ y, ![0, 1] ⬝ᵥ glsEstimate X3 1 y
        ∂Measure.pi (fun i => gaussianReal ((X3 *ᵥ β) i) σ2.toNNReal) = β 1 ∧
      Var[fun y => ![0, 1] ⬝ᵥ glsEstimate X3 1 y;
        Measure.pi fun i => gaussianReal ((X3 *ᵥ β) i) σ2.toNNReal] = σ2 / 2 := by
  obtain ⟨-, hmean, hvar⟩ := variance_dotProduct_glsEstimate_pi_gaussian injective_X3 hσ ![0, 1] β
  exact ⟨hmean.trans (slope_dotProduct β), hvar.trans slope_bound_X3⟩

/-! ### A nonlinear unbiased estimator -/

/-- The least squares slope plus `arctan` of the residual contrast `y₀ - 2 y₁ + y₂`. -/
noncomputable def slopeArctan (y : Fin 3 → ℝ) : ℝ :=
  ![0, 1] ⬝ᵥ glsEstimate X3 1 y + Real.arctan (y 0 - 2 * y 1 + y 2)

/-- `|arctan(y₀ - 2 y₁ + y₂)| ≤ π / 2`, so the term is square integrable under every finite
measure. -/
theorem memLp_arctan_contrast (μ : Measure (Fin 3 → ℝ)) [IsFiniteMeasure μ] :
    MemLp (fun y : Fin 3 → ℝ => Real.arctan (y 0 - 2 * y 1 + y 2)) 2 μ := by
  refine MemLp.of_bound (by fun_prop : Continuous fun y : Fin 3 → ℝ =>
    Real.arctan (y 0 - 2 * y 1 + y 2)).aestronglyMeasurable (Real.pi / 2)
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩

/-- `E_β[arctan(y₀ - 2 y₁ + y₂)] = 0`: the reflection `y ↦ 2 X β - y` preserves `P_β` and
changes the sign of the contrast, since `(1, -2, 1)` is orthogonal to the columns of `X3`. -/
theorem integral_arctan_contrast (β : Fin 2 → ℝ) (v : ℝ≥0) :
    ∫ y, Real.arctan (y 0 - 2 * y 1 + y 2)
      ∂Measure.pi (fun i => gaussianReal ((X3 *ᵥ β) i) v) = 0 := by
  set m := X3 *ᵥ β
  set P := Measure.pi fun i => gaussianReal (m i) v
  set g : (Fin 3 → ℝ) → ℝ := fun y => Real.arctan (y 0 - 2 * y 1 + y 2)
  have hm : m 0 - 2 * m 1 + m 2 = 0 := by
    simp only [m, X3_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hrefl : Measurable fun y : Fin 3 → ℝ => fun i => 2 * m i - y i := by fun_prop
  have hg : Continuous g := by fun_prop
  have h := integral_map (μ := P) hrefl.aemeasurable
    (hg.aestronglyMeasurable (μ := P.map fun y i => 2 * m i - y i))
  rw [map_reflect_pi_gaussianReal] at h
  have hodd : ∀ y, g (fun i => 2 * m i - y i) = -g y := fun y => by
    simp only [g, ← Real.arctan_neg]
    congr 1
    linear_combination 2 * hm
  simp only [hodd, integral_neg] at h
  change ∫ y, g y ∂P = 0
  linarith

/-- `slopeArctan` is unbiased for the slope at every `β`. -/
theorem integral_slopeArctan (hσ : 0 < σ2) (β : Fin 2 → ℝ) :
    ∫ y, slopeArctan y ∂Measure.pi (fun i => gaussianReal ((X3 *ᵥ β) i) σ2.toNNReal) =
      ![0, 1] ⬝ᵥ β := by
  obtain ⟨hm, hmean, -⟩ := variance_dotProduct_glsEstimate_pi_gaussian injective_X3 hσ ![0, 1] β
  unfold slopeArctan
  rw [integral_add (hm.integrable one_le_two) ((memLp_arctan_contrast _).integrable one_le_two),
    hmean, integral_arctan_contrast, add_zero]

/-- `slopeArctan` is square integrable under every `P_β`. -/
theorem memLp_slopeArctan (hσ : 0 < σ2) (β : Fin 2 → ℝ) :
    MemLp slopeArctan 2 (Measure.pi fun i => gaussianReal ((X3 *ᵥ β) i) σ2.toNNReal) :=
  (variance_dotProduct_glsEstimate_pi_gaussian injective_X3 hσ ![0, 1] β).1.add
    (memLp_arctan_contrast _)

/-- **`slopeArctan` is not linear**: no `a` has `slopeArctan y = aᵀ y` for every `y`. Proof:
along `y = (t, 0, 0)` this would make `arctan` linear, and `arctan 1 = π / 4` would give
`arctan 2 = π / 2`. -/
theorem not_linear_slopeArctan : ¬ ∃ a : Fin 3 → ℝ, ∀ y, slopeArctan y = a ⬝ᵥ y := by
  rintro ⟨a, ha⟩
  have hw : ∀ t : ℝ, Real.arctan t = (a - (glsMatrix X3 1)ᵀ *ᵥ ![0, 1]) 0 * t := fun t => by
    have h := ha ![t, 0, 0]
    rw [slopeArctan, glsEstimate, dotProduct_mulVec, ← mulVec_transpose] at h
    have hr : (![t, 0, 0] : Fin 3 → ℝ) 0 - 2 * ![t, 0, 0] 1 + ![t, 0, 0] 2 = t := by simp
    rw [hr] at h
    have e : Real.arctan t =
        (a - (glsMatrix X3 1)ᵀ *ᵥ ![0, 1]) ⬝ᵥ (![t, 0, 0] : Fin 3 → ℝ) := by
      rw [sub_dotProduct]
      linarith
    rw [e]
    simp [dotProduct, Fin.sum_univ_succ]
  have h1 := hw 1
  have h2 := hw 2
  rw [Real.arctan_one, mul_one] at h1
  have := Real.arctan_lt_pi_div_two 2
  rw [h2, ← h1] at this
  linarith

/-- `slopeArctan` is integrable under every `P_β'`, the instance of
`integrable_pi_gaussian_of_memLp`. -/
theorem integrable_slopeArctan (hσ : 0 < σ2) (β β' : Fin 2 → ℝ) :
    Integrable slopeArctan (Measure.pi fun i => gaussianReal ((X3 *ᵥ β') i) σ2.toNNReal) :=
  integrable_pi_gaussian_of_memLp hσ (memLp_slopeArctan hσ β) β'

/-- `Var_β(y₀ - 2 y₁ + y₂) = 6 σ²`, the instance `a = (1, -2, 1)` of
`variance_dotProduct_pi_gaussian`. -/
theorem variance_contrast_X3 (hσ : 0 < σ2) (β : Fin 2 → ℝ) :
    Var[fun y => ![1, -2, 1] ⬝ᵥ y; Measure.pi fun i => gaussianReal ((X3 *ᵥ β) i) σ2.toNNReal] =
      6 * σ2 := by
  rw [variance_dotProduct_pi_gaussian hσ]
  norm_num [dotProduct, Fin.sum_univ_succ]
  ring

/-- **A nonlinear unbiased estimator strictly above the bound**: `Var_β(slopeArctan) > σ² / 2`.
Proof: equality would make `slopeArctan` equal to the least squares slope almost surely
(`ae_eq_of_variance_eq`), so `y₀ - 2 y₁ + y₂ = 0` almost surely, against its variance `6 σ²`. -/
theorem lt_variance_slopeArctan (hσ : 0 < σ2) (β : Fin 2 → ℝ) :
    σ2 / 2 < Var[slopeArctan; Measure.pi fun i => gaussianReal ((X3 *ᵥ β) i) σ2.toNNReal] := by
  set P := Measure.pi fun i => gaussianReal ((X3 *ᵥ β) i) σ2.toNNReal
  have hT := memLp_slopeArctan hσ β
  have hunb := integral_slopeArctan hσ
  refine lt_of_le_of_ne (le_variance_slope_X3 hσ hunb β hT) fun heq => ?_
  have hae := ae_eq_of_variance_eq injective_X3 hσ hunb β hT
    (by rw [slope_bound_X3]; exact heq.symm)
  have hr : (fun y : Fin 3 → ℝ => ![1, -2, 1] ⬝ᵥ y) =ᵐ[P] 0 := by
    filter_upwards [hae] with y hy
    simp only [slopeArctan, add_eq_left] at hy
    have h0 : y 0 - 2 * y 1 + y 2 = 0 :=
      Real.arctan_strictMono.injective (hy.trans Real.arctan_zero.symm)
    simp only [Pi.zero_apply, dotProduct, Fin.sum_univ_succ]
    norm_num
    linarith
  have hv := variance_contrast_X3 hσ β
  rw [variance_congr hr, variance_zero] at hv
  linarith

/-! ### Score and Fisher information -/

/-- The Fisher information of the design `X3`: `I(β) = σ⁻² [[3, 3], [3, 5]]`. -/
theorem fisherInfoMatrix_X3 (hσ : 0 < σ2) (β : Fin 2 → ℝ) :
    (gaussianLinearFamily X3 hσ).fisherInfoMatrix β = σ2⁻¹ • !![3, 3; 3, 5] := by
  rw [fisherInfoMatrix_gaussianLinearFamily, gram_X3]

/-- The score of the design `X3` at `β = 0`: `σ⁻² (y₀ + y₁ + y₂, y₁ + 2 y₂)`. -/
theorem scoreVec_X3 (hσ : 0 < σ2) (y : Fin 3 → ℝ) :
    (gaussianLinearFamily X3 hσ).scoreVec 0 y = σ2⁻¹ • ![y 0 + y 1 + y 2, y 1 + 2 * y 2] := by
  rw [scoreVec_gaussianLinearFamily, mulVec_zero, sub_zero]
  congr 1
  ext j
  fin_cases j <;> simp [X3, mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- The Cramér-Rao form for `slopeArctan`: `∇g(β) = (0, 1)` and
`∇g(β)ᵀ I(β)⁻¹ ∇g(β) = σ² / 2 ≤ Var_β(slopeArctan)`. -/
theorem cramer_rao_slopeArctan (hσ : 0 < σ2) (β : Fin 2 → ℝ) :
    (gaussianLinearFamily X3 hσ).gradMean slopeArctan β = ![0, 1] ∧
      (gaussianLinearFamily X3 hσ).gradMean slopeArctan β ⬝ᵥ
          (((gaussianLinearFamily X3 hσ).fisherInfoMatrix β)⁻¹ *ᵥ
            (gaussianLinearFamily X3 hσ).gradMean slopeArctan β) = σ2 / 2 ∧
      σ2 / 2 ≤ Var[slopeArctan; (gaussianLinearFamily X3 hσ).law β] := by
  have hunb : ∀ β', (gaussianLinearFamily X3 hσ).mean slopeArctan β' = ![0, 1] ⬝ᵥ β' :=
    fun β' => by
      rw [ParametricFamily.mean, gaussianLinearFamily_law]
      exact integral_slopeArctan hσ β'
  have hT : MemLp slopeArctan 2 ((gaussianLinearFamily X3 hσ).law β) := by
    rw [gaussianLinearFamily_law]
    exact memLp_slopeArctan hσ β
  obtain ⟨h1, h2⟩ := cramer_rao_gradient_gaussianLinearFamily injective_X3 hσ hunb β hT
  exact ⟨gradMean_gaussianLinearFamily hσ hunb β, h1.trans slope_bound_X3,
    slope_bound_X3 (σ2 := σ2) ▸ h2⟩

/-! ### The change of measure bound -/

/-- `E_β[L²] = e^{5 / σ²}` for the likelihood ratio of `β + (0, 1)` to `β`, since
`‖X3 (0, 1)‖² = 5`. -/
theorem integral_ratio_sq_X3 (hσ : 0 < σ2) (β : Fin 2 → ℝ) :
    ∫ y, ((gaussianLinearFamily X3 hσ).density (β + ![0, 1]) y /
        (gaussianLinearFamily X3 hσ).density β y) ^ 2 ∂(gaussianLinearFamily X3 hσ).law β =
      Real.exp (5 / σ2) := by
  rw [(integral_ratio_sq_gaussianLinearFamily hσ β _).2, add_sub_cancel_left, X3_mulVec]
  norm_num [dotProduct, Fin.sum_univ_succ]

/-- **The change of measure bound for the least squares slope**: moving the slope by one,
`1 ≤ (σ² / 2) (e^{5 / σ²} - 1)`. -/
theorem one_le_mul_exp_X3 (hσ : 0 < σ2) : 1 ≤ σ2 / 2 * (Real.exp (5 / σ2) - 1) := by
  set F := gaussianLinearFamily X3 hσ
  set T : (Fin 3 → ℝ) → ℝ := fun y => ![0, 1] ⬝ᵥ glsEstimate X3 1 y
  have hlaw : ∀ b, F.law b = Measure.pi fun i => gaussianReal ((X3 *ᵥ b) i) σ2.toNNReal :=
    gaussianLinearFamily_law hσ
  have hT : MemLp T 2 (F.law 0) := by
    rw [hlaw]
    exact (variance_dotProduct_glsEstimate_pi_gaussian injective_X3 hσ ![0, 1] 0).1
  have h := ParametricFamily.sq_mean_sub_le_variance_mul (Set.mem_univ 0)
    (Set.mem_univ (0 + ![0, 1])) (gaussianLinearFamily_density_pos hσ 0)
    (integral_ratio_sq_gaussianLinearFamily hσ 0 _).1 hT
  rw [integral_ratio_sq_X3, hlaw, hlaw, (variance_slope_X3 hσ _).1, (variance_slope_X3 hσ _).1,
    (variance_slope_X3 hσ _).2] at h
  simpa using h

/-! ### A general covariance -/

/-- The covariance pattern `diag(1, 2, 1)`. -/
noncomputable def V3 : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 2, 1]

theorem posDef_V3 : V3.PosDef := by
  rw [V3, posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

theorem inv_V3 : V3⁻¹ = diagonal ![1, 1 / 2, 1] := by
  refine inv_eq_left_inv ?_
  rw [V3, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  fin_cases i <;> norm_num

/-- `(Xᵀ V⁻¹ X)⁻¹ = [[9/10, -1/2], [-1/2, 1/2]]` for `V = diag(1, 2, 1)`. -/
theorem inv_gram_X3_V3 : (X3ᵀ * V3⁻¹ * X3)⁻¹ = !![9 / 10, -1 / 2; -1 / 2, 1 / 2] := by
  have hG : X3ᵀ * V3⁻¹ * X3 = !![5 / 2, 5 / 2; 5 / 2, 9 / 2] := by
    rw [inv_V3]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X3, Matrix.mul_apply, Fin.sum_univ_succ, diagonal]
  rw [hG]
  refine inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

theorem slope_bound_X3_V3 : σ2 * (![0, 1] ⬝ᵥ ((X3ᵀ * V3⁻¹ * X3)⁻¹ *ᵥ ![0, 1])) = σ2 / 2 := by
  rw [inv_gram_X3_V3]
  norm_num [mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- **The slope bound under the covariance `σ² diag(1, 2, 1)`**: `Var_β(T) ≥ σ² / 2`. -/
theorem le_variance_slope_X3_diag (hσ : 0 < σ2) {T : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hunb : ∀ β', ∫ y, T y ∂multivariateGaussian (WithLp.toLp 2 (X3 *ᵥ β')) (σ2 • V3) =
      ![0, 1] ⬝ᵥ β') (β : Fin 2 → ℝ)
    (hT : MemLp T 2 (multivariateGaussian (WithLp.toLp 2 (X3 *ᵥ β)) (σ2 • V3))) :
    σ2 / 2 ≤ Var[T; multivariateGaussian (WithLp.toLp 2 (X3 *ᵥ β)) (σ2 • V3)] :=
  slope_bound_X3_V3 (σ2 := σ2) ▸
    le_variance_of_multivariateGaussian posDef_V3 injective_X3 hσ hunb β hT

/-- **The generalized least squares slope attains it**: unbiased, with variance `σ² / 2`. -/
theorem variance_slope_X3_diag (hσ : 0 < σ2) (β : Fin 2 → ℝ) :
    ∫ y, ![0, 1] ⬝ᵥ glsEstimate X3 V3 (WithLp.ofLp y)
        ∂multivariateGaussian (WithLp.toLp 2 (X3 *ᵥ β)) (σ2 • V3) = β 1 ∧
      Var[fun y => ![0, 1] ⬝ᵥ glsEstimate X3 V3 (WithLp.ofLp y);
        multivariateGaussian (WithLp.toLp 2 (X3 *ᵥ β)) (σ2 • V3)] = σ2 / 2 := by
  obtain ⟨h1, h2⟩ :=
    variance_dotProduct_glsEstimate_multivariateGaussian posDef_V3 injective_X3 hσ ![0, 1] β
  exact ⟨h1.trans (slope_dotProduct β), h2.trans slope_bound_X3_V3⟩

/-- The instance `L = 1` of `multivariateGaussian_eq_map_pi`: `N(μ, σ² I)` is the law of
`z ~ ⊗ᵢ N(μᵢ, σ²)` in `ℝ³`. -/
theorem multivariateGaussian_smul_one_eq_map_pi (hσ : 0 < σ2) (μ : Fin 3 → ℝ) :
    multivariateGaussian (WithLp.toLp 2 μ) (σ2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      (Measure.pi fun i => gaussianReal (μ i) σ2.toNNReal).map fun z => WithLp.toLp 2 z := by
  have h := multivariateGaussian_eq_map_pi hσ (L := 1) (by simp) μ
  simpa using h

end LinearModelEfficiencyExamples

end NetworkMetaAnalysis

end CausalInference
