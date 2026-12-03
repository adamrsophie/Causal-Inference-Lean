/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelWaldSingle
public import CausalInference.Estimation.GeneralizedLinearModelWaldConsistency
public import CausalInference.Estimation.GeneralizedLinearModelNestedExamples

/-!
# Examples: the Wald statistic in constraint form for Poisson regression on a binary covariate

The full model is Poisson regression on the covariate `(1, z)` with a binary `z`; the hypothesis
that `z` has no effect is the constraint `(0, 1) ⬝ β = 0` (`GLM.dropCovariateConstraint`), and
the restriction `GLM.dropCovariate` describes the same hypothesis
(`GLM.isComplementPair_dropCovariate`).

* **The matrix identity in numbers.** For the bread `A = !![2, 1; 1, 1]` of equal groups with
  common mean `2`, `Cᵀ (C A⁻¹ Cᵀ)⁻¹ C = !![0, 0; 0, 1/2]`
  (`GLM.constraintForm_binaryMatrix_one`) and `A N A = !![0, 0; 0, 1/2]` with the nested form
  `N = !![1/2, -1; -1, 2]` (`GLM.binaryMatrix_mul_nestedForm_mul_binaryMatrix_one`), as
  `GLM.constraintForm_eq` asserts (`GLM.constraintForm_eq_binaryMatrix_one`).
* **Under the hypothesis**, both groups with Poisson responses of the same mean `μ`: the Wald
  statistic in constraint form converges to `χ²₁`
  (`GLM.tendstoInDistribution_constraintWald_poissonNested`), it differs from the difference form,
  the deviance difference and the score statistic by `o_p(1)`
  (`GLM.tendstoInMeasure_constraintWald_poissonNested`), and the z statistic of the binary
  coefficient converges to `N(0, 1)` (`GLM.tendstoInDistribution_waldZ_poissonNested`).
* **Under an alternative**, group means `1` and `2`: the statistic exceeds every bound with
  probability tending to one (`GLM.withProbTendingToOne_lt_constraintWald_poissonBinary`); with
  equal groups `W^C_n / n → (log 2)² / 3` in probability
  (`GLM.tendstoInMeasure_constraintWald_div_poissonBinary_half`).

## Main results

* `GLM.isComplementPair_dropCovariate`, `GLM.exists_dropCovariate_mulVec_eq_logMeanCoef_self`,
  `GLM.constraintForm_eq_binaryMatrix_one`, `GLM.quadForm_constraint_binaryMatrix_one`.
* `GLM.tendstoInDistribution_constraintWald_poissonNested`,
  `GLM.tendstoInMeasure_constraintWald_poissonNested`,
  `GLM.tendstoInDistribution_waldZ_poissonNested`.
* `GLM.withProbTendingToOne_lt_constraintWald_poissonBinary`,
  `GLM.tendstoInMeasure_constraintWald_div_poissonBinary_half`,
  `GLM.tendstoInMeasure_dotProduct_inv_poissonBinary_half`,
  `GLM.withProbTendingToOne_waldZ_eq_poissonBinary_half`.

## References

* A. Wald (1943), *Tests of statistical hypotheses concerning several parameters when the number
  of observations is large*, Transactions of the American Mathematical Society 54.
* P. McCullagh and J. A. Nelder (1989), *Generalized Linear Models*, 2nd ed., Chapman and Hall.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix ExpDispersion
open scoped NNReal

/-- The **constraint testing the binary covariate**: the row `(0, 1)`. -/
def dropCovariateConstraint : Matrix (Fin 1) (Fin 2) ℝ := replicateRow (Fin 1) ![0, 1]

theorem injective_transpose_dropCovariateConstraint :
    Function.Injective dropCovariateConstraintᵀ.mulVec := by
  intro u v h
  have h1 := congrFun h 1
  simp [dropCovariateConstraint, mulVec, dotProduct] at h1
  funext i
  fin_cases i
  simpa using h1

theorem dropCovariateConstraint_mul_dropCovariate :
    dropCovariateConstraint * dropCovariate = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [dropCovariateConstraint, dropCovariate, Matrix.mul_apply]

/-- **The constraint and the restriction describe the same hypothesis.** -/
theorem isComplementPair_dropCovariate :
    IsComplementPair dropCovariateConstraint dropCovariate :=
  ⟨injective_dropCovariate, injective_transpose_dropCovariateConstraint,
    dropCovariateConstraint_mul_dropCovariate, by simp⟩

/-- A restriction for the constraint exists, as `exists_isComplementPair` asserts. -/
theorem exists_isComplementPair_dropCovariateConstraint :
    ∃ T : Matrix (Fin 2) (Fin (Module.finrank ℝ
      (LinearMap.ker dropCovariateConstraint.mulVecLin))) ℝ,
      IsComplementPair dropCovariateConstraint T :=
  exists_isComplementPair injective_transpose_dropCovariateConstraint

/-- The constraint at the log linear coefficient is the log ratio of the group means. -/
theorem dropCovariateConstraint_mulVec_logMeanCoef (μ₀ μ₁ : ℝ) :
    dropCovariateConstraint *ᵥ logMeanCoef μ₀ μ₁ = fun _ => log μ₁ - log μ₀ := by
  funext i
  simp [dropCovariateConstraint, mulVec, dotProduct, replicateRow_apply, logMeanCoef,
    Fin.sum_univ_two]

/-- Equal group means satisfy the constraint. -/
theorem dropCovariateConstraint_mulVec_logMeanCoef_self (μ : ℝ) :
    dropCovariateConstraint *ᵥ logMeanCoef μ μ = 0 := by
  rw [dropCovariateConstraint_mulVec_logMeanCoef, sub_self]
  rfl

/-- The group means `1` and `2` violate the constraint: `C β = log 2 ≠ 0`. -/
theorem dropCovariateConstraint_mulVec_logMeanCoef_one_two :
    dropCovariateConstraint *ᵥ logMeanCoef 1 2 ≠ 0 := by
  rw [dropCovariateConstraint_mulVec_logMeanCoef, log_one, sub_zero]
  intro h0
  have := congrFun h0 0
  simp only [Pi.zero_apply] at this
  exact (Real.log_pos one_lt_two).ne' this

/-- The column space of `dropCovariate` is the kernel of the row `(0, 1)`, by
`IsComplementPair.range_eq_ker`. -/
theorem range_dropCovariate_eq_ker :
    LinearMap.range dropCovariate.mulVecLin =
      LinearMap.ker dropCovariateConstraint.mulVecLin :=
  isComplementPair_dropCovariate.range_eq_ker

/-- The range and kernel form `isComplementPair_of_range_eq_ker` applied to the binary covariate. -/
theorem isComplementPair_dropCovariate_of_range_eq_ker :
    IsComplementPair dropCovariateConstraint dropCovariate :=
  isComplementPair_of_range_eq_ker injective_dropCovariate
    (surjective_mulVec_of_injective_transpose injective_transpose_dropCovariateConstraint)
    range_dropCovariate_eq_ker

/-- **The two forms of the hypothesis on the binary covariate**: equal group means lie in the
column space of the restriction, by `IsComplementPair.mulVec_eq_zero_iff`. -/
theorem exists_dropCovariate_mulVec_eq_logMeanCoef_self (μ : ℝ) :
    ∃ γ, dropCovariate *ᵥ γ = logMeanCoef μ μ :=
  (isComplementPair_dropCovariate.mulVec_eq_zero_iff _).1
    (dropCovariateConstraint_mulVec_logMeanCoef_self μ)

/-- The group means `1` and `2` lie outside the column space of the restriction. -/
theorem not_exists_dropCovariate_mulVec_eq_logMeanCoef_one_two :
    ¬ ∃ γ, dropCovariate *ᵥ γ = logMeanCoef 1 2 := fun h =>
  dropCovariateConstraint_mulVec_logMeanCoef_one_two
    ((isComplementPair_dropCovariate.mulVec_eq_zero_iff _).2 h)

/-! ### The matrix identity in numbers -/

/-- `!![2, 1; 1, 1]` is positive definite. -/
theorem posDef_binaryMatrix_one : (binaryMatrix 1 1).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [binaryMatrix]
  · have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hx (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
    simp only [star_trivial, dotProduct, mulVec, binaryMatrix, Fin.sum_univ_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    rcases hx' with h | h
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (x 0 + x 1)]
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

/-- The inverse of `!![2, 1; 1, 1]` is `!![1, -1; -1, 2]`. -/
theorem inv_binaryMatrix_one : (binaryMatrix 1 1)⁻¹ = !![1, -1; -1, 2] := by
  rw [binaryMatrix_inv one_ne_zero one_ne_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [binaryInvMatrix]

/-- **The Gram matrix of the row `(0, 1)`** for `A = !![2, 1; 1, 1]`: `C A⁻¹ Cᵀ = 2`. -/
theorem constraintGram_binaryMatrix_one :
    dropCovariateConstraint * (binaryMatrix 1 1)⁻¹ * dropCovariateConstraintᵀ =
      Matrix.of fun _ _ => (2 : ℝ) := by
  rw [inv_binaryMatrix_one]
  ext i j
  fin_cases i
  fin_cases j
  simp [dropCovariateConstraint, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]

/-- The Gram matrix `C A⁻¹ Cᵀ` of `constraintGram_binaryMatrix_one` is positive definite, by
`posDef_mul_inv_mul_transpose`. -/
theorem posDef_constraintGram_binaryMatrix_one :
    (dropCovariateConstraint * (binaryMatrix 1 1)⁻¹ * dropCovariateConstraintᵀ).PosDef :=
  posDef_mul_inv_mul_transpose posDef_binaryMatrix_one injective_transpose_dropCovariateConstraint

/-- **The constraint form of `!![2, 1; 1, 1]`** for the row `(0, 1)` is `!![0, 0; 0, 1/2]`. -/
theorem constraintForm_binaryMatrix_one :
    constraintForm (binaryMatrix 1 1) dropCovariateConstraint = !![0, 0; 0, 1 / 2] := by
  rw [constraintForm, constraintGram_binaryMatrix_one, inv_of_fin_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dropCovariateConstraint, Matrix.mul_apply, Function.swap]

/-- **The nested form conjugated by `!![2, 1; 1, 1]`** is `!![0, 0; 0, 1/2]`. -/
theorem binaryMatrix_mul_nestedForm_mul_binaryMatrix_one :
    binaryMatrix 1 1 * nestedForm (binaryMatrix 1 1) dropCovariate * binaryMatrix 1 1 =
      !![0, 0; 0, 1 / 2] := by
  rw [nestedForm_binaryMatrix one_ne_zero one_ne_zero (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [binaryMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The identity `Cᵀ (C A⁻¹ Cᵀ)⁻¹ C = A N A`** for `A = !![2, 1; 1, 1]`, the row `(0, 1)` and the
restriction `dropCovariate`, from `constraintForm_eq`; both sides are `!![0, 0; 0, 1/2]` by
`constraintForm_binaryMatrix_one` and `binaryMatrix_mul_nestedForm_mul_binaryMatrix_one`. -/
theorem constraintForm_eq_binaryMatrix_one :
    constraintForm (binaryMatrix 1 1) dropCovariateConstraint =
      binaryMatrix 1 1 * nestedForm (binaryMatrix 1 1) dropCovariate * binaryMatrix 1 1 :=
  constraintForm_eq isComplementPair_dropCovariate posDef_binaryMatrix_one

/-- `A⁻¹ Cᵀ (C A⁻¹ Cᵀ)⁻¹ C A⁻¹ = !![1/2, -1; -1, 2]` for `A = !![2, 1; 1, 1]` and the row `(0, 1)`:
the nested form of the restriction, by `inv_mul_constraintForm_mul_inv`. -/
theorem inv_mul_constraintForm_mul_inv_binaryMatrix_one :
    (binaryMatrix 1 1)⁻¹ * constraintForm (binaryMatrix 1 1) dropCovariateConstraint *
      (binaryMatrix 1 1)⁻¹ = !![1 / 2, -1; -1, 2] := by
  rw [inv_mul_constraintForm_mul_inv isComplementPair_dropCovariate posDef_binaryMatrix_one,
    nestedForm_binaryMatrix one_ne_zero one_ne_zero (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- **The quadratic form identity in numbers**: for `A = !![2, 1; 1, 1]` and the row `(0, 1)`,
`(C z)ᵀ (C A⁻¹ Cᵀ)⁻¹ (C z) = z₁² / 2`, computed through `quadForm_constraint_eq`. -/
theorem quadForm_constraint_binaryMatrix_one (z : EuclideanSpace ℝ (Fin 2)) :
    quadForm (dropCovariateConstraint * (binaryMatrix 1 1)⁻¹ * dropCovariateConstraintᵀ)⁻¹
      (WithLp.toLp 2 (dropCovariateConstraint *ᵥ WithLp.ofLp z)) = WithLp.ofLp z 1 ^ 2 / 2 := by
  rw [quadForm_constraint_eq isComplementPair_dropCovariate posDef_binaryMatrix_one z,
    binaryMatrix_mul_nestedForm_mul_binaryMatrix_one]
  simp [quadForm, dotProduct, mulVec, Fin.sum_univ_two]
  ring

/-- **The limit under an alternative is positive, in numbers**: for `A = !![2, 1; 1, 1]` and the
log linear coefficient of the means `1` and `2`, `(C β)ᵀ (C A⁻¹ Cᵀ)⁻¹ (C β) = (log 2)² / 2 > 0`,
by `quadForm_constraint_pos`. -/
theorem quadForm_constraint_pos_binaryMatrix_one :
    0 < quadForm (dropCovariateConstraint * (binaryMatrix 1 1)⁻¹ * dropCovariateConstraintᵀ)⁻¹
        (WithLp.toLp 2 (dropCovariateConstraint *ᵥ logMeanCoef 1 2)) ∧
      quadForm (dropCovariateConstraint * (binaryMatrix 1 1)⁻¹ * dropCovariateConstraintᵀ)⁻¹
        (WithLp.toLp 2 (dropCovariateConstraint *ᵥ logMeanCoef 1 2)) = log 2 ^ 2 / 2 := by
  refine ⟨quadForm_constraint_pos posDef_binaryMatrix_one
    injective_transpose_dropCovariateConstraint dropCovariateConstraint_mulVec_logMeanCoef_one_two,
    ?_⟩
  have := quadForm_constraint_binaryMatrix_one (WithLp.toLp 2 (logMeanCoef 1 2))
  rw [WithLp.ofLp_toLp] at this
  rw [this]
  simp [logMeanCoef]

/-! ### Under the hypothesis -/

variable {w₀ w₁ : ℝ≥0} [IsProbabilityMeasure (binaryDesignLaw w₀ w₁)] {Ω : Type*}
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → (Fin 2 → ℝ) × ℝ}

/-- **The Wald statistic in constraint form of the binary covariate converges to `χ²₁`.** Both
groups have Poisson responses of natural parameter `log μ`; the fit is on
`closedBall (log μ, 0) 1` and the dispersion is `1`. No restricted fit is involved. -/
theorem tendstoInDistribution_constraintWald_poissonNested (hO : IsIIDSample O P) {μ : ℝ}
    (hlaw : P.map (O 0) = binaryDesignLaw w₀ w₁ ⊗ₘ
      binaryKernel (law poissonBase 1 (log μ)) (law poissonBase 1 (log μ)))
    (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquared 1) P') :
    TendstoInDistribution (fun (n : ℕ) ω => constraintWald exp univ
        (Metric.closedBall (logMeanCoef μ μ) 1) dropCovariateConstraint O n ω)
      atTop W (fun _ => P) P' := by
  obtain ⟨⟨L, h⟩, hY2, hmean, hvar⟩ := poissonNested_hypotheses (w₀ := w₀) μ hw₀ hw₁
  have hH0 : dropCovariateConstraint *ᵥ logMeanCoef μ μ = 0 := by
    rw [dropCovariateConstraint_mulVec_logMeanCoef, sub_self]
    rfl
  have key := tendstoInDistribution_constraintWald hO hlaw h hY2
    (Metric.closedBall_mem_nhds _ one_pos) hmean one_pos hvar
    injective_transpose_dropCovariateConstraint hH0 (W := W) (by simpa using hW)
  simpa using key

/-- **The four statistics of the binary covariate differ by `o_p(1)`**: under the law of
`tendstoInDistribution_constraintWald_poissonNested`, the Wald statistic in constraint form minus
the Wald statistic in difference form, the deviance difference and the score statistic of the
nested pair (restricted fit on the preimage of the ball) tend to zero in probability. -/
theorem tendstoInMeasure_constraintWald_poissonNested (hO : IsIIDSample O P) {μ : ℝ}
    (hlaw : P.map (O 0) = binaryDesignLaw w₀ w₁ ⊗ₘ
      binaryKernel (law poissonBase 1 (log μ)) (law poissonBase 1 (log μ)))
    (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
        constraintWald exp univ (Metric.closedBall (logMeanCoef μ μ) 1)
          dropCovariateConstraint O n ω -
        nestedWald exp univ (Metric.closedBall (logMeanCoef μ μ) 1)
          (dropCovariate.mulVec ⁻¹' Metric.closedBall (logMeanCoef μ μ) 1) dropCovariate O n ω)
        atTop (fun _ => 0) ∧
      TendstoInMeasure P (fun (n : ℕ) ω =>
        constraintWald exp univ (Metric.closedBall (logMeanCoef μ μ) 1)
          dropCovariateConstraint O n ω -
        nestedDeviance exp univ (Metric.closedBall (logMeanCoef μ μ) 1)
          (dropCovariate.mulVec ⁻¹' Metric.closedBall (logMeanCoef μ μ) 1) dropCovariate O n ω)
        atTop (fun _ => 0) ∧
      TendstoInMeasure P (fun (n : ℕ) ω =>
        constraintWald exp univ (Metric.closedBall (logMeanCoef μ μ) 1)
          dropCovariateConstraint O n ω -
        nestedScore exp univ
          (dropCovariate.mulVec ⁻¹' Metric.closedBall (logMeanCoef μ μ) 1) dropCovariate O n ω)
        atTop (fun _ => 0) := by
  obtain ⟨⟨L, h⟩, hY2, hmean, -⟩ := poissonNested_hypotheses (w₀ := w₀) μ hw₀ hw₁
  rw [← dropCovariate_mulVec_log μ] at h hmean
  have hβ₀ : Metric.closedBall (dropCovariate *ᵥ ![log μ]) 1 ∈ 𝓝 (dropCovariate *ᵥ ![log μ]) :=
    Metric.closedBall_mem_nhds _ one_pos
  have hγ₀ := (Continuous.matrix_mulVec continuous_const
    continuous_id).continuousAt.preimage_mem_nhds hβ₀
  have hK' := isCompact_preimage_mulVec injective_dropCovariate h.isCompact
  have hscore := popScore_compProd_eq_zero h (mem_of_mem_nhds hβ₀) hmean
  rw [← hlaw] at h hY2 hscore
  have h1 := tendstoInMeasure_constraintWald_sub_nestedWald hO h hY2
    isComplementPair_dropCovariate hK' (fun _ hγ => hγ) hγ₀ hβ₀ hscore
  have h2 := tendstoInMeasure_constraintWald_sub_nestedDeviance hO h hY2
    isComplementPair_dropCovariate hK' (fun _ hγ => hγ) hγ₀ hβ₀ hscore
  have h3 := tendstoInMeasure_constraintWald_sub_nestedScore hO h hY2
    isComplementPair_dropCovariate hK' (fun _ hγ => hγ) hγ₀ hβ₀ hscore
  rw [dropCovariate_mulVec_log] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **The z statistic of the binary coefficient converges to `N(0, 1)`**: under the law of
`tendstoInDistribution_constraintWald_poissonNested`, with `c = (0, 1)` and dispersion `1`,
`√n β̂_{n,1} / √(c ⬝ Âₙ⁻¹ c) ⇒ N(0, 1)`. -/
theorem tendstoInDistribution_waldZ_poissonNested (hO : IsIIDSample O P) {μ : ℝ}
    (hlaw : P.map (O 0) = binaryDesignLaw w₀ w₁ ⊗ₘ
      binaryKernel (law poissonBase 1 (log μ)) (law poissonBase 1 (log μ)))
    (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun (n : ℕ) ω =>
      waldZ exp univ (Metric.closedBall (logMeanCoef μ μ) 1) ![0, 1] O n ω)
      atTop Z (fun _ => P) P' := by
  obtain ⟨⟨L, h⟩, hY2, hmean, hvar⟩ := poissonNested_hypotheses (w₀ := w₀) μ hw₀ hw₁
  have hc : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 => by simpa using congrFun h0 1
  have hH0 : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ logMeanCoef μ μ = 0 := by
    simp [dotProduct, Fin.sum_univ_two, logMeanCoef]
  have key := tendstoInDistribution_waldZ hO hlaw h hY2 (Metric.closedBall_mem_nhds _ one_pos)
    hmean one_pos hvar hc hH0 hZ
  simpa [waldZ] using key

omit [IsProbabilityMeasure P] in
/-- **The fit hypotheses of the binary covariate under the hypothesis**, on the law of the
sample: regularity on `closedBall (log μ, 0) 1`, a square integrable response and a root of the
population score at `(log μ, 0)`. -/
theorem poissonNested_fit {μ : ℝ}
    (hlaw : P.map (O 0) = binaryDesignLaw w₀ w₁ ⊗ₘ
      binaryKernel (law poissonBase 1 (log μ)) (law poissonBase 1 (log μ)))
    (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0) :
    ∃ L, FitRegular (P.map (O 0)) exp univ (Metric.closedBall (logMeanCoef μ μ) 1) L ∧
      MemLp (fun q : (Fin 2 → ℝ) × ℝ => q.2) 2 (P.map (O 0)) ∧
      popScore (P.map (O 0)) exp (logMeanCoef μ μ) = 0 := by
  obtain ⟨⟨L, h⟩, hY2, hmean, -⟩ := poissonNested_hypotheses (w₀ := w₀) μ hw₀ hw₁
  have hscore := popScore_compProd_eq_zero h (Metric.mem_closedBall_self zero_le_one) hmean
  rw [← hlaw] at h hY2 hscore
  exact ⟨L, h, hY2, hscore⟩

/-- **The expansion of the constrained coefficient on the binary covariate**:
`√n C β̂_n - C A⁻¹ Zₙ → 0` in probability, by `tendstoInMeasure_sqrt_smul_constraint_sub`. -/
theorem tendstoInMeasure_sqrt_smul_constraint_sub_poissonNested (hO : IsIIDSample O P) {μ : ℝ}
    (hlaw : P.map (O 0) = binaryDesignLaw w₀ w₁ ⊗ₘ
      binaryKernel (law poissonBase 1 (log μ)) (law poissonBase 1 (log μ)))
    (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      √(n : ℝ) • (WithLp.toLp 2 (dropCovariateConstraint *ᵥ
        canonicalFit exp univ (Metric.closedBall (logMeanCoef μ μ) 1) O n ω) :
          EuclideanSpace ℝ (Fin 1)) -
      WithLp.toLp 2 ((dropCovariateConstraint * (glmBread (P.map (O 0)) exp
          (logMeanCoef μ μ))⁻¹) *ᵥ
        WithLp.ofLp (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          glmEstFun exp (O i ω) (WithLp.toLp 2 (logMeanCoef μ μ)))))) atTop (fun _ => 0) := by
  obtain ⟨L, h, hY2, hscore⟩ := poissonNested_fit hlaw hw₀ hw₁
  exact tendstoInMeasure_sqrt_smul_constraint_sub hO h hY2 (Metric.closedBall_mem_nhds _ one_pos)
    hscore dropCovariateConstraint (dropCovariateConstraint_mulVec_logMeanCoef_self μ)

/-- **The statistic of the binary covariate is a quadratic form of the score up to `o_p(1)`**:
`W^C_n - Zₙᵀ A⁻¹ Cᵀ (C A⁻¹ Cᵀ)⁻¹ C A⁻¹ Zₙ → 0` in probability, by
`tendstoInMeasure_constraintWald_sub_quadForm`; the statistic is almost everywhere measurable, by
`aemeasurable_constraintWald`. -/
theorem tendstoInMeasure_constraintWald_sub_quadForm_poissonNested (hO : IsIIDSample O P)
    {μ : ℝ} (hlaw : P.map (O 0) = binaryDesignLaw w₀ w₁ ⊗ₘ
      binaryKernel (law poissonBase 1 (log μ)) (law poissonBase 1 (log μ)))
    (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => constraintWald exp univ
        (Metric.closedBall (logMeanCoef μ μ) 1) dropCovariateConstraint O n ω -
      quadForm ((glmBread (P.map (O 0)) exp (logMeanCoef μ μ))⁻¹ *
        constraintForm (glmBread (P.map (O 0)) exp (logMeanCoef μ μ)) dropCovariateConstraint *
        (glmBread (P.map (O 0)) exp (logMeanCoef μ μ))⁻¹)
        (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          glmEstFun exp (O i ω) (WithLp.toLp 2 (logMeanCoef μ μ))))) atTop (fun _ => 0) ∧
      ∀ n, AEMeasurable (constraintWald exp univ (Metric.closedBall (logMeanCoef μ μ) 1)
        dropCovariateConstraint O n) P := by
  obtain ⟨L, h, hY2, hscore⟩ := poissonNested_fit hlaw hw₀ hw₁
  exact ⟨tendstoInMeasure_constraintWald_sub_quadForm hO h hY2
      (Metric.closedBall_mem_nhds _ one_pos) hscore injective_transpose_dropCovariateConstraint
      (dropCovariateConstraint_mulVec_logMeanCoef_self μ),
    aemeasurable_constraintWald hO h ⟨_, Metric.mem_closedBall_self zero_le_one⟩ _⟩

/-! ### Under an alternative -/

omit [IsProbabilityMeasure P] in
/-- **The fit hypotheses of the binary covariate under an alternative**: with equal groups and
Poisson means `1` and `2`, regularity on `closedBall (0, log 2) 1`, a root of the population score
at `(0, log 2)`, and the inverse bread `!![2, -2; -2, 3]` there. -/
theorem poissonBinaryHalf_fit
    (hlaw : P.map (O 0) = binaryDesignLaw (1 / 2) (1 / 2) ⊗ₘ
      binaryKernel (law poissonBase 1 (log 1)) (law poissonBase 1 (log 2))) :
    ∃ L, FitRegular (P.map (O 0)) exp univ (Metric.closedBall (logMeanCoef 1 2) 1) L ∧
      popScore (P.map (O 0)) exp (logMeanCoef 1 2) = 0 ∧
      (glmBread (P.map (O 0)) exp (logMeanCoef 1 2))⁻¹ = !![2, -2; -2, 3] := by
  obtain ⟨L, h⟩ := fitRegular_binary (K := Metric.closedBall (logMeanCoef 1 2) 1)
    (w₀ := 1 / 2) (w₁ := 1 / 2) half_ne_zero_nnreal half_ne_zero_nnreal
    isCumulantFunction_poisson (isCompact_closedBall _ _) (memLp_id_law_poissonBase (log 1))
    (memLp_id_law_poissonBase (log 2))
  have hβK : logMeanCoef 1 2 ∈ Metric.closedBall (logMeanCoef 1 2) 1 :=
    Metric.mem_closedBall_self zero_le_one
  have e₀ : binaryCovariate 0 ⬝ᵥ logMeanCoef 1 2 = log 1 := by
    rw [binaryCovariate_dotProduct, zero_mul, add_zero, logMeanCoef_zero]
  have e₁ : binaryCovariate 1 ⬝ᵥ logMeanCoef 1 2 = log 2 := by
    rw [binaryCovariate_dotProduct, one_mul, logMeanCoef_add]
  have hscore := popScore_compProd_eq_zero h hβK (ae_binaryDesignLaw
    (by rw [binaryKernel_zero, e₀, integral_law_poissonBase, Real.deriv_exp])
    (by rw [binaryKernel_one, e₁, integral_law_poissonBase, Real.deriv_exp]))
  have hA := glmBread_binary h hβK
  rw [logMeanCoef_add, logMeanCoef_zero, Real.deriv_exp, Real.deriv_exp, exp_log one_pos,
    exp_log two_pos, coe_half_nnreal] at hA
  have hinv : (glmBread (binaryDesignLaw (1 / 2) (1 / 2) ⊗ₘ
      binaryKernel (law poissonBase 1 (log 1)) (law poissonBase 1 (log 2))) exp
        (logMeanCoef 1 2))⁻¹ = !![2, -2; -2, 3] := by
    rw [hA, binaryMatrix_inv (by norm_num) (by norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [binaryInvMatrix]
  rw [← hlaw] at h hscore hinv
  exact ⟨L, h, hscore, hinv⟩

/-- **Consistency of the Wald test of the binary covariate.** With Poisson responses of means `1`
and `2` in the two groups, the fit on `closedBall (0, log 2) 1`, for every `M` the Wald
statistic in constraint form exceeds `M` with probability tending to one. -/
theorem withProbTendingToOne_lt_constraintWald_poissonBinary (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = binaryDesignLaw w₀ w₁ ⊗ₘ
      binaryKernel (law poissonBase 1 (log 1)) (law poissonBase 1 (log 2)))
    (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0) (M : ℝ) :
    WithProbTendingToOne P (fun n => {ω | M < constraintWald exp univ
      (Metric.closedBall (logMeanCoef 1 2) 1) dropCovariateConstraint O n ω}) := by
  obtain ⟨L, h⟩ := fitRegular_binary (K := Metric.closedBall (logMeanCoef 1 2) 1) hw₀ hw₁
    isCumulantFunction_poisson (isCompact_closedBall _ _) (memLp_id_law_poissonBase (log 1))
    (memLp_id_law_poissonBase (log 2))
  have hβK : logMeanCoef 1 2 ∈ Metric.closedBall (logMeanCoef 1 2) 1 :=
    Metric.mem_closedBall_self zero_le_one
  have e₀ : binaryCovariate 0 ⬝ᵥ logMeanCoef 1 2 = log 1 := by
    rw [binaryCovariate_dotProduct, zero_mul, add_zero, logMeanCoef_zero]
  have e₁ : binaryCovariate 1 ⬝ᵥ logMeanCoef 1 2 = log 2 := by
    rw [binaryCovariate_dotProduct, one_mul, logMeanCoef_add]
  have hscore := popScore_compProd_eq_zero h hβK (ae_binaryDesignLaw
    (by rw [binaryKernel_zero, e₀, integral_law_poissonBase, Real.deriv_exp])
    (by rw [binaryKernel_one, e₁, integral_law_poissonBase, Real.deriv_exp]))
  rw [← hlaw] at h hscore
  exact withProbTendingToOne_lt_constraintWald hO h (Metric.closedBall_mem_nhds _ one_pos) hscore
    injective_transpose_dropCovariateConstraint dropCovariateConstraint_mulVec_logMeanCoef_one_two M

/-- **The normalized statistic under the alternative, in numbers**: with equal groups and Poisson
means `1` and `2`, `W^C_n / n → (log 2)² / 3` in probability; the limit is
`(C β₀)ᵀ (C A⁻¹ Cᵀ)⁻¹ (C β₀)` with `C β₀ = log 2` and `C A⁻¹ Cᵀ = 3`. -/
theorem tendstoInMeasure_constraintWald_div_poissonBinary_half (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = binaryDesignLaw (1 / 2) (1 / 2) ⊗ₘ
      binaryKernel (law poissonBase 1 (log 1)) (law poissonBase 1 (log 2))) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      quadForm (dropCovariateConstraint * (Matrix.of (empiricalInfo exp O n ω
          (canonicalFit exp univ (Metric.closedBall (logMeanCoef 1 2) 1) O n ω)))⁻¹ *
          dropCovariateConstraintᵀ)⁻¹
        (WithLp.toLp 2 (dropCovariateConstraint *ᵥ
          canonicalFit exp univ (Metric.closedBall (logMeanCoef 1 2) 1) O n ω)) -
      log 2 ^ 2 / 3) atTop (fun _ => 0) := by
  obtain ⟨L, h, hscore, hinv⟩ := poissonBinaryHalf_fit hlaw
  have hq : quadForm (dropCovariateConstraint * (glmBread (P.map (O 0)) exp
        (logMeanCoef 1 2))⁻¹ * dropCovariateConstraintᵀ)⁻¹
      (WithLp.toLp 2 (dropCovariateConstraint *ᵥ logMeanCoef 1 2)) = log 2 ^ 2 / 3 := by
    rw [dropCovariateConstraint, quadForm_replicateRow, hinv]
    · simp [dotProduct, mulVec, Fin.sum_univ_two, logMeanCoef]
    · rw [hinv]
      simp [dotProduct, mulVec, Fin.sum_univ_two]
  rw [← hq]
  exact tendstoInMeasure_constraintWald_div hO h (Metric.closedBall_mem_nhds _ one_pos) hscore
    injective_transpose_dropCovariateConstraint

/-- **The variance estimate of the binary coefficient, in numbers**: with equal groups and Poisson
means `1` and `2`, `c ⬝ Âₙ(β̂_n)⁻¹ c → 3` in probability for `c = (0, 1)`, by
`tendstoInMeasure_dotProduct_inv`, and it is positive with probability tending to one, by
`withProbTendingToOne_pos_dotProduct_inv`. -/
theorem tendstoInMeasure_dotProduct_inv_poissonBinary_half (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = binaryDesignLaw (1 / 2) (1 / 2) ⊗ₘ
      binaryKernel (law poissonBase 1 (log 1)) (law poissonBase 1 (log 2))) :
    TendstoInMeasure P (fun n ω => ![0, 1] ⬝ᵥ (Matrix.of (empiricalInfo exp O n ω
        (canonicalFit exp univ (Metric.closedBall (logMeanCoef 1 2) 1) O n ω)))⁻¹ *ᵥ ![0, 1])
      atTop (fun _ => 3) ∧
    WithProbTendingToOne P (fun n => {ω | 0 < ![0, 1] ⬝ᵥ (Matrix.of (empiricalInfo exp O n ω
        (canonicalFit exp univ (Metric.closedBall (logMeanCoef 1 2) 1) O n ω)))⁻¹ *ᵥ
        ![(0 : ℝ), 1]}) := by
  obtain ⟨L, h, hscore, hinv⟩ := poissonBinaryHalf_fit hlaw
  have hc : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 => by simpa using congrFun h0 1
  have hv : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (glmBread (P.map (O 0)) exp (logMeanCoef 1 2))⁻¹ *ᵥ
      ![0, 1] = 3 := by
    rw [hinv]
    simp [dotProduct, mulVec, Fin.sum_univ_two]
  have key := tendstoInMeasure_dotProduct_inv hO h (Metric.closedBall_mem_nhds _ one_pos)
    hscore ![0, 1]
  rw [hv] at key
  exact ⟨key, withProbTendingToOne_pos_dotProduct_inv hO h (Metric.closedBall_mem_nhds _ one_pos)
    hscore hc⟩

/-- **The inverse Gram matrix of the binary coefficient, in numbers**: with equal groups and
Poisson means `1` and `2`, `(C Âₙ(β̂_n)⁻¹ Cᵀ)⁻¹ → 1/3` in probability, by
`tendstoInMeasure_constraintGramInv`. -/
theorem tendstoInMeasure_constraintGramInv_poissonBinary_half (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = binaryDesignLaw (1 / 2) (1 / 2) ⊗ₘ
      binaryKernel (law poissonBase 1 (log 1)) (law poissonBase 1 (log 2))) :
    TendstoInMeasure P (fun n ω => fun i j =>
      (dropCovariateConstraint * (Matrix.of (empiricalInfo exp O n ω
        (canonicalFit exp univ (Metric.closedBall (logMeanCoef 1 2) 1) O n ω)))⁻¹ *
        dropCovariateConstraintᵀ)⁻¹ i j) atTop (fun _ => fun _ _ => (3 : ℝ)⁻¹) := by
  obtain ⟨L, h, hscore, hinv⟩ := poissonBinaryHalf_fit hlaw
  have hG : dropCovariateConstraint * (glmBread (P.map (O 0)) exp (logMeanCoef 1 2))⁻¹ *
      dropCovariateConstraintᵀ = Matrix.of fun _ _ => (3 : ℝ) := by
    rw [hinv]
    ext i j
    fin_cases i
    fin_cases j
    simp [dropCovariateConstraint, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have key := tendstoInMeasure_constraintGramInv hO h (Metric.closedBall_mem_nhds _ one_pos)
    hscore injective_transpose_dropCovariateConstraint
  rw [hG, inv_of_fin_one] at key
  exact key

/-- **The z statistic of the binary coefficient is the signed square root of the Wald statistic
with probability tending to one**, by `withProbTendingToOne_waldZ_eq`, here under an alternative
with equal groups and Poisson means `1` and `2`. -/
theorem withProbTendingToOne_waldZ_eq_poissonBinary_half (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = binaryDesignLaw (1 / 2) (1 / 2) ⊗ₘ
      binaryKernel (law poissonBase 1 (log 1)) (law poissonBase 1 (log 2))) :
    WithProbTendingToOne P (fun n => {ω |
      waldZ exp univ (Metric.closedBall (logMeanCoef 1 2) 1) ![0, 1] O n ω ^ 2 =
          constraintWald exp univ (Metric.closedBall (logMeanCoef 1 2) 1)
            dropCovariateConstraint O n ω ∧
        waldZ exp univ (Metric.closedBall (logMeanCoef 1 2) 1) ![0, 1] O n ω =
          (SignType.sign (![0, 1] ⬝ᵥ
            canonicalFit exp univ (Metric.closedBall (logMeanCoef 1 2) 1) O n ω) : ℝ) *
          √(constraintWald exp univ (Metric.closedBall (logMeanCoef 1 2) 1)
            dropCovariateConstraint O n ω)}) := by
  obtain ⟨L, h, hscore, -⟩ := poissonBinaryHalf_fit hlaw
  have hc : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 => by simpa using congrFun h0 1
  exact withProbTendingToOne_waldZ_eq hO h (Metric.closedBall_mem_nhds _ one_pos) hscore hc

end GLM

end CausalInference
