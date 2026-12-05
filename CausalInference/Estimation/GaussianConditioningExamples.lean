/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GaussianConditioningRegression

/-!
# Exact Gaussian conditioning examples

## Main definitions

* `bivariateLaw` and `trivariateLaw` are centered Gaussian laws on products of coordinate blocks.
* `singularObserved` and `singularResponse` are `(G, G)` and `G + H` for independent standard
  normal variables `G` and `H`.

## Main results

* `bivariate_condDistrib` and `trivariate_condDistrib` give the conditional laws for two
  positive definite observed blocks.
* `singular_condDistrib` and `singular_condDistrib_balanced` give the same conditional Gaussian
  law for two distinct solutions of the normal equations.
* `trivariate_regCoeff_condExp` and `trivariate_partialCov_condCov` compute a conditional mean
  and a conditional cross covariance using one coordinate as a control.

## References

* R. J. Muirhead (1982), *Aspects of Multivariate Statistical Theory*, Wiley.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix ProbabilityTheory

namespace CausalInference.GaussianConditioningExamples

local notation "GVec[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "GMat[" m ", " n "]" => Matrix (Fin m) (Fin n) ℝ

private theorem scalar_posDef {a : ℝ} (ha : 0 < a) : (!![a] : GMat[1, 1]).PosDef := by
  have he : (!![a] : GMat[1, 1]) = diagonal (fun _ => a) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [he]
  exact .diagonal fun _ => ha

private theorem bivariate_observed_posDef : (!![2] : GMat[1, 1]).PosDef :=
  scalar_posDef (by norm_num)

/-- The positive definite inverse formula gives coefficient `1 / 2`. -/
theorem bivariate_inverse_coefficient :
    (!![1] : GMat[1, 1])ᵀ * (!![2] : GMat[1, 1])⁻¹ = !![1 / 2] := by
  have h : (!![2] : GMat[1, 1])⁻¹ = !![1 / 2] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  rw [h]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

private theorem bivariate_normal_equation :
    (!![2] : GMat[1, 1]) * (!![1 / 2] : GMat[1, 1])ᵀ = !![1] := by
  simpa only [bivariate_inverse_coefficient] using
    gaussian_normal_equation_of_posDef (!![1] : GMat[1, 1]) bivariate_observed_posDef

private theorem bivariate_covariance :
    gaussianCondCov (!![3] : GMat[1, 1]) !![2] !![1 / 2] = !![5 / 2] := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [gaussianCondCov, Matrix.mul_apply, Fin.sum_univ_succ, vecHead, Function.swap]

private theorem bivariate_psd : (fromBlocks (!![2] : GMat[1, 1]) (!![1] : GMat[1, 1])
    (!![1] : GMat[1, 1])ᵀ (!![3] : GMat[1, 1])).PosSemidef := by
  let A : Matrix (Fin 1 ⊕ Fin 1) (Fin 4) ℝ := Sum.elim ![![1, 1, 0, 0]] ![![1, 0, 1, 1]]
  have he : A * (1 : GMat[4, 4]) * Aᵀ = fromBlocks (!![2] : GMat[1, 1]) (!![1] : GMat[1, 1])
      (!![1] : GMat[1, 1])ᵀ (!![3] : GMat[1, 1]) := by
    rw [Matrix.mul_one]
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      norm_num [A]
  rw [← he, ← conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same A

/-- The centered bivariate Gaussian law with variances `2` and `3` and covariance `1`. -/
noncomputable abbrev bivariateLaw : Measure (GVec[1] × GVec[1]) :=
  gaussianBlockMeasure 0 0 !![2] !![1] !![3]

/-- Given the first coordinate `u` of the bivariate Gaussian, the second coordinate has
conditional mean `u / 2` and variance `5 / 2`. -/
theorem bivariate_condDistrib :
    condDistrib Prod.snd Prod.fst bivariateLaw =ᵐ[bivariateLaw.map Prod.fst] fun u =>
      multivariateGaussian (WithLp.toLp 2 ![u 0 / 2]) !![5 / 2] := by
  have h := condDistrib_eq_gaussian bivariate_psd bivariate_normal_equation
    (hasLaw_gaussianBlockMeasure_projections (m₁ := 0) (m₂ := 0))
  filter_upwards [h] with u hu
  rw [hu, bivariate_covariance, sub_zero, zero_add]
  congr 1
  ext i
  fin_cases i
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- The conditional expectation in the bivariate model is half the observed coordinate. -/
theorem bivariate_condExp :
    bivariateLaw[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[bivariateLaw]
      fun q => WithLp.toLp 2 ![q.1 0 / 2] := by
  have h := condExp_eq_affine bivariate_psd bivariate_normal_equation
    (hasLaw_gaussianBlockMeasure_projections (m₁ := 0) (m₂ := 0)) measurable_fst
  filter_upwards [h] with q hq
  rw [hq, sub_zero, zero_add]
  ext i
  fin_cases i
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- The residual is independent of the observed coordinate and has a centered normal law with
variance `5 / 2`. -/
theorem bivariate_residual :
    IndepFun Prod.fst (fun q => q.2 - matrixCLM (!![1 / 2] : GMat[1, 1]) q.1) bivariateLaw ∧
    HasLaw (fun q => q.2 - matrixCLM (!![1 / 2] : GMat[1, 1]) q.1)
      (multivariateGaussian 0 (!![5 / 2] : GMat[1, 1])) bivariateLaw := by
  have h := hasLaw_gaussianBlockMeasure_projections (m₁ := (0 : GVec[1]))
    (m₂ := (0 : GVec[1])) (S₁₁ := !![2]) (S₁₂ := !![1]) (S₂₂ := !![3])
  refine ⟨indepFun_residual bivariate_psd bivariate_normal_equation h, ?_⟩
  simpa only [bivariate_covariance, map_zero, sub_zero] using
    hasLaw_gaussian_residual bivariate_psd bivariate_normal_equation h

/-- The first block and the residual are jointly Gaussian with zero cross covariance. -/
theorem bivariate_block_residual :
    HasLaw (fun q : GVec[1] × GVec[1] =>
      gaussianBlockVector q.1 (q.2 - matrixCLM (!![1 / 2] : GMat[1, 1]) q.1))
      (multivariateGaussian (gaussianBlockVector (0 : GVec[1]) (0 : GVec[1]))
        (fromBlocks !![2] 0 0 !![5 / 2])) bivariateLaw ∧ (!![5 / 2] : GMat[1, 1]).PosSemidef := by
  have h := hasLaw_gaussianBlockMeasure_projections (m₁ := (0 : GVec[1]))
    (m₂ := (0 : GVec[1])) (S₁₁ := !![2]) (S₁₂ := !![1]) (S₂₂ := !![3])
  refine ⟨?_, ?_⟩
  · simpa only [bivariate_covariance, map_zero, sub_zero] using
      hasLaw_gaussian_block_residual bivariate_psd bivariate_normal_equation h
  · simpa only [bivariate_covariance] using
      posSemidef_gaussianCondCov bivariate_psd bivariate_normal_equation

/-- The bivariate Gaussian on the product is the first marginal followed by its conditional
kernel. -/
theorem bivariate_compProd : bivariateLaw =
    multivariateGaussian (0 : GVec[1]) !![2] ⊗ₘ
      gaussianConditionalKernel 0 0 !![2] !![3] !![1 / 2] :=
  gaussianBlockMeasure_eq_compProd bivariate_psd bivariate_normal_equation

/-- The bivariate disintegration has conditional mean `u / 2` and variance `5 / 2`. -/
theorem bivariate_condKernel : bivariateLaw.condKernel =ᵐ[multivariateGaussian (0 : GVec[1]) !![2]]
    fun u => multivariateGaussian (WithLp.toLp 2 ![u 0 / 2]) !![5 / 2] := by
  have h := condKernel_gaussianBlockMeasure (m₁ := (0 : GVec[1])) (m₂ := (0 : GVec[1]))
    bivariate_psd bivariate_normal_equation
  filter_upwards [h] with u hu
  rw [hu, bivariate_covariance, sub_zero, zero_add]
  congr 1
  ext i
  fin_cases i
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

private theorem trivariate_observed_posDef : (!![2, 1; 1, 2] : GMat[2, 2]).PosDef := by
  let A : GMat[2, 1] := !![1; 1]
  have he : (1 : GMat[2, 2]) + A * (1 : GMat[1, 1]) * Aᵀ = !![2, 1; 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply, vecHead, Function.swap]
  rw [← he, ← conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.one.add_posSemidef (Matrix.PosSemidef.one.mul_mul_conjTranspose_same A)

/-- The inverse of the observed covariance in the trivariate model. -/
theorem trivariate_observed_inverse :
    (!![2, 1; 1, 2] : GMat[2, 2])⁻¹ = (1 / 3 : ℝ) • (!![2, -1; -1, 2] : GMat[2, 2]) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

/-- The inverse formula gives equal coefficients of `1 / 3` for the two observed coordinates. -/
theorem trivariate_inverse_coefficient :
    (!![1; 1] : GMat[2, 1])ᵀ * (!![2, 1; 1, 2] : GMat[2, 2])⁻¹ = !![1 / 3, 1 / 3] := by
  rw [trivariate_observed_inverse]
  ext i j
  fin_cases i
  fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

private theorem trivariate_normal_equation :
    (!![2, 1; 1, 2] : GMat[2, 2]) * (!![1 / 3, 1 / 3] : GMat[1, 2])ᵀ = !![1; 1] := by
  simpa only [trivariate_inverse_coefficient] using
    gaussian_normal_equation_of_posDef (!![1; 1] : GMat[2, 1]) trivariate_observed_posDef

private theorem trivariate_covariance :
    gaussianCondCov (!![2] : GMat[1, 1]) (!![2, 1; 1, 2] : GMat[2, 2]) !![1 / 3, 1 / 3] =
      !![4 / 3] := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [gaussianCondCov, Matrix.mul_apply, Fin.sum_univ_succ, vecHead, vecTail, Function.swap]

private theorem trivariate_psd : (fromBlocks (!![2, 1; 1, 2] : GMat[2, 2]) (!![1; 1] : GMat[2, 1])
    (!![1; 1] : GMat[2, 1])ᵀ (!![2] : GMat[1, 1])).PosSemidef := by
  let A : Matrix (Fin 2 ⊕ Fin 1) (Fin 4) ℝ :=
    Sum.elim ![![1, 1, 0, 0], ![1, 0, 1, 0]] ![![1, 0, 0, 1]]
  have he : A * (1 : GMat[4, 4]) * Aᵀ =
      fromBlocks (!![2, 1; 1, 2] : GMat[2, 2]) (!![1; 1] : GMat[2, 1])
        (!![1; 1] : GMat[2, 1])ᵀ (!![2] : GMat[1, 1]) := by
    rw [Matrix.mul_one]
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      norm_num [A]
  rw [← he, ← conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same A

/-- The centered trivariate Gaussian law with variances `2` and each off diagonal covariance `1`.
-/
noncomputable abbrev trivariateLaw : Measure (GVec[2] × GVec[1]) :=
  gaussianBlockMeasure 0 0 !![2, 1; 1, 2] !![1; 1] !![2]

/-- The third coordinate given the first two has mean `(u₁ + u₂) / 3` and variance `4 / 3`. -/
theorem trivariate_condDistrib :
    condDistrib Prod.snd Prod.fst trivariateLaw =ᵐ[trivariateLaw.map Prod.fst] fun u =>
      multivariateGaussian (WithLp.toLp 2 ![(u 0 + u 1) / 3]) !![4 / 3] := by
  have h := condDistrib_eq_gaussian trivariate_psd trivariate_normal_equation
    (hasLaw_gaussianBlockMeasure_projections (m₁ := 0) (m₂ := 0))
  filter_upwards [h] with u hu
  rw [hu, trivariate_covariance, sub_zero, zero_add]
  congr 1
  ext i
  fin_cases i
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- The law of the independent standard normal coordinates `G` and `H`. -/
noncomputable abbrev singularSource : Measure (GVec[2]) := multivariateGaussian 0 (1 : GMat[2, 2])

/-- The observed vector repeats its first standard normal coordinate. -/
def singularObserved (z : GVec[2]) : GVec[2] := WithLp.toLp 2 ![z 0, z 0]

/-- The response is the sum of the two standard normal coordinates. -/
def singularResponse (z : GVec[2]) : GVec[1] := WithLp.toLp 2 ![z 0 + z 1]

/-- The two source coordinates have standard normal laws and are independent. -/
theorem singularSource_independent :
    HasLaw (fun z : GVec[2] => z 0) (gaussianReal 0 1) singularSource ∧
    HasLaw (fun z : GVec[2] => z 1) (gaussianReal 0 1) singularSource ∧
    IndepFun (fun z : GVec[2] => z 0) (fun z : GVec[2] => z 1) singularSource := by
  have h (i : Fin 2) : HasLaw (fun z : GVec[2] => z i) (gaussianReal 0 1) singularSource := by
    simpa using (measurePreserving_eval_multivariateGaussian (μ := (0 : GVec[2]))
      (i := i) (Matrix.PosSemidef.one : (1 : GMat[2, 2]).PosSemidef)).hasLaw
  refine ⟨h 0, h 1, HasGaussianLaw.indepFun_of_covariance_eq_zero ?_ ?_⟩
  · exact ((MeasurePreserving.id singularSource).hasLaw).hasGaussianLaw.map
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).prod (EuclideanSpace.proj (𝕜 := ℝ) 1))
  · rw [covariance_eval_multivariateGaussian Matrix.PosSemidef.one]
    norm_num [Matrix.one_apply]

/-- The linear map from `(G, H)` to the concatenated observation and response. -/
private def singularTransform : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ :=
  Sum.elim ![![1, 0], ![1, 0]] ![![1, 1]]

private theorem singular_gram : singularTransform * (1 : GMat[2, 2]) * singularTransformᵀ =
    fromBlocks (!![1, 1; 1, 1] : GMat[2, 2]) (!![1; 1] : GMat[2, 1])
      (!![1; 1] : GMat[2, 1])ᵀ !![2] := by
  rw [Matrix.mul_one]
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    norm_num [singularTransform]

private theorem singular_psd : (fromBlocks (!![1, 1; 1, 1] : GMat[2, 2])
    (!![1; 1] : GMat[2, 1]) (!![1; 1] : GMat[2, 1])ᵀ !![2]).PosSemidef := by
  rw [← singular_gram, ← conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same singularTransform

/-- The observed covariance has determinant zero. -/
theorem singular_observed_det : (!![1, 1; 1, 1] : GMat[2, 2]).det = 0 := by
  norm_num [Matrix.det_fin_two]

/-- The Gaussian law of the repeated coordinate and the sum has the stated singular blocks. -/
theorem singular_joint_law :
    HasLaw (fun z => gaussianBlockVector (singularObserved z) (singularResponse z))
      (multivariateGaussian (gaussianBlockVector 0 0)
        (fromBlocks (!![1, 1; 1, 1] : GMat[2, 2]) (!![1; 1] : GMat[2, 1])
          (!![1; 1] : GMat[2, 1])ᵀ !![2]))
      singularSource := by
  have h := HasLaw.matrixCLM_multivariateGaussian (m := (0 : GVec[2])) Matrix.PosSemidef.one
    ((MeasurePreserving.id singularSource).hasLaw) singularTransform
  rw [singular_gram, map_zero] at h
  have he (z : GVec[2]) : matrixCLM singularTransform z =
      gaussianBlockVector (singularObserved z) (singularResponse z) := by
    ext k
    simp only [matrixCLM_apply_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero]
    rcases k with i | j
    · fin_cases i <;> simp [singularTransform, singularObserved, gaussianBlockVector]
    · fin_cases j
      simp [singularTransform, singularResponse, gaussianBlockVector]
  have hz : gaussianBlockVector (0 : GVec[2]) (0 : GVec[1]) = 0 := by
    ext (i | j) <;> rfl
  simpa only [id_eq, he, hz] using h

private theorem singular_normal_equations :
    (!![1, 1; 1, 1] : GMat[2, 2]) * (!![1, 0] : GMat[1, 2])ᵀ = !![1; 1] ∧
    (!![1, 1; 1, 1] : GMat[2, 2]) * (!![1 / 2, 1 / 2] : GMat[1, 2])ᵀ = !![1; 1] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

private theorem singular_covariances :
    gaussianCondCov (!![2] : GMat[1, 1]) (!![1, 1; 1, 1] : GMat[2, 2]) !![1, 0] = !![1] ∧
    gaussianCondCov (!![2] : GMat[1, 1]) (!![1, 1; 1, 1] : GMat[2, 2]) !![1 / 2, 1 / 2] =
      !![1] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [gaussianCondCov, Matrix.mul_apply, Fin.sum_univ_succ, vecHead, vecTail,
      Function.swap]

/-- The observed coordinates coincide almost surely under their marginal law. -/
theorem singular_observed_support :
    ∀ᵐ u ∂singularSource.map singularObserved, u 0 = u 1 := by
  have hm (i : Fin 2) : Measurable (fun u : GVec[2] => u i) := by fun_prop
  refine (ae_map_iff ?_ (measurableSet_eq_fun (hm 0) (hm 1))).2 ?_
  · apply Measurable.aemeasurable
    unfold singularObserved
    apply Measurable.comp (show Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → _) by fun_prop)
    apply Measurable.of_eval
    intro i
    fin_cases i <;> exact hm 0
  · exact Filter.Eventually.of_forall fun _ => rfl

/-- The two fitted means agree at every point of the observation diagonal. -/
theorem singular_predictors_eq_on_diagonal (u : GVec[2]) (hu : u 0 = u 1) :
    matrixCLM (!![1 / 2, 1 / 2] : GMat[1, 2]) u = matrixCLM (!![1, 0] : GMat[1, 2]) u := by
  ext i
  fin_cases i
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ← hu]
  ring

/-- With coefficient `(1, 0)`, the response given `(u₁, u₂)` has mean `u₁` and variance `1`. -/
theorem singular_condDistrib :
    condDistrib singularResponse singularObserved singularSource
      =ᵐ[singularSource.map singularObserved] fun u =>
        multivariateGaussian (WithLp.toLp 2 ![u 0]) !![1] := by
  have h := condDistrib_eq_gaussian singular_psd singular_normal_equations.1 singular_joint_law
  filter_upwards [h] with u hu
  rw [hu, sub_zero, zero_add, singular_covariances.1]
  congr 1
  ext i
  fin_cases i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- With coefficient `(1 / 2, 1 / 2)`, the conditional mean agrees with `u₁` on the observed
diagonal and the conditional variance is again `1`. -/
theorem singular_condDistrib_balanced :
    condDistrib singularResponse singularObserved singularSource
      =ᵐ[singularSource.map singularObserved] fun u =>
        multivariateGaussian (WithLp.toLp 2 ![u 0]) !![1] := by
  have h := condDistrib_eq_gaussian singular_psd singular_normal_equations.2 singular_joint_law
  filter_upwards [h, singular_observed_support] with u hu hdiag
  rw [hu, sub_zero, zero_add, singular_covariances.2, singular_predictors_eq_on_diagonal u hdiag]
  congr 1
  ext i
  fin_cases i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The trivariate covariance with indices in `Fin 3`, each variance `2` and each distinct
coordinate covariance `1`. -/
def trivariateCov : GMat[3, 3] := !![2, 1, 1; 1, 2, 1; 1, 1, 2]

private theorem trivariateCov_posDef : trivariateCov.PosDef := by
  let A : GMat[3, 1] := !![1; 1; 1]
  have he : (1 : GMat[3, 3]) + A * (1 : GMat[1, 1]) * Aᵀ = trivariateCov := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, trivariateCov, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply, vecHead, Function.swap]
  rw [← he, ← conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.one.add_posSemidef (Matrix.PosSemidef.one.mul_mul_conjTranspose_same A)

/-- The centered trivariate law indexed by `Fin 3`. -/
noncomputable abbrev trivariateVectorLaw : Measure GVec[3] := multivariateGaussian 0 trivariateCov

/-- The last two trivariate coordinates have variances `2` and covariance `1`. -/
theorem trivariate_last_two_law :
    HasLaw (fun z : GVec[3] => WithLp.toLp 2 ![z 1, z 2])
      (multivariateGaussian (0 : GVec[2]) !![2, 1; 1, 2]) trivariateVectorLaw := by
  let t : Fin 2 → Fin 3 := ![1, 2]
  have hc : trivariateCov.submatrix t t = (!![2, 1; 1, 2] : GMat[2, 2]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have ht (z : GVec[3]) : (fun i => z (t i)) = ![z 1, z 2] := by
    funext i
    fin_cases i <;> rfl
  have h := hasLaw_gaussian_coordinates trivariateCov_posDef.posSemidef
    (MeasurePreserving.id trivariateVectorLaw).hasLaw t
  rw [hc] at h
  simpa only [id_eq, ht, show WithLp.toLp 2 ![(0 : GVec[3]) 1, (0 : GVec[3]) 2] = 0 by
    ext i; fin_cases i <;> rfl] using h

/-- Extract the first coordinate into a vector indexed by the singleton control set. -/
def trivariateFirst (z : GVec[3]) : EuclideanSpace ℝ ({0} : Finset (Fin 3)) :=
  WithLp.toLp 2 fun s => z s.val

private theorem trivariate_regCoeff_first (j : Fin 3) (hj : j ≠ 0) :
    regCoeff trivariateCov {0} j 0 = 1 / 2 := by
  have hZ := isUnit_submatrix_of_posDef trivariateCov_posDef {0}
  have h := (regCoeff_isRegCoeff j hZ).2 0 (Finset.mem_singleton_self 0)
  rw [← Finset.sum_subset (Finset.subset_univ ({0} : Finset (Fin 3))) (fun i _ hi => by
    rw [(regCoeff_isRegCoeff j hZ).1 i hi, mul_zero]), Finset.sum_singleton] at h
  fin_cases j <;> simp_all [trivariateCov] <;> linarith

/-- The conditional mean of the third coordinate given the first uses regression coefficient
`1 / 2`. -/
theorem trivariate_regCoeff_condExp :
    trivariateVectorLaw[(fun z => z 2) | MeasurableSpace.comap trivariateFirst inferInstance]
      =ᵐ[trivariateVectorLaw] fun z => z 0 / 2 := by
  have hC := trivariateCov_posDef
  have hZ := hC.submatrix (e := fun s : ({0} : Finset (Fin 3)) => s.val) Subtype.coe_injective
  have h := condExp_eq_regCoeff ({0} : Finset (Fin 3)) 2 hC.posSemidef hZ
    (MeasurePreserving.id trivariateVectorLaw).hasLaw measurable_id
  filter_upwards [h] with z hz
  simp only [id_eq] at hz
  unfold trivariateFirst
  rw [hz, Finset.sum_coe_sort ({0} : Finset (Fin 3))
    (fun i => regCoeff trivariateCov {0} 2 i * (z i - (0 : GVec[3]) i)), Finset.sum_singleton]
  simp [trivariate_regCoeff_first]
  ring

/-- The conditional covariance of the second and third coordinates given the first is `1 / 2`. -/
theorem trivariate_partialCov_condCov :
    ∀ᵐ u ∂trivariateVectorLaw.map trivariateFirst,
      cov[fun z : GVec[2] => z 0, fun z => z 1;
        condDistrib (fun z => WithLp.toLp 2 ![z 1, z 2]) trivariateFirst trivariateVectorLaw u] =
        1 / 2 := by
  have hC := trivariateCov_posDef
  have hZ := hC.submatrix (e := fun s : ({0} : Finset (Fin 3)) => s.val) Subtype.coe_injective
  have h := partialCov_eq_condCov ({0} : Finset (Fin 3)) 1 2 hC.posSemidef hZ
    (MeasurePreserving.id trivariateVectorLaw).hasLaw
  filter_upwards [h] with u hu
  simp only [id_eq] at hu
  unfold trivariateFirst
  rw [← hu, partialCov, sum_mul_eq_sum_subtype (regCoeff_isRegCoeff 2 hZ.isUnit).1,
    Finset.sum_coe_sort ({0} : Finset (Fin 3))
      (fun i => trivariateCov 1 i * regCoeff trivariateCov {0} 2 i), Finset.sum_singleton]
  rw [trivariate_regCoeff_first 2 (by decide)]
  norm_num [trivariateCov]

end CausalInference.GaussianConditioningExamples
