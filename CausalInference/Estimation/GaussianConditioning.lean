/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GaussianLinearImage
public import CausalInference.NetworkMetaAnalysis.ThresholdBayesDesign

/-!
# Conditioning a Gaussian vector on a block of coordinates

The normal equations separate the unobserved block into a linear prediction and a Gaussian
residual independent of the observed block. The observed covariance can be singular.

## Main definitions

* `gaussianBlockVector` concatenates two coordinate blocks.
* `gaussianCondCov` is the residual covariance from the normal equations.
* `gaussianConditionalKernel` shifts the Gaussian residual law by the fitted linear term.
* `gaussianBlockMeasure` places a block Gaussian law on a product space.

## Main results

* `hasLaw_gaussian_block_residual` gives the joint law of the observed block and the residual.
* `indepFun_residual` gives independence of the observed block and the residual.
* `condDistrib_eq_gaussian` identifies the conditional law almost everywhere.
* `condExp_eq_affine` gives the corresponding conditional expectation.
* `gaussianBlockMeasure_eq_compProd` and `condKernel_gaussianBlockMeasure` give the measure forms.

## References

* R. J. Muirhead (1982), *Aspects of Multivariate Statistical Theory*, Wiley.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix ProbabilityTheory

namespace CausalInference

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- Concatenate two vectors using the disjoint sum of their coordinate sets. -/
def gaussianBlockVector (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim (WithLp.ofLp u) (WithLp.ofLp v))

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- The covariance of a Gaussian residual for a coefficient satisfying the normal equations. -/
def gaussianCondCov (S₂₂ : Matrix κ κ ℝ) (S₁₁ : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) :
    Matrix κ κ ℝ :=
  S₂₂ - B * S₁₁ * Bᵀ

omit [Fintype κ] [DecidableEq κ] in
/-- An invertible observed covariance gives the usual inverse formula for the coefficient. -/
theorem gaussian_normal_equation_of_posDef {S₁₁ : Matrix ι ι ℝ} (S₁₂ : Matrix ι κ ℝ)
    (h₁₁ : S₁₁.PosDef) :
    S₁₁ * (S₁₂ᵀ * S₁₁⁻¹)ᵀ = S₁₂ := by
  have hs : S₁₁ᵀ = S₁₁ := by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    using h₁₁.isHermitian
  rw [transpose_mul, transpose_nonsing_inv, hs, transpose_transpose, ← Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h₁₁.isUnit), Matrix.one_mul]

variable {S₁₁ : Matrix ι ι ℝ} {S₁₂ : Matrix ι κ ℝ} {S₂₂ : Matrix κ κ ℝ}
  {B : Matrix κ ι ℝ}

/-- The block matrix sending `(u, v)` to `(u, v - B u)`. -/
private def gaussianResidualMatrix (B : Matrix κ ι ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fromBlocks 1 0 (-B) 1

private theorem gaussian_residual_congruence
    (hS : (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂).PosSemidef) (hB : S₁₁ * Bᵀ = S₁₂) :
    gaussianResidualMatrix B * fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂ *
      (gaussianResidualMatrix B)ᵀ = fromBlocks S₁₁ 0 0 (gaussianCondCov S₂₂ S₁₁ B) := by
  have hs : S₁₁ᵀ = S₁₁ := by
    have hh := (hS.submatrix Sum.inl).isHermitian
    change S₁₁.IsHermitian at hh
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hh
  have ht : B * S₁₁ = S₁₂ᵀ := by
    simpa [transpose_mul, hs] using congrArg Matrix.transpose hB
  have hp : B * S₁₂ = S₁₂ᵀ * Bᵀ := by rw [← ht, Matrix.mul_assoc, hB]
  rw [gaussianResidualMatrix, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [transpose_one, transpose_zero, transpose_neg, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_neg,
    ht, hB, neg_add_cancel, gaussianCondCov, sub_eq_add_neg]
  rw [neg_zero, zero_add, hp, add_comm]

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private theorem gaussian_residual_block_psd [Finite κ]
    (hS : (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂).PosSemidef) (hB : S₁₁ * Bᵀ = S₁₂) :
    (fromBlocks S₁₁ 0 0 (gaussianCondCov S₂₂ S₁₁ B)).PosSemidef := by
  classical
  let := Fintype.ofFinite κ
  have h := hS.mul_mul_conjTranspose_same (gaussianResidualMatrix B)
  rwa [conjTranspose_eq_transpose_of_trivial, gaussian_residual_congruence hS hB] at h

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- The normal equations and positive semidefiniteness of the joint covariance imply positive
semidefiniteness of the residual covariance. -/
theorem posSemidef_gaussianCondCov [Finite κ]
    (hS : (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂).PosSemidef) (hB : S₁₁ * Bᵀ = S₁₂) :
    (gaussianCondCov S₂₂ S₁₁ B).PosSemidef :=
  (gaussian_residual_block_psd hS hB).submatrix Sum.inr

private theorem gaussian_residual_map (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    matrixCLM (gaussianResidualMatrix B) (gaussianBlockVector u v) =
      gaussianBlockVector u (v - matrixCLM B u) := by
  simp only [matrixCLM_apply, gaussianBlockVector, gaussianResidualMatrix, fromBlocks_mulVec]
  congr 1
  ext (i | j) <;> simp [Function.comp_def, neg_mulVec, sub_eq_add_neg, add_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {U : Ω → EuclideanSpace ℝ ι} {V : Ω → EuclideanSpace ℝ κ}
  {m₁ : EuclideanSpace ℝ ι} {m₂ : EuclideanSpace ℝ κ}

/-- The observed block and the Gaussian regression residual have block diagonal covariance. -/
theorem hasLaw_gaussian_block_residual
    (hS : (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂).PosSemidef) (hB : S₁₁ * Bᵀ = S₁₂)
    (hUV : HasLaw (fun ω => gaussianBlockVector (U ω) (V ω))
      (multivariateGaussian (gaussianBlockVector m₁ m₂) (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂)) P) :
    HasLaw (fun ω => gaussianBlockVector (U ω) (V ω - matrixCLM B (U ω)))
      (multivariateGaussian (gaussianBlockVector m₁ (m₂ - matrixCLM B m₁))
        (fromBlocks S₁₁ 0 0 (gaussianCondCov S₂₂ S₁₁ B))) P := by
  simpa only [gaussian_residual_map, gaussian_residual_congruence hS hB] using
    HasLaw.matrixCLM_multivariateGaussian hS hUV (gaussianResidualMatrix B)

section Coordinates

variable {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]

/-- Selecting coordinates, with repeats allowed, selects the corresponding means and covariance
entries of a Gaussian vector. -/
theorem hasLaw_gaussian_coordinates {X : Ω → EuclideanSpace ℝ d} {m : EuclideanSpace ℝ d}
    {C : Matrix d d ℝ} (hC : C.PosSemidef) (hX : HasLaw X (multivariateGaussian m C) P)
    (f : e → d) :
    HasLaw (fun ω => WithLp.toLp 2 (fun i => X ω (f i)))
      (multivariateGaussian (WithLp.toLp 2 (fun i => m (f i))) (C.submatrix f f)) P := by
  let A := (1 : Matrix d d ℝ).submatrix f id
  have hA (z : EuclideanSpace ℝ d) : matrixCLM A z = WithLp.toLp 2 (fun i => z (f i)) := by
    ext i
    simp [A, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have ht : Aᵀ = (1 : Matrix d d ℝ).submatrix id f := by
    ext i j
    simp [A, Matrix.one_apply, eq_comm]
  have hcov : A * C * Aᵀ = C.submatrix f f := by
    rw [ht, show A * C = C.submatrix f id from one_submatrix_mul f (Equiv.refl d) C,
      show (C.submatrix f id) * (1 : Matrix d d ℝ).submatrix id f = (C.submatrix f id).submatrix
        id f from mul_submatrix_one (Equiv.refl d) f (C.submatrix f id)]
    rfl
  simpa only [hA, hcov] using HasLaw.matrixCLM_multivariateGaussian hC hX A

end Coordinates

private theorem gaussian_block_marginals
    (hS : (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂).PosSemidef)
    (hUV : HasLaw (fun ω => gaussianBlockVector (U ω) (V ω))
      (multivariateGaussian (gaussianBlockVector m₁ m₂) (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂)) P) :
    HasLaw U (multivariateGaussian m₁ S₁₁) P ∧ HasLaw V (multivariateGaussian m₂ S₂₂) P :=
  ⟨hasLaw_gaussian_coordinates hS hUV Sum.inl, hasLaw_gaussian_coordinates hS hUV Sum.inr⟩

/-- The Gaussian regression residual has the residual mean and conditional covariance. -/
theorem hasLaw_gaussian_residual
    (hS : (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂).PosSemidef) (hB : S₁₁ * Bᵀ = S₁₂)
    (hUV : HasLaw (fun ω => gaussianBlockVector (U ω) (V ω))
      (multivariateGaussian (gaussianBlockVector m₁ m₂) (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂)) P) :
    HasLaw (fun ω => V ω - matrixCLM B (U ω))
      (multivariateGaussian (m₂ - matrixCLM B m₁) (gaussianCondCov S₂₂ S₁₁ B)) P := by
  exact hasLaw_gaussian_coordinates (e := κ) (gaussian_residual_block_psd hS hB)
    (hasLaw_gaussian_block_residual hS hB hUV) Sum.inr

/-- A Gaussian block is independent of the regression residual for every solution of the normal
equations. -/
theorem indepFun_residual
    (hS : (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂).PosSemidef) (hB : S₁₁ * Bᵀ = S₁₂)
    (hUV : HasLaw (fun ω => gaussianBlockVector (U ω) (V ω))
      (multivariateGaussian (gaussianBlockVector m₁ m₂) (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂)) P) :
    IndepFun U (fun ω => V ω - matrixCLM B (U ω)) P := by
  let R := fun ω => V ω - matrixCLM B (U ω)
  obtain ⟨hG, _, hcross⟩ := NetworkMetaAnalysis.moments_of_hasLaw_multivariateGaussian
    (gaussian_residual_block_psd hS hB) (hasLaw_gaussian_block_residual hS hB hUV)
  let split : ((ι ⊕ κ) → ℝ) →ₗ[ℝ] (ι → ℝ) × (κ → ℝ) :=
    (LinearMap.pi (fun i => LinearMap.proj (Sum.inl i))).prod
      (LinearMap.pi (fun j => LinearMap.proj (Sum.inr j)))
  have hGR : HasGaussianLaw (fun ω => (WithLp.ofLp (U ω), WithLp.ofLp (R ω))) P :=
    hG.map (LinearMap.toContinuousLinearMap split)
  have hi := HasGaussianLaw.indepFun_of_covariance_eval
    (X := fun i ω => U ω i) (Y := fun j ω => R ω j) hGR
    (fun i j => hcross (Sum.inl i) (Sum.inr j))
  exact hi.comp (by fun_prop : Measurable (WithLp.toLp 2 : (ι → ℝ) → _))
    (by fun_prop : Measurable (WithLp.toLp 2 : (κ → ℝ) → _))

/-- Shift the Gaussian residual law by `B u` at each observed value `u`. -/
noncomputable def gaussianConditionalKernel (m₁ : EuclideanSpace ℝ ι) (m₂ : EuclideanSpace ℝ κ)
    (S₁₁ : Matrix ι ι ℝ) (S₂₂ : Matrix κ κ ℝ) (B : Matrix κ ι ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ) :=
  (Kernel.deterministic (matrixCLM B) (matrixCLM B).continuous.measurable ×ₖ
    Kernel.const _ (multivariateGaussian (m₂ - matrixCLM B m₁)
      (gaussianCondCov S₂₂ S₁₁ B))).map (fun q => q.1 + q.2)

instance : IsMarkovKernel (gaussianConditionalKernel m₁ m₂ S₁₁ S₂₂ B) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- At `u` the residual shift gives a Gaussian law with affine mean. -/
theorem gaussianConditionalKernel_apply (u : EuclideanSpace ℝ ι) :
    gaussianConditionalKernel m₁ m₂ S₁₁ S₂₂ B u =
      multivariateGaussian (m₂ + matrixCLM B (u - m₁)) (gaussianCondCov S₂₂ S₁₁ B) := by
  rw [gaussianConditionalKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.deterministic_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (by fun_prop) measurable_prodMk_left, multivariateGaussian,
    multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp only [Function.comp_apply, map_sub]
  abel

/-- The joint law disintegrates as the observed marginal followed by the Gaussian kernel. -/
theorem map_gaussian_blocks_eq_compProd
    (hS : (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂).PosSemidef) (hB : S₁₁ * Bᵀ = S₁₂)
    (hUV : HasLaw (fun ω => gaussianBlockVector (U ω) (V ω))
      (multivariateGaussian (gaussianBlockVector m₁ m₂) (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂)) P) :
    P.map (fun ω => (U ω, V ω)) = P.map U ⊗ₘ gaussianConditionalKernel m₁ m₂ S₁₁ S₂₂ B := by
  let R := fun ω => V ω - matrixCLM B (U ω)
  have hu := (gaussian_block_marginals hS hUV).1
  have hR := hasLaw_gaussian_residual hS hB hUV
  have := hu.hasGaussianLaw.isProbabilityMeasure
  have hp := (indepFun_iff_map_prod_eq_prod_map_map hu.aemeasurable hR.aemeasurable).1
    (indepFun_residual hS hB hUV)
  have he : (fun ω => (U ω, V ω)) = (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ =>
      (q.1, matrixCLM B q.1 + q.2)) ∘ (fun ω => (U ω, R ω)) := by
    funext ω
    simp [R]
  rw [he, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop)
    (hu.aemeasurable.prodMk hR.aemeasurable), hp, hR.map_eq,
    NetworkMetaAnalysis.map_prod_shift_eq_compProd _ _ (matrixCLM B).continuous.measurable]
  rfl

/-- The conditional law of the second Gaussian block given the first has affine mean and
constant covariance for every coefficient satisfying the normal equations. -/
theorem condDistrib_eq_gaussian [IsFiniteMeasure P]
    (hS : (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂).PosSemidef) (hB : S₁₁ * Bᵀ = S₁₂)
    (hUV : HasLaw (fun ω => gaussianBlockVector (U ω) (V ω))
      (multivariateGaussian (gaussianBlockVector m₁ m₂) (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂)) P) :
    condDistrib V U P =ᵐ[P.map U] fun u =>
      multivariateGaussian (m₂ + matrixCLM B (u - m₁)) (gaussianCondCov S₂₂ S₁₁ B) := by
  obtain ⟨hu, hv⟩ := gaussian_block_marginals hS hUV
  have := hu.hasGaussianLaw.isProbabilityMeasure
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hu.aemeasurable hv.aemeasurable
    (map_gaussian_blocks_eq_compProd hS hB hUV)] with u h
  exact h.trans (gaussianConditionalKernel_apply u)

/-- The conditional mean of the second Gaussian block is the affine predictor. -/
theorem condExp_eq_affine
    (hS : (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂).PosSemidef) (hB : S₁₁ * Bᵀ = S₁₂)
    (hUV : HasLaw (fun ω => gaussianBlockVector (U ω) (V ω))
      (multivariateGaussian (gaussianBlockVector m₁ m₂) (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂)) P)
    (hU : Measurable U) :
    P[V | MeasurableSpace.comap U inferInstance] =ᵐ[P] fun ω =>
      m₂ + matrixCLM B (U ω - m₁) := by
  have hv := (gaussian_block_marginals hS hUV).2.hasGaussianLaw
  have := hv.isProbabilityMeasure
  refine (condExp_ae_eq_integral_condDistrib' hU hv.integrable).trans ?_
  filter_upwards [ae_of_ae_map hU.aemeasurable (condDistrib_eq_gaussian hS hB hUV)] with ω h
  rw [h, integral_id_multivariateGaussian]

/-- Split a vector indexed by a disjoint sum into its coordinate blocks. -/
def gaussianBlockSplit (z : EuclideanSpace ℝ (ι ⊕ κ)) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ κ :=
  (WithLp.toLp 2 (fun i => z (Sum.inl i)), WithLp.toLp 2 (fun j => z (Sum.inr j)))

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private theorem gaussianBlockSplit_measurable :
    Measurable (gaussianBlockSplit (ι := ι) (κ := κ)) := by
  unfold gaussianBlockSplit
  fun_prop

/-- The joint Gaussian law on the product of its two coordinate blocks. -/
noncomputable def gaussianBlockMeasure (m₁ : EuclideanSpace ℝ ι) (m₂ : EuclideanSpace ℝ κ)
    (S₁₁ : Matrix ι ι ℝ) (S₁₂ : Matrix ι κ ℝ) (S₂₂ : Matrix κ κ ℝ) :
    Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :=
  (multivariateGaussian (gaussianBlockVector m₁ m₂) (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂)).map
    gaussianBlockSplit

instance : IsProbabilityMeasure (gaussianBlockMeasure m₁ m₂ S₁₁ S₁₂ S₂₂) := by
  unfold gaussianBlockMeasure
  infer_instance

/-- The coordinate projections on the product model reproduce the joint Gaussian vector. -/
theorem hasLaw_gaussianBlockMeasure_projections :
    HasLaw (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ => gaussianBlockVector q.1 q.2)
      (multivariateGaussian (gaussianBlockVector m₁ m₂) (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂))
      (gaussianBlockMeasure m₁ m₂ S₁₁ S₁₂ S₂₂) := by
  have hm : Measurable (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ =>
      gaussianBlockVector q.1 q.2) := by
    unfold gaussianBlockVector
    apply Measurable.comp (show Measurable (WithLp.toLp 2 : ((ι ⊕ κ) → ℝ) → _) by fun_prop)
    apply Measurable.of_eval
    intro i
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  refine ⟨hm.aemeasurable, ?_⟩
  rw [gaussianBlockMeasure, Measure.map_map hm gaussianBlockSplit_measurable]
  have he : (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ => gaussianBlockVector q.1 q.2) ∘
      gaussianBlockSplit = id := by
    funext z
    ext (i | j) <;> rfl
  rw [he, Measure.map_id]

/-- On the product space the joint Gaussian law is the composition product of its first
marginal and the affine Gaussian kernel. -/
theorem gaussianBlockMeasure_eq_compProd
    (hS : (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂).PosSemidef) (hB : S₁₁ * Bᵀ = S₁₂) :
    gaussianBlockMeasure m₁ m₂ S₁₁ S₁₂ S₂₂ =
      multivariateGaussian m₁ S₁₁ ⊗ₘ gaussianConditionalKernel m₁ m₂ S₁₁ S₂₂ B := by
  have hp := hasLaw_gaussianBlockMeasure_projections (m₁ := m₁) (m₂ := m₂)
    (S₁₁ := S₁₁) (S₁₂ := S₁₂) (S₂₂ := S₂₂)
  have hu := (gaussian_block_marginals hS hp).1
  have hd := map_gaussian_blocks_eq_compProd hS hB hp
  have he : (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ => (q.1, q.2)) = id :=
    funext fun ⟨_, _⟩ => rfl
  rwa [he, Measure.map_id, hu.map_eq] at hd

/-- The disintegration kernel of the joint Gaussian law is the affine Gaussian law for almost
every value under the first marginal. -/
theorem condKernel_gaussianBlockMeasure
    (hS : (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂).PosSemidef) (hB : S₁₁ * Bᵀ = S₁₂) :
    (gaussianBlockMeasure m₁ m₂ S₁₁ S₁₂ S₂₂).condKernel =ᵐ[multivariateGaussian m₁ S₁₁]
      fun u => multivariateGaussian (m₂ + matrixCLM B (u - m₁)) (gaussianCondCov S₂₂ S₁₁ B) := by
  have hu : (gaussianBlockMeasure m₁ m₂ S₁₁ S₁₂ S₂₂).fst = multivariateGaussian m₁ S₁₁ :=
    (gaussian_block_marginals hS hasLaw_gaussianBlockMeasure_projections).1.map_eq
  have hd := eq_condKernel_of_measure_eq_compProd (gaussianConditionalKernel m₁ m₂ S₁₁ S₂₂ B)
    (by rw [hu]; exact gaussianBlockMeasure_eq_compProd hS hB)
  rw [hu] at hd
  filter_upwards [hd] with u h
  exact h.symm.trans (gaussianConditionalKernel_apply u)

end CausalInference
