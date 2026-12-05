/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GaussianConditioning
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Joint Gaussian blocks and posterior matrices for the normal linear model

## Main definitions

* `designObservedCov`: covariance of the data in a normal linear model.
* `designJointCov`: covariance of the concatenated data and parameter vectors.

## Main results

* `IsNormalLinearModel.hasLaw_data_param_blocks`: the joint Gaussian law of the data
  and parameter, with its positive semidefinite block covariance.
* `design_conditioning_matrices`: the normal equations and conditional covariance
  in terms of the posterior precision.
* `IsNormalLinearModel.condDistrib_toLp_data_param`: the posterior from Gaussian block
  conditioning in Euclidean coordinates.
* `IsNormalLinearModel.condDistrib_param_data_of_blocks`: its agreement with the posterior
  kernel on coordinate functions.

## References

* D. V. Lindley and A. F. M. Smith (1972), *Bayes Estimates for the Linear Model*,
  Journal of the Royal Statistical Society: Series B (Methodological), 34(1), 1 to 41.
* R. J. Muirhead (1982), *Aspects of Multivariate Statistical Theory*, Wiley.
-/

@[expose] public section

namespace CausalInference.NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ProbabilityTheory

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

omit [DecidableEq n] [DecidableEq p] in
/-- The observed covariance is the sum of the design image of the prior and the noise covariance. -/
def designObservedCov (X : Matrix n p ℝ) (V : Matrix n n ℝ) (S0 : Matrix p p ℝ) :
    Matrix n n ℝ :=
  X * S0 * Xᵀ + V

omit [DecidableEq n] [DecidableEq p] in
/-- The covariance of the data and parameter has cross block `X S₀`. -/
def designJointCov (X : Matrix n p ℝ) (V : Matrix n n ℝ) (S0 : Matrix p p ℝ) :
    Matrix (n ⊕ p) (n ⊕ p) ℝ :=
  fromBlocks (designObservedCov X V S0) (X * S0) (X * S0)ᵀ S0

/-- Under the stated determinant and symmetry hypotheses, the posterior coefficient solves the
block normal equations and the conditional covariance is the inverse posterior precision.
The observed covariance does not need to be inverted. -/
theorem design_conditioning_matrices
    {X : Matrix n p ℝ} {V : Matrix n n ℝ} {S0 : Matrix p p ℝ}
    (hV : IsUnit V.det) (hS : IsUnit S0.det) (hA : IsUnit (designPrecision X V S0).det)
    (hVt : Vᵀ = V) (hSt : S0ᵀ = S0) :
    designObservedCov X V S0 * (penalizedMatrix X V S0⁻¹)ᵀ = X * S0 ∧
    gaussianCondCov S0 (designObservedCov X V S0) (penalizedMatrix X V S0⁻¹) =
      (designPrecision X V S0)⁻¹ := by
  let H := penalizedMatrix X V S0⁻¹
  change designObservedCov X V S0 * Hᵀ = X * S0 ∧
    gaussianCondCov S0 (designObservedCov X V S0) H = (designPrecision X V S0)⁻¹
  have hcross : (1 - H * X) * S0 * Xᵀ = H * V :=
    sub_eq_zero.mp (penalizedMatrix_cross hV hS hA)
  have hright : H * designObservedCov X V S0 = S0 * Xᵀ := by
    rw [designObservedCov, Matrix.mul_add, ← hcross]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    abel
  have hleft : designObservedCov X V S0 * Hᵀ = X * S0 := by
    have hobs : (designObservedCov X V S0)ᵀ = designObservedCov X V S0 := by
      simp [designObservedCov, transpose_mul, hVt, hSt, Matrix.mul_assoc]
    simpa only [transpose_mul, hobs, hSt, transpose_transpose] using
      congrArg Matrix.transpose hright
  refine ⟨hleft, ?_⟩
  rw [gaussianCondCov, Matrix.mul_assoc, hleft]
  simpa only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] using
    one_sub_penalizedMatrix_mul_mul hS hA

/-- Positive definite prior and noise covariances give the block normal equations and the
inverse precision conditional covariance, with no rank restriction on the design. -/
theorem design_conditioning_matrices_of_posDef
    {X : Matrix n p ℝ} {V : Matrix n n ℝ} {S0 : Matrix p p ℝ}
    (hV : V.PosDef) (hS : S0.PosDef) :
    designObservedCov X V S0 * (penalizedMatrix X V S0⁻¹)ᵀ = X * S0 ∧
    gaussianCondCov S0 (designObservedCov X V S0) (penalizedMatrix X V S0⁻¹) =
      (designPrecision X V S0)⁻¹ := by
  have hA : (designPrecision X V S0).PosDef := posDef_gram_add hV hS.inv
  exact design_conditioning_matrices ((isUnit_iff_isUnit_det _).1 hV.isUnit)
    ((isUnit_iff_isUnit_det _).1 hS.isUnit) ((isUnit_iff_isUnit_det _).1 hA.isUnit)
    (by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hV.isHermitian)
    (by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hS.isHermitian)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Matrix n p ℝ} {V : Matrix n n ℝ} {S0 : Matrix p p ℝ}
  {m0 : p → ℝ} {d : Ω → p → ℝ} {ε : Ω → n → ℝ}

/-- A measurable change of coordinates on the observed and response spaces transports the
conditional law by the inverse change of response coordinates. -/
theorem condDistrib_eq_map_measurableEquiv [IsFiniteMeasure P]
    {α α' β β' : Type*} [MeasurableSpace α] [MeasurableSpace α']
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β']
    {Y : Ω → α} {D : Ω → β} (e : α ≃ᵐ α') (f : β ≃ᵐ β')
    (hY : AEMeasurable Y P) (hD : AEMeasurable D P) :
    condDistrib D Y P =ᵐ[P.map Y] fun y =>
      (condDistrib (f ∘ D) (e ∘ Y) P (e y)).map f.symm := by
  let K := condDistrib (f ∘ D) (e ∘ Y) P
  let K' := (K.map f.symm).comap e e.measurable
  have hXY := e.measurable.comp_aemeasurable hY
  have hXD := f.measurable.comp_aemeasurable hD
  have hmap : (P.map Y).map e = P.map (e ∘ Y) :=
    AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hY
  have hprod : P.map (fun ω => (Y ω, D ω)) = P.map Y ⊗ₘ K' := by
    have he : Measurable (Prod.map e.symm f.symm) :=
      e.symm.measurable.prodMap f.symm.measurable
    calc
      _ = (P.map (fun ω => ((e ∘ Y) ω, (f ∘ D) ω))).map (Prod.map e.symm f.symm) := by
        rw [AEMeasurable.map_map_of_aemeasurable he.aemeasurable (hXY.prodMk hXD)]
        simp [Function.comp_def]
      _ = ((P.map Y).map e ⊗ₘ K).map (Prod.map e.symm f.symm) := by
        rw [hmap, compProd_map_condDistrib hXY hXD]
      _ = _ := by
        ext s hs
        rw [Measure.map_apply he hs, Measure.compProd_apply (he hs), Measure.compProd_apply hs,
          lintegral_map (Kernel.measurable_kernel_prodMk_left (he hs)) e.measurable]
        congr 1
        funext y
        rw [Kernel.comap_apply, Kernel.map_apply' _ f.symm.measurable _
          (measurable_prodMk_left hs)]
        congr 1
        ext b
        simp [Set.mem_preimage]
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hY hD hprod] with y hy
  exact hy.trans (Kernel.map_apply K f.symm.measurable (e y))

/-- The affine block conditional mean, in coordinates, is the penalized estimate. -/
theorem design_block_mean_eq (hA : IsUnit (designPrecision X V S0).det) (y : n → ℝ) :
    WithLp.toLp 2 m0 + matrixCLM (penalizedMatrix X V S0⁻¹)
        (WithLp.toLp 2 y - WithLp.toLp 2 (X *ᵥ m0)) =
      WithLp.toLp 2 (penalizedEstimate X V S0⁻¹ m0 y) := by
  rw [penalizedEstimate_eq_affine, matrixCLM_apply]
  change WithLp.toLp 2 (m0 + penalizedMatrix X V S0⁻¹ *ᵥ (y - X *ᵥ m0)) = _
  congr 1
  let H := penalizedMatrix X V S0⁻¹
  change m0 + H *ᵥ (y - X *ᵥ m0) = H *ᵥ y + (designPrecision X V S0)⁻¹ *ᵥ (S0⁻¹ *ᵥ m0)
  rw [mulVec_sub, mulVec_mulVec]
  have he : m0 - (H * X) *ᵥ m0 = ((1 - H * X) : Matrix p p ℝ) *ᵥ m0 := by
    rw [sub_mulVec, one_mulVec]
  calc
    _ = H *ᵥ y + (m0 - (H * X) *ᵥ m0) := by abel
    _ = _ := by rw [he, one_sub_penalizedMatrix_mul hA, mulVec_mulVec]


namespace IsNormalLinearModel

/-- The data and parameter have a joint Gaussian law with mean `(X m₀, m₀)` and positive
semidefinite covariance with blocks `X S₀ Xᵀ + V`, `X S₀`, and `S₀`. -/
theorem hasLaw_data_param_blocks (h : IsNormalLinearModel P X V S0 m0 d ε) :
    (designJointCov X V S0).PosSemidef ∧
    HasLaw (fun ω => gaussianBlockVector (WithLp.toLp 2 (X *ᵥ d ω + ε ω))
      (WithLp.toLp 2 (d ω)))
      (multivariateGaussian (gaussianBlockVector (WithLp.toLp 2 (X *ᵥ m0))
        (WithLp.toLp 2 m0)) (designJointCov X V S0)) P := by
  let := h.isProbabilityMeasure
  let Z (ω : Ω) : (n ⊕ p) → ℝ := Sum.elim (X *ᵥ d ω + ε ω) (d ω)
  let L : ((p → ℝ) × (n → ℝ)) →ₗ[ℝ] ((n ⊕ p) → ℝ) :=
    (LinearEquiv.sumArrowLequivProdArrow n p ℝ ℝ).symm.toLinearMap ∘ₗ
      ((X.mulVecLin ∘ₗ LinearMap.fst ℝ _ _) + LinearMap.snd ℝ _ _).prod (LinearMap.fst ℝ _ _)
  have hZ : HasGaussianLaw Z P :=
    (IndepFun.hasGaussianLaw h.gaussian_param h.gaussian_noise h.indep).map
      (LinearMap.toContinuousLinearMap L)
  have hG : HasGaussianLaw (fun ω => WithLp.toLp 2 (Z ω)) P := hZ.toLp_pi 2
  have hLp (i : n ⊕ p) : MemLp (fun ω => Z ω i) 2 P := (hZ.eval i).memLp_two
  have hs : S0ᵀ = S0 := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using h.posDef_prior.isHermitian
  have hc (i j : n ⊕ p) :
      cov[fun ω => Z ω i, fun ω => Z ω j; P] = designJointCov X V S0 i j := by
    let B := fromRows X (1 : Matrix p p ℝ)
    let C := fromRows (1 : Matrix n n ℝ) (0 : Matrix p n ℝ)
    have eqZ (ω : Ω) : Z ω = B *ᵥ d ω + C *ᵥ ε ω := by
      ext (i | j) <;> simp [Z, B, C, fromRows_mulVec]
    simp_rw [eqZ]
    rw [covariance_mulVec_add_mulVec h.memLp_param h.memLp_noise h.cov_param h.cov_noise
      h.cov_cross B C B C]
    simp only [B, C, transpose_fromRows, fromRows_mul, transpose_one, transpose_zero,
      Matrix.one_mul, Matrix.zero_mul, Matrix.add_apply]
    cases i <;> cases j <;> simp [designJointCov, designObservedCov, transpose_mul, hs]
  have hS : (designJointCov X V S0).PosSemidef := by
    have eqCov : BiasAnalysis.MeasurementError.covMatrix P (fun i ω => Z ω i) =
        designJointCov X V S0 := Matrix.ext hc
    rw [← eqCov]
    exact posSemidef_covMatrix hLp
  refine ⟨hS, hG.aemeasurable, ?_⟩
  change P.map (fun ω => WithLp.toLp 2 (Z ω)) = _
  have := hG.isGaussian_map
  apply IsGaussian.ext
  · change ∫ x, x ∂_ = ∫ x, x ∂_
    rw [integral_id_multivariateGaussian, integral_map (f := fun x => x) hG.aemeasurable
      aestronglyMeasurable_id]
    ext i
    rw [eval_integral_piLp (fun i => (hLp i).integrable one_le_two)]
    cases i with
    | inl i =>
      change ∫ ω, (X *ᵥ d ω + ε ω) i ∂P = (X *ᵥ m0) i
      simp only [Pi.add_apply, mulVec, dotProduct]
      have hi (j : p) : Integrable (fun ω => X i j * d ω j) P :=
        ((h.memLp_param j).integrable one_le_two).const_mul _
      rw [integral_add (integrable_finsetSum _ fun j _ => hi j)
        ((h.memLp_noise i).integrable one_le_two), integral_finsetSum _ fun j _ => hi j]
      simp [integral_const_mul, h.mean_param, h.mean_noise]
    | inr j => exact h.mean_param j
  · ext x y
    rw [covarianceBilin_apply_pi hLp, covarianceBilin_multivariateGaussian hS]
    simp only [hc, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Block conditioning gives the Euclidean posterior with the penalized estimate as mean
and the inverse posterior precision as covariance. -/
theorem condDistrib_toLp_data_param [IsFiniteMeasure P]
    (h : IsNormalLinearModel P X V S0 m0 d ε) :
    condDistrib (fun ω => WithLp.toLp 2 (d ω)) (fun ω => WithLp.toLp 2 (X *ᵥ d ω + ε ω)) P
      =ᵐ[P.map (fun ω => WithLp.toLp 2 (X *ᵥ d ω + ε ω))] fun y =>
        multivariateGaussian (WithLp.toLp 2 (penalizedEstimate X V S0⁻¹ m0 (WithLp.ofLp y)))
          (designPrecision X V S0)⁻¹ := by
  let := h.isProbabilityMeasure
  obtain ⟨hpsd, hj⟩ := h.hasLaw_data_param_blocks
  obtain ⟨heq, hcov⟩ := design_conditioning_matrices_of_posDef h.posDef_noise h.posDef_prior
  filter_upwards [condDistrib_eq_gaussian hpsd heq hj] with y hy
  rw [hy, hcov]
  congr 1
  exact design_block_mean_eq h.isUnit_det_precision (WithLp.ofLp y)

/-- The conditional law obtained by block conditioning, transported to coordinate functions,
agrees almost everywhere with the posterior kernel. -/
theorem condDistrib_param_data_of_blocks [IsFiniteMeasure P]
    (h : IsNormalLinearModel P X V S0 m0 d ε) :
    condDistrib d (fun ω => X *ᵥ d ω + ε ω) P =ᵐ[P.map (fun ω => X *ᵥ d ω + ε ω)]
      posteriorKernel X V S0 m0 := by
  let := h.isProbabilityMeasure
  have hy : AEMeasurable (fun ω => X *ᵥ d ω + ε ω) P :=
    (X.mulVecLin.toContinuousLinearMap.continuous.measurable.comp_aemeasurable
      h.gaussian_param.aemeasurable).add h.gaussian_noise.aemeasurable
  have ht : Measurable (WithLp.toLp 2 : (n → ℝ) → EuclideanSpace ℝ n) := by fun_prop
  have hmap : (P.map (fun ω => X *ᵥ d ω + ε ω)).map (WithLp.toLp 2) =
      P.map (fun ω => WithLp.toLp 2 (X *ᵥ d ω + ε ω)) :=
    AEMeasurable.map_map_of_aemeasurable ht.aemeasurable hy
  have hcond := h.condDistrib_toLp_data_param
  rw [← hmap] at hcond
  have hpi := condDistrib_eq_map_measurableEquiv (MeasurableEquiv.toLp 2 (n → ℝ))
    (MeasurableEquiv.toLp 2 (p → ℝ)) hy h.gaussian_param.aemeasurable
  simp only [MeasurableEquiv.coe_toLp, MeasurableEquiv.toLp_apply,
    MeasurableEquiv.coe_toLp_symm, Function.comp_def] at hpi
  filter_upwards [hpi, ae_of_ae_map ht.aemeasurable hcond] with y hpi heuclid
  rw [hpi, heuclid, posteriorKernel_eq_multivariateGaussian]

end IsNormalLinearModel

end CausalInference.NetworkMetaAnalysis
