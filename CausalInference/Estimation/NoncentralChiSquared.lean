/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.ChiSquared
public import CausalInference.NetworkMetaAnalysis.LinearModelTests
public import CausalInference.PopulationAdjustment.SimulatedCovariatesMaximalCorrelationExamples
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Noncentral chi-squared laws

## Main definitions

* `noncentralChiSquared`: the squared norm of a Gaussian vector with identity covariance
  and mean of squared length equal to the noncentrality.

## Main results

* `multivariateGaussian_map_norm_sq_noncentral`: the law depends on the length of the mean.
* `noncentralChiSquared_zero`: at zero noncentrality the law is central.
* `multivariateGaussian_map_quadForm_inv_noncentral`: the inverse covariance quadratic
  form has noncentrality equal to the same quadratic form evaluated at the mean.
* `multivariateGaussian_map_quadForm_projection_noncentral`: the corresponding law for
  an information-weighted projection.
* `noncentralChiSquared_moments`: the mean and variance are `k + λ` and `2k + 4λ`.
* `noncentralChiSquared_nullSingletonClass`: every singleton has measure zero.

## References

* N. L. Johnson, S. Kotz and N. Balakrishnan (1995), Continuous Univariate Distributions,
  Volume 2, second edition, Wiley.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal MatrixOrder RealInnerProductSpace ProbabilityTheory

namespace CausalInference

/-- The noncentral chi-squared law with positive degrees of freedom `k` and noncentrality
`λ`, represented by a Gaussian mean `√λ` along the first coordinate. -/
noncomputable def noncentralChiSquared (k : ℕ) [NeZero k] (lam : ℝ≥0) : Measure ℝ :=
  (multivariateGaussian (EuclideanSpace.single (0 : Fin k) (Real.sqrt lam)) 1).map
    fun x ↦ ‖x‖ ^ 2

instance (k : ℕ) [NeZero k] (lam : ℝ≥0) :
    IsProbabilityMeasure (noncentralChiSquared k lam) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

private theorem noncentral_gaussian_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) :
    multivariateGaussian m 1 = (stdGaussian (EuclideanSpace ℝ ι)).map (fun x ↦ m + x) := by
  simp only [multivariateGaussian, CFC.sqrt_one, ← matrixCLM_eq_toEuclideanCLM,
    matrixCLM_one, ContinuousLinearMap.id_apply]

/-- The squared norm of an identity covariance Gaussian depends on its mean only through
the squared length of that mean. -/
theorem multivariateGaussian_map_norm_sq_noncentral {k : ℕ} [NeZero k]
    (m : EuclideanSpace ℝ (Fin k)) :
    (multivariateGaussian m 1).map (fun x ↦ ‖x‖ ^ 2) =
      noncentralChiSquared k (‖m‖ ^ 2).toNNReal := by
  let v := EuclideanSpace.single (0 : Fin k) (Real.sqrt ((‖m‖ ^ 2).toNNReal : ℝ))
  have hnorm : ‖m‖ = ‖v‖ := by
    simp [v, Real.coe_toNNReal _ (sq_nonneg ‖m‖), Real.sqrt_sq (norm_nonneg m)]
  let e := (ℝ ∙ (m - v))ᗮ.reflection
  have he : e m = v := Submodule.reflection_sub hnorm
  unfold noncentralChiSquared
  simp only [noncentral_gaussian_shift]
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  conv_rhs => rw [← stdGaussian_map e, Measure.map_map (by fun_prop) e.continuous.measurable]
  congr 1
  funext x
  change ‖m + x‖ ^ 2 = ‖v + e x‖ ^ 2
  rw [← he, ← map_add, e.norm_map]

/-- Zero noncentrality gives the central chi-squared law. -/
@[simp] theorem noncentralChiSquared_zero (k : ℕ) [NeZero k] :
    noncentralChiSquared k 0 = chiSquared k := by
  have hz : EuclideanSpace.single (0 : Fin k) (0 : ℝ) = 0 := by
    ext i
    simp [PiLp.single_apply]
  simp [noncentralChiSquared, chiSquared, hz]

private theorem noncentral_sqrt_facts {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    let L := CFC.sqrt S
    Lᵀ = L ∧ L * L = S ∧ IsUnit L.det := by
  dsimp
  have hL := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hLL : CFC.sqrt S * CFC.sqrt S = S := by
    rw [← sq]
    exact CFC.sq_sqrt S (nonneg_iff_posSemidef.mpr hS.posSemidef)
  refine ⟨?_, hLL, isUnit_iff_ne_zero.2 fun h ↦ hS.det_pos.ne' ?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial] using hL.isHermitian.eq
  · rw [← hLL, det_mul, h, zero_mul]

private theorem noncentral_quadForm_matrixCLM {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (B : Matrix κ ι ℝ) (A : Matrix κ κ ℝ)
    (x : EuclideanSpace ℝ ι) :
    quadForm A (matrixCLM B x) = quadForm (Bᵀ * A * B) x := by
  simp only [quadForm, matrixCLM_apply, WithLp.ofLp_toLp]
  rw [dotProduct_comm (B *ᵥ WithLp.ofLp x), dotProduct_mulVec, ← mulVec_transpose,
    dotProduct_comm, mulVec_mulVec, mulVec_mulVec]

/-- An inverse covariance quadratic form of a Gaussian vector is noncentral chi-squared,
with noncentrality given by the inverse covariance form of the mean. -/
theorem multivariateGaussian_map_quadForm_inv_noncentral {k : ℕ} [NeZero k]
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (m : EuclideanSpace ℝ (Fin k)) :
    (multivariateGaussian m S).map (quadForm S⁻¹) =
      noncentralChiSquared k (quadForm S⁻¹ m).toNNReal := by
  let L := CFC.sqrt S
  obtain ⟨ht, hLL, hu⟩ : Lᵀ = L ∧ L * L = S ∧ IsUnit L.det := noncentral_sqrt_facts hS
  have hit : L⁻¹ᵀ = L⁻¹ := by rw [transpose_nonsing_inv, ht]
  have hc : L⁻¹ * S * L⁻¹ᵀ = 1 := by
    rw [hit, ← hLL, ← Matrix.mul_assoc L⁻¹ L L, nonsing_inv_mul _ hu, Matrix.one_mul,
      mul_nonsing_inv _ hu]
  have hs : ∀ x, ‖matrixCLM L⁻¹ x‖ ^ 2 = quadForm S⁻¹ x := by
    intro x
    rw [← quadForm_one, noncentral_quadForm_matrixCLM, Matrix.mul_one, hit, ← hLL,
      Matrix.mul_inv_rev]
  have hm := multivariateGaussian_map_matrixCLM hS.posSemidef m L⁻¹
  rw [hc] at hm
  rw [← hs m, ← multivariateGaussian_map_norm_sq_noncentral, ← hm,
    Measure.map_map (by fun_prop) (matrixCLM L⁻¹).continuous.measurable]
  simp only [Function.comp_def, hs]

/-- If `A` is symmetric and `A V A = A`, the Gaussian quadratic form for `A` has
`tr(A V)` degrees of freedom and noncentrality `μᵀ A μ`. -/
theorem multivariateGaussian_map_quadForm_projection_noncentral {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V A : Matrix ι ι ℝ} (hV : V.PosDef) (hs : Aᵀ = A)
    (hA : A * V * A = A) {r : ℕ} [NeZero r] (hr : (A * V).trace = r)
    (m : EuclideanSpace ℝ ι) :
    (multivariateGaussian m V).map (quadForm A) =
      noncentralChiSquared r (quadForm A m).toNNReal := by
  let L := CFC.sqrt V
  obtain ⟨ht, hLL, hu⟩ : Lᵀ = L ∧ L * L = V ∧ IsUnit L.det := noncentral_sqrt_facts hV
  let M := L * A * L
  have hMt : Mᵀ = M := by
    simp only [M, transpose_mul, ht, hs, Matrix.mul_assoc]
  have hMM : M * M = M := by
    calc M * M = L * (A * (L * L) * A) * L := by simp only [M, Matrix.mul_assoc]
      _ = M := by rw [hLL, hA]
  have htr : M.trace = (A * V).trace := by
    rw [show M = L * (A * L) by simp [M, Matrix.mul_assoc], trace_mul_comm,
      Matrix.mul_assoc, hLL]
  have hrank : M.rank = r := by
    have h := NetworkMetaAnalysis.rank_eq_trace_of_mul_self hMM
    rw [htr, hr] at h
    exact_mod_cast h
  subst r
  obtain ⟨b, hb, -, hq⟩ := NetworkMetaAnalysis.exists_orthonormal_quadForm_eq hMt hMM
  let C : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin M.rank) :=
    fun z ↦ WithLp.toLp 2 fun j ↦ ⟪b j, z⟫
  have hCm : Measurable C := by unfold C; fun_prop
  have hCadd (x y : EuclideanSpace ℝ ι) : C (x + y) = C x + C y := by
    ext j
    exact inner_add_right _ _ _
  have hCnorm (x : EuclideanSpace ℝ ι) : ‖C x‖ ^ 2 = quadForm M x := by
    rw [EuclideanSpace.real_norm_sq_eq, hq]
  let v := matrixCLM L⁻¹ m
  have hv : matrixCLM L v = m := by
    rw [show matrixCLM L v = matrixCLM (L * L⁻¹) m from
      congrFun (congrArg DFunLike.coe (matrixCLM_mul L L⁻¹)).symm m,
      mul_nonsing_inv _ hu, matrixCLM_one, ContinuousLinearMap.id_apply]
  have hquad (x : EuclideanSpace ℝ ι) :
      quadForm A (matrixCLM L x) = quadForm M x := by
    rw [noncentral_quadForm_matrixCLM, ht]
  have hf (x : EuclideanSpace ℝ ι) :
      quadForm A (m + matrixCLM L x) = ‖C v + C x‖ ^ 2 := by
    rw [← hCadd, hCnorm, ← hquad, map_add, hv]
  have hmean : ‖C v‖ ^ 2 = quadForm A m := by rw [hCnorm, ← hquad, hv]
  have hmap : (stdGaussian (EuclideanSpace ℝ ι)).map C =
      stdGaussian (EuclideanSpace ℝ (Fin M.rank)) :=
    MetaAnalysis.stdGaussian_map_inner_orthonormal hb
  calc
    _ = (multivariateGaussian (C v) 1).map (fun x ↦ ‖x‖ ^ 2) := by
      conv_lhs =>
        rw [multivariateGaussian,
          Measure.map_map (continuous_quadForm A).measurable (by fun_prop)]
      conv_rhs =>
        rw [noncentral_gaussian_shift, ← hmap,
          Measure.map_map (g := fun x : EuclideanSpace ℝ (Fin M.rank) ↦ ‖x‖ ^ 2)
            (by fun_prop) (by fun_prop),
          Measure.map_map (by fun_prop) hCm]
      congr 1
      funext x
      exact hf x
    _ = _ := by rw [multivariateGaussian_map_norm_sq_noncentral, hmean]

section Moments

open PopulationAdjustment (gaussian_moments memLp_sq_stdNormal variance_sq_stdNormal)

private theorem noncentral_gaussian_square_moments (a : ℝ) :
    MemLp (fun x : ℝ ↦ (a + x) ^ 2) 2 (gaussianReal 0 1) ∧
      (∫ x, (a + x) ^ 2 ∂gaussianReal 0 1) = 1 + a ^ 2 ∧
      Var[fun x : ℝ ↦ (a + x) ^ 2; gaussianReal 0 1] = 2 + 4 * a ^ 2 := by
  have hX : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
  have hL := hX.const_mul (2 * a)
  have hP : MemLp (fun x : ℝ ↦ x ^ 2 + (2 * a) * x) 2 (gaussianReal 0 1) :=
    memLp_sq_stdNormal.add hL
  have hf : (fun x : ℝ ↦ (a + x) ^ 2) = fun x ↦ (x ^ 2 + (2 * a) * x) + a ^ 2 := by
    funext x
    ring
  have hC : cov[fun x : ℝ ↦ x ^ 2, fun x : ℝ ↦ x; gaussianReal 0 1] = 0 := by
    rw [covariance_eq_sub memLp_sq_stdNormal hX]
    simp only [Pi.mul_apply]
    rw [
      integral_congr_ae (ae_of_all _ fun x : ℝ ↦ show x ^ 2 * x = x ^ 3 by ring),
      gaussian_moments.2.2.1, gaussian_moments.1, mul_zero, sub_zero]
  rw [hf]
  refine ⟨hP.add (memLp_const _), ?_, ?_⟩
  · rw [integral_add (hP.integrable (by norm_num)) (integrable_const _),
      integral_add (memLp_sq_stdNormal.integrable (by norm_num)) (hL.integrable (by norm_num)),
      integral_const_mul,
      gaussian_moments.1, gaussian_moments.2.1]
    simp
  · rw [variance_add_const hP.aestronglyMeasurable, variance_fun_add memLp_sq_stdNormal hL,
      variance_sq_stdNormal, covariance_const_mul_right, hC, variance_const_mul]
    change 2 + 2 * (2 * a * 0) + (2 * a) ^ 2 * Var[id; gaussianReal 0 1] = _
    rw [variance_id_gaussianReal]
    norm_num
    ring

private theorem noncentral_gaussian_map_pi {k : ℕ} (m : EuclideanSpace ℝ (Fin k)) :
    (multivariateGaussian m 1).map (fun x ↦ ‖x‖ ^ 2) =
      (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1).map (fun x ↦ ∑ i, (m i + x i) ^ 2) := by
  rw [noncentral_gaussian_shift, ← map_pi_eq_stdGaussian,
    Measure.map_map (g := fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖ ^ 2)
      (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  exact EuclideanSpace.real_norm_sq_eq (m + WithLp.toLp 2 x)

/-- The noncentral chi-squared law is square integrable, with mean `k + λ` and
variance `2k + 4λ`. -/
theorem noncentralChiSquared_moments (k : ℕ) [NeZero k] (lam : ℝ≥0) :
    MemLp id 2 (noncentralChiSquared k lam) ∧
      (∫ x, x ∂noncentralChiSquared k lam) = k + (lam : ℝ) ∧
      Var[id; noncentralChiSquared k lam] = 2 * k + 4 * (lam : ℝ) := by
  let m := EuclideanSpace.single (0 : Fin k) (Real.sqrt lam)
  let P := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1
  let X (i : Fin k) (x : Fin k → ℝ) := (m i + x i) ^ 2
  have hnorm : ∑ i, m i ^ 2 = (lam : ℝ) := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    simp [m, Real.sq_sqrt lam.coe_nonneg]
  have hmp i : MeasurePreserving (fun x : Fin k → ℝ ↦ x i) P (gaussianReal 0 1) :=
    measurePreserving_eval _ i
  have hLp i : MemLp (X i) 2 P :=
    (noncentral_gaussian_square_moments (m i)).1.comp_measurePreserving (hmp i)
  have hX : Measurable (fun x ↦ ∑ i, X i x) := by
    unfold X
    fun_prop
  have hmap : noncentralChiSquared k lam = P.map (fun x ↦ ∑ i, X i x) :=
    noncentral_gaussian_map_pi m
  rw [hmap]
  refine ⟨(memLp_map_measure_iff (by fun_prop) hX.aemeasurable).2 ?_, ?_, ?_⟩
  · exact memLp_finsetSum Finset.univ fun i _ ↦ hLp i
  · rw [integral_map hX.aemeasurable (by fun_prop)]
    change (∫ x, ∑ i, X i x ∂P) = _
    rw [integral_finsetSum _ fun i _ ↦ (hLp i).integrable (by norm_num)]
    have hE i : (∫ x, X i x ∂P) = 1 + m i ^ 2 := by
      have h := (noncentral_gaussian_square_moments (m i)).2.1
      rw [← (hmp i).map_eq, integral_map (hmp i).measurable.aemeasurable (by fun_prop)] at h
      exact h
    simp [hE, Finset.sum_add_distrib, hnorm]
  · rw [variance_map aemeasurable_id hX.aemeasurable, Function.id_comp]
    simp_rw [← Finset.sum_apply]
    change Var[∑ i, fun x : Fin k → ℝ ↦ (m i + x i) ^ 2; P] = _
    rw [variance_sum_pi (X := fun i x ↦ (m i + x) ^ 2)
      (fun i ↦ (noncentral_gaussian_square_moments (m i)).1)]
    simp only [fun i ↦ (noncentral_gaussian_square_moments (m i)).2.2,
      Finset.sum_add_distrib, ← Finset.mul_sum, hnorm, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

end Moments

/-- Every singleton has measure zero under a noncentral chi-squared law of positive
dimension. Conditioning on all but one Gaussian coordinate leaves at most two roots. -/
instance noncentralChiSquared_nullSingletonClass (k : ℕ) [NeZero k] (lam : ℝ≥0) :
    NullSingletonClass (noncentralChiSquared k lam) where
  measure_singleton c := by
    cases k with
    | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
    | succ k =>
      let m := EuclideanSpace.single (0 : Fin (k + 1)) (Real.sqrt lam)
      let G := gaussianReal 0 1
      let R := Measure.pi fun _ : Fin k ↦ G
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
      let q (p : ℝ × (Fin k → ℝ)) :=
        (m 0 + p.1) ^ 2 + ∑ i : Fin k, (m i.succ + p.2 i) ^ 2
      have hq : Measurable q := by unfold q; fun_prop
      have he : MeasurePreserving e (Measure.pi fun _ : Fin (k + 1) ↦ G) (G.prod R) :=
        measurePreserving_piFinSuccAbove _ _
      have hmap : noncentralChiSquared (k + 1) lam = (G.prod R).map q := by
        unfold noncentralChiSquared
        rw [noncentral_gaussian_map_pi, ← he.symm.map_eq, Measure.map_map (by fun_prop)
          e.symm.measurable]
        congr 1
        funext p
        simp [q, e, m, Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hs : MeasurableSet (q ⁻¹' {c}) := hq (measurableSet_singleton _)
      rw [hmap, Measure.map_apply hq (measurableSet_singleton _), Measure.prod_apply_symm hs]
      refine (lintegral_congr_ae (Eventually.of_forall fun y ↦ ?_)).trans lintegral_zero
      let b := Real.sqrt (c - ∑ i : Fin k, (m i.succ + y i) ^ 2)
      apply (gaussianReal_absolutelyContinuous 0 (by norm_num : (1 : ℝ≥0) ≠ 0))
      refine measure_mono_null (t := {b - m 0, -b - m 0}) ?_ ?_
      swap
      · rw [← Set.singleton_union]
        exact measure_union_null (measure_singleton _) (measure_singleton _)
      intro x hx
      change q (x, y) = c at hx
      simp only [q] at hx
      have heq : (m 0 + x) ^ 2 = b ^ 2 := by
        rw [Real.sq_sqrt (show 0 ≤ c - ∑ i : Fin k, (m i.succ + y i) ^ 2 by
          linarith [sq_nonneg (m 0 + x)])]
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
      · exact Set.mem_insert_iff.mpr (Or.inl (by linarith))
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (by linarith))

end CausalInference
