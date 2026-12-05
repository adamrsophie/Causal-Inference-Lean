/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GaussianConditioning
public import CausalInference.LinearSEM.Regression

/-!
# Gaussian conditional means and partial covariances

Gaussian conditioning gives a probabilistic interpretation to the population regression
coefficients and partial covariances of a covariance matrix.

## Main results

* `condExp_eq_regCoeff` expresses the conditional mean by the population regression coefficients.
* `partialCov_eq_condCov` identifies partial covariance with covariance under the conditional law.

## References

* R. J. Muirhead (1982), *Aspects of Multivariate Statistical Theory*, Wiley.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix ProbabilityTheory

namespace CausalInference

variable {d : Type*} [Fintype d] [DecidableEq d]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → EuclideanSpace ℝ d} {m : EuclideanSpace ℝ d} {C : Matrix d d ℝ}

private theorem gaussian_regression_blocks {e : Type*} [Fintype e] [DecidableEq e]
    (hC : C.PosSemidef) (hX : HasLaw X (multivariateGaussian m C) P) (Z : Finset d) (t : e → d) :
    let D := C.submatrix (fun s : Z => s.val) t
    let F := C.submatrix t t
    (fromBlocks (subCov C Z) D Dᵀ F).PosSemidef ∧
      HasLaw (fun ω => gaussianBlockVector (WithLp.toLp 2 (fun s : Z => X ω s.val))
        (WithLp.toLp 2 (fun j => X ω (t j))))
        (multivariateGaussian (gaussianBlockVector (WithLp.toLp 2 (fun s : Z => m s.val))
          (WithLp.toLp 2 (fun j => m (t j)))) (fromBlocks (subCov C Z) D Dᵀ F)) P := by
  let f : Z ⊕ e → d := Sum.elim Subtype.val t
  have hs : Cᵀ = C := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hC.isHermitian
  have he : C.submatrix f f = fromBlocks (subCov C Z)
      (C.submatrix Subtype.val t) (C.submatrix Subtype.val t)ᵀ (C.submatrix t t) := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · exact (congrFun (congrFun hs (t i)) j.val).symm
    · rfl
  have h := hasLaw_gaussian_coordinates hC hX f
  rw [he] at h
  refine ⟨he ▸ hC.submatrix f, ?_⟩
  have hsplit (z : EuclideanSpace ℝ d) : WithLp.toLp 2 (fun i => z (f i)) =
      gaussianBlockVector (WithLp.toLp 2 (fun s : Z => z s.val))
        (WithLp.toLp 2 (fun j => z (t j))) := by
    ext (i | j) <;> rfl
  simpa only [hsplit] using h

omit [Fintype d] in
private theorem gaussian_regCoeff_normal_equation [Finite d] {e : Type*} (Z : Finset d) (t : e → d)
    (hZ : (subCov C Z).PosDef) :
    subCov C Z * (Matrix.of (fun j (s : Z) => regCoeff C Z (t j) s.val))ᵀ =
      C.submatrix Subtype.val t := by
  let := Fintype.ofFinite d
  ext s j
  have hreg := regCoeff_isRegCoeff (t j) hZ.isUnit
  have he := hreg.2 s.val s.property
  rw [sum_mul_eq_sum_subtype hreg.1] at he
  exact he

/-- For a Gaussian vector, the population regression coefficients on an invertible control
covariance give the conditional expectation of each coordinate, centered at the marginal means.
-/
theorem condExp_eq_regCoeff (Z : Finset d) (y : d)
    (hC : C.PosSemidef) (hZ : (subCov C Z).PosDef)
    (hX : HasLaw X (multivariateGaussian m C) P) (hm : Measurable X) :
    P[(fun ω => X ω y) | MeasurableSpace.comap
      (fun ω => WithLp.toLp 2 (fun s : Z => X ω s.val)) inferInstance] =ᵐ[P]
      fun ω => m y + ∑ s : Z, regCoeff C Z y s.val * (X ω s.val - m s.val) := by
  let t : Fin 1 → d := fun _ => y
  let U := fun ω => WithLp.toLp 2 (fun s : Z => X ω s.val)
  let Y := fun ω => WithLp.toLp 2 (fun j => X ω (t j))
  obtain ⟨hS, hXY⟩ := gaussian_regression_blocks hC hX Z t
  have hB := gaussian_regCoeff_normal_equation Z t hZ
  have hU : Measurable U := by
    unfold U
    fun_prop
  have h := condExp_eq_affine hS hB hXY hU
  have hY : Integrable Y P := (hasLaw_gaussian_coordinates hC hX t).hasGaussianLaw.integrable
  let L := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hc := L.comp_condExp_comm (m := MeasurableSpace.comap U inferInstance) hY
  refine hc.symm.trans ?_
  filter_upwards [h] with ω hw
  change L ((P[Y | MeasurableSpace.comap U inferInstance]) ω) = _
  rw [hw]
  rfl

/-- For a Gaussian vector, the partial covariance is the covariance of the selected coordinates
under their conditional law, almost everywhere in the control law. -/
theorem partialCov_eq_condCov [IsFiniteMeasure P] (Z : Finset d) (x y : d)
    (hC : C.PosSemidef) (hZ : (subCov C Z).PosDef)
    (hX : HasLaw X (multivariateGaussian m C) P) :
    let U := fun ω => WithLp.toLp 2 (fun s : Z => X ω s.val)
    let Y := fun ω => WithLp.toLp 2 ![X ω x, X ω y]
    ∀ᵐ u ∂P.map U, partialCov C Z x y =
      cov[fun z : EuclideanSpace ℝ (Fin 2) => z 0, fun z => z 1; condDistrib Y U P u] := by
  let t : Fin 2 → d := ![x, y]
  let B : Matrix (Fin 2) Z ℝ := Matrix.of (fun j s => regCoeff C Z (t j) s.val)
  obtain ⟨hS, hXY⟩ := gaussian_regression_blocks hC hX Z t
  have hB : subCov C Z * Bᵀ = C.submatrix Subtype.val t :=
    gaussian_regCoeff_normal_equation Z t hZ
  have hs : Cᵀ = C := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hC.isHermitian
  have hz : (subCov C Z)ᵀ = subCov C Z := by
    ext i j
    exact congrFun (congrFun hs i.val) j.val
  have ht : B * subCov C Z = (C.submatrix Subtype.val t)ᵀ := by
    simpa [transpose_mul, hz] using congrArg Matrix.transpose hB
  have hdiag (ω : Ω) : (fun j => X ω (t j)) = ![X ω x, X ω y] := by
    funext j
    fin_cases j <;> rfl
  dsimp only
  simp_rw [← hdiag]
  filter_upwards [condDistrib_eq_gaussian hS hB hXY] with u hu
  rw [hu, covariance_eval_multivariateGaussian (posSemidef_gaussianCondCov hS hB)]
  have he := sum_mul_eq_sum_subtype (regCoeff_isRegCoeff y hZ.isUnit).1 (fun i => C x i)
  rw [partialCov, he, gaussianCondCov, ht]
  simp only [Matrix.sub_apply, Matrix.mul_apply, transpose_apply, Matrix.submatrix_apply,
    B, Matrix.of_apply]
  change C x y - _ = C x y - ∑ s : Z, C s.val x * regCoeff C Z y s.val
  congr 1
  exact Finset.sum_congr rfl fun s _ =>
    congrArg (fun c => c * regCoeff C Z y s.val) (congrFun (congrFun hs x) s.val).symm

end CausalInference
