/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.VarianceComponentMultivariateExistence
public import CausalInference.MetaAnalysis.VarianceComponentExistence

/-!
# A two-dimensional likelihood with equal within study covariances

## Main definitions and results

* `mvMlPlaneData`, `mvMlPlaneV`, `mvMlPlane_closed_form_covariance`.
* `isMaxOn_mvMlLogLik_plane_iff`, `mvMlLogLik_plane_value`.
* `mvMlLogLik_plane_compact_and_exists`.

## References

* E. Demidenko, *Mixed Models: Theory and Applications*, Wiley (2004), p. 283.
-/

@[expose] public section

namespace CausalInference
namespace MetaAnalysis

open Matrix Set

/-- Four observations on the two coordinate axes, paired symmetrically about zero. -/
def mvMlPlaneData : Fin 4 → Fin 2 → ℝ := ![![2, 0], ![-2, 0], ![0, 2], ![0, -2]]

/-- The equal within study covariance is the two-dimensional identity. -/
def mvMlPlaneV : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1

private theorem plane_posDef (i : Fin 4) : (mvMlPlaneV i).PosDef := Matrix.PosDef.one

private theorem plane_sum_zero : ∑ i, mvMlPlaneData i = 0 := by
  ext j
  fin_cases j <;> norm_num [mvMlPlaneData, Fin.sum_univ_four, Finset.sum_apply]

private theorem plane_gls_mean (T : Matrix (Fin 2) (Fin 2) ℝ) :
    mvMlMean mvMlPlaneV mvMlPlaneData T = 0 := by
  unfold mvMlMean mvMlPlaneV
  rw [← mulVec_sum, plane_sum_zero, mulVec_zero, mulVec_zero]

/-- The centered empirical covariance using the ML divisor is `2I`.
Subtracting the common within study covariance gives heterogeneity `I`. -/
theorem mvMlPlane_closed_form_covariance :
    (1 / 4 : ℝ) • (∑ i, vecMulVec (mvMlPlaneData i) (mvMlPlaneData i)) -
      mvMlPlaneV 0 = 1 := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    norm_num [mvMlPlaneData, mvMlPlaneV, Fin.sum_univ_four, vecMulVec,
      Matrix.one_apply, Fin.isValue]

private theorem plane_loglik_zero (T : Matrix (Fin 2) (Fin 2) ℝ) :
    mvMlLogLik mvMlPlaneV mvMlPlaneData 0 T =
      -2 * Real.log ((1 : Matrix (Fin 2) (Fin 2) ℝ) + T).det -
        4 * (((1 : Matrix (Fin 2) (Fin 2) ℝ) + T)⁻¹).trace := by
  simp [mvMlLogLik, mvMlPlaneData, mvMlPlaneV, NetworkMetaAnalysis.glsObjective, Fin.sum_univ_four,
    Fin.sum_univ_two, Matrix.trace, dotProduct, Matrix.mulVec]
  ring

private theorem trace_inv_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A⁻¹.trace = A.trace / A.det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.trace_smul, adjugate_fin_two]
  simp [Matrix.trace, Fin.sum_univ_two, div_eq_mul_inv]
  ring

private theorem trace_sq_sub_det (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef) :
    A.trace ^ 2 - 4 * A.det = (A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1) ^ 2 := by
  have hsym : A 1 0 = A 0 1 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1)
      (NetworkMetaAnalysis.transpose_eq_of_posDef hA)
  rw [det_fin_two, hsym]
  simp only [Matrix.trace, Fin.sum_univ_two, diag_apply]
  ring

/-- The log likelihood at the closed-form fit is `-4 log 2 - 4`. -/
theorem mvMlLogLik_plane_value :
    mvMlLogLik mvMlPlaneV mvMlPlaneData 0 1 = -4 * Real.log 2 - 4 := by
  rw [plane_loglik_zero, trace_inv_fin_two]
  have he : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + 1).det = 4 := by
    simp only [det_fin_two, Matrix.add_apply, Matrix.one_apply]
    norm_num
  have ht : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + 1).trace = 4 := by
    simp only [Matrix.trace, Fin.sum_univ_two, diag_apply, Matrix.add_apply, Matrix.one_apply]
    norm_num
  rw [he, ht, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  ring

private theorem plane_covariance_strict {T : Matrix (Fin 2) (Fin 2) ℝ} (hT : T.PosSemidef)
    (hn : T ≠ 1) :
    mvMlLogLik mvMlPlaneV mvMlPlaneData 0 T < mvMlLogLik mvMlPlaneV mvMlPlaneData 0 1 := by
  let A := (1 : Matrix (Fin 2) (Fin 2) ℝ) + T
  let s := √A.det
  have hA : A.PosDef := Matrix.PosDef.one.add_posSemidef hT
  have hs : 0 < s := Real.sqrt_pos.2 hA.det_pos
  have hsq : s ^ 2 = A.det := Real.sq_sqrt hA.det_pos.le
  have htr : 2 * s ≤ A.trace := by
    refine le_of_not_gt fun h => ?_
    have hpos : 0 < 2 * s + A.trace := by linarith [hA.trace_pos]
    have hh := mul_pos (sub_pos.2 h) hpos
    nlinarith [trace_sq_sub_det A hA, sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1)]
  have hL : mvMlLogLik mvMlPlaneV mvMlPlaneData 0 T =
      -4 * Real.log s - 4 * (A.trace / A.det) := by
    rw [plane_loglik_zero, trace_inv_fin_two]
    change -2 * Real.log A.det - 4 * (A.trace / A.det) = _
    dsimp only [s]
    rw [Real.log_sqrt hA.det_pos.le]
    ring
  have hdiv : 2 / s ≤ A.trace / A.det := by
    calc
      2 / s = (2 * s) / A.det := by rw [← hsq]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right htr hA.det_pos.le
  rw [hL, mvMlLogLik_plane_value]
  by_cases he : s = 2
  · have hne : A.trace ≠ 4 := by
      intro ht
      have hd : A.det = 4 := by linarith [show s ^ 2 = 4 by rw [he]; norm_num]
      have hdiff := trace_sq_sub_det A hA
      rw [ht, hd] at hdiff
      have hd₁ : A 0 0 = A 1 1 := by
        nlinarith [sq_nonneg (A 0 1)]
      have hd₂ : A 0 1 = 0 := by
        nlinarith [sq_nonneg (A 0 0 - A 1 1)]
      have hsym : A 1 0 = A 0 1 :=
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1)
          (NetworkMetaAnalysis.transpose_eq_of_posDef hA)
      have hd₀ : A 0 0 = 2 := by
        simp only [Matrix.trace, Fin.sum_univ_two, diag_apply] at ht
        linarith
      apply hn
      have htwo : A = 1 + 1 := by
        ext j k
        fin_cases j <;> fin_cases k <;>
          norm_num [Matrix.one_apply, hd₀, ← hd₁, hd₂, hsym, Fin.isValue]
      exact add_left_cancel htwo
    rw [he] at htr hsq ⊢
    have hstrict : (4 : ℝ) < A.trace := lt_of_le_of_ne (by linarith) (Ne.symm hne)
    have hc := (lt_div_iff₀ hA.det_pos).2 (show 1 * A.det < A.trace by
      linarith [show (2 : ℝ) ^ 2 = 4 by norm_num])
    linarith
  · have hh := log_add_div_lt (a := 2) (u := s) (v := min s 2)
      (lt_min hs (by norm_num)) (min_le_left _ _) (by rwa [max_eq_right (min_le_right _ _)])
    rw [max_eq_right (min_le_right _ _)] at hh
    norm_num at hh
    linarith

/-- For these four observations and unit within study covariances, the unique global fit has
mean vector zero and heterogeneity matrix equal to the identity. -/
theorem isMaxOn_mvMlLogLik_plane_iff {q : (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ}
    (hq : q ∈ mvMlDomain (Fin 2)) :
    IsMaxOn (fun z => mvMlLogLik mvMlPlaneV mvMlPlaneData z.1 z.2) (mvMlDomain (Fin 2)) q ↔
      q = (0, 1) := by
  have hT : q.2.PosSemidef := hq
  have hmean {T : Matrix (Fin 2) (Fin 2) ℝ} (hT' : T.PosSemidef) :
      IsMaxOn (fun β => mvMlLogLik mvMlPlaneV mvMlPlaneData β T) univ 0 :=
    (isMaxOn_mvMlLogLik_mean_iff plane_posDef mvMlPlaneData hT' 0).2 (plane_gls_mean T).symm
  constructor
  · intro h
    have hβ := (isMaxOn_mvMlLogLik_mean_iff plane_posDef mvMlPlaneData hT q.1).1
      (fun b _ => h (show (b, q.2) ∈ mvMlDomain (Fin 2) from hT))
    rw [plane_gls_mean] at hβ
    refine Prod.ext hβ ?_
    by_contra hn
    have hle := h (show (0, 1) ∈ mvMlDomain (Fin 2) from Matrix.PosSemidef.one)
    change mvMlLogLik mvMlPlaneV mvMlPlaneData 0 1 ≤
      mvMlLogLik mvMlPlaneV mvMlPlaneData q.1 q.2 at hle
    rw [hβ] at hle
    exact (not_le_of_gt (plane_covariance_strict hT hn)) hle
  · rintro rfl ⟨b, T⟩ hz
    have hp : mvMlLogLik mvMlPlaneV mvMlPlaneData b T ≤
        mvMlLogLik mvMlPlaneV mvMlPlaneData 0 T := hmean hz (mem_univ b)
    refine hp.trans ?_
    rcases eq_or_ne T 1 with rfl | ht
    · exact le_rfl
    · exact (plane_covariance_strict hz ht).le

/-- The superlevel at the fitted value is compact, and the general existence theorem
applies to the two-dimensional data with identity within study covariance. -/
theorem mvMlLogLik_plane_compact_and_exists :
    IsCompact {q ∈ mvMlDomain (Fin 2) |
      -4 * Real.log 2 - 4 ≤ mvMlLogLik mvMlPlaneV mvMlPlaneData q.1 q.2} ∧
      ∃ q ∈ mvMlDomain (Fin 2),
        IsMaxOn (fun z => mvMlLogLik mvMlPlaneV mvMlPlaneData z.1 z.2) (mvMlDomain (Fin 2)) q := by
  exact ⟨isCompact_mvMlLogLik_superlevel plane_posDef mvMlPlaneData _,
    exists_isMaxOn_mvMlLogLik plane_posDef mvMlPlaneData⟩

end MetaAnalysis
end CausalInference
