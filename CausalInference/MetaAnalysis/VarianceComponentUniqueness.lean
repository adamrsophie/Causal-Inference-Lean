/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.VarianceComponentExistence
public import CausalInference.MetaAnalysis.RestrictedLikelihoodUniqueScore

/-!
# The profile score for a between study variance

The profile score in the random effects model with known within study variances is the
partial score in the between study variance evaluated at the inverse variance weighted mean.

## Main definitions and results

* `mlProfileScore`, `mlProfileScore_eq_residualSqSum`, `hasDerivAt_mlProfile`,
  `mlProfile_firstOrder`.

## References

* E. Demidenko, *Mixed Models: Theory and Applications*, Wiley (2004), pp. 249 to 253.
-/

@[expose] public section

namespace CausalInference
namespace MetaAnalysis

open Filter Topology Set

variable {ι : Type*} [Fintype ι]

/-- The score in the between study variance after pooling by inverse marginal variance. -/
noncomputable def mlProfileScore (v y : ι → ℝ) (t : ℝ) : ℝ :=
  1 / 2 * ∑ i, ((y i - ivwEstimate (fun j => v j + t) y) ^ 2 - (v i + t)) / (v i + t) ^ 2

/-- The ML score is half the difference between the squared-weight residual sum
and the sum of inverse marginal variances. -/
theorem mlProfileScore_eq_residualSqSum {v : ι → ℝ} (y : ι → ℝ) {t : ℝ}
    (ht : ∀ i, 0 < v i + t) : mlProfileScore v y t =
      1 / 2 * (residualSqSum (fun i => v i + t) y - ∑ i, ivWeight (fun j => v j + t) i) := by
  let s : ι → ℝ := fun i => v i + t
  have he : ∀ i, ((y i - ivwEstimate s y) ^ 2 - s i) / s i ^ 2 =
      ivWeight s i ^ 2 * (y i - ivwEstimate s y) ^ 2 - ivWeight s i := by
    intro i
    have hi : s i ≠ 0 := (ht i).ne'
    unfold ivWeight
    field_simp
  change 1 / 2 * (∑ i, ((y i - ivwEstimate s y) ^ 2 - s i) / s i ^ 2) = _
  simp only [he, Finset.sum_sub_distrib, residualSqSum]
  rfl
/-- The profile has the partial score at the pooled mean wherever marginal variances are
positive. The derivative of the pooling estimate contributes zero to the profile score. -/
theorem hasDerivAt_mlProfile [Nonempty ι] {v : ι → ℝ} (y : ι → ℝ) {t : ℝ}
    (ht : ∀ i, 0 < v i + t) : HasDerivAt (mlProfile v y) (mlProfileScore v y t) t := by
  let s : ι → ℝ := fun i => v i + t
  have hw := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hasDerivAt_ivWeight_add ht i
  have hlog := (hw.log (sum_ivWeight_pos ht).ne').const_mul (1 / 2 : ℝ)
  have h := (hasDerivAt_restrictedLogLik y ht).add hlog
  have hf : mlProfile v y = fun u =>
      restrictedLogLik v y u + 1 / 2 * Real.log (∑ i, ivWeight (fun j => v j + u) i) :=
    funext (mlProfile_eq v y)
  rw [hf]
  convert h using 1
  change mlProfileScore v y t = restrictedScore v y t +
    1 / 2 * ((∑ i, -(ivWeight s i ^ 2)) / ∑ i, ivWeight s i)
  simp only [restrictedScore, cochranQSlope, Finset.sum_neg_distrib, neg_div]
  rw [mlProfileScore_eq_residualSqSum y ht]
  change 1 / 2 * (residualSqSum s y - ∑ i, ivWeight s i) =
    1 / 2 * ((∑ i, ivWeight s i ^ 2 * (y i - ivwEstimate s y) ^ 2) -
      ((∑ i, ivWeight s i) - (∑ i, ivWeight s i ^ 2) / ∑ i, ivWeight s i)) +
    1 / 2 * (-((∑ i, ivWeight s i ^ 2) / ∑ i, ivWeight s i))
  unfold residualSqSum
  ring

/-- The ML profile is differentiable on the feasible half line, with zero score at an
interior maximizer and nonpositive score at a boundary maximizer. -/
theorem mlProfile_firstOrder [Nonempty ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i) (y : ι → ℝ) :
    (∀ t, 0 ≤ t → HasDerivAt (mlProfile v y) (mlProfileScore v y t) t) ∧
      (∀ t, 0 < t → IsMaxOn (mlProfile v y) (Ici 0) t →
        ∑ i, ((y i - ivwEstimate (fun j => v j + t) y) ^ 2 - (v i + t)) / (v i + t) ^ 2 = 0) ∧
      (IsMaxOn (mlProfile v y) (Ici 0) 0 → mlProfileScore v y 0 ≤ 0) := by
  have hd : ∀ t, 0 ≤ t → HasDerivAt (mlProfile v y) (mlProfileScore v y t) t :=
    fun t ht => hasDerivAt_mlProfile y fun i => add_pos_of_pos_of_nonneg (hv i) ht
  refine ⟨hd, fun t ht hm => ?_, fun hm => ?_⟩
  · have h := (hm.isLocalMax (Ici_mem_nhds ht)).hasDerivAt_eq_zero (hd t ht.le)
    unfold mlProfileScore at h
    linarith
  · exact le_of_not_gt fun h =>
      not_isMaxOn_Icc_left_of_hasDerivAt (hd 0 le_rfl) h one_pos
        (hm.of_subset Icc_subset_Ici_self)

end MetaAnalysis
end CausalInference
