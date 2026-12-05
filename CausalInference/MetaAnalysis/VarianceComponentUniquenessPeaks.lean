/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.VarianceComponentUniqueness

/-!
# Two interior peaks of the maximum likelihood profile

The variances `(1, 1, 1000, 1000)` and estimates `(-2, 2, -100, 100)` give two
distinct interior local maximizers of the maximum likelihood profile.

## Main definitions and results

* `mlPeakVar`, `mlPairedEstimates`, `mlProfileScore_paired`.
* `mlProfile_two_interior_peaks`.

## References

* E. Demidenko, *Mixed Models: Theory and Applications*, Wiley (2004), p. 251.
-/

@[expose] public section

namespace CausalInference
namespace MetaAnalysis

open Set PopulationAdjustment

/-- The small and large variances in a four study model, each repeated twice. -/
def mlPeakVar : Fin 4 → ℝ := ![1, 1, 1000, 1000]

/-- Paired observations symmetric around zero within each variance group. -/
def mlPairedEstimates (a b : ℝ) : Fin 4 → ℝ := ![-a, a, -b, b]

/-- Both within study variances are positive. -/
theorem mlPeakVar_pos (i : Fin 4) : 0 < mlPeakVar i := by
  fin_cases i <;> norm_num [mlPeakVar]

/-- In the paired model the inverse variance weighted mean vanishes. -/
theorem ivwEstimate_mlPairedEstimates (a b t : ℝ) :
    ivwEstimate (fun i => mlPeakVar i + t) (mlPairedEstimates a b) = 0 := by
  simp [ivwEstimate, weightedMean, ivWeight, mlPeakVar, mlPairedEstimates, Fin.sum_univ_four]

/-- The score reduces to the sum of the two variance groups' residual terms. -/
theorem mlProfileScore_paired (a b t : ℝ) :
    mlProfileScore mlPeakVar (mlPairedEstimates a b) t =
      (a ^ 2 - (1 + t)) / (1 + t) ^ 2 + (b ^ 2 - (1000 + t)) / (1000 + t) ^ 2 := by
  rw [mlProfileScore, ivwEstimate_mlPairedEstimates]
  simp only [mlPeakVar, mlPairedEstimates, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons,
    sub_zero, neg_sq]
  ring

/-- The score has signs positive, negative, positive, negative at the rational endpoints
`0, 10, 500, 10000`, respectively. -/
theorem mlProfileScore_two_interior_peaks :
    0 < mlProfileScore mlPeakVar (mlPairedEstimates 2 100) 0 ∧
      mlProfileScore mlPeakVar (mlPairedEstimates 2 100) 10 < 0 ∧
      0 < mlProfileScore mlPeakVar (mlPairedEstimates 2 100) 500 ∧
      mlProfileScore mlPeakVar (mlPairedEstimates 2 100) 10000 < 0 := by
  norm_num [mlProfileScore_paired]

/-- The profile has one local maximizer in `(0, 10)` and another in `(500, 10000)`. -/
theorem mlProfile_two_interior_peaks :
    ∃ a ∈ Ioo (0 : ℝ) 10, ∃ b ∈ Ioo (500 : ℝ) 10000,
      IsLocalMax (mlProfile mlPeakVar (mlPairedEstimates 2 100)) a ∧
        IsLocalMax (mlProfile mlPeakVar (mlPairedEstimates 2 100)) b := by
  have hd := (mlProfile_firstOrder mlPeakVar_pos (mlPairedEstimates 2 100)).1
  obtain ⟨h₀, h₁, h₂, h₃⟩ := mlProfileScore_two_interior_peaks
  obtain ⟨a, ha, -, hA⟩ := exists_isLocalMax_Ioo_of_hasDerivAt
    (fun t ht => hd t ht.1) h₀ h₁ (by norm_num)
  obtain ⟨b, hb, -, hB⟩ := exists_isLocalMax_Ioo_of_hasDerivAt
    (fun t ht => hd t (le_trans (by norm_num) ht.1)) h₂ h₃ (by norm_num)
  exact ⟨a, ha, b, hb, hA, hB⟩

end MetaAnalysis
end CausalInference
