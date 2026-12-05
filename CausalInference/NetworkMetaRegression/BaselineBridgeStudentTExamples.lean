/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.BaselineBridgeStudentT
public import CausalInference.Estimation.StudentTPredictiveExamples

/-!
# Examples of prediction for exactly observed baselines

## Main definitions

* `baselineStudentLimitData`: centered samples with unit sample variance.

## Main results

* `baseline_bridge_student_t_four`: the law for observed baselines 1, 2, 3 and 6.
* `baseline_bridge_student_t_limit_example`: convergence to the standard Gaussian law.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory MetaAnalysis Estimation Filter
open scoped Topology

/-- The predictive law for four exactly observed baselines is a Student t law with three
degrees of freedom, location 3, and scale `√(14 / 3) √(5 / 4)`. -/
theorem baseline_bridge_student_t_four :
    (baselineBridgeStudentTProbability (by decide : 2 ≤ 4) studentTReferenceFourData
      (by rw [student_t_reference_four_stats.2]; norm_num) : Measure ℝ) =
      studentTLocationScaleLaw 3 3 (√(14 / 3) * √(5 / 4)) := by
  have h := baseline_bridge_student_t (by decide : 2 ≤ 4) (y := studentTReferenceFourData)
    (by rw [student_t_reference_four_stats.2]; norm_num)
  norm_num [student_t_reference_four_stats.1, student_t_reference_four_stats.2] at h ⊢
  exact h

/-- Two opposite observations rescaled to give unit sample variance, with zeros in the
remaining positions. -/
noncomputable def baselineStudentLimitData (n : ℕ) : Fin (n + 6) → ℝ :=
  let x := √((((n + 6 : ℕ) : ℝ) - 1) / 2)
  Fin.cons x (Fin.cons (-x) (fun _ => 0))

/-- The sample mean is zero and scatter is the sample size minus one. -/
theorem baseline_student_limit_stats (n : ℕ) :
    regMean (baselineStudentLimitData n) = 0 ∧
      regSxx (baselineStudentLimitData n) = (((n + 6 : ℕ) : ℝ) - 1) := by
  have hm : regMean (baselineStudentLimitData n) = 0 := by
    simp [regMean, baselineStudentLimitData, Fin.sum_univ_succ]
  have hn : (6 : ℝ) ≤ ((n + 6 : ℕ) : ℝ) := by exact_mod_cast (show 6 ≤ n + 6 by omega)
  have h : 0 ≤ (((n + 6 : ℕ) : ℝ) - 1) / 2 := by linarith
  refine ⟨hm, ?_⟩
  simp only [regSxx, hm, sub_zero]
  simp only [baselineStudentLimitData, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, neg_sq,
    zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, add_zero, Real.sq_sqrt h]
  ring

/-- The scatter of each centered sample is positive. -/
theorem baseline_student_limit_scatter_pos (n : ℕ) : 0 < regSxx (baselineStudentLimitData n) := by
  rw [(baseline_student_limit_stats n).2]
  have hn : (6 : ℝ) ≤ ((n + 6 : ℕ) : ℝ) := by exact_mod_cast (show 6 ≤ n + 6 by omega)
  linarith

/-- The predictive laws for the centered unit variance samples tend weakly to the
standard Gaussian. -/
theorem baseline_bridge_student_t_limit_example :
    Tendsto (fun n => baselineBridgeStudentTProbability (by omega : 2 ≤ n + 6)
      (baselineStudentLimitData n) (baseline_student_limit_scatter_pos n))
      atTop (𝓝 (baselineBridgeGaussianProbability 0 1)) := by
  apply baseline_bridge_student_t_weak_limit baselineStudentLimitData
    baseline_student_limit_scatter_pos
  · simpa only [(baseline_student_limit_stats _).1] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · refine (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).congr fun n => ?_
    have hn : ((n + 6 : ℕ) : ℝ) - 1 ≠ 0 :=
      ne_of_gt (by simpa only [(baseline_student_limit_stats n).2] using
        baseline_student_limit_scatter_pos n)
    rw [(baseline_student_limit_stats n).2, div_self hn]

end CausalInference.NetworkMetaRegression
