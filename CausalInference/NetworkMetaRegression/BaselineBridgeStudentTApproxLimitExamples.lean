/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.BaselineBridgeStudentTApproxLimit

/-!
# Examples of Student t moment matching

## Main results

* `baseline_match_six_example`: variance and kurtosis both equal to six.
* `baseline_match_gaussian_limit_example`: weak convergence at mean three and variance six.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089, Section 2.2.1.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory Estimation ProbabilityTheory Filter
open scoped ProbabilityTheory Topology

/-- A variance of six and a kurtosis of six give six degrees of freedom and scale two. -/
theorem baseline_match_six_example :
    (∃! p : ℝ × ℝ, 4 < p.1 ∧ 0 < p.2 ∧
      Var[id; studentTLocationScaleLaw p.1 3 p.2] = 6 ∧
      lawKurtosis (studentTLocationScaleLaw p.1 3 p.2) = 6) ∧
      studentTMomentMatchDF 6 = 6 ∧ studentTMomentMatchScale 6 6 = 2 ∧
      Var[id; studentTLocationScaleLaw 6 3 2] = 6 ∧
      lawKurtosis (studentTLocationScaleLaw 6 3 2) = 6 := by
  have hdf : studentTMomentMatchDF 6 = 6 := by norm_num [studentTMomentMatchDF]
  have hs : studentTMomentMatchScale 6 6 = 2 := by
    rw [studentTMomentMatchScale, hdf]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hm := (student_t_moment_match_iff (ν := 6) (σ := 2) 3 (v := 6) (κ := 6)
    (by norm_num)).2 ⟨by norm_num, hdf.symm, hs.symm⟩
  exact ⟨(existsUnique_student_t_moment_match_iff 3 (by norm_num)).2 (by norm_num),
    hdf, hs, hm.2.2.1, hm.2.2.2⟩

/-- With kurtosis `3 + 6 / (n + 1)`, the matched laws converge to the Gaussian of
mean three and variance six. -/
theorem baseline_match_gaussian_limit_example :
    Tendsto (fun n : ℕ => matchedStudentTProbability 3 (v := 6) (by norm_num)
      (κ := 3 + 6 / ((n : ℝ) + 1))
      (by linarith [show 0 < 6 / ((n : ℝ) + 1) by positivity])) atTop
      (𝓝 (baselineBridgeGaussianProbability 3 6)) := by
  apply matched_student_t_gaussian_limit
  have hc : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  simpa only [div_eq_mul_inv, Function.comp_def, mul_zero, add_zero] using
    ((tendsto_inv_atTop_zero.comp hc).const_mul (6 : ℝ)).const_add (3 : ℝ)

end CausalInference.NetworkMetaRegression
