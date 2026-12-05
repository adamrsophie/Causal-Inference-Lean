/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.StudentTMomentMatchMixture

/-!
# Examples of fourth moments and kurtosis

## Main results

* `student_t_moment_match_fourth_example`: fourth central moment 216.
* `student_t_moment_match_kurtosis_example`: kurtosis six.
* `student_t_moment_match_fourth_infinite_example`: an infinite fourth moment.
* `student_t_moment_match_dirac_mixture_example`: moments for a fixed mixing variance.

## References

* A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin (2013),
  *Bayesian Data Analysis*, third edition, CRC Press, Section 3.2.
-/

@[expose] public section

namespace CausalInference.Estimation

open MeasureTheory MetaAnalysis ProbabilityTheory
open scoped ENNReal ProbabilityTheory

/-- At six degrees of freedom and scale two, the fourth central moment is 216. -/
theorem student_t_moment_match_fourth_example :
    let P := studentTLocationScaleLaw 6 3 2
    (∫ x, x ∂P) = 3 ∧ Integrable (fun x => (x - 3) ^ 4) P ∧
      (∫ x, (x - ∫ y, y ∂P) ^ 4 ∂P) = 216 := by
  have h := fourth_central_moment_studentTLocationScaleLaw
    (ν := 6) (σ := 2) (by norm_num) (by norm_num) 3
  norm_num at h
  exact h

/-- At six degrees of freedom the kurtosis is six. -/
theorem student_t_moment_match_kurtosis_example :
    lawKurtosis (studentTLocationScaleLaw 6 3 2) = 6 := by
  have h := kurtosis_studentTLocationScaleLaw (ν := 6) (σ := 2) (by norm_num) (by norm_num) 3
  norm_num at h
  exact h

/-- At four degrees of freedom the fourth moment is infinite. -/
theorem student_t_moment_match_fourth_infinite_example :
    ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂studentTLocationScaleLaw 4 3 2 = ∞ := by
  simpa only [sub_zero] using lintegral_fourth_studentTLocationScaleLaw_eq_top
    (ν := 4) (σ := 2) (by norm_num) le_rfl (by norm_num) 3 0

example :
    (∫⁻ x, ENNReal.ofReal ((x - 3) ^ 4)
        ∂posteriorPredictive (Measure.dirac 2) (studentTNormalVarianceKernel 3)) = 12 := by
  have h := lintegral_fourth_normal_variance_mixture (Measure.dirac 2) 3
    (by rw [ae_dirac_iff (measurableSet_Ici (a := (0 : ℝ)))]; norm_num)
  rw [h, lintegral_dirac]
  norm_num

/-- Mixing at the single variance two gives location three, variance two and kurtosis three. -/
theorem student_t_moment_match_dirac_mixture_example :
    let P := posteriorPredictive (Measure.dirac 2) (studentTNormalVarianceKernel 3)
    (∫ x, x ∂P) = 3 ∧ Var[id; P] = 2 ∧
      (∫ x, (x - 3) ^ 4 ∂P) = 12 ∧ lawKurtosis P = 3 := by
  intro P
  let G := Measure.dirac (2 : ℝ)
  have : IsProbabilityMeasure G := by unfold G; infer_instance
  have hp : ∀ᵐ q ∂G, 0 < q := by
    dsimp only [G]
    rw [ae_dirac_iff (measurableSet_Ioi (a := (0 : ℝ)))]
    norm_num
  have hi : Integrable (fun q : ℝ => q ^ 2) G := integrable_dirac (by simp)
  obtain ⟨_, hm, hv, _, _, hf⟩ := normal_variance_mixture_moments G 3 hp hi
  have hk := (normal_variance_mixture_kurtosis G 3 hp hi).1
  change (∫ x, x ∂P) = 3 at hm
  rw [hm] at hf
  dsimp only [G] at hv hf hk
  rw [integral_dirac] at hv hf
  rw [integral_dirac, integral_dirac] at hk
  norm_num at hf hk
  exact ⟨hm, hv, hf, hk⟩

end CausalInference.Estimation
