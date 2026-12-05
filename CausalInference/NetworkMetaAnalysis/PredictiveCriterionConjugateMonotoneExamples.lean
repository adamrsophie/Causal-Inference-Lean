/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.PredictiveCriterionConjugateMonotone

/-!
# Two observation examples for the conjugate leave one out score

## Main results

* `zero_data_conjLooScore_slope` computes the right derivative at zero.
* `zero_data_conjLooScore_peak` computes a maximizing weight of one.
* `zero_data_conjLooScore_centered` gives strict increase with a centered prior.
* `zero_data_conjLooScore_far_prior` rules out a maximum at zero for a distant prior.

## References

* A. Gelman, J. Hwang and A. Vehtari, *Understanding predictive information criteria for
  Bayesian models*, Statistics and Computing 24 (2014), 997 to 1016, section 4.2.
-/

@[expose] public section

namespace CausalInference.NetworkMetaAnalysis

open Set

private theorem zeroData_mean : MetaAnalysis.regMean (fun _ : Fin 2 => (0 : ℝ)) = 0 := by
  simp [MetaAnalysis.regMean]

private theorem zeroData_ss : withinSS (fun _ : Fin 2 => (0 : ℝ)) = 0 := by
  simp [withinSS, zeroData_mean]

/-- With two zero observations, the derivative at zero is `1/2` even for prior mean ten. -/
theorem zero_data_conjLooScore_slope :
    HasDerivWithinAt (conjLooScore 1 10 (fun _ : Fin 2 => 0)) (1 / 2) (Ici 0) 0 := by
  have h := hasDerivWithinAt_conjLooScore (s := 1) (m := 0) (by norm_num)
    (ι := Fin 2) (by simp) (by norm_num) 10 (fun _ => 0)
  norm_num [conjLooSlopeNumerator, zeroData_mean, zeroData_ss] at h ⊢
  exact h

/-- With two zero observations, prior mean one, and variance `7/6`, only weight one maximizes. -/
theorem zero_data_conjLooScore_peak (m : ℝ) (hm : m ∈ Ici (0 : ℝ)) :
    IsMaxOn (conjLooScore (7 / 6) 1 (fun _ : Fin 2 => 0)) (Ici 0) m ↔ m = 1 := by
  have h := conjLooScore_monotonicity (s := 7 / 6) (by norm_num) (ι := Fin 2)
    (by simp) 1 (fun _ => 0)
  dsimp only at h
  have hq : ¬ 0 ≤ conjLooSlopeNumerator (Fintype.card (Fin 2)) (withinSS (fun _ : Fin 2 => 0))
      (Fintype.card (Fin 2) * (MetaAnalysis.regMean (fun _ : Fin 2 => 0) - 1) ^ 2) (7 / 6) 1 := by
    norm_num [conjLooSlopeNumerator, zeroData_mean, zeroData_ss]
  rw [ite_eq_right hq] at h
  obtain ⟨r, -, hroot, -, -, hmax⟩ := h
  have hr := (hroot 1 zero_le_one).mp (by
    norm_num [conjLooSlopeNumerator, zeroData_mean, zeroData_ss])
  have hh := hmax m hm
  rw [← hr] at hh
  exact hh

/-- With two zero observations and a centered prior, the unit variance score strictly increases. -/
theorem zero_data_conjLooScore_centered :
    StrictMonoOn (conjLooScore 1 0 (fun _ : Fin 2 => 0)) (Ici 0) := by
  simpa only [zeroData_mean] using
    conjLooScore_strictMonoOn_of_eq_mean (s := 1) (by norm_num) (ι := Fin 2)
      (by simp) (fun _ => 0)

/-- With two zero observations and prior mean ten, zero does not maximize the score. -/
theorem zero_data_conjLooScore_far_prior :
    ¬ IsMaxOn (conjLooScore 1 10 (fun _ : Fin 2 => 0)) (Ici 0) 0 :=
  conjLooScore_zero_not_max (s := 1) (by norm_num) (ι := Fin 2) (by simp) 10 (fun _ => 0)

end CausalInference.NetworkMetaAnalysis
