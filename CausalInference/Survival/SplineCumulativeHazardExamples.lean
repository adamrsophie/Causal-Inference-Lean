/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Survival.SplineCumulativeHazard

/-!
# Restricted cubic splines for the log cumulative hazard: numerical instances

Boundary knots `0` and `2`, one interior knot `1`, so `φ = 1/2` and
`v(x) = (x - 1)₊³ - (1/2) x₊³ - (1/2)(x - 2)₊³`.

## Main results

* `posPow_deriv_instance`: `x₊³` has derivative `0` at `0`.
* `basis_left_instance`, `basis_right_instance`: `v(-1) = 0` and `v(3) = 1 - 4 - 3 = -6`.
* `spline_right_instance`, `spline_left_instance`: the spline is affine beyond the knots.
* `deriv_instance`, `deriv2_instance`: `v'(3/2) = -21/8`; the second derivative is continuous.
* `weibull_instance`: `γ₀ = log 2`, `γ₁ = 2` give `H(3) = 18`.
* `ph_instance`: a treatment coefficient `log 2` doubles the cumulative hazard.
* `monotone_instance`: `γ₁ = 12`, `γ = 1` satisfy the sufficient condition.
* `interaction_instance`: `s(y) = y`, `β = 0`, `α = 1`, `t = 2`: the cumulative hazard ratio is
  `2` and the hazard ratio is `4`.
* `log_density_instance`: `s(y) = y` at `t = 1` gives `-1`.
* `ph_ratio_instance`: `s(y) = y` and `β = log 2` give hazard ratio `2` at every time.
* `consistency_instance`, `consistency_iff_instance`, `inconsistency_instance`.

## References

* S. C. Freeman, J. R. Carpenter, Research Synthesis Methods 8 (2017).
-/

@[expose] public section

open Set Real

namespace CausalInference

namespace Survival

namespace RoystonParmarExamples

open RoystonParmar

theorem posPow_deriv_instance : HasDerivAt (posPow 3) 0 0 := by
  have := hasDerivAt_posPow (n := 3) (by norm_num) 0
  simpa [posPow] using this

theorem basis_left_instance : rcsBasis 0 2 1 (-1) = 0 :=
  rcsBasis_of_le_kmin (by norm_num) (by norm_num) (by norm_num)

theorem basis_right_instance : rcsBasis 0 2 1 3 = -6 := by
  rw [rcsBasis_of_ge_kmax (by norm_num) (by norm_num) (by norm_num)]; norm_num

theorem knots_mem : ∀ j, (![1] : Fin 1 → ℝ) j ∈ Icc (0 : ℝ) 2 := by
  intro j; fin_cases j; norm_num

theorem spline_right_instance :
    ∃ A B, ∀ x, 2 ≤ x → rcs 0 2 ![1] 0 0 ![1] x = A + B * x :=
  rcs_affine_right (by norm_num) knots_mem 0 0 ![1]

theorem spline_left_instance : rcs 0 2 ![1] 5 7 ![1] (-1) = -2 := by
  rw [rcs_affine_left knots_mem 5 7 ![1] (by norm_num)]; norm_num

theorem deriv_instance : HasDerivAt (rcsBasis 0 2 1) (-21 / 8) (3 / 2) := by
  have := hasDerivAt_rcsBasis 0 2 1 (3 / 2)
  convert this using 1
  norm_num [rcsBasisDeriv, posPow]

theorem deriv2_instance : HasDerivAt (rcsDeriv 0 2 ![1] 0 ![1]) (rcsDeriv2 0 2 ![1] ![1] 1) 1 ∧
    Continuous (rcsDeriv2 0 2 ![1] ![1]) :=
  ⟨hasDerivAt_rcsDeriv ![1] 0 ![1] 1, continuous_rcsDeriv2 ![1] ![1]⟩

theorem spline_deriv_instance : HasDerivAt (rcs 0 2 ![1] 0 0 ![1]) (rcsDeriv 0 2 ![1] 0 ![1] 1) 1 :=
  hasDerivAt_rcs ![1] 0 0 ![1] 1

theorem weibull_instance : rpCumHazard (fun x => log 2 + 2 * x) 3 = 18 := by
  rw [rpCumHazard_weibull _ _ (by norm_num), exp_log two_pos]
  norm_num

theorem weibull_invertible_instance :
    TimeGeneration.IsInvertibleCumHazard fun t => exp (log 2) * t ^ (2 : ℝ) :=
  isInvertibleCumHazard_rp_weibull (log 2) two_pos

theorem ph_instance (s : ℝ → ℝ) (t : ℝ) :
    rpCumHazard (fun y => s y + log 2 * 1) t = 2 * rpCumHazard s t := by
  rw [rpCumHazard_ph, mul_one, exp_log two_pos]

theorem ph_survival_instance (s : ℝ → ℝ) :
    ContinuousTime.expSurvival (rpCumHazard fun y => s y + log 2 * 1) =
      ContinuousTime.phSurvival (rpCumHazard s) (fun x => exp (log 2 * x)) 1 :=
  rpCumHazard_ph_survival s (log 2) 1

theorem monotone_instance : MonotoneOn (rpCumHazard (rcs 0 2 ![1] 0 12 ![1])) (Ioi 0) :=
  rpCumHazard_monotoneOn (by norm_num) knots_mem (by simp; norm_num)

theorem basis_deriv_bound_instance : |rcsBasisDeriv 0 2 1 (3 / 2)| ≤ 12 := by
  have := abs_rcsBasisDeriv_le (x := 3 / 2) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) ≤ 2)
  norm_num at this ⊢; exact this

theorem not_monotone_instance :
    rpCumHazard (rcs 0 2 ![1] 0 0 ![1]) (exp 1) < rpCumHazard (rcs 0 2 ![1] 0 0 ![1]) 1 :=
  rcs_not_monotone

theorem interaction_instance :
    rpCumHazard (fun y => y + 0 + 1 * y) 2 / rpCumHazard (fun y => y) 2 = 2 ∧
      ContinuousTime.curveHazard
          (ContinuousTime.expSurvival (rpCumHazard fun y => y + 0 + 1 * y)) 2 /
        ContinuousTime.curveHazard (ContinuousTime.expSurvival (rpCumHazard fun y => y)) 2 = 4 := by
  have h := hazardRatio_logTime_interaction (s := fun y => y) 0 1 (by norm_num : (0 : ℝ) < 2)
    (hasDerivAt_id _) one_ne_zero
  rw [exp_zero, one_mul, rpow_one] at h
  exact ⟨h.1, by rw [h.2]; norm_num⟩

theorem log_density_instance :
    log (ContinuousTime.curveHazard (ContinuousTime.expSurvival (rpCumHazard fun y => y)) 1 *
        exp (-rpCumHazard (fun y => y) 1)) = -1 := by
  rw [log_density_rp (s := fun y => y) one_pos (hasDerivAt_id' _) one_pos]
  simp

theorem consistency_instance {t : ℝ} (ht : 0 < t) :
    NetworkMetaAnalysis.IsConsistent fun a b : Fin 3 =>
      (log t + ![0, 1, 2] b + ![0, 0, 1] b * log t) -
        (log t + ![0, 1, 2] a + ![0, 0, 1] a * log t) :=
  isConsistent_logCumHazard (fun y => y) _ _ ht

/-- Interaction contrasts that are not consistent make the log cumulative hazard contrasts
inconsistent at some time. -/
theorem consistency_iff_instance :
    ¬ ∀ t, 0 < t → NetworkMetaAnalysis.IsConsistent fun a b : Fin 3 =>
      (![0, 1, 2] b - ![0, 1, 2] a) +
        (if a = 0 ∧ b = 1 then (1 : ℝ) else if a = 1 ∧ b = 0 then -1 else 0) * log t := by
  rw [isConsistent_logCumHazard_iff]
  rintro ⟨-, h⟩
  have := h 0 1 2
  norm_num at this

theorem ph_ratio_instance {t : ℝ} (ht : 0 < t) :
    ContinuousTime.curveHazard
        (ContinuousTime.expSurvival (rpCumHazard fun y => y + log 2)) t /
      ContinuousTime.curveHazard (ContinuousTime.expSurvival (rpCumHazard fun y => y)) t = 2 := by
  rw [hazardRatio_ph (s := fun y => y) (log 2) ht (hasDerivAt_id' _) one_ne_zero, exp_log two_pos]

theorem inconsistency_instance :
    ¬ NetworkMetaAnalysis.IsConsistent (fun a b : Fin 3 => ![0, 1, 2] b - ![0, 1, 2] a +
        (if a = 0 ∧ b = 1 then (1 : ℝ) else 0) - (if a = 1 ∧ b = 0 then 1 else 0)) := by
  rw [isConsistent_inconsistency_iff (c₀ := 2) _ (by decide) (by decide) (by decide)]
  norm_num

end RoystonParmarExamples

end Survival

end CausalInference
