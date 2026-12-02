/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Survival.SurvivalTimeGeneration
public import Mathlib.Probability.Distributions.Exponential

/-!
# Generating survival times: numerical instances

Instances of the general results of `CausalInference.Survival.TimeGeneration`, with the numbers
recomputed.

## Main results

* `exponential_time_instance`: rate `2`, `u = e⁻⁴` gives `T = 2`; `exponential_survival_instance`:
  `P(T > 1) = e⁻²`.
* `weibull_time_instance`: scale `1`, shape `2`, `u = e⁻⁴` gives `T = 2`.
* `gompertz_time_instance`: scale `1`, shape `1`, `u = exp(1 - e)` gives `T = 1`.
* `gompertz_defective_instance`: scale `1`, shape `-1`, `ρ = 1`: the formula is undefined with
  probability `e⁻¹`, and `P(T > 0) = 1 - e⁻¹` on the event where it is defined.
* `gompertz_bound_instance`: for shape `-1` the cumulative hazard stays below `1`.
* `ph_survival_instance`: linear predictor `log 3`, exponential baseline of rate `1`:
  `P(T > 1) = e⁻³`.
* `quantile_instance`: the exponential law of rate `2` of the library has
  `quantile (1 - u) = -log u / 2`.
* `exponential_baseline_instance`: survival `exp(-2 t)` from `ρ = 4` forces `H₀(t) = t / 2`.
* `gompertz_hazard_instance`: the Gompertz hazard with scale `3`, shape `2` at `0` is `3`.

## References

* R. Bender, T. Augustin, M. Blettner, *Generating survival times to simulate Cox proportional
  hazards models*, Statistics in Medicine 24 (2005).
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Real

namespace CausalInference

namespace Survival

namespace TimeGenerationExamples

open TimeGeneration ContinuousTime

theorem mem_Ioo_exp_neg {a : ℝ} (ha : 0 < a) : exp (-a) ∈ Ioo (0 : ℝ) 1 :=
  ⟨exp_pos _, exp_lt_one_iff.2 (neg_lt_zero.2 ha)⟩

theorem exponential_time_instance : genTime (fun t => 2 * t) 1 (exp (-4)) = 2 := by
  rw [genTime_exponential two_pos one_pos (mem_Ioo_exp_neg four_pos), log_exp]
  norm_num

theorem exponential_survival_instance :
    uniformLaw {u | 1 < genTime (fun t => 2 * t) 1 u} = ENNReal.ofReal (exp (-2)) := by
  rw [uniformLaw_genTime_gt (isInvertibleCumHazard_exponential two_pos) one_pos zero_le_one]
  norm_num

theorem weibull_time_instance : genTime (fun t => 1 * t ^ (2 : ℝ)) 1 (exp (-4)) = 2 := by
  rw [genTime_weibull one_pos two_pos one_pos (mem_Ioo_exp_neg four_pos), log_exp]
  rw [show -(-4 : ℝ) / (1 * 1) = 2 ^ (2 : ℝ) by norm_num,
    ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem gompertz_time_instance :
    genTime (gompertzCumHazard 1 1) 1 (exp (1 - exp 1)) = 1 := by
  have h1 : 1 < exp 1 := one_lt_exp_iff.2 one_pos
  have hu : exp (1 - exp 1) ∈ Ioo (0 : ℝ) 1 := by
    have := mem_Ioo_exp_neg (show 0 < exp 1 - 1 by linarith)
    rwa [neg_sub] at this
  rw [genTime_gompertz one_pos one_pos one_pos hu]
  unfold gompertzTime
  rw [log_exp]
  norm_num

theorem gompertz_defective_instance :
    uniformLaw {u | 1 - (-1) * log u / (1 * 1) ≤ 0} = ENNReal.ofReal (exp (-1)) ∧
      uniformLaw {u | 0 < 1 - (-1) * log u / (1 * 1) ∧ 0 < gompertzTime 1 (-1) 1 u} =
        ENNReal.ofReal 1 - ENNReal.ofReal (exp (-1)) := by
  constructor
  · rw [uniformLaw_gompertz_undefined one_pos (by norm_num) one_pos]; norm_num
  · rw [uniformLaw_gompertz_gt_neg one_pos (by norm_num) one_pos le_rfl]
    norm_num [gompertzCumHazard]

theorem gompertz_bound_instance (t : ℝ) : gompertzCumHazard 1 (-1) t < 1 := by
  have := gompertzCumHazard_lt_bound one_pos (by norm_num : (-1 : ℝ) < 0) t
  norm_num at this ⊢; exact this

theorem ph_survival_instance :
    uniformLaw {u | 1 < genTime (fun t => 1 * t) (exp (log 3)) u} =
      ENNReal.ofReal (phSurvival (fun t => 1 * t) (fun x : ℝ => exp x) (log 3) 1) := by
  exact uniformLaw_genTime_gt_ph (isInvertibleCumHazard_exponential one_pos) (fun x => x)
    (log 3) zero_le_one

theorem ph_survival_value : phSurvival (fun t => 1 * t) (fun x : ℝ => exp x) (log 3) 1 =
    exp (-3) := by
  simp [phSurvival, exp_log (by norm_num : (0 : ℝ) < 3)]

theorem quantile_instance {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    BiasAnalysis.Distributions.quantile (expMeasure 2) (1 - u) = -log u / 2 := by
  rw [quantile_one_sub_eq_genTime (isInvertibleCumHazard_exponential one_pos) two_pos
    (fun t ht => by rw [cdf_expMeasure_eq two_pos, ite_eq_left ht, one_mul])
    (fun t ht => by rw [cdf_expMeasure_eq two_pos, ite_eq_right (not_le.2 ht)]) hu,
    genTime_exponential one_pos two_pos hu, one_mul]

theorem exponential_baseline_instance {H : ℝ → ℝ}
    (h : ∀ t, 0 ≤ t → exp (-(4 * H t)) = exp (-(2 * t))) : H 1 = 1 / 2 := by
  rw [cumHazard_linear_of_exponential four_pos h zero_le_one]; norm_num

theorem gompertz_hazard_instance : deriv (gompertzCumHazard 3 2) 0 = 3 := by
  rw [(gompertzCumHazard_hasDerivAt two_ne_zero 0).deriv]; simp

theorem gompertz_not_surjective_instance :
    ∀ t, gompertzCumHazard 2 (-1) t ≠ 2 := by
  intro t
  have := (gompertz_not_surjective two_pos (by norm_num : (-1 : ℝ) < 0)).2.2 t
  norm_num at this; exact this

end TimeGenerationExamples

end Survival

end CausalInference
