/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedMomentOrderDivergence

/-!
# The moment boundary of the weighted arm mean at the target `t = 2`

The coin trial over the standard exponential feature law at the fixed target `t = 2`, where the
population weight is `w*(y) = exp((y - 2) / 2)`:

* with the outcome `Y = exp(X / 2)` (growth exactly `exp(x / t)`), `E[w* Y] = ∞` and the weighted
  arm mean of either arm exceeds every level with probability tending to one
  (`momentOrderExpLaw_two_exp_half_diverges`);
* with the outcome `Y = exp(X / 4)` (`κ = 1/4 < 1/t = 1/2`), the weighted arm mean converges in
  probability to `1 / (1 - 1/4 · 2) = 2` (`momentOrderExpLaw_two_exp_quarter_tendstoInMeasure`).

## Main results

* `momentOrderExpLaw_two_exp_half_diverges`, `expOutcome_half_growth`,
  `momentOrderExpLaw_two_exp_half_diverges_of_growth`,
  `momentOrderExpLaw_two_exp_quarter_tendstoInMeasure`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace CausalInference

namespace PopulationAdjustment

/-- **Divergence at `t = 2` for `Y = exp(X / 2)`.** In the coin trial over the standard
exponential law at the constant target `2` with the outcome `exp(X / 2)` in both arms,
`E[w* Y] = ∞` and, for every `K`, the probability that the weighted arm mean of arm `a` is at
most `K` tends to zero. -/
theorem momentOrderExpLaw_two_exp_half_diverges (a : Bool) (K : ℝ) :
    ¬ Integrable (fun y => Real.exp (featureLineVec (1 - 1 / 2) ⬝ᵥ
        (y - featureLineVec 2)) * expOutcome (1 / 2) a y) momentOrderExpLaw ∧
      Tendsto (fun n => sharpInstLaw momentOrderExpLaw (expOutcome (1 / 2))
        {ω | sampleBalancedArmMean id (featureLineVec 2)
          (sharpInstSample momentOrderExpLaw (expOutcome (1 / 2))) a n ω ≤ K}) atTop (𝓝 0) :=
  momentOrderExpLaw_exp_outcome_diverges (t := 2) two_pos le_rfl tendsto_const_nhds a K

/-- The outcome `exp(X / 2)` satisfies the growth condition `1 · exp(x / 2) ≤ Y(x)` at `t = 2`
with equality. -/
theorem expOutcome_half_growth (a : Bool) (x : Fin 1 → ℝ) :
    1 * Real.exp (x 0 / 2) ≤ expOutcome (1 / 2) a x := by
  rw [one_mul, expOutcome]
  exact le_of_eq (by ring_nf)

/-- **The growth theorem at `t = 2`.** The divergence of the weighted arm mean for
`Y = exp(X / 2)` from the growth condition with `c = 1`. -/
theorem momentOrderExpLaw_two_exp_half_diverges_of_growth (a : Bool) (K : ℝ) :
    Tendsto (fun n => sharpInstLaw momentOrderExpLaw (expOutcome (1 / 2))
      {ω | sampleBalancedArmMean id (featureLineVec 2)
        (sharpInstSample momentOrderExpLaw (expOutcome (1 / 2))) a n ω ≤ K}) atTop (𝓝 0) :=
  momentOrderExpLaw_tendsto_measure_sampleBalancedArmMean_le_of_growth
    (measurable_expOutcome _) two_pos (tn := fun _ => featureLineVec 2) tendsto_const_nhds a
    one_pos (expOutcome_half_growth a) K

/-- **Convergence at `t = 2` for `Y = exp(X / 4)`.** In the coin trial over the standard
exponential law at the constant target `2` with the outcome `exp(X / 4)` in both arms, the
weighted arm mean of arm `a` converges in probability to `2`. -/
theorem momentOrderExpLaw_two_exp_quarter_tendstoInMeasure (a : Bool) :
    TendstoInMeasure (sharpInstLaw momentOrderExpLaw (expOutcome (1 / 4)))
      (fun n ω => sampleBalancedArmMean id (featureLineVec 2) (sharpInstSample momentOrderExpLaw
        (expOutcome (1 / 4))) a n ω) atTop (fun _ => 2) := by
  have h := momentOrderExpLaw_exp_outcome_tendstoInMeasure (t := 2) two_pos (κ := 1 / 4)
    (by norm_num) (by norm_num) (tn := fun _ => featureLineVec 2) tendsto_const_nhds a
  have hv : (1 : ℝ) / (1 - 1 / 4 * 2) = 2 := by norm_num
  rwa [hv] at h

end PopulationAdjustment

end CausalInference
