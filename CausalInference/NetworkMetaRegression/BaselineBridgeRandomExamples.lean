/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.BaselineBridgeRandom

/-!
# Examples of Gaussian prediction for a random baseline bridge

## Main results

* `baseline_bridge_predictive_example` and `baseline_bridge_predictive_limit_example`:
  prediction from two Gaussian baseline estimates.
* `baseline_bridge_reference_growth_example`: the variance floor and limit with unit
  within study and between study variances.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory MetaAnalysis Filter
open scoped ENNReal NNReal Topology

private theorem baseline_bridge_example_parameters (V : ℝ) (y : Fin 2 → ℝ) :
    posteriorMean 0 V (fun _ => 2) y = ((y 0 + y 1) / 2) / (1 / V + 1) ∧
      posteriorVariance V (fun _ : Fin 2 => 2) = 1 / (1 / V + 1) := by
  norm_num [posteriorMean, posteriorVariance, posteriorPrecision, ivwEstimate, ivWeight,
    PopulationAdjustment.weightedMean, Fin.sum_univ_two]
  ring

/-- With observations 2 and 4 and all three input variances equal to one, the predictive law
has mean three halves and variance three halves. -/
theorem baseline_bridge_predictive_example :
    posteriorPredictive
      (normalizedPosterior (gaussianReal 0 1)
        (fun m => ENNReal.ofReal (commonEffectLikelihood (fun _ => 2) m ![2, 4])))
      (baselineBridgeGaussianKernel 1) =
      gaussianReal (3 / 2) (3 / 2 : ℝ).toNNReal := by
  have h := baseline_bridge_predictive (V := 1) one_pos (t := 1) zero_le_one
    (s := fun _ : Fin 2 => 1) (fun _ => one_pos) ![2, 4]
  dsimp only at h
  norm_num at h
  obtain ⟨hm, hv⟩ := baseline_bridge_example_parameters 1 ![2, 4]
  norm_num at hm hv
  rw [h, hm, hv]
  norm_num

/-- The same data with a diverging hyperprior variance yield a Gaussian predictive limit with
mean 3 and variance 2. -/
theorem baseline_bridge_predictive_limit_example :
    Tendsto (fun V => (posteriorMean 0 V (fun _ : Fin 2 => 2) ![2, 4],
      1 + posteriorVariance V (fun _ : Fin 2 => 2))) atTop (𝓝 (3, 2)) ∧
    Tendsto (fun V => baselineBridgeGaussianProbability
      (posteriorMean 0 V (fun _ : Fin 2 => 2) ![2, 4])
      (1 + posteriorVariance V (fun _ : Fin 2 => 2))) atTop
      (𝓝 (baselineBridgeGaussianProbability 3 2)) := by
  have hm : ivwEstimate (fun _ : Fin 2 => 2) ![2, 4] = 3 := by
    norm_num [ivwEstimate, PopulationAdjustment.weightedMean, ivWeight, Fin.sum_univ_two]
  have hv : (1 : ℝ) + 1 / ∑ i, ivWeight (fun _ : Fin 2 => 2) i = 2 := by
    norm_num [ivWeight, Fin.sum_univ_two]
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  constructor
  · simpa only [h2, hm, hv] using baseline_bridge_predictive_parameters_limit
      (t := 1) zero_le_one (s := fun _ : Fin 2 => 1) (fun _ => one_pos) ![2, 4]
  · simpa only [h2, hm, hv] using baseline_bridge_predictive_weak_limit
      (t := 1) zero_le_one (s := fun _ : Fin 2 => 1) (fun _ => one_pos) ![2, 4]

/-- With unit sampling and heterogeneity variances, the flat prior predictive variance is 2 at
two studies and converges to 1 as the number of studies grows. -/
theorem baseline_bridge_reference_growth_example :
    (1 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 1 + (1 + 1) / 2 ∧
    Tendsto (fun n : ℕ => 1 + 2 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (1 : ℝ)) := by
  have h := baseline_bridge_flat_variance_bounds (n := 2) (by decide)
    (B := 1) (t := 1) zero_le_one (s := fun _ => 1) (fun _ => one_pos) (fun _ => le_rfl)
  dsimp only at h
  have hW : (1 : ℝ) + 1 / ∑ i, ivWeight (fun _ : Fin 2 => 1 + 1) i = 2 := by
    norm_num [ivWeight, Fin.sum_univ_two]
  rw [hW] at h
  refine ⟨h.1, h.2, ?_⟩
  have hlim := baseline_bridge_flat_variance_limit (B := 1) (t := 1) zero_le_one
    (s := fun _ _ => 1) (fun _ _ => one_pos) (fun _ _ => le_rfl)
  convert hlim using 2
  norm_num [ivWeight, nsmul_eq_mul]
  field_simp

end CausalInference.NetworkMetaRegression
