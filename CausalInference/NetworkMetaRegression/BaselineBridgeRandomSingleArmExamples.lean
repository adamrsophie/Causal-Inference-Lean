/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.BaselineBridgeRandomSingleArm

/-!
# A one-arm Gaussian baseline bridge example

## Main results

* `baseline_bridge_single_arm_posterior_example` and
  `baseline_bridge_single_arm_marginals_example`: joint and marginal posteriors for one arm.
* `baseline_bridge_single_arm_limit_example`: vague treatment prior and exact data limits.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open Matrix MeasureTheory ProbabilityTheory NetworkMetaAnalysis Filter
open scoped Matrix Topology

/-- The noisy cell intercept 6 gives posterior means `33/8` and `3/2` and posterior
covariance `-3/4` between the baseline and effect. -/
theorem baseline_bridge_single_arm_posterior_example :
    posteriorKernel (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ) (diagonal ![1 / 2])
      (diagonal ![3 / 2, 2]) ![3, 0] ![6] =
      (multivariateGaussian (WithLp.toLp 2 ![33 / 8, 3 / 2])
        !![15 / 16, -(3 / 4); -(3 / 4), 1]).map WithLp.ofLp := by
  have h := baseline_bridge_single_arm_posterior (s := 3 / 2) (V := 2) (v := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) 3 6
  dsimp only at h
  norm_num at h
  exact h

/-- The posterior marginals in the same one-arm model have variances `15/16` and `1`. -/
theorem baseline_bridge_single_arm_marginals_example :
    let post := posteriorKernel (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ) (diagonal ![1 / 2])
      (diagonal ![3 / 2, 2]) ![3, 0] ![6]
    post.map (fun x => x 0) = gaussianReal (33 / 8) (15 / 16 : ℝ).toNNReal ∧
      post.map (fun x => x 1) = gaussianReal (3 / 2) 1 := by
  have h := baseline_bridge_single_arm_marginals (s := 3 / 2) (V := 2) (v := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) 3 6
  dsimp only at h
  norm_num at h
  simpa using h

/-- The baseline returns to its prior and the effect variance tends to 2 as the treatment
prior variance grows. The limiting effect variance tends to `3/2` as noise vanishes. -/
theorem baseline_bridge_single_arm_limit_example :
    Tendsto (fun V : ℝ => baselineBridgeGaussianProbability
      (3 + (3 / 2) / (3 / 2 + V + 1 / 2) * 3) (3 / 2 - (3 / 2) ^ 2 / (3 / 2 + V + 1 / 2))) atTop
        (𝓝 (baselineBridgeGaussianProbability 3 (3 / 2))) ∧
    Tendsto (fun V : ℝ => baselineBridgeGaussianProbability
      (V / (3 / 2 + V + 1 / 2) * 3) (V * 2 / (3 / 2 + V + 1 / 2))) atTop
        (𝓝 (baselineBridgeGaussianProbability 3 2)) ∧
    (3 / 2 : ℝ) ≤ 2 ∧ Tendsto (fun u : ℝ => 3 / 2 + u) (𝓝[>] 0) (𝓝 (3 / 2 : ℝ)) := by
  obtain ⟨hb, he⟩ := baseline_bridge_single_arm_flat_limit (3 / 2) (1 / 2) 3 6
  obtain ⟨hf, hn⟩ :=
    baseline_bridge_single_arm_variance_floor (3 / 2) (v := 1 / 2) (by norm_num)
  have hsum : (3 / 2 : ℝ) + 1 / 2 = 2 := by norm_num
  have hsub : (6 : ℝ) - 3 = 3 := by norm_num
  exact ⟨by simpa only [hsub] using hb, by simpa only [hsub, hsum] using he,
    by simpa only [hsum] using hf, hn⟩

end CausalInference.NetworkMetaRegression
