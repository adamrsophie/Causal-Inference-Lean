/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.BaselineBridgeRandomSeveral

/-!
# Three Gaussian baseline anchors

## Main results

* `baseline_bridge_three_arm_example`: three exact cells with independent baseline priors.
* `baseline_bridge_three_average_example`: variances of the average under the two priors.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory MetaAnalysis Filter
open scoped ENNReal NNReal Topology

/-- Three exact cell estimates and independent baselines of variance `3/2` give effect
variance `1/2` in the vague effect prior limit. -/
theorem baseline_bridge_three_arm_example :
    Tendsto (fun V : ℝ => Var[id; normalizedPosterior (gaussianReal 0 V.toNNReal)
      (fun g => ENNReal.ofReal (commonEffectLikelihood (fun _ : Fin 3 => 3 / 2) g
        (fun i => (![4, 6, 8] : Fin 3 → ℝ) i - 3)))]) atTop (𝓝 (1 / 2 : ℝ)) ∧
    Tendsto (fun v : ℝ => (3 / 2 + v) / 3) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
  have h := baseline_bridge_several_arm_effect_variance_limit (r := 3) (by decide)
    (s := 3 / 2) (v := 0) (by norm_num) le_rfl 3 ![4, 6, 8]
  have h' := baseline_bridge_several_arm_exact_data_limit (r := 3) (by decide) (3 / 2)
  norm_num at h h'
  exact ⟨h, h'⟩

/-- For three baselines with common mean variance `1/2` and heterogeneity variance 1,
the independent and joint predictive variances of the average are `1/2` and `5/6`. -/
theorem baseline_bridge_three_average_example :
    Var[fun x : Fin 3 → ℝ => (3 : ℝ)⁻¹ * ∑ i, x i;
      Measure.pi fun _ : Fin 3 => gaussianReal 3 (1 + 1 / 2)] = (1 / 2 : ℝ) ∧
    Var[fun p : ℝ × (Fin 3 → ℝ) => (3 : ℝ)⁻¹ * ∑ i, (p.1 + p.2 i);
      (gaussianReal 3 (1 / 2)).prod (Measure.pi fun _ : Fin 3 => gaussianReal 0 1)] = (5 / 6 : ℝ) ∧
    (1 / 2 : ℝ) < 5 / 6 := by
  have hi := baseline_bridge_product_average_variance (r := 3) (by decide) 3 1 (1 / 2)
  have hj := baseline_bridge_joint_average_variance (r := 3) (by decide) 3 1 (1 / 2)
  have hlt := baseline_bridge_average_variance_comparison (r := 3) (by decide) 1 (1 / 2)
  have hi' : (((1 : ℝ≥0) : ℝ) + ((1 / 2 : ℝ≥0) : ℝ)) / ((3 : ℕ) : ℝ) = 1 / 2 := by
    norm_num
  have hj' : ((1 : ℝ≥0) : ℝ) / ((3 : ℕ) : ℝ) + ((1 / 2 : ℝ≥0) : ℝ) = 5 / 6 := by
    norm_num
  have hlo := hlt.1
  have hne : ¬(3 = 1 ∨ (1 / 2 : ℝ≥0) = 0) := by norm_num
  have hneq := mt hlt.2.mp hne
  rw [hi', hj'] at hlo hneq
  rw [hi'] at hi
  rw [hj'] at hj
  exact ⟨by exact_mod_cast hi, by exact_mod_cast hj, lt_of_le_of_ne hlo hneq⟩

end CausalInference.NetworkMetaRegression
