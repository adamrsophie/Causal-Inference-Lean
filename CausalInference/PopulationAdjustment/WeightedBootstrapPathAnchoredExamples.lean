/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedBootstrapPathAnchored
public import CausalInference.PopulationAdjustment.WeightedBootstrapComparisonScaleExamples

/-!
# The anchored comparison on the log scale along almost every path in the two coin model

The two coin model with one matched feature (`exampleRecordLaw`, `φ(x) = 1{x}`, `t = 1/2`) has
weighted arm means `m₀_false = 1/2`, `m₀_true = 2`, and the anchored comparison on the log scale
`log m*_false - log m*_true - d` has limit variance
`E[(2 IF_false - IF_true / 2)²] = 9/4` (`example_bootstrapAnchoredLogVariance`). Every hypothesis
of the almost sure theorems is verified: for every i.i.d. sample of this law, for almost every
data path

* the bootstrap limit law of `√n (T*ₙ - T̂ₙ)` is `N(0, 9/4)`
  (`example_ae_tendstoInDistribution_bootstrapAnchored_log`);
* the rescaled percentile endpoints converge to `3z/2` and `-3z/2`, and both endpoints converge
  to `log (1/2) - log 2 - d` (`example_ae_tendsto_bootstrapAnchored_log_percentile`);
* the rescaled basic endpoints converge to `-3z/2` and `3z/2`, and both endpoints converge to
  `log (1/2) - log 2 - d` (`example_ae_tendsto_bootstrapAnchored_log_basic`).

A probability space carrying such a sample exists
(`exists_example_ae_tendsto_bootstrapAnchored_log_percentile`).

## Main results

* `example_ae_tendstoInDistribution_bootstrapAnchored_log`,
  `example_ae_tendsto_bootstrapAnchored_log_percentile`,
  `example_ae_tendsto_bootstrapAnchored_log_basic`,
  `exists_example_ae_tendsto_bootstrapAnchored_log_percentile`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace CausalInference

namespace PopulationAdjustment

open PointTreatment Bootstrap BiasAnalysis.Distributions

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → Bool × Bool × ℝ}

theorem sqrt_nine_div_four : √(9 / 4 : ℝ) = 3 / 2 := by
  rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **The almost sure limit law of the anchored comparison on the log scale in the two coin
model.** For an i.i.d. sample of the two coin record law and a contrast `d`, for almost every
data path the law of `√n (T*ₙ - T̂ₙ)` under resampling, `T = log m_false - log m_true - d`,
converges weakly to `N(0, 9/4)`. -/
theorem example_ae_tendstoInDistribution_bootstrapAnchored_log (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = exampleRecordLaw) (d : ℝ) :
    ∀ᵐ ω ∂P, TendstoInDistribution (fun (n : ℕ) (y : Fin n → Bool × Bool × ℝ) =>
      √(n : ℝ) * ((Real.log (bootstrapArmMean exampleFeature exampleTarget false n y) -
        Real.log (bootstrapArmMean exampleFeature exampleTarget true n y) - d) -
        (Real.log (sampleBalancedArmMean exampleFeature exampleTarget O false n ω) -
          Real.log (sampleBalancedArmMean exampleFeature exampleTarget O true n ω) - d)))
      atTop (fun x => x) (fun n => resampleLaw O n ω)
      (gaussianReal 0 (9 / 4 : ℝ).toNNReal) := by
  have h := ae_tendstoInDistribution_bootstrapAnchored hO measurable_exampleFeature
    example_bound (by norm_num : (0 : ℝ) < 1 / 2) (by rw [hlaw]; exact example_margin)
    (fun a => by rw [hlaw, example_prob_arm]; norm_num)
    (by rw [hlaw]; exact example_memLp_outcome) d Real.measurable_log
    (Real.hasStrictDerivAt_log (by rw [hlaw, example_tiltArmMean_false]; norm_num))
    (Real.hasStrictDerivAt_log (by rw [hlaw, example_tiltArmMean_true]; norm_num))
  rwa [hlaw, example_tiltArmMean_false, example_tiltArmMean_true,
    example_bootstrapAnchoredLogVariance] at h

/-- **The percentile interval of the anchored comparison on the log scale along almost every
path.** For an i.i.d. sample of the two coin record law, a contrast `d` and `Φ(z) = 1 - α/2`,
for almost every data path `√n (q*ₙ(1 - α/2) - T̂ₙ) → 3z/2`, `√n (q*ₙ(α/2) - T̂ₙ) → -3z/2`, and
both endpoints converge to `log (1/2) - log 2 - d`. -/
theorem example_ae_tendsto_bootstrapAnchored_log_percentile (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = exampleRecordLaw) (d : ℝ) {α z : ℝ}
    (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => √(n : ℝ) * (quantile (bootstrapLaw (fun n y =>
          Real.log (bootstrapArmMean exampleFeature exampleTarget false n y) -
            Real.log (bootstrapArmMean exampleFeature exampleTarget true n y) - d) O n ω)
          (1 - α / 2) - (Real.log (sampleBalancedArmMean exampleFeature exampleTarget O false n ω) -
            Real.log (sampleBalancedArmMean exampleFeature exampleTarget O true n ω) - d)))
        atTop (𝓝 (3 / 2 * z)) ∧
      Tendsto (fun n : ℕ => √(n : ℝ) * (quantile (bootstrapLaw (fun n y =>
          Real.log (bootstrapArmMean exampleFeature exampleTarget false n y) -
            Real.log (bootstrapArmMean exampleFeature exampleTarget true n y) - d) O n ω)
          (α / 2) - (Real.log (sampleBalancedArmMean exampleFeature exampleTarget O false n ω) -
            Real.log (sampleBalancedArmMean exampleFeature exampleTarget O true n ω) - d)))
        atTop (𝓝 (-(3 / 2 * z))) ∧
      Tendsto (fun n : ℕ => quantile (bootstrapLaw (fun n y =>
          Real.log (bootstrapArmMean exampleFeature exampleTarget false n y) -
            Real.log (bootstrapArmMean exampleFeature exampleTarget true n y) - d) O n ω)
          (1 - α / 2)) atTop (𝓝 (Real.log (1 / 2) - Real.log 2 - d)) ∧
      Tendsto (fun n : ℕ => quantile (bootstrapLaw (fun n y =>
          Real.log (bootstrapArmMean exampleFeature exampleTarget false n y) -
            Real.log (bootstrapArmMean exampleFeature exampleTarget true n y) - d) O n ω)
          (α / 2)) atTop (𝓝 (Real.log (1 / 2) - Real.log 2 - d)) := by
  have h := ae_tendsto_bootstrapAnchored_percentile_endpoints hO measurable_exampleFeature
    example_bound (by norm_num : (0 : ℝ) < 1 / 2) (by rw [hlaw]; exact example_margin)
    (fun a => by rw [hlaw, example_prob_arm]; norm_num)
    (by rw [hlaw]; exact example_memLp_outcome) d Real.measurable_log
    (Real.hasStrictDerivAt_log (by rw [hlaw, example_tiltArmMean_false]; norm_num))
    (Real.hasStrictDerivAt_log (by rw [hlaw, example_tiltArmMean_true]; norm_num))
    (by rw [hlaw, example_tiltArmMean_false, example_tiltArmMean_true,
      example_bootstrapAnchoredLogVariance]; norm_num) hz
  rwa [hlaw, example_tiltArmMean_false, example_tiltArmMean_true,
    example_bootstrapAnchoredLogVariance, sqrt_nine_div_four] at h

/-- **The basic interval of the anchored comparison on the log scale along almost every path.**
For an i.i.d. sample of the two coin record law, a contrast `d` and `Φ(z) = 1 - α/2`, for almost
every data path the rescaled basic endpoints converge to `-3z/2` and `3z/2`, and both endpoints
converge to `log (1/2) - log 2 - d`. -/
theorem example_ae_tendsto_bootstrapAnchored_log_basic (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = exampleRecordLaw) (d : ℝ) {α z : ℝ}
    (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => √(n : ℝ) *
          ((2 * (Real.log (sampleBalancedArmMean exampleFeature exampleTarget O false n ω) -
            Real.log (sampleBalancedArmMean exampleFeature exampleTarget O true n ω) - d) -
          quantile (bootstrapLaw (fun n y =>
            Real.log (bootstrapArmMean exampleFeature exampleTarget false n y) -
              Real.log (bootstrapArmMean exampleFeature exampleTarget true n y) - d) O n ω)
            (1 - α / 2)) -
          (Real.log (sampleBalancedArmMean exampleFeature exampleTarget O false n ω) -
            Real.log (sampleBalancedArmMean exampleFeature exampleTarget O true n ω) - d)))
        atTop (𝓝 (-(3 / 2 * z))) ∧
      Tendsto (fun n : ℕ => √(n : ℝ) *
          ((2 * (Real.log (sampleBalancedArmMean exampleFeature exampleTarget O false n ω) -
            Real.log (sampleBalancedArmMean exampleFeature exampleTarget O true n ω) - d) -
          quantile (bootstrapLaw (fun n y =>
            Real.log (bootstrapArmMean exampleFeature exampleTarget false n y) -
              Real.log (bootstrapArmMean exampleFeature exampleTarget true n y) - d) O n ω)
            (α / 2)) -
          (Real.log (sampleBalancedArmMean exampleFeature exampleTarget O false n ω) -
            Real.log (sampleBalancedArmMean exampleFeature exampleTarget O true n ω) - d)))
        atTop (𝓝 (3 / 2 * z)) ∧
      Tendsto (fun n : ℕ =>
          2 * (Real.log (sampleBalancedArmMean exampleFeature exampleTarget O false n ω) -
            Real.log (sampleBalancedArmMean exampleFeature exampleTarget O true n ω) - d) -
          quantile (bootstrapLaw (fun n y =>
            Real.log (bootstrapArmMean exampleFeature exampleTarget false n y) -
              Real.log (bootstrapArmMean exampleFeature exampleTarget true n y) - d) O n ω)
            (1 - α / 2)) atTop (𝓝 (Real.log (1 / 2) - Real.log 2 - d)) ∧
      Tendsto (fun n : ℕ =>
          2 * (Real.log (sampleBalancedArmMean exampleFeature exampleTarget O false n ω) -
            Real.log (sampleBalancedArmMean exampleFeature exampleTarget O true n ω) - d) -
          quantile (bootstrapLaw (fun n y =>
            Real.log (bootstrapArmMean exampleFeature exampleTarget false n y) -
              Real.log (bootstrapArmMean exampleFeature exampleTarget true n y) - d) O n ω)
            (α / 2)) atTop (𝓝 (Real.log (1 / 2) - Real.log 2 - d)) := by
  have h := ae_tendsto_bootstrapAnchored_basic_endpoints hO measurable_exampleFeature
    example_bound (by norm_num : (0 : ℝ) < 1 / 2) (by rw [hlaw]; exact example_margin)
    (fun a => by rw [hlaw, example_prob_arm]; norm_num)
    (by rw [hlaw]; exact example_memLp_outcome) d Real.measurable_log
    (Real.hasStrictDerivAt_log (by rw [hlaw, example_tiltArmMean_false]; norm_num))
    (Real.hasStrictDerivAt_log (by rw [hlaw, example_tiltArmMean_true]; norm_num))
    (by rw [hlaw, example_tiltArmMean_false, example_tiltArmMean_true,
      example_bootstrapAnchoredLogVariance]; norm_num) hz
  rwa [hlaw, example_tiltArmMean_false, example_tiltArmMean_true,
    example_bootstrapAnchoredLogVariance, sqrt_nine_div_four] at h

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- **The almost sure instance is not vacuous**: there is a probability space carrying an
i.i.d. sample of the two coin record law, and on it, for almost every data path, both
percentile endpoints of the anchored comparison on the log scale converge to
`log (1/2) - log 2 - d`. -/
theorem exists_example_ae_tendsto_bootstrapAnchored_log_percentile (d : ℝ) {α z : ℝ}
    (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω, ∃ O : ℕ → Ω → Bool × Bool × ℝ,
      IsProbabilityMeasure P ∧ IsIIDSample O P ∧ P.map (O 0) = exampleRecordLaw ∧
        ∀ᵐ ω ∂P,
          Tendsto (fun n : ℕ => quantile (bootstrapLaw (fun n y =>
              Real.log (bootstrapArmMean exampleFeature exampleTarget false n y) -
                Real.log (bootstrapArmMean exampleFeature exampleTarget true n y) - d) O n ω)
              (1 - α / 2)) atTop (𝓝 (Real.log (1 / 2) - Real.log 2 - d)) ∧
          Tendsto (fun n : ℕ => quantile (bootstrapLaw (fun n y =>
              Real.log (bootstrapArmMean exampleFeature exampleTarget false n y) -
                Real.log (bootstrapArmMean exampleFeature exampleTarget true n y) - d) O n ω)
              (α / 2)) atTop (𝓝 (Real.log (1 / 2) - Real.log 2 - d)) := by
  obtain ⟨Ω, mΩ, P, O, hP, -, hO, hlaw⟩ := exists_exampleSample
  refine ⟨Ω, mΩ, P, O, hP, hO, hlaw, ?_⟩
  filter_upwards [example_ae_tendsto_bootstrapAnchored_log_percentile hO hlaw d hz] with ω h
  exact ⟨h.2.2.1, h.2.2.2⟩

end PopulationAdjustment

end CausalInference
