/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedBootstrapComparisonScale
public import CausalInference.PopulationAdjustment.WeightedBootstrapExamples

/-!
# Bootstrap coverage of the comparisons on a scale in the example trials

The two coin model with one matched feature (`exampleRecordLaw`, `φ(x) = 1{x}`, `t = 1/2`): the
weighted arm means are `m₀_true = 2` and `m₀_false = 1/2`, with variances `1` and `1/4`. Every
hypothesis of the coverage theorems on a scale is verified:

* the unanchored comparison on the log scale in the treated arm, target `log c - log 2`;
* the unanchored comparison on the logit scale in the control arm, target `logit c - 0`;
* the anchored comparison on the log scale, target `(log (1/2) - log 2) - d`, with limit
  variance `E[(2 IF_false - IF_true / 2)²] = 9/4`.

## Main definitions

* `quarterRecordLaw`: the two coin law with the outcome divided by `4`.

## Main results

* `example_bootstrapAnchoredLogVariance`: `E[(2 IF_false - IF_true / 2)²] = 9/4`.
* `example_bootstrapUnanchored_log_coverage`, `example_bootstrapUnanchored_logit_coverage`,
  `example_bootstrapAnchored_log_coverage`, `exists_example_bootstrapAnchored_log_coverage`.
* `zeroFeature_bootstrapUnanchored_log_coverage`, `zeroFeature_bootstrapUnanchored_logit_coverage`.
* `quarter_bootstrapAnchored_logit_coverage`, `exists_quarter_bootstrapAnchored_logit_coverage`.

The anchored comparison on the logit scale has no instance in this model: the weighted mean of
the treated arm is `2`, outside the domain `(0, 1)` of the logit. It is verified in the rescaled
model `quarterRecordLaw` with outcome `μ_A(X) / 4`, where `m₀_false = 1/8`, `m₀_true = 1/2` and
`E[(64/7 IF_false - 4 IF_true)²] = 225/49`
(`quarter_bootstrapAnchoredLogitVariance`, `quarter_bootstrapAnchored_logit_coverage`,
`exists_quarter_bootstrapAnchored_logit_coverage`).

The one arm trial without matching (`oneArmRecordLaw`, `φ = zeroFeature`, `t = 0`) has
`m₀ = 1/2` and `σ² = 1/4`; the unanchored comparison is verified there on both scales
(`zeroFeature_bootstrapUnanchored_log_coverage`, `zeroFeature_bootstrapUnanchored_logit_coverage`).
Every record is in the treated arm, so the anchored comparison has no instance in that trial.

## References

* B. Efron (1979), *Bootstrap methods: another look at the jackknife*, Annals of Statistics 7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Matrix Set
open scoped Topology ENNReal

namespace CausalInference

namespace PopulationAdjustment

open PointTreatment Bootstrap IndirectComparison

/-- **The limit variance of the anchored comparison on the log scale in the two coin model**:
with `m₀_false = 1/2` and `m₀_true = 2`, `E[(2 IF_false - IF_true / 2)²] = 9/4`. -/
theorem example_bootstrapAnchoredLogVariance :
    ∫ z, ((1 / 2 : ℝ)⁻¹ * weightedArmInfluence exampleRecordLaw exampleFeature exampleTarget
      false z - (2 : ℝ)⁻¹ * weightedArmInfluence exampleRecordLaw exampleFeature exampleTarget
        true z) ^ 2 ∂exampleRecordLaw = 9 / 4 := by
  rw [example_weightedArmInfluence_false, example_weightedArmInfluence_true,
    integral_exampleRecordLaw]
  norm_num [exampleRecord, armIndObs, exampleRegression, exampleInd]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → Bool × Bool × ℝ}

/-- **The unanchored comparison on the log scale in the two coin model.** For an i.i.d. sample
of the two coin record law and a comparator mean `c`, the bootstrap percentile and basic
intervals of `log c - log m*_true` cover `log c - log 2` with probability tending to `1 - α`. -/
theorem example_bootstrapUnanchored_log_coverage (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = exampleRecordLaw) (c : ℝ) {α z : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun n => P.real {ω | Real.log c - Real.log 2 ∈ percentileInterval (bootstrapLaw
        (fun n y => Real.log c - Real.log (bootstrapArmMean exampleFeature exampleTarget true
          n y)) O n ω) α}) atTop (𝓝 (1 - α)) ∧
      Tendsto (fun n => P.real {ω | Real.log c - Real.log 2 ∈ basicInterval (bootstrapLaw
        (fun n y => Real.log c - Real.log (bootstrapArmMean exampleFeature exampleTarget true
          n y)) O n ω)
          (Real.log c - Real.log (sampleBalancedArmMean exampleFeature exampleTarget O true n ω))
          α}) atTop (𝓝 (1 - α)) := by
  have h := tendsto_bootstrapUnanchored_log_coverage hO measurable_exampleFeature example_bound
    (by norm_num : (0 : ℝ) < 1 / 2) (by rw [hlaw]; exact example_margin) true
    (by rw [hlaw, example_prob_arm]; norm_num) (by rw [hlaw]; exact example_memLp_outcome) c
    (by rw [hlaw, example_tiltArmMean_true]; norm_num)
    (by rw [hlaw, example_weightedArmVariance_true]; norm_num) hα hz
  rwa [hlaw, example_tiltArmMean_true] at h

/-- **The unanchored comparison on the logit scale in the two coin model.** For an i.i.d. sample
of the two coin record law and a comparator mean `c`, the bootstrap percentile and basic
intervals of `logit c - logit m*_false` cover `logit c - logit (1/2) = logit c` with probability
tending to `1 - α`. -/
theorem example_bootstrapUnanchored_logit_coverage (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = exampleRecordLaw) (c : ℝ) {α z : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun n => P.real {ω | Real.log (c / (1 - c)) ∈ percentileInterval (bootstrapLaw
        (fun n y => Real.log (c / (1 - c)) -
          Real.log (bootstrapArmMean exampleFeature exampleTarget false n y /
            (1 - bootstrapArmMean exampleFeature exampleTarget false n y))) O n ω) α}) atTop
        (𝓝 (1 - α)) ∧
      Tendsto (fun n => P.real {ω | Real.log (c / (1 - c)) ∈ basicInterval (bootstrapLaw
        (fun n y => Real.log (c / (1 - c)) -
          Real.log (bootstrapArmMean exampleFeature exampleTarget false n y /
            (1 - bootstrapArmMean exampleFeature exampleTarget false n y))) O n ω)
          (Real.log (c / (1 - c)) -
            Real.log (sampleBalancedArmMean exampleFeature exampleTarget O false n ω /
              (1 - sampleBalancedArmMean exampleFeature exampleTarget O false n ω))) α}) atTop
        (𝓝 (1 - α)) := by
  have h := tendsto_bootstrapUnanchored_logit_coverage hO measurable_exampleFeature example_bound
    (by norm_num : (0 : ℝ) < 1 / 2) (by rw [hlaw]; exact example_margin) false
    (by rw [hlaw, example_prob_arm]; norm_num) (by rw [hlaw]; exact example_memLp_outcome) c
    (by rw [hlaw, example_tiltArmMean_false]; norm_num)
    (by rw [hlaw, example_tiltArmMean_false]; norm_num)
    (by rw [hlaw, example_weightedArmVariance_false]; norm_num) hα hz
  have h0 : Real.log ((1 / 2 : ℝ) / (1 - 1 / 2)) = 0 := by norm_num
  rwa [hlaw, example_tiltArmMean_false, h0, sub_zero] at h

/-- **The anchored comparison on the log scale in the two coin model.** For an i.i.d. sample of
the two coin record law and a contrast `d` reported in aggregate, the bootstrap percentile and
basic intervals of `(log m*_false - log m*_true) - d` cover `(log (1/2) - log 2) - d` with
probability tending to `1 - α`; the limit variance is `9/4`. -/
theorem example_bootstrapAnchored_log_coverage (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = exampleRecordLaw) (d : ℝ) {α z : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun n => P.real {ω | Real.log (1 / 2) - Real.log 2 - d ∈ percentileInterval
        (bootstrapLaw (fun n y => Real.log (bootstrapArmMean exampleFeature exampleTarget false
          n y) - Real.log (bootstrapArmMean exampleFeature exampleTarget true n y) - d) O n ω)
          α}) atTop (𝓝 (1 - α)) ∧
      Tendsto (fun n => P.real {ω | Real.log (1 / 2) - Real.log 2 - d ∈ basicInterval
        (bootstrapLaw (fun n y => Real.log (bootstrapArmMean exampleFeature exampleTarget false
          n y) - Real.log (bootstrapArmMean exampleFeature exampleTarget true n y) - d) O n ω)
          (Real.log (sampleBalancedArmMean exampleFeature exampleTarget O false n ω) -
            Real.log (sampleBalancedArmMean exampleFeature exampleTarget O true n ω) - d) α})
        atTop (𝓝 (1 - α)) := by
  have h := tendsto_bootstrapAnchored_log_coverage hO measurable_exampleFeature example_bound
    (by norm_num : (0 : ℝ) < 1 / 2) (by rw [hlaw]; exact example_margin)
    (fun a => by rw [hlaw, example_prob_arm]; norm_num)
    (by rw [hlaw]; exact example_memLp_outcome) d
    (by rw [hlaw, example_tiltArmMean_false]; norm_num)
    (by rw [hlaw, example_tiltArmMean_true]; norm_num)
    (by rw [hlaw, example_tiltArmMean_false, example_tiltArmMean_true,
      example_bootstrapAnchoredLogVariance]; norm_num) hα hz
  rwa [hlaw, example_tiltArmMean_false, example_tiltArmMean_true] at h

/-- **The anchored instance is not vacuous**: there is a probability space carrying an i.i.d.
sample of the two coin record law, and on it the bootstrap percentile interval of the anchored
comparison on the log scale covers `(log (1/2) - log 2) - d` with probability tending to
`1 - α`. -/
theorem exists_example_bootstrapAnchored_log_coverage (d : ℝ) {α z : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω, ∃ O : ℕ → Ω → Bool × Bool × ℝ,
      IsProbabilityMeasure P ∧ IsIIDSample O P ∧ P.map (O 0) = exampleRecordLaw ∧
        Tendsto (fun n => P.real {ω | Real.log (1 / 2) - Real.log 2 - d ∈ percentileInterval
          (bootstrapLaw (fun n y => Real.log (bootstrapArmMean exampleFeature exampleTarget false
            n y) - Real.log (bootstrapArmMean exampleFeature exampleTarget true n y) - d) O n ω)
            α}) atTop (𝓝 (1 - α)) := by
  obtain ⟨Ω, mΩ, P, O, hP, -, hO, hlaw⟩ := exists_exampleSample
  exact ⟨Ω, mΩ, P, O, hP, hO, hlaw, (example_bootstrapAnchored_log_coverage hO hlaw d hα hz).1⟩

/-- **The unanchored comparison on the log scale without matching.** For an i.i.d. sample of
the one arm record law and a comparator mean `c`, the bootstrap percentile and basic intervals of
`log c - log m*_true` cover `log c - log (1/2)` with probability tending to `1 - α`. -/
theorem zeroFeature_bootstrapUnanchored_log_coverage (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = oneArmRecordLaw) (c : ℝ) {α z : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun n => P.real {ω | Real.log c - Real.log (1 / 2) ∈ percentileInterval
        (bootstrapLaw (fun n y => Real.log c - Real.log (bootstrapArmMean zeroFeature 0 true
          n y)) O n ω) α}) atTop (𝓝 (1 - α)) ∧
      Tendsto (fun n => P.real {ω | Real.log c - Real.log (1 / 2) ∈ basicInterval
        (bootstrapLaw (fun n y => Real.log c - Real.log (bootstrapArmMean zeroFeature 0 true
          n y)) O n ω)
          (Real.log c - Real.log (sampleBalancedArmMean zeroFeature 0 O true n ω)) α}) atTop
        (𝓝 (1 - α)) := by
  have h := tendsto_bootstrapUnanchored_log_coverage hO measurable_zeroFeature (B := 0)
    (fun x => by simp [zeroFeature]) one_pos zeroFeature_margin true (zeroFeature_prob_arm hlaw)
    (by rw [hlaw]; exact oneArm_memLp_outcome) c
    (by rw [hlaw, zeroFeature_tiltArmMean]; norm_num)
    (by rw [hlaw, zeroFeature_weightedArmVariance]; norm_num) hα hz
  rwa [hlaw, zeroFeature_tiltArmMean] at h

/-- **The unanchored comparison on the logit scale without matching.** For an i.i.d. sample of
the one arm record law and a comparator mean `c`, the bootstrap percentile and basic intervals of
`logit c - logit m*_true` cover `logit c - logit (1/2) = logit c` with probability tending to
`1 - α`. -/
theorem zeroFeature_bootstrapUnanchored_logit_coverage (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = oneArmRecordLaw) (c : ℝ) {α z : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun n => P.real {ω | Real.log (c / (1 - c)) ∈ percentileInterval (bootstrapLaw
        (fun n y => Real.log (c / (1 - c)) -
          Real.log (bootstrapArmMean zeroFeature 0 true n y /
            (1 - bootstrapArmMean zeroFeature 0 true n y))) O n ω) α}) atTop
        (𝓝 (1 - α)) ∧
      Tendsto (fun n => P.real {ω | Real.log (c / (1 - c)) ∈ basicInterval (bootstrapLaw
        (fun n y => Real.log (c / (1 - c)) -
          Real.log (bootstrapArmMean zeroFeature 0 true n y /
            (1 - bootstrapArmMean zeroFeature 0 true n y))) O n ω)
          (Real.log (c / (1 - c)) -
            Real.log (sampleBalancedArmMean zeroFeature 0 O true n ω /
              (1 - sampleBalancedArmMean zeroFeature 0 O true n ω))) α}) atTop
        (𝓝 (1 - α)) := by
  have h := tendsto_bootstrapUnanchored_logit_coverage hO measurable_zeroFeature (B := 0)
    (fun x => by simp [zeroFeature]) one_pos zeroFeature_margin true (zeroFeature_prob_arm hlaw)
    (by rw [hlaw]; exact oneArm_memLp_outcome) c
    (by rw [hlaw, zeroFeature_tiltArmMean]; norm_num)
    (by rw [hlaw, zeroFeature_tiltArmMean]; norm_num)
    (by rw [hlaw, zeroFeature_weightedArmVariance]; norm_num) hα hz
  have h0 : Real.log ((1 / 2 : ℝ) / (1 - 1 / 2)) = 0 := by norm_num
  rwa [hlaw, zeroFeature_tiltArmMean, h0, sub_zero] at h

section Quarter

/-- The record `(X, A, μ_A(X) / 4)` of the coins `(X, A)`: the two coin record with the outcome
divided by `4`. -/
noncomputable def quarterRecord (q : Bool × Bool) : Bool × Bool × ℝ :=
  (q.1, q.2, exampleRegression q.2 q.1 / 4)

/-- **The rescaled two coin law**: two independent fair coins `X`, `A` and `Y = μ_A(X) / 4`.
Both weighted arm means lie in `(0, 1)`. -/
noncomputable def quarterRecordLaw : Measure (Bool × Bool × ℝ) :=
  uniformPairLaw.map quarterRecord

theorem measurable_quarterRecord : Measurable quarterRecord := measurable_of_countable _

instance : IsProbabilityMeasure quarterRecordLaw := by
  unfold quarterRecordLaw; infer_instance

/-- Almost every record of the rescaled law satisfies `Y = μ_A(X) / 4`. -/
theorem ae_quarterRecordLaw_outcome :
    ∀ᵐ z ∂quarterRecordLaw, z.2.2 = exampleRegression z.2.1 z.1 / 4 := by
  have hm : Measurable fun z : Bool × Bool × ℝ => exampleRegression z.2.1 z.1 / 4 :=
    (measurable_from_prod_countable_left (f := fun q : Bool × Bool => exampleRegression q.2 q.1 / 4)
      fun _ => measurable_of_countable _).comp (measurable_fst.prodMk measurable_snd.fst)
  rw [quarterRecordLaw, ae_map_iff measurable_quarterRecord.aemeasurable
    (measurableSet_eq_fun measurable_snd.snd hm)]
  exact ae_of_all _ fun q => rfl

/-- **Integrals under the rescaled law** are averages over the four coin outcomes. -/
theorem integral_quarterRecordLaw (f : Bool × Bool × ℝ → ℝ) :
    ∫ z, f z ∂quarterRecordLaw = (f (quarterRecord (true, true)) +
      f (quarterRecord (true, false)) + f (quarterRecord (false, true)) +
      f (quarterRecord (false, false))) / 4 := by
  set g : Bool × Bool → ℝ := fun q => f (quarterRecord q)
  have hg : Measurable fun z : Bool × Bool × ℝ => g (z.1, z.2.1) :=
    (measurable_of_countable g).comp (measurable_fst.prodMk measurable_snd.fst)
  have h1 : ∫ z, f z ∂quarterRecordLaw = ∫ z, g (z.1, z.2.1) ∂quarterRecordLaw := by
    refine integral_congr_ae (ae_quarterRecordLaw_outcome.mono fun z hz => ?_)
    obtain ⟨x, s, y⟩ := z
    simp only at hz
    subst hz
    rfl
  rw [h1, quarterRecordLaw, integral_map measurable_quarterRecord.aemeasurable
    hg.aestronglyMeasurable]
  exact integral_uniformPairLaw g

/-- A measurable set of records that does not see the outcome has the same probability under
the rescaled law as under the two coin law. -/
theorem quarterRecordLaw_real_eq {S : Set (Bool × Bool × ℝ)} (hS : MeasurableSet S)
    (hpre : quarterRecord ⁻¹' S = exampleRecord ⁻¹' S) :
    quarterRecordLaw.real S = exampleRecordLaw.real S := by
  rw [quarterRecordLaw, exampleRecordLaw, map_measureReal_apply measurable_quarterRecord hS,
    map_measureReal_apply measurable_exampleRecord hS, hpre]

theorem quarter_margin : ∀ v : Fin 1 → ℝ, ‖v‖ = 1 → (1 / 2 : ℝ) ≤
    quarterRecordLaw.real {z | 1 / 2 ≤ v ⬝ᵥ (exampleFeature z.1 - exampleTarget)} := by
  intro v hv
  have hS : MeasurableSet {z : Bool × Bool × ℝ |
      1 / 2 ≤ v ⬝ᵥ (exampleFeature z.1 - exampleTarget)} :=
    measurableSet_le measurable_const
      ((measurable_of_countable fun x : Bool => v ⬝ᵥ (exampleFeature x - exampleTarget)).comp
        measurable_fst)
  rw [quarterRecordLaw_real_eq hS rfl]
  exact example_margin v hv

theorem quarter_prob_arm (a : Bool) : quarterRecordLaw.real {z | z.2.1 = a} = 1 / 2 := by
  rw [quarterRecordLaw_real_eq (measurableSet_eq_fun measurable_snd.fst measurable_const) rfl]
  exact example_prob_arm a

theorem quarter_memLp_outcome :
    MemLp (fun z : Bool × Bool × ℝ => z.2.2) 2 quarterRecordLaw :=
  MemLp.of_bound measurable_snd.snd.aestronglyMeasurable 1
    (ae_quarterRecordLaw_outcome.mono fun z hz => by
      rw [hz, Real.norm_eq_abs]
      cases z.2.1 <;> cases z.1 <;> norm_num [exampleRegression, exampleInd, abs_div])

/-- The population tilt of the rescaled law is zero. -/
theorem quarter_tiltMinimizer :
    tiltMinimizer quarterRecordLaw exampleFeature exampleTarget = 0 := by
  refine tiltMinimizer_eq_of_balance measurable_exampleFeature example_bound
    (by norm_num : (0 : ℝ) < 1 / 2) quarter_margin fun j => ?_
  simp only [tiltWeight_zero_param, one_mul]
  rw [integral_quarterRecordLaw]
  norm_num [quarterRecord, exampleFeature, exampleTarget, exampleInd]

theorem quarter_weightedArmMass (a : Bool) :
    weightedArmMass quarterRecordLaw exampleFeature exampleTarget a = 1 / 2 := by
  rw [weightedArmMass, quarter_tiltMinimizer]
  simp only [tiltWeight_zero_param, mul_one]
  rw [integral_quarterRecordLaw]
  cases a <;> norm_num [quarterRecord, armIndObs]

theorem quarter_tiltedSecondMoment_inv :
    (tiltedSecondMoment quarterRecordLaw exampleFeature exampleTarget 0)⁻¹ =
      Matrix.of fun _ _ => 4 := by
  have h : tiltedSecondMoment quarterRecordLaw exampleFeature exampleTarget 0 =
      Matrix.of fun _ _ => 1 / 4 := by
    ext j k
    simp only [tiltedSecondMoment, Matrix.of_apply, tiltWeight_zero_param, one_mul]
    rw [integral_quarterRecordLaw]
    norm_num [quarterRecord, exampleFeature, exampleTarget, exampleInd]
  rw [h]
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i; fin_cases j
  norm_num [Matrix.mul_apply]

/-- The weighted mean of the treated arm under the rescaled law is `1/2`. -/
theorem quarter_tiltArmMean_true :
    tiltArmMean quarterRecordLaw exampleFeature exampleTarget true
      (tiltMinimizer quarterRecordLaw exampleFeature exampleTarget) = 1 / 2 := by
  rw [quarter_tiltMinimizer, tiltArmMean]
  simp only [tiltWeight_zero_param, mul_one]
  rw [integral_quarterRecordLaw, integral_quarterRecordLaw]
  norm_num [quarterRecord, armIndObs, exampleRegression, exampleInd]

/-- The weighted mean of the control arm under the rescaled law is `1/8`. -/
theorem quarter_tiltArmMean_false :
    tiltArmMean quarterRecordLaw exampleFeature exampleTarget false
      (tiltMinimizer quarterRecordLaw exampleFeature exampleTarget) = 1 / 8 := by
  rw [quarter_tiltMinimizer, tiltArmMean]
  simp only [tiltWeight_zero_param, mul_one]
  rw [integral_quarterRecordLaw, integral_quarterRecordLaw]
  norm_num [quarterRecord, armIndObs, exampleRegression, exampleInd]

/-- The influence function of the treated arm under the rescaled law:
`IF = 2 (1{A = a} (Y - 1/2) - (1{X} - 1/2) / 4)`. -/
theorem quarter_weightedArmInfluence_true :
    weightedArmInfluence quarterRecordLaw exampleFeature exampleTarget true = fun z =>
      2 * (armIndObs true z * (z.2.2 - 1 / 2) - (exampleInd z.1 - 1 / 2) / 4) := by
  have hm := quarter_tiltArmMean_true
  have hc : weightedCoupling quarterRecordLaw exampleFeature exampleTarget true =
      fun _ => 1 / 16 := by
    funext k
    rw [weightedCoupling, hm, quarter_tiltMinimizer]
    simp only [tiltWeight_zero_param, mul_one]
    rw [integral_quarterRecordLaw]
    norm_num [quarterRecord, armIndObs, exampleRegression, exampleInd, exampleFeature,
      exampleTarget]
  funext z
  rw [weightedArmInfluence, hm, hc, quarter_weightedArmMass, quarter_tiltMinimizer,
    quarter_tiltedSecondMoment_inv]
  simp only [tiltWeight_zero_param, one_mul, mul_one, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, Matrix.of_apply, exampleFeature, exampleTarget]
  ring

/-- The influence function of the control arm under the rescaled law:
`IF = 2 (1{A = a} (Y - 1/8) - (1{X} - 1/2) / 8)`. -/
theorem quarter_weightedArmInfluence_false :
    weightedArmInfluence quarterRecordLaw exampleFeature exampleTarget false = fun z =>
      2 * (armIndObs false z * (z.2.2 - 1 / 8) - (exampleInd z.1 - 1 / 2) / 8) := by
  have hm := quarter_tiltArmMean_false
  have hc : weightedCoupling quarterRecordLaw exampleFeature exampleTarget false =
      fun _ => 1 / 32 := by
    funext k
    rw [weightedCoupling, hm, quarter_tiltMinimizer]
    simp only [tiltWeight_zero_param, mul_one]
    rw [integral_quarterRecordLaw]
    norm_num [quarterRecord, armIndObs, exampleRegression, exampleInd, exampleFeature,
      exampleTarget]
  funext z
  rw [weightedArmInfluence, hm, hc, quarter_weightedArmMass, quarter_tiltMinimizer,
    quarter_tiltedSecondMoment_inv]
  simp only [tiltWeight_zero_param, one_mul, mul_one, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, Matrix.of_apply, exampleFeature, exampleTarget]
  ring

/-- **The limit variance of the anchored comparison on the logit scale in the rescaled model**:
with `m₀_false = 1/8` and `m₀_true = 1/2`, the logit derivatives are `64/7` and `4`, and
`E[(64/7 IF_false - 4 IF_true)²] = 225/49`. -/
theorem quarter_bootstrapAnchoredLogitVariance :
    ∫ z, (1 / ((1 / 8 : ℝ) * (1 - 1 / 8)) *
      weightedArmInfluence quarterRecordLaw exampleFeature exampleTarget false z -
      1 / ((1 / 2 : ℝ) * (1 - 1 / 2)) *
        weightedArmInfluence quarterRecordLaw exampleFeature exampleTarget true z) ^ 2
      ∂quarterRecordLaw = 225 / 49 := by
  rw [quarter_weightedArmInfluence_false, quarter_weightedArmInfluence_true,
    integral_quarterRecordLaw]
  norm_num [quarterRecord, armIndObs, exampleRegression, exampleInd]

/-- **The anchored comparison on the logit scale in the rescaled two coin model.** For an
i.i.d. sample of the rescaled law and a contrast `d` reported in aggregate, the bootstrap
percentile and basic intervals of `(logit m*_false - logit m*_true) - d` cover
`logit (1/8) - logit (1/2) - d = log (1/7) - d` with probability tending to `1 - α`; the limit
variance is `225/49`. -/
theorem quarter_bootstrapAnchored_logit_coverage (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = quarterRecordLaw) (d : ℝ) {α z : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun n => P.real {ω | Real.log ((1 / 8 : ℝ) / (1 - 1 / 8)) - d ∈
        percentileInterval (bootstrapLaw (fun n y =>
          Real.log (bootstrapArmMean exampleFeature exampleTarget false n y /
            (1 - bootstrapArmMean exampleFeature exampleTarget false n y)) -
          Real.log (bootstrapArmMean exampleFeature exampleTarget true n y /
            (1 - bootstrapArmMean exampleFeature exampleTarget true n y)) - d) O n ω) α})
        atTop (𝓝 (1 - α)) ∧
      Tendsto (fun n => P.real {ω | Real.log ((1 / 8 : ℝ) / (1 - 1 / 8)) - d ∈
        basicInterval (bootstrapLaw (fun n y =>
          Real.log (bootstrapArmMean exampleFeature exampleTarget false n y /
            (1 - bootstrapArmMean exampleFeature exampleTarget false n y)) -
          Real.log (bootstrapArmMean exampleFeature exampleTarget true n y /
            (1 - bootstrapArmMean exampleFeature exampleTarget true n y)) - d) O n ω)
          (Real.log (sampleBalancedArmMean exampleFeature exampleTarget O false n ω /
              (1 - sampleBalancedArmMean exampleFeature exampleTarget O false n ω)) -
            Real.log (sampleBalancedArmMean exampleFeature exampleTarget O true n ω /
              (1 - sampleBalancedArmMean exampleFeature exampleTarget O true n ω)) - d) α})
        atTop (𝓝 (1 - α)) := by
  have h := tendsto_bootstrapAnchored_logit_coverage hO measurable_exampleFeature example_bound
    (by norm_num : (0 : ℝ) < 1 / 2) (by rw [hlaw]; exact quarter_margin)
    (fun a => by rw [hlaw, quarter_prob_arm]; norm_num)
    (by rw [hlaw]; exact quarter_memLp_outcome) d
    (by rw [hlaw, quarter_tiltArmMean_false]; norm_num)
    (by rw [hlaw, quarter_tiltArmMean_false]; norm_num)
    (by rw [hlaw, quarter_tiltArmMean_true]; norm_num)
    (by rw [hlaw, quarter_tiltArmMean_true]; norm_num)
    (by rw [hlaw, quarter_tiltArmMean_false, quarter_tiltArmMean_true,
      quarter_bootstrapAnchoredLogitVariance]; norm_num) hα hz
  have h0 : Real.log ((1 / 2 : ℝ) / (1 - 1 / 2)) = 0 := by norm_num
  rw [hlaw, quarter_tiltArmMean_false, quarter_tiltArmMean_true] at h
  beta_reduce at h
  rwa [h0, sub_zero] at h

/-- **The rescaled anchored instance is not vacuous**: there is a probability space carrying an
i.i.d. sample of the rescaled law, and on it the bootstrap percentile interval of the anchored
comparison on the logit scale covers `logit (1/8) - d` with probability tending to `1 - α`. -/
theorem exists_quarter_bootstrapAnchored_logit_coverage (d : ℝ) {α z : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω, ∃ O : ℕ → Ω → Bool × Bool × ℝ,
      IsProbabilityMeasure P ∧ IsIIDSample O P ∧ P.map (O 0) = quarterRecordLaw ∧
        Tendsto (fun n => P.real {ω | Real.log ((1 / 8 : ℝ) / (1 - 1 / 8)) - d ∈
          percentileInterval (bootstrapLaw (fun n y =>
            Real.log (bootstrapArmMean exampleFeature exampleTarget false n y /
              (1 - bootstrapArmMean exampleFeature exampleTarget false n y)) -
            Real.log (bootstrapArmMean exampleFeature exampleTarget true n y /
              (1 - bootstrapArmMean exampleFeature exampleTarget true n y)) - d) O n ω) α})
          atTop (𝓝 (1 - α)) := by
  obtain ⟨Ω, mΩ, P, O, hP, -, hO, hlaw⟩ := exists_isIIDSample quarterRecordLaw
  exact ⟨Ω, mΩ, P, O, hP, hO, (hlaw 0).map_eq,
    (quarter_bootstrapAnchored_logit_coverage hO (hlaw 0).map_eq d hα hz).1⟩

end Quarter

end PopulationAdjustment

end CausalInference
