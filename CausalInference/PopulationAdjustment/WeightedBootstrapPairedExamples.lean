/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedBootstrapPairedCoverage
public import CausalInference.PopulationAdjustment.WeightedBootstrapPairedBasic
public import CausalInference.PopulationAdjustment.WeightedBootstrapExamples

/-!
# Instances of the bootstrap with a resampled or an estimated aggregate

The comparator records are fair coins `B ∈ {0, 1}` (law `halfLaw`, value `f = coinVal`), so
`c₀ = 1/2` and `τ² = Var f(B) = 1/4` (`variance_coinVal_halfLaw`). They are paired with two index
trials:

* the two coin model with one matched feature (`exampleRecordLaw`): in the treated arm `m₀ = 2`
  and `σ² = 1`, so the limit variance with the aggregate resampled is
  `σ² + τ² = 5/4` (`example_paired_integral_sq_influence`), and the bootstrap percentile and basic
  intervals of `B̄* - m*` cover `1/2 - 2` with probability tending to `1 - α`
  (`example_paired_coverage`);
* the one arm trial without matching (`oneArmRecordLaw`, `zeroFeature`): `m₀ = 1/2`, `σ² = 1/4`,
  `σ² + τ² = 1/2`, and the intervals cover `0` (`zeroFeature_paired_coverage`).

When the aggregate is estimated by `B̄ₙ` but held fixed under resampling, in the two coin model the
basic interval covers `1/2 - 2` with probability tending to `F(z) - F(-z)`, `F` the distribution
function of `N(0, 5/4)`, which is strictly below `1 - α`
(`example_estimatedAggregate_basic_coverage`).

Every hypothesis of the general theorems is discharged, and the samples exist
(`exists_example_paired_coverage`).

## Main results

* `variance_coinVal_halfLaw`, `example_paired_integral_sq_influence`.
* `example_isIIDSample_pairedSample`, `example_isBootstrapLinear_paired`,
  `example_paired_isAsymptoticallyLinear`.
* `example_paired_isBernsteinVonMisesWeak`, `example_paired_coverage`.
* `zeroFeature_paired_integral_sq_influence`, `zeroFeature_paired_coverage`.
* `example_estimatedAggregate_basic_coverage`.
* `exists_example_paired_coverage`.

## References

* B. Efron (1979), *Bootstrap methods: another look at the jackknife*, Annals of Statistics 7.
* J. E. Signorovitch and coauthors, PharmacoEconomics 28 (2010).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Matrix Set
open scoped Topology ENNReal

namespace CausalInference

namespace PopulationAdjustment

open PointTreatment Bootstrap IndirectComparison EffectMeasure PosteriorLimit

/-- The mean of a fair coin is `1/2`. -/
theorem integral_coinVal_halfLaw : ∫ b, coinVal b ∂halfLaw = 1 / 2 := by
  rw [integral_halfLaw]; norm_num [coinVal]

/-- **The comparator variance**: a fair coin has variance `τ² = 1/4`. -/
theorem variance_coinVal_halfLaw : Var[coinVal; halfLaw] = 1 / 4 := by
  rw [variance_eq_integral measurable_coinVal.aemeasurable, integral_coinVal_halfLaw,
    integral_halfLaw]
  norm_num [coinVal]

theorem memLp_coinVal_halfLaw : MemLp coinVal 2 halfLaw :=
  MemLp.of_bound measurable_coinVal.aestronglyMeasurable 1
    (ae_of_all _ fun b => by unfold coinVal; split_ifs <;> norm_num)

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
  {O : ℕ → Ω₁ → Bool × Bool × ℝ} {Bc : ℕ → Ω₂ → Bool}

/-! ### The two coin model paired with fair coins -/

/-- **The paired sample in the two coin model** is i.i.d. under `P₁ ⊗ P₂`, and a paired record
has the law `exampleRecordLaw ⊗ halfLaw`. -/
theorem example_isIIDSample_pairedSample (hOm : ∀ i, Measurable (O i)) (hO : IsIIDSample O P₁)
    (hlaw : P₁.map (O 0) = exampleRecordLaw) (hBm : ∀ i, Measurable (Bc i))
    (hBc : IsIIDSample Bc P₂) (hlawB : P₂.map (Bc 0) = halfLaw) :
    IsIIDSample (pairedSample O Bc) (P₁.prod P₂) ∧
      (P₁.prod P₂).map (pairedSample O Bc 0) = exampleRecordLaw.prod halfLaw := by
  refine ⟨isIIDSample_pairedSample hOm hBm hO hBc, ?_⟩
  rw [map_pairedSample hOm hBm, hlaw, hlawB]

/-- **Bootstrap linearity in the two coin model with a resampled aggregate**: the paired
statistic `B̄*ₙ - m*ₙ` of the treated arm is bootstrap linear with influence function
`ψ(z) = (1{z.2} - 1/2) - IF(z.1)`. -/
theorem example_isBootstrapLinear_paired (hO : IsIIDSample O P₁)
    (hlaw : P₁.map (O 0) = exampleRecordLaw) :
    IsBootstrapLinear (P₁.prod P₂) (pairedSample O Bc)
      (pairedUnanchoredStat exampleFeature exampleTarget true coinVal)
      (pairedInfluence exampleRecordLaw exampleFeature exampleTarget true coinVal (1 / 2)) := by
  have h := isBootstrapLinear_pairedUnanchoredStat (Bc := Bc) (P₂ := P₂) hO
    measurable_exampleFeature example_bound (by norm_num : (0 : ℝ) < 1 / 2)
    (by rw [hlaw]; exact example_margin) true (by rw [hlaw, example_prob_arm]; norm_num)
    (by rw [hlaw]; exact example_memLp_outcome) coinVal (1 / 2)
  rwa [hlaw] at h

/-- **Asymptotic linearity in the two coin model with an estimated aggregate**: the estimate
`B̄ₙ - m̂ₙ` on the paired sample is asymptotically linear at `1/2 - 2` with influence function
`ψ(z) = (1{z.2} - 1/2) - IF(z.1)`. -/
theorem example_paired_isAsymptoticallyLinear (hO : IsIIDSample O P₁)
    (hlaw : P₁.map (O 0) = exampleRecordLaw) (hBm : ∀ i, Measurable (Bc i))
    (hlawB : P₂.map (Bc 0) = halfLaw) :
    IsAsymptoticallyLinear (fun n ω => pairedUnanchoredStat exampleFeature exampleTarget true
        coinVal n (dataPrefix (pairedSample O Bc) n ω)) (1 / 2 - 2)
      (pairedInfluence exampleRecordLaw exampleFeature exampleTarget true coinVal (1 / 2))
      (pairedSample O Bc) (P₁.prod P₂) := by
  have h := pairedUnanchored_isAsymptoticallyLinear (Bc := Bc) (P₂ := P₂) hO
    measurable_exampleFeature example_bound (by norm_num : (0 : ℝ) < 1 / 2)
    (by rw [hlaw]; exact example_margin) true (by rw [hlaw, example_prob_arm]; norm_num)
    (by rw [hlaw]; exact example_memLp_outcome) (hBm 0) measurable_coinVal
    (by rw [hlawB]; exact memLp_coinVal_halfLaw)
  rwa [hlaw, hlawB, integral_coinVal_halfLaw, example_tiltArmMean_true] at h

/-- **The limit variance in the two coin model with a resampled aggregate**:
`E ψ(O'_0)² = σ² + τ² = 1 + 1/4 = 5/4`. -/
theorem example_paired_integral_sq_influence (hOm : ∀ i, Measurable (O i))
    (hO : IsIIDSample O P₁) (hlaw : P₁.map (O 0) = exampleRecordLaw)
    (hBm : ∀ i, Measurable (Bc i)) (hlawB : P₂.map (Bc 0) = halfLaw) :
    (P₁.prod P₂)[fun ω => pairedInfluence (P₁.map (O 0)) exampleFeature exampleTarget true
        coinVal (∫ y, coinVal y ∂(P₂.map (Bc 0))) (pairedSample O Bc 0 ω) ^ 2] = 5 / 4 := by
  rw [integral_sq_pairedInfluence hOm hO measurable_exampleFeature example_bound
    (by norm_num : (0 : ℝ) < 1 / 2) (by rw [hlaw]; exact example_margin) true
    (by rw [hlaw, example_prob_arm]; norm_num) (by rw [hlaw]; exact example_memLp_outcome) hBm
    measurable_coinVal (by rw [hlawB]; exact memLp_coinVal_halfLaw), hlaw, hlawB,
    example_weightedArmVariance_true, variance_coinVal_halfLaw]
  norm_num

/-- **The conditional limit law in the two coin model with a resampled aggregate**: the
bootstrap laws of `B̄*ₙ - m*ₙ` satisfy the weak Bernstein and von Mises property with centering
`B̄ₙ - m̂ₙ` and limit `N(0, 5/4)`. -/
theorem example_paired_isBernsteinVonMisesWeak (hOm : ∀ i, Measurable (O i))
    (hO : IsIIDSample O P₁) (hlaw : P₁.map (O 0) = exampleRecordLaw)
    (hBm : ∀ i, Measurable (Bc i)) (hBc : IsIIDSample Bc P₂) (hlawB : P₂.map (Bc 0) = halfLaw) :
    IsBernsteinVonMisesWeak (P₁.prod P₂)
      (bootstrapLaw (pairedUnanchoredStat exampleFeature exampleTarget true coinVal)
        (pairedSample O Bc))
      (fun n ω => sampleMean coinVal Bc n ω.2 -
        sampleBalancedArmMean exampleFeature exampleTarget O true n ω.1)
      (gaussianReal 0 (5 / 4 : ℝ).toNNReal) := by
  have h := pairedUnanchored_isBernsteinVonMisesWeak hOm hO measurable_exampleFeature
    example_bound (by norm_num : (0 : ℝ) < 1 / 2) (by rw [hlaw]; exact example_margin) true
    (by rw [hlaw, example_prob_arm]; norm_num) (by rw [hlaw]; exact example_memLp_outcome) hBm
    hBc measurable_coinVal (by rw [hlawB]; exact memLp_coinVal_halfLaw)
  rw [hlaw, hlawB, example_weightedArmVariance_true, variance_coinVal_halfLaw] at h
  rwa [show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num] at h

/-- **Bootstrap coverage in the two coin model with a resampled aggregate.** For measurable
i.i.d. samples of the two coin record law and of fair coins, `α ∈ (0, 1)` and
`Φ(z) = 1 - α/2`, the bootstrap percentile and basic intervals of `B̄*ₙ - m*ₙ` on the paired
sample cover `1/2 - 2` with probability tending to `1 - α`; the limit variance is `5/4`. -/
theorem example_paired_coverage (hOm : ∀ i, Measurable (O i)) (hO : IsIIDSample O P₁)
    (hlaw : P₁.map (O 0) = exampleRecordLaw) (hBm : ∀ i, Measurable (Bc i))
    (hBc : IsIIDSample Bc P₂) (hlawB : P₂.map (Bc 0) = halfLaw) {α z : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun n => (P₁.prod P₂).real {ω | (1 / 2 - 2 : ℝ) ∈ percentileInterval
        (bootstrapLaw (pairedUnanchoredStat exampleFeature exampleTarget true coinVal)
          (pairedSample O Bc) n ω) α}) atTop (𝓝 (1 - α)) ∧
      Tendsto (fun n => (P₁.prod P₂).real {ω | (1 / 2 - 2 : ℝ) ∈ basicInterval
        (bootstrapLaw (pairedUnanchoredStat exampleFeature exampleTarget true coinVal)
          (pairedSample O Bc) n ω)
        (sampleMean coinVal Bc n ω.2 -
          sampleBalancedArmMean exampleFeature exampleTarget O true n ω.1) α}) atTop
        (𝓝 (1 - α)) := by
  have h := tendsto_pairedUnanchored_coverage hOm hO measurable_exampleFeature example_bound
    (by norm_num : (0 : ℝ) < 1 / 2) (by rw [hlaw]; exact example_margin) true
    (by rw [hlaw, example_prob_arm]; norm_num) (by rw [hlaw]; exact example_memLp_outcome) hBm
    hBc measurable_coinVal (by rw [hlawB]; exact memLp_coinVal_halfLaw)
    (by rw [hlaw, hlawB, example_weightedArmVariance_true, variance_coinVal_halfLaw]; norm_num)
    hα hz
  rwa [hlaw, hlawB, example_tiltArmMean_true, integral_coinVal_halfLaw] at h

/-! ### The one arm trial without matching paired with fair coins -/

/-- **The limit variance without matching with a resampled aggregate**:
`E ψ(O'_0)² = σ² + τ² = 1/4 + 1/4 = 1/2`. -/
theorem zeroFeature_paired_integral_sq_influence (hOm : ∀ i, Measurable (O i))
    (hO : IsIIDSample O P₁) (hlaw : P₁.map (O 0) = oneArmRecordLaw)
    (hBm : ∀ i, Measurable (Bc i)) (hlawB : P₂.map (Bc 0) = halfLaw) :
    (P₁.prod P₂)[fun ω => pairedInfluence (P₁.map (O 0)) zeroFeature 0 true coinVal
        (∫ y, coinVal y ∂(P₂.map (Bc 0))) (pairedSample O Bc 0 ω) ^ 2] = 1 / 2 := by
  rw [integral_sq_pairedInfluence hOm hO measurable_zeroFeature (B := 0)
    (fun x => by simp [zeroFeature]) one_pos zeroFeature_margin true (zeroFeature_prob_arm hlaw)
    (by rw [hlaw]; exact oneArm_memLp_outcome) hBm measurable_coinVal
    (by rw [hlawB]; exact memLp_coinVal_halfLaw), hlaw, hlawB,
    zeroFeature_weightedArmVariance, variance_coinVal_halfLaw]
  norm_num

/-- **Bootstrap coverage without matching with a resampled aggregate.** For measurable i.i.d.
samples of the one arm record law and of fair coins, the bootstrap percentile and basic intervals
of `B̄*ₙ - m*ₙ` on the paired sample cover `1/2 - 1/2 = 0` with probability tending to
`1 - α`; the limit variance is `1/2`. -/
theorem zeroFeature_paired_coverage (hOm : ∀ i, Measurable (O i)) (hO : IsIIDSample O P₁)
    (hlaw : P₁.map (O 0) = oneArmRecordLaw) (hBm : ∀ i, Measurable (Bc i))
    (hBc : IsIIDSample Bc P₂) (hlawB : P₂.map (Bc 0) = halfLaw) {α z : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun n => (P₁.prod P₂).real {ω | (0 : ℝ) ∈ percentileInterval
        (bootstrapLaw (pairedUnanchoredStat zeroFeature 0 true coinVal)
          (pairedSample O Bc) n ω) α}) atTop (𝓝 (1 - α)) ∧
      Tendsto (fun n => (P₁.prod P₂).real {ω | (0 : ℝ) ∈ basicInterval
        (bootstrapLaw (pairedUnanchoredStat zeroFeature 0 true coinVal)
          (pairedSample O Bc) n ω)
        (sampleMean coinVal Bc n ω.2 - sampleBalancedArmMean zeroFeature 0 O true n ω.1) α})
        atTop (𝓝 (1 - α)) := by
  have h := tendsto_pairedUnanchored_coverage hOm hO measurable_zeroFeature (B := 0)
    (fun x => by simp [zeroFeature]) one_pos zeroFeature_margin true (zeroFeature_prob_arm hlaw)
    (by rw [hlaw]; exact oneArm_memLp_outcome) hBm hBc measurable_coinVal
    (by rw [hlawB]; exact memLp_coinVal_halfLaw)
    (by rw [hlaw, hlawB, zeroFeature_weightedArmVariance, variance_coinVal_halfLaw]; norm_num)
    hα hz
  rw [hlaw, hlawB, zeroFeature_tiltArmMean, integral_coinVal_halfLaw, sub_self] at h
  exact h

/-! ### The basic interval with an estimated aggregate held fixed -/

/-- **The basic interval with an estimated aggregate in the two coin model.** The records are
an i.i.d. sample of the two coin record law and the aggregate is the sample mean `B̄ₙ` of an
independent i.i.d. sample of fair coins, held fixed under resampling. The basic interval
`[B̄ₙ - 2 m̂ₙ + q*(α/2), B̄ₙ - 2 m̂ₙ + q*(1 - α/2)]` contains `1/2 - 2` with probability tending
to `F(z) - F(-z)`, `F` the distribution function of `N(0, 5/4)`, and this limit is strictly
below `1 - α`. -/
theorem example_estimatedAggregate_basic_coverage (hOm : ∀ i, Measurable (O i))
    (hO : IsIIDSample O P₁) (hlaw : P₁.map (O 0) = exampleRecordLaw)
    (hBm : ∀ i, Measurable (Bc i)) (hB : IsIIDSample Bc P₂)
    (hlawB : P₂.map (Bc 0) = halfLaw)
    {α z : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun n => (P₁.prod P₂).real {ω |
        sampleMean coinVal (fun i (ω : Ω₁ × Ω₂) => Bc i ω.2) n ω - (1 / 2 - 2) ∈
          basicInterval (bootstrapLaw (bootstrapArmMean exampleFeature exampleTarget true)
            (fun i (ω : Ω₁ × Ω₂) => O i ω.1) n ω)
            (sampleBalancedArmMean exampleFeature exampleTarget
              (fun i (ω : Ω₁ × Ω₂) => O i ω.1) true n ω) α}) atTop
      (𝓝 (cdf (gaussianReal 0 (5 / 4 : ℝ).toNNReal) z -
        cdf (gaussianReal 0 (5 / 4 : ℝ).toNNReal) (-z))) ∧
      cdf (gaussianReal 0 (5 / 4 : ℝ).toNNReal) z -
        cdf (gaussianReal 0 (5 / 4 : ℝ).toNNReal) (-z) < 1 - α := by
  refine ⟨?_, example_estimatedAggregate_coverage_lt hα hz⟩
  have hO' := isIIDSample_comp_fst_prod (P₂ := P₂) hOm hO
  have hlaw' : (P₁.prod P₂).map (fun ω : Ω₁ × Ω₂ => O 0 ω.1) = exampleRecordLaw := by
    rw [map_comp_fst_prod hOm, hlaw]
  have h := tendsto_bootstrapUnanchored_estimatedAggregate_basic_coverage hO'
    measurable_exampleFeature example_bound (by norm_num : (0 : ℝ) < 1 / 2)
    (by rw [hlaw']; exact example_margin) (by rw [hlaw', example_prob_arm]; norm_num)
    (by rw [hlaw']; exact example_memLp_outcome)
    (by rw [hlaw', example_weightedArmVariance_true]; norm_num)
    (C := sampleMean coinVal (fun i (ω : Ω₁ × Ω₂) => Bc i ω.2)) (c₀ := 1 / 2)
    (τ2 := 1 / 4) (by norm_num)
    (fun n => indepFun_comp_fst_comp_snd (F := fun ω (i : Fin n) => O i ω)
      (measurable_pi_iff.2 fun i => hOm i) (measurable_sampleMean_coinVal hBm n))
    (coin_sampleMean_tendstoInDistribution hBm hB hlawB) hα hz
  rw [hlaw', example_weightedArmVariance_true, example_tiltArmMean_true] at h
  rw [show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num, Real.sqrt_one, one_mul] at h
  exact h

/-! ### The instance is not vacuous -/

/-- **The instance is not vacuous**: measurable i.i.d. samples of the two coin record law and
of fair coins exist, and on their product the bootstrap percentile interval of `B̄*ₙ - m*ₙ`
covers `1/2 - 2` with probability tending to `1 - α`. -/
theorem exists_example_paired_coverage {α z : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    ∃ Ω₁ : Type, ∃ _ : MeasurableSpace Ω₁, ∃ P₁ : Measure Ω₁, ∃ O : ℕ → Ω₁ → Bool × Bool × ℝ,
      ∃ Ω₂ : Type, ∃ _ : MeasurableSpace Ω₂, ∃ P₂ : Measure Ω₂, ∃ Bc : ℕ → Ω₂ → Bool,
        IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧ IsIIDSample O P₁ ∧
        P₁.map (O 0) = exampleRecordLaw ∧ IsIIDSample Bc P₂ ∧ P₂.map (Bc 0) = halfLaw ∧
        Tendsto (fun n => (P₁.prod P₂).real {ω | (1 / 2 - 2 : ℝ) ∈ percentileInterval
          (bootstrapLaw (pairedUnanchoredStat exampleFeature exampleTarget true coinVal)
            (pairedSample O Bc) n ω) α}) atTop (𝓝 (1 - α)) := by
  obtain ⟨Ω₁, m₁, P₁, O, hP₁, hOm, hO, hlaw⟩ := exists_exampleSample
  obtain ⟨Ω₂, m₂, P₂, Bc, hP₂, hBm, hBc, hlawB⟩ := exists_isIIDSample halfLaw
  exact ⟨Ω₁, m₁, P₁, O, Ω₂, m₂, P₂, Bc, hP₁, hP₂, hO, hlaw, hBc, (hlawB 0).map_eq,
    (example_paired_coverage hOm hO hlaw hBm hBc (hlawB 0).map_eq hα hz).1⟩

end PopulationAdjustment

end CausalInference
