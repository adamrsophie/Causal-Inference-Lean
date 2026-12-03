/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedBootstrapPathModeAlmostSure
public import CausalInference.PopulationAdjustment.WeightedBootstrapDegenerate

/-!
# The almost sure bootstrap limit laws in the example trials

Every hypothesis of the almost sure conditional limit laws of the weighted arm mean is verified
in two example trials.

* The two coin model with one matched feature (`exampleRecordLaw`, `φ(x) = 1{x}`, `t = 1/2`):
  the weighted mean of the treated arm is `m₀ = 2` with `σ² = 1`. For almost every data path,
  the law of `√n (T*ₙ - m̂ₙ)` under resampling converges weakly to `N(0, 1)`, and so does the law
  of `√n ((c - T*ₙ) - (c - m̂ₙ))` for a comparator mean `c`.
* The one arm trial without matching (`oneArmRecordLaw`, every record in the treated arm,
  `φ = zeroFeature`, `t = 0`): `m₀ = 1/2`, `σ² = 1/4`, and for almost every data path the law of
  `√n (T*ₙ - m̂ₙ)` converges weakly to `N(0, 1/4)`, and so does that of the unanchored comparison.
* The one arm trial with the matched feature `φ(x) = 1{x}`, `t = 1/2`: `σ² = 0`, and for almost
  every data path the law of `√n (T*ₙ - m̂ₙ)` converges weakly to the point mass at `0`.

## Main results

* `example_ae_tendstoInDistribution_bootstrapArmMean`,
  `example_ae_tendstoInDistribution_bootstrapUnanchored`: the two coin model.
* `exists_example_ae_tendstoInDistribution_bootstrapArmMean`: an i.i.d. sample of the two coin
  model on which the almost sure limit law holds.
* `zeroFeature_ae_tendstoInDistribution_bootstrapArmMean`,
  `zeroFeature_ae_tendstoInDistribution_bootstrapUnanchored`: the one arm trial without
  matching.
* `oneArm_ae_tendstoInDistribution_bootstrapArmMean`,
  `exists_oneArm_ae_tendstoInDistribution_bootstrapArmMean`: the one arm trial with matching.

## References

* B. Efron (1979), *Bootstrap methods: another look at the jackknife*, Annals of Statistics 7.
* P. J. Bickel and D. A. Freedman (1981), *Some asymptotic theory for the bootstrap*, Annals of
  Statistics 9.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Matrix Set
open scoped Topology ENNReal

namespace CausalInference

namespace PopulationAdjustment

open PointTreatment Bootstrap IndirectComparison

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → Bool × Bool × ℝ}

/-- **The almost sure limit law in the two coin model.** For an i.i.d. sample of the two coin
record law, for almost every data path the law of `√n (T*ₙ - m̂ₙ)` of the weighted mean of the
treated arm under resampling converges weakly to `N(0, 1)`. -/
theorem example_ae_tendstoInDistribution_bootstrapArmMean (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = exampleRecordLaw) :
    ∀ᵐ ω ∂P, TendstoInDistribution (fun (n : ℕ) (y : Fin n → Bool × Bool × ℝ) =>
      √(n : ℝ) * (bootstrapArmMean exampleFeature exampleTarget true n y -
        sampleBalancedArmMean exampleFeature exampleTarget O true n ω)) atTop (fun x => x)
      (fun n => resampleLaw O n ω) (gaussianReal 0 1) := by
  have h := ae_tendstoInDistribution_bootstrapArmMean hO measurable_exampleFeature example_bound
    (by norm_num : (0 : ℝ) < 1 / 2) (by rw [hlaw]; exact example_margin) true
    (by rw [hlaw, example_prob_arm]; norm_num) (by rw [hlaw]; exact example_memLp_outcome)
  rwa [hlaw, example_weightedArmVariance_true, Real.toNNReal_one] at h

/-- **The almost sure limit law of the unanchored comparison in the two coin model.** For an
i.i.d. sample of the two coin record law and a comparator mean `c`, for almost every data path
the law of `√n ((c - T*ₙ) - (c - m̂ₙ))` under resampling converges weakly to `N(0, 1)`. -/
theorem example_ae_tendstoInDistribution_bootstrapUnanchored (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = exampleRecordLaw) (c : ℝ) :
    ∀ᵐ ω ∂P, TendstoInDistribution (fun (n : ℕ) (y : Fin n → Bool × Bool × ℝ) =>
      √(n : ℝ) * ((c - bootstrapArmMean exampleFeature exampleTarget true n y) -
        (c - sampleBalancedArmMean exampleFeature exampleTarget O true n ω))) atTop
      (fun x => x) (fun n => resampleLaw O n ω) (gaussianReal 0 1) := by
  have h := ae_tendstoInDistribution_bootstrapUnanchored hO measurable_exampleFeature
    example_bound (by norm_num : (0 : ℝ) < 1 / 2) (by rw [hlaw]; exact example_margin) true
    (by rw [hlaw, example_prob_arm]; norm_num) (by rw [hlaw]; exact example_memLp_outcome) c
  rwa [hlaw, example_weightedArmVariance_true, Real.toNNReal_one] at h

/-- **The two coin instance is not vacuous**: there is a probability space carrying an i.i.d.
sample of the two coin record law, and on it the almost sure limit law `N(0, 1)` holds. -/
theorem exists_example_ae_tendstoInDistribution_bootstrapArmMean :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω, ∃ O : ℕ → Ω → Bool × Bool × ℝ,
      IsProbabilityMeasure P ∧ IsIIDSample O P ∧ P.map (O 0) = exampleRecordLaw ∧
        ∀ᵐ ω ∂P, TendstoInDistribution (fun (n : ℕ) (y : Fin n → Bool × Bool × ℝ) =>
          √(n : ℝ) * (bootstrapArmMean exampleFeature exampleTarget true n y -
            sampleBalancedArmMean exampleFeature exampleTarget O true n ω)) atTop (fun x => x)
          (fun n => resampleLaw O n ω) (gaussianReal 0 1) := by
  obtain ⟨Ω, mΩ, P, O, hP, -, hO, hlaw⟩ := exists_exampleSample
  exact ⟨Ω, mΩ, P, O, hP, hO, hlaw, example_ae_tendstoInDistribution_bootstrapArmMean hO hlaw⟩

/-- **The almost sure limit law without matching.** For an i.i.d. sample of the one arm record
law, for almost every data path the law of `√n (T*ₙ - m̂ₙ)` under resampling converges weakly to
`N(0, 1/4)`. -/
theorem zeroFeature_ae_tendstoInDistribution_bootstrapArmMean (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = oneArmRecordLaw) :
    ∀ᵐ ω ∂P, TendstoInDistribution (fun (n : ℕ) (y : Fin n → Bool × Bool × ℝ) =>
      √(n : ℝ) * (bootstrapArmMean zeroFeature 0 true n y -
        sampleBalancedArmMean zeroFeature 0 O true n ω)) atTop (fun x => x)
      (fun n => resampleLaw O n ω) (gaussianReal 0 (1 / 4 : ℝ).toNNReal) := by
  have h := ae_tendstoInDistribution_bootstrapArmMean hO measurable_zeroFeature (B := 0)
    (fun x => by simp [zeroFeature]) one_pos zeroFeature_margin true (zeroFeature_prob_arm hlaw)
    (by rw [hlaw]; exact oneArm_memLp_outcome)
  rwa [hlaw, zeroFeature_weightedArmVariance] at h

/-- **The almost sure limit law of the unanchored comparison without matching.** For an i.i.d.
sample of the one arm record law and a comparator mean `c`, for almost every data path the law
of `√n ((c - T*ₙ) - (c - m̂ₙ))` under resampling converges weakly to `N(0, 1/4)`. -/
theorem zeroFeature_ae_tendstoInDistribution_bootstrapUnanchored (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = oneArmRecordLaw) (c : ℝ) :
    ∀ᵐ ω ∂P, TendstoInDistribution (fun (n : ℕ) (y : Fin n → Bool × Bool × ℝ) =>
      √(n : ℝ) * ((c - bootstrapArmMean zeroFeature 0 true n y) -
        (c - sampleBalancedArmMean zeroFeature 0 O true n ω))) atTop (fun x => x)
      (fun n => resampleLaw O n ω) (gaussianReal 0 (1 / 4 : ℝ).toNNReal) := by
  have h := ae_tendstoInDistribution_bootstrapUnanchored hO measurable_zeroFeature (B := 0)
    (fun x => by simp [zeroFeature]) one_pos zeroFeature_margin true (zeroFeature_prob_arm hlaw)
    (by rw [hlaw]; exact oneArm_memLp_outcome) c
  rwa [hlaw, zeroFeature_weightedArmVariance] at h

/-- **The almost sure limit law in the one arm model**: `σ² = 0`, and for almost every data
path the law of `√n (T*ₙ - m̂ₙ)` under resampling converges weakly to the point mass at `0`. -/
theorem oneArm_ae_tendstoInDistribution_bootstrapArmMean (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = oneArmRecordLaw) :
    ∀ᵐ ω ∂P, TendstoInDistribution (fun (n : ℕ) (y : Fin n → Bool × Bool × ℝ) =>
      √(n : ℝ) * (bootstrapArmMean exampleFeature exampleTarget true n y -
        sampleBalancedArmMean exampleFeature exampleTarget O true n ω)) atTop (fun x => x)
      (fun n => resampleLaw O n ω) (Measure.dirac 0) := by
  have h := ae_tendstoInDistribution_bootstrapArmMean hO measurable_exampleFeature example_bound
    (by norm_num : (0 : ℝ) < 1 / 2) (by rw [hlaw]; exact oneArm_margin) true
    (zeroFeature_prob_arm hlaw) (by rw [hlaw]; exact oneArm_memLp_outcome)
  rw [hlaw, oneArm_weightedArmVariance.2, Real.toNNReal_zero] at h
  simpa only [gaussianReal_zero_var] using h

/-- **The one arm instance is not vacuous**: there is a probability space carrying an i.i.d.
sample of the one arm record law, and on it the almost sure limit law holds with the point mass
at `0` as the limit. -/
theorem exists_oneArm_ae_tendstoInDistribution_bootstrapArmMean :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω, ∃ O : ℕ → Ω → Bool × Bool × ℝ,
      IsProbabilityMeasure P ∧ IsIIDSample O P ∧ P.map (O 0) = oneArmRecordLaw ∧
        ∀ᵐ ω ∂P, TendstoInDistribution (fun (n : ℕ) (y : Fin n → Bool × Bool × ℝ) =>
          √(n : ℝ) * (bootstrapArmMean exampleFeature exampleTarget true n y -
            sampleBalancedArmMean exampleFeature exampleTarget O true n ω)) atTop (fun x => x)
          (fun n => resampleLaw O n ω) (Measure.dirac 0) := by
  obtain ⟨Ω, mΩ, P, O, hP, -, hO, hlaw⟩ := exists_isIIDSample oneArmRecordLaw
  exact ⟨Ω, mΩ, P, O, hP, hO, (hlaw 0).map_eq,
    oneArm_ae_tendstoInDistribution_bootstrapArmMean hO (hlaw 0).map_eq⟩

end PopulationAdjustment

end CausalInference
