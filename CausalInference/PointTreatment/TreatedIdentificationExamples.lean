/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.TreatedIdentification

/-!
# Identification in a two-cell population

Two equally probable covariate cells have different assignment probabilities and effects.

## Main definitions and results

* `twoCellLaw`: the joint law of covariate and treatment.
* The regression and odds formulas give an ATT of `5 / 2` and an ATC of `3 / 2`.

## References

* P. Ding (2024), *A First Course in Causal Inference*, Chapman and Hall/CRC.
-/

@[expose] public section

namespace CausalInference.PointTreatment.TwoCell

open MeasureTheory ProbabilityTheory MissingData

/-- A finite joint law with equal cell masses and treatment probabilities `1/4` and `p`. -/
noncomputable def twoCellLaw (p : ℝ) : Measure (Bool × Bool) :=
  (Real.toNNReal (3 / 8)) • Measure.dirac (false, false) +
    (Real.toNNReal (1 / 8)) • Measure.dirac (false, true) +
    (Real.toNNReal ((1 - p) / 2)) • Measure.dirac (true, false) +
    (Real.toNNReal (p / 2)) • Measure.dirac (true, true)

instance (p : ℝ) : IsFiniteMeasure (twoCellLaw p) := by
  unfold twoCellLaw
  infer_instance

/-- Expectations under the joint law are sums over its four atoms. -/
theorem integral_twoCellLaw {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (f : Bool × Bool → ℝ) :
    (∫ z, f z ∂twoCellLaw p) =
      3 / 8 * f (false, false) + 1 / 8 * f (false, true) +
        ((1 - p) / 2) * f (true, false) + p / 2 * f (true, true) := by
  have h₀ : 0 ≤ (1 - p) / 2 := by linarith
  have h₁ : 0 ≤ p / 2 := by positivity
  simp only [twoCellLaw, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def,
    Real.coe_toNNReal _ h₀, Real.coe_toNNReal _ h₁]
  norm_num

/-- The propensity in the two cells. -/
noncomputable def twoCellScore (p : ℝ) (x : Bool) : ℝ := if x then p else 1 / 4

/-- The potential outcome at treatment `a` and covariate `x`. -/
def twoCellRegression (a x : Bool) : ℝ :=
  if x then (if a then 6 else 3) else (if a then 2 else 1)

/-- Potential outcomes depend only on the covariate. -/
def twoCellOutcome (a : Bool) (z : Bool × Bool) : ℝ := twoCellRegression a z.1

/-- The finite law has the stated propensity. -/
theorem twoCell_propensity {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsPropensityScore (twoCellLaw p) Prod.snd Prod.fst (twoCellScore p) := by
  have h : Measurable (twoCellScore p) := Measurable.of_discrete
  refine ⟨h, (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le
    (integrable_respInd measurable_snd) (fun _ _ _ => Integrable.of_finite.integrableOn)
    ?_ ((h.comp (comap_measurable Prod.fst)).stronglyMeasurable.aestronglyMeasurable)).symm⟩
  rintro s ⟨t, ht, rfl⟩ _
  rw [← integral_indicator (measurable_fst ht), ← integral_indicator (measurable_fst ht),
    integral_twoCellLaw hp₀ hp₁, integral_twoCellLaw hp₀ hp₁]
  by_cases h₀ : false ∈ t <;> by_cases h₁ : true ∈ t <;>
    simp [h₀, h₁, twoCellScore, respInd] <;> ring

/-- Each potential outcome is already measurable given the covariate, so both arms are ignorable
in mean. -/
theorem twoCell_meanIgnorable (p : ℝ) (a : Bool) :
    MeanIgnorable (twoCellLaw p) Prod.snd Prod.fst twoCellOutcome a := by
  have hm : Measurable (twoCellRegression a) := Measurable.of_discrete
  have hWA : Measurable (fun z : Bool × Bool => (z.1, z.2)) :=
    measurable_fst.prodMk measurable_snd
  have h1 : StronglyMeasurable[MeasurableSpace.comap
      (fun z : Bool × Bool => (z.1, z.2)) inferInstance] (twoCellOutcome a) :=
    (hm.comp (measurable_fst.comp (comap_measurable _))).stronglyMeasurable
  have h2 : StronglyMeasurable[MeasurableSpace.comap
      (Prod.fst : Bool × Bool → Bool) inferInstance] (twoCellOutcome a) :=
    (hm.comp (comap_measurable Prod.fst)).stronglyMeasurable
  unfold MeanIgnorable
  rw [condExp_of_stronglyMeasurable hWA.comap_le h1 Integrable.of_finite,
    condExp_of_stronglyMeasurable measurable_fst.comap_le h2 Integrable.of_finite]

/-- The four observed cell means are the four deterministic potential outcomes. -/
theorem twoCell_outcomeRegression (p : ℝ) :
    IsOutcomeRegression (twoCellLaw p) Prod.snd Prod.fst
      (obsOutcome Prod.snd twoCellOutcome) twoCellRegression := by
  have hm : Measurable (fun z : Bool × Bool => twoCellRegression z.2 z.1) :=
    Measurable.of_discrete
  have hWA : Measurable (fun z : Bool × Bool => (z.1, z.2)) :=
    measurable_fst.prodMk measurable_snd
  have h1 : StronglyMeasurable[MeasurableSpace.comap
      (fun z : Bool × Bool => (z.1, z.2)) inferInstance] (obsOutcome Prod.snd twoCellOutcome) :=
    (hm.comp (comap_measurable _)).stronglyMeasurable
  refine ⟨fun _ => Measurable.of_discrete, ?_⟩
  rw [condExp_of_stronglyMeasurable hWA.comap_le h1 Integrable.of_finite]
  rfl

/-- Event probabilities in the two-cell law are obtained by integrating the event indicator. -/
theorem twoCell_measureReal {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (s : Set (Bool × Bool)) :
    (twoCellLaw p).real s =
      3 / 8 * s.indicator 1 (false, false) + 1 / 8 * s.indicator 1 (false, true) +
        ((1 - p) / 2) * s.indicator 1 (true, false) + p / 2 * s.indicator 1 (true, true) := by
  rw [← integral_indicator_one (MeasurableSet.of_discrete (s := s)), integral_twoCellLaw hp₀ hp₁]

/-- The joint law has total mass one. -/
theorem twoCell_probability {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsProbabilityMeasure (twoCellLaw p) := by
  have h := twoCell_measureReal hp₀ hp₁ Set.univ
  simp only [Set.indicator_univ, Pi.one_apply, mul_one] at h
  have he : (twoCellLaw p).real Set.univ = 1 := by linarith
  refine ⟨?_⟩
  rw [← ofReal_measureReal (measure_ne_top _ _), he, ENNReal.ofReal_one]

private theorem armProbability_threeQuarters (a : Bool) :
    (twoCellLaw (3 / 4)).real (Prod.snd ⁻¹' {a}) = 1 / 2 := by
  rw [twoCell_measureReal (by norm_num) (by norm_num)]
  cases a <;> norm_num

private theorem armNonzero_threeQuarters (a : Bool) :
    twoCellLaw (3 / 4) (Prod.snd ⁻¹' {a}) ≠ 0 :=
  (measureReal_ne_zero_iff (measure_ne_top _ _)).1 (by
    rw [armProbability_threeQuarters]
    norm_num)

private theorem armMean_threeQuarters (f : Bool × Bool → ℝ) (a : Bool) :
    condMeanArm (twoCellLaw (3 / 4)) Prod.snd a f =
      if a then 1 / 4 * f (false, true) + 3 / 4 * f (true, true)
      else 3 / 4 * f (false, false) + 1 / 4 * f (true, false) := by
  have h := setIntegral_eq_measureReal_mul_condMeanArm (μ := twoCellLaw (3 / 4))
    (A := Prod.snd) a f
  rw [← integral_indicator (measurable_snd (measurableSet_singleton a)),
    integral_twoCellLaw (by norm_num) (by norm_num), armProbability_threeQuarters] at h
  cases a <;> simp at h ⊢ <;> linarith

private theorem scoreOverlap_threeQuarters : Overlap (twoCellScore (3 / 4)) := by
  intro x
  cases x <;> norm_num [twoCellScore]

/-- Treatment probability is one half and the high covariate cell has treated probability
three quarters. -/
theorem threeQuarters_treated_distribution :
    (twoCellLaw (3 / 4)).real (Prod.snd ⁻¹' {true}) = 1 / 2 ∧
      condMeanArm (twoCellLaw (3 / 4)) Prod.snd true
        ((Prod.fst ⁻¹' {true}).indicator 1) = 3 / 4 := by
  refine ⟨armProbability_threeQuarters true, ?_⟩
  rw [armMean_threeQuarters]
  simp

/-- Direct evaluation and regression and odds identification give the same effects. -/
theorem threeQuarters_identification :
    att (twoCellLaw (3 / 4)) Prod.snd twoCellOutcome = 5 / 2 ∧
      atc (twoCellLaw (3 / 4)) Prod.snd twoCellOutcome = 3 / 2 ∧
      ate (twoCellLaw (3 / 4)) twoCellOutcome = 2 := by
  have hYi : ∀ a, Integrable (twoCellOutcome a) (twoCellLaw (3 / 4)) :=
    fun _ => Integrable.of_finite
  have hps := twoCell_propensity (p := 3 / 4) (by norm_num) (by norm_num)
  have hatt := att_eq_sub_regression measurable_fst measurable_snd hYi
    (twoCell_outcomeRegression _) hps (twoCell_meanIgnorable _ false)
    (Filter.Eventually.of_forall fun z _ => sub_pos.mpr (scoreOverlap_threeQuarters z.1).2)
    (armNonzero_threeQuarters true)
  have hatc := atc_eq_sub_regression measurable_fst measurable_snd hYi
    (twoCell_outcomeRegression _) hps (twoCell_meanIgnorable _ true)
    (Filter.Eventually.of_forall fun z _ => (scoreOverlap_threeQuarters z.1).1)
    (armNonzero_threeQuarters false)
  simp only [armMean_threeQuarters] at hatt hatc
  norm_num [obsOutcome, twoCellOutcome, twoCellRegression] at hatt hatc
  have := twoCell_probability (p := 3 / 4) (by norm_num) (by norm_num)
  have he := ate_eq_att_add_atc (μ := twoCellLaw (3 / 4)) (A := Prod.snd)
    (Y := twoCellOutcome) measurable_snd (integrable_indivEffect (hYi true) (hYi false))
  rw [armProbability_threeQuarters, armProbability_threeQuarters, hatt, hatc] at he
  exact ⟨hatt, hatc, he.trans (by norm_num)⟩

/-- The treated-to-control odds are one third and three. The weighted control outcome mean
and the control regression averaged over treated units are both five halves. -/
theorem threeQuarters_odds :
    twoCellScore (3 / 4) false / (1 - twoCellScore (3 / 4) false) = 1 / 3 ∧
    twoCellScore (3 / 4) true / (1 - twoCellScore (3 / 4) true) = 3 ∧
    (∫ z, respInd (arm Prod.snd false) z *
      (twoCellScore (3 / 4) z.1 / (1 - twoCellScore (3 / 4) z.1)) *
      obsOutcome Prod.snd twoCellOutcome z ∂twoCellLaw (3 / 4)) /
        (twoCellLaw (3 / 4)).real (Prod.snd ⁻¹' {true}) = 5 / 2 ∧
    condMeanArm (twoCellLaw (3 / 4)) Prod.snd true (fun z => twoCellRegression false z.1) =
      5 / 2 ∧
    condMeanArm (twoCellLaw (3 / 4)) Prod.snd true (obsOutcome Prod.snd twoCellOutcome) = 5 := by
  rw [integral_twoCellLaw (by norm_num) (by norm_num), armProbability_threeQuarters]
  simp only [armMean_threeQuarters]
  norm_num [twoCellScore, respInd_arm_apply, obsOutcome, twoCellOutcome, twoCellRegression]

example : att (twoCellLaw (3 / 4)) Prod.snd twoCellOutcome = 5 / 2 := by
  have h := att_eq_sub_oddsWeight measurable_fst measurable_snd (fun _ => Integrable.of_finite)
    (twoCell_propensity (p := 3 / 4) (by norm_num) (by norm_num))
    (twoCell_meanIgnorable _ false)
    (Filter.Eventually.of_forall fun z _ => sub_pos.mpr (scoreOverlap_threeQuarters z.1).2)
    (armNonzero_threeQuarters true) Integrable.of_finite
  rw [threeQuarters_odds.2.2.1, threeQuarters_odds.2.2.2.2] at h
  exact h.trans (by norm_num)

example : atc (twoCellLaw (3 / 4)) Prod.snd twoCellOutcome = 3 / 2 := by
  have h := atc_eq_sub_oddsWeight measurable_fst measurable_snd (fun _ => Integrable.of_finite)
    (twoCell_propensity (p := 3 / 4) (by norm_num) (by norm_num))
    (twoCell_meanIgnorable _ true)
    (Filter.Eventually.of_forall fun z _ => (scoreOverlap_threeQuarters z.1).1)
    (armNonzero_threeQuarters false) Integrable.of_finite
  rw [integral_twoCellLaw (by norm_num) (by norm_num), armProbability_threeQuarters,
    armMean_threeQuarters] at h
  norm_num [twoCellScore, respInd_arm_apply, obsOutcome, twoCellOutcome, twoCellRegression] at h
  exact h

end CausalInference.PointTreatment.TwoCell
