/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.ExactMatchingConsistency
public import CausalInference.PointTreatment.TreatedIdentificationExamples

/-!
# Exact matching in a sample of seven observations

The four treated observations have one match or more in each covariate cell.

## Main results

* `seven_exactMatchAtt`: matching and subclassification both give `5 / 2`.
* `exists_iid_matching_tendsto_five_halves`: almost sure convergence in a two-cell population.

## References

* P. Ding (2024), *A First Course in Causal Inference*, Chapman and Hall/CRC.
-/

@[expose] public section

namespace CausalInference.PointTreatment

open Finset MeasureTheory ProbabilityTheory Filter TwoCell
open scoped Topology

/-- Four treated and three control observations in two covariate cells. -/
def matchingSeven (i : Fin 7) : Bool × Bool × ℝ :=
  ![(false, true, 2), (true, true, 6), (true, true, 7), (true, true, 5),
    (false, false, 1), (false, false, 1), (true, false, 3)] i

/-- The two treated cell contrasts are `1` and `3`, with weights `1/4` and `3/4`. -/
theorem seven_exactMatchAtt :
    exactMatchAtt univ matchingSeven = 5 / 2 ∧ subclassAtt univ matchingSeven = 5 / 2 := by
  have ht : matchArm univ matchingSeven true = {0, 1, 2, 3} := by decide
  have ht₀ : matchCell univ matchingSeven true false = {0} := by decide
  have ht₁ : matchCell univ matchingSeven true true = {1, 2, 3} := by decide
  have hc₀ : matchCell univ matchingSeven false false = {4, 5} := by decide
  have hc₁ : matchCell univ matchingSeven false true = {6} := by decide
  have hm : ∀ i ∈ matchArm univ matchingSeven true,
      (matchCell univ matchingSeven false (matchingSeven i).1).Nonempty := by
    intro i _
    cases (matchingSeven i).1 <;> simp [hc₀, hc₁]
  have he := exactMatchAtt_eq_subclassAtt univ matchingSeven (by rw [ht]; simp) hm
  have hv : subclassAtt univ matchingSeven = 5 / 2 := by
    unfold subclassAtt matchCellMean
    rw [Fintype.sum_bool, ht, ht₀, ht₁, hc₀, hc₁]
    norm_num [matchingSeven, Finset.sum_insert, Finset.card_insert_of_notMem]
  exact ⟨he.trans hv, hv⟩

/-- On an i.i.d. sample space for the two-cell population, both estimators converge to five
halves almost surely. -/
theorem exists_iid_matching_tendsto_five_halves :
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (P : Measure Ξ) (O : ℕ → Ξ → Bool × Bool × ℝ),
      IsProbabilityMeasure P ∧ IsIIDSample O P ∧
      (∀ i, HasLaw (O i) ((twoCellLaw (3 / 4)).map
        (fun z => (z.1, z.2, obsOutcome Prod.snd twoCellOutcome z))) P) ∧
      ∀ᵐ ξ ∂P, Tendsto (fun n => subclassAtt (range n) (fun i => O i ξ)) atTop (𝓝 (5 / 2)) ∧
        Tendsto (fun n => exactMatchAtt (range n) (fun i => O i ξ)) atTop (𝓝 (5 / 2)) := by
  let D := fun z : Bool × Bool => (z.1, z.2, obsOutcome Prod.snd twoCellOutcome z)
  have hD : Measurable D := Measurable.of_discrete
  have : IsProbabilityMeasure (twoCellLaw (3 / 4)) :=
    twoCell_probability (by norm_num) (by norm_num)
  have : IsProbabilityMeasure ((twoCellLaw (3 / 4)).map D) :=
    ⟨by rw [Measure.map_apply hD MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨Ξ, inst, P, O, hP, _, hO, hl⟩ := exists_isIIDSample ((twoCellLaw (3 / 4)).map D)
  refine ⟨Ξ, inst, P, O, hP, hO, hl, ?_⟩
  have ht : twoCellLaw (3 / 4) (Prod.snd ⁻¹' {true}) ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top _ _)).1 (by
      rw [threeQuarters_treated_distribution.1]
      norm_num)
  have hs : ∀ᵐ z ∂twoCellLaw (3 / 4),
      0 < twoCellScore (3 / 4) z.1 → 0 < 1 - twoCellScore (3 / 4) z.1 :=
    Filter.Eventually.of_forall fun z _ => by cases z.1 <;> norm_num [twoCellScore]
  have h := exactMatchAtt_tendsto_att measurable_snd measurable_fst
    (fun _ => Measurable.of_discrete) (fun _ => Integrable.of_finite)
    (twoCell_outcomeRegression _) (twoCell_propensity (by norm_num) (by norm_num))
    (twoCell_meanIgnorable _ false) hs ht hO (hl 0)
  rw [threeQuarters_identification.1] at h
  have hr := subclassAtt_and_exactMatchAtt_tendsto_regression measurable_snd measurable_fst
    Measurable.of_discrete Integrable.of_finite (twoCell_outcomeRegression _) ht
    (fun x _ => ?_) hO (hl 0)
  · rw [threeQuarters_odds.2.2.2.1, threeQuarters_odds.2.2.2.2,
      show (5 : ℝ) - 5 / 2 = 5 / 2 by norm_num] at hr
    filter_upwards [hr, h] with ξ hξ hξ'
    exact ⟨hξ.1, hξ'.2⟩
  · apply (measureReal_ne_zero_iff (measure_ne_top _ _)).1
    rw [twoCell_measureReal (by norm_num) (by norm_num)]
    cases x <;> norm_num

end CausalInference.PointTreatment
