/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.WeightedEstimandsTrimmingRule
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Propensity trimming on a two-cell covariate space

One cell has probability one tenth and better overlap. Keeping only that cell gives a lower
objective than either the whole space or the other singleton.

## Main results

* `two_cell_trimming` computes the cutoff and all positive-mass objective values.
* `two_cell_bound_and_cutoff_can_fail` compares the full-space objective with a proper subset
  when the supremum is below twice the mean and the full space solves the cutoff equation.
* `constant_score_retains_all` instantiates the full-space result.

## References

* R. K. Crump, V. J. Hotz, G. W. Imbens and O. A. Mitnik (2009),
  *Dealing with limited overlap in estimation of average treatment effects*, Biometrika 96,
  pp. 187 to 199.
-/

@[expose] public section

namespace CausalInference.PointTreatment.TrimmingExample

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

/-- The better-overlap cell has probability one tenth. -/
noncomputable def cellLaw : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 10, by constructor <;> norm_num⟩

/-- The two propensity scores are three sevenths and one hundredth. -/
noncomputable def cellScore (b : Bool) : ℝ := if b then 3 / 7 else 1 / 100

private instance : IsProbabilityMeasure cellLaw := by
  unfold cellLaw
  infer_instance

private theorem cellScore_range (b : Bool) : cellScore b ∈ Ioo (0 : ℝ) 1 := by
  cases b <;> norm_num [cellScore, mem_Ioo]

private theorem cell_costs :
    trimmingCost cellScore true = 49 / 12 ∧ trimmingCost cellScore false = 10000 / 99 := by
  norm_num [trimmingCost, overlapTilt, cellScore]

private theorem cell_masses :
    cellLaw.real {true} = 1 / 10 ∧ cellLaw.real {false} = 9 / 10 := by
  unfold cellLaw
  constructor
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem] <;> simp
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem] <;> norm_num

private theorem cell_integrals :
    (∫ x in {true}, trimmingCost cellScore x ∂cellLaw) = 49 / 120 ∧
    (∫ x in {false}, trimmingCost cellScore x ∂cellLaw) = 1000 / 11 ∧
    (∫ x, trimmingCost cellScore x ∂cellLaw) = 120539 / 1320 := by
  rw [← integral_indicator (measurableSet_singleton true),
    ← integral_indicator (measurableSet_singleton false)]
  simp only [cellLaw, integral_bernoulliMeasure, smul_eq_mul, cell_costs.1, cell_costs.2]
  norm_num [Set.indicator_apply, cell_costs.1, cell_costs.2]

private theorem cell_objectives :
    trimmingObjective cellLaw cellScore {true} = ENNReal.ofReal (245 / 6) ∧
    trimmingObjective cellLaw cellScore {false} = ENNReal.ofReal (100000 / 891) ∧
    trimmingObjective cellLaw cellScore univ = ENNReal.ofReal (120539 / 1320) := by
  have hi : Integrable (trimmingCost cellScore) cellLaw := Integrable.of_finite
  have hp : 0 < cellLaw.real {true} := by rw [cell_masses.1]; norm_num
  have hp' : 0 < cellLaw.real {false} := by rw [cell_masses.2]; norm_num
  rw [trimmingObjective_eq_of_integrableOn cellScore_range hp hi.integrableOn,
    trimmingObjective_eq_of_integrableOn cellScore_range hp' hi.integrableOn,
    trimmingObjective_eq_of_integrableOn cellScore_range (by rw [probReal_univ]; norm_num)
      hi.integrableOn]
  rw [cell_masses.1, cell_masses.2, cell_integrals.1, cell_integrals.2.1,
    setIntegral_univ, cell_integrals.2.2, probReal_univ]
  norm_num

/-- The cutoff is one seventh. It retains the cell of mass one tenth and beats both alternatives.
-/
theorem two_cell_trimming :
    trimRegion cellScore (1 / 7) = {true} ∧
    1 / ((1 / 7 : ℝ) * (1 - 1 / 7)) =
      2 * (∫ x in {true}, trimmingCost cellScore x ∂cellLaw) / cellLaw.real {true} ∧
    trimmingObjective cellLaw cellScore {true} = ENNReal.ofReal (245 / 6) ∧
    trimmingObjective cellLaw cellScore {false} = ENNReal.ofReal (100000 / 891) ∧
    trimmingObjective cellLaw cellScore univ = ENNReal.ofReal (120539 / 1320) ∧
    ∀ B : Set Bool, 0 < cellLaw.real B → B ≠ {true} →
      trimmingObjective cellLaw cellScore {true} < trimmingObjective cellLaw cellScore B := by
  have hregion : trimRegion cellScore (1 / 7) = {true} := by
    ext b
    cases b <;> norm_num [trimRegion, cellScore]
  obtain ⟨h₁, h₂, h₃⟩ := cell_objectives
  refine ⟨hregion, ?_, h₁, h₂, h₃, ?_⟩
  · rw [cell_integrals.1, cell_masses.1]
    norm_num
  · classical
    intro B hp hB
    have hcases : B = ∅ ∨ B = {true} ∨ B = {false} ∨ B = univ := by
      by_cases ht : true ∈ B <;> by_cases hf : false ∈ B
      · right; right; right
        ext b
        cases b <;> simp [ht, hf]
      · right; left
        ext b
        cases b <;> simp [ht, hf]
      · right; right; left
        ext b
        cases b <;> simp [ht, hf]
      · left
        ext b
        cases b <;> simp [ht, hf]
    rcases hcases with rfl | rfl | rfl | rfl
    · simp at hp
    · exact (hB rfl).elim
    · rw [h₁, h₂]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by norm_num)
    · rw [h₁, h₃]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by norm_num)

/-- The cutoff existence theorem on the two-cell law yields a cutoff retaining only the
better-overlap cell. -/
theorem two_cell_exists_cutoff :
    ∃ α ∈ Ioc (0 : ℝ) (1 / 2),
      trimRegion cellScore α = {true} ∧
      1 / (α * (1 - α)) =
        2 * (∫ x in {true}, trimmingCost cellScore x ∂cellLaw) / cellLaw.real {true} := by
  obtain ⟨α, hα, hp, _, hc, _, _, _, hmin⟩ :=
    exists_trimRegion_minimizes (ν := cellLaw) Measurable.of_discrete cellScore_range
  have hA : trimRegion cellScore α = {true} := by
    by_contra hn
    exact (not_lt_of_ge (hmin _ (measurableSet_singleton true) (by
      rw [cell_masses.1]; norm_num)))
      (two_cell_trimming.2.2.2.2.2 _ hp hn)
  refine ⟨α, hα, hA, ?_⟩
  simpa only [hA] using hc

/-- On the two-cell law, the full space is a strict cost sublevel at twice the full mean, yet
its objective exceeds that of the better-overlap cell. -/
theorem two_cell_bound_and_cutoff_can_fail :
    (∀ x, trimmingCost cellScore x < 2 * (∫ z, trimmingCost cellScore z ∂cellLaw)) ∧
    trimmingObjective cellLaw cellScore {true} < trimmingObjective cellLaw cellScore univ := by
  refine ⟨?_, ?_⟩
  · intro x
    rw [cell_integrals.2.2]
    cases x <;> norm_num [cell_costs.1, cell_costs.2]
  · exact two_cell_trimming.2.2.2.2.2 _ (by rw [probReal_univ]; norm_num) (by
      intro h
      have hm : false ∈ ({true} : Set Bool) := h ▸ mem_univ false
      simp at hm)

/-- With constant propensity one half, retaining the entire space gives objective four and
minimizes the objective on the two-cell law. -/
theorem constant_score_retains_all :
    trimmingObjective cellLaw (fun _ => 1 / 2) univ = 4 ∧
    ∀ B : Set Bool, 0 < cellLaw.real B →
      trimmingObjective cellLaw (fun _ => 1 / 2) univ ≤
        trimmingObjective cellLaw (fun _ => 1 / 2) B := by
  let e : Bool → ℝ := fun _ => 1 / 2
  have he : ∀ x, e x ∈ Ioo (0 : ℝ) 1 := by intro x; norm_num [e, mem_Ioo]
  have hcost : trimmingCost e = fun _ => 4 := by ext x; norm_num [trimmingCost, overlapTilt, e]
  have hi : Integrable (trimmingCost e) cellLaw := Integrable.of_finite
  have hI : (∫ x, trimmingCost e x ∂cellLaw) = 4 := by
    rw [hcost, integral_const, probReal_univ]
    simp
  change trimmingObjective cellLaw e univ = 4 ∧ _
  refine ⟨?_, fun B hB => ?_⟩
  · rw [trimmingObjective_eq_of_integrableOn he (by rw [probReal_univ]; norm_num) hi.integrableOn,
      setIntegral_univ, hI, probReal_univ]
    norm_num
  · exact univ_minimizes_trimmingObjective he hi (by rw [hI, hcost]; norm_num)
      MeasurableSet.of_discrete hB

end CausalInference.PointTreatment.TrimmingExample
