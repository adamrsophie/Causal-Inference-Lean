/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.PopulationOverlapConsistency
public import CausalInference.PopulationAdjustment.PopulationOverlapFractionExamples
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Numerical instances of true propensity overlap consistency

## Main results

* `overlap_sample_fraction_asymmetric_example` gives a two observation fraction of nine tenths.
* `overlap_fraction_asymmetric_limit_example` gives the almost sure limit four fifths.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.PopulationAdjustment

open MeasureTheory ProbabilityTheory Filter Topology PointTreatment OverlapDensityPair

/-- At the shared covariate point, one observation from each arm has fraction nine tenths. -/
theorem overlap_sample_fraction_asymmetric_example :
    let O : ℕ → Unit → Bool × Bool := fun i _ => (i == 0, true)
    overlapAsymmetricExample.sampleFraction O 2 () = 9 / 10 := by
  intro O
  have hw : ∃ i : Fin 2, overlapAsymmetricExample.weight (O i ()) ≠ 0 := by
    refine ⟨0, ?_⟩
    norm_num [O, weight, overlapArmWeight, offsetStudyPropensity, overlapAsymmetricExample,
      overlapBernoulliDensities]
  rw [sample_fraction_eq_ess_div _ O (by decide) () hw]
  norm_num [overlapSampleESS, ess, O, overlapArmWeight, offsetStudyPropensity,
    overlapAsymmetricExample, overlapBernoulliDensities, Fin.sum_univ_two]

/-- In the independent sequence of draws from the asymmetric pool with study one proportion
three quarters, the empirical fraction converges almost surely to four fifths. -/
theorem overlap_fraction_asymmetric_limit_example :
    let O : ℕ → (ℕ → Bool × Bool) → Bool × Bool := fun i ω => ω i
    let P := Measure.infinitePi fun _ : ℕ => overlapAsymmetricExample.pooledLaw (3 / 4)
    ∀ᵐ ω ∂P, Tendsto (fun n => overlapAsymmetricExample.sampleFraction O n ω) atTop (𝓝 (4 / 5)) :=
    by
  intro O P
  have : IsProbabilityMeasure (overlapAsymmetricExample.pooledLaw (3 / 4)) :=
    overlap_population_moments_example.1
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hLaw (i : ℕ) : HasLaw (O i) (overlapAsymmetricExample.pooledLaw (3 / 4)) P :=
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ => overlapAsymmetricExample.pooledLaw (3 / 4)) i).hasLaw
  have hO : IsIIDSample O P := by
    refine ⟨iIndepFun_infinitePi (X := fun _ z => z) (fun _ => measurable_id), fun i => ?_⟩
    exact ⟨(hLaw i).aemeasurable, (hLaw 0).aemeasurable,
      (hLaw i).map_eq.trans (hLaw 0).map_eq.symm⟩
  rw [← overlap_fraction_changes_with_proportion.2]
  exact overlapAsymmetricExample.tendsto_sample_fraction_ae hO (by norm_num) (by norm_num)
    (hLaw 0)

end CausalInference.PopulationAdjustment

