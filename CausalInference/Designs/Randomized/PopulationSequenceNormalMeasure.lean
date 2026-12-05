/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Designs.Randomized.PopulationSequence
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Probability measures of finite randomization designs

## Main definitions

* `Design.allocationPMF` and `Design.allocationMeasure`: the mass function and measure of
  a design on the space of allocations.
* `PopulationSequence.designMeasure`: the complete randomization measure of each population.

## Main results

* `Design.allocationMeasure_singleton`: the mass of a singleton allocation.
* `Design.expect_eq_integral`, `Design.prob_eq_measureReal`, and
  `Design.variance_eq_measureVariance`: the design moments and event probabilities in
  measure-theoretic form.
* `PopulationSequence.tendstoInDistribution_iff_tendsto_designExpect`: weak convergence
  tested by design expectations of bounded continuous functions.

## References

* X. Li and P. Ding (2017), General forms of finite population central limit theorems with
  applications to causal inference, Journal of the American Statistical Association 112,
  1759 to 1769.
-/

@[expose] public section

namespace CausalInference.Randomized

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction

namespace Design

variable {ι : Type*} [Fintype ι]

/-- The mass function assigns each allocation its design mass, which is zero off the support. -/
noncomputable def allocationPMF (d : Design ι) : PMF (ι → Bool) := by
  classical
  refine PMF.ofFintype (fun a => ENNReal.ofReal (d.mass a)) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => d.mass_nonneg a), d.sum_mass, ENNReal.ofReal_one]

/-- The design measure on the finite space of allocations. -/
noncomputable def allocationMeasure (d : Design ι) : Measure (ι → Bool) :=
  d.allocationPMF.toMeasure

instance (d : Design ι) : IsProbabilityMeasure d.allocationMeasure :=
  inferInstanceAs (IsProbabilityMeasure d.allocationPMF.toMeasure)

/-- The mass of a singleton allocation is the design mass. -/
theorem allocationMeasure_singleton (d : Design ι) (a : ι → Bool) :
    d.allocationMeasure {a} = ENNReal.ofReal (d.mass a) := by
  rw [allocationMeasure, d.allocationPMF.toMeasure_apply_singleton a (measurableSet_singleton a)]
  rfl

/-- Design expectation is integration against the design measure. -/
theorem expect_eq_integral (d : Design ι) (f : (ι → Bool) → ℝ) :
    d.expect f = ∫ a, f a ∂d.allocationMeasure := by
  classical
  rw [allocationMeasure, d.allocationPMF.integral_eq_sum, d.expect_eq_sum_mass]
  exact Finset.sum_congr rfl fun a _ => by
    change d.mass a * f a = (ENNReal.ofReal (d.mass a)).toReal • f a
    rw [ENNReal.toReal_ofReal (d.mass_nonneg a), smul_eq_mul]

/-- Design probability is the real measure of the event. -/
theorem prob_eq_measureReal (d : Design ι) (P : (ι → Bool) → Prop) [DecidablePred P] :
    d.prob P = d.allocationMeasure.real {a | P a} := by
  rw [prob, d.expect_eq_integral, ← integral_indicator_one MeasurableSet.of_discrete]
  congr 1
  funext a
  classical
  by_cases ha : a ∈ {a | P a}
  · rw [Set.indicator_of_mem ha]
    exact ite_eq_left ha
  · rw [Set.indicator_of_notMem ha]
    exact ite_eq_right ha

/-- The design measure is concentrated on the design support. -/
theorem ae_mem_allocationSupport (d : Design ι) :
    ∀ᵐ a ∂d.allocationMeasure, a ∈ d.support := by
  classical
  rw [ae_iff, allocationMeasure, d.allocationPMF.toMeasure_apply_eq_zero_iff
    MeasurableSet.of_discrete]
  refine Set.disjoint_left.mpr fun a ha hnot => ha ?_
  change ENNReal.ofReal (d.mass a) = 0
  simp [d.mass_of_not_mem hnot]

/-- Design variance is the probability-theoretic variance under the design measure. -/
theorem variance_eq_measureVariance (d : Design ι) (f : (ι → Bool) → ℝ) :
    d.variance f = ProbabilityTheory.variance f d.allocationMeasure := by
  rw [ProbabilityTheory.variance_eq_integral (measurable_of_finite f).aemeasurable,
    Design.variance, d.expect_eq_integral, d.expect_eq_integral]

end Design

namespace PopulationSequence

/-- The row probability measures on the varying allocation spaces of a population sequence. -/
noncomputable def designMeasure (P : PopulationSequence) (k : ℕ) : Measure (P.Unit k → Bool) :=
  (P.design k).allocationMeasure

instance (P : PopulationSequence) (k : ℕ) : IsProbabilityMeasure (P.designMeasure k) :=
  inferInstanceAs (IsProbabilityMeasure (P.design k).allocationMeasure)

/-- A design distribution converges weakly exactly when all bounded continuous test
expectations converge to their integrals under the candidate limit law. -/
theorem tendstoInDistribution_iff_tendsto_designExpect (P : PopulationSequence)
    (f : ∀ k, (P.Unit k → Bool) → ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    TendstoInDistribution f atTop id P.designMeasure ν ↔
      ∀ g : ℝ →ᵇ ℝ, Tendsto (fun k => (P.design k).expect (fun a => g (f k a)))
        atTop (𝓝 (∫ x, g x ∂ν)) := by
  simp only [Design.expect_eq_integral]
  change _ ↔ ∀ g : ℝ →ᵇ ℝ, Tendsto (fun k => ∫ a, g (f k a) ∂P.designMeasure k)
    atTop (𝓝 (∫ x, g x ∂ν))
  simpa only [id_eq] using
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun k => (measurable_of_finite (f k)).aemeasurable)
      (measurable_id.aemeasurable : AEMeasurable id ν))

end PopulationSequence

end CausalInference.Randomized
