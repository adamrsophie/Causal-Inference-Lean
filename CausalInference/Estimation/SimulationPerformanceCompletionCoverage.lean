/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.SimulationPerformanceLimits

/-!
# The Monte Carlo variance of the bias eliminated coverage with two replications

For the ordinary coverage estimate the Monte Carlo variance is exactly `p (1 - p)/n`
(`variance_rejectionRate`). The bias eliminated coverage asks each interval to contain the mean
`θ̄` of the `n` estimates. With two replications its variance is twice the binomial value.

* **Two replications** with intervals `θ̂ ± w`: both intervals contain `θ̄` exactly when
  `|θ̂₁ - θ̂₂| ≤ 2w`, so the estimate is the indicator of that event
  (`biasElimCoverageEstimate_two`); its mean is `q = P(|θ̂₁ - θ̂₂| ≤ 2w)` and its variance is
  `q (1 - q) = 2 · q (1 - q)/2`, twice the binomial value (`variance_biasElimCoverageEstimate_two`).
* **A two point law**: estimates `0` or `1` with probability `1/2` each and `w = 1/4`. The mean
  of the bias eliminated coverage with two replications is `1/2` and its variance `1/4`. This
  differs from `p (1 - p)/2` both for `p = 1/2`, the mean of the estimate, and for `p = 0`, the
  coverage `P(θ̂ - 1/4 ≤ 1/2 ≤ θ̂ + 1/4)` of the mean `1/2` of the estimates
  (`twoPoint_biasElimCoverage`).

## References

* T. P. Morris, I. R. White and M. J. Crowther (2019), *Using simulation studies to evaluate
  statistical methods*, Statistics in Medicine 38, 2074 to 2102.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace CausalInference

namespace SimulationPerformance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℕ → Ω → ℝ}

/-- The pairs of estimates at distance at most `2w`. -/
def closePairs (w : ℝ) : Set (ℝ × ℝ) := {p | |p.1 - p.2| ≤ 2 * w}

lemma measurableSet_closePairs (w : ℝ) : MeasurableSet (closePairs w) :=
  measurableSet_le (by fun_prop) measurable_const

omit mΩ in
/-- **Two replications**: the bias eliminated coverage of the intervals `θ̂ ± w` is the indicator
that the two estimates are within `2w`. -/
theorem biasElimCoverageEstimate_two (w : ℝ) (ω : Ω) :
    biasElimCoverageEstimate (fun x => x - w) (fun x => x + w) id T 2 ω =
      (closePairs w).indicator 1 (T 0 ω, T 1 ω) := by
  simp only [biasElimCoverageEstimate, rejectionRate, sampleMean, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, id, Nat.cast_ofNat]
  set m := (2 : ℝ)⁻¹ * (T 0 ω + T 1 ω)
  have h0 : T 0 ω ∈ coverSet (fun x => x - w) (fun x => x + w) m ↔ |T 0 ω - T 1 ω| ≤ 2 * w := by
    simp only [coverSet, Set.mem_ofPred_eq, abs_le, m]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  have h1 : T 1 ω ∈ coverSet (fun x => x - w) (fun x => x + w) m ↔ |T 0 ω - T 1 ω| ≤ 2 * w := by
    simp only [coverSet, Set.mem_ofPred_eq, abs_le, m]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  by_cases h : |T 0 ω - T 1 ω| ≤ 2 * w
  · have hp : (T 0 ω, T 1 ω) ∈ closePairs w := h
    rw [Set.indicator_of_mem (h0.2 h), Set.indicator_of_mem (h1.2 h), Set.indicator_of_mem hp]
    norm_num
  · have hp : (T 0 ω, T 1 ω) ∉ closePairs w := h
    rw [Set.indicator_of_notMem (fun h' => h (h0.1 h')),
      Set.indicator_of_notMem (fun h' => h (h1.1 h')), Set.indicator_of_notMem hp]
    norm_num

/-- The law of the first two replications is the product of the law of one replication. -/
lemma map_pair_eq_prod (hT : IsIIDSample T P) :
    P.map (fun ω => (T 0 ω, T 1 ω)) = (P.map (T 0)).prod (P.map (T 0)) := by
  have hind : IndepFun (T 0) (T 1) P := hT.indep.indepFun (by decide)
  rw [(indepFun_iff_map_prod_eq_prod_map_map (hT.aemeasurable 0) (hT.aemeasurable 1)).1 hind,
    (hT.ident 1).map_eq]

/-- **The bias eliminated coverage with two replications is a single Bernoulli trial**: with
`q = P(|θ̂₁ - θ̂₂| ≤ 2w)`, its mean is `q` and its variance `q (1 - q) = 2 · q (1 - q)/2`. -/
theorem variance_biasElimCoverageEstimate_two (hT : IsIIDSample T P) (w : ℝ) :
    let q := ((P.map (T 0)).prod (P.map (T 0))).real (closePairs w)
    P[biasElimCoverageEstimate (fun x => x - w) (fun x => x + w) id T 2] = q ∧
      Var[biasElimCoverageEstimate (fun x => x - w) (fun x => x + w) id T 2; P] = q * (1 - q) ∧
      Var[biasElimCoverageEstimate (fun x => x - w) (fun x => x + w) id T 2; P] =
        2 * (q * (1 - q) / 2) := by
  intro q
  have hS := measurableSet_closePairs w
  have hpair : AEMeasurable (fun ω => (T 0 ω, T 1 ω)) P :=
    (hT.aemeasurable 0).prodMk (hT.aemeasurable 1)
  have e : biasElimCoverageEstimate (fun x => x - w) (fun x => x + w) id T 2 =
      fun ω => (closePairs w).indicator (1 : ℝ × ℝ → ℝ) (T 0 ω, T 1 ω) :=
    funext (biasElimCoverageEstimate_two w)
  have hmeas : Measurable ((closePairs w).indicator (1 : ℝ × ℝ → ℝ)) :=
    measurable_one.indicator hS
  have hE : P[fun ω => (closePairs w).indicator (1 : ℝ × ℝ → ℝ) (T 0 ω, T 1 ω)] = q := by
    rw [← integral_map hpair hmeas.aestronglyMeasurable, integral_indicator_one hS,
      map_pair_eq_prod hT]
  have hmem : MemLp (fun ω => (closePairs w).indicator (1 : ℝ × ℝ → ℝ) (T 0 ω, T 1 ω)) 2 P := by
    refine MemLp.of_bound (hmeas.comp_aemeasurable hpair).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    by_cases h : (T 0 ω, T 1 ω) ∈ closePairs w <;> simp [h]
  have hsq : (fun ω => (closePairs w).indicator (1 : ℝ × ℝ → ℝ) (T 0 ω, T 1 ω)) ^ 2 =
      fun ω => (closePairs w).indicator (1 : ℝ × ℝ → ℝ) (T 0 ω, T 1 ω) := by
    funext ω
    by_cases h : (T 0 ω, T 1 ω) ∈ closePairs w <;> simp [h]
  have hV : Var[fun ω => (closePairs w).indicator (1 : ℝ × ℝ → ℝ) (T 0 ω, T 1 ω); P] =
      q * (1 - q) := by
    rw [variance_eq_sub hmem, hsq, hE]
    ring
  rw [e]
  refine ⟨hE, hV, ?_⟩
  rw [hV]
  ring

/-- The two point law: `0` and `1` with probability `1/2` each. -/
noncomputable def twoPointLaw : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

/-- **The binomial formula fails for the bias eliminated coverage with two replications.** For
estimates with the two point law and intervals `θ̂ ± 1/4`, the bias eliminated coverage has mean
`1/2` and variance `1/4`. The mean of the estimates is `1/2` and its coverage is `0`, and the
variance differs from `p (1 - p)/2` for both `p = 1/2` and `p = 0`. -/
theorem twoPoint_biasElimCoverage (hT : IsIIDSample T P) (hlaw : P.map (T 0) = twoPointLaw) :
    P[biasElimCoverageEstimate (fun x => x - 1 / 4) (fun x => x + 1 / 4) id T 2] = 1 / 2 ∧
      Var[biasElimCoverageEstimate (fun x => x - 1 / 4) (fun x => x + 1 / 4) id T 2; P] =
        1 / 4 ∧
      P[fun ω => id (T 0 ω)] = 1 / 2 ∧
      (P.map (T 0)).real (coverSet (fun x => x - 1 / 4) (fun x => x + 1 / 4) (1 / 2)) = 0 ∧
      Var[biasElimCoverageEstimate (fun x => x - 1 / 4) (fun x => x + 1 / 4) id T 2; P] ≠
        1 / 2 * (1 - 1 / 2) / 2 ∧
      Var[biasElimCoverageEstimate (fun x => x - 1 / 4) (fun x => x + 1 / 4) id T 2; P] ≠
        0 * (1 - 0) / 2 := by
  have hS := measurableSet_closePairs (1 / 4)
  have hq : ((P.map (T 0)).prod (P.map (T 0))).real (closePairs (1 / 4)) = 1 / 2 := by
    rw [hlaw, twoPointLaw, Measure.prod_smul_left, Measure.prod_smul_right, Measure.add_prod,
      Measure.prod_add, Measure.prod_add, Measure.dirac_prod_dirac, Measure.dirac_prod_dirac,
      Measure.dirac_prod_dirac, Measure.dirac_prod_dirac]
    simp only [measureReal_def, smul_apply, add_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
    norm_num [closePairs]
  obtain ⟨h1, h2, -⟩ := variance_biasElimCoverageEstimate_two hT (1 / 4)
  rw [hq] at h1 h2
  have hC : MeasurableSet (coverSet (fun x : ℝ => x - 1 / 4) (fun x => x + 1 / 4) (1 / 2)) :=
    measurableSet_coverSet (by fun_prop) (by fun_prop) _
  refine ⟨h1, by rw [h2]; norm_num, ?_, ?_, by rw [h2]; norm_num, by rw [h2]; norm_num⟩
  · rw [← integral_map (hT.aemeasurable 0) measurable_id.aestronglyMeasurable, hlaw,
      twoPointLaw, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac]
    norm_num
  · rw [hlaw, twoPointLaw]
    simp only [measureReal_def, smul_apply, add_apply, Measure.dirac_apply' _ hC, smul_eq_mul]
    norm_num [coverSet]

end SimulationPerformance

end CausalInference
