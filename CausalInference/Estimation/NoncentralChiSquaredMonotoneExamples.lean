/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.NoncentralChiSquaredMonotone
public import CausalInference.Estimation.LikelihoodTestsLocalExamples

/-!
# Upper tail comparisons for chi-squared tests

## Main results

* `noncentral_upperTail_two_three`: the tail comparisons in two dimensions.
* `bernoulli_local_tests_power_ge_level`: the level bound for the Wald, score,
  and likelihood ratio tests at the fair Bernoulli parameter along the unit direction.

## References

* T. W. Anderson (1955), The integral of a symmetric unimodal function over a symmetric
  convex set and some probability inequalities, Proceedings of the American Mathematical Society.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix Real
open scoped NNReal ENNReal Topology

namespace CausalInference

/-- At threshold five the tail for a mean shift of two dominates the tails with
noncentralities three and zero in two dimensions. -/
theorem noncentral_upperTail_two_three :
    let m := EuclideanSpace.single (0 : Fin 2) (2 : ℝ)
    (‖m‖ ^ 2).toNNReal = 4 ∧
    noncentralChiSquaredUpperTail 2 5 3 ≤ noncentralChiSquaredUpperTail 2 5 (‖m‖ ^ 2).toNNReal ∧
    chiSquared 2 (Ioi 5) ≤ noncentralChiSquared 2 (‖m‖ ^ 2).toNNReal (Ioi 5) := by
  dsimp only
  have hm : (‖EuclideanSpace.single (0 : Fin 2) (2 : ℝ)‖ ^ 2).toNNReal = 4 := by
    norm_num
  rw [hm]
  exact ⟨rfl, noncentralChiSquaredUpperTail_mono 2 5 (by norm_num : (3 : ℝ≥0) ≤ 4),
    chiSquared_upperTail_le_noncentral 2 5 4⟩

namespace LikelihoodTestsLocalExamples

open ParametricFamily

/-- At each fixed critical value the three likelihood tests along the unit direction
from a fair Bernoulli parameter have a common limiting power at least the central tail. -/
theorem bernoulli_local_tests_power_ge_level (c : ℝ) :
    let W (n : ℕ) := waldStatVec (fun _ ↦ bernoulliLocalFit n)
      bernoulliLocalNull
      (fun _ x ↦ bernoulliLocalFamily.fisherInfoMatrix (bernoulliLocalFit n x)) n
    let Q (n : ℕ) := (bernoulliLocalFamily.pi n).law
      (bernoulliLocalNull + (√(n : ℝ))⁻¹ • (1 : Fin 1 → ℝ))
    ∃ β ≥ chiSquared 1 (Ioi c),
      Tendsto (fun n ↦ Q n {x | c < W n x}) atTop (𝓝 β) ∧
      Tendsto (fun n ↦ Q n {x | c < bernoulliLocalFamily.scoreStatVecLocal
        bernoulliLocalNull n x}) atTop (𝓝 β) ∧
      Tendsto (fun n ↦ Q n {x | c < bernoulliLocalFamily.lrStatVecLocal bernoulliLocalFit
        bernoulliLocalNull n x}) atTop (𝓝 β) := by
  have hΘ : bernoulliLocalFamily.Θ ∈ 𝓝 bernoulliLocalNull :=
    (isOpen_Ioo.preimage (continuous_apply (0 : Fin 1))).mem_nhds bernoulliLocalNull_mem
  have hlam : (quadForm (bernoulliLocalFamily.fisherInfoMatrix bernoulliLocalNull)
      (WithLp.toLp 2 (1 : Fin 1 → ℝ))).toNNReal = 4 := by
    rw [bernoulliLocal_information_null]
    norm_num [quadForm, dotProduct, mulVec, Fin.sum_univ_one]
  obtain ⟨hw, -, -⟩ := bernoulli_local_tests
  rw [← hlam] at hw
  obtain ⟨β, hβ, hW⟩ := tendsto_rejectionProbability_local_ge_level
    hΘ (1 : Fin 1 → ℝ) hw c (chiSquared 1 (Ioi c)) rfl
  obtain ⟨hW', hS, hL⟩ := bernoulli_local_power c
  have hβ' := tendsto_nhds_unique hW hW'
  exact ⟨β, hβ, hW, hβ' ▸ hS, hβ' ▸ hL⟩

end LikelihoodTestsLocalExamples

end CausalInference
