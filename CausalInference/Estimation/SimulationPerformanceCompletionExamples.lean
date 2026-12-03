/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.SimulationPerformanceCompletionNormal

/-!
# Examples: the mean of the empirical standard error for estimates with law `N(1, 4)`

The model: the record of each replication is the estimate itself, `𝒪 = ℝ`, `est = id`, with law
`N(1, 4)`, so `σ = 2`.

* `E EmpSE < 2` for every `n ≥ 2`, `E EmpSE → 2` and `Var EmpSE → 0`.
* `E EmpSE = 2 c(n)` and `Var EmpSE = 4 (1 - c(n)²) < 2 / (n - 1)`.
* For `n = 2`: `E EmpSE = 2 √2 / √π` and `Var EmpSE = 4 (1 - 2/π)`, against the first order
  value `2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace CausalInference

namespace SimulationPerformance

namespace CompletionExamples

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℕ → Ω → ℝ}

section Model

variable (hT : IsIIDSample T P) (hlaw : HasLaw (T 0) (gaussianReal 1 (4 : ℝ).toNNReal) P)
include hT hlaw

omit hT in
lemma normal_one_four_facts :
    Var[fun ω ↦ id (T 0 ω); P] = 4 ∧ MemLp (fun ω ↦ id (T 0 ω)) 2 P := by
  obtain ⟨-, h2, -, h4⟩ := moments_of_gaussian (est := id) (by norm_num : (0 : ℝ) ≤ 4) hlaw
  exact ⟨h2, h4.mono_exponent (by norm_num)⟩

/-- **Downward bias and consistency of the mean of `EmpSE`**: `E EmpSE < 2` for `n ≥ 2`,
`E EmpSE → 2` and `Var EmpSE → 0`. -/
theorem normal_one_four_empiricalSE_mean :
    (∀ n, 2 ≤ n → P[empiricalSE id T n] < 2) ∧
      Tendsto (fun n ↦ P[empiricalSE id T n]) atTop (𝓝 2) ∧
      Tendsto (fun n ↦ Var[empiricalSE id T n; P]) atTop (𝓝 0) := by
  obtain ⟨h2, hm⟩ := normal_one_four_facts hlaw
  have hs : √(Var[fun ω ↦ id (T 0 ω); P]) = 2 := by
    rw [h2, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨fun n hn ↦ ?_, ?_, tendsto_variance_empiricalSE hT measurable_id hm⟩
  · have := integral_empiricalSE_lt hT measurable_id hm (by rw [h2]; norm_num) hn
    rwa [hs] at this
  · have := tendsto_integral_empiricalSE hT measurable_id hm
    rwa [hs] at this

/-- **Exact moments under normality**: `E EmpSE = 2 c(n)` and
`Var EmpSE = 4 (1 - c(n)²) < 2 / (n - 1)` for `n ≥ 2`. -/
theorem normal_one_four_empiricalSE_exact {n : ℕ} (hn : 2 ≤ n) :
    P[empiricalSE id T n] = 2 * seBiasFactor n ∧
      Var[empiricalSE id T n; P] = 4 * (1 - seBiasFactor n ^ 2) ∧
      Var[empiricalSE id T n; P] < 2 / ((n : ℝ) - 1) := by
  have hl : HasLaw (fun ω ↦ id (T 0 ω)) (gaussianReal 1 (4 : ℝ).toNNReal) P := hlaw
  have h4 : (0 : ℝ) < 4 := by norm_num
  refine ⟨?_, variance_empiricalSE_of_gaussian hT measurable_id h4 hl hn, ?_⟩
  · rw [integral_empiricalSE_of_gaussian hT measurable_id h4 hl hn,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · have := variance_empiricalSE_of_gaussian_lt hT measurable_id h4 hl hn
    have hk : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rwa [show (4 : ℝ) / (2 * ((n : ℝ) - 1)) = 2 / ((n : ℝ) - 1) by field_simp; ring] at this

/-- **Two replications**: `E EmpSE = 2 √2 / √π` and `Var EmpSE = 4 (1 - 2/π)`, strictly below the
first order value `2`. -/
theorem normal_one_four_empiricalSE_two :
    P[empiricalSE id T 2] = 2 * √2 / √Real.pi ∧
      Var[empiricalSE id T 2; P] = 4 * (1 - 2 / Real.pi) ∧
      Var[empiricalSE id T 2; P] < 2 := by
  obtain ⟨e1, e2, -⟩ := normal_one_four_empiricalSE_exact hT hlaw le_rfl
  obtain ⟨h1, h2, -⟩ := one_sub_seBiasFactor_two_sq
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, seBiasFactor]
    norm_num [Real.Gamma_one_half_eq]
    ring
  · rw [e2, h1]
  · rw [e2, h1]
    linarith

end Model

end CompletionExamples

end SimulationPerformance

end CausalInference
