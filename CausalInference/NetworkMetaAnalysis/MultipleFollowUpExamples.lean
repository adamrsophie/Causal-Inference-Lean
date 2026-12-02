/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.MultipleFollowUp

/-!
# Mixed treatment comparisons at multiple follow-up times: numerical instances

## Main definitions

* `events`, `atRisk`: one event in each of two periods, `3, 2, 1` at risk.
* `edges`: the comparisons made at each of two follow-up times.

## Main results

* `period_law_instance`: rate `2`: `P(1 < T ≤ 2) = e⁻² - e⁻⁴`.
* `step_period_instance`, `step_kernel_instance`: cut points `0, 1, 2` and rate `1`: the first
  period has probability `1 - e⁻¹` both from the law and as a conditional probability, and two
  periods with one event each among `3` at risk give the kernel `(1 - e⁻¹)² e⁻³`.
* `period_prob_instance`: the conditional probability of an event in `(1, 2]` is `1 - e⁻²`.
* `cut_instance`: cut points `0, 1, 2, …` and rates `λ`: `H(2) - H(0) = λ₀ + λ₁`.
* `kernel_instance`, `kernel_value`: two periods with survival `1, 1/2, 1/4`, one event in each
  period among `3` at risk: both sides equal `1/32`.
* `choose_instance`: `C(3, 1) C(2, 1) · 1! 1! · 1! = 3!`.
* `cumulative_instance`: period log hazard ratios in `[0, log 2]` give a cumulative hazard
  ratio in `[1, 2]`; `cumulative_const_instance`.
* `cloglog_instance`: period length `2`, log hazard `0`: `log(-log(1 - p)) = log 2`.
* `additive_instance`, `not_additive_instance`.
* `logistic_instance`: odds ratio `2`.
* `connected_instance`: three treatments, `0` against `1` at the first time and `0` against `2` at
  the second; `isolated_instance`: at the first time the contrast `0` against `2` is not
  identified when effects vary over time.

## References

* G. Lu et al., Statistics in Medicine 26 (2007).
-/

@[expose] public section

open Set Finset Real Filter Topology

namespace CausalInference

namespace NetworkMetaAnalysis

namespace MultipleFollowUpExamples

open MultipleFollowUp Survival TimeGeneration PiecewiseExponential

theorem period_law_instance :
    uniformLaw {u | genTime (fun t => 2 * t) 1 u ∈ Set.Ioc (1 : ℝ) 2} =
      ENNReal.ofReal (exp (-2) - exp (-4)) := by
  rw [uniformLaw_genTime_mem_Ioc (isInvertibleCumHazard_exponential two_pos) zero_le_one
    one_le_two]
  norm_num

theorem period_prob_instance :
    (exp (-(2 * 1)) - exp (-(2 * 2))) / exp (-(2 * 1)) = 1 - exp (-2) := by
  rw [periodProb_exp (fun t => 2 * t) 1 2]
  norm_num

theorem isCutPoints_id : IsCutPoints fun k : ℕ => (k : ℝ) :=
  ⟨by simp, fun a b h => by exact_mod_cast h⟩

theorem step_period_instance :
    uniformLaw {v | genTime (stepCumHazard (fun k : ℕ => (k : ℝ)) 3 fun _ => 1) 1 v ∈
        Set.Ioc ((0 : ℕ) : ℝ) ((0 + 1 : ℕ) : ℝ)} =
      ENNReal.ofReal (1 - exp (-1)) ∧
      periodProb (cutSurvival (fun k : ℕ => (k : ℝ)) 3 fun _ => 1) 0 = 1 - exp (-1) := by
  constructor
  · rw [uniformLaw_stepTime_mem_period isCutPoints_id (by norm_num) (fun _ _ => one_pos) 0,
      cutSurvival_zero isCutPoints_id (by norm_num), cutSurvival,
      stepCumHazard_cut isCutPoints_id _ (by norm_num)]
    simp
  · rw [periodProb_cutSurvival isCutPoints_id _ (by norm_num)]
    norm_num

theorem cut_instance (lam : ℕ → ℝ) :
    stepCumHazard (fun k : ℕ => (k : ℝ)) 3 lam 2 - stepCumHazard (fun k : ℕ => (k : ℝ)) 3 lam 0 =
      lam 0 + lam 1 := by
  have h := stepCumHazard_cut_sub isCutPoints_id lam (a := 0) (b := 2) (K := 3) (by norm_num)
    (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero] at h
  rw [h]
  simp [Finset.sum_range_succ]

/-- One event in each of two periods. -/
def events (u : ℕ) : ℕ := if u < 2 then 1 else 0

/-- Numbers at risk: `3, 2, 1`. -/
def atRisk (u : ℕ) : ℕ := 3 - u

theorem atRisk_step : ∀ u < 2, atRisk u = atRisk (u + 1) + events u := by decide

theorem kernel_instance :
    (∏ u ∈ range 2, ((1 / 2 : ℝ) ^ u - (1 / 2) ^ (u + 1)) ^ events u) *
        ((1 / 2 : ℝ) ^ 2) ^ atRisk 2 =
      ((1 / 2 : ℝ) ^ 0) ^ atRisk 0 *
        ∏ u ∈ range 2, periodProb (fun u => (1 / 2 : ℝ) ^ u) u ^ events u *
          (1 - periodProb (fun u => (1 / 2 : ℝ) ^ u) u) ^ atRisk (u + 1) :=
  prod_cellProb_eq_prod_binomial (S := fun u => (1 / 2 : ℝ) ^ u) (U := 2)
    (fun u _ => by positivity) events atRisk atRisk_step

theorem kernel_value :
    (∏ u ∈ range 2, ((1 / 2 : ℝ) ^ u - (1 / 2) ^ (u + 1)) ^ events u) *
        ((1 / 2 : ℝ) ^ 2) ^ atRisk 2 = 1 / 32 := by
  simp [Finset.prod_range_succ, events, atRisk]
  norm_num

theorem choose_instance :
    (∏ u ∈ range 2, (atRisk u).choose (events u)) * (∏ u ∈ range 2, (events u).factorial) *
        (atRisk 2).factorial = (atRisk 0).factorial :=
  prod_choose_mul_prod_factorial (U := 2) events atRisk atRisk_step

theorem step_kernel_instance :
    (∏ u ∈ range 2, (cutSurvival (fun k : ℕ => (k : ℝ)) 3 (fun _ => 1) u -
        cutSurvival (fun k : ℕ => (k : ℝ)) 3 (fun _ => 1) (u + 1)) ^ events u) *
        cutSurvival (fun k : ℕ => (k : ℝ)) 3 (fun _ => 1) 2 ^ atRisk 2 =
      (1 - exp (-1)) ^ 2 * exp (-1) ^ 3 := by
  rw [prod_cellProb_step isCutPoints_id (by norm_num) _ events atRisk atRisk_step]
  simp [Finset.prod_range_succ, events, atRisk]
  ring

theorem cumulative_instance (w δ : Fin 2 → ℝ) (hw : ∀ u, 0 ≤ w u) (hpos : 0 < ∑ u, w u)
    (hδ : ∀ u, δ u ∈ Icc 0 (log 2)) :
    1 ≤ cumHazardRatio univ w δ ∧ cumHazardRatio univ w δ ≤ 2 := by
  constructor
  · simpa using le_cumHazardRatio (fun u _ => hw u) hpos (a := 0) fun u _ => (hδ u).1
  · simpa [exp_log two_pos] using
      cumHazardRatio_le (fun u _ => hw u) hpos (b := log 2) fun u _ => (hδ u).2

theorem cumulative_const_instance :
    cumHazardRatio univ ![1, 3] (fun _ => log 2) = 2 := by
  rw [cumHazardRatio_const (by simp [Fin.sum_univ_two]; norm_num), exp_log two_pos]

theorem cloglog_instance : log (-log (1 - (1 - exp (-(2 * exp 0))))) = log 2 := by
  rw [cloglog_periodProb two_pos, add_zero]

theorem additive_instance : IsAdditive fun (k : Fin 2) (u : Fin 3) => (u : ℝ) + 2 * k :=
  (isAdditive_iff _).2 fun k b u u' => by ring

theorem not_additive_instance : ¬ IsAdditive fun (k : Fin 2) (u : Fin 2) => (k : ℝ) * u := by
  rw [isAdditive_iff]
  intro h
  have := h 1 0 1 0
  norm_num at this

theorem logistic_instance :
    Tendsto (fun p : ℝ => 2 / (1 - p + 2 * p)) (𝓝 0) (𝓝 2) :=
  tendsto_logistic_ratio 2

theorem logistic_div_instance : 2 * (1 / 10 : ℝ) / (1 - 1 / 10 + 2 * (1 / 10)) / (1 / 10) =
    20 / 11 := by
  rw [logistic_prob_div (by norm_num)]; norm_num

/-- Comparisons: `0` against `1` at time `0`, `0` against `2` at time `1`. -/
def edges : Fin 2 → Fin 3 → Fin 3 → Prop := fun u a b => a = 0 ∧ b = if u = 0 then 1 else 2

theorem edges_connected (a b : Fin 3) : Relation.ReflTransGen (UnionEdge edges) a b := by
  have h0 : ∀ x : Fin 3, Relation.ReflTransGen (UnionEdge edges) 0 x := by
    intro x
    fin_cases x
    · exact .refl
    · exact .single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨1, Or.inl ⟨rfl, rfl⟩⟩
  have h1 : ∀ x : Fin 3, Relation.ReflTransGen (UnionEdge edges) x 0 := by
    intro x
    fin_cases x
    · exact .refl
    · exact .single ⟨0, Or.inr ⟨rfl, rfl⟩⟩
    · exact .single ⟨1, Or.inr ⟨rfl, rfl⟩⟩
  exact (h1 a).trans (h0 b)

theorem connected_instance {δ δ' : Fin 3 → ℝ}
    (hobs : ∀ u a b, edges u a b → δ b - δ a = δ' b - δ' a) :
    δ 2 - δ 1 = δ' 2 - δ' 1 :=
  contrast_eq_of_connected hobs edges_connected 1 2

theorem isolated_instance (δ : Fin 2 → Fin 3 → ℝ) :
    let δ' : Fin 2 → Fin 3 → ℝ := fun u k => δ u k + if u = 0 ∧ k ∈ ({0, 1} : Set (Fin 3))
      then 1 else 0
    (∀ u x y, edges u x y → δ' u y - δ' u x = δ u y - δ u x) ∧
      δ' 0 2 - δ' 0 0 ≠ δ 0 2 - δ 0 0 := by
  refine not_identified_of_isolated δ (u₀ := 0) (fun a b h => ?_) (by simp) (by simp)
  obtain ⟨rfl, rfl⟩ := h
  simp

end MultipleFollowUpExamples

end NetworkMetaAnalysis

end CausalInference
