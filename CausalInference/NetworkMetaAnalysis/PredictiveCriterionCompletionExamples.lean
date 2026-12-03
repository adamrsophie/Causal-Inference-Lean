/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.PredictiveCriterionCompletionConjugate

/-!
# Examples: leave one out and plug in criteria with two observations

* **Expected criteria, `n = 2`**, data i.i.d. `N(θ, s)`: `E elppd - E lppd_loo = log(4/3)`,
  between `1/4` and `1/3`, `E p_loo = log(4/3) + 2/3`, `E AIC = 2 log(2π s) + 3` and
  `E elppd - E (log p(y | ȳ) - 1) = 1/2 - log(3/2) > 0` (`two_obs_expected`).
* **Conjugate prior**, `y = (-2, 2)`, `s = 1`, `m = 2`, `μ₀ = 1`:
  `lppd_loo = -log(2π) + log(3/4) - 17/3`, and as `m → ∞` it tends to `-log(2π) - 5`
  (`conj_loo_example`).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

/-- **Two observations**: `E elppd - E lppd_loo = log(4/3) ∈ [1/4, 1/3]`,
`E p_loo = log(4/3) + 2/3`, `E AIC = 2 log(2π s) + 3`, and the plug in gap `1/2 - log(3/2) > 0`. -/
theorem two_obs_expected {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    let P := Measure.pi fun _ : Fin 2 => gaussianReal θ s.toNNReal
    let E := ∫ y, elppd (flatMeanPosterior s y) (normalMeanDensity s)
      (fun _ : Fin 2 => gaussianReal θ s.toNNReal) ∂P
    let L := ∫ y, lppdLoo (looMeanPosterior s y) (normalMeanDensity s) y ∂P
    E - L = Real.log (4 / 3) ∧ 1 / 4 ≤ E - L ∧ E - L ≤ 1 / 3 ∧
      ∫ y, pLoo (flatMeanPosterior s y) (looMeanPosterior s y) (normalMeanDensity s) y ∂P =
        Real.log (4 / 3) + 2 / 3 ∧
      ∫ y, aic (normalMeanDensity s) y (MetaAnalysis.regMean y) 1 ∂P =
        2 * Real.log (2 * Real.pi * s) + 3 ∧
      E - ((∫ y, logLik (normalMeanDensity s) y (MetaAnalysis.regMean y) ∂P) - 1) =
        1 / 2 - Real.log (3 / 2) ∧
      0 < E - ((∫ y, logLik (normalMeanDensity s) y (MetaAnalysis.regMean y) ∂P) - 1) := by
  intro P E L
  have hn : 2 ≤ Fintype.card (Fin 2) := by simp
  obtain ⟨g1, g2, g3, -⟩ := integral_elppd_sub_lppdLoo_flat (ι := Fin 2) hs hn θ
  obtain ⟨-, a1⟩ := integral_aic_flat (ι := Fin 2) hs hn θ
  obtain ⟨b1, b2, -⟩ := integral_elppd_sub_logLik_flat (ι := Fin 2) hs hn θ
  have p1 := integral_pLoo_flat (ι := Fin 2) hs hn θ
  simp only [Fintype.card_fin, Nat.cast_ofNat] at g1 g2 g3 a1 b1 b2 p1
  have hl : -(2 * Real.log (1 - 1 / (2 : ℝ) ^ 2)) / 2 = Real.log (4 / 3) := by
    rw [show (1 : ℝ) - 1 / 2 ^ 2 = (4 / 3)⁻¹ by norm_num, Real.log_inv]
    ring
  have hb : (1 : ℝ) / 2 - 2 * Real.log (1 + 1 / 2) / 2 = 1 / 2 - Real.log (3 / 2) := by
    norm_num
  refine ⟨g1.trans hl, ?_, ?_, ?_, ?_, b1.trans hb, b2⟩
  · exact (le_of_eq (by norm_num)).trans g2
  · exact g3.trans_eq (by norm_num)
  · rw [p1, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
    rw [show (3 : ℝ) / 4 = (4 / 3)⁻¹ by norm_num, Real.log_inv]
    ring
  · rw [a1]
    ring

/-- The sample `(-2, 2)`. -/
noncomputable def sampleTwo : Fin 2 → ℝ := ![-2, 2]

lemma sampleTwo_stats : MetaAnalysis.regMean sampleTwo = 0 ∧ withinSS sampleTwo = 8 := by
  have hm : MetaAnalysis.regMean sampleTwo = 0 := by
    simp [MetaAnalysis.regMean, sampleTwo, Fin.sum_univ_two]
  refine ⟨hm, ?_⟩
  rw [withinSS, hm]
  simp [sampleTwo, Fin.sum_univ_two]
  norm_num

/-- **The conjugate prior `N(1, 1/2)` with `y = (-2, 2)` and `s = 1`**:
`lppd_loo = -log(2π) + log(3/4) - 17/3`; as `m → ∞`, `lppd_loo → -log(2π) - 5`. -/
theorem conj_loo_example :
    lppdLoo (conjLooPosterior 1 2 1 sampleTwo) (normalMeanDensity 1) sampleTwo =
        -Real.log (2 * Real.pi) + Real.log (3 / 4) - 17 / 3 ∧
      Tendsto (fun m => lppdLoo (conjLooPosterior 1 m 1 sampleTwo) (normalMeanDensity 1)
        sampleTwo) atTop (𝓝 (-Real.log (2 * Real.pi) - 5)) := by
  have hn : 2 ≤ Fintype.card (Fin 2) := by simp
  obtain ⟨hm, hS⟩ := sampleTwo_stats
  refine ⟨?_, ?_⟩
  · rw [lppdLoo_conjLooPosterior one_pos (by norm_num) hn, hm, hS]
    simp only [Fintype.card_fin, Nat.cast_ofNat, mul_one]
    norm_num
    ring
  · have h := tendsto_lppdLoo_conjLooPosterior one_pos hn 1 sampleTwo
    have e : logLik (normalMeanDensity 1) sampleTwo 1 = -Real.log (2 * Real.pi) - 5 := by
      rw [logLik_normalMeanDensity one_pos, hm, hS]
      simp only [Fintype.card_fin, Nat.cast_ofNat, mul_one]
      norm_num
      ring
    rwa [e] at h

end NetworkMetaAnalysis

end CausalInference
