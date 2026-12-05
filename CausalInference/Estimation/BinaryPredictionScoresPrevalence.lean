/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.BinaryPredictionScores
public import CausalInference.Estimation.BinaryPredictionScoresRanking

/-!
# Changing prevalence with fixed conditional score laws

## Main results

* `binary_prevalence_comparison_example` has fixed case and noncase scores, so concordance
  stays one while the Brier score changes from one sixteenth to three sixteenths.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference

open MeasureTheory BiasAnalysis.DiagnosticAccuracy MissingData

private theorem brier_mixture_half_zero {q : ℝ} (hq : 0 ≤ q) :
    binaryBrierScore (binaryPredictionMixture q (Measure.dirac (1 / 2)) (Measure.dirac 0))
      Prod.snd Prod.fst = q / 4 := by
  let f := fun z : Bool × ℝ => (z.2 - respInd Prod.fst z) ^ 2
  have hm (s : Bool) : Measurable (fun x : ℝ => (s, x)) := measurable_const.prodMk measurable_id
  have hi (c : ℝ) (z : Bool × ℝ) : Integrable f (ENNReal.ofReal c • Measure.dirac z) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold binaryBrierScore binaryPredictionMixture
  rw [Measure.map_dirac' (hm true) (1 / 2), Measure.map_dirac' (hm false) 0,
    integral_add_measure (hi q (true, 1 / 2)) (hi (1 - q) (false, 0)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [f, ENNReal.toReal_ofReal hq, respInd_apply]
  ring

/-- When cases score one half and noncases score zero, changing prevalence from one quarter
to three quarters increases the Brier score from one sixteenth to three sixteenths.
Concordance remains one. -/
theorem binary_prevalence_comparison_example :
    let P : Measure ℝ := Measure.dirac (1 / 2)
    let Q : Measure ℝ := Measure.dirac 0
    let μ₁ := binaryPredictionMixture (1 / 4) P Q
    let μ₂ := binaryPredictionMixture (3 / 4) P Q
    IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      μ₁.real (Prod.fst ⁻¹' {true}) = 1 / 4 ∧ μ₂.real (Prod.fst ⁻¹' {true}) = 3 / 4 ∧
      binaryBrierScore μ₁ Prod.snd Prod.fst = 1 / 16 ∧
      binaryBrierScore μ₂ Prod.snd Prod.fst = 3 / 16 ∧
      binaryConcordance μ₁ Prod.snd Prod.fst = 1 ∧ binaryConcordance μ₂ Prod.snd Prod.fst = 1 := by
  intro P Q μ₁ μ₂
  have hauc : auc P Q = 1 := by
    rw [auc, concordance, tieProb]
    norm_num [P, Q, Measure.dirac_prod_dirac, measureReal_def,
      Measure.dirac_apply' _ (measurableSet_lt measurable_snd measurable_fst),
      Measure.dirac_apply' _ (measurableSet_eq_fun measurable_fst measurable_snd)]
  have h₁ := binary_prediction_mixture_probability (q := 1 / 4) (by norm_num) (by norm_num) P Q
  have h₂ := binary_prediction_mixture_probability (q := 3 / 4) (by norm_num) (by norm_num) P Q
  refine ⟨h₁.1, h₂.1, h₁.2, h₂.2, ?_, ?_, ?_, ?_⟩
  · change binaryBrierScore (binaryPredictionMixture (1 / 4) P Q) Prod.snd Prod.fst = _
    rw [brier_mixture_half_zero (by norm_num)]
    norm_num
  · change binaryBrierScore (binaryPredictionMixture (3 / 4) P Q) Prod.snd Prod.fst = _
    rw [brier_mixture_half_zero (by norm_num)]
    norm_num
  · change binaryConcordance (binaryPredictionMixture (1 / 4) P Q) Prod.snd Prod.fst = 1
    rw [binary_concordance_mixture (by norm_num) (by norm_num), hauc]
  · change binaryConcordance (binaryPredictionMixture (3 / 4) P Q) Prod.snd Prod.fst = 1
    rw [binary_concordance_mixture (by norm_num) (by norm_num), hauc]

end CausalInference

