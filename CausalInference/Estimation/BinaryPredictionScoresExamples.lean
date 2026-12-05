/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.BinaryPredictionScoresPrevalence
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Numerical instances of binary prediction scores

## Main results

* `binary_brier_rare_outcome_example` gives the scores of two constant predictions.
* `binary_brier_decomposition_rare_example` evaluates the rare-outcome decomposition.
* `binary_balanced_accuracy_constant_class_example` gives chance balanced accuracy.
* `binary_concordance_independent_example` gives chance concordance with independent scores.
* `binary_auc_increasing_example` checks preservation of a perfect ranking.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference

open MeasureTheory ProbabilityTheory MissingData BiasAnalysis.DiagnosticAccuracy
open scoped unitInterval

/-- A binary outcome law with prevalence one hundredth. -/
noncomputable def binaryRareOutcomeLaw : Measure Bool :=
  bernoulliMeasure true false (⟨1 / 100, by constructor <;> norm_num⟩ : I)

instance : IsProbabilityMeasure binaryRareOutcomeLaw := by
  unfold binaryRareOutcomeLaw
  infer_instance

private theorem rare_outcome_prevalence : ∫ b, respInd id b ∂binaryRareOutcomeLaw = 1 / 100 := by
  rw [binaryRareOutcomeLaw, integral_bernoulliMeasure]
  norm_num [respInd_apply]

private theorem rare_outcome_class_mass (b : Bool) :
    binaryRareOutcomeLaw.real {b} = if b then 1 / 100 else 99 / 100 := by
  classical
  rw [binaryRareOutcomeLaw, bernoulliMeasure_real_apply _ (measurableSet_singleton b)]
  cases b <;> (norm_num [unitInterval.toNNReal, unitInterval.symm]; rfl)

private theorem rare_outcome_class_nonzero (b : Bool) : binaryRareOutcomeLaw {b} ≠ 0 := by
  apply (measureReal_ne_zero_iff (measure_ne_top _ _)).1
  rw [rare_outcome_class_mass]
  cases b <;> norm_num

/-- At prevalence one hundredth, the constant prevalence prediction has Brier score
ninety-nine ten-thousandths, while predicting one gives ninety-nine hundredths. -/
theorem binary_brier_rare_outcome_example :
    binaryBrierScore binaryRareOutcomeLaw (fun _ => 1 / 100) id = 99 / 10000 ∧
      binaryBrierScore binaryRareOutcomeLaw (fun _ => 1) id = 99 / 100 ∧
      binaryBrierScore binaryRareOutcomeLaw (fun _ => 1 / 100) id ∈ Set.Icc 0 1 := by
  have h := binary_brier_at_prevalence (μ := binaryRareOutcomeLaw) (Y := id) measurable_id
  dsimp only at h
  rw [rare_outcome_prevalence] at h
  refine ⟨h.1.trans (by norm_num), ?_, ?_⟩
  · rw [binary_brier_constant measurable_id (by constructor <;> norm_num)]
    rw [rare_outcome_prevalence]
    norm_num
  · exact binary_brier_mem_Icc aemeasurable_const measurable_id
      (ae_of_all _ fun _ => by constructor <;> norm_num)

/-- With no covariate information, predicting zero has probability error one ten-thousandth
and conditional variance ninety-nine ten-thousandths. The constant prevalence prediction
has smaller expected loss. -/
theorem binary_brier_decomposition_rare_example :
    binaryBrierScore binaryRareOutcomeLaw (fun _ => 0) id = 1 / 10000 + 99 / 10000 ∧
      binaryBrierScore binaryRareOutcomeLaw (fun _ => 1 / 100) id ≤
        binaryBrierScore binaryRareOutcomeLaw (fun _ => 0) id := by
  have hb : ∀ᵐ b ∂binaryRareOutcomeLaw, (0 : ℝ) ∈ Set.Icc 0 1 :=
    ae_of_all _ fun _ => ⟨le_rfl, zero_le_one⟩
  have h := binary_brier_decomposition (m := ⊥) bot_le (p := fun _ => 0) (Y := id)
    stronglyMeasurable_const measurable_id hb
  have hm := binary_brier_minimized (m := ⊥) bot_le (p := fun _ => 0) (Y := id)
    stronglyMeasurable_const measurable_id hb
  dsimp only at h
  rw [condExp_bot, rare_outcome_prevalence] at h hm
  refine ⟨?_, hm⟩
  rw [h]
  simp only [integral_const, probReal_univ, one_smul]
  norm_num

/-- Case scores of one quarter and noncase scores of zero are both classified as noncases. -/
theorem binary_balanced_accuracy_constant_class_example :
    binaryBalancedAccuracy (Measure.dirac (1 / 4)) (Measure.dirac 0) = 1 / 2 := by
  apply binary_balanced_accuracy_of_constant_class
  right
  constructor <;> norm_num

/-- A constant score gives chance concordance for the rare outcome law. -/
theorem binary_concordance_constant_rare_example :
    binaryConcordance binaryRareOutcomeLaw (fun _ => 0) id = 1 / 2 := by
  apply binary_concordance_constant measurable_id
  exact rare_outcome_class_nonzero

/-- A fair two-point score drawn independently of the rare outcome gives concordance one half. -/
theorem binary_concordance_independent_example :
    let Q := bernoulliMeasure (1 : ℝ) 0 (⟨1 / 2, by constructor <;> norm_num⟩ : I)
    binaryConcordance (binaryRareOutcomeLaw.prod Q) Prod.snd Prod.fst = 1 / 2 := by
  intro Q
  have : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  apply binary_concordance_of_indep measurable_fst measurable_snd
  · exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  · intro b
    rw [← Measure.map_apply measurable_fst (measurableSet_singleton b),
      (measurePreserving_fst (μ := binaryRareOutcomeLaw) (ν := Q)).map_eq]
    exact rare_outcome_class_nonzero b

/-- Increasing all scores by an affine map with slope two preserves a concordance of one. -/
theorem binary_auc_increasing_example :
    auc ((Measure.dirac (1 / 2)).map (fun x => 2 * x + 1))
      ((Measure.dirac 0).map (fun x => 2 * x + 1)) = 1 := by
  rw [binary_auc_map_strictMono _ _ (by intro x y h; dsimp; linarith)]
  norm_num [auc, concordance, tieProb, Measure.dirac_prod_dirac, measureReal_def,
    Measure.dirac_apply' _ (measurableSet_lt measurable_snd measurable_fst),
    Measure.dirac_apply' _ (measurableSet_eq_fun measurable_fst measurable_snd)]

end CausalInference

