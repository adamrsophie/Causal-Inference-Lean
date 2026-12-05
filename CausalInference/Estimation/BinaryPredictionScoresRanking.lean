/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.DiagnosticAccuracy
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

/-!
# Balanced accuracy and tie-adjusted concordance

## Main definitions

* `binaryBalancedAccuracy` averages sensitivity and specificity at one half.
* `binaryClassScoreLaw` is the conditional score law for a binary class.
* `binaryConcordance` uses the tie-adjusted concordance of the conditional laws.
* `binaryPredictionMixture` pools fixed class score laws at a given prevalence.

## Main results

* `binary_balanced_accuracy_of_constant_class` gives chance accuracy.
* `binary_concordance_of_indep` gives chance concordance under independence.
* `binary_auc_map_strictMono` gives invariance under increasing transformations.
* `binary_concordance_mixture` gives invariance to class proportions with fixed conditional laws.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference

open MeasureTheory ProbabilityTheory BiasAnalysis.DiagnosticAccuracy Set
open scoped ENNReal

/-- Balanced accuracy is the average of sensitivity and specificity at threshold one half. -/
noncomputable def binaryBalancedAccuracy (P Q : Measure ℝ) : ℝ :=
  (posFraction P (1 / 2) + (1 - posFraction Q (1 / 2))) / 2

private theorem positive_fraction_one {P : Measure ℝ} [IsProbabilityMeasure P]
    (h : ∀ᵐ x ∂P, 1 / 2 ≤ x) : posFraction P (1 / 2) = 1 := by
  have hz : P (Ici (1 / 2 : ℝ))ᶜ = 0 := ae_iff.mp h
  have hr : P.real (Ici (1 / 2 : ℝ))ᶜ = 0 := by
    rw [measureReal_def, hz, ENNReal.toReal_zero]
  rw [probReal_compl_eq_one_sub measurableSet_Ici] at hr
  unfold posFraction
  linarith

private theorem positive_fraction_zero {P : Measure ℝ} (h : ∀ᵐ x ∂P, x < 1 / 2) :
    posFraction P (1 / 2) = 0 := by
  have hs : {x : ℝ | ¬ x < 1 / 2} = Ici (1 / 2) := by ext x; simp
  rw [ae_iff, hs] at h
  rw [posFraction, measureReal_def, h, ENNReal.toReal_zero]

/-- A classifier that predicts the same class almost surely in both outcome classes has
balanced accuracy one half. -/
theorem binary_balanced_accuracy_of_constant_class (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ((∀ᵐ x ∂P, 1 / 2 ≤ x) ∧ (∀ᵐ x ∂Q, 1 / 2 ≤ x)) ∨
      ((∀ᵐ x ∂P, x < 1 / 2) ∧ (∀ᵐ x ∂Q, x < 1 / 2))) :
    binaryBalancedAccuracy P Q = 1 / 2 := by
  rcases h with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · rw [binaryBalancedAccuracy, positive_fraction_one hP, positive_fraction_one hQ]
    norm_num
  · rw [binaryBalancedAccuracy, positive_fraction_zero hP, positive_fraction_zero hQ]
    norm_num

/-- Independent draws from identical score laws give the chance concordance, including ties. -/
theorem binary_auc_self (P : Measure ℝ) [IsProbabilityMeasure P] : auc P P = 1 / 2 := by
  let g : Set (ℝ × ℝ) := {z | z.2 < z.1}
  let l : Set (ℝ × ℝ) := {z | z.1 < z.2}
  let t : Set (ℝ × ℝ) := {z | z.1 = z.2}
  have hg : MeasurableSet g := measurableSet_lt measurable_snd measurable_fst
  have hl : MeasurableSet l := measurableSet_lt measurable_fst measurable_snd
  have ht : MeasurableSet t := measurableSet_eq_fun measurable_fst measurable_snd
  have hd : Disjoint g l := disjoint_left.mpr fun z h₁ h₂ =>
    lt_asymm (show z.2 < z.1 from h₁) (show z.1 < z.2 from h₂)
  have hu : g ∪ l = tᶜ := by
    ext z
    change (z.2 < z.1 ∨ z.1 < z.2) ↔ z.1 ≠ z.2
    exact or_comm.trans ne_iff_lt_or_gt.symm
  have hm : (P.prod P).real l = (P.prod P).real g := by
    change (P.prod P).real (Prod.swap ⁻¹' g) = _
    rw [← map_measureReal_apply measurable_swap hg, Measure.prod_swap]
  have he := measureReal_union (μ := P.prod P) hd hl
  rw [hu, probReal_compl_eq_one_sub ht, hm] at he
  change (P.prod P).real g + (P.prod P).real t / 2 = 1 / 2
  linarith

/-- The tie-adjusted concordance is invariant under a strictly increasing score transformation. -/
theorem binary_auc_map_strictMono (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : ℝ → ℝ} (hf : StrictMono f) :
    auc (P.map f) (Q.map f) = auc P Q := by
  have hm : Measurable f := hf.monotone.measurable
  have hp : Measurable (Prod.map f f) := (hm.comp measurable_fst).prodMk (hm.comp measurable_snd)
  have hlt : MeasurableSet {z : ℝ × ℝ | z.2 < z.1} := measurableSet_lt measurable_snd measurable_fst
  have heq : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hl : Prod.map f f ⁻¹' {z : ℝ × ℝ | z.2 < z.1} = {z | z.2 < z.1} := by
    ext z
    exact hf.lt_iff_lt
  have he : Prod.map f f ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {z | z.1 = z.2} := by
    ext z
    exact hf.injective.eq_iff
  rw [auc, auc, concordance, concordance, tieProb, tieProb, Measure.map_prod_map P Q hm hm,
    map_measureReal_apply hp hlt, map_measureReal_apply hp heq, hl, he]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The score law conditioned on observing the given class. -/
noncomputable def binaryClassScoreLaw (μ : Measure Ω) (score : Ω → ℝ) (Y : Ω → Bool)
    (b : Bool) : Measure ℝ :=
  (μ[|Y ⁻¹' {b}]).map score

/-- The binary prediction concordance counts ties as one half. -/
noncomputable def binaryConcordance (μ : Measure Ω) (score : Ω → ℝ) (Y : Ω → Bool) : ℝ :=
  auc (binaryClassScoreLaw μ score Y true) (binaryClassScoreLaw μ score Y false)

/-- If a class has positive probability and a constant score, its conditional score law
is the point mass at that score. -/
theorem binary_class_score_law_of_eq_on [IsProbabilityMeasure μ] {score : Ω → ℝ}
    {Y : Ω → Bool} (hY : Measurable Y) (b : Bool) (hb : μ (Y ⁻¹' {b}) ≠ 0) {c : ℝ}
    (h : ∀ ω, Y ω = b → score ω = c) :
    binaryClassScoreLaw μ score Y b = Measure.dirac c := by
  have := cond_isProbabilityMeasure hb
  have heq : score =ᵐ[μ[|Y ⁻¹' {b}]] (fun _ => c) :=
    ae_cond_of_forall_mem (hY (measurableSet_singleton b)) fun ω hω => h ω hω
  rw [binaryClassScoreLaw, Measure.map_congr heq, Measure.map_const, measure_univ, one_smul]

/-- A constant score gives concordance one half when both classes occur. -/
theorem binary_concordance_constant [IsProbabilityMeasure μ] {Y : Ω → Bool}
    (hY : Measurable Y) (hb : ∀ b : Bool, μ (Y ⁻¹' {b}) ≠ 0) (c : ℝ) :
    binaryConcordance μ (fun _ => c) Y = 1 / 2 := by
  rw [binaryConcordance, binary_class_score_law_of_eq_on hY true (hb true) (fun _ _ => rfl),
    binary_class_score_law_of_eq_on hY false (hb false) (fun _ _ => rfl)]
  exact binary_auc_self _

private theorem class_score_law_of_indep [IsProbabilityMeasure μ] {score : Ω → ℝ}
    {Y : Ω → Bool} (hY : Measurable Y) (hs : Measurable score) (hI : IndepFun Y score μ)
    (b : Bool) (hb : μ (Y ⁻¹' {b}) ≠ 0) :
    binaryClassScoreLaw μ score Y b = μ.map score := by
  ext s hms
  rw [binaryClassScoreLaw, Measure.map_apply hs hms, cond_apply (hY (measurableSet_singleton b)),
    hI.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton b) hms,
    ← mul_assoc, ENNReal.inv_mul_cancel hb (measure_ne_top _ _), one_mul,
    Measure.map_apply hs hms]

/-- If the score and outcome are independent and both classes occur, concordance is one half. -/
theorem binary_concordance_of_indep [IsProbabilityMeasure μ] {score : Ω → ℝ} {Y : Ω → Bool}
    (hY : Measurable Y) (hs : Measurable score) (hI : IndepFun Y score μ)
    (hb : ∀ b : Bool, μ (Y ⁻¹' {b}) ≠ 0) : binaryConcordance μ score Y = 1 / 2 := by
  rw [binaryConcordance, class_score_law_of_indep hY hs hI true (hb true),
    class_score_law_of_indep hY hs hI false (hb false)]
  have := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2
    (inferInstance : IsProbabilityMeasure μ)
  exact binary_auc_self _

/-- A joint score and outcome law with probability weight `q` on the case score law. -/
noncomputable def binaryPredictionMixture (q : ℝ) (P Q : Measure ℝ) : Measure (Bool × ℝ) :=
  ENNReal.ofReal q • P.map (fun x => (true, x)) +
    ENNReal.ofReal (1 - q) • Q.map (fun x => (false, x))

private theorem mixture_class_mass (q : ℝ) (P Q : Measure ℝ) (b : Bool)
    {s : Set ℝ} (hs : MeasurableSet s) :
    binaryPredictionMixture q P Q (Prod.fst ⁻¹' {b} ∩ Prod.snd ⁻¹' s) =
      if b then ENNReal.ofReal q * P s else ENNReal.ofReal (1 - q) * Q s := by
  have hm (a : Bool) : Measurable (fun x : ℝ => (a, x)) := measurable_const.prodMk measurable_id
  have hi : MeasurableSet (Prod.fst ⁻¹' {b} ∩ Prod.snd ⁻¹' s) :=
    (measurable_fst (measurableSet_singleton b)).inter (measurable_snd hs)
  have hp (a : Bool) : (fun x : ℝ => (a, x)) ⁻¹' (Prod.fst ⁻¹' {b} ∩ Prod.snd ⁻¹' s) =
      if a = b then s else ∅ := by
    ext x
    by_cases h : a = b <;> simp [h]
  simp only [binaryPredictionMixture, add_apply, smul_apply, smul_eq_mul,
    Measure.map_apply (hm _) hi, hp]
  cases b <;> simp

/-- Mixing two probability laws at a valid prevalence is normalized, and the case mass equals
the mixture proportion. -/
theorem binary_prediction_mixture_probability {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (binaryPredictionMixture q P Q) ∧
      (binaryPredictionMixture q P Q).real (Prod.fst ⁻¹' {true}) = q := by
  constructor
  · constructor
    have hm (s : Bool) : Measurable (fun x : ℝ => (s, x)) := measurable_const.prodMk measurable_id
    simp only [binaryPredictionMixture, add_apply, smul_apply, smul_eq_mul,
      Measure.map_apply (hm _) MeasurableSet.univ, preimage_univ, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hq (sub_nonneg.mpr hq'), add_sub_cancel, ENNReal.ofReal_one]
  · have h := mixture_class_mass q P Q true MeasurableSet.univ
    simp only [preimage_univ, inter_univ, ite_true, measure_univ, mul_one] at h
    rw [measureReal_def, h, ENNReal.toReal_ofReal hq]

/-- For interior class proportions the conditional score law of the mixture is exactly the
specified case or noncase law. -/
theorem binary_class_score_law_mixture {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (b : Bool) :
    binaryClassScoreLaw (binaryPredictionMixture q P Q) Prod.snd Prod.fst b =
      if b then P else Q := by
  have hu := mixture_class_mass q P Q b MeasurableSet.univ
  simp only [preimage_univ, inter_univ, measure_univ, mul_one] at hu
  ext s hs
  rw [binaryClassScoreLaw, Measure.map_apply measurable_snd hs,
    cond_apply (measurable_fst (measurableSet_singleton b)), mixture_class_mass q P Q b hs, hu]
  have hn (r : ℝ) (hr : 0 < r) (x : ℝ≥0∞) : (ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal r * x) = x := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hr))
      ENNReal.ofReal_ne_top, one_mul]
  cases b
  · simpa using hn (1 - q) (sub_pos.mpr hq') (Q s)
  · simpa using hn q hq (P s)

/-- With fixed conditional score laws, the concordance of the mixture equals their
tie-adjusted concordance for every interior prevalence. -/
theorem binary_concordance_mixture {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    binaryConcordance (binaryPredictionMixture q P Q) Prod.snd Prod.fst = auc P Q := by
  rw [binaryConcordance, binary_class_score_law_mixture hq hq' P Q true,
    binary_class_score_law_mixture hq hq' P Q false]
  rfl

end CausalInference

