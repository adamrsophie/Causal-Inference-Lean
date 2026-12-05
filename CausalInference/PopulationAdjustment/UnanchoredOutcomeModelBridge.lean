/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.UnanchoredOutcomeModel
public import CausalInference.NetworkMetaRegression.UnanchoredMarginalEffectLink

/-!
# Omitted prognostic factors and unanchored marginal effects

The reduced outcome surface averages the full surface over the source law of the independent
factor. Standardizing that surface in the target leaves the comparison arm unchanged.

## Main results

* `linkMarginal_omitted_identity`, `linkMarginal_omitted_log`,
  `linkMarginal_omitted_log_gaussian`: the reduced comparison equals the full target comparison
  plus an omitted-factor term.
* `linkMarginal_omitted_logit_gaussian_sign`: with equal Gaussian variances, the logit-scale
  discrepancy has the sign of the coefficient times the shift in the omitted mean.
* `calibrated_unanchored_eq_marginalEffect`: with identification on the full covariate law,
  the calibrated model recovers the target population effect.

## References

* D. M. Phillippo, A. E. Ades, S. Dias, S. Palmer, K. R. Abrams and N. J. Welton, *Methods for
  population-adjusted indirect comparisons in health technology appraisal*, Medical Decision
  Making 38 (2018), 200 to 211.
-/

@[expose] public section

namespace CausalInference.PopulationAdjustment

open MeasureTheory ProbabilityTheory EffectMeasure IndirectComparison NetworkMetaRegression Real

section Omitted

variable {ν lA lB : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure lA]
  [IsProbabilityMeasure lB]

/-- On the identity link, the source-averaged outcome surface adds the coefficient times
the source-minus-target mean shift to the full target marginal comparison. -/
theorem linkMarginal_omitted_identity (b₀ b₁ bU : ℝ) {ma : ℝ → ℝ} (hma : Integrable ma ν)
    (hx : Integrable id ν) (hA : Integrable id lA) (hB : Integrable id lB) :
    linkMarginal id ν ma (fun x => ∫ u, b₀ + b₁ * x + bU * u ∂lB) =
      linkMarginal id (ν.prod lA) (fun z => ma z.1) (fun z => b₀ + b₁ * z.1 + bU * z.2) +
        bU * (∫ u, u ∂lB - ∫ u, u ∂lA) := by
  have hma' := hma.comp_fst lA
  have e : ∫ z, ma z.1 ∂(ν.prod lA) = ∫ x, ma x ∂ν := by
    rw [integral_prod _ hma']
    simp
  simp only [linkMarginal, id, e]
  linarith [omittedBias_identity b₀ b₁ bU hx hA hB]

/-- On the log link, the source-averaged outcome surface adds the difference in log exponential
moments of the omitted factor to the full target marginal comparison. -/
theorem linkMarginal_omitted_log (b₀ b₁ bU : ℝ) {ma : ℝ → ℝ} (hma : Integrable ma ν)
    (_hpos : 0 < ∫ x, ma x ∂ν) (hx : Integrable (fun x => exp (b₁ * x)) ν)
    (hA : Integrable (fun u => exp (bU * u)) lA) (hB : Integrable (fun u => exp (bU * u)) lB) :
    linkMarginal log ν ma (fun x => ∫ u, exp (b₀ + b₁ * x + bU * u) ∂lB) =
      linkMarginal log (ν.prod lA) (fun z => ma z.1) (fun z => exp (b₀ + b₁ * z.1 + bU * z.2)) +
        (log (∫ u, exp (bU * u) ∂lB) - log (∫ u, exp (bU * u) ∂lA)) := by
  have hma' := hma.comp_fst lA
  have e : ∫ z, ma z.1 ∂(ν.prod lA) = ∫ x, ma x ∂ν := by
    rw [integral_prod _ hma']
    simp
  simp only [linkMarginal, e]
  linarith [omittedBias_log b₀ b₁ bU hx hA hB]

/-- The log-scale discrepancy for independent Gaussian omitted factors separates into a mean
term and a variance term. -/
theorem linkMarginal_omitted_log_gaussian (b₀ b₁ bU : ℝ) {ma : ℝ → ℝ}
    (hma : Integrable ma ν) (_hpos : 0 < ∫ x, ma x ∂ν)
    (hx : Integrable (fun x => exp (b₁ * x)) ν) (μA μB : ℝ) (vA vB : NNReal) :
    linkMarginal log ν ma (fun x => ∫ u, exp (b₀ + b₁ * x + bU * u) ∂gaussianReal μB vB) =
      linkMarginal log (ν.prod (gaussianReal μA vA)) (fun z => ma z.1)
        (fun z => exp (b₀ + b₁ * z.1 + bU * z.2)) +
        (bU * (μB - μA) + bU ^ 2 * ((vB : ℝ) - vA) / 2) := by
  have hma' := hma.comp_fst (gaussianReal μA vA)
  have e : ∫ z, ma z.1 ∂(ν.prod (gaussianReal μA vA)) = ∫ x, ma x ∂ν := by
    rw [integral_prod _ hma']
    simp
  simp only [linkMarginal, e]
  linarith [omittedBias_log_gaussian b₀ b₁ bU hx μA μB vA vB]

end Omitted

private theorem integrable_sigmoid_of_measurable {X : Type*} [MeasurableSpace X]
    {F : Measure X} [IsFiniteMeasure F] {f : X → ℝ} (hf : Measurable f) :
    Integrable (fun x => sigmoid (f x)) F := by
  refine Integrable.of_bound (continuous_sigmoid.measurable.comp hf).aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (sigmoid_pos _)]
    exact (sigmoid_lt_one _).le

/-- With equal variances, the logit-scale contrast of the reduced and full target calculations
is positive, zero, or negative exactly when the omitted coefficient times the source-minus-target
mean shift is positive, zero, or negative, respectively. -/
theorem linkMarginal_omitted_logit_gaussian_sign {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (b₀ b₁ bU μA μB : ℝ) (v : NNReal) {ma : ℝ → ℝ} (hma : Integrable ma ν)
    (_hdom : ∫ x, ma x ∂ν ∈ Set.Ioo (0 : ℝ) 1) :
    let bias := linkMarginal logit ν ma
      (fun x => ∫ u, sigmoid (b₀ + b₁ * x + bU * u) ∂gaussianReal μB v) -
      linkMarginal logit (ν.prod (gaussianReal μA v)) (fun z => ma z.1)
        (fun z => sigmoid (b₀ + b₁ * z.1 + bU * z.2))
    (0 < bias ↔ 0 < bU * (μB - μA)) ∧
      (bias = 0 ↔ bU * (μB - μA) = 0) ∧ (bias < 0 ↔ bU * (μB - μA) < 0) := by
  intro bias
  let h : ℝ × ℝ → ℝ := fun z => b₀ + b₁ * z.1 + bU * z.2
  let m := shiftMean (ν.prod (gaussianReal 0 v)) sigmoid h
  have hint (c : ℝ) : Integrable (fun z => sigmoid (c + h z)) (ν.prod (gaussianReal 0 v)) :=
    integrable_sigmoid_of_measurable (by dsimp [h]; fun_prop)
  have hmono : StrictMono m := shiftMean_strictMono sigmoid_strictMono hint
  have hm (μ : ℝ) :
      ∫ x, (∫ u, sigmoid (h (x, u)) ∂gaussianReal μ v) ∂ν = m (bU * μ) := by
    change _ = shiftMean (ν.prod (gaussianReal 0 v)) sigmoid h (bU * μ)
    rw [show gaussianReal μ v = (gaussianReal 0 v).map (μ + ·) by
      rw [gaussianReal_map_const_add, zero_add], shiftMean, integral_prod _ (hint _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [integral_map (by fun_prop) (by dsimp [h]; fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    change sigmoid (b₀ + b₁ * x + bU * (μ + u)) = sigmoid (bU * μ + (b₀ + b₁ * x + bU * u))
    exact congrArg sigmoid (by ring)
  have hA : ∫ z, sigmoid (h z) ∂(ν.prod (gaussianReal μA v)) = m (bU * μA) := by
    rw [integral_prod _ (integrable_sigmoid_of_measurable (by dsimp [h]; fun_prop)), hm]
  have hma' := hma.comp_fst (gaussianReal μA v)
  have e : ∫ z, ma z.1 ∂(ν.prod (gaussianReal μA v)) = ∫ x, ma x ∂ν := by
    rw [integral_prod _ hma']
    simp
  have hmem (c : ℝ) : m c ∈ Set.Ioo (0 : ℝ) 1 :=
    integral_mem_Ioo_zero_one (hint c) (ae_of_all _ fun _ => ⟨sigmoid_pos _, sigmoid_lt_one _⟩)
  have hlogit : StrictMono (fun c => logit (m c)) := by
    intro x y hxy
    have hx := hmem x
    have hy := hmem y
    have hxy' := hmono hxy
    change logit (m x) < logit (m y)
    rw [logit_eq_log_sub_log hx.1 hx.2, logit_eq_log_sub_log hy.1 hy.2]
    have h1 := log_lt_log hx.1 hxy'
    have h2 := log_lt_log (sub_pos.2 hy.2) (sub_lt_sub_left hxy' 1)
    linarith
  have hb : bias = logit (m (bU * μB)) - logit (m (bU * μA)) := by
    change logit (∫ x, (∫ u, sigmoid (h (x, u)) ∂gaussianReal μB v) ∂ν) -
      logit (∫ x, ma x ∂ν) - (logit (∫ z, sigmoid (h z) ∂(ν.prod (gaussianReal μA v))) -
        logit (∫ z, ma z.1 ∂(ν.prod (gaussianReal μA v)))) = _
    rw [hm, hA, e]
    ring
  rw [hb, sub_pos, sub_eq_zero, sub_neg, mul_sub]
  exact ⟨hlogit.lt_iff_lt.trans sub_pos.symm,
    hlogit.injective.eq_iff.trans sub_eq_zero.symm, hlogit.lt_iff_lt.trans sub_neg.symm⟩

/-- Calibration followed by standardization on a sufficient covariate set recovers the
target causal marginal effect on the chosen scale. -/
theorem calibrated_unanchored_eq_marginalEffect {Ω₁ Ω₂ Ω₃ J K : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃] {p : ℕ}
    {S : UnanchoredSetting Ω₁ Ω₂ Ω₃ (Fin p → ℝ) K}
    [IsFiniteMeasure S.sourceA.μ] [IsFiniteMeasure S.sourceB.μ] [IsProbabilityMeasure S.target.μ]
    {FB : Measure (Fin p → ℝ)} [IsProbabilityMeasure FB]
    {M : MultilevelModel J K p} {jA jB : J} {ginv : ℝ → ℝ} {D : Set ℝ} (g : ℝ → ℝ)
    (hmono : StrictMono ginv) (hM : M ∈ MultilevelModel.unanchoredClass ginv FB S.a S.b)
    (hS : S.IdentificationAssumptions D (M.surface ginv (M.μ jA) S.a)
      (M.surface ginv (M.μ jB) S.b)) :
    g (shiftMean S.target.covLaw ginv (fun x => x ⬝ᵥ M.cellSlope S.a)
        (calibratedShift FB ginv (M.cellSlope S.a) (M.armMean ginv (M.μ jB) FB S.b))) -
      g (shiftMean S.target.covLaw ginv (fun x => x ⬝ᵥ M.cellSlope S.a)
        (M.cellIntercept jA S.a)) = S.target.marginalEffect g S.a S.b := by
  have hId := (hS.identification g).2.2.2.2.2.2.2.2.2.2
  exact ((MultilevelModel.unanchored_estimand_eq_calibrated (jA := jA) (jB := jB)
    hmono hM S.target.covLaw g).2).symm.trans hId.symm

end CausalInference.PopulationAdjustment
