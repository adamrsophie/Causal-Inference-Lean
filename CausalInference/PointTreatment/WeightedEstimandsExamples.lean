/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.WeightedEstimands
public import CausalInference.PointTreatment.WeightedEstimandsBalance
public import CausalInference.PointTreatment.TreatedIdentificationExamples

/-!
# Weighted effects in a two-cell population

The two populations compared by weighting have different covariate distributions.
The finite sample illustrates exact overlap balance for a saturated logistic fit.

## Main results

* `half_weighted_effects`: average, treated, overlap and trimmed effects.
* `five_overlap_balance`: exact balance at a weighted mean of `4 / 7`.
* `one_arm_meanIgnorable_insufficient`: propensity tilting can differ from the target arm effect
  when only the opposite arm's outcome is mean ignorable.

## References

* P. Ding (2024), *A First Course in Causal Inference*, Chapman and Hall/CRC.
* F. Li, K. L. Morgan and A. M. Zaslavsky (2018), *Balancing Covariates via Propensity Score
  Weighting*, Journal of the American Statistical Association 113, 390 to 400.
* R. K. Crump, V. J. Hotz, G. W. Imbens and O. A. Mitnik (2009), *Dealing with Limited Overlap
  in Estimation of Average Treatment Effects*, Biometrika 96, 187 to 199.
-/

@[expose] public section

namespace CausalInference.PointTreatment.TwoCell

open MeasureTheory ProbabilityTheory MissingData Finset PosteriorLimit

local notation "μhalf" => twoCellLaw (1 / 2)
local notation "ehalf" => twoCellScore (1 / 2)

private theorem half_probability_in_arm (a : Bool) :
    (μhalf).real (Prod.snd ⁻¹' {a}) = if a then 3 / 8 else 5 / 8 := by
  rw [twoCell_measureReal (by norm_num) (by norm_num)]
  cases a <;> norm_num

private theorem half_arm_nonzero (a : Bool) : μhalf (Prod.snd ⁻¹' {a}) ≠ 0 := by
  apply (measureReal_ne_zero_iff (measure_ne_top _ _)).1
  rw [half_probability_in_arm]
  cases a <;> norm_num

private theorem half_propensity : IsPropensityScore μhalf Prod.snd Prod.fst ehalf :=
  twoCell_propensity (by norm_num) (by norm_num)

private theorem half_trimTilt (x : Bool) : trimTilt ehalf (3 / 10) x = if x then 1 else 0 := by
  cases x <;> norm_num [trimTilt, trimRegion, twoCellScore, Set.indicator_apply]

private theorem half_trimRegion : trimRegion ehalf (3 / 10) = {true} := by
  ext x
  cases x <;> norm_num [trimRegion, twoCellScore]

private theorem half_retained_mass :
    (μhalf).real (Prod.fst ⁻¹' trimRegion ehalf (3 / 10)) = 1 / 2 := by
  rw [half_trimRegion, twoCell_measureReal (by norm_num) (by norm_num)]
  norm_num

private theorem half_trim_nonzero : μhalf (Prod.fst ⁻¹' trimRegion ehalf (3 / 10)) ≠ 0 := by
  apply (measureReal_ne_zero_iff (measure_ne_top _ _)).1
  rw [half_retained_mass]
  norm_num

private theorem half_overlap_mass : (∫ z, overlapTilt ehalf z.1 ∂μhalf) = 7 / 32 := by
  rw [integral_twoCellLaw (by norm_num) (by norm_num)]
  norm_num [overlapTilt, twoCellScore]

/-- Exact evaluations of the average, treated, control, overlap and trimmed effects. -/
theorem half_weighted_effects :
    ate μhalf twoCellOutcome = 2 ∧ att μhalf Prod.snd twoCellOutcome = 7 / 3 ∧
    atc μhalf Prod.snd twoCellOutcome = 9 / 5 ∧
    overlapAte μhalf Prod.fst twoCellOutcome ehalf = 15 / 7 ∧
    trimmedAte μhalf Prod.fst twoCellOutcome ehalf (3 / 10) = 3 := by
  have hYi : ∀ a, Integrable (twoCellOutcome a) μhalf := fun _ => Integrable.of_finite
  have ht := tiltedAte_propensity measurable_fst measurable_snd half_propensity
    (twoCell_meanIgnorable _) hYi (half_arm_nonzero true)
  have hc := tiltedAte_one_sub_propensity measurable_fst measurable_snd half_propensity
    (twoCell_meanIgnorable _) hYi (half_arm_nonzero false)
  have ho := overlapAte_eq_weighted_contrast measurable_fst measurable_snd half_propensity
    (twoCell_meanIgnorable _) hYi (by rw [half_overlap_mass]; norm_num)
  have hr := trimmedAte_eq_ipw measurable_fst measurable_snd half_propensity
    (twoCell_meanIgnorable _) hYi (by norm_num : 0 < (3 / 10 : ℝ)) half_trim_nonzero
  rw [← ht, ← hc, ho, hr, half_overlap_mass, half_retained_mass]
  simp only [ate, tiltedAte, integral_twoCellLaw (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  norm_num [indivEffect, twoCellOutcome, twoCellRegression, twoCellScore,
    half_trimTilt, respInd_arm_apply, obsOutcome]

/-- The retained-region conditional effect also equals three. -/
example : (∫ z, indivEffect twoCellOutcome z ∂μhalf[|Prod.fst ⁻¹' trimRegion ehalf (3 / 10)]) =
    3 := by
  rw [← trimmedAte_eq_cond measurable_fst Measurable.of_discrete _
    Integrable.of_finite half_trim_nonzero]
  exact half_weighted_effects.2.2.2.2

/-- The overlap estimator has the same value in inverse probability form. -/
example :
    (∫ z, (respInd (arm Prod.snd true) z * (overlapTilt ehalf z.1 / ehalf z.1) *
      obsOutcome Prod.snd twoCellOutcome z -
        respInd (arm Prod.snd false) z * (overlapTilt ehalf z.1 / (1 - ehalf z.1)) *
          obsOutcome Prod.snd twoCellOutcome z) ∂μhalf) /
      (∫ z, overlapTilt ehalf z.1 ∂μhalf) = 15 / 7 := by
  rw [← overlapAte_eq_ipw measurable_fst measurable_snd half_propensity
    (twoCell_meanIgnorable _) (fun _ => Integrable.of_finite) (by rw [half_overlap_mass]; norm_num)]
  exact half_weighted_effects.2.2.2.1

/-- Weighting the conditional effects of one and three by the propensity gives seven thirds. -/
example : (∫ z, ehalf z.1 * cate μhalf Prod.fst twoCellOutcome z ∂μhalf) /
    (∫ z, ehalf z.1 ∂μhalf) = 7 / 3 := by
  have hp : 0 < ∫ z, ehalf z.1 ∂μhalf := by
    rw [integral_twoCellLaw (by norm_num) (by norm_num)]
    norm_num [twoCellScore]
  rw [← tiltedAte_eq_integral_cate measurable_fst Measurable.of_discrete
    (Y := twoCellOutcome) Integrable.of_finite Integrable.of_finite hp,
    tiltedAte_propensity measurable_fst measurable_snd half_propensity
      (twoCell_meanIgnorable _) (fun _ => Integrable.of_finite) (half_arm_nonzero true)]
  exact half_weighted_effects.2.1

/-- With the unit tilt the inverse probability contrast equals the average treatment effect. -/
example :
    (∫ z, (respInd (arm Prod.snd true) z * (1 / ehalf z.1) *
      obsOutcome Prod.snd twoCellOutcome z -
      respInd (arm Prod.snd false) z * (1 / (1 - ehalf z.1)) *
        obsOutcome Prod.snd twoCellOutcome z) ∂μhalf) / (∫ _ : Bool × Bool, (1 : ℝ) ∂μhalf) =
      2 := by
  have hp : IsProbabilityMeasure μhalf := twoCell_probability (by norm_num) (by norm_num)
  have hu : (μhalf).real Set.univ = 1 := by
    rw [measureReal_def, hp.measure_univ, ENNReal.toReal_one]
  have hden : (∫ _ : Bool × Bool, (1 : ℝ) ∂μhalf) = 1 := by
    rw [integral_const, smul_eq_mul, hu, mul_one]
  rw [← tiltedAte_eq_ipw measurable_fst measurable_snd half_propensity (twoCell_meanIgnorable _)
    (fun _ => Integrable.of_finite) (g := fun _ => 1) measurable_const Integrable.of_finite
    (by rw [hden]; exact zero_lt_one) (fun a => Filter.Eventually.of_forall fun z _ => ?_)
    (fun _ => Integrable.of_finite)]
  · rw [tiltedAte, hden, div_one]
    simp only [one_mul]
    exact half_weighted_effects.1
  · cases a <;> cases z.1 <;> norm_num [armProb, twoCellScore]

/-- Overlap and trimming retain the lower covariate cell when the upper cell is always
assigned to control. -/
theorem overlap_and_trim_at_zero_propensity :
    overlapAte (twoCellLaw 0) Prod.fst twoCellOutcome (twoCellScore 0) = 1 ∧
      trimmedAte (twoCellLaw 0) Prod.fst twoCellOutcome (twoCellScore 0) (1 / 5) = 1 := by
  have hps := twoCell_propensity (p := 0) (by norm_num) (by norm_num)
  have hYi : ∀ a, Integrable (twoCellOutcome a) (twoCellLaw 0) := fun _ => Integrable.of_finite
  have hpos : 0 < ∫ z, overlapTilt (twoCellScore 0) z.1 ∂twoCellLaw 0 := by
    rw [integral_twoCellLaw (by norm_num) (by norm_num)]
    norm_num [twoCellScore, overlapTilt]
  have hregion : trimRegion (twoCellScore 0) (1 / 5) = {false} := by
    ext x
    cases x <;> norm_num [trimRegion, twoCellScore]
  have hmass : (twoCellLaw 0).real (Prod.fst ⁻¹' trimRegion (twoCellScore 0) (1 / 5)) =
      1 / 2 := by
    rw [hregion, twoCell_measureReal (by norm_num) (by norm_num)]
    norm_num
  have hp := (measureReal_ne_zero_iff (measure_ne_top _ _)).1 (hmass.trans_ne (by norm_num))
  rw [overlapAte_eq_weighted_contrast measurable_fst measurable_snd hps (twoCell_meanIgnorable _)
      hYi hpos,
    trimmedAte_eq_ipw measurable_fst measurable_snd hps (twoCell_meanIgnorable _) hYi
      (by norm_num : 0 < (1 / 5 : ℝ)) hp, hmass]
  simp only [integral_twoCellLaw (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num [hregion, trimTilt, overlapTilt, twoCellScore, respInd_arm_apply, obsOutcome,
    twoCellOutcome, twoCellRegression]

/-- Three of the five observations have covariate one. -/
def fiveCov : Fin 5 → Bool := ![true, true, true, false, false]

/-- The treatment arm of each of the five observations. -/
def fiveArm : Fin 5 → Bool := ![true, true, false, true, false]

/-- A binary covariate with a unit intercept. -/
def fiveDesign (x : Bool) : Fin 2 → ℝ := ![1, if x then 1 else 0]

/-- The intercept and slope for the two fitted cell proportions. -/
noncomputable def fiveCoef : Fin 2 → ℝ := ![0, Real.log 2]

/-- The fitted treatment probability at each observation. -/
noncomputable def fiveScore (i : Fin 5) : ℝ :=
  Real.sigmoid (fiveDesign (fiveCov i) ⬝ᵥ fiveCoef)

private theorem fiveScore_eq (i : Fin 5) :
    fiveScore i = if fiveCov i then 2 / 3 else 1 / 2 := by
  have h : Real.sigmoid (Real.log 2) = 2 / 3 := by
    rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
    norm_num
  unfold fiveScore
  cases fiveCov i <;> norm_num [fiveDesign, fiveCoef, dotProduct, Fin.sum_univ_succ, h]

private theorem sum_five (f : Fin 5 → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Fin.sum_univ_succ, add_assoc]

private theorem five_score_zero :
    logisticScoreSum fiveDesign (fun i => (fiveCov i, if fiveArm i then 1 else 0)) fiveCoef =
      0 := by
  funext j
  rw [logisticScoreSum, Finset.sum_apply]
  change (∑ i, ((if (if fiveArm i then (1 : ℝ) else 0) = 1 then 1 else 0) -
    fiveScore i) * fiveDesign (fiveCov i) j) = 0
  rw [sum_five]
  fin_cases j <;> norm_num [fiveScore_eq, fiveCov, fiveArm, fiveDesign]

/-- Both weighted sums of the covariate are two thirds and both weight totals are seven sixths.
The logistic score equations therefore give both weighted means as four sevenths. -/
theorem five_overlap_balance :
    let wt := fun a i => overlapArmWeight (fiveArm i) (fiveScore i) a
    let x := fun i => fiveDesign (fiveCov i) 1
    (∑ i, wt true i) = 7 / 6 ∧ (∑ i, wt false i) = 7 / 6 ∧
    (∑ i, wt true i * x i) = 2 / 3 ∧ (∑ i, wt false i * x i) = 2 / 3 ∧
    (∑ i, wt true i * x i) / (∑ i, wt true i) = 4 / 7 ∧
    (∑ i, wt false i * x i) / (∑ i, wt false i) = 4 / 7 := by
  dsimp only
  have hb := overlapWeight_balance_of_logisticScore fiveDesign fiveCov fiveArm fiveCoef
    0 (fun _ => rfl) ⟨0, rfl⟩ five_score_zero 1
  change (∑ i, overlapArmWeight (fiveArm i) (fiveScore i) true * fiveDesign (fiveCov i) 1) /
    (∑ i, overlapArmWeight (fiveArm i) (fiveScore i) true) =
    (∑ i, overlapArmWeight (fiveArm i) (fiveScore i) false * fiveDesign (fiveCov i) 1) /
      (∑ i, overlapArmWeight (fiveArm i) (fiveScore i) false) at hb
  have h₁ : (∑ i, overlapArmWeight (fiveArm i) (fiveScore i) true) = 7 / 6 := by
    rw [sum_five]
    norm_num [overlapArmWeight, fiveScore_eq, fiveArm, fiveCov]
  have h₀ : (∑ i, overlapArmWeight (fiveArm i) (fiveScore i) false) = 7 / 6 := by
    rw [sum_five]
    norm_num [overlapArmWeight, fiveScore_eq, fiveArm, fiveCov]
  have hs₁ : (∑ i, overlapArmWeight (fiveArm i) (fiveScore i) true * fiveDesign (fiveCov i) 1) =
      2 / 3 := by
    rw [sum_five]
    norm_num [overlapArmWeight, fiveScore_eq, fiveArm, fiveCov, fiveDesign]
  have hs₀ : (∑ i, overlapArmWeight (fiveArm i) (fiveScore i) false * fiveDesign (fiveCov i) 1) =
      2 / 3 := by
    rw [sum_five]
    norm_num [overlapArmWeight, fiveScore_eq, fiveArm, fiveCov, fiveDesign]
  refine ⟨h₁, h₀, hs₁, hs₀, ?_, ?_⟩
  · rw [hs₁, h₁]; norm_num
  · rw [← hb, hs₁, h₁]; norm_num

/-- The potential outcome under one assignment equals one on the units receiving that
assignment and zero elsewhere. The opposite potential outcome is constant zero. -/
def confoundedArm (a b : Bool) (z : Bool × Bool) : ℝ := if b = a ∧ z.2 = a then 1 else 0

private theorem meanIgnorable_opposite (a : Bool) :
    MeanIgnorable μhalf Prod.snd Prod.fst (confoundedArm a) (!a) := by
  have he : confoundedArm a (!a) = 0 := by
    funext z
    cases a <;> simp [confoundedArm]
  simp [MeanIgnorable, he, condExp_zero]

/-- Strict overlap and mean ignorability for the opposite arm do not make a propensity tilt
equal to the target arm effect. -/
theorem one_arm_meanIgnorable_insufficient :
    IsPropensityScore μhalf Prod.snd Prod.fst ehalf ∧ Overlap ehalf ∧
    MeanIgnorable μhalf Prod.snd Prod.fst (confoundedArm true) false ∧
    MeanIgnorable μhalf Prod.snd Prod.fst (confoundedArm false) true ∧
    tiltedAte μhalf Prod.fst (confoundedArm true) ehalf = 5 / 12 ∧
    att μhalf Prod.snd (confoundedArm true) = 1 ∧
    tiltedAte μhalf Prod.fst (confoundedArm false) (fun x => 1 - ehalf x) = -(13 / 20) ∧
    atc μhalf Prod.snd (confoundedArm false) = -1 := by
  have hov : Overlap ehalf := by
    intro x
    cases x <;> norm_num [twoCellScore]
  refine ⟨half_propensity, hov, meanIgnorable_opposite true, meanIgnorable_opposite false,
    ?_, ?_, ?_, ?_⟩
  · simp only [tiltedAte, integral_twoCellLaw (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    norm_num [indivEffect, confoundedArm, twoCellScore]
  · rw [att_eq_setIntegral_div (half_arm_nonzero true), half_probability_in_arm,
      ← integral_indicator ((measurable_snd : Measurable (Prod.snd : Bool × Bool → Bool))
        (measurableSet_singleton true)),
      integral_twoCellLaw (by norm_num) (by norm_num)]
    norm_num [indivEffect, confoundedArm]
  · simp only [tiltedAte, integral_twoCellLaw (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    norm_num [indivEffect, confoundedArm, twoCellScore]
  · rw [atc_eq_setIntegral_div (half_arm_nonzero false), half_probability_in_arm,
      ← integral_indicator ((measurable_snd : Measurable (Prod.snd : Bool × Bool → Bool))
        (measurableSet_singleton false)),
      integral_twoCellLaw (by norm_num) (by norm_num)]
    norm_num [indivEffect, confoundedArm]

end CausalInference.PointTreatment.TwoCell
