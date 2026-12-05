/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Measures.OddsRatioLink
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Study membership propensities with common reference densities

## Main definitions

* `studyMembershipPropensity` gives the propensity under the sample size proportions.
* `offsetStudyPropensity` instead gives equal prior mass to the two studies.
* `studyMixtureDensity` is the mixture of the two covariate densities.

## Main results

* `study_membership_submeasure` identifies the study one joint submeasure.
* `sigmoid_offset_study_membership` gives the logit offset on the common positive support.
* `offset_study_propensity_eq_half_iff` characterizes the balanced score.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.PopulationAdjustment

open MeasureTheory

/-- The study one membership score given the two sample sizes and the two density values. -/
noncomputable def studyMembershipPropensity (n₁ n₀ f₁ f₀ : ℝ) : ℝ :=
  n₁ * f₁ / (n₁ * f₁ + n₀ * f₀)

/-- The propensity with equal prior mass on the two studies, using the density ratios even
at points where just one study has positive density. -/
noncomputable def offsetStudyPropensity (f₁ f₀ : ℝ) : ℝ := f₁ / (f₁ + f₀)

/-- The covariate density in a mixture with study one proportion `p`. -/
def studyMixtureDensity {X : Type*} (p : ℝ) (f₁ f₀ : X → ℝ) (x : X) : ℝ :=
  p * f₁ x + (1 - p) * f₀ x

/-- A second nonnegative density multiplies the first density against the common measure. -/
theorem with_density_real_product {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ x, 0 ≤ f x) :
    (ρ.withDensity fun x => ENNReal.ofReal (f x)).withDensity (fun x => ENNReal.ofReal (g x)) =
      ρ.withDensity (fun x => ENNReal.ofReal (f x * g x)) := by
  rw [← withDensity_mul ρ hf.ennreal_ofReal hg.ennreal_ofReal]
  congr 1
  funext x
  exact (ENNReal.ofReal_mul (hf₀ x)).symm

/-- The first study submeasure of the pool has density equal to the membership score times the
pooled density. Its prior mass is the first study proportion when the first law is normalized. -/
theorem study_membership_submeasure {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    {f₁ f₀ : X → ℝ} (hf₁ : Measurable f₁) (hf₀ : Measurable f₀)
    (h₁ : ∀ x, 0 ≤ f₁ x) (h₀ : ∀ x, 0 ≤ f₀ x) {n₁ n₀ : ℝ}
    (hn₁ : 0 < n₁) (hn₀ : 0 < n₀) :
    let p := n₁ / (n₁ + n₀)
    (ρ.withDensity fun x => ENNReal.ofReal (studyMixtureDensity p f₁ f₀ x)).withDensity
        (fun x => ENNReal.ofReal (studyMembershipPropensity n₁ n₀ (f₁ x) (f₀ x))) =
      ENNReal.ofReal p • (ρ.withDensity fun x => ENNReal.ofReal (f₁ x)) := by
  intro p
  have hN := add_pos hn₁ hn₀
  have hp : 0 ≤ p := div_nonneg hn₁.le hN.le
  have hq : 1 - p = n₀ / (n₁ + n₀) := by
    dsimp [p]
    field_simp
    ring
  have hg : Measurable (studyMixtureDensity p f₁ f₀) := by
    unfold studyMixtureDensity
    fun_prop
  have hg₀ (x : X) : 0 ≤ studyMixtureDensity p f₁ f₀ x := by
    unfold studyMixtureDensity
    rw [hq]
    exact add_nonneg (mul_nonneg hp (h₁ x)) (mul_nonneg (by positivity) (h₀ x))
  have he : Measurable (fun x => studyMembershipPropensity n₁ n₀ (f₁ x) (f₀ x)) := by
    unfold studyMembershipPropensity
    fun_prop
  rw [with_density_real_product ρ hg he hg₀, ← withDensity_smul _ hf₁.ennreal_ofReal]
  congr 1
  funext x
  change ENNReal.ofReal _ = ENNReal.ofReal p * ENNReal.ofReal (f₁ x)
  rw [← ENNReal.ofReal_mul hp]
  congr 1
  unfold studyMixtureDensity studyMembershipPropensity
  rw [hq]
  by_cases hd : n₁ * f₁ x + n₀ * f₀ x = 0
  · have hprod : n₁ * f₁ x = 0 := by nlinarith [mul_nonneg hn₀.le (h₀ x), h₁ x]
    simp [(mul_eq_zero.mp hprod).resolve_left hn₁.ne']
  · dsimp [p]
    field_simp

/-- At points with two positive densities the sample size offset cancels the prior odds. -/
theorem sigmoid_offset_study_membership {n₁ n₀ f₁ f₀ : ℝ}
    (hn₁ : 0 < n₁) (hn₀ : 0 < n₀) (hf₁ : 0 < f₁) (hf₀ : 0 < f₀) :
    Real.sigmoid (EffectMeasure.logit (studyMembershipPropensity n₁ n₀ f₁ f₀) -
        Real.log n₁ + Real.log n₀) = offsetStudyPropensity f₁ f₀ := by
  have h1 := mul_pos hn₁ hf₁
  have h0 := mul_pos hn₀ hf₀
  have hd := add_pos h1 h0
  have hodds : studyMembershipPropensity n₁ n₀ f₁ f₀ /
      (1 - studyMembershipPropensity n₁ n₀ f₁ f₀) = (n₁ * f₁) / (n₀ * f₀) := by
    unfold studyMembershipPropensity
    have hc : 1 - n₁ * f₁ / (n₁ * f₁ + n₀ * f₀) = n₀ * f₀ / (n₁ * f₁ + n₀ * f₀) := by
      field_simp
      ring
    rw [hc]
    field_simp
  have hlog : EffectMeasure.logit (studyMembershipPropensity n₁ n₀ f₁ f₀) -
      Real.log n₁ + Real.log n₀ = Real.log (f₁ / f₀) := by
    rw [EffectMeasure.logit_eq_log_div, hodds, Real.log_div h1.ne' h0.ne',
      Real.log_mul hn₁.ne' hf₁.ne', Real.log_mul hn₀.ne' hf₀.ne',
      Real.log_div hf₁.ne' hf₀.ne']
    ring
  rw [hlog, Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos hf₁ hf₀),
    offsetStudyPropensity]
  field_simp

/-- On positive pooled support the offset score is one half exactly where the densities agree. -/
theorem offset_study_propensity_eq_half_iff {f₁ f₀ : ℝ} (hs : 0 < f₁ + f₀) :
    offsetStudyPropensity f₁ f₀ = 1 / 2 ↔ f₁ = f₀ := by
  rw [offsetStudyPropensity, div_eq_iff hs.ne']
  constructor <;> intro h <;> linarith

/-- Where only one study has positive density the offset score is at the corresponding boundary. -/
theorem offset_study_propensity_boundary {f : ℝ} (hf : 0 < f) :
    offsetStudyPropensity f 0 = 1 ∧ offsetStudyPropensity 0 f = 0 := by
  simp [offsetStudyPropensity, hf.ne']

/-- Finite real logits do not give the boundary offset when the study one density is zero. -/
theorem sigmoid_offset_study_membership_boundary_counterexample :
    Real.sigmoid (EffectMeasure.logit (studyMembershipPropensity 1 1 0 1) -
        Real.log 1 + Real.log 1) = 1 / 2 ∧ offsetStudyPropensity 0 1 = 0 := by
  norm_num [studyMembershipPropensity, EffectMeasure.logit_eq_log_div, offsetStudyPropensity,
    div_eq_mul_inv]

end CausalInference.PopulationAdjustment

