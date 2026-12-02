/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.UnanchoredSurvivalSmoothDerivative

/-!
# Instances of the smoothness of the target functionals

**Time scale: continuous.** The smoothness theorems `contDiff_marginalHazard`,
`contDiff_marginalHazardRatio` and `contDiff_targetMedian` hold on a concrete model with every
hypothesis discharged: the unit baseline hazard `h₀ = 1` (so `H₀(t) = t`), one covariate with the
law of mass `1/2` at `0` and at `1`, and the proportional hazards curves
`exp(-e^{c + x b} t)`.

Under a law with two atoms every function is integrable, so local derivative envelopes exist as
soon as the derivative is continuous in the parameter at each atom
(`hasDerivEnvelope_twoAtomLaw`, `hasDerivEnvelope_twoAtomLaw_of_contDiff`); for the arm of
`ξ = (c, b)` the envelopes are also those of `hasDerivEnvelope_phCondDensity` and
`hasDerivEnvelope_phSurvival`, valid for every target law with integrable coordinates.

* **The marginal hazard** (`contDiff_marginalHazard_instance`). At `t > 0` it is the population
  hazard and equals
  `(e^c e^{-e^c t} + e^{c+b} e^{-e^{c+b} t}) / (e^{-e^c t} + e^{-e^{c+b} t})`
  (`popHazard_twoAtom_eq`); at `ξ = (0, log 2)` and `t = log 2` its value is `4/3`
  (`popHazard_twoAtom_value`).
* **The marginal hazard ratio** (`contDiff_marginalHazardRatio_instance`) of an arm with
  intercept `c` against an arm with intercept `0`, both with slope `b`, with a closed form
  (`marginalHazardRatio_twoAtom_eq`). At `c = b = log 2` and `t = log 2` the marginal hazards
  are `12/5` and `4/3` and the marginal ratio is `9/5`, while the conditional ratio is `2` at
  every covariate value (`marginalHazardRatio_twoAtom_value`).
* **The median** (`contDiff_targetMedian_instance`). With the slope fixed at `log 2` and the
  intercept `ξ`, the target survival is `(u + u²)/2` with `u = e^{-e^ξ t}`; the equation
  `u + u² = 1` has the unique positive root `(√5 - 1)/2` (`add_sq_eq_one_iff`), so the target
  survival equals `1/2` exactly at `t = e^{-ξ} log((1 + √5)/2)` (`targetMedian_twoAtom_iff`).
  Injectivity in time, the nonzero time derivative and the median equation are discharged, and
  the median is continuously differentiable in `ξ`.

## Main results

* `hasDerivEnvelope_twoAtomLaw`, `hasDerivEnvelope_twoAtomLaw_of_contDiff`.
* `contDiff_marginalHazard_instance`, `popHazard_twoAtom_eq`, `popHazard_twoAtom_value`.
* `contDiff_marginalHazardRatio_instance`, `marginalHazardRatio_twoAtom_eq`,
  `marginalHazardRatio_twoAtom_value`.
* `targetSurvival_median_twoAtom_eq`, `add_sq_eq_one_iff`, `targetMedian_twoAtom_iff`,
  `contDiff_targetMedian_instance`.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaRegression

open MeasureTheory Filter Topology Set
open Survival.ContinuousTime

/-! ### Envelopes under a law with two atoms -/

section TwoAtom

variable {p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₁ x₂ : Fin p → ℝ}
  {w : ℝ}

/-- **Envelopes under a law with two atoms.** If `G(ξ; x)` has derivative `G'(ξ; x)` in `ξ`,
continuous in `ξ` at each covariate value, then `G` has local derivative envelopes under the law
with atoms `x₁` and `x₂`: near `ξ₀` the bound `‖G'(ξ₀; x)‖ + 1` holds at both atoms. -/
theorem hasDerivEnvelope_twoAtomLaw {G : E → (Fin p → ℝ) → ℝ}
    {G' : E → (Fin p → ℝ) → E →L[ℝ] ℝ} (hd : ∀ x ξ, HasFDerivAt (fun ξ => G ξ x) (G' ξ x) ξ)
    (hc : ∀ x, Continuous fun ξ => G' ξ x) : HasDerivEnvelope (twoAtomLaw x₁ x₂ w) G G' := by
  refine ⟨fun ξ => integrable_twoAtomLaw _, fun ξ => ?_, hd, hc, fun ξ₀ => ?_⟩
  · unfold twoAtomLaw
    exact (aestronglyMeasurable_dirac.smul_measure _).add_measure
      (aestronglyMeasurable_dirac.smul_measure _)
  · have h1 : ∀ᶠ ξ in 𝓝 ξ₀, ‖G' ξ x₁‖ < ‖G' ξ₀ x₁‖ + 1 :=
      (hc x₁).norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    have h2 : ∀ᶠ ξ in 𝓝 ξ₀, ‖G' ξ x₂‖ < ‖G' ξ₀ x₂‖ + 1 :=
      (hc x₂).norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    refine ⟨{ξ | ‖G' ξ x₁‖ < ‖G' ξ₀ x₁‖ + 1 ∧ ‖G' ξ x₂‖ < ‖G' ξ₀ x₂‖ + 1}, h1.and h2,
      fun x => ‖G' ξ₀ x‖ + 1, integrable_twoAtomLaw _, ?_⟩
    have hmem : ∀ᵐ x ∂twoAtomLaw x₁ x₂ w, x ∈ ({x₁, x₂} : Set (Fin p → ℝ)) :=
      ae_twoAtomLaw (by simp) (by simp)
    filter_upwards [hmem] with x hx ξ hξ
    rcases hx with rfl | hx
    · exact hξ.1.le
    · rw [mem_singleton_iff] at hx
      subst hx
      exact hξ.2.le

/-- **Envelopes under a law with two atoms, from smoothness**: an integrand continuously
differentiable in `ξ` at each covariate value has local envelopes of its derivative
`fderiv ℝ (fun ξ => G(ξ; x)) ξ`. -/
theorem hasDerivEnvelope_twoAtomLaw_of_contDiff {G : E → (Fin p → ℝ) → ℝ}
    (hG : ∀ x, ContDiff ℝ 1 fun ξ => G ξ x) :
    HasDerivEnvelope (twoAtomLaw x₁ x₂ w) G fun ξ x => fderiv ℝ (fun ξ => G ξ x) ξ :=
  hasDerivEnvelope_twoAtomLaw (fun x ξ => ((hG x).differentiable one_ne_zero ξ).hasFDerivAt)
    fun x => (hG x).continuous_fderiv one_ne_zero

end TwoAtom

/-! ### The marginal hazard -/

section Hazard

theorem isProbabilityMeasure_twoAtomLaw_half :
    IsProbabilityMeasure (twoAtomLaw ![(0 : ℝ)] ![1] (1 / 2)) :=
  isProbabilityMeasure_twoAtomLaw (by norm_num) (by norm_num)

theorem integrable_coord_twoAtomLaw_half (j : Fin 1) :
    Integrable (fun x : Fin 1 → ℝ => x j) (twoAtomLaw ![(0 : ℝ)] ![1] (1 / 2)) :=
  integrable_twoAtomLaw _

/-- On the model, the population hazard at `t > 0` is the marginal hazard `∫ N / ∫ D`. -/
theorem popHazard_twoAtom_eq_div (ξ : ℝ × (Fin 1 → ℝ)) {t : ℝ} (ht : 0 < t) :
    popHazard (twoAtomLaw ![0] ![1] (1 / 2))
        (phSurvival (cumHazard fun _ => 1) (linearRelativeHazard ξ.1 ξ.2)) t =
      (∫ x, phCondDensity (fun _ => 1) ξ t x ∂twoAtomLaw ![0] ![1] (1 / 2)) /
        ∫ x, phSurvival (cumHazard fun _ => 1) (linearRelativeHazard ξ.1 ξ.2) x t
          ∂twoAtomLaw ![0] ![1] (1 / 2) := by
  have := isProbabilityMeasure_twoAtomLaw_half
  exact popHazard_phSurvival_cumHazard (continuous_linearRelativeHazard ξ.1 ξ.2).measurable
    (ae_of_all _ fun x => (linearRelativeHazard_pos ξ.1 ξ.2 x).le) measurable_const
    (fun _ _ => zero_le_one) (fun _ _ => intervalIntegrable_const) ht le_rfl continuousOn_const
    (by simpa [cumHazard] using ht)

/-- **Instance of `contDiff_marginalHazard`.** On the unit baseline with the covariate law of
mass `1/2` at `0` and at `1`, at every `t > 0` the numerator `N = phCondDensity` and the
denominator `D = exp(-e^η t)` have local derivative envelopes (`hasDerivEnvelope_phCondDensity`,
`hasDerivEnvelope_phSurvival`) and `∫ D > 0`, so the marginal hazard `∫ N / ∫ D`, which is the
population hazard, is continuously differentiable in `ξ = (c, b)`. -/
theorem contDiff_marginalHazard_instance {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 1 (fun ξ : ℝ × (Fin 1 → ℝ) =>
      (∫ x, phCondDensity (fun _ => 1) ξ t x ∂twoAtomLaw ![0] ![1] (1 / 2)) /
        ∫ x, phSurvival (cumHazard fun _ => 1) (linearRelativeHazard ξ.1 ξ.2) x t
          ∂twoAtomLaw ![0] ![1] (1 / 2)) ∧
      ContDiff ℝ 1 (fun ξ : ℝ × (Fin 1 → ℝ) => popHazard (twoAtomLaw ![0] ![1] (1 / 2))
        (phSurvival (cumHazard fun _ => 1) (linearRelativeHazard ξ.1 ξ.2)) t) := by
  have := isProbabilityMeasure_twoAtomLaw_half
  have hH : 0 < cumHazard (fun _ => (1 : ℝ)) t := by simpa [cumHazard] using ht
  have hC := contDiff_marginalHazard
    (hasDerivEnvelope_phCondDensity (twoAtomLaw ![0] ![1] (1 / 2)) hH
      integrable_coord_twoAtomLaw_half)
    (hasDerivEnvelope_phSurvival (twoAtomLaw ![0] ![1] (1 / 2)) hH.le
      integrable_coord_twoAtomLaw_half)
    fun ξ => integral_exp_pos (integrable_twoAtomLaw _)
  refine ⟨hC, ?_⟩
  convert hC using 1
  funext ξ
  exact popHazard_twoAtom_eq_div ξ ht

/-- **The closed form of the marginal hazard.** On the model, at `ξ = (c, b)` and `t > 0`,
the population hazard is
`(e^c e^{-e^c t} + e^{c+b} e^{-e^{c+b} t}) / (e^{-e^c t} + e^{-e^{c+b} t})`. -/
theorem popHazard_twoAtom_eq (ξ : ℝ × (Fin 1 → ℝ)) {t : ℝ} (ht : 0 < t) :
    popHazard (twoAtomLaw ![0] ![1] (1 / 2))
        (phSurvival (cumHazard fun _ => 1) (linearRelativeHazard ξ.1 ξ.2)) t =
      (Real.exp ξ.1 * Real.exp (-(Real.exp ξ.1 * t)) +
          Real.exp (ξ.1 + ξ.2 0) * Real.exp (-(Real.exp (ξ.1 + ξ.2 0) * t))) /
        (Real.exp (-(Real.exp ξ.1 * t)) + Real.exp (-(Real.exp (ξ.1 + ξ.2 0) * t))) := by
  rw [popHazard_twoAtom_eq_div ξ ht, integral_twoAtomLaw (by norm_num) (by norm_num),
    integral_twoAtomLaw (by norm_num) (by norm_num)]
  simp only [phCondDensity, phSurvival_cumHazard_one, linearRelativeHazard, dotProduct,
    Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Matrix.cons_val_fin_one,
    Finset.sum_singleton, zero_mul, add_zero, one_mul, mul_one]
  have hD : 0 < Real.exp (-(Real.exp ξ.1 * t)) + Real.exp (-(Real.exp (ξ.1 + ξ.2 0) * t)) := by
    positivity
  field_simp
  ring

/-- **A numeric value of the marginal hazard**: at `ξ = (0, log 2)` (relative hazards `1` and
`2`) and `t = log 2` the population hazard is `4/3`. -/
theorem popHazard_twoAtom_value :
    popHazard (twoAtomLaw ![0] ![1] (1 / 2))
        (phSurvival (cumHazard fun _ => 1) (linearRelativeHazard 0 ![Real.log 2]))
        (Real.log 2) = 4 / 3 := by
  have e1 : Real.exp (Real.log 2) = 2 := Real.exp_log two_pos
  have e2 : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, e1, one_div]
  have e3 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
    rw [show 2 * Real.log 2 = Real.log 2 + Real.log 2 by ring, neg_add, Real.exp_add, e2]
    norm_num
  rw [popHazard_twoAtom_eq ((0 : ℝ), ![Real.log 2]) (Real.log_pos one_lt_two)]
  simp only [Matrix.cons_val_fin_one, zero_add, Real.exp_zero, one_mul, e1, e2, e3]
  norm_num

end Hazard

/-! ### The marginal hazard ratio -/

section HazardRatio

/-- A positive function has a positive integral under the law of mass `1/2` at `0` and at
`1`. -/
theorem integral_twoAtomLaw_half_pos {g : (Fin 1 → ℝ) → ℝ} (hg : ∀ x, 0 < g x) :
    0 < ∫ x, g x ∂twoAtomLaw ![(0 : ℝ)] ![1] (1 / 2) := by
  rw [integral_twoAtomLaw (by norm_num) (by norm_num)]
  have h0 := hg ![0]
  have h1 := hg ![1]
  linarith

/-- **Instance of `contDiff_marginalHazardRatio`.** On the unit baseline with the covariate law
of mass `1/2` at `0` and at `1`, take at `t > 0` an arm with intercept `c` and an arm with
intercept `0`, both with slope `b`, `ξ = (c, b)`; the conditional hazard ratio is `e^c` at every
covariate value (`marginalHazardRatio_twoAtom_eq`). Every hypothesis holds (the envelopes of the
first arm by `hasDerivEnvelope_phCondDensity` and `hasDerivEnvelope_phSurvival`, those of the
second by `hasDerivEnvelope_twoAtomLaw_of_contDiff`, and positive numerators and denominators), so
the marginal hazard ratio and its logarithm are continuously differentiable in `ξ`. -/
theorem contDiff_marginalHazardRatio_instance {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 1 (fun ξ : ℝ × (Fin 1 → ℝ) =>
        ((∫ x, phCondDensity (fun _ => 1) ξ t x ∂twoAtomLaw ![0] ![1] (1 / 2)) /
          ∫ x, phSurvival (cumHazard fun _ => 1) (linearRelativeHazard ξ.1 ξ.2) x t
            ∂twoAtomLaw ![0] ![1] (1 / 2)) /
        ((∫ x, phCondDensity (fun _ => 1) ((0 : ℝ), ξ.2) t x ∂twoAtomLaw ![0] ![1] (1 / 2)) /
          ∫ x, phSurvival (cumHazard fun _ => 1) (linearRelativeHazard 0 ξ.2) x t
            ∂twoAtomLaw ![0] ![1] (1 / 2))) ∧
      ContDiff ℝ 1 (fun ξ : ℝ × (Fin 1 → ℝ) => Real.log
        (((∫ x, phCondDensity (fun _ => 1) ξ t x ∂twoAtomLaw ![0] ![1] (1 / 2)) /
          ∫ x, phSurvival (cumHazard fun _ => 1) (linearRelativeHazard ξ.1 ξ.2) x t
            ∂twoAtomLaw ![0] ![1] (1 / 2)) /
        ((∫ x, phCondDensity (fun _ => 1) ((0 : ℝ), ξ.2) t x ∂twoAtomLaw ![0] ![1] (1 / 2)) /
          ∫ x, phSurvival (cumHazard fun _ => 1) (linearRelativeHazard 0 ξ.2) x t
            ∂twoAtomLaw ![0] ![1] (1 / 2)))) := by
  have := isProbabilityMeasure_twoAtomLaw_half
  have hH : 0 < cumHazard (fun _ => (1 : ℝ)) t := by simpa [cumHazard] using ht
  have hN : ∀ (ξ : ℝ × (Fin 1 → ℝ)) x, 0 < phCondDensity (fun _ => 1) ξ t x := fun ξ x => by
    rw [phCondDensity_eq]
    positivity
  have hNB : HasDerivEnvelope (twoAtomLaw ![0] ![1] (1 / 2))
      (fun (ξ : ℝ × (Fin 1 → ℝ)) x => phCondDensity (fun _ => 1) ((0 : ℝ), ξ.2) t x)
      (fun ξ x => fderiv ℝ (fun ξ : ℝ × (Fin 1 → ℝ) =>
        phCondDensity (fun _ => 1) ((0 : ℝ), ξ.2) t x) ξ) :=
    hasDerivEnvelope_twoAtomLaw_of_contDiff fun x => by
      simp only [phCondDensity_eq, dotProduct]
      fun_prop
  have hDB : HasDerivEnvelope (twoAtomLaw ![0] ![1] (1 / 2))
      (fun (ξ : ℝ × (Fin 1 → ℝ)) x =>
        phSurvival (cumHazard fun _ => 1) (linearRelativeHazard 0 ξ.2) x t)
      (fun ξ x => fderiv ℝ (fun ξ : ℝ × (Fin 1 → ℝ) =>
        phSurvival (cumHazard fun _ => 1) (linearRelativeHazard 0 ξ.2) x t) ξ) :=
    hasDerivEnvelope_twoAtomLaw_of_contDiff fun x => by
      simp only [phSurvival, linearRelativeHazard, dotProduct]
      fun_prop
  exact contDiff_marginalHazardRatio
    (hasDerivEnvelope_phCondDensity (twoAtomLaw ![0] ![1] (1 / 2)) hH
      integrable_coord_twoAtomLaw_half)
    (hasDerivEnvelope_phSurvival (twoAtomLaw ![0] ![1] (1 / 2)) hH.le
      integrable_coord_twoAtomLaw_half)
    hNB hDB (fun ξ => integral_twoAtomLaw_half_pos (hN ξ))
    (fun ξ => integral_twoAtomLaw_half_pos fun x => Real.exp_pos _)
    (fun ξ => integral_twoAtomLaw_half_pos (hN _))
    (fun ξ => integral_twoAtomLaw_half_pos fun x => Real.exp_pos _)

/-- **The closed form of the marginal hazard ratio.** For the two arms of
`contDiff_marginalHazardRatio_instance` at `ξ = (c, b)` and `t > 0`, the conditional hazard
ratio is `e^c` at every covariate value, and the marginal hazard ratio is the quotient of the
closed forms of `popHazard_twoAtom_eq` at `(c, b)` and at `(0, b)`. -/
theorem marginalHazardRatio_twoAtom_eq (ξ : ℝ × (Fin 1 → ℝ)) {t : ℝ} (ht : 0 < t) :
    (∀ x : Fin 1 → ℝ, linearRelativeHazard ξ.1 ξ.2 x / linearRelativeHazard 0 ξ.2 x =
      Real.exp ξ.1) ∧
      ((∫ x, phCondDensity (fun _ => 1) ξ t x ∂twoAtomLaw ![0] ![1] (1 / 2)) /
          ∫ x, phSurvival (cumHazard fun _ => 1) (linearRelativeHazard ξ.1 ξ.2) x t
            ∂twoAtomLaw ![0] ![1] (1 / 2)) /
        ((∫ x, phCondDensity (fun _ => 1) ((0 : ℝ), ξ.2) t x ∂twoAtomLaw ![0] ![1] (1 / 2)) /
          ∫ x, phSurvival (cumHazard fun _ => 1) (linearRelativeHazard 0 ξ.2) x t
            ∂twoAtomLaw ![0] ![1] (1 / 2)) =
      ((Real.exp ξ.1 * Real.exp (-(Real.exp ξ.1 * t)) +
          Real.exp (ξ.1 + ξ.2 0) * Real.exp (-(Real.exp (ξ.1 + ξ.2 0) * t))) /
        (Real.exp (-(Real.exp ξ.1 * t)) + Real.exp (-(Real.exp (ξ.1 + ξ.2 0) * t)))) /
      ((Real.exp (-t) + Real.exp (ξ.2 0) * Real.exp (-(Real.exp (ξ.2 0) * t))) /
        (Real.exp (-t) + Real.exp (-(Real.exp (ξ.2 0) * t)))) := by
  refine ⟨fun x => ?_, ?_⟩
  · rw [linearRelativeHazard, linearRelativeHazard, ← Real.exp_sub]
    congr 1
    ring
  · rw [← popHazard_twoAtom_eq_div _ ht, ← popHazard_twoAtom_eq_div ((0 : ℝ), ξ.2) ht,
      popHazard_twoAtom_eq _ ht, popHazard_twoAtom_eq _ ht]
    simp only [Real.exp_zero, zero_add, one_mul]

/-- **Numeric values of the marginal hazard ratio.** At `c = b = log 2` and `t = log 2`, the
conditional hazard ratio of the two arms of `contDiff_marginalHazardRatio_instance` is `2` at
every covariate value, the marginal hazard of the first arm is `12/5` (that of the second is
`4/3`, `popHazard_twoAtom_value`), and the marginal hazard ratio is `9/5`. -/
theorem marginalHazardRatio_twoAtom_value :
    (∀ x : Fin 1 → ℝ,
      linearRelativeHazard (Real.log 2) ![Real.log 2] x / linearRelativeHazard 0 ![Real.log 2] x =
        2) ∧
      popHazard (twoAtomLaw ![0] ![1] (1 / 2))
          (phSurvival (cumHazard fun _ => 1) (linearRelativeHazard (Real.log 2) ![Real.log 2]))
          (Real.log 2) = 12 / 5 ∧
      ((∫ x, phCondDensity (fun _ => 1) (Real.log 2, ![Real.log 2]) (Real.log 2) x
            ∂twoAtomLaw ![0] ![1] (1 / 2)) /
          ∫ x, phSurvival (cumHazard fun _ => 1) (linearRelativeHazard (Real.log 2)
            ![Real.log 2]) x (Real.log 2) ∂twoAtomLaw ![0] ![1] (1 / 2)) /
        ((∫ x, phCondDensity (fun _ => 1) ((0 : ℝ), ![Real.log 2]) (Real.log 2) x
            ∂twoAtomLaw ![0] ![1] (1 / 2)) /
          ∫ x, phSurvival (cumHazard fun _ => 1) (linearRelativeHazard 0 ![Real.log 2]) x
            (Real.log 2) ∂twoAtomLaw ![0] ![1] (1 / 2)) = 9 / 5 := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have e1 : Real.exp (Real.log 2) = 2 := Real.exp_log two_pos
  have e4 : Real.exp (Real.log 2 + Real.log 2) = 4 := by rw [Real.exp_add, e1]; norm_num
  have e2 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
    rw [show -(2 * Real.log 2) = -(Real.log 2 + Real.log 2) by ring, Real.exp_neg, e4]
    norm_num
  have e5 : Real.exp (-(4 * Real.log 2)) = 1 / 16 := by
    rw [show -(4 * Real.log 2) = -(Real.log 2 + Real.log 2) + -(Real.log 2 + Real.log 2) by ring,
      Real.exp_add, Real.exp_neg, e4]
    norm_num
  have hA : popHazard (twoAtomLaw ![0] ![1] (1 / 2))
      (phSurvival (cumHazard fun _ => 1) (linearRelativeHazard (Real.log 2) ![Real.log 2]))
      (Real.log 2) = 12 / 5 := by
    rw [popHazard_twoAtom_eq (Real.log 2, ![Real.log 2]) hL]
    simp only [Matrix.cons_val_fin_one, e1, e4, e2, e5]
    norm_num
  refine ⟨fun x => ?_, hA, ?_⟩
  · rw [linearRelativeHazard, linearRelativeHazard, ← Real.exp_sub]
    simp [e1]
  · rw [← popHazard_twoAtom_eq_div _ hL, ← popHazard_twoAtom_eq_div _ hL, hA,
      popHazard_twoAtom_value]
    norm_num

end HazardRatio

/-! ### The median -/

section Median

/-- **The target survival of the median model.** With the unit baseline, intercept `ξ`, slope
`log 2` and the covariate law of mass `1/2` at `0` and at `1`, the target survival is
`(e^{-e^ξ t} + e^{-2 e^ξ t}) / 2` at every time `t`. -/
theorem targetSurvival_median_twoAtom_eq (ξ t : ℝ) :
    ∫ x, phSurvival (cumHazard fun _ => 1) (linearRelativeHazard ξ ![Real.log 2]) x t
        ∂twoAtomLaw ![0] ![1] (1 / 2) =
      (Real.exp (-(Real.exp ξ * t)) + Real.exp (-(2 * (Real.exp ξ * t)))) / 2 := by
  rw [integral_twoAtomLaw (by norm_num) (by norm_num)]
  simp only [phSurvival_cumHazard_one, linearRelativeHazard, dotProduct, Finset.univ_unique,
    Fin.default_eq_zero, Fin.isValue, Matrix.cons_val_fin_one, Finset.sum_singleton, zero_mul,
    add_zero, one_mul, Real.exp_add, Real.exp_log two_pos]
  ring_nf

/-- **The quadratic of the median**: a positive `u` solves `u + u² = 1` exactly when
`u = (√5 - 1)/2`. -/
theorem add_sq_eq_one_iff {u : ℝ} (hu : 0 < u) : u + u ^ 2 = 1 ↔ u = (√5 - 1) / 2 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √5 := by positivity
  constructor
  · intro h
    have hf : (u - (√5 - 1) / 2) * (u + (√5 + 1) / 2) = 0 := by
      linear_combination h - (1 / 4) * h5
    have hpos : u + (√5 + 1) / 2 ≠ 0 := by positivity
    linarith [(mul_eq_zero.1 hf).resolve_right hpos]
  · rintro rfl
    linear_combination (1 / 4) * h5

/-- **The closed form of the median.** On the median model the target survival equals `1/2`
exactly at `t = e^{-ξ} log((1 + √5)/2)`: with `u = e^{-e^ξ t}` the equation is `u + u² = 1`,
whose positive root is `(√5 - 1)/2 = ((1 + √5)/2)⁻¹`. -/
theorem targetMedian_twoAtom_iff (ξ t : ℝ) :
    ∫ x, phSurvival (cumHazard fun _ => 1) (linearRelativeHazard ξ ![Real.log 2]) x t
        ∂twoAtomLaw ![0] ![1] (1 / 2) = 1 / 2 ↔
      t = Real.exp (-ξ) * Real.log ((1 + √5) / 2) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ : 0 < (1 + √5) / 2 := by positivity
  have hinv : Real.exp (-Real.log ((1 + √5) / 2)) = (√5 - 1) / 2 := by
    rw [Real.exp_neg, Real.exp_log hφ]
    have : (1 + √5) ≠ 0 := by positivity
    field_simp
    linear_combination -h5
  have hu2 : Real.exp (-(2 * (Real.exp ξ * t))) = Real.exp (-(Real.exp ξ * t)) ^ 2 := by
    rw [show -(2 * (Real.exp ξ * t)) = -(Real.exp ξ * t) + -(Real.exp ξ * t) by ring,
      Real.exp_add]
    ring
  have he := (Real.exp_pos ξ).ne'
  rw [targetSurvival_median_twoAtom_eq, hu2]
  calc (Real.exp (-(Real.exp ξ * t)) + Real.exp (-(Real.exp ξ * t)) ^ 2) / 2 = 1 / 2 ↔
        Real.exp (-(Real.exp ξ * t)) + Real.exp (-(Real.exp ξ * t)) ^ 2 = 1 := by
        constructor <;> intro h <;> linarith
    _ ↔ Real.exp (-(Real.exp ξ * t)) = (√5 - 1) / 2 := add_sq_eq_one_iff (Real.exp_pos _)
    _ ↔ -(Real.exp ξ * t) = -Real.log ((1 + √5) / 2) := by
        rw [← hinv]
        exact Real.exp_injective.eq_iff
    _ ↔ t = Real.exp (-ξ) * Real.log ((1 + √5) / 2) := by
        rw [Real.exp_neg, neg_inj]
        constructor <;> intro h
        · rw [← h]
          field_simp
        · rw [h]
          field_simp

/-- **Instance of `contDiff_targetMedian`.** On the median model (unit baseline, intercept `ξ`,
slope `log 2`, covariate law of mass `1/2` at `0` and at `1`) every hypothesis of
`contDiff_targetMedian` holds for the median `m(ξ) = e^{-ξ} log((1 + √5)/2)`: the integrand
has local derivative envelopes in `(ξ, t)`, `M(ξ, m(ξ)) = 1/2`, every `t ↦ M(ξ, t)` is
injective on `ℝ`, and the time derivative at the median is nonzero. So the median is
continuously differentiable in `ξ`. -/
theorem contDiff_targetMedian_instance :
    HasDerivEnvelope (twoAtomLaw ![0] ![1] (1 / 2))
        (fun (q : ℝ × ℝ) x =>
          phSurvival (cumHazard fun _ => 1) (linearRelativeHazard q.1 ![Real.log 2]) x q.2)
        (fun q x => fderiv ℝ (fun q : ℝ × ℝ =>
          phSurvival (cumHazard fun _ => 1) (linearRelativeHazard q.1 ![Real.log 2]) x q.2) q) ∧
      (∀ ξ : ℝ, ∫ x, phSurvival (cumHazard fun _ => 1) (linearRelativeHazard ξ ![Real.log 2]) x
        (Real.exp (-ξ) * Real.log ((1 + √5) / 2)) ∂twoAtomLaw ![0] ![1] (1 / 2) = 1 / 2) ∧
      (∀ ξ : ℝ, Function.Injective fun t => ∫ x, phSurvival (cumHazard fun _ => 1)
        (linearRelativeHazard ξ ![Real.log 2]) x t ∂twoAtomLaw ![0] ![1] (1 / 2)) ∧
      (∀ ξ : ℝ, ∃ d ≠ 0, HasDerivAt (fun t => ∫ x, phSurvival (cumHazard fun _ => 1)
        (linearRelativeHazard ξ ![Real.log 2]) x t ∂twoAtomLaw ![0] ![1] (1 / 2)) d
          (Real.exp (-ξ) * Real.log ((1 + √5) / 2))) ∧
      ContDiff ℝ 1 fun ξ : ℝ => Real.exp (-ξ) * Real.log ((1 + √5) / 2) := by
  have hS : HasDerivEnvelope (twoAtomLaw ![0] ![1] (1 / 2))
      (fun (q : ℝ × ℝ) x =>
        phSurvival (cumHazard fun _ => 1) (linearRelativeHazard q.1 ![Real.log 2]) x q.2)
      (fun q x => fderiv ℝ (fun q : ℝ × ℝ =>
        phSurvival (cumHazard fun _ => 1) (linearRelativeHazard q.1 ![Real.log 2]) x q.2) q) :=
    hasDerivEnvelope_twoAtomLaw_of_contDiff fun x => by
      simp only [phSurvival_cumHazard_one, linearRelativeHazard, dotProduct]
      fun_prop
  have hmed : ∀ ξ : ℝ, ∫ x, phSurvival (cumHazard fun _ => 1)
      (linearRelativeHazard ξ ![Real.log 2]) x (Real.exp (-ξ) * Real.log ((1 + √5) / 2))
        ∂twoAtomLaw ![0] ![1] (1 / 2) = 1 / 2 := fun ξ => (targetMedian_twoAtom_iff ξ _).2 rfl
  have hinj : ∀ ξ : ℝ, Function.Injective fun t => ∫ x, phSurvival (cumHazard fun _ => 1)
      (linearRelativeHazard ξ ![Real.log 2]) x t ∂twoAtomLaw ![0] ![1] (1 / 2) :=
    fun ξ a b h => by
      simp only [targetSurvival_median_twoAtom_eq] at h
      exact mul_left_cancel₀ (Real.exp_pos ξ).ne' (strictAnti_exp_neg_add_exp_neg_two.injective h)
  have hdens : ∀ ξ : ℝ, ∃ d ≠ 0, HasDerivAt (fun t => ∫ x, phSurvival (cumHazard fun _ => 1)
      (linearRelativeHazard ξ ![Real.log 2]) x t ∂twoAtomLaw ![0] ![1] (1 / 2)) d
        (Real.exp (-ξ) * Real.log ((1 + √5) / 2)) := fun ξ => by
    set m := Real.exp (-ξ) * Real.log ((1 + √5) / 2)
    have h0 : HasDerivAt (fun t => -(Real.exp ξ * t)) (-Real.exp ξ) m :=
      ((hasDerivAt_id m).const_mul (-Real.exp ξ)).congr_deriv (mul_one _) |>.congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp)
    have h2 : HasDerivAt (fun t => -(2 * (Real.exp ξ * t))) (-(2 * Real.exp ξ)) m :=
      ((hasDerivAt_id m).const_mul (-(2 * Real.exp ξ))).congr_deriv (mul_one _)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp; ring)
    refine ⟨(Real.exp (-(Real.exp ξ * m)) * -Real.exp ξ +
      Real.exp (-(2 * (Real.exp ξ * m))) * -(2 * Real.exp ξ)) / 2, ?_, ?_⟩
    · have : 0 < (Real.exp (-(Real.exp ξ * m)) * Real.exp ξ +
          Real.exp (-(2 * (Real.exp ξ * m))) * (2 * Real.exp ξ)) / 2 := by positivity
      linarith
    · rw [show (fun t => ∫ x, phSurvival (cumHazard fun _ => 1)
          (linearRelativeHazard ξ ![Real.log 2]) x t ∂twoAtomLaw ![0] ![1] (1 / 2)) =
          fun t => (Real.exp (-(Real.exp ξ * t)) + Real.exp (-(2 * (Real.exp ξ * t)))) / 2 from
        funext fun t => targetSurvival_median_twoAtom_eq ξ t]
      exact (h0.exp.add h2.exp).div_const 2
  exact ⟨hS, hmed, hinj, hdens,
    contDiff_targetMedian (twoAtomLaw ![0] ![1] (1 / 2)) hS hmed hinj hdens⟩

end Median

end NetworkMetaRegression

end CausalInference
