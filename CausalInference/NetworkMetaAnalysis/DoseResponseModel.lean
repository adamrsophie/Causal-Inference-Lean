/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Dose-response functions and their identification from observed doses

In a dose-response network meta-analysis the relative effect of an agent at dose `x` against
placebo is `f(x; θ)` for a dose-response function with `f(0; θ) = 0`, so that dose zero of every
agent is the same placebo node (Pedder et al. 2021; Petropoulou et al. 2026). This file treats one
agent: which observed doses determine the parameters `θ`.

* **Linear** `f(x; β) = β x` (`linearDoseResponse`): one nonzero dose identifies `β`
  (`linearDoseResponse_inj_iff`); with dose zero only, `β = 0` and `β = 1` give the same values
  (`linearDoseResponse_not_ident_zero`).
* **Exponential** `f(x; β) = β (1 - e^{-λ x})` with a known rate `λ ≠ 0`
  (`exponentialDoseResponse`): one nonzero dose identifies `β`
  (`exponentialDoseResponse_inj_iff`).
* **Emax** `f(x; E, D) = E x / (D + x)` with `D > 0` (`emaxDoseResponse`).
  * Two distinct positive doses: the values agree if and only if `E = E' = 0` or
    `(E, D) = (E', D')` (`emaxDoseResponse_two_doses_iff`). So `(E, D)` is identified exactly
    when `E ≠ 0` (`emaxDoseResponse_ident_two_doses`); with `E = 0` the parameter `D` is never
    identified, at any number of doses (`emaxDoseResponse_zero_emax`).
  * One positive dose: for every `D' > 0` the parameter `(E (D' + x)/(D + x), D')` gives the same
    value at `x` (`emaxDoseResponse_rescale`). Hence `(E, D)` is not identified
    (`exists_emaxDoseResponse_ne_eq_one_dose`), and neither is the value at any other positive
    dose (`emaxDoseResponse_unobserved_ne`).

## Main definitions

* `linearDoseResponse`, `exponentialDoseResponse`, `emaxDoseResponse`.

## Main results

* `linearDoseResponse_zero`, `exponentialDoseResponse_zero`, `emaxDoseResponse_zero`.
* `linearDoseResponse_inj_iff`, `linearDoseResponse_not_ident_zero`,
  `exponentialDoseResponse_inj_iff`.
* `emaxDoseResponse_two_doses_iff`, `emaxDoseResponse_ident_two_doses`,
  `emaxDoseResponse_zero_emax`, `emaxDoseResponse_rescale`,
  `exists_emaxDoseResponse_ne_eq_one_dose`, `emaxDoseResponse_unobserved_ne`.

## References

* H. Pedder, S. Dias, M. Bennetts, M. Boucher and N. J. Welton, *Joining the Dots: Linking
  Disconnected Networks of Evidence Using Dose-Response Model-Based Network Meta-Analysis*,
  Medical Decision Making 41 (2021).
* M. Petropoulou, G. Rücker and G. Schwarzer, *Network meta-analysis with dose-response
  relationships*, BMC Medical Research Methodology 26 (2026).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

/-- The **linear dose-response function** `f(x; β) = β x`. -/
def linearDoseResponse (β x : ℝ) : ℝ := β * x

/-- The **exponential dose-response function** `f(x; β) = β (1 - e^{-λ x})` with rate `λ`. -/
noncomputable def exponentialDoseResponse (rate β x : ℝ) : ℝ := β * (1 - Real.exp (-(rate * x)))

/-- The **Emax dose-response function** `f(x; E, D) = E x / (D + x)`, with maximal effect `E` and
the dose `D` giving half the maximal effect. -/
noncomputable def emaxDoseResponse (emax ed50 x : ℝ) : ℝ := emax * x / (ed50 + x)

theorem linearDoseResponse_zero (β : ℝ) : linearDoseResponse β 0 = 0 := mul_zero β

theorem exponentialDoseResponse_zero (rate β : ℝ) : exponentialDoseResponse rate β 0 = 0 := by
  simp [exponentialDoseResponse]

/-- At dose zero the numerator `E x` of the Emax function vanishes. -/
theorem emaxDoseResponse_zero (emax ed50 : ℝ) : emaxDoseResponse emax ed50 0 = 0 := by
  simp [emaxDoseResponse]

/-- **One nonzero dose identifies the linear dose-response.** -/
theorem linearDoseResponse_inj_iff {x : ℝ} (hx : x ≠ 0) (β β' : ℝ) :
    linearDoseResponse β x = linearDoseResponse β' x ↔ β = β' := by
  simp [linearDoseResponse, hx]

/-- **Dose zero alone does not identify the linear dose-response**: `β = 0` and `β = 1` agree at
dose zero. -/
theorem linearDoseResponse_not_ident_zero :
    linearDoseResponse 0 0 = linearDoseResponse 1 0 ∧ (0 : ℝ) ≠ 1 := by
  simp [linearDoseResponse]

/-- **One nonzero dose identifies the exponential dose-response with a known nonzero rate.** -/
theorem exponentialDoseResponse_inj_iff {rate x : ℝ} (hr : rate ≠ 0) (hx : x ≠ 0) (β β' : ℝ) :
    exponentialDoseResponse rate β x = exponentialDoseResponse rate β' x ↔ β = β' := by
  have h : 1 - Real.exp (-(rate * x)) ≠ 0 := by
    intro h0
    have h1 : Real.exp (-(rate * x)) = 1 := by linarith
    rw [Real.exp_eq_one_iff, neg_eq_zero] at h1
    exact mul_ne_zero hr hx h1
  simp [exponentialDoseResponse, h]

/-- Clearing the denominators of an equality of Emax values at a positive dose. -/
theorem emaxDoseResponse_eq_iff {E D E' D' x : ℝ} (hD : 0 < D) (hD' : 0 < D') (hx : 0 < x) :
    emaxDoseResponse E D x = emaxDoseResponse E' D' x ↔ E * (D' + x) = E' * (D + x) := by
  have h1 : D + x ≠ 0 := by positivity
  have h2 : D' + x ≠ 0 := by positivity
  unfold emaxDoseResponse
  rw [div_eq_div_iff h1 h2]
  constructor
  · intro h
    have : x * (E * (D' + x) - E' * (D + x)) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hx.ne'
    · linarith
  · intro h
    linear_combination x * h

/-- **Emax values at two distinct positive doses.** For `D, D' > 0` and distinct positive doses
`x₁ ≠ x₂`, the Emax functions with parameters `(E, D)` and `(E', D')` agree at `x₁` and `x₂` if
and only if `E = E' = 0` or `(E, D) = (E', D')`. -/
theorem emaxDoseResponse_two_doses_iff {E D E' D' x₁ x₂ : ℝ} (hD : 0 < D) (hD' : 0 < D')
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (h12 : x₁ ≠ x₂) :
    (emaxDoseResponse E D x₁ = emaxDoseResponse E' D' x₁ ∧
        emaxDoseResponse E D x₂ = emaxDoseResponse E' D' x₂) ↔
      (E = 0 ∧ E' = 0) ∨ (E = E' ∧ D = D') := by
  rw [emaxDoseResponse_eq_iff hD hD' hx₁, emaxDoseResponse_eq_iff hD hD' hx₂]
  constructor
  · rintro ⟨h1, h2⟩
    have hE : E = E' := by
      have : (E - E') * (x₁ - x₂) = 0 := by linear_combination h1 - h2
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd (sub_eq_zero.1 h) h12
    subst hE
    have : E * (D' - D) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl ⟨h, h⟩
    · exact Or.inr ⟨rfl, (sub_eq_zero.1 h).symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- **Two distinct positive doses identify the Emax parameters when `E ≠ 0`.** -/
theorem emaxDoseResponse_ident_two_doses {E D E' D' x₁ x₂ : ℝ} (hE : E ≠ 0) (hD : 0 < D)
    (hD' : 0 < D') (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (h12 : x₁ ≠ x₂)
    (h₁ : emaxDoseResponse E D x₁ = emaxDoseResponse E' D' x₁)
    (h₂ : emaxDoseResponse E D x₂ = emaxDoseResponse E' D' x₂) : E = E' ∧ D = D' := by
  rcases (emaxDoseResponse_two_doses_iff hD hD' hx₁ hx₂ h12).1 ⟨h₁, h₂⟩ with h | h
  · exact absurd h.1 hE
  · exact h

/-- **With `E = 0` the Emax function vanishes at every dose**, so `D` is not identified however
many doses are observed. -/
theorem emaxDoseResponse_zero_emax (D x : ℝ) : emaxDoseResponse 0 D x = 0 := by
  simp [emaxDoseResponse]

/-- **One positive dose: a curve of Emax parameters with the same value.** For `D, D' > 0` and
`x > 0`, the parameters `(E (D' + x)/(D + x), D')` give the same value at `x` as `(E, D)`. -/
theorem emaxDoseResponse_rescale (E : ℝ) {D D' x : ℝ} (hD : 0 < D) (hD' : 0 < D') (hx : 0 < x) :
    emaxDoseResponse (E * (D' + x) / (D + x)) D' x = emaxDoseResponse E D x := by
  rw [emaxDoseResponse_eq_iff hD' hD hx]
  have : D + x ≠ 0 := by positivity
  field_simp

/-- **One positive dose does not identify the Emax parameters.** For `D > 0` and `x > 0` there
are parameters `(E', D') ≠ (E, D)` with `D' > 0` and the same value at `x`. -/
theorem exists_emaxDoseResponse_ne_eq_one_dose (E : ℝ) {D x : ℝ} (hD : 0 < D)
    (hx : 0 < x) :
    ∃ E' D' : ℝ, 0 < D' ∧ (E', D') ≠ (E, D) ∧
      emaxDoseResponse E' D' x = emaxDoseResponse E D x := by
  refine ⟨E * (D + 1 + x) / (D + x), D + 1, by linarith, fun h => ?_,
    emaxDoseResponse_rescale E hD (by linarith) hx⟩
  have := congrArg Prod.snd h
  simp at this

/-- **One positive dose does not identify the Emax value at any other positive dose.** If
`E ≠ 0`, `D, D' > 0` with `D' ≠ D`, and `x, x*` are distinct positive doses, the parameters
`(E (D' + x)/(D + x), D')` agree with `(E, D)` at `x` but not at `x*`. -/
theorem emaxDoseResponse_unobserved_ne {E D D' x xs : ℝ} (hE : E ≠ 0) (hD : 0 < D)
    (hD' : 0 < D') (hDD : D' ≠ D) (hx : 0 < x) (hxs : 0 < xs) (hne : x ≠ xs) :
    emaxDoseResponse (E * (D' + x) / (D + x)) D' xs ≠ emaxDoseResponse E D xs := by
  intro h
  have h1 := emaxDoseResponse_rescale E hD hD' hx
  exact hDD (emaxDoseResponse_ident_two_doses hE hD hD' hx hxs hne h1.symm h.symm).2.symm

end NetworkMetaAnalysis

end CausalInference
