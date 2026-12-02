/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelConcave

/-!
# The deviance of a generalized linear model

For a cumulant function `b` on `Θ` and a response `y`, the **saturated term** is the supremum
`b*(y) = sup_{θ ∈ Θ} (y θ - b(θ))`, the convex conjugate of `b` at `y`
(`GLM.satTerm`). The **unit deviance** of a mean `μ` in the mean space is
`d(y, μ) = 2 (b*(y) - (y θ(μ) - b(θ(μ))))` (`GLM.unitDeviance`), twice the loss in the log
likelihood term from the saturated fit to the fit with mean `μ`.

* For `y` in the mean space the supremum is attained at `θ(y)` (`isGreatest_conjugate`), and the
  conjugate is `b*(y) = y θ(y) - b(θ(y))` (`GLM.conjugate`), with derivative `θ(y)`
  (`hasDerivAt_conjugate`). Then
  `d(y, μ) = 2 (y (θ(y) - θ(μ)) - b(θ(y)) + b(θ(μ)))` (`unitDeviance_eq`),
  `d(y, μ) = 2 D_{b*}(y, μ)` is twice the Bregman divergence of the conjugate
  (`unitDeviance_eq_bregman_conjugate`), and `d(y, μ) = 2 D_b(θ(μ), θ(y))`
  (`unitDeviance_eq_bregman`). Hence `d ≥ 0` with equality exactly when `y = μ`
  (`unitDeviance_nonneg`, `unitDeviance_eq_zero_iff`).
* For a response outside the mean space, whenever the set of values `y θ - b(θ)` is bounded
  above, `d(y, μ) ≥ 0` (`unitDeviance_nonneg_of_bddAbove`). The closed forms for the Poisson
  count `0` and the Bernoulli responses `0` and `1` are proved by computing the supremum.
* The **deviance** of a fit is `D(β) = ∑ᵢ wᵢ d(yᵢ, μᵢ)`; it is `2 φ (ℓ_sat - ℓ(β))` with the
  saturated log likelihood `ℓ_sat = ∑ᵢ wᵢ b*(yᵢ) / φ` (`deviance_eq`), so the difference of the
  deviances of two models is twice `φ` times their log likelihood ratio
  (`deviance_sub_deviance`). For nested canonical models `X₀ = X₁ A` the larger model has the
  smaller deviance at its maximum likelihood fit (`deviance_le_of_nested`). The saturated log
  likelihood bounds every log likelihood (`logLik_le_satLogLik`).

## Main definitions

* `GLM.conjugate`, `GLM.satTerm`, `GLM.unitDeviance`, `GLM.satLogLik`, `GLM.deviance`.

## References

* J. A. Nelder and R. W. M. Wedderburn (1972), *Generalized linear models*, Journal of the Royal
  Statistical Society A 135.
* P. McCullagh and J. A. Nelder (1989), *Generalized Linear Models*, 2nd edition.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open Real Set Filter Topology Matrix ExpDispersion

variable {Θ : Set ℝ} {b : ℝ → ℝ}

/-! ### The convex conjugate and the unit deviance -/

/-- The **convex conjugate** of the cumulant function on the mean space:
`b*(μ) = μ θ(μ) - b(θ(μ))`. -/
noncomputable def conjugate (b : ℝ → ℝ) (Θ : Set ℝ) (μ : ℝ) : ℝ :=
  μ * canonicalLink b Θ μ - b (canonicalLink b Θ μ)

/-- The **saturated term** `sup_{θ ∈ Θ} (y θ - b(θ))`. Every statement about its value assumes
the set of values is bounded above (for instance `y` in the mean space); the identities
`deviance_eq`, `deviance_sub_deviance` and `deviance_le_of_nested` hold because it cancels. -/
noncomputable def satTerm (b : ℝ → ℝ) (Θ : Set ℝ) (y : ℝ) : ℝ :=
  sSup ((fun θ => y * θ - b θ) '' Θ)

/-- The **unit deviance** `d(y, μ) = 2 (sup_{θ ∈ Θ} (y θ - b(θ)) - (y θ(μ) - b(θ(μ))))`. -/
noncomputable def unitDeviance (b : ℝ → ℝ) (Θ : Set ℝ) (y μ : ℝ) : ℝ :=
  2 * (satTerm b Θ y - (y * canonicalLink b Θ μ - b (canonicalLink b Θ μ)))

/-- `y θ - b(θ)` falls short of its value at `θ₀` with `b'(θ₀) = y` by the Bregman divergence. -/
theorem sub_eq_bregman (b : ℝ → ℝ) {y θ θ₀ : ℝ} (hy : deriv b θ₀ = y) :
    (y * θ₀ - b θ₀) - (y * θ - b θ) = bregman b θ θ₀ := by
  rw [bregman, hy]
  ring

/-- **The conjugate is the supremum**: for `y` in the mean space, `y θ - b(θ)` is greatest over
`Θ` at `θ(y)`, with value `b*(y)`. -/
theorem isGreatest_conjugate (hb : IsCumulantFunction Θ b) {y : ℝ} (hy : y ∈ meanSpace b Θ) :
    IsGreatest ((fun θ => y * θ - b θ) '' Θ) (conjugate b Θ y) := by
  refine ⟨⟨canonicalLink b Θ y, canonicalLink_mem hy, rfl⟩, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  have := sub_eq_bregman b (θ := θ) (deriv_canonicalLink hy)
  have := bregman_nonneg hb hθ (canonicalLink_mem hy)
  simp only [conjugate]
  linarith

theorem satTerm_eq_conjugate (hb : IsCumulantFunction Θ b) {y : ℝ} (hy : y ∈ meanSpace b Θ) :
    satTerm b Θ y = conjugate b Θ y :=
  (isGreatest_conjugate hb hy).csSup_eq

/-- **The derivative of the conjugate is the canonical link.** -/
theorem hasDerivAt_conjugate (hb : IsCumulantFunction Θ b) {μ : ℝ} (hμ : μ ∈ meanSpace b Θ) :
    HasDerivAt (conjugate b Θ) (canonicalLink b Θ μ) μ := by
  have hL := hb.hasDerivAt_canonicalLink hμ
  have hbL := (hb.hasDerivAt (canonicalLink_mem hμ)).comp μ hL
  have := ((hasDerivAt_id μ).mul hL).sub hbL
  convert this using 1
  · rfl
  · rw [deriv_canonicalLink hμ, id]
    ring

/-- **The unit deviance in natural parameters**:
`d(y, μ) = 2 (y (θ(y) - θ(μ)) - b(θ(y)) + b(θ(μ)))`. -/
theorem unitDeviance_eq (hb : IsCumulantFunction Θ b) {y μ : ℝ} (hy : y ∈ meanSpace b Θ) :
    unitDeviance b Θ y μ = 2 * (y * (canonicalLink b Θ y - canonicalLink b Θ μ) -
      b (canonicalLink b Θ y) + b (canonicalLink b Θ μ)) := by
  rw [unitDeviance, satTerm_eq_conjugate hb hy, conjugate]
  ring

/-- **The unit deviance is twice the Bregman divergence of the cumulant function** between the
natural parameters: `d(y, μ) = 2 D_b(θ(μ), θ(y))`. -/
theorem unitDeviance_eq_bregman (hb : IsCumulantFunction Θ b) {y μ : ℝ}
    (hy : y ∈ meanSpace b Θ) :
    unitDeviance b Θ y μ = 2 * bregman b (canonicalLink b Θ μ) (canonicalLink b Θ y) := by
  rw [unitDeviance_eq hb hy, bregman, deriv_canonicalLink hy]
  ring

/-- **The unit deviance is twice the Bregman divergence of the convex conjugate**:
`d(y, μ) = 2 (b*(y) - b*(μ) - (b*)'(μ) (y - μ))`. -/
theorem unitDeviance_eq_bregman_conjugate (hb : IsCumulantFunction Θ b) {y μ : ℝ}
    (hy : y ∈ meanSpace b Θ) (hμ : μ ∈ meanSpace b Θ) :
    unitDeviance b Θ y μ = 2 * bregman (conjugate b Θ) y μ := by
  rw [unitDeviance, satTerm_eq_conjugate hb hy, bregman, (hasDerivAt_conjugate hb hμ).deriv,
    conjugate, conjugate]
  ring

/-- **The unit deviance is nonnegative** on the mean space. -/
theorem unitDeviance_nonneg (hb : IsCumulantFunction Θ b) {y μ : ℝ} (hy : y ∈ meanSpace b Θ)
    (hμ : μ ∈ meanSpace b Θ) : 0 ≤ unitDeviance b Θ y μ := by
  rw [unitDeviance_eq_bregman hb hy]
  exact mul_nonneg zero_le_two (bregman_nonneg hb (canonicalLink_mem hμ) (canonicalLink_mem hy))

/-- **The unit deviance vanishes exactly at `y = μ`** on the mean space. -/
theorem unitDeviance_eq_zero_iff (hb : IsCumulantFunction Θ b) {y μ : ℝ}
    (hy : y ∈ meanSpace b Θ) (hμ : μ ∈ meanSpace b Θ) : unitDeviance b Θ y μ = 0 ↔ y = μ := by
  rw [unitDeviance_eq_bregman hb hy, mul_eq_zero, or_iff_right two_ne_zero,
    bregman_eq_zero_iff hb (canonicalLink_mem hμ) (canonicalLink_mem hy)]
  constructor
  · intro h
    rw [← deriv_canonicalLink hy, ← deriv_canonicalLink hμ, h]
  · intro h
    rw [h]

/-- **The unit deviance is nonnegative whenever the saturated supremum is finite**, including
responses on the boundary of the mean space. -/
theorem unitDeviance_nonneg_of_bddAbove {y μ : ℝ}
    (hbdd : BddAbove ((fun θ => y * θ - b θ) '' Θ)) (hμ : μ ∈ meanSpace b Θ) :
    0 ≤ unitDeviance b Θ y μ := by
  have := le_csSup hbdd ⟨canonicalLink b Θ μ, canonicalLink_mem hμ, rfl⟩
  rw [unitDeviance, satTerm]
  linarith

/-! ### The deviance of a fit -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The **saturated log likelihood** `ℓ_sat = ∑ᵢ wᵢ b*(yᵢ) / φ`. -/
noncomputable def satLogLik (b : ℝ → ℝ) (Θ : Set ℝ) (w y : ι → ℝ) (φ : ℝ) : ℝ :=
  ∑ i, w i * satTerm b Θ (y i) / φ

/-- The **deviance** `D(β) = ∑ᵢ wᵢ d(yᵢ, μᵢ)` of the fit with natural parameter map `h`, where
`μᵢ = b'(h(ηᵢ))`. -/
noncomputable def deviance (b : ℝ → ℝ) (Θ : Set ℝ) (h : ℝ → ℝ) (X : Matrix ι κ ℝ)
    (w y : ι → ℝ) (β : κ → ℝ) : ℝ :=
  ∑ i, w i * unitDeviance b Θ (y i) (deriv b (h ((X *ᵥ β) i)))

/-- **The deviance is twice `φ` times the drop from the saturated log likelihood**:
`D(β) = 2 φ (ℓ_sat - ℓ(β))`. -/
theorem deviance_eq (hb : IsCumulantFunction Θ b) (h : ℝ → ℝ) (X : Matrix ι κ ℝ)
    (w y : ι → ℝ) {φ : ℝ} (hφ : φ ≠ 0) {β : κ → ℝ} (hΘ : ∀ i, h ((X *ᵥ β) i) ∈ Θ) :
    deviance b Θ h X w y β = 2 * φ * (satLogLik b Θ w y φ - logLik b h X w y φ β) := by
  rw [deviance, satLogLik, logLik, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [unitDeviance, hb.canonicalLink_deriv (hΘ i)]
  field_simp

/-- **The deviance difference is twice the log likelihood ratio**: for two fits of the same data
(any natural parameter maps, designs and coefficients),
`D₀(β₀) - D₁(β₁) = 2 φ (ℓ₁(β₁) - ℓ₀(β₀))`. -/
theorem deviance_sub_deviance (hb : IsCumulantFunction Θ b) {κ₀ κ₁ : Type*} [Fintype κ₀]
    [Fintype κ₁] (h₀ h₁ : ℝ → ℝ) (X₀ : Matrix ι κ₀ ℝ) (X₁ : Matrix ι κ₁ ℝ) (w y : ι → ℝ)
    {φ : ℝ} (hφ : φ ≠ 0) {β₀ : κ₀ → ℝ} {β₁ : κ₁ → ℝ} (hΘ₀ : ∀ i, h₀ ((X₀ *ᵥ β₀) i) ∈ Θ)
    (hΘ₁ : ∀ i, h₁ ((X₁ *ᵥ β₁) i) ∈ Θ) :
    deviance b Θ h₀ X₀ w y β₀ - deviance b Θ h₁ X₁ w y β₁ =
      2 * φ * (logLik b h₁ X₁ w y φ β₁ - logLik b h₀ X₀ w y φ β₀) := by
  rw [deviance_eq hb h₀ X₀ w y hφ hΘ₀, deviance_eq hb h₁ X₁ w y hφ hΘ₁]
  ring

/-- **The saturated log likelihood bounds the log likelihood** when every saturated supremum is
finite, for nonnegative prior weights and positive dispersion. -/
theorem logLik_le_satLogLik (h : ℝ → ℝ) (X : Matrix ι κ ℝ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (y : ι → ℝ) {φ : ℝ} (hφ : 0 < φ) {β : κ → ℝ}
    (hbdd : ∀ i, BddAbove ((fun θ => y i * θ - b θ) '' Θ)) (hΘ : ∀ i, h ((X *ᵥ β) i) ∈ Θ) :
    logLik b h X w y φ β ≤ satLogLik b Θ w y φ := by
  refine Finset.sum_le_sum fun i _ => ?_
  have := le_csSup (hbdd i) ⟨h ((X *ᵥ β) i), hΘ i, rfl⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (hw i)) hφ.le

/-- **The deviance is nonnegative** when every saturated supremum is finite. -/
theorem deviance_nonneg (h : ℝ → ℝ) (X : Matrix ι κ ℝ)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (y : ι → ℝ) {β : κ → ℝ}
    (hbdd : ∀ i, BddAbove ((fun θ => y i * θ - b θ) '' Θ)) (hΘ : ∀ i, h ((X *ᵥ β) i) ∈ Θ) :
    0 ≤ deviance b Θ h X w y β :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i)
    (unitDeviance_nonneg_of_bddAbove (hbdd i) (deriv_mem_meanSpace (hΘ i)))

/-- **The saturated model has deviance zero**: the fit whose means are the responses, which lie
in the mean space. -/
theorem deviance_saturated [DecidableEq ι] (hb : IsCumulantFunction Θ b) (w y : ι → ℝ)
    (hy : ∀ i, y i ∈ meanSpace b Θ) :
    deviance b Θ id (1 : Matrix ι ι ℝ) w y (fun i => canonicalLink b Θ (y i)) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [one_mulVec, id, deriv_canonicalLink (hy i),
    (unitDeviance_eq_zero_iff hb (hy i) (hy i)).2 rfl, mul_zero]

/-- **Nested models**: if the smaller design factors through the larger one, `X₀ = X₁ A`, and
`β₁` maximizes the canonical log likelihood of the larger model over its admissible set, then the
larger model has the smaller deviance: `D₁(β₁) ≤ D₀(β₀)` for every admissible `β₀`, and
`D₀(β₀) - D₁(β₁) = 2 φ (ℓ₁(β₁) - ℓ₀(β₀)) ≥ 0`. -/
theorem deviance_le_of_nested (hb : IsCumulantFunction Θ b) {κ₀ κ₁ : Type*} [Fintype κ₀]
    [Fintype κ₁] {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ} {A : Matrix κ₁ κ₀ ℝ}
    (hA : X₀ = X₁ * A) (w y : ι → ℝ) {φ : ℝ} (hφ : 0 < φ) {β₀ : κ₀ → ℝ} {β₁ : κ₁ → ℝ}
    (h₀ : β₀ ∈ admissible X₀ Θ) (h₁ : β₁ ∈ admissible X₁ Θ)
    (hmax : IsMaxOn (logLik b id X₁ w y φ) (admissible X₁ Θ) β₁) :
    deviance b Θ id X₁ w y β₁ ≤ deviance b Θ id X₀ w y β₀ := by
  have he : X₀ *ᵥ β₀ = X₁ *ᵥ (A *ᵥ β₀) := by rw [hA, mulVec_mulVec]
  have hadm : A *ᵥ β₀ ∈ admissible X₁ Θ := fun i => by rw [← he]; exact h₀ i
  have hle : logLik b id X₀ w y φ β₀ ≤ logLik b id X₁ w y φ β₁ := by
    have : logLik b id X₁ w y φ (A *ᵥ β₀) ≤ logLik b id X₁ w y φ β₁ := hmax hadm
    rw [logLik, he]
    exact this
  have := deviance_sub_deviance hb id id X₀ X₁ w y hφ.ne' h₀ h₁
  nlinarith

end GLM

end CausalInference
