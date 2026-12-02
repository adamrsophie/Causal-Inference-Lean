/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModel

/-!
# Concavity of the canonical log likelihood and uniqueness of its maximizer

Under the canonical link the natural parameters are the linear predictors, and the log
likelihood `ℓ(β) = ∑ᵢ wᵢ (yᵢ ηᵢ - b(ηᵢ)) / φ` with `η = X β` is a sum of a linear function of `β`
and the negatives of convex functions of `β`. On the admissible set
`{β | (X β)ᵢ ∈ Θ for every i}`:

* `ℓ` is concave for nonnegative prior weights and convex `b` (`concaveOn_logLik`), and strictly
  concave for positive prior weights, strictly convex `b` and a design with injective
  `β ↦ X β` (full column rank) (`strictConcaveOn_logLik`);
* with the **Bregman divergence** `D_b(θ, θ₀) = b(θ) - b(θ₀) - b'(θ₀) (θ - θ₀)`, a solution `β'`
  of the canonical score equations `Xᵀ (w (y - b'(X β'))) = 0` satisfies
  `ℓ(β') - ℓ(β) = ∑ᵢ (wᵢ / φ) D_b((X β)ᵢ, (X β')ᵢ)` (`logLik_sub_eq_sum_bregman`), so it is a
  global maximizer (`isMaxOn_of_score_eq_zero`);
* conversely an admissible maximizer solves the score equations, so the two are equivalent
  (`isMaxOn_iff_score_eq_zero`), and the maximizer is unique under a full rank design
  (`eq_of_isMaxOn_logLik`, `eq_of_score_eq_zero`).

## Main definitions

* `GLM.admissible X Θ`, `GLM.bregman b θ θ₀`.

## References

* R. W. M. Wedderburn (1976), *On the existence and uniqueness of the maximum likelihood
  estimates for certain generalized linear models*, Biometrika 63.
* P. McCullagh and J. A. Nelder (1989), *Generalized Linear Models*, 2nd edition.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open Real Set Filter Topology Matrix ExpDispersion

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {Θ : Set ℝ} {b : ℝ → ℝ}

/-! ### The Bregman divergence of the cumulant function -/

/-- The **Bregman divergence** `D_b(θ, θ₀) = b(θ) - b(θ₀) - b'(θ₀) (θ - θ₀)` of `b`. -/
noncomputable def bregman (b : ℝ → ℝ) (θ θ₀ : ℝ) : ℝ := b θ - b θ₀ - deriv b θ₀ * (θ - θ₀)

theorem bregman_self (b : ℝ → ℝ) (θ : ℝ) : bregman b θ θ = 0 := by
  simp [bregman]

/-- **The Bregman divergence of a cumulant function is positive off the diagonal.** -/
theorem bregman_pos (hb : IsCumulantFunction Θ b) {θ θ₀ : ℝ} (hθ : θ ∈ Θ) (hθ₀ : θ₀ ∈ Θ)
    (hne : θ ≠ θ₀) : 0 < bregman b θ θ₀ := by
  have hd := (hb.hasDerivAt hθ₀).differentiableAt
  unfold bregman
  rcases hne.lt_or_gt with h | h
  · have := hb.strictConvexOn.slope_lt_deriv hθ hθ₀ h hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.2 h)] at this
    nlinarith
  · have := hb.strictConvexOn.deriv_lt_slope hθ₀ hθ h hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.2 h)] at this
    nlinarith

theorem bregman_nonneg (hb : IsCumulantFunction Θ b) {θ θ₀ : ℝ} (hθ : θ ∈ Θ) (hθ₀ : θ₀ ∈ Θ) :
    0 ≤ bregman b θ θ₀ := by
  rcases eq_or_ne θ θ₀ with h | h
  · rw [h, bregman_self]
  · exact (bregman_pos hb hθ hθ₀ h).le

/-- **The Bregman divergence vanishes exactly on the diagonal.** -/
theorem bregman_eq_zero_iff (hb : IsCumulantFunction Θ b) {θ θ₀ : ℝ} (hθ : θ ∈ Θ)
    (hθ₀ : θ₀ ∈ Θ) : bregman b θ θ₀ = 0 ↔ θ = θ₀ :=
  ⟨fun h0 => by_contra fun hne => (bregman_pos hb hθ hθ₀ hne).ne' h0,
    fun h => h ▸ bregman_self b θ⟩

/-! ### The admissible set -/

/-- The **admissible coefficients**: those whose linear predictors all lie in `Θ`. -/
def admissible (X : Matrix ι κ ℝ) (Θ : Set ℝ) : Set (κ → ℝ) := {β | ∀ i, (X *ᵥ β) i ∈ Θ}

omit [Fintype ι] in
theorem mulVec_combo_apply (X : Matrix ι κ ℝ) (β₁ β₂ : κ → ℝ) (a c : ℝ) (i : ι) :
    (X *ᵥ (a • β₁ + c • β₂)) i = a * (X *ᵥ β₁) i + c * (X *ᵥ β₂) i := by
  simp [mulVec_add, mulVec_smul]

omit [Fintype ι] in
theorem convex_admissible (X : Matrix ι κ ℝ) (hΘ : Convex ℝ Θ) : Convex ℝ (admissible X Θ) := by
  intro β₁ h₁ β₂ h₂ a c ha hc hac i
  rw [mulVec_combo_apply]
  exact hΘ (h₁ i) (h₂ i) ha hc hac

omit [Fintype ι] in
theorem isOpen_admissible [Finite ι] (X : Matrix ι κ ℝ) (hΘ : IsOpen Θ) :
    IsOpen (admissible X Θ) := by
  have e : admissible X Θ = ⋂ i, (fun β => (X *ᵥ β) i) ⁻¹' Θ := by
    ext β
    simp [admissible]
  rw [e]
  refine isOpen_iInter_of_finite fun i => hΘ.preimage ?_
  simp only [mulVec, dotProduct]
  fun_prop

/-! ### Concavity -/

/-- One term of the canonical log likelihood at a convex combination, minus the combination of
the terms, is `(w / φ)` times the convexity gap of `b`. -/
theorem term_combo_sub (b : ℝ → ℝ) (w y φ η₁ η₂ a c : ℝ) :
    w * (y * (a * η₁ + c * η₂) - b (a * η₁ + c * η₂)) / φ -
        (a * (w * (y * η₁ - b η₁) / φ) + c * (w * (y * η₂ - b η₂) / φ)) =
      w / φ * (a * b η₁ + c * b η₂ - b (a * η₁ + c * η₂)) := by
  ring

/-- **Concavity of the canonical log likelihood** for convex `b`, nonnegative prior weights and
positive dispersion. -/
theorem concaveOn_logLik (X : Matrix ι κ ℝ) (hb : ConvexOn ℝ Θ b) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (y : ι → ℝ) {φ : ℝ} (hφ : 0 < φ) :
    ConcaveOn ℝ (admissible X Θ) (logLik b id X w y φ) := by
  refine ⟨convex_admissible X hb.1, fun β₁ h₁ β₂ h₂ a c ha hc hac => ?_⟩
  simp only [logLik, id, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mulVec_combo_apply, ← sub_nonneg, term_combo_sub]
  have := hb.2 (h₁ i) (h₂ i) ha hc hac
  simp only [smul_eq_mul] at this
  exact mul_nonneg (div_nonneg (hw i) hφ.le) (sub_nonneg.2 this)

/-- **Strict concavity of the canonical log likelihood**: for a cumulant function `b`, positive
prior weights, positive dispersion and a design with injective `β ↦ X β`, the log likelihood is
strictly concave on the admissible set. -/
theorem strictConcaveOn_logLik (hb : IsCumulantFunction Θ b) {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (y : ι → ℝ) {φ : ℝ}
    (hφ : 0 < φ) : StrictConcaveOn ℝ (admissible X Θ) (logLik b id X w y φ) := by
  refine ⟨convex_admissible X hb.convex, fun β₁ h₁ β₂ h₂ hne a c ha hc hac => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 fun h => hne (hX h)
  simp only [logLik, id, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
  · rw [mulVec_combo_apply, ← sub_nonneg, term_combo_sub]
    have := hb.strictConvexOn.convexOn.2 (h₁ i) (h₂ i) ha.le hc.le hac
    simp only [smul_eq_mul] at this
    exact mul_nonneg (div_nonneg (hw i).le hφ.le) (sub_nonneg.2 this)
  · rw [mulVec_combo_apply, ← sub_pos, term_combo_sub]
    have := hb.strictConvexOn.2 (h₁ i₀) (h₂ i₀) hi₀ ha hc hac
    simp only [smul_eq_mul] at this
    exact mul_pos (div_pos (hw i₀) hφ) (sub_pos.2 this)

/-! ### Stationary points are maximizers -/

/-- **The log likelihood ratio at a solution of the score equations is a sum of Bregman
divergences**: if `Xᵀ (w (y - b'(X β'))) = 0` then
`ℓ(β') - ℓ(β) = ∑ᵢ (wᵢ / φ) D_b((X β)ᵢ, (X β')ᵢ)`. -/
theorem logLik_sub_eq_sum_bregman (b : ℝ → ℝ) (X : Matrix ι κ ℝ) (w y : ι → ℝ) (φ : ℝ)
    {β' : κ → ℝ} (hscore : Xᵀ *ᵥ (fun i => w i * (y i - deriv b ((X *ᵥ β') i))) = 0)
    (β : κ → ℝ) :
    logLik b id X w y φ β' - logLik b id X w y φ β =
      ∑ i, w i / φ * bregman b ((X *ᵥ β) i) ((X *ᵥ β') i) := by
  have h0 : ∑ i, w i * (y i - deriv b ((X *ᵥ β') i)) * ((X *ᵥ β') i - (X *ᵥ β) i) = 0 := by
    have : (fun i => w i * (y i - deriv b ((X *ᵥ β') i))) ⬝ᵥ (X *ᵥ (β' - β)) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hscore, zero_dotProduct]
    simpa [dotProduct, mulVec_sub] using this
  have hterm : ∀ i, w i * (y i * id ((X *ᵥ β') i) - b (id ((X *ᵥ β') i))) / φ -
      w i * (y i * id ((X *ᵥ β) i) - b (id ((X *ᵥ β) i))) / φ =
      w i / φ * bregman b ((X *ᵥ β) i) ((X *ᵥ β') i) +
        w i * (y i - deriv b ((X *ᵥ β') i)) * ((X *ᵥ β') i - (X *ᵥ β) i) / φ := by
    intro i
    simp only [bregman, id]
    ring
  rw [logLik, logLik, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => hterm i,
    Finset.sum_add_distrib, ← Finset.sum_div, h0, zero_div, add_zero]

/-- **A solution of the canonical score equations maximizes the log likelihood** over the
admissible set, for a cumulant function `b`, nonnegative prior weights and positive
dispersion. -/
theorem isMaxOn_of_score_eq_zero (hb : IsCumulantFunction Θ b) (X : Matrix ι κ ℝ) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (y : ι → ℝ) {φ : ℝ} (hφ : 0 < φ) {β' : κ → ℝ}
    (hβ' : β' ∈ admissible X Θ)
    (hscore : Xᵀ *ᵥ (fun i => w i * (y i - deriv b ((X *ᵥ β') i))) = 0) :
    IsMaxOn (logLik b id X w y φ) (admissible X Θ) β' := by
  intro β hβ
  have := logLik_sub_eq_sum_bregman b X w y φ hscore β
  have hnn : 0 ≤ ∑ i, w i / φ * bregman b ((X *ᵥ β) i) ((X *ᵥ β') i) :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (div_nonneg (hw i) hφ.le) (bregman_nonneg hb (hβ i) (hβ' i))
  change logLik b id X w y φ β ≤ logLik b id X w y φ β'
  linarith

/-- **An admissible maximizer solves the canonical score equations.** -/
theorem score_eq_zero_of_isMaxOn (hb : IsCumulantFunction Θ b)
    (X : Matrix ι κ ℝ) (w y : ι → ℝ) {φ : ℝ} (hφ : φ ≠ 0) {β' : κ → ℝ}
    (hβ' : β' ∈ admissible X Θ) (hmax : IsMaxOn (logLik b id X w y φ) (admissible X Θ) β') :
    Xᵀ *ᵥ (fun i => w i * (y i - deriv b ((X *ᵥ β') i))) = 0 := by
  classical
  have hloc : IsLocalMax (logLik b id X w y φ) β' :=
    hmax.isLocalMax ((isOpen_admissible X hb.isOpen).mem_nhds hβ')
  funext j
  have hc : ContinuousAt (fun t => Function.update β' j t) (β' j) :=
    (continuous_const.update j continuous_id).continuousAt
  have hloc' : IsLocalMax (logLik b id X w y φ) (Function.update β' j (β' j)) := by
    rwa [Function.update_eq_self]
  have := (hloc'.comp_continuous hc).hasDerivAt_eq_zero
    (hasDerivAt_logLik_canonical hb X w y φ hβ' j)
  rw [Pi.zero_apply]
  exact (div_eq_zero_iff.1 this).resolve_right hφ

/-- **Maximizers and solutions of the score equations coincide** on the admissible set. -/
theorem isMaxOn_iff_score_eq_zero (hb : IsCumulantFunction Θ b)
    (X : Matrix ι κ ℝ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (y : ι → ℝ) {φ : ℝ} (hφ : 0 < φ)
    {β' : κ → ℝ} (hβ' : β' ∈ admissible X Θ) :
    IsMaxOn (logLik b id X w y φ) (admissible X Θ) β' ↔
      Xᵀ *ᵥ (fun i => w i * (y i - deriv b ((X *ᵥ β') i))) = 0 :=
  ⟨score_eq_zero_of_isMaxOn hb X w y hφ.ne' hβ', isMaxOn_of_score_eq_zero hb X hw y hφ hβ'⟩

/-- **Uniqueness of the maximum likelihood coefficient** under a full rank design: two admissible
maximizers coincide. -/
theorem eq_of_isMaxOn_logLik (hb : IsCumulantFunction Θ b) {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (y : ι → ℝ) {φ : ℝ}
    (hφ : 0 < φ) {β₁ β₂ : κ → ℝ} (h₁ : β₁ ∈ admissible X Θ) (h₂ : β₂ ∈ admissible X Θ)
    (hm₁ : IsMaxOn (logLik b id X w y φ) (admissible X Θ) β₁)
    (hm₂ : IsMaxOn (logLik b id X w y φ) (admissible X Θ) β₂) : β₁ = β₂ :=
  (strictConcaveOn_logLik hb hX hw y hφ).eq_of_isMaxOn hm₁ hm₂ h₁ h₂

/-- **Uniqueness of the solution of the canonical score equations** under a full rank design,
positive prior weights and positive dispersion. -/
theorem eq_of_score_eq_zero (hb : IsCumulantFunction Θ b) {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (y : ι → ℝ)
    {β₁ β₂ : κ → ℝ} (h₁ : β₁ ∈ admissible X Θ) (h₂ : β₂ ∈ admissible X Θ)
    (hs₁ : Xᵀ *ᵥ (fun i => w i * (y i - deriv b ((X *ᵥ β₁) i))) = 0)
    (hs₂ : Xᵀ *ᵥ (fun i => w i * (y i - deriv b ((X *ᵥ β₂) i))) = 0) : β₁ = β₂ :=
  eq_of_isMaxOn_logLik hb hX hw y one_pos h₁ h₂
    (isMaxOn_of_score_eq_zero hb X (fun i => (hw i).le) y one_pos h₁ hs₁)
    (isMaxOn_of_score_eq_zero hb X (fun i => (hw i).le) y one_pos h₂ hs₂)

end GLM

end CausalInference
