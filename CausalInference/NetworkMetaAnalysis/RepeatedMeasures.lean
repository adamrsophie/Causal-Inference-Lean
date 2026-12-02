/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.GaussMarkov
public import CausalInference.NetworkMetaAnalysis.Consistency

/-!
# Repeated measurements of a continuous outcome in network meta-analysis

Trials report the arm means of a continuous outcome at several time points. The means of one
trial are correlated, with covariance `V`. Dakin et al. (2011), Equation (1), give each
reported mean an independent normal likelihood with its own standard error, which is the
working covariance `D` (the diagonal part). This file compares the two analyses exactly.

## Main definitions

* `mvnLogLik X V y β`: the multivariate normal log likelihood with mean `X β` and covariance
  `V`.
* `IsConstantCourse`, `IsAdditiveCourse`, `IsBinnedCourse`: the mean structures of Dakin et al.,
  Models 1, 2 and 4.

## Main results

* `mvnLogLik_le`: **the multivariate normal likelihood with within-trial correlation is
  maximized exactly at the generalized least squares estimate** `(Xᵀ V⁻¹ X)⁻¹ Xᵀ V⁻¹ y`.
* `wls_mul_mul_transpose_eq`: **the variance of the estimate that ignores the correlation.**
  With working covariance `D` and estimate `A_D y`, `A_D = (Xᵀ D⁻¹ X)⁻¹ Xᵀ D⁻¹`, the true
  covariance is `A_D V A_Dᵀ = (Xᵀ D⁻¹ X)⁻¹ + A_D (V - D) A_Dᵀ`: the naive variance
  `(Xᵀ D⁻¹ X)⁻¹` is off by `A_D (V - D) A_Dᵀ`, which has no fixed sign (see the instances,
  where it is positive for positive and negative for negative correlation).
* `wls_mul_mul_transpose_eq_gls_add`: the true covariance exceeds the covariance of the
  generalized least squares estimate by `(A_D - G) V (A_D - G)ᵀ`, positive semidefinite;
  `ols_mul_mul_transpose_eq`: the case `D = 1` of ordinary least squares.
* `integral_wls`, `covMatrix_wls`: in the linear model with
  covariance `V` the working estimate is unbiased and has the covariance above.
* `glsObjective_le_of_nested`: if `X₁ = X₂ A`, the minimized objective of the larger model is
  at most that of the nested one; `isAdditiveCourse_of_isConstantCourse`,
  `isBinnedCourse_of_isAdditiveCourse`, `isBinnedCourse_iff`: Models 1, 2 and 4 are nested, and
  Model 4 is characterized by vanishing interaction contrasts within each bin.
* `isConsistent_weighted_sum`: consistency at each time point implies consistency of any
  weighted average of the time-specific effects; `consistent_average_not_pointwise`: the
  converse fails.

## References

* H. A. Dakin, N. J. Welton, A. E. Ades, S. Collins, M. Orme, S. Kelly, *Mixed treatment
  comparison of repeated measurements of a continuous endpoint: an example using topical
  treatments for primary open-angle glaucoma and ocular hypertension*, Statistics in Medicine
  30 (2011).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory BiasAnalysis.MeasurementError

namespace RepeatedMeasures

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
  {X : Matrix n p ℝ} {V D : Matrix n n ℝ}

/-! ### The multivariate normal likelihood -/

/-- The multivariate normal log likelihood of `y` with mean `X β` and covariance `V`. -/
noncomputable def mvnLogLik (X : Matrix n p ℝ) (V : Matrix n n ℝ) (y : n → ℝ) (β : p → ℝ) :
    ℝ :=
  -(Fintype.card n * Real.log (2 * Real.pi) + Real.log V.det + glsObjective X V y β) / 2

/-- **The maximum likelihood estimate is the generalized least squares estimate**: for `V`
positive definite and `X` of full column rank, `β̂` maximizes the likelihood, and only `β̂`
attains the maximum. -/
theorem mvnLogLik_le (hV : V.PosDef) (hX : Function.Injective X.mulVec) (y : n → ℝ)
    (β : p → ℝ) :
    mvnLogLik X V y β ≤ mvnLogLik X V y (glsEstimate X V y) ∧
      (mvnLogLik X V y β = mvnLogLik X V y (glsEstimate X V y) ↔ β = glsEstimate X V y) := by
  have h := glsObjective_glsEstimate_le hV hX y β
  unfold mvnLogLik
  refine ⟨by linarith [h.1], ⟨fun he => h.2.1 (by linarith), fun he => by rw [he]⟩⟩

/-! ### Ignoring the within-trial correlation -/

/-- **The true covariance of the working estimate.** With a positive definite working
covariance `D` and `A_D = (Xᵀ D⁻¹ X)⁻¹ Xᵀ D⁻¹`,
`A_D V A_Dᵀ = (Xᵀ D⁻¹ X)⁻¹ + A_D (V - D) A_Dᵀ`. -/
theorem wls_mul_mul_transpose_eq (hD : D.PosDef) (hX : Function.Injective X.mulVec)
    (V : Matrix n n ℝ) :
    glsMatrix X D * V * (glsMatrix X D)ᵀ =
      (Xᵀ * D⁻¹ * X)⁻¹ + glsMatrix X D * (V - D) * (glsMatrix X D)ᵀ := by
  rw [← glsMatrix_mul_mul_transpose hD hX, Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- **Comparison with generalized least squares.** The true covariance of the working estimate
exceeds `(Xᵀ V⁻¹ X)⁻¹` by `(A_D - G) V (A_D - G)ᵀ`, which is positive semidefinite, and the two
coincide exactly when `A_D = G`. -/
theorem wls_mul_mul_transpose_eq_gls_add (hV : V.PosDef) (hD : D.PosDef)
    (hX : Function.Injective X.mulVec) :
    glsMatrix X D * V * (glsMatrix X D)ᵀ = (Xᵀ * V⁻¹ * X)⁻¹ +
        (glsMatrix X D - glsMatrix X V) * V * (glsMatrix X D - glsMatrix X V)ᵀ ∧
      (glsMatrix X D * V * (glsMatrix X D)ᵀ - (Xᵀ * V⁻¹ * X)⁻¹).PosSemidef ∧
      (glsMatrix X D * V * (glsMatrix X D)ᵀ = (Xᵀ * V⁻¹ * X)⁻¹ ↔
        glsMatrix X D = glsMatrix X V) :=
  ⟨mul_mul_transpose_eq_add hV hX (glsMatrix_mul_self hD hX),
    posSemidef_mul_mul_transpose_sub hV hX (glsMatrix_mul_self hD hX),
    mul_mul_transpose_eq_iff hV hX (glsMatrix_mul_self hD hX)⟩

/-- **Ordinary least squares.** With the working covariance `1`, the estimate is
`(Xᵀ X)⁻¹ Xᵀ y`, its true covariance is `(Xᵀ X)⁻¹ + A (V - 1) Aᵀ`, and it exceeds the
generalized least squares covariance by a positive semidefinite matrix. -/
theorem ols_mul_mul_transpose_eq (hV : V.PosDef) (hX : Function.Injective X.mulVec) :
    glsMatrix X 1 = (Xᵀ * X)⁻¹ * Xᵀ ∧
      glsMatrix X 1 * V * (glsMatrix X 1)ᵀ =
        (Xᵀ * X)⁻¹ + glsMatrix X 1 * (V - 1) * (glsMatrix X 1)ᵀ ∧
      (glsMatrix X 1 * V * (glsMatrix X 1)ᵀ - (Xᵀ * V⁻¹ * X)⁻¹).PosSemidef := by
  have h1 : (1 : Matrix n n ℝ).PosDef := Matrix.PosDef.one
  refine ⟨by simp [glsMatrix], ?_, (wls_mul_mul_transpose_eq_gls_add hV h1 hX).2.1⟩
  have := wls_mul_mul_transpose_eq h1 hX V
  simpa using this

section Model

variable {Ω : Type*} [MeasurableSpace Ω] {P : (p → ℝ) → Measure Ω} {Y : n → Ω → ℝ}

/-- **The working estimate is unbiased** in the linear model, whatever the true covariance. -/
theorem integral_wls (h : IsLinearModel n P Y X V) (hD : D.PosDef)
    (hX : Function.Injective X.mulVec) (β : p → ℝ) (k : p) :
    ∫ ω, glsEstimate X D (fun i => Y i ω) k ∂P β = β k :=
  (h.integral_mulVec_eq_iff _).2 (glsMatrix_mul_self hD hX) β k

/-- **The covariance of the working estimate** in the linear model with covariance `V`: the
naive variance `(Xᵀ D⁻¹ X)⁻¹` plus `A_D (V - D) A_Dᵀ`. -/
theorem covMatrix_wls (h : IsLinearModel n P Y X V) (hD : D.PosDef)
    (hX : Function.Injective X.mulVec) (β : p → ℝ) :
    covMatrix (P β) (fun k ω => glsEstimate X D (fun i => Y i ω) k) =
      (Xᵀ * D⁻¹ * X)⁻¹ + glsMatrix X D * (V - D) * (glsMatrix X D)ᵀ := by
  rw [show (fun k ω => glsEstimate X D (fun i => Y i ω) k) =
    fun k ω => (glsMatrix X D *ᵥ fun i => Y i ω) k from rfl, h.covMatrix_mulVec,
    wls_mul_mul_transpose_eq hD hX]

end Model

/-! ### Nested mean structures -/

omit [DecidableEq p] in
/-- **Nested linear models.** If the design `X₁` is `X₂ A`, the objective of the larger model at
its generalized least squares estimate is at most the objective of the nested model at any
parameter. -/
theorem glsObjective_le_of_nested {q : Type*} [Fintype q] [DecidableEq q] {X₁ : Matrix n p ℝ}
    {X₂ : Matrix n q ℝ} {A : Matrix q p ℝ} (hA : X₁ = X₂ * A) (hV : V.PosDef)
    (hX₂ : Function.Injective X₂.mulVec) (y : n → ℝ) (β : p → ℝ) :
    glsObjective X₂ V y (glsEstimate X₂ V y) ≤ glsObjective X₁ V y β := by
  have h := (glsObjective_glsEstimate_le hV hX₂ y (A *ᵥ β)).1
  have e : glsObjective X₂ V y (A *ᵥ β) = glsObjective X₁ V y β := by
    simp only [glsObjective, mulVec_mulVec, hA]
  exact h.trans e.le

variable {K I B : Type*}

/-- Model 1: mean constant over time, `m k i = μ + δ k`. -/
def IsConstantCourse (m : K → I → ℝ) : Prop := ∃ (μ : ℝ) (δ : K → ℝ), ∀ k i, m k i = μ + δ k

/-- Model 2: unconstrained baseline course, effects constant over time, `m k i = μ i + δ k`. -/
def IsAdditiveCourse (m : K → I → ℝ) : Prop :=
  ∃ (μ : I → ℝ) (δ : K → ℝ), ∀ k i, m k i = μ i + δ k

/-- Model 4: effects that vary between bins `b i` of time points, `m k i = μ i + δ k (b i)`. -/
def IsBinnedCourse (b : I → B) (m : K → I → ℝ) : Prop :=
  ∃ (μ : I → ℝ) (δ : K → B → ℝ), ∀ k i, m k i = μ i + δ k (b i)

theorem isAdditiveCourse_of_isConstantCourse {m : K → I → ℝ} (h : IsConstantCourse m) :
    IsAdditiveCourse m := by
  obtain ⟨μ, δ, h⟩ := h
  exact ⟨fun _ => μ, δ, h⟩

theorem isBinnedCourse_of_isAdditiveCourse (b : I → B) {m : K → I → ℝ}
    (h : IsAdditiveCourse m) : IsBinnedCourse b m := by
  obtain ⟨μ, δ, h⟩ := h
  exact ⟨μ, fun k _ => δ k, h⟩

/-- **Model 4 characterized.** The mean array has bin-specific effects iff every interaction
contrast `m k i - m k' i - m k i' + m k' i'` between two time points of the same bin vanishes. -/
theorem isBinnedCourse_iff [Nonempty K] [Nonempty I] (b : I → B) (m : K → I → ℝ) :
    IsBinnedCourse b m ↔
      ∀ k k' i i', b i = b i' → m k i - m k' i - m k i' + m k' i' = 0 := by
  classical
  constructor
  · rintro ⟨μ, δ, h⟩ k k' i i' hb
    rw [h, h, h, h, hb]; ring
  · intro h
    obtain ⟨k₀⟩ := ‹Nonempty K›
    refine ⟨fun i => m k₀ i, fun k c => m k (Function.invFun b c) - m k₀ (Function.invFun b c),
      fun k i => ?_⟩
    have hr : b (Function.invFun b (b i)) = b i := Function.invFun_eq ⟨i, rfl⟩
    linarith [h k k₀ i (Function.invFun b (b i)) hr.symm]

/-! ### Consistency at each time point -/

/-- **Consistency of averaged effects.** If the contrasts at each time point are consistent,
every weighted combination over time points is consistent. -/
theorem isConsistent_weighted_sum {T : Type*} (s : Finset T) (w : T → ℝ) {e : T → K → K → ℝ}
    (he : ∀ t ∈ s, IsConsistent (e t)) : IsConsistent (∑ t ∈ s, w t • e t) := by
  have : ∑ t ∈ s, w t • e t ∈ consistentContrasts K :=
    Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ (he t ht)
  exact this

/-- **The converse fails**: an inconsistency `ω` on one comparison at the first time point and
`-ω` at the second averages out. -/
theorem consistent_average_not_pointwise :
    let e : Fin 2 → Fin 3 → Fin 3 → ℝ := fun t a b =>
      (if t = 0 then 1 else -1) *
        ((if a = 0 ∧ b = 1 then 1 else 0) - (if a = 1 ∧ b = 0 then 1 else 0))
    IsConsistent (∑ t, (1 / 2 : ℝ) • e t) ∧ ¬ IsConsistent (e 0) := by
  intro e
  constructor
  · have h0 : ∑ t, (1 / 2 : ℝ) • e t = 0 := by
      funext a b
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
      simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Pi.zero_apply]
      ring
    rw [h0]
    intro a b c
    simp
  · intro h
    have := h 0 1 2
    simp [e] at this

end RepeatedMeasures

end NetworkMetaAnalysis

end CausalInference
