/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelWaldConstraint

/-!
# Consistency of the Wald test of a linear constraint

Under a fixed alternative the Wald statistic in constraint form `GLM.constraintWald` diverges.
Let `β₀` be a root of the population score interior to `K`, the limit of the canonical fit, and
let `C β₀ ≠ 0`. Then:

* `W^C_n / n = (C β̂_n)ᵀ (C Âₙ(β̂_n)⁻¹ Cᵀ)⁻¹ (C β̂_n) → (C β₀)ᵀ (C A⁻¹ Cᵀ)⁻¹ (C β₀)` in probability
  (`GLM.tendstoInMeasure_constraintWald_div`), and the limit is positive
  (`GLM.quadForm_constraint_pos`);
* for every `M`, `P(W^C_n > M) → 1` (`GLM.withProbTendingToOne_lt_constraintWald`): the test that
  rejects for large values of `W^C_n` is consistent against every fixed alternative.

Only the consistency of the fit and of the empirical information is used: no model for the
response and no second moment of the response.

## Main results

* `GLM.quadForm_constraint_pos`, `GLM.tendstoInMeasure_constraintWald_div`.
* `GLM.withProbTendingToOne_lt_constraintWald`.

## References

* A. Wald (1943), *Tests of statistical hypotheses concerning several parameters when the number
  of observations is large*, Transactions of the American Mathematical Society 54.
* A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix ExpDispersion
open scoped ENNReal

variable {κ ρ : Type*} [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ]
  {Θ L : Set ℝ} {b : ℝ → ℝ} {K : Set (κ → ℝ)}

/-- **The limit of `W^C_n / n` is positive under an alternative**: for `A` positive definite,
`Cᵀ` injective and `C β ≠ 0`, `(C β)ᵀ (C A⁻¹ Cᵀ)⁻¹ (C β) > 0`. -/
theorem quadForm_constraint_pos {A : Matrix κ κ ℝ} (hA : A.PosDef) {C : Matrix ρ κ ℝ}
    (hC : Function.Injective Cᵀ.mulVec) {β : κ → ℝ} (hβ : C *ᵥ β ≠ 0) :
    0 < quadForm (C * A⁻¹ * Cᵀ)⁻¹ (WithLp.toLp 2 (C *ᵥ β)) := by
  have := (posDef_mul_inv_mul_transpose hA hC).inv.dotProduct_mulVec_pos hβ
  simpa [quadForm] using this

section Sample

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → (κ → ℝ) × ℝ}

omit [IsProbabilityMeasure P] in
/-- A constant sequence is bounded in probability. -/
theorem boundedInProbability_const_seq (a : ℝ) :
    BoundedInProbability P (fun (_ : ℕ) (_ : Ω) => a) := fun η _ =>
  ⟨|a| + 1, by positivity, Eventually.of_forall fun _ => by norm_num⟩

/-- **The normalized statistic converges in probability**: for an i.i.d. sample whose law
satisfies `FitRegular`, a root `β₀` of the population score interior to `K` and `Cᵀ` injective,
`W^C_n / n = (C β̂_n)ᵀ (C Âₙ(β̂_n)⁻¹ Cᵀ)⁻¹ (C β̂_n) → (C β₀)ᵀ (C A⁻¹ Cᵀ)⁻¹ (C β₀)` in probability,
with `A` the bread at `β₀`. -/
theorem tendstoInMeasure_constraintWald_div (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L) {β₀ : κ → ℝ} (hβ₀ : K ∈ 𝓝 β₀)
    (hscore : popScore (P.map (O 0)) b β₀ = 0) {C : Matrix ρ κ ℝ}
    (hC : Function.Injective Cᵀ.mulVec) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      quadForm (C * (Matrix.of (empiricalInfo b O n ω (canonicalFit b Θ K O n ω)))⁻¹ * Cᵀ)⁻¹
        (WithLp.toLp 2 (C *ᵥ canonicalFit b Θ K O n ω)) -
      quadForm (C * (glmBread (P.map (O 0)) b β₀)⁻¹ * Cᵀ)⁻¹ (WithLp.toLp 2 (C *ᵥ β₀)))
      atTop (fun _ => 0) := by
  have hβK : β₀ ∈ K := mem_of_mem_nhds hβ₀
  have hcons := tendstoInMeasure_canonicalFit hO h hβK hscore
  have hg : Continuous fun β : κ → ℝ => (WithLp.toLp 2 (C *ᵥ β) : EuclideanSpace ℝ ρ) :=
    (PiLp.continuous_toLp 2 _).comp (Continuous.matrix_mulVec continuous_const continuous_id)
  have hac : TendstoInMeasure P (fun (n : ℕ) ω =>
      (WithLp.toLp 2 (C *ᵥ canonicalFit b Θ K O n ω) : EuclideanSpace ℝ ρ) -
        WithLp.toLp 2 (C *ᵥ β₀)) atTop (fun _ => 0) := by
    have := (hcons.comp_continuousAt hg.continuousAt).sub
      (tendstoInMeasure_const (μ := P) (WithLp.toLp 2 (C *ᵥ β₀) : EuclideanSpace ℝ ρ))
    exact TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => rfl)
      (ae_of_all _ fun ω => by simp) this
  have hcb : BoundedInProbability P (fun (_ : ℕ) (_ : Ω) =>
      ‖(WithLp.toLp 2 (C *ᵥ β₀) : EuclideanSpace ℝ ρ)‖) := boundedInProbability_const_seq _
  have hinv := tendstoInMeasure_constraintGramInv hO h hβ₀ hscore hC
  exact tendstoInMeasure_quadForm_sub_quadForm hinv hac hcb

/-- **Consistency of the Wald test of a linear constraint.** For an i.i.d. sample whose law
satisfies `FitRegular`, a root `β₀` of the population score interior to `K`, `Cᵀ` injective and
the alternative `C β₀ ≠ 0`, for every `M` the statistic exceeds `M` with probability tending to
one: `P(W^C_n > M) → 1`. -/
theorem withProbTendingToOne_lt_constraintWald (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L) {β₀ : κ → ℝ} (hβ₀ : K ∈ 𝓝 β₀)
    (hscore : popScore (P.map (O 0)) b β₀ = 0) {C : Matrix ρ κ ℝ}
    (hC : Function.Injective Cᵀ.mulVec) (hH1 : C *ᵥ β₀ ≠ 0) (M : ℝ) :
    WithProbTendingToOne P (fun n => {ω | M < constraintWald b Θ K C O n ω}) := by
  have : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  have hβK : β₀ ∈ K := mem_of_mem_nhds hβ₀
  set q := quadForm (C * (glmBread (P.map (O 0)) b β₀)⁻¹ * Cᵀ)⁻¹ (WithLp.toLp 2 (C *ᵥ β₀))
    with hqdef
  have hq : 0 < q := quadForm_constraint_pos (h.posDef_glmBread hβK) hC hH1
  have hE := (tendstoInMeasure_constraintWald_div hO h hβ₀ hscore hC).withProbTendingToOne_dist_lt
    (half_pos hq)
  have hN : ∀ᶠ n : ℕ in atTop, M < n * (q / 2) := by
    have := tendsto_natCast_atTop_atTop.eventually_gt_atTop (M / (q / 2))
    filter_upwards [this] with n hn
    rwa [div_lt_iff₀ (half_pos hq)] at hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hN] with n hn
  refine measure_mono (Set.compl_subset_compl.2 fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
  have hlow := (abs_lt.1 hω).1
  rw [constraintWald_eq_mul]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end Sample

end GLM

end CausalInference
