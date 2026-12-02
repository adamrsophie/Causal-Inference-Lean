/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ComponentAdditivity

/-!
# Component network meta-analysis: interactions

An **interaction model** adds columns to the combination matrix: with interaction columns `D`
(treatments by interactions) the combination matrix is `[C D]` (`Matrix.fromCols C D`), and the
model is the component model of `[C D]`, so the identification results of
`ComponentIdentification.lean` and the estimation results of `ComponentEstimation.lean` apply to it
unchanged. The usual interaction column of components `c` and `c'` is the product
`C_{kc} C_{kc'}` (`interactionColumn`).

**Nesting.** The column spaces are nested: additive `⊆` interaction `⊆` standard
(`range_componentDesign_le_fromCols`, `range_componentDesign_le`). When the combination matrix is
onto, as for the **full interaction model** `[C 1]` with one interaction parameter per treatment,
the column space is that of the standard model (`range_componentDesign_eq_of_surjective`,
`range_componentDesign_fromCols_one`). Two designs of full column rank, each a linear transform of
the other, have the same Q statistic (`networkQ_eq_of_mul_of_mul`), so a component model of full
column rank whose component shift has a right inverse fits exactly as the standard model
(`networkQ_componentDesign_eq_reducedDesign`).

**Identification with interactions.** An interaction column that takes the same value at the two
treatments of every comparison, for example because no study contains a treatment with both
components, gives an interaction effect that is not estimable (`not_isEstimable_interaction`).
When every treatment containing `c'` also contains `c`, the interaction column of `c` and `c'`
equals the column of `c'` (`interactionColumn_eq_of_imp`), and the effect of `c'` and the
interaction effect are not separately identified (`exists_ne_interaction_of_imp`).

## Main definitions

* `interactionColumn`: the product column of two components.

## Main results

* `range_componentDesign_le_fromCols`, `range_componentDesign_eq_of_surjective`,
  `range_componentDesign_fromCols_one`.
* `networkQ_eq_of_mul_of_mul`, `networkQ_componentDesign_eq_reducedDesign`.
* `not_isEstimable_interaction`, `interactionColumn_eq_of_imp`, `exists_ne_interaction_of_imp`.

## References

* G. Rücker, M. Petropoulou and G. Schwarzer, *Network meta-analysis of multicomponent
  interventions*, Biometrical Journal 62 (2020).
* M. Petropoulou, G. Rücker, S. Weibel, P. Kranke and G. Schwarzer, *Model selection for
  component network meta-analysis in connected and disconnected networks: a simulation study*,
  BMC Medical Research Methodology 23 (2023).
* A. A. Veroniki, D. M. Wolfe, B. Hutton, G. Schwarzer, D. I. McIsaac, S. E. Straus, D. Jackson
  and A. C. Tricco, *Analysing complex interventions using component network meta-analysis*,
  BMJ 393 (2026).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix

variable {E K Comp I : Type*} [Fintype K] [DecidableEq K] [Fintype Comp] [Fintype I]

/-- The **interaction column** of components `c` and `c'`: the product `C_{kc} C_{kc'}`. -/
def interactionColumn (C : Matrix K Comp ℝ) (c c' : Comp) : K → ℝ :=
  fun k => C k c * C k c'

/-! ### Nesting of the column spaces -/

/-- **The additive model is nested in the interaction model.** -/
theorem range_componentDesign_le_fromCols (tail head : E → K) (C : Matrix K Comp ℝ)
    (D : Matrix K I ℝ) :
    LinearMap.range (componentDesign tail head C).mulVecLin ≤
      LinearMap.range (componentDesign tail head (fromCols C D)).mulVecLin := by
  rintro _ ⟨γ, rfl⟩
  refine ⟨Sum.elim γ 0, ?_⟩
  simp only [mulVecLin_apply, componentDesign_mulVec, fromCols_mulVec_sumElim, mulVec_zero,
    add_zero]

omit [Fintype I] in
/-- **A combination matrix that is onto gives the standard model**: the column space of `B C` is
that of `B`. -/
theorem range_componentDesign_eq_of_surjective (tail head : E → K)
    {C : Matrix K Comp ℝ} (hC : Function.Surjective C.mulVec) :
    LinearMap.range (componentDesign tail head C).mulVecLin =
      LinearMap.range (incidenceMatrix tail head).mulVecLin := by
  refine le_antisymm (range_componentDesign_le tail head C) ?_
  rintro _ ⟨θ, rfl⟩
  obtain ⟨γ, hγ⟩ := hC θ
  exact ⟨γ, by rw [mulVecLin_apply, componentDesign_mulVec, hγ]; rfl⟩

omit [Fintype I] in
/-- **The full interaction model is the standard model**: with one interaction column per
treatment, the column space of `B [C 1]` is that of `B`. -/
theorem range_componentDesign_fromCols_one (tail head : E → K) (C : Matrix K Comp ℝ) :
    LinearMap.range (componentDesign tail head (fromCols C (1 : Matrix K K ℝ))).mulVecLin =
      LinearMap.range (incidenceMatrix tail head).mulVecLin := by
  refine range_componentDesign_eq_of_surjective tail head (fun θ => ⟨Sum.elim 0 θ, ?_⟩)
  rw [fromCols_mulVec_sumElim, mulVec_zero, one_mulVec, zero_add]

/-! ### Models with the same column space fit equally well -/

section Equal

variable {n p q : Type*} [Fintype n] [Fintype p] [Fintype q] [DecidableEq n] [DecidableEq p]
  [DecidableEq q] {V : Matrix n n ℝ} {X₁ : Matrix n p ℝ} {X₂ : Matrix n q ℝ}

/-- **Designs with the same column space have the same Q statistic**: if `X₁ = X₂ M` and
`X₂ = X₁ N` with both designs of full column rank, then `Q₁ = Q₂`. -/
theorem networkQ_eq_of_mul_of_mul (hV : V.PosDef) (hX₁ : Function.Injective X₁.mulVec)
    (hX₂ : Function.Injective X₂.mulVec) {M : Matrix q p ℝ} {N : Matrix p q ℝ}
    (hM : X₁ = X₂ * M) (hN : X₂ = X₁ * N) (y : n → ℝ) :
    networkQ X₁ V y = networkQ X₂ V y :=
  le_antisymm (networkQ_le_of_mul hV hX₁ hN y) (networkQ_le_of_mul hV hX₂ hM y)

end Equal

omit [Fintype I] in
/-- **A component model that reparametrizes the standard model fits as the standard model**: in a
connected network, if the additive design has full column rank and the component shift has a right
inverse, the Q statistic of the component model is that of the standard model. -/
theorem networkQ_componentDesign_eq_reducedDesign [Fintype E] [DecidableEq E] [DecidableEq Comp]
    {tail head : E → K} {C : Matrix K Comp ℝ} {V : Matrix E E ℝ} (hV : V.PosDef)
    (hG : (comparisonGraph tail head).Connected) (r : K)
    (hX : Function.Injective (componentDesign tail head C).mulVec)
    {N : Matrix Comp {k // k ≠ r} ℝ} (hN : componentShift r C * N = 1) (y : E → ℝ) :
    networkQ (componentDesign tail head C) V y = networkQ (reducedDesign tail head r) V y := by
  refine networkQ_eq_of_mul_of_mul hV hX ((reducedDesign_injective_iff tail head r).2 hG)
    (componentDesign_eq_reducedDesign_mul tail head r C) (N := N) ?_ y
  rw [componentDesign_eq_reducedDesign_mul tail head r C, Matrix.mul_assoc, hN, Matrix.mul_one]

/-! ### Identification of interaction effects -/

omit [Fintype Comp] [Fintype I] in
/-- **An interaction absent from the comparisons is not estimable**: if interaction column `i`
takes the same value at the two treatments of every comparison, the interaction effect `γ_i` is
not estimable in the interaction model. -/
theorem not_isEstimable_interaction [Fintype E] [Finite Comp] [Finite I] [DecidableEq Comp]
    [DecidableEq I] (tail head : E → K) (C : Matrix K Comp ℝ) {D : Matrix K I ℝ} {i : I}
    (h : ∀ e, D (head e) i = D (tail e) i) :
    ¬ IsLinearEstimable (componentDesign tail head (fromCols C D)) (Pi.single (Sum.inr i) 1) := by
  have := Fintype.ofFinite Comp
  have := Fintype.ofFinite I
  rw [isEstimable_iff_forall_mulVec_eq_zero]
  intro hall
  have hzero : componentDesign tail head (fromCols C D) *ᵥ Pi.single (Sum.inr i) 1 = 0 := by
    funext e
    rw [componentDesign_mulVec_apply, mulVec_single_one]
    simp [h e]
  have := hall _ hzero
  simp at this

omit [Fintype K] [DecidableEq K] [Fintype Comp] in
/-- If every treatment containing `c'` also contains `c`, the interaction column of `c` and `c'`
is the column of `c'`. -/
theorem interactionColumn_eq_of_imp {C : Matrix K Comp ℝ} {c c' : Comp}
    (h : ∀ k, C k c' ≠ 0 → C k c = 1) (k : K) : interactionColumn C c c' k = C k c' := by
  by_cases hk : C k c' = 0
  · rw [interactionColumn, hk, mul_zero]
  · rw [interactionColumn, h k hk, one_mul]

omit [Fintype I] in
/-- **The interaction of a component that always accompanies another is not identified**: if every
treatment containing `c'` also contains `c`, then in the model with the interaction column of `c`
and `c'` there are effects with the same mean vector and different effects of `c'`. -/
theorem exists_ne_interaction_of_imp (tail head : E → K) {C : Matrix K Comp ℝ} {c c' : Comp}
    (h : ∀ k, C k c' ≠ 0 → C k c = 1)
    (γ : Comp ⊕ Unit → ℝ) :
    ∃ γ', componentDesign tail head
        (fromCols C (Matrix.of fun k (_ : Unit) => interactionColumn C c c' k)) *ᵥ γ' =
        componentDesign tail head
          (fromCols C (Matrix.of fun k (_ : Unit) => interactionColumn C c c' k)) *ᵥ γ ∧
      γ' (Sum.inl c') ≠ γ (Sum.inl c') :=
  exists_ne_of_col_eq tail head (c := Sum.inl c') (c' := Sum.inr ()) Sum.inl_ne_inr
    (fun k => by simp [interactionColumn_eq_of_imp h k]) γ

end NetworkMetaAnalysis

end CausalInference
