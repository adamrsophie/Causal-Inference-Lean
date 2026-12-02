/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.GaussMarkov

/-!
# Component network meta-analysis: the additive model

A network of comparisons `e` of treatments `tail e` and `head e` has the signed incidence matrix
`B` (`incidenceMatrix`). Each treatment `k` is a combination of components: row `k` of the
**combination matrix** `C` gives the amount of each component in treatment `k` (an entry `1`
when the component is present, `0` when not). The **additive component model** takes the
treatment levels `θ = C γ` for a vector `γ` of component effects, so the mean of comparison `e`
is `(C γ)_{head e} - (C γ)_{tail e}` (`componentDesign_mulVec_apply`), with design
`X_a = B C` (`componentDesign`).

The additive model is a submodel of the standard model of `NetworkModel.lean`: with a reference
treatment `r`, `X_a = X_red M` for the reduced design `X_red` and the matrix
`M_{kc} = C_{kc} - C_{rc}` (`componentDesign_eq_reducedDesign_mul`), so the column space of
`X_a` lies in that of the standard model (`range_componentDesign_le`), which is the column space of
`B` (`range_reducedDesign`). The relative effect of `b` against `a` under additivity is the linear
function `(C_b - C_a) · γ` of the component effects (`treatmentContrast_dotProduct`).

## Main definitions

* `componentDesign`: the design `B C` of the additive component model.
* `componentShift`: the matrix `M` with `X_a = X_red M`.
* `treatmentContrast`: the row `C_b - C_a` of a relative effect.

## Main results

* `componentDesign_mulVec`, `componentDesign_mulVec_apply`.
* `componentShift_mulVec`, `padReference_componentShift_mulVec`,
  `componentDesign_eq_reducedDesign_mul`.
* `range_reducedDesign`, `range_componentDesign_le`.
* `treatmentContrast_dotProduct`, `componentDesign_mulVec_eq_treatmentContrast`.

## References

* N. J. Welton, D. M. Caldwell, E. Adamopoulos and K. Vedhara, *Mixed treatment comparison
  meta-analysis of complex interventions: psychological interventions in coronary heart
  disease*, American Journal of Epidemiology 169 (2009).
* G. Rücker, M. Petropoulou and G. Schwarzer, *Network meta-analysis of multicomponent
  interventions*, Biometrical Journal 62 (2020).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix

variable {E K Comp : Type*} [Fintype K] [DecidableEq K]

/-- The **design of the additive component model**: `X_a = B C` for the signed incidence matrix
`B` of the network and the combination matrix `C` (treatments by components). -/
def componentDesign (tail head : E → K) (C : Matrix K Comp ℝ) : Matrix E Comp ℝ :=
  incidenceMatrix tail head * C

section Basic

variable [Fintype Comp]

theorem componentDesign_mulVec (tail head : E → K) (C : Matrix K Comp ℝ) (γ : Comp → ℝ) :
    componentDesign tail head C *ᵥ γ = incidenceMatrix tail head *ᵥ (C *ᵥ γ) := by
  rw [componentDesign, mulVec_mulVec]

/-- The mean of comparison `e` in the additive model is the difference of the additive treatment
levels `(C γ)_{head e} - (C γ)_{tail e}`. -/
theorem componentDesign_mulVec_apply (tail head : E → K) (C : Matrix K Comp ℝ) (γ : Comp → ℝ)
    (e : E) :
    (componentDesign tail head C *ᵥ γ) e = (C *ᵥ γ) (head e) - (C *ᵥ γ) (tail e) := by
  rw [componentDesign_mulVec, incidenceMatrix_mulVec]

/-- The **row of the relative effect** of treatment `b` against treatment `a` in component
coordinates: `C_b - C_a`. -/
def treatmentContrast (C : Matrix K Comp ℝ) (a b : K) : Comp → ℝ :=
  fun c => C b c - C a c

omit [Fintype K] [DecidableEq K] in
/-- Under additivity the relative effect of `b` against `a` is the linear function
`(C_b - C_a) · γ` of the component effects. -/
theorem treatmentContrast_dotProduct (C : Matrix K Comp ℝ) (a b : K) (γ : Comp → ℝ) :
    treatmentContrast C a b ⬝ᵥ γ = (C *ᵥ γ) b - (C *ᵥ γ) a := by
  simp [treatmentContrast, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- Row `e` of the additive design is the row of the relative effect of `head e` against
`tail e`. -/
theorem componentDesign_mulVec_eq_treatmentContrast (tail head : E → K) (C : Matrix K Comp ℝ)
    (γ : Comp → ℝ) (e : E) :
    (componentDesign tail head C *ᵥ γ) e = treatmentContrast C (tail e) (head e) ⬝ᵥ γ := by
  rw [componentDesign_mulVec_apply, treatmentContrast_dotProduct]

/-- The **component shift** with reference treatment `r`: `M_{kc} = C_{kc} - C_{rc}` for
`k ≠ r`. It maps component effects to the basic parameters `θ_k - θ_r` of the additive levels
`θ = C γ`. -/
def componentShift (r : K) (C : Matrix K Comp ℝ) : Matrix {k // k ≠ r} Comp ℝ :=
  Matrix.of fun k c => C k.1 c - C r c

omit [Fintype K] [DecidableEq K] in
theorem componentShift_mulVec (r : K) (C : Matrix K Comp ℝ) (γ : Comp → ℝ) (k : {k // k ≠ r}) :
    (componentShift r C *ᵥ γ) k = (C *ᵥ γ) k.1 - (C *ᵥ γ) r := by
  simp [componentShift, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

omit [Fintype K] in
/-- The padded basic parameters of the additive levels are the levels minus the level of the
reference. -/
theorem padReference_componentShift_mulVec (r : K) (C : Matrix K Comp ℝ) (γ : Comp → ℝ) :
    padReference r (componentShift r C *ᵥ γ) = fun k => (C *ᵥ γ) k - (C *ᵥ γ) r := by
  funext k
  by_cases h : k = r
  · subst h; simp
  · rw [padReference_of_ne h, componentShift_mulVec]

theorem componentDesign_mulVec_eq_reducedDesign (tail head : E → K) (r : K)
    (C : Matrix K Comp ℝ) (γ : Comp → ℝ) :
    componentDesign tail head C *ᵥ γ = reducedDesign tail head r *ᵥ (componentShift r C *ᵥ γ) := by
  funext e
  rw [componentDesign_mulVec_apply, reducedDesign_mulVec_apply,
    padReference_componentShift_mulVec]
  ring

omit [Fintype Comp] in
/-- **The additive model is a submodel of the standard model**: `X_a = X_red M` for the reduced
design `X_red` with reference `r` and the component shift `M`. -/
theorem componentDesign_eq_reducedDesign_mul [Finite Comp] (tail head : E → K) (r : K)
    (C : Matrix K Comp ℝ) :
    componentDesign tail head C = reducedDesign tail head r * componentShift r C := by
  classical
  have := Fintype.ofFinite Comp
  ext e c
  have h := congrFun (componentDesign_mulVec_eq_reducedDesign tail head r C (Pi.single c 1)) e
  rwa [mulVec_mulVec, mulVec_single_one, mulVec_single_one] at h

end Basic

/-- **The column space of the standard model** is the column space of the incidence matrix: the
reduced design with any reference treatment spans the contrasts `B θ`. -/
theorem range_reducedDesign (tail head : E → K) (r : K) :
    LinearMap.range (reducedDesign tail head r).mulVecLin =
      LinearMap.range (incidenceMatrix tail head).mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨d, rfl⟩
    exact ⟨padReference r d, (reducedDesign_mulVec tail head r d).symm⟩
  · rintro _ ⟨θ, rfl⟩
    refine ⟨fun k => θ k.1 - θ r, ?_⟩
    funext e
    simp only [mulVecLin_apply]
    rw [reducedDesign_mulVec_apply, incidenceMatrix_mulVec]
    have hp : padReference r (fun k : {k // k ≠ r} => θ k.1 - θ r) = fun k => θ k - θ r := by
      funext k
      by_cases h : k = r
      · subst h; simp
      · rw [padReference_of_ne h]
    rw [hp]
    ring

/-- **The column space of the additive model lies in that of the standard model.** -/
theorem range_componentDesign_le [Fintype Comp] (tail head : E → K) (C : Matrix K Comp ℝ) :
    LinearMap.range (componentDesign tail head C).mulVecLin ≤
      LinearMap.range (incidenceMatrix tail head).mulVecLin := by
  rintro _ ⟨γ, rfl⟩
  exact ⟨C *ᵥ γ, (componentDesign_mulVec tail head C γ).symm⟩

end NetworkMetaAnalysis

end CausalInference
