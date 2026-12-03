/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.Consistency

/-!
# Consistency of treatment by covariate interactions

In a network meta-regression with one covariate `x`, the effect of `b` relative to `a` at the
covariate value `x` is `d_ab + x β_ab` (`effectAt`), with main effects `d` and interactions `β`.
Donegan, Welton, Tudur Smith, D'Alessandro and S. Dias ask whether the network is consistent at
every covariate value, and at which values it is consistent.

* **Consistency at every covariate value** holds exactly when both the main effects and the
  interactions are consistent (`isConsistent_effectAt_iff`).
* **Inconsistent interactions**: then the network is consistent at no more than one covariate
  value (`subsingleton_consistentSet`); with consistent interactions it is consistent at every
  value or at none (`consistentSet_eq_univ_or_eq_empty`).
* **One loop**: for three treatments with antisymmetric main effects and interactions, the loop
  inconsistency `w(x) = (d_XY + d_YZ - d_XZ) + x (β_XY + β_YZ - β_XZ)` (direct `d_YZ` minus
  indirect `d_XZ - d_XY`) is affine in `x` (`loopInconsistency_effectAt`), and the network is
  consistent at `x` exactly when `w(x) = 0` (`isConsistent_iff_loopInconsistency`). If the
  interactions are inconsistent, `Δβ ≠ 0`, the network is consistent at exactly one covariate
  value, `x* = -Δd / Δβ` (`consistentSet_triangle`).
* **Several loops**: the hypothesis of a single loop cannot be dropped. With four treatments the
  two loops may balance at different covariate values, and then the network is consistent at no
  covariate value (`consistentSet_fourTreatment_eq_empty`).
* **Counting the equations**: consistency at every covariate value is `2 C(T - 1, 2)`
  independent linear equations on the pairs of antisymmetric families
  (`finrank_consistent_prod_add`), twice the count `C(T - 1, 2)` of
  `NetworkMetaAnalysis.consistentContrasts_loop_count`.

## Main definitions

* `effectAt`, `loopInconsistency`, `fourTreatmentMain`, `fourTreatmentInteraction`.

## Main results

* `isConsistent_effectAt_iff`, `subsingleton_consistentSet`,
  `consistentSet_eq_univ_or_eq_empty`.
* `loopInconsistency_effectAt`, `isConsistent_iff_loopInconsistency`, `consistentSet_triangle`.
* `consistentSet_fourTreatment_eq_empty`, `finrank_consistent_prod_add`.

## References

* S. Donegan, N. J. Welton, C. Tudur Smith, U. D'Alessandro and S. Dias, *Network meta-analysis
  including treatment by covariate interactions: consistency can vary across covariate values*,
  Research Synthesis Methods 8 (2017) 485 to 495.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaRegression

open NetworkMetaAnalysis

section General

variable {K : Type*}

/-- The **relative effect at the covariate value `x`**: `d_ab + x β_ab`, with main effects `d` and
treatment by covariate interactions `β`. -/
def effectAt (d β : K → K → ℝ) (x : ℝ) : K → K → ℝ := fun a b => d a b + x * β a b

theorem effectAt_eq_add_smul (d β : K → K → ℝ) (x : ℝ) : effectAt d β x = d + x • β := rfl

/-- **Consistency at every covariate value**: the effects `d + x β` are consistent for every `x`
exactly when the main effects and the interactions are both consistent. -/
theorem isConsistent_effectAt_iff {d β : K → K → ℝ} :
    (∀ x, IsConsistent (effectAt d β x)) ↔ IsConsistent d ∧ IsConsistent β := by
  constructor
  · intro h
    have h0 : d ∈ consistentContrasts K := by
      have := h 0
      rwa [effectAt_eq_add_smul, zero_smul, add_zero] at this
    have h1 : d + β ∈ consistentContrasts K := by
      have := h 1
      rwa [effectAt_eq_add_smul, one_smul] at this
    refine ⟨h0, ?_⟩
    have := (consistentContrasts K).sub_mem h1 h0
    rwa [add_sub_cancel_left] at this
  · rintro ⟨hd, hβ⟩ x
    rw [effectAt_eq_add_smul]
    exact (consistentContrasts K).add_mem hd ((consistentContrasts K).smul_mem x hβ)

/-- **Inconsistent interactions leave at most one consistent covariate value**: if `β` is not
consistent, the set of `x` at which `d + x β` is consistent has at most one element. -/
theorem subsingleton_consistentSet {d β : K → K → ℝ} (hβ : ¬ IsConsistent β) :
    {x : ℝ | IsConsistent (effectAt d β x)}.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  apply hβ
  have hsub := (consistentContrasts K).sub_mem
    (show effectAt d β x ∈ consistentContrasts K from hx)
    (show effectAt d β y ∈ consistentContrasts K from hy)
  rw [effectAt_eq_add_smul, effectAt_eq_add_smul, add_sub_add_left_eq_sub, ← sub_smul] at hsub
  have := (consistentContrasts K).smul_mem (x - y)⁻¹ hsub
  rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hxy), one_smul] at this

/-- **Consistent interactions**: if `β` is consistent, the network is consistent at every
covariate value (when `d` is consistent) or at none. -/
theorem consistentSet_eq_univ_or_eq_empty {d β : K → K → ℝ} (hβ : IsConsistent β) :
    {x : ℝ | IsConsistent (effectAt d β x)} = Set.univ ∨
      {x : ℝ | IsConsistent (effectAt d β x)} = ∅ := by
  by_cases hd : IsConsistent d
  · exact Or.inl (Set.eq_univ_of_forall fun x => isConsistent_effectAt_iff.2 ⟨hd, hβ⟩ x)
  · refine Or.inr (Set.eq_empty_of_forall_notMem fun x hx => hd ?_)
    have hsub := (consistentContrasts K).sub_mem
      (show effectAt d β x ∈ consistentContrasts K from hx)
      ((consistentContrasts K).smul_mem x hβ)
    rwa [effectAt_eq_add_smul, add_sub_cancel_right] at hsub

/-- **Counting the equations**: the pairs `(d, β)` of consistent families have dimension
`2 (T - 1)`, the pairs of antisymmetric families have dimension `2 C(T, 2)`, and the difference is
`2 C(T - 1, 2)`: consistency at every covariate value is `2 C(T - 1, 2)` independent linear
equations. -/
theorem finrank_consistent_prod_add [Fintype K] [LinearOrder K] (r : K) :
    Module.finrank ℝ (consistentContrasts K × consistentContrasts K) +
        2 * (Fintype.card K - 1).choose 2 =
      Module.finrank ℝ (antisymmetricContrasts K × antisymmetricContrasts K) := by
  obtain ⟨_, h⟩ := consistentContrasts_loop_count (K := K) r
  rw [Module.finrank_prod, Module.finrank_prod, h]
  ring

end General

section Triangle

/-- The **loop inconsistency** of three treatments `X = 0`, `Y = 1`, `Z = 2`: the direct effect
`e_YZ` minus the indirect comparison `e_XZ - e_XY`. -/
def loopInconsistency (e : Fin 3 → Fin 3 → ℝ) : ℝ := e 0 1 + e 1 2 - e 0 2

/-- **The loop inconsistency is affine in the covariate**:
`w(x) = (d_XY + d_YZ - d_XZ) + x (β_XY + β_YZ - β_XZ)`. -/
theorem loopInconsistency_effectAt (d β : Fin 3 → Fin 3 → ℝ) (x : ℝ) :
    loopInconsistency (effectAt d β x) = loopInconsistency d + x * loopInconsistency β := by
  simp only [loopInconsistency, effectAt]
  ring

/-- **One loop**: an antisymmetric family on three treatments is consistent exactly when its
loop inconsistency is `0`. -/
theorem isConsistent_iff_loopInconsistency {e : Fin 3 → Fin 3 → ℝ}
    (he : e ∈ antisymmetricContrasts (Fin 3)) :
    IsConsistent e ↔ loopInconsistency e = 0 := by
  have ha := mem_antisymmetricContrasts.1 he
  have h00 : e 0 0 = 0 := by linarith [ha 0 0]
  have h11 : e 1 1 = 0 := by linarith [ha 1 1]
  have h22 : e 2 2 = 0 := by linarith [ha 2 2]
  have h10 := ha 0 1
  have h20 := ha 0 2
  have h21 := ha 1 2
  constructor
  · intro h
    have := (isConsistent_iff_add.1 h) 0 1 2
    simp only [loopInconsistency]
    linarith
  · intro h
    simp only [loopInconsistency] at h
    refine isConsistent_iff_add.2 fun a b c => ?_
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp <;> linarith

/-- **One loop with inconsistent interactions**: for antisymmetric main effects and interactions
on three treatments with `Δβ = β_XY + β_YZ - β_XZ ≠ 0`, the network is consistent at exactly one
covariate value, `x* = -Δd / Δβ`, with `Δd = d_XY + d_YZ - d_XZ`. -/
theorem consistentSet_triangle {d β : Fin 3 → Fin 3 → ℝ}
    (hd : d ∈ antisymmetricContrasts (Fin 3)) (hβ : β ∈ antisymmetricContrasts (Fin 3))
    (hω : loopInconsistency β ≠ 0) :
    {x : ℝ | IsConsistent (effectAt d β x)} =
      {-loopInconsistency d / loopInconsistency β} := by
  have hmem : ∀ x, effectAt d β x ∈ antisymmetricContrasts (Fin 3) := fun x => by
    rw [effectAt_eq_add_smul]
    exact (antisymmetricContrasts (Fin 3)).add_mem hd
      ((antisymmetricContrasts (Fin 3)).smul_mem x hβ)
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
    isConsistent_iff_loopInconsistency (hmem x), loopInconsistency_effectAt]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

end Triangle

section FourTreatments

/-- Main effects on four treatments: `d₁₃ = d₂₃ = 1` and `d_ab = 0` for the other pairs
`a < b`, extended antisymmetrically. -/
def fourTreatmentMain : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, -1, -1, 0]]

/-- Interactions on four treatments: `β₁₂ = β₁₃ = 1` and `β_ab = 0` for the other pairs `a < b`,
extended antisymmetrically. -/
def fourTreatmentInteraction : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 0, 0], ![0, 0, 1, 1], ![0, -1, 0, 0], ![0, -1, 0, 0]]

/-- **Several loops: no consistent covariate value.** The loop `0, 1, 2` balances only at `x = 0`
and the loop `0, 1, 3` only at `x = -1`, so the network is consistent at no covariate value,
although the interactions are inconsistent. -/
theorem consistentSet_fourTreatment_eq_empty :
    ¬ IsConsistent fourTreatmentInteraction ∧
      {x : ℝ | IsConsistent (effectAt fourTreatmentMain fourTreatmentInteraction x)} = ∅ := by
  refine ⟨fun h => ?_, Set.eq_empty_of_forall_notMem fun x hx => ?_⟩
  · have := (isConsistent_iff_add.1 h) 0 1 2
    simp [fourTreatmentInteraction] at this
  · have h1 := (isConsistent_iff_add.1 hx) 0 1 2
    have h2 := (isConsistent_iff_add.1 hx) 0 1 3
    simp [effectAt, fourTreatmentMain, fourTreatmentInteraction] at h1 h2
    linarith

end FourTreatments

end NetworkMetaRegression

end CausalInference
