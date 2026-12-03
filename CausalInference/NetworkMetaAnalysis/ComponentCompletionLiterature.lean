/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ComponentCaseStudies

/-!
# Component network meta-analysis: estimability in three published designs

**Two studies over `A, C, B + C, A + B`.** The additive design of the studies `A` against
`B + C` and `A + B` against `C` is `X_a = ((1, -1, -1), (1, 1, -1))`, with kernel spanned by
`(1, 0, 1)` and rank `2`. Besides `γ_A - γ_C`, the effect `γ_B` alone is estimable
(`twoStudy_isEstimable_B`), while `γ_B - γ_C` is not. Dropping the column of `C`, that is
setting `γ_C = 0`, leaves the invertible design `X_r = ((1, -1), (1, 1))`
(`twoStudy_restricted_design`); its solution `X_r⁻¹ y = ((y₁ + y₂) / 2, (y₂ - y₁) / 2)`
(`twoStudy_restricted_estimate`) has mean `X_r⁻¹ X_a γ = (γ_A - γ_C, γ_B)`
(`twoStudy_restricted_inv_mul`, `twoStudy_restricted_mean`). Its second coordinate is the mean
of `γ_B - γ_C` for every `γ` exactly when `γ_C = 0` (`twoStudy_restricted_mean_eq_iff`).

**Four components in three comparisons.** The design `((1, 0, 0, 0), (0, 0, 1, 0),
(1, 1, -1, -1))` has rank `3` (`fourComponent_rank`); `c · d` is estimable exactly when
`c₂ + c₄ = 0`, so `d₁`, `d₃` and `d₁ + d₂ - d₃ - d₄` are estimable and `d₂`, `d₄` and `d₂ - d₃`
are not (`fourComponent_estimability`). With data `y = (1, 1, 0)` and unit variances the normal
equations have the solutions `(1, t, 1, t)` for every `t` (`fourComponent_normal_solution`), and
every solution has `d₁ = 1`, `d₃ = 1` and `d₁ + d₂ - d₃ - d₄ = 0`
(`fourComponent_normal_eq_values`).

**Twelve treatments in ten studies.** For the design `cllDesign` over eight components and the
combination matrix `cllComb` of twelve treatments, exactly three of the eleven relative effects
against treatment `3` are estimable (`cll_card_isEstimable_reference`), among them that of
treatment `0` (`cll_isEstimable_reference_zero`); two components are not estimable and six are
(`cll_card_isEstimable_single`). Against component `1`, the contrasts of components `2`, `3`
and `6` are estimable and that of component `7` is not (`cll_isEstimable_component_sub`).

## Main results

* `twoStudy_isEstimable_B`, `twoStudy_restricted_design`, `twoStudy_restricted_estimate`,
  `twoStudy_restricted_inv_mul`, `twoStudy_restricted_mean`, `twoStudy_restricted_mean_eq_iff`.
* `fourComponent_rank`, `fourComponent_estimability`, `fourComponent_normal_solution`,
  `fourComponent_normal_eq_values`.
* `cll_card_isEstimable_reference`, `cll_isEstimable_reference_zero`,
  `cll_card_isEstimable_single`, `cll_isEstimable_component_sub`.

## References

* G. Rücker, M. Petropoulou and G. Schwarzer, *Network meta-analysis of multicomponent
  interventions*, Biometrical Journal 62 (2020), 808 to 821.
* O. Efthimiou, M. Seo, E. Karyotaki, P. Cuijpers, T. A. Furukawa, G. Schwarzer, G. Rücker and
  D. Mavridis, *Bayesian models for aggregate and individual patient data component network
  meta-analysis*, Statistics in Medicine 41 (2022), 2586 to 2601.
* A. Wigle, A. Béliveau, A. Nikolakopoulou and L. Lin, *Creating treatment and component
  hierarchies in component network meta-analysis*, arXiv 2605.15142 (2026).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix

/-! ### Two studies over `A, C, B + C, A + B` -/

/-- **The effect of `B` alone is estimable from the two studies.** -/
theorem twoStudy_isEstimable_B :
    IsLinearEstimable (componentDesign twoStudyTail twoStudyHead twoStudyComb) ![0, 1, 0] := by
  rw [isEstimable_iff_of_ker twoStudy_ker]
  simp [dotProduct, Fin.sum_univ_succ]

/-- The design with the column of `C` dropped. -/
theorem twoStudy_restricted_design :
    componentDesign twoStudyTail twoStudyHead twoStudyRestricted = !![1, -1; 1, 1] := by
  ext e c
  rw [componentDesign, Matrix.mul_apply]
  fin_cases e <;> fin_cases c <;>
    simp [incidenceMatrix, twoStudyTail, twoStudyHead, twoStudyRestricted, Fin.sum_univ_four]

/-- The inverse of the restricted design. -/
theorem twoStudy_restricted_inv :
    (!![1, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![1 / 2, 1 / 2; -1 / 2, 1 / 2] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num

/-- **The restricted estimates**: `X_r⁻¹ y = ((y₁ + y₂) / 2, (y₂ - y₁) / 2)`. -/
theorem twoStudy_restricted_estimate (y : Fin 2 → ℝ) :
    (!![1, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ y = ![(y 0 + y 1) / 2, (y 1 - y 0) / 2] := by
  rw [twoStudy_restricted_inv]
  funext i
  fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- **What the restricted estimates estimate**: `X_r⁻¹ X_a = ((1, 0, -1), (0, 1, 0))`. -/
theorem twoStudy_restricted_inv_mul :
    (!![1, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *
        componentDesign twoStudyTail twoStudyHead twoStudyComb = !![1, 0, -1; 0, 1, 0] := by
  rw [twoStudy_restricted_inv, twoStudy_design]
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num

/-- **The mean of the restricted estimates** under the additive model is `(γ_A - γ_C, γ_B)`. -/
theorem twoStudy_restricted_mean (γ : Fin 3 → ℝ) :
    (!![1, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ
        (componentDesign twoStudyTail twoStudyHead twoStudyComb *ᵥ γ) = ![γ 0 - γ 2, γ 1] := by
  rw [mulVec_mulVec, twoStudy_restricted_inv_mul]
  funext i
  fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · simp [mulVec, dotProduct, Fin.sum_univ_three]

/-- **The second restricted estimate targets `γ_B - γ_C` exactly when `γ_C = 0`.** -/
theorem twoStudy_restricted_mean_eq_iff (γ : Fin 3 → ℝ) :
    ((!![1, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ
        (componentDesign twoStudyTail twoStudyHead twoStudyComb *ᵥ γ)) 1 =
      ![0, 1, -1] ⬝ᵥ γ ↔ γ 2 = 0 := by
  rw [twoStudy_restricted_mean]
  simp [dotProduct, Fin.sum_univ_three]

/-! ### Four components in three comparisons -/

/-- **The design of four components in three comparisons has rank `3`.** -/
theorem fourComponent_rank :
    (componentDesign fourComponentTail fourComponentHead fourComponentComb).rank = 3 := by
  have := rank_add_one_of_ker (k := ![0, 1, 0, 1]) (by simp [funext_iff, Fin.forall_fin_succ])
    fourComponent_ker
  rw [Fintype.card_fin] at this
  omega

/-- **Estimability of the four component effects**: `c · d` is estimable exactly when
`c₂ + c₄ = 0`; in particular `d₁ + d₂ - d₃ - d₄` is estimable, while `d₄` and `d₂ - d₃` are
not. -/
theorem fourComponent_estimability :
    (∀ c : Fin 4 → ℝ, IsLinearEstimable
        (componentDesign fourComponentTail fourComponentHead fourComponentComb) c ↔
        c 1 + c 3 = 0) ∧
      IsLinearEstimable (componentDesign fourComponentTail fourComponentHead fourComponentComb)
        ![1, 1, -1, -1] ∧
      ¬ IsLinearEstimable (componentDesign fourComponentTail fourComponentHead fourComponentComb)
        ![0, 0, 0, 1] ∧
      ¬ IsLinearEstimable (componentDesign fourComponentTail fourComponentHead fourComponentComb)
        ![0, 1, -1, 0] := by
  have h : ∀ c : Fin 4 → ℝ, IsLinearEstimable
      (componentDesign fourComponentTail fourComponentHead fourComponentComb) c ↔
      c 1 + c 3 = 0 := fun c => by
    rw [isEstimable_iff_of_ker fourComponent_ker]
    simp [dotProduct, Fin.sum_univ_four]
  refine ⟨h, ?_, ?_, ?_⟩ <;> rw [h] <;> norm_num

/-- The weighted normal equations of the four component design with data `(1, 1, 0)` and unit
variances. -/
theorem fourComponent_normal_iff (b : Fin 4 → ℝ) :
    ((componentDesign fourComponentTail fourComponentHead fourComponentComb)ᵀ *
        (1 : Matrix (Fin 3) (Fin 3) ℝ) *
          componentDesign fourComponentTail fourComponentHead fourComponentComb) *ᵥ b =
        (componentDesign fourComponentTail fourComponentHead fourComponentComb)ᵀ *ᵥ
          ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 1, 0]) ↔
      2 * b 0 + b 1 - b 2 - b 3 = 1 ∧ b 0 + b 1 - b 2 - b 3 = 0 ∧
        -b 0 - b 1 + 2 * b 2 + b 3 = 1 := by
  rw [fourComponent_design, Matrix.mul_one, one_mulVec, ← mulVec_mulVec]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four] at h0 h1 h2
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four] <;> linarith

/-- **The normal equations have a line of solutions**: `(1, t, 1, t)` solves them for every `t`. -/
theorem fourComponent_normal_solution (t : ℝ) :
    ((componentDesign fourComponentTail fourComponentHead fourComponentComb)ᵀ *
        (1 : Matrix (Fin 3) (Fin 3) ℝ) *
          componentDesign fourComponentTail fourComponentHead fourComponentComb) *ᵥ ![1, t, 1, t] =
      (componentDesign fourComponentTail fourComponentHead fourComponentComb)ᵀ *ᵥ
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 1, 0]) := by
  rw [fourComponent_normal_iff]
  simp
  constructor <;> ring

/-- **The estimable effects at the data `(1, 1, 0)`**: every solution of the normal equations
has `d₁ = 1`, `d₃ = 1` and `d₁ + d₂ - d₃ - d₄ = 0`. -/
theorem fourComponent_normal_eq_values {b : Fin 4 → ℝ}
    (hb : ((componentDesign fourComponentTail fourComponentHead fourComponentComb)ᵀ *
        (1 : Matrix (Fin 3) (Fin 3) ℝ) *
          componentDesign fourComponentTail fourComponentHead fourComponentComb) *ᵥ b =
      (componentDesign fourComponentTail fourComponentHead fourComponentComb)ᵀ *ᵥ
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 1, 0])) :
    b 0 = 1 ∧ b 2 = 1 ∧ b 0 + b 1 - b 2 - b 3 = 0 := by
  obtain ⟨h0, h1, h2⟩ := (fourComponent_normal_iff b).1 hb
  refine ⟨by linarith, by linarith, h1⟩

/-! ### Twelve treatments in ten studies -/

open Classical in
/-- **Exactly three of the eleven relative effects against treatment `3` are estimable.** -/
theorem cll_card_isEstimable_reference :
    (Finset.univ.filter fun X : Fin 12 =>
      X ≠ 3 ∧ IsLinearEstimable cllDesign (treatmentContrast cllComb 3 X)).card = 3 := by
  have h : (Finset.univ.filter fun X : Fin 12 =>
      X ≠ 3 ∧ IsLinearEstimable cllDesign (treatmentContrast cllComb 3 X)) = {0, 1, 2} := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cll_isEstimable_reference_iff]
    fin_cases X <;> decide
  rw [h]
  decide

/-- **The relative effect of treatment `0` against treatment `3` is estimable.** -/
theorem cll_isEstimable_reference_zero :
    IsLinearEstimable cllDesign (treatmentContrast cllComb 3 0) :=
  (cll_isEstimable_reference_iff 0).2 (by decide)

open Classical in
/-- **Six of the eight component effects are estimable.** -/
theorem cll_card_isEstimable_single :
    (Finset.univ.filter fun c : Fin 8 => IsLinearEstimable cllDesign (Pi.single c 1)).card = 6 ∧
      ¬ IsLinearEstimable cllDesign (Pi.single 0 1) ∧
      ¬ IsLinearEstimable cllDesign (Pi.single 7 1) := by
  have h : (Finset.univ.filter fun c : Fin 8 => IsLinearEstimable cllDesign (Pi.single c 1)) =
      {1, 2, 3, 4, 5, 6} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cll_isEstimable_single_iff]
    fin_cases c <;> decide
  refine ⟨by rw [h]; decide, ?_, ?_⟩ <;> rw [cll_isEstimable_single_iff] <;> decide

/-- **Component effects against component `1`**: the contrasts of components `2`, `3` and `6`
against component `1` are estimable, and that of component `7` is not. -/
theorem cll_isEstimable_component_sub :
    IsLinearEstimable cllDesign (Pi.single 2 1 - Pi.single 1 1) ∧
      IsLinearEstimable cllDesign (Pi.single 3 1 - Pi.single 1 1) ∧
      IsLinearEstimable cllDesign (Pi.single 6 1 - Pi.single 1 1) ∧
      ¬ IsLinearEstimable cllDesign (Pi.single 7 1 - Pi.single 1 1) := by
  simp only [cll_isEstimable_iff]
  simp

end NetworkMetaAnalysis

end CausalInference
