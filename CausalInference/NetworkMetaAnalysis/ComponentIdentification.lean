/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ComponentModel
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Component network meta-analysis: identification and estimable functions

**Estimable functions of a linear model.** For a design `X`, a linear function `c · γ` of the
parameters is **estimable** when `c` lies in the row space of `X`, that is `c = Xᵀ a` for some
`a` (`IsLinearEstimable`). This holds exactly when `c` is orthogonal to the kernel of `X`
(`isEstimable_iff_forall_mulVec_eq_zero`), exactly when two parameters with the same mean vector
have the same value of `c · γ` (`isEstimable_iff_identified`), exactly when appending the row
`c` to `X` leaves the rank unchanged (`isEstimable_iff_rank_fromRows`), and, in a linear model,
exactly when some linear function of the observations is unbiased for `c · γ`
(`IsLinearModel.exists_unbiased_iff_isEstimable`). Every function is estimable exactly when `X`
has full column rank (`forall_isEstimable_iff_injective`). For a positive definite weight `W`,
any two solutions of the normal equations `Xᵀ W X β = Xᵀ W y` have the same fitted means
(`mulVec_eq_of_normal_eq`), so they agree on every estimable function; a function on which all
solutions agree is estimable (`isEstimable_of_dotProduct_eq_of_normal_eq`).

**The additive component model.** For `X_a = B C`, `X_a γ = 0` exactly when the levels `C γ` are
constant on the connected components of the comparison graph
(`componentDesign_mulVec_eq_zero_iff`), so the component effects are identified exactly when
this forces `γ = 0` (`componentDesign_injective_iff`, `rank_componentDesign_eq_card_iff`).
Identification of `γ` implies that `C` has linearly independent columns
(`injective_mulVec_of_componentDesign`). In a connected network with an inactive treatment
(a zero row of `C`), the converse holds (`componentDesign_injective_iff_of_connected`).
**Components that only appear together are not separately identified**: if two columns of `C`
are equal, two parameter vectors with the same mean vector differ in the effect of one of the
components (`exists_ne_of_col_eq`). The converse fails: in the network with the single
comparison `A` against `B` and the components `A` and `B`, no treatment contains both components
and the columns are distinct, yet the design has rank one (`not_injective_singleComparison`,
`singleComparison_no_common_treatment`). The relative effect of two treatments joined by a path
in the network is always estimable (`isEstimable_treatmentContrast_of_reachable`).

## Main definitions

* `IsLinearEstimable`: the row space of a design.

## Main results

* `isEstimable_iff_forall_mulVec_eq_zero`, `isEstimable_iff_identified`,
  `isEstimable_iff_rank_fromRows`, `forall_isEstimable_iff_injective`,
  `IsLinearModel.exists_unbiased_iff_isEstimable`.
* `mulVec_eq_of_normal_eq`, `dotProduct_eq_of_normal_eq`,
  `isEstimable_of_dotProduct_eq_of_normal_eq`.
* `componentDesign_mulVec_eq_zero_iff`, `componentDesign_injective_iff`,
  `rank_componentDesign_eq_card_iff`, `injective_mulVec_of_componentDesign`,
  `componentDesign_injective_iff_of_connected`, `exists_ne_of_col_eq`,
  `not_injective_singleComparison`, `isEstimable_treatmentContrast_of_reachable`.

## References

* G. Rücker, M. Petropoulou and G. Schwarzer, *Network meta-analysis of multicomponent
  interventions*, Biometrical Journal 62 (2020).
* O. Efthimiou, M. Seo, E. Karyotaki, P. Cuijpers, T. A. Furukawa, G. Schwarzer, G. Rücker and
  D. Mavridis, *Bayesian models for aggregate and individual patient data component network
  meta-analysis*, Statistics in Medicine 41 (2022).
* A. Wigle, A. Béliveau, A. Nikolakopoulou and L. Lin, *Creating treatment and component
  hierarchies in component network meta-analysis*, arXiv 2605.15142 (2026).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory BiasAnalysis.MeasurementError

/-! ### Estimable functions of a design -/

section Estimable

variable {n p : Type*} [Fintype n] [Fintype p]

/-- The linear function `c · γ` is **estimable** for the design `X`: `c` lies in the row space of
`X`, that is `c = Xᵀ a` for some vector `a`. -/
def IsLinearEstimable (X : Matrix n p ℝ) (c : p → ℝ) : Prop :=
  ∃ a : n → ℝ, Xᵀ *ᵥ a = c

theorem dotProduct_eq_of_transpose_mulVec {X : Matrix n p ℝ} {a : n → ℝ} {c : p → ℝ}
    (h : Xᵀ *ᵥ a = c) (γ : p → ℝ) : c ⬝ᵥ γ = a ⬝ᵥ (X *ᵥ γ) := by
  rw [← h, dotProduct_comm, ← mulVec_dotProduct_eq, dotProduct_comm]

/-- **Estimable functions are the functions orthogonal to the kernel of the design.** -/
theorem isEstimable_iff_forall_mulVec_eq_zero (X : Matrix n p ℝ) (c : p → ℝ) :
    IsLinearEstimable X c ↔ ∀ γ, X *ᵥ γ = 0 → c ⬝ᵥ γ = 0 := by
  classical
  constructor
  · rintro ⟨a, ha⟩ γ hγ
    rw [dotProduct_eq_of_transpose_mulVec ha, hγ, dotProduct_zero]
  · intro h
    let φ : Module.Dual ℝ (p → ℝ) :=
      { toFun := fun γ => c ⬝ᵥ γ
        map_add' := fun x y => dotProduct_add c x y
        map_smul' := fun r x => by simp [dotProduct_smul] }
    have hφ : φ ∈ (LinearMap.ker X.mulVecLin).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      exact fun γ hγ => h γ hγ
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
    obtain ⟨ψ, hψ⟩ := hφ
    classical
    refine ⟨fun i => ψ (Pi.single i 1), ?_⟩
    funext j
    have := LinearMap.congr_fun hψ (Pi.single j 1)
    simp only [LinearMap.dualMap_apply, Matrix.mulVecLin_apply, φ, LinearMap.coe_mk,
      AddHom.coe_mk] at this
    rw [dotProduct_single, mul_one] at this
    rw [← this]
    have hv : X *ᵥ Pi.single j 1 = ∑ i, (X *ᵥ Pi.single j 1) i • Pi.single i (1 : ℝ) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp [mulVec, dotProduct, transpose_apply, Pi.single_apply]

/-- **Estimable functions are the identified linear functions**: `c · γ` is estimable exactly when
two parameters with the same mean vector `X γ` have the same value of `c · γ`. -/
theorem isEstimable_iff_identified (X : Matrix n p ℝ) (c : p → ℝ) :
    IsLinearEstimable X c ↔ ∀ γ γ', X *ᵥ γ = X *ᵥ γ' → c ⬝ᵥ γ = c ⬝ᵥ γ' := by
  classical
  rw [isEstimable_iff_forall_mulVec_eq_zero]
  constructor
  · intro h γ γ' hγ
    have := h (γ - γ') (by rw [mulVec_sub, hγ, sub_self])
    rwa [dotProduct_sub, sub_eq_zero] at this
  · intro h γ hγ
    have := h γ 0 (by rw [hγ, mulVec_zero])
    rwa [dotProduct_zero] at this

omit [Fintype n] in
/-- Rank and nullity of a matrix add up to the number of columns. -/
theorem rank_add_finrank_ker_mulVecLin {m : Type*} (A : Matrix m p ℝ) :
    A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card p := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]

/-- **The augmented rank criterion**: `c` lies in the row space of `X` exactly when appending `c`
as a row leaves the rank of `X` unchanged. -/
theorem isEstimable_iff_rank_fromRows (X : Matrix n p ℝ) (c : p → ℝ) :
    IsLinearEstimable X c ↔ (fromRows X (replicateRow Unit c)).rank = X.rank := by
  classical
  rw [isEstimable_iff_forall_mulVec_eq_zero]
  have hker : LinearMap.ker (fromRows X (replicateRow Unit c)).mulVecLin =
      LinearMap.ker X.mulVecLin ⊓ LinearMap.ker (replicateRow Unit c).mulVecLin := by
    ext γ
    simp only [LinearMap.mem_ker, Submodule.mem_inf, mulVecLin_apply, fromRows_mulVec]
    constructor
    · intro h
      exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
    · rintro ⟨h₁, h₂⟩
      funext i
      cases i with
      | inl i => exact congrFun h₁ i
      | inr i => exact congrFun h₂ i
  have hrow : ∀ γ, (replicateRow Unit c *ᵥ γ = 0 ↔ c ⬝ᵥ γ = 0) := by
    intro γ
    constructor
    · intro h
      simpa [mulVec, replicateRow_apply] using congrFun h ()
    · intro h
      funext i
      simpa [mulVec, replicateRow_apply] using h
  constructor
  · intro h
    have hle : LinearMap.ker X.mulVecLin ≤ LinearMap.ker (replicateRow Unit c).mulVecLin :=
      fun γ hγ => (hrow γ).2 (h γ hγ)
    have h₁ := rank_add_finrank_ker_mulVecLin (fromRows X (replicateRow Unit c))
    have h₂ := rank_add_finrank_ker_mulVecLin X
    rw [hker, inf_eq_left.2 hle] at h₁
    omega
  · intro h γ hγ
    have h₁ := rank_add_finrank_ker_mulVecLin (fromRows X (replicateRow Unit c))
    have h₂ := rank_add_finrank_ker_mulVecLin X
    have heq : LinearMap.ker X.mulVecLin ⊓ LinearMap.ker (replicateRow Unit c).mulVecLin =
        LinearMap.ker X.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [← hker]; omega)
    have hmem : γ ∈ LinearMap.ker X.mulVecLin := hγ
    rw [← heq] at hmem
    exact (hrow γ).1 (Submodule.mem_inf.1 hmem).2

/-- **Every linear function is estimable exactly when the design has full column rank.** -/
theorem forall_isEstimable_iff_injective (X : Matrix n p ℝ) :
    (∀ c, IsLinearEstimable X c) ↔ Function.Injective X.mulVec := by
  classical
  constructor
  · intro h γ γ' hγ
    funext k
    have := (isEstimable_iff_identified X (Pi.single k 1)).1 (h _) γ γ' hγ
    simpa [single_dotProduct] using this
  · intro h c
    rw [isEstimable_iff_identified]
    intro γ γ' hγ
    rw [h hγ]

/-- **The fitted means of the normal equations are unique**: for `W` positive definite, two
solutions of `Xᵀ W X β = Xᵀ W y` have the same mean vector `X β`. -/
theorem mulVec_eq_of_normal_eq {X : Matrix n p ℝ} {W : Matrix n n ℝ} (hW : W.PosDef)
    {y : n → ℝ} {β₁ β₂ : p → ℝ} (h₁ : (Xᵀ * W * X) *ᵥ β₁ = Xᵀ *ᵥ (W *ᵥ y))
    (h₂ : (Xᵀ * W * X) *ᵥ β₂ = Xᵀ *ᵥ (W *ᵥ y)) : X *ᵥ β₁ = X *ᵥ β₂ := by
  have hmem : β₁ - β₂ ∈ LinearMap.ker (Xᵀ * W * X).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, h₁, h₂, sub_self]
  rw [ker_transpose_mul_mul hW, LinearMap.mem_ker, mulVecLin_apply, mulVec_sub,
    sub_eq_zero] at hmem
  exact hmem

/-- **Estimable functions do not depend on the solution of the normal equations.** -/
theorem dotProduct_eq_of_normal_eq {X : Matrix n p ℝ} {W : Matrix n n ℝ}
    (hW : W.PosDef) {c : p → ℝ} (hc : IsLinearEstimable X c) {y : n → ℝ} {β₁ β₂ : p → ℝ}
    (h₁ : (Xᵀ * W * X) *ᵥ β₁ = Xᵀ *ᵥ (W *ᵥ y)) (h₂ : (Xᵀ * W * X) *ᵥ β₂ = Xᵀ *ᵥ (W *ᵥ y)) :
    c ⬝ᵥ β₁ = c ⬝ᵥ β₂ :=
  (isEstimable_iff_identified X c).1 hc β₁ β₂ (mulVec_eq_of_normal_eq hW h₁ h₂)

/-- **Conversely, a function on which all solutions of the normal equations agree is
estimable**, as soon as the normal equations have one solution. -/
theorem isEstimable_of_dotProduct_eq_of_normal_eq {X : Matrix n p ℝ}
    {W : Matrix n n ℝ} {c : p → ℝ} {y : n → ℝ} {β₀ : p → ℝ}
    (h₀ : (Xᵀ * W * X) *ᵥ β₀ = Xᵀ *ᵥ (W *ᵥ y))
    (h : ∀ β, (Xᵀ * W * X) *ᵥ β = Xᵀ *ᵥ (W *ᵥ y) → c ⬝ᵥ β = c ⬝ᵥ β₀) : IsLinearEstimable X c := by
  classical
  rw [isEstimable_iff_forall_mulVec_eq_zero]
  intro γ hγ
  have hsol : (Xᵀ * W * X) *ᵥ (β₀ + γ) = Xᵀ *ᵥ (W *ᵥ y) := by
    rw [mulVec_add, h₀, ← mulVec_mulVec, hγ, mulVec_zero, add_zero]
  have := h _ hsol
  rwa [dotProduct_add, add_eq_left] at this

end Estimable

namespace IsLinearModel

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
  {Ω : Type*} [MeasurableSpace Ω] {P : (p → ℝ) → Measure Ω} {Y : n → Ω → ℝ}
  {X : Matrix n p ℝ} {V : Matrix n n ℝ}

omit [DecidableEq n] [DecidableEq p] in
/-- The mean of a linear function `a · y` of the observations is `(Xᵀ a) · β`. -/
theorem integral_dotProduct (h : IsLinearModel n P Y X V) (a : n → ℝ) (β : p → ℝ) :
    ∫ ω, a ⬝ᵥ (fun i => Y i ω) ∂P β = (Xᵀ *ᵥ a) ⬝ᵥ β := by
  have e := h.integral_mulVec (Matrix.of fun (_ : Unit) i => a i) β ()
  rw [← mulVec_mulVec] at e
  change ∫ ω, a ⬝ᵥ (fun i => Y i ω) ∂P β = a ⬝ᵥ (X *ᵥ β) at e
  rw [e, dotProduct_comm, mulVec_dotProduct_eq, dotProduct_comm]

omit [DecidableEq n] [DecidableEq p] in
/-- **A linear function of the parameters has a linear unbiased estimator exactly when it is
estimable.** -/
theorem exists_unbiased_iff_isEstimable (h : IsLinearModel n P Y X V) (c : p → ℝ) :
    (∃ a : n → ℝ, ∀ β, ∫ ω, a ⬝ᵥ (fun i => Y i ω) ∂P β = c ⬝ᵥ β) ↔ IsLinearEstimable X c := by
  classical
  simp only [h.integral_dotProduct]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, funext fun k => ?_⟩
    simpa [dotProduct_single] using ha (Pi.single k 1)
  · rintro ⟨a, ha⟩
    exact ⟨a, fun β => by rw [ha]⟩

end IsLinearModel

/-! ### Identification in the additive component model -/

section Component

variable {E K Comp : Type*} [Fintype K] [DecidableEq K] [Fintype Comp]

/-- **The kernel of the additive design**: `B C γ = 0` exactly when the additive levels `C γ`
are constant on the connected components of the comparison graph. -/
theorem componentDesign_mulVec_eq_zero_iff (tail head : E → K) (C : Matrix K Comp ℝ)
    (γ : Comp → ℝ) :
    componentDesign tail head C *ᵥ γ = 0 ↔
      ∀ a b, (comparisonGraph tail head).Reachable a b → (C *ᵥ γ) a = (C *ᵥ γ) b := by
  rw [componentDesign_mulVec, incidenceMatrix_mulVec_eq_zero_iff_reachable]

/-- **Identification of the component effects**: `γ` is identified exactly when the only
component effects whose additive levels are constant on every connected component are zero. -/
theorem componentDesign_injective_iff (tail head : E → K) (C : Matrix K Comp ℝ) :
    Function.Injective (componentDesign tail head C).mulVec ↔
      ∀ γ, (∀ a b, (comparisonGraph tail head).Reachable a b → (C *ᵥ γ) a = (C *ᵥ γ) b) →
        γ = 0 := by
  constructor
  · intro h γ hγ
    exact h (by rw [(componentDesign_mulVec_eq_zero_iff tail head C γ).2 hγ, mulVec_zero])
  · intro h γ γ' hγ
    have hz := (componentDesign_mulVec_eq_zero_iff tail head C (γ - γ')).1
      (by rw [mulVec_sub, hγ, sub_self])
    exact sub_eq_zero.1 (h _ hz)

/-- **The rank criterion**: `B C` has full column rank exactly when `γ` is identified. -/
theorem rank_componentDesign_eq_card_iff (tail head : E → K) (C : Matrix K Comp ℝ) :
    (componentDesign tail head C).rank = Fintype.card Comp ↔
      ∀ γ, (∀ a b, (comparisonGraph tail head).Reachable a b → (C *ᵥ γ) a = (C *ᵥ γ) b) →
        γ = 0 :=
  (rank_eq_card_iff_injective_mulVec _).trans (componentDesign_injective_iff tail head C)

/-- **Identified components have linearly independent columns in the combination matrix.** -/
theorem injective_mulVec_of_componentDesign {tail head : E → K} {C : Matrix K Comp ℝ}
    (h : Function.Injective (componentDesign tail head C).mulVec) : Function.Injective C.mulVec :=
  fun γ γ' hγ => h (by rw [componentDesign_mulVec, componentDesign_mulVec, hγ])

/-- **A connected network with an inactive treatment**: if the comparison graph is connected
and treatment `r` contains no component (`C_r = 0`), the component effects are identified
exactly when the columns of `C` are linearly independent. -/
theorem componentDesign_injective_iff_of_connected {tail head : E → K} {C : Matrix K Comp ℝ}
    (hG : (comparisonGraph tail head).Connected) {r : K} (hr : ∀ c, C r c = 0) :
    Function.Injective (componentDesign tail head C).mulVec ↔ Function.Injective C.mulVec := by
  refine ⟨injective_mulVec_of_componentDesign, fun hC => ?_⟩
  rw [componentDesign_injective_iff]
  intro γ hγ
  apply hC
  rw [mulVec_zero]
  funext k
  have hr' : (C *ᵥ γ) r = 0 := by simp [mulVec, dotProduct, hr]
  rw [Pi.zero_apply, hγ k r (hG.preconnected k r), hr']

/-- **Components that only appear together are not separately identified**: if the columns of
components `c ≠ c'` of `C` are equal, there are component effects with the same mean vector and
different effects of `c`. -/
theorem exists_ne_of_col_eq (tail head : E → K) {C : Matrix K Comp ℝ}
    {c c' : Comp} (hne : c ≠ c') (h : ∀ k, C k c = C k c') (γ : Comp → ℝ) :
    ∃ γ', componentDesign tail head C *ᵥ γ' = componentDesign tail head C *ᵥ γ ∧
      γ' c ≠ γ c := by
  classical
  refine ⟨γ + (Pi.single c 1 - Pi.single c' 1), ?_, ?_⟩
  · have hC : C *ᵥ (Pi.single c 1 - Pi.single c' 1 : Comp → ℝ) = 0 := by
      funext k
      rw [mulVec_sub, mulVec_single_one, mulVec_single_one]
      simp [h k]
    rw [mulVec_add, componentDesign_mulVec _ _ _ (Pi.single c 1 - Pi.single c' 1), hC,
      mulVec_zero, add_zero]
  · simp [hne]

/-- Components that only appear together make the component effects not identified. -/
theorem not_injective_of_col_eq (tail head : E → K) {C : Matrix K Comp ℝ}
    {c c' : Comp} (hne : c ≠ c') (h : ∀ k, C k c = C k c') :
    ¬ Function.Injective (componentDesign tail head C).mulVec := by
  classical
  intro hinj
  obtain ⟨γ', hγ', hne'⟩ := exists_ne_of_col_eq tail head hne h 0
  exact hne' (congrFun (hinj hγ') c)

omit [Fintype Comp] in
/-- **The relative effect of two connected treatments is estimable**: if `a` and `b` are joined
by a path of comparisons, the row `C_b - C_a` lies in the row space of `B C`. -/
theorem isEstimable_treatmentContrast_of_reachable [Fintype E] [Finite Comp] {tail head : E → K}
    (C : Matrix K Comp ℝ) {a b : K} (hab : (comparisonGraph tail head).Reachable a b) :
    IsLinearEstimable (componentDesign tail head C) (treatmentContrast C a b) := by
  classical
  have := Fintype.ofFinite Comp
  rw [isEstimable_iff_forall_mulVec_eq_zero]
  intro γ hγ
  rw [treatmentContrast_dotProduct,
    (componentDesign_mulVec_eq_zero_iff tail head C γ).1 hγ a b hab, sub_self]

end Component

/-! ### The converse fails: a counterexample -/

/-- The network with the single comparison of treatment `0` (component `0` alone) against
treatment `1` (component `1` alone). -/
def singleComparisonTail : Unit → Fin 2 := fun _ => 0

/-- The head of the single comparison. -/
def singleComparisonHead : Unit → Fin 2 := fun _ => 1

/-- In the single comparison network no treatment contains both components. -/
theorem singleComparison_no_common_treatment :
    ∀ k : Fin 2,
      ¬ ((1 : Matrix (Fin 2) (Fin 2) ℝ) k 0 = 1 ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ) k 1 = 1) := by
  intro k
  fin_cases k <;> simp

/-- **Components that never appear together can still fail to be identified**: in the single
comparison network the two components have distinct columns and share no treatment, yet the
additive design is not injective. -/
theorem not_injective_singleComparison :
    ¬ Function.Injective
      (componentDesign singleComparisonTail singleComparisonHead
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec := by
  intro h
  have h1 : componentDesign singleComparisonTail singleComparisonHead
      (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun _ => 1) =
      componentDesign singleComparisonTail singleComparisonHead
        (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ 0 := by
    funext e
    rw [componentDesign_mulVec_apply, mulVec_zero]
    simp
  have := congrFun (h h1) 0
  simp at this

end NetworkMetaAnalysis

end CausalInference
