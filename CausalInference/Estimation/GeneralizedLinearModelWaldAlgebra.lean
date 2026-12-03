/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelNestedTests

/-!
# The constraint form and the nested form of a linear hypothesis

A linear hypothesis on a coefficient `β ∈ ℝ^κ` can be written as a constraint `C β = 0`, with
`C : Matrix ρ κ ℝ` of full row rank, or as a restriction `β = T γ`, with `T : Matrix κ ι ℝ` of full
column rank. The two describe the same hypothesis when the column space of `T` is the kernel of
`C`. In terms of matrices this is `C T = 0` together with `dim ι + dim ρ = dim κ`
(`GLM.IsComplementPair`); `GLM.isComplementPair_of_range_eq_ker` derives it from the equality of
the column space of `T` and the kernel of `C`.

For a positive definite `A` this file proves:

* `C A⁻¹ Cᵀ` is positive definite (`GLM.posDef_mul_inv_mul_transpose`);
* **the constraint form is the nested form conjugated by `A`**:
  `Cᵀ (C A⁻¹ Cᵀ)⁻¹ C = A (A⁻¹ - T (Tᵀ A T)⁻¹ Tᵀ) A` (`GLM.constraintForm_eq`), and the
  quadratic form identity `(C b)ᵀ (C A⁻¹ Cᵀ)⁻¹ (C b) = bᵀ A N A b`
  (`GLM.quadForm_constraint_eq`);
* for every `C` of full row rank there is a `T` with these properties
  (`GLM.exists_isComplementPair`), a basis of the kernel of `C` in its columns.

The proof of the main identity shows that `Q = Cᵀ (C A⁻¹ Cᵀ)⁻¹ C A⁻¹ + A T (Tᵀ A T)⁻¹ Tᵀ` fixes the
columns of `A T` and of `Cᵀ`, which together span `ℝ^κ` by the dimension count, so `Q = 1`.

## Main definitions

* `GLM.constraintForm`, `GLM.IsComplementPair`.

## Main results

* `GLM.posDef_mul_inv_mul_transpose`, `GLM.constraintForm_eq`, `GLM.quadForm_constraint_eq`.
* `GLM.isComplementPair_of_range_eq_ker`, `GLM.exists_isComplementPair`.
* `GLM.IsComplementPair.range_eq_ker`, `GLM.IsComplementPair.mulVec_eq_zero_iff`.

## References

* A. Wald (1943), *Tests of statistical hypotheses concerning several parameters when the number
  of observations is large*, Transactions of the American Mathematical Society 54.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open Matrix

variable {κ ι ρ : Type*} [Fintype κ] [Fintype ι] [Fintype ρ]

/-- The **constraint form** `Cᵀ (C A⁻¹ Cᵀ)⁻¹ C` of a matrix `A` and a constraint matrix `C`. -/
noncomputable def constraintForm [DecidableEq κ] [DecidableEq ρ] (A : Matrix κ κ ℝ)
    (C : Matrix ρ κ ℝ) : Matrix κ κ ℝ :=
  Cᵀ * (C * A⁻¹ * Cᵀ)⁻¹ * C

/-- **A constraint and a restriction describing one hypothesis**: the restriction `T` has full
column rank, the constraint `C` has full row rank (`Cᵀ` is injective), `C T = 0`, and
`dim ι + dim ρ = dim κ`. Then the column space of `T` is the kernel of `C`. -/
structure IsComplementPair (C : Matrix ρ κ ℝ) (T : Matrix κ ι ℝ) : Prop where
  injective_restrict : Function.Injective T.mulVec
  injective_transpose : Function.Injective Cᵀ.mulVec
  mul_eq_zero : C * T = 0
  card_add_card : Fintype.card ι + Fintype.card ρ = Fintype.card κ

omit [Fintype ρ] in
/-- A matrix is zero when it sends every vector to zero. -/
theorem eq_zero_of_mulVec_eq_zero {M : Matrix ρ κ ℝ} (h : ∀ v, M *ᵥ v = 0) : M = 0 := by
  classical
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single] using this

/-- **The Gram matrix of the constraint is positive definite**: for `A` positive definite and
`Cᵀ` injective, `C A⁻¹ Cᵀ` is positive definite. -/
theorem posDef_mul_inv_mul_transpose [DecidableEq κ] {A : Matrix κ κ ℝ} (hA : A.PosDef)
    {C : Matrix ρ κ ℝ} (hC : Function.Injective Cᵀ.mulVec) : (C * A⁻¹ * Cᵀ).PosDef := by
  have := hA.inv.conjTranspose_mul_mul_same hC
  rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at this

/-- `Tᵀ A T` is positive definite for `A` positive definite and `T` of full column rank. -/
theorem posDef_transpose_mul_mul {A : Matrix κ κ ℝ} (hA : A.PosDef) {T : Matrix κ ι ℝ}
    (hT : Function.Injective T.mulVec) : (Tᵀ * A * T).PosDef := by
  have := hA.conjTranspose_mul_mul_same hT
  rwa [conjTranspose_eq_transpose_of_trivial] at this

/-- **The columns of `A T` and of `Cᵀ` span `ℝ^κ`**: under `IsComplementPair C T`, every vector is
`A T u + Cᵀ v`. -/
theorem IsComplementPair.exists_eq_add {C : Matrix ρ κ ℝ} {T : Matrix κ ι ℝ}
    (hCT : IsComplementPair C T) {A : Matrix κ κ ℝ} (hA : A.PosDef) (w : κ → ℝ) :
    ∃ u v, (A * T) *ᵥ u + Cᵀ *ᵥ v = w := by
  classical
  set f : ((ι → ℝ) × (ρ → ℝ)) →ₗ[ℝ] (κ → ℝ) :=
    (Matrix.mulVecLin (A * T)).coprod (Matrix.mulVecLin Cᵀ) with hf
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA.det_pos.ne'
  have hMu : IsUnit (C * A⁻¹ * Cᵀ).det :=
    isUnit_iff_ne_zero.2 (posDef_mul_inv_mul_transpose hA hCT.injective_transpose).det_pos.ne'
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, v⟩ h0
    simp only [hf, LinearMap.coprod_apply, Matrix.mulVecLin_apply] at h0
    have h1 : (C * A⁻¹) *ᵥ ((A * T) *ᵥ u + Cᵀ *ᵥ v) = 0 := by rw [h0, mulVec_zero]
    have hCT0 : (C * A⁻¹) * (A * T) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc A⁻¹, nonsing_inv_mul A hAu, Matrix.one_mul,
        hCT.mul_eq_zero]
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, hCT0, zero_mulVec, zero_add] at h1
    have hv : v = 0 := by
      have := congrArg (fun x => (C * A⁻¹ * Cᵀ)⁻¹ *ᵥ x) h1
      simpa [mulVec_mulVec, nonsing_inv_mul _ hMu] using this
    subst hv
    simp only [mulVec_zero, add_zero] at h0
    have hTu : T *ᵥ u = 0 := by
      have := congrArg (fun x => A⁻¹ *ᵥ x) h0
      simpa [mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul _ hAu] using this
    have hu : u = 0 := hCT.injective_restrict (by rw [hTu, mulVec_zero])
    rw [hu]
    rfl
  have hdim : Module.finrank ℝ ((ι → ℝ) × (ρ → ℝ)) = Module.finrank ℝ (κ → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, hCT.card_add_card]
  obtain ⟨⟨u, v⟩, huv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj w
  simp only [hf, LinearMap.coprod_apply, Matrix.mulVecLin_apply] at huv
  exact ⟨u, v, huv⟩

/-- **The two projections add to the identity**:
`Cᵀ (C A⁻¹ Cᵀ)⁻¹ C A⁻¹ + A T (Tᵀ A T)⁻¹ Tᵀ = 1` under `IsComplementPair C T`. -/
theorem IsComplementPair.projections_add [DecidableEq κ] [DecidableEq ι] [DecidableEq ρ]
    {C : Matrix ρ κ ℝ} {T : Matrix κ ι ℝ} (hCT : IsComplementPair C T) {A : Matrix κ κ ℝ}
    (hA : A.PosDef) :
    Cᵀ * (C * A⁻¹ * Cᵀ)⁻¹ * C * A⁻¹ + A * T * (Tᵀ * A * T)⁻¹ * Tᵀ = 1 := by
  set Q := Cᵀ * (C * A⁻¹ * Cᵀ)⁻¹ * C * A⁻¹ + A * T * (Tᵀ * A * T)⁻¹ * Tᵀ with hQ
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA.det_pos.ne'
  have hMu : IsUnit (C * A⁻¹ * Cᵀ).det :=
    isUnit_iff_ne_zero.2 (posDef_mul_inv_mul_transpose hA hCT.injective_transpose).det_pos.ne'
  have hNu : IsUnit (Tᵀ * A * T).det :=
    isUnit_iff_ne_zero.2 (posDef_transpose_mul_mul hA hCT.injective_restrict).det_pos.ne'
  have hTC : Tᵀ * Cᵀ = 0 := by rw [← transpose_mul, hCT.mul_eq_zero, transpose_zero]
  have h1 : Q * (A * T) = A * T := by
    have e1 : Cᵀ * (C * A⁻¹ * Cᵀ)⁻¹ * C * A⁻¹ * (A * T) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc A⁻¹, nonsing_inv_mul A hAu, Matrix.one_mul,
        Matrix.mul_assoc, hCT.mul_eq_zero, Matrix.mul_zero]
    have e2 : A * T * (Tᵀ * A * T)⁻¹ * Tᵀ * (A * T) = A * T := by
      rw [Matrix.mul_assoc, show Tᵀ * (A * T) = Tᵀ * A * T by rw [Matrix.mul_assoc],
        Matrix.mul_assoc, nonsing_inv_mul _ hNu, Matrix.mul_one]
    rw [hQ, Matrix.add_mul, e1, e2, zero_add]
  have h2 : Q * Cᵀ = Cᵀ := by
    have e1 : Cᵀ * (C * A⁻¹ * Cᵀ)⁻¹ * C * A⁻¹ * Cᵀ = Cᵀ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc (Cᵀ * (C * A⁻¹ * Cᵀ)⁻¹), ← Matrix.mul_assoc C,
        Matrix.mul_assoc, nonsing_inv_mul _ hMu, Matrix.mul_one]
    have e2 : A * T * (Tᵀ * A * T)⁻¹ * Tᵀ * Cᵀ = 0 := by
      rw [Matrix.mul_assoc, hTC, Matrix.mul_zero]
    rw [hQ, Matrix.add_mul, e1, e2, add_zero]
  have hsub : Q - 1 = 0 := by
    refine eq_zero_of_mulVec_eq_zero fun w => ?_
    obtain ⟨u, v, rfl⟩ := hCT.exists_eq_add hA w
    rw [sub_mulVec, one_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec, h1, h2, sub_self]
  exact sub_eq_zero.1 hsub

/-- **The constraint form is the nested form conjugated by `A`**: for `A` positive definite and
`IsComplementPair C T`, `Cᵀ (C A⁻¹ Cᵀ)⁻¹ C = A (A⁻¹ - T (Tᵀ A T)⁻¹ Tᵀ) A`. -/
theorem constraintForm_eq [DecidableEq κ] [DecidableEq ι] [DecidableEq ρ] {C : Matrix ρ κ ℝ}
    {T : Matrix κ ι ℝ} (hCT : IsComplementPair C T) {A : Matrix κ κ ℝ} (hA : A.PosDef) :
    constraintForm A C = A * nestedForm A T * A := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA.det_pos.ne'
  have hP := congrArg (· * A) (hCT.projections_add hA)
  simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc _ A⁻¹ A, nonsing_inv_mul A hAu,
    Matrix.mul_one] at hP
  rw [constraintForm, eq_sub_of_add_eq hP, nestedForm, Matrix.mul_sub, Matrix.sub_mul,
    mul_nonsing_inv A hAu, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype ρ] in
/-- **A quadratic form at `C z`** is the quadratic form of `Cᵀ M C` at `z`, for a rectangular
`C`. -/
theorem quadForm_toLp_mulVec [Fintype ρ] (M : Matrix ρ ρ ℝ) (C : Matrix ρ κ ℝ)
    (z : EuclideanSpace ℝ κ) :
    quadForm M (WithLp.toLp 2 (C *ᵥ WithLp.ofLp z)) = quadForm (Cᵀ * M * C) z := by
  simp only [quadForm]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (WithLp.ofLp z) Cᵀ, vecMul_transpose]

/-- **The quadratic form identity**: `(C b)ᵀ (C A⁻¹ Cᵀ)⁻¹ (C b) = bᵀ A (A⁻¹ - T (Tᵀ A T)⁻¹ Tᵀ) A b`
under `IsComplementPair C T`, `A` positive definite. -/
theorem quadForm_constraint_eq [DecidableEq κ] [DecidableEq ι] [DecidableEq ρ]
    {C : Matrix ρ κ ℝ} {T : Matrix κ ι ℝ} (hCT : IsComplementPair C T) {A : Matrix κ κ ℝ}
    (hA : A.PosDef) (z : EuclideanSpace ℝ κ) :
    quadForm (C * A⁻¹ * Cᵀ)⁻¹ (WithLp.toLp 2 (C *ᵥ WithLp.ofLp z)) =
      quadForm (A * nestedForm A T * A) z := by
  rw [quadForm_toLp_mulVec, ← constraintForm_eq hCT hA, constraintForm]

/-! ### The range and kernel form, and existence -/

omit [Fintype ρ] in
/-- A matrix `C` whose map is onto has an injective transpose. -/
theorem injective_transpose_mulVec_of_surjective [Fintype ρ] {C : Matrix ρ κ ℝ}
    (hC : Function.Surjective C.mulVec) : Function.Injective Cᵀ.mulVec := by
  intro w w' h
  rw [← sub_eq_zero]
  set d := w - w' with hd
  have h0 : Cᵀ *ᵥ d = 0 := by rw [hd, mulVec_sub, h, sub_self]
  obtain ⟨v, hv⟩ := hC d
  have : d ⬝ᵥ d = 0 := by
    calc d ⬝ᵥ d = d ⬝ᵥ C *ᵥ v := by rw [hv]
      _ = (Cᵀ *ᵥ d) ⬝ᵥ v := by rw [dotProduct_mulVec, mulVec_transpose]
      _ = 0 := by rw [h0, zero_dotProduct]
  exact dotProduct_self_eq_zero.1 this

/-- **The range and kernel form of a complement pair.** If `T` has full column rank, the map of
`C` is onto, and the column space of `T` is the kernel of `C`, then `IsComplementPair C T`. -/
theorem isComplementPair_of_range_eq_ker {C : Matrix ρ κ ℝ} {T : Matrix κ ι ℝ}
    (hT : Function.Injective T.mulVec) (hC : Function.Surjective C.mulVec)
    (h : LinearMap.range T.mulVecLin = LinearMap.ker C.mulVecLin) : IsComplementPair C T where
  injective_restrict := hT
  injective_transpose := injective_transpose_mulVec_of_surjective hC
  mul_eq_zero := by
    refine eq_zero_of_mulVec_eq_zero fun v => ?_
    have hm : T *ᵥ v ∈ LinearMap.ker C.mulVecLin := h ▸ ⟨v, rfl⟩
    rw [← mulVec_mulVec]
    simpa using hm
  card_add_card := by
    have hrn := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
    have hr : LinearMap.range C.mulVecLin = ⊤ := LinearMap.range_eq_top.2 hC
    rw [hr, finrank_top, ← h, LinearMap.finrank_range_of_inj hT,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at hrn
    omega

/-- A matrix with injective transpose has an onto map: `C (Cᵀ (C Cᵀ)⁻¹ w) = w`. -/
theorem surjective_mulVec_of_injective_transpose {C : Matrix ρ κ ℝ}
    (hC : Function.Injective Cᵀ.mulVec) : Function.Surjective C.mulVec := by
  classical
  have hP : (C * Cᵀ).PosDef := by
    have := posDef_mul_inv_mul_transpose (PosDef.one (n := κ) (R := ℝ)) hC
    rwa [inv_one, Matrix.mul_one] at this
  have hu : IsUnit (C * Cᵀ).det := isUnit_iff_ne_zero.2 hP.det_pos.ne'
  intro w
  refine ⟨Cᵀ *ᵥ ((C * Cᵀ)⁻¹ *ᵥ w), ?_⟩
  rw [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]

/-- **A restriction for every constraint.** For every `C` of full row rank there is a `T` with
`IsComplementPair C T`, with `dim κ - dim ρ` columns: a basis of the kernel of `C`. -/
theorem exists_isComplementPair {C : Matrix ρ κ ℝ}
    (hC : Function.Injective Cᵀ.mulVec) :
    ∃ T : Matrix κ (Fin (Module.finrank ℝ (LinearMap.ker C.mulVecLin))) ℝ,
      IsComplementPair C T := by
  set B := Module.finBasis ℝ (LinearMap.ker C.mulVecLin) with hB
  set T : Matrix κ (Fin (Module.finrank ℝ (LinearMap.ker C.mulVecLin))) ℝ :=
    Matrix.of fun i j => (B j : κ → ℝ) i with hT
  have hTv : ∀ u, T *ᵥ u = ((B.equivFun.symm u : LinearMap.ker C.mulVecLin) : κ → ℝ) := by
    intro u
    funext i
    simp [hT, mulVec, dotProduct, Module.Basis.equivFun_symm_apply, Finset.sum_apply, mul_comm]
  refine ⟨T, ⟨?_, hC, ?_, ?_⟩⟩
  · intro u u' h
    rw [hTv, hTv] at h
    exact B.equivFun.symm.injective (Subtype.ext h)
  · refine eq_zero_of_mulVec_eq_zero fun v => ?_
    rw [← mulVec_mulVec, hTv]
    exact (B.equivFun.symm v).2
  · have hrn := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
    have hr : LinearMap.range C.mulVecLin = ⊤ :=
      LinearMap.range_eq_top.2 (surjective_mulVec_of_injective_transpose hC)
    rw [hr, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at hrn
    simp only [Fintype.card_fin]
    omega

/-- **The column space of the restriction is the kernel of the constraint** for a complement
pair. -/
theorem IsComplementPair.range_eq_ker {C : Matrix ρ κ ℝ} {T : Matrix κ ι ℝ}
    (hCT : IsComplementPair C T) : LinearMap.range T.mulVecLin = LinearMap.ker C.mulVecLin := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩
    simp [mulVec_mulVec, hCT.mul_eq_zero]
  · have hrn := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
    have hr : LinearMap.range C.mulVecLin = ⊤ :=
      LinearMap.range_eq_top.2 (surjective_mulVec_of_injective_transpose hCT.injective_transpose)
    rw [hr, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at hrn
    rw [LinearMap.finrank_range_of_inj hCT.injective_restrict, Module.finrank_fintype_fun_eq_card]
    have := hCT.card_add_card
    omega

/-- **The two forms of the hypothesis agree**: for a complement pair, `C β = 0` if and only if
`β = T γ` for some `γ`. -/
theorem IsComplementPair.mulVec_eq_zero_iff {C : Matrix ρ κ ℝ} {T : Matrix κ ι ℝ}
    (hCT : IsComplementPair C T) (β : κ → ℝ) : C *ᵥ β = 0 ↔ ∃ γ, T *ᵥ γ = β := by
  have h := congrArg (β ∈ ·) hCT.range_eq_ker
  simp only [LinearMap.mem_range, LinearMap.mem_ker, mulVecLin_apply, eq_iff_iff] at h
  exact h.symm

end GLM

end CausalInference
