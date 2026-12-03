/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ComponentCompletionRankDeficient

/-!
# The chi-square laws of the Q statistics for designs of any rank

Let `y ~ N(X β, V)` with `V` positive definite and `X` of any rank, and let `Q` be the Q statistic
of the fit of a design of any rank (`glsPinvQ`).

* **Two orthogonal projections.** For symmetric idempotent `M₁`, `M₂` with `M₁ M₂ = 0` and a
  standard Gaussian `z`, the pair `(zᵀ M₁ z, zᵀ M₂ z)` has the law `χ²_{rank M₁} ⊗ χ²_{rank M₂}`
  (`stdGaussian_map_quadForm_prod`). Through the symmetric square root of `V` the same holds for
  `(yᵀ A₁ y, yᵀ A₂ y)` with `y ~ N(μ, V)`, symmetric `Aₖ` with `Aₖ V Aₖ = Aₖ`, `A₁ V A₂ = 0` and
  `Aₖ μ = 0`, with degrees of freedom `tr(Aₖ V)` (`multivariateGaussian_map_dotProduct_prod`).
* **The Q statistic.** `Q ~ χ²` with `n - rank X` degrees of freedom
  (`multivariateGaussian_map_glsPinvQ`).
* **Nested models.** If the column space of `X₀` lies in that of `X₁` and `y ~ N(X₀ β, V)`,
  the pair `(Q₀ - Q₁, Q₁)` has the law `χ²_{rank X₁ - rank X₀} ⊗ χ²_{n - rank X₁}`
  (`multivariateGaussian_map_glsPinvQ_sub_prod`): the difference has the chi-square law with
  `rank X₁ - rank X₀` degrees of freedom (`multivariateGaussian_map_glsPinvQ_sub`) and is
  independent of `Q₁` (`HasLaw.indepFun_glsPinvQ_sub`).

No rank hypothesis is made on either design.

* **Component designs.** For the additive design `B C` inside the standard design `B` (whose Q
  statistic is that of the reduced design with any reference, `glsPinvQ_reducedDesign`), with `c`
  connected components, `rank B = |K| - c` (`rank_incidenceMatrix_eq_sub`) and, under
  `y ~ N(B C γ, V)`, `(Q_a - Q_s, Q_s) ~ χ²_{|K| - c - rank(B C)} ⊗ χ²_{|E| - (|K| - c)}`
  (`multivariateGaussian_map_glsPinvQ_componentDesign_sub_prod`), in connected and disconnected
  networks alike. In a connected network with `B C` of full column rank the statistics are the
  `networkQ` statistics (`glsPinvQ_componentDesign_sub_eq_networkQ`).

## Main results

* `stdGaussian_map_quadForm_prod`, `multivariateGaussian_map_dotProduct_prod`.
* `multivariateGaussian_map_glsPinvQ`, `multivariateGaussian_map_glsPinvQ_sub_prod`,
  `multivariateGaussian_map_glsPinvQ_sub`, `HasLaw.indepFun_glsPinvQ_sub`.
* `glsPinvQ_reducedDesign`, `rank_incidenceMatrix_eq_sub`,
  `multivariateGaussian_map_glsPinvQ_componentDesign_sub_prod`,
  `multivariateGaussian_map_glsPinvQ_componentDesign`, `glsPinvQ_componentDesign_sub_eq_networkQ`.

## References

* W. G. Cochran, The distribution of quadratic forms in a normal system, with applications to
  the analysis of covariance, *Mathematical Proceedings of the Cambridge Philosophical Society*
  30 (1934), 178 to 191.
* C. R. Rao, *Linear Statistical Inference and its Applications*, second edition, Wiley (1973).
* G. Rücker, M. Petropoulou and G. Schwarzer, *Network meta-analysis of multicomponent
  interventions*, Biometrical Journal 62 (2020).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory MetaAnalysis
open scoped RealInnerProductSpace

/-! ### Two orthogonal projections of a standard Gaussian vector -/

section Projections

variable {ι : Type*} [Fintype ι]

/-- **The joint law of two orthogonal projections**: for symmetric idempotent `M₁`, `M₂` with
`M₁ M₂ = 0` and `Z ~ N(0, I)`, `(Zᵀ M₁ Z, Zᵀ M₂ Z) ~ χ²_{r₁} ⊗ χ²_{r₂}` with `rᵢ = rank Mᵢ`. -/
theorem stdGaussian_map_quadForm_prod {M₁ M₂ : Matrix ι ι ℝ} (h1s : M₁ᵀ = M₁)
    (h1i : M₁ * M₁ = M₁) (h2s : M₂ᵀ = M₂) (h2i : M₂ * M₂ = M₂) (h12 : M₁ * M₂ = 0) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun z => (quadForm M₁ z, quadForm M₂ z)) =
      (chiSquared M₁.rank).prod (chiSquared M₂.rank) := by
  classical
  obtain ⟨b₁, hb₁, hf₁, hq₁⟩ := exists_orthonormal_quadForm_eq h1s h1i
  obtain ⟨b₂, hb₂, hf₂, hq₂⟩ := exists_orthonormal_quadForm_eq h2s h2i
  set c : Fin M₁.rank ⊕ Fin M₂.rank → EuclideanSpace ℝ ι := Sum.elim b₁ b₂
  have h21 : M₂ * M₁ = 0 := by
    rw [← h1s, ← h2s, ← transpose_mul, h12, transpose_zero]
  have h0 : ∀ i j, ⟪b₁ i, b₂ j⟫ = 0 := fun i j =>
    inner_eq_zero_of_mulVec h2s (by rw [← hf₁ i, mulVec_mulVec, h21, zero_mulVec]) (hf₂ j)
  have hc : Orthonormal ℝ c := by
    rw [orthonormal_iff_ite] at hb₁ hb₂ ⊢
    rintro (i | i) (j | j)
    · simp [c, hb₁]
    · simp [c, h0]
    · simp [c, real_inner_comm, h0]
    · simp [c, hb₂]
  have hpi : (stdGaussian (EuclideanSpace ℝ (Fin M₁.rank ⊕ Fin M₂.rank))).map WithLp.ofLp =
      Measure.pi fun _ => gaussianReal 0 1 := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have hfun : (fun z => (quadForm M₁ z, quadForm M₂ z)) =
      (Prod.map (fun x : Fin M₁.rank → ℝ => ∑ i, x i ^ 2)
          (fun x : Fin M₂.rank → ℝ => ∑ j, x j ^ 2)) ∘
        ((MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ) ∘ (WithLp.ofLp ∘
          fun z => WithLp.toLp 2 fun k => ⟪c k, z⟫)) := by
    ext z
    · simp [hq₁, c, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
    · simp [hq₂, c, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
  have hsplit := measurePreserving_sumPiEquivProdPi
    (fun _ : Fin M₁.rank ⊕ Fin M₂.rank => gaussianReal 0 1)
  have hprod := Measure.map_prod_map (Measure.pi fun _ : Fin M₁.rank => gaussianReal 0 1)
    (Measure.pi fun _ : Fin M₂.rank => gaussianReal 0 1)
    (show Measurable fun x : Fin M₁.rank → ℝ => ∑ i, x i ^ 2 by fun_prop)
    (show Measurable fun x : Fin M₂.rank → ℝ => ∑ j, x j ^ 2 by fun_prop)
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map hsplit.measurable (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), stdGaussian_map_inner_orthonormal hc, hpi,
    hsplit.map_eq, ← hprod, ← chiSquared_eq_map_pi, ← chiSquared_eq_map_pi]

end Projections

/-! ### Quadratic forms of a Gaussian vector with a general covariance -/

section General

variable {n : Type*} [Fintype n] [DecidableEq n] {V : Matrix n n ℝ}

open scoped MatrixOrder in
/-- **The joint law of two quadratic forms of a Gaussian vector**: if `y ~ N(μ, V)` with `V`
positive definite, `A₁`, `A₂` symmetric with `Aₖ V Aₖ = Aₖ`, `A₁ V A₂ = 0`, `Aₖ μ = 0` and
`tr(Aₖ V) = rₖ`, then `(yᵀ A₁ y, yᵀ A₂ y) ~ χ²_{r₁} ⊗ χ²_{r₂}`. -/
theorem multivariateGaussian_map_dotProduct_prod (hV : V.PosDef) {A₁ A₂ : Matrix n n ℝ}
    (h1s : A₁ᵀ = A₁) (h1 : A₁ * V * A₁ = A₁) (h2s : A₂ᵀ = A₂) (h2 : A₂ * V * A₂ = A₂)
    (h12 : A₁ * V * A₂ = 0) {μ : n → ℝ} (hμ1 : A₁ *ᵥ μ = 0) (hμ2 : A₂ *ᵥ μ = 0) {r₁ r₂ : ℕ}
    (hr1 : (A₁ * V).trace = r₁) (hr2 : (A₂ * V).trace = r₂) :
    (multivariateGaussian (WithLp.toLp 2 μ) V).map
        (fun y => (WithLp.ofLp y ⬝ᵥ (A₁ *ᵥ WithLp.ofLp y),
          WithLp.ofLp y ⬝ᵥ (A₂ *ᵥ WithLp.ofLp y))) =
      (chiSquared r₁).prod (chiSquared r₂) := by
  set L := CFC.sqrt V with hLdef
  have hL : L.PosSemidef := nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg V)
  have hLL : L * L = V := by
    rw [← sq]; exact CFC.sq_sqrt V (nonneg_iff_posSemidef.2 hV.posSemidef)
  have hLt : Lᵀ = L := by
    have := hL.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  -- the whitened matrices
  have hsym : ∀ A : Matrix n n ℝ, Aᵀ = A → (L * A * L)ᵀ = L * A * L := fun A hA => by
    rw [transpose_mul, transpose_mul, hLt, hA, Matrix.mul_assoc]
  have hidem : ∀ A : Matrix n n ℝ, A * V * A = A → (L * A * L) * (L * A * L) = L * A * L :=
    fun A hA => by
      have : (L * A * L) * (L * A * L) = L * (A * (L * L) * A) * L := by
        simp only [Matrix.mul_assoc]
      rw [this, hLL, hA]
  have hrank : ∀ (A : Matrix n n ℝ) (r : ℕ), A * V * A = A → (A * V).trace = r →
      (L * A * L).rank = r := fun A r hA hr => by
    have h := rank_eq_trace_of_mul_self (hidem A hA)
    have ht : (L * A * L).trace = (A * V).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hLL]
    rw [ht, hr] at h
    exact_mod_cast h
  have h12' : (L * A₁ * L) * (L * A₂ * L) = 0 := by
    have : (L * A₁ * L) * (L * A₂ * L) = L * (A₁ * (L * L) * A₂) * L := by
      simp only [Matrix.mul_assoc]
    rw [this, hLL, h12, Matrix.mul_zero, Matrix.zero_mul]
  -- the quadratic forms at `μ + L z`
  have hpt : ∀ (A : Matrix n n ℝ), Aᵀ = A → A *ᵥ μ = 0 → ∀ z : EuclideanSpace ℝ n,
      WithLp.ofLp (WithLp.toLp 2 μ + Matrix.toEuclideanCLM (𝕜 := ℝ) L z) ⬝ᵥ
        (A *ᵥ WithLp.ofLp (WithLp.toLp 2 μ + Matrix.toEuclideanCLM (𝕜 := ℝ) L z)) =
        quadForm (L * A * L) z := by
    intro A hA hAμ z
    have hz : WithLp.ofLp (WithLp.toLp 2 μ + Matrix.toEuclideanCLM (𝕜 := ℝ) L z) =
        μ + L *ᵥ WithLp.ofLp z := rfl
    rw [hz, mulVec_add, hAμ, zero_add, add_dotProduct]
    have hcross : μ ⬝ᵥ (A *ᵥ (L *ᵥ WithLp.ofLp z)) = 0 := by
      rw [dotProduct_comm, mulVec_dotProduct_eq, hA, hAμ, dotProduct_zero]
    rw [hcross, zero_add, quadForm, mulVec_dotProduct_eq, hLt, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc]
  have hmeas : Measurable (fun y : EuclideanSpace ℝ n =>
      (WithLp.ofLp y ⬝ᵥ (A₁ *ᵥ WithLp.ofLp y), WithLp.ofLp y ⬝ᵥ (A₂ *ᵥ WithLp.ofLp y))) := by
    fun_prop
  rw [multivariateGaussian, Measure.map_map hmeas (by fun_prop)]
  have hcomp : ((fun y : EuclideanSpace ℝ n =>
      (WithLp.ofLp y ⬝ᵥ (A₁ *ᵥ WithLp.ofLp y), WithLp.ofLp y ⬝ᵥ (A₂ *ᵥ WithLp.ofLp y))) ∘
      fun x => WithLp.toLp 2 μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt V) x) =
      fun z => (quadForm (L * A₁ * L) z, quadForm (L * A₂ * L) z) := by
    funext z
    simp only [Function.comp_apply]
    rw [hpt A₁ h1s hμ1 z, hpt A₂ h2s hμ2 z]
  rw [hcomp, stdGaussian_map_quadForm_prod (hsym A₁ h1s) (hidem A₁ h1) (hsym A₂ h2s)
    (hidem A₂ h2) h12', hrank A₁ r₁ h1 hr1, hrank A₂ r₂ h2 hr2]

open scoped MatrixOrder in
/-- **The law of one quadratic form of a Gaussian vector**: if `y ~ N(μ, V)` with `V` positive
definite, `A` symmetric with `A V A = A`, `A μ = 0` and `tr(A V) = r`, then `yᵀ A y ~ χ²ᵣ`. -/
theorem multivariateGaussian_map_dotProduct (hV : V.PosDef) {A : Matrix n n ℝ} (hs : Aᵀ = A)
    (h : A * V * A = A) {μ : n → ℝ} (hμ : A *ᵥ μ = 0) {r : ℕ} (hr : (A * V).trace = r) :
    (multivariateGaussian (WithLp.toLp 2 μ) V).map
        (fun y => WithLp.ofLp y ⬝ᵥ (A *ᵥ WithLp.ofLp y)) = chiSquared r := by
  have hp := multivariateGaussian_map_dotProduct_prod hV hs h (transpose_zero) (by simp)
    (by simp) hμ (zero_mulVec μ) hr (by simp : ((0 : Matrix n n ℝ) * V).trace = ((0 : ℕ) : ℝ))
  have hf : (fun y : EuclideanSpace ℝ n => WithLp.ofLp y ⬝ᵥ (A *ᵥ WithLp.ofLp y)) =
      Prod.fst ∘ fun y => (WithLp.ofLp y ⬝ᵥ (A *ᵥ WithLp.ofLp y),
        WithLp.ofLp y ⬝ᵥ ((0 : Matrix n n ℝ) *ᵥ WithLp.ofLp y)) := rfl
  rw [hf, ← Measure.map_map measurable_fst (by fun_prop), hp, Measure.map_fst_prod]
  simp

end General

/-! ### The Q statistics -/

section Q

variable {n p q : Type*} [Fintype n] [Fintype p] [Fintype q] [DecidableEq n] [DecidableEq p]
  [DecidableEq q] {V : Matrix n n ℝ}

/-- `tr(V⁻¹ B V) = tr B`. -/
theorem trace_inv_mul_mul_of_posDef (hV : V.PosDef) (B : Matrix n n ℝ) :
    (V⁻¹ * B * V).trace = B.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hV.isUnit), Matrix.one_mul]

/-- **The chi-square law of the Q statistic for a design of any rank**: if `y ~ N(X β, V)` with
`V` positive definite, then `Q ~ χ²` with `n - rank X` degrees of freedom. -/
theorem multivariateGaussian_map_glsPinvQ (hV : V.PosDef) (X : Matrix n p ℝ) (β : p → ℝ) :
    (multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) V).map
        (fun y => glsPinvQ X V (WithLp.ofLp y)) = chiSquared (Fintype.card n - X.rank) := by
  set R := 1 - glsPinvHat X V
  have hR : R * R = R := by
    simp only [R, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      glsPinvHat_mul_self hV]
    abel
  have hVinv : V * V⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hV.isUnit)
  have hs : (V⁻¹ * R)ᵀ = V⁻¹ * R := by
    rw [transpose_mul, transpose_inv_of_posDef hV, transpose_one_sub_glsPinvHat_mul_inv hV]
  have hA : V⁻¹ * R * V * (V⁻¹ * R) = V⁻¹ * R := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc V, hVinv, Matrix.one_mul, hR]
  have hμ : (V⁻¹ * R) *ᵥ (X *ᵥ β) = 0 := by
    rw [mulVec_mulVec, Matrix.mul_assoc]
    simp only [R, Matrix.sub_mul, Matrix.one_mul, glsPinvHat_mul_design hV, sub_self,
      Matrix.mul_zero, zero_mulVec]
  have hle := rank_le_card_height X
  have htr : (V⁻¹ * R * V).trace = ((Fintype.card n - X.rank : ℕ) : ℝ) := by
    rw [trace_inv_mul_mul_of_posDef hV, Nat.cast_sub hle]
    simp only [R, trace_sub, trace_one, trace_glsPinvHat hV]
  have hf : (fun y : EuclideanSpace ℝ n => glsPinvQ X V (WithLp.ofLp y)) =
      fun y => WithLp.ofLp y ⬝ᵥ ((V⁻¹ * R) *ᵥ WithLp.ofLp y) := by
    funext y
    rw [glsPinvQ_eq_dotProduct hV]
  rw [hf]
  exact multivariateGaussian_map_dotProduct hV hs hA hμ htr

variable {X₀ : Matrix n p ℝ} {X₁ : Matrix n q ℝ}

/-- **The difference of the Q statistics of nested models** is the quadratic form of
`V⁻¹ (H₁ - H₀)`. -/
theorem glsPinvQ_sub_glsPinvQ (hV : V.PosDef) (y : n → ℝ) :
    glsPinvQ X₀ V y - glsPinvQ X₁ V y =
      y ⬝ᵥ ((V⁻¹ * (glsPinvHat X₁ V - glsPinvHat X₀ V)) *ᵥ y) := by
  rw [glsPinvQ_eq_dotProduct hV, glsPinvQ_eq_dotProduct hV, ← dotProduct_sub, ← sub_mulVec,
    ← Matrix.mul_sub]
  congr 3
  abel

/-- **The joint law of the test of nested models and the Q statistic of the larger model**: if
the column space of `X₀` lies in that of `X₁` and `y ~ N(X₀ β, V)`, then
`(Q₀ - Q₁, Q₁) ~ χ²_{rank X₁ - rank X₀} ⊗ χ²_{n - rank X₁}`. -/
theorem multivariateGaussian_map_glsPinvQ_sub_prod (hV : V.PosDef)
    (hle : LinearMap.range X₀.mulVecLin ≤ LinearMap.range X₁.mulVecLin) (β : p → ℝ) :
    (multivariateGaussian (WithLp.toLp 2 (X₀ *ᵥ β)) V).map
        (fun y => (glsPinvQ X₀ V (WithLp.ofLp y) - glsPinvQ X₁ V (WithLp.ofLp y),
          glsPinvQ X₁ V (WithLp.ofLp y))) =
      (chiSquared (X₁.rank - X₀.rank)).prod (chiSquared (Fintype.card n - X₁.rank)) := by
  set H₀ := glsPinvHat X₀ V
  set H₁ := glsPinvHat X₁ V
  set F := H₁ - H₀
  set R := 1 - H₁
  have hVinv : V * V⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hV.isUnit)
  have h10 : H₁ * H₀ = H₀ := glsPinvHat_mul_glsPinvHat_of_range_le hV hle
  have h01 : H₀ * H₁ = H₀ := glsPinvHat_mul_glsPinvHat_of_range_le' hV hle
  have hFF : F * F = F := by
    simp only [F, Matrix.sub_mul, Matrix.mul_sub, h10, h01, H₀, H₁, glsPinvHat_mul_self hV]
    abel
  have hRR : R * R = R := by
    simp only [R, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, H₁,
      glsPinvHat_mul_self hV]
    abel
  have hFR : F * R = 0 := by
    simp only [F, R, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h01, H₁,
      glsPinvHat_mul_self hV]
    abel
  have hFs : (V⁻¹ * F)ᵀ = V⁻¹ * F := by
    rw [transpose_mul, transpose_inv_of_posDef hV, transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
      inv_mul_glsPinvHat hV, inv_mul_glsPinvHat hV]
  have hRs : (V⁻¹ * R)ᵀ = V⁻¹ * R := by
    rw [transpose_mul, transpose_inv_of_posDef hV, transpose_one_sub_glsPinvHat_mul_inv hV]
  have hcan : ∀ B C : Matrix n n ℝ, V⁻¹ * B * V * (V⁻¹ * C) = V⁻¹ * (B * C) := fun B C => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc V, hVinv, Matrix.one_mul]
  have hX0 : H₁ * X₀ = X₀ := glsPinvHat_mul_of_range_le hV hle
  have hμF : (V⁻¹ * F) *ᵥ (X₀ *ᵥ β) = 0 := by
    rw [mulVec_mulVec, Matrix.mul_assoc]
    simp only [F, Matrix.sub_mul, hX0, H₀, glsPinvHat_mul_design hV, sub_self, Matrix.mul_zero,
      zero_mulVec]
  have hμR : (V⁻¹ * R) *ᵥ (X₀ *ᵥ β) = 0 := by
    rw [mulVec_mulVec, Matrix.mul_assoc]
    simp only [R, Matrix.sub_mul, Matrix.one_mul, hX0, sub_self, Matrix.mul_zero, zero_mulVec]
  have hr0 := rank_le_of_range_le hle
  have hr1 := rank_le_card_height X₁
  have htrF : (V⁻¹ * F * V).trace = ((X₁.rank - X₀.rank : ℕ) : ℝ) := by
    rw [trace_inv_mul_mul_of_posDef hV, Nat.cast_sub hr0]
    simp only [F, trace_sub, H₀, H₁, trace_glsPinvHat hV]
  have htrR : (V⁻¹ * R * V).trace = ((Fintype.card n - X₁.rank : ℕ) : ℝ) := by
    rw [trace_inv_mul_mul_of_posDef hV, Nat.cast_sub hr1]
    simp only [R, trace_sub, trace_one, H₁, trace_glsPinvHat hV]
  have hf : (fun y : EuclideanSpace ℝ n =>
      (glsPinvQ X₀ V (WithLp.ofLp y) - glsPinvQ X₁ V (WithLp.ofLp y),
        glsPinvQ X₁ V (WithLp.ofLp y))) =
      fun y => (WithLp.ofLp y ⬝ᵥ ((V⁻¹ * F) *ᵥ WithLp.ofLp y),
        WithLp.ofLp y ⬝ᵥ ((V⁻¹ * R) *ᵥ WithLp.ofLp y)) := by
    funext y
    rw [glsPinvQ_sub_glsPinvQ hV, glsPinvQ_eq_dotProduct hV]
  rw [hf]
  exact multivariateGaussian_map_dotProduct_prod hV hFs (by rw [hcan, hFF]) hRs
    (by rw [hcan, hRR]) (by rw [hcan, hFR, Matrix.mul_zero]) hμF hμR htrF htrR

/-- **The chi-square law of the test of nested models for designs of any rank**: if the column
space of `X₀` lies in that of `X₁` and `y ~ N(X₀ β, V)`, then `Q₀ - Q₁ ~ χ²` with
`rank X₁ - rank X₀` degrees of freedom. -/
theorem multivariateGaussian_map_glsPinvQ_sub (hV : V.PosDef)
    (hle : LinearMap.range X₀.mulVecLin ≤ LinearMap.range X₁.mulVecLin) (β : p → ℝ) :
    (multivariateGaussian (WithLp.toLp 2 (X₀ *ᵥ β)) V).map
        (fun y => glsPinvQ X₀ V (WithLp.ofLp y) - glsPinvQ X₁ V (WithLp.ofLp y)) =
      chiSquared (X₁.rank - X₀.rank) := by
  have hm : Measurable fun y : EuclideanSpace ℝ n =>
      (glsPinvQ X₀ V (WithLp.ofLp y) - glsPinvQ X₁ V (WithLp.ofLp y),
        glsPinvQ X₁ V (WithLp.ofLp y)) := by
    simp only [glsPinvQ_eq_dotProduct hV]
    fun_prop
  have hf : (fun y : EuclideanSpace ℝ n =>
      glsPinvQ X₀ V (WithLp.ofLp y) - glsPinvQ X₁ V (WithLp.ofLp y)) =
      Prod.fst ∘ fun y => (glsPinvQ X₀ V (WithLp.ofLp y) - glsPinvQ X₁ V (WithLp.ofLp y),
        glsPinvQ X₁ V (WithLp.ofLp y)) := rfl
  rw [hf, ← Measure.map_map measurable_fst hm, multivariateGaussian_map_glsPinvQ_sub_prod hV hle,
    Measure.map_fst_prod]
  simp

/-- **The test of nested models is independent of the Q statistic of the larger model**: if
`Y ~ N(X₀ β, V)` and the column space of `X₀` lies in that of `X₁`, then `Q₀ - Q₁` and `Q₁` are
independent, with laws `χ²_{rank X₁ - rank X₀}` and `χ²_{n - rank X₁}`. -/
theorem _root_.ProbabilityTheory.HasLaw.indepFun_glsPinvQ_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → EuclideanSpace ℝ n} {β : p → ℝ}
    (hY : HasLaw Y (multivariateGaussian (WithLp.toLp 2 (X₀ *ᵥ β)) V) P) (hV : V.PosDef)
    (hle : LinearMap.range X₀.mulVecLin ≤ LinearMap.range X₁.mulVecLin) :
    IndepFun (fun ω => glsPinvQ X₀ V (WithLp.ofLp (Y ω)) - glsPinvQ X₁ V (WithLp.ofLp (Y ω)))
        (fun ω => glsPinvQ X₁ V (WithLp.ofLp (Y ω))) P ∧
      HasLaw (fun ω => glsPinvQ X₀ V (WithLp.ofLp (Y ω)) - glsPinvQ X₁ V (WithLp.ofLp (Y ω)))
        (chiSquared (X₁.rank - X₀.rank)) P ∧
      HasLaw (fun ω => glsPinvQ X₁ V (WithLp.ofLp (Y ω)))
        (chiSquared (Fintype.card n - X₁.rank)) P := by
  have hd : Measurable fun y : EuclideanSpace ℝ n =>
      glsPinvQ X₀ V (WithLp.ofLp y) - glsPinvQ X₁ V (WithLp.ofLp y) := by
    simp only [glsPinvQ_sub_glsPinvQ hV]
    fun_prop
  have h1 : Measurable fun y : EuclideanSpace ℝ n => glsPinvQ X₁ V (WithLp.ofLp y) := by
    simp only [glsPinvQ_eq_dotProduct hV]
    fun_prop
  have hjoint := multivariateGaussian_map_glsPinvQ_sub_prod hV hle β
  have hmapR : ∀ {T : EuclideanSpace ℝ n → ℝ}, Measurable T → P.map (T ∘ Y) =
      (multivariateGaussian (WithLp.toLp 2 (X₀ *ᵥ β)) V).map T := fun hT => by
    rw [← hY.map_eq, AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hY.aemeasurable]
  have hmapRR : ∀ {T : EuclideanSpace ℝ n → ℝ × ℝ}, Measurable T → P.map (T ∘ Y) =
      (multivariateGaussian (WithLp.toLp 2 (X₀ *ᵥ β)) V).map T := fun hT => by
    rw [← hY.map_eq, AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hY.aemeasurable]
  have hlaw1 : P.map (fun ω => glsPinvQ X₀ V (WithLp.ofLp (Y ω)) -
      glsPinvQ X₁ V (WithLp.ofLp (Y ω))) = chiSquared (X₁.rank - X₀.rank) := by
    rw [show (fun ω => glsPinvQ X₀ V (WithLp.ofLp (Y ω)) - glsPinvQ X₁ V (WithLp.ofLp (Y ω))) =
      (fun y : EuclideanSpace ℝ n => glsPinvQ X₀ V (WithLp.ofLp y) -
        glsPinvQ X₁ V (WithLp.ofLp y)) ∘ Y from rfl, hmapR hd,
      multivariateGaussian_map_glsPinvQ_sub hV hle]
  have hlaw2 : P.map (fun ω => glsPinvQ X₁ V (WithLp.ofLp (Y ω))) =
      chiSquared (Fintype.card n - X₁.rank) := by
    rw [show (fun ω => glsPinvQ X₁ V (WithLp.ofLp (Y ω))) =
      (fun y : EuclideanSpace ℝ n => glsPinvQ X₁ V (WithLp.ofLp y)) ∘ Y from rfl, hmapR h1]
    have hf : (fun y : EuclideanSpace ℝ n => glsPinvQ X₁ V (WithLp.ofLp y)) =
        Prod.snd ∘ fun y => (glsPinvQ X₀ V (WithLp.ofLp y) - glsPinvQ X₁ V (WithLp.ofLp y),
          glsPinvQ X₁ V (WithLp.ofLp y)) := rfl
    rw [hf, ← Measure.map_map measurable_snd (hd.prodMk h1), hjoint, Measure.map_snd_prod]
    simp
  have hae1 := hd.comp_aemeasurable hY.aemeasurable
  have hae2 := h1.comp_aemeasurable hY.aemeasurable
  refine ⟨?_, ⟨hae1, hlaw1⟩, ⟨hae2, hlaw2⟩⟩
  refine (indepFun_iff_map_prod_eq_prod_map_map hae1 hae2).2 ?_
  have e1 := hlaw1
  have e2 := hlaw2
  change P.map ((fun y : EuclideanSpace ℝ n =>
      glsPinvQ X₀ V (WithLp.ofLp y) - glsPinvQ X₁ V (WithLp.ofLp y)) ∘ Y) = _ at e1
  change P.map ((fun y : EuclideanSpace ℝ n => glsPinvQ X₁ V (WithLp.ofLp y)) ∘ Y) = _ at e2
  rw [e1, e2, ← hjoint, ← hmapRR (hd.prodMk h1)]
  rfl

end Q

/-! ### Component designs -/

section Component

variable {E K Comp : Type*} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
  [Fintype Comp] [DecidableEq Comp] {tail head : E → K} {V : Matrix E E ℝ}

/-- **The standard model has the Q statistic of the incidence matrix** for every reference
treatment, in connected and disconnected networks alike. -/
theorem glsPinvQ_reducedDesign (hV : V.PosDef) (r : K) (y : E → ℝ) :
    glsPinvQ (reducedDesign tail head r) V y = glsPinvQ (incidenceMatrix tail head) V y :=
  glsPinvQ_eq_of_range_eq hV (range_reducedDesign tail head r) y

omit [Fintype E] [DecidableEq E] [Fintype Comp] [DecidableEq Comp] in
/-- **The rank of the standard model**: `rank B = |K| - c` for `c` connected components. -/
theorem rank_incidenceMatrix_eq_sub (tail head : E → K) :
    (incidenceMatrix tail head).rank =
      Fintype.card K - Nat.card (comparisonGraph tail head).ConnectedComponent := by
  have := rank_incidenceMatrix_add_card tail head
  omega

/-- **The test of additivity in a network of any shape**: if `y ~ N(B C γ, V)` with `V` positive
definite, the difference `Q_a - Q_s` of the Q statistics of the additive model `B C` and of the
standard model `B` and the Q statistic `Q_s` are independent chi-square variables with
`|K| - c - rank(B C)` and `|E| - (|K| - c)` degrees of freedom, for `c` connected components of
the network. No rank hypothesis is made on `B C` and the network need not be connected. -/
theorem multivariateGaussian_map_glsPinvQ_componentDesign_sub_prod (hV : V.PosDef)
    (C : Matrix K Comp ℝ) (γ : Comp → ℝ) :
    (multivariateGaussian (WithLp.toLp 2 (componentDesign tail head C *ᵥ γ)) V).map
        (fun y => (glsPinvQ (componentDesign tail head C) V (WithLp.ofLp y) -
            glsPinvQ (incidenceMatrix tail head) V (WithLp.ofLp y),
          glsPinvQ (incidenceMatrix tail head) V (WithLp.ofLp y))) =
      (chiSquared (Fintype.card K - Nat.card (comparisonGraph tail head).ConnectedComponent -
          (componentDesign tail head C).rank)).prod
        (chiSquared (Fintype.card E -
          (Fintype.card K - Nat.card (comparisonGraph tail head).ConnectedComponent))) := by
  rw [multivariateGaussian_map_glsPinvQ_sub_prod hV (range_componentDesign_le tail head C) γ,
    rank_incidenceMatrix_eq_sub]

/-- **The Q statistic of the additive model in a network of any shape**: if
`y ~ N(B C γ, V)`, then `Q_a ~ χ²` with `|E| - rank(B C)` degrees of freedom. -/
theorem multivariateGaussian_map_glsPinvQ_componentDesign (hV : V.PosDef)
    (C : Matrix K Comp ℝ) (γ : Comp → ℝ) :
    (multivariateGaussian (WithLp.toLp 2 (componentDesign tail head C *ᵥ γ)) V).map
        (fun y => glsPinvQ (componentDesign tail head C) V (WithLp.ofLp y)) =
      chiSquared (Fintype.card E - (componentDesign tail head C).rank) :=
  multivariateGaussian_map_glsPinvQ hV _ γ

/-- **Agreement with the full rank statistics**: in a connected network with an additive design of
full column rank, the statistics of designs of any rank are `networkQ` of the additive design and
of the reduced design with any reference treatment. -/
theorem glsPinvQ_componentDesign_sub_eq_networkQ (hV : V.PosDef)
    (hG : (comparisonGraph tail head).Connected) (r : K) {C : Matrix K Comp ℝ}
    (hX : Function.Injective (componentDesign tail head C).mulVec) (y : E → ℝ) :
    glsPinvQ (componentDesign tail head C) V y - glsPinvQ (incidenceMatrix tail head) V y =
      networkQ (componentDesign tail head C) V y - networkQ (reducedDesign tail head r) V y := by
  rw [← glsPinvQ_reducedDesign hV r, glsPinvQ_eq_networkQ hV hX,
    glsPinvQ_eq_networkQ hV ((reducedDesign_injective_iff tail head r).2 hG)]

end Component

end NetworkMetaAnalysis

end CausalInference
