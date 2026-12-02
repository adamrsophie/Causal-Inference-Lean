/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.LinearModelGaussian
public import CausalInference.MetaAnalysis.HartungKnapp

/-!
# The Gaussian linear model: `t` and `F` tests

Let `Y ~ N(X β, σ² V)` with `V` positive definite, `σ² > 0`, `X` of full column rank and
`n = p + (m + 1)`, so at least one residual degree of freedom. With `C₀ = (Xᵀ V⁻¹ X)⁻¹` and
the residual mean square `s² = RSS_V / (n - p)`:

* **The `t` statistic** for a linear combination `cᵀ β`, `c ≠ 0`,
  `T = (cᵀ β̂ - cᵀ β) / √(s² cᵀ C₀ c)` (`tStat`), has Student's law `t_{m+1}` (`hasLaw_tStat`), and
  the interval `cᵀ β̂ ± q √(s² cᵀ C₀ c)` covers `cᵀ β` with probability exactly `t_{m+1}([-q, q])`
  (`measure_tStat_coverage`).
* **The `F` statistic** for the general linear hypothesis `C β = d`, with `C` a `q × p` matrix of
  full row rank and `q = r + 1 ≥ 1`, `F = ((C β̂ - d)ᵀ (C C₀ Cᵀ)⁻¹ (C β̂ - d) / q) / s²`
  (`fStat`), has the law `F(r + 1, m + 1)` (`fLaw`) under the hypothesis (`hasLaw_fStat`).

Both reduce, after whitening, to quadratic forms of a standard Gaussian vector `Z`:
`zᵀ M z = ∑ⱼ ⟪bⱼ, z⟫²` for an orthonormal basis `b` of the range of a symmetric idempotent `M`
(`exists_orthonormal_quadForm_eq`), which gives the `t` ratio (`stdGaussian_map_tRatio`) and the
`F` ratio of two orthogonal projections (`stdGaussian_map_fRatio`).

## Main definitions

* `fLaw`, `tStat`, `fStat`.

## Main results

* `exists_orthonormal_quadForm_eq`, `stdGaussian_map_tRatio`, `stdGaussian_map_fRatio`.
* `hasLaw_tStat`, `measure_tStat_coverage`, `hasLaw_fStat`.

## References

* R. A. Fisher, *Statistical Methods for Research Workers*, Oliver and Boyd (1925).
* H. Scheffé, *The Analysis of Variance*, Wiley (1959).
* G. A. F. Seber and A. J. Lee, *Linear Regression Analysis*, second edition, Wiley (2003).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory MetaAnalysis
open scoped RealInnerProductSpace

/-! ### Quadratic forms of a standard Gaussian vector -/

section Quadratic

variable {ι : Type*} [Fintype ι]

/-- The **`F` law with `q` and `m` degrees of freedom**: the law of `(U / q) / (W / m)` for
independent `U ~ χ²_q` and `W ~ χ²ₘ`. -/
noncomputable def fLaw (q m : ℕ) : Measure ℝ :=
  ((chiSquared q).prod (chiSquared m)).map fun x => (x.1 / q) / (x.2 / m)

/-- **An orthonormal basis of the range of a projection**: for a symmetric idempotent `M` there
are `rank M` orthonormal vectors `bⱼ` with `M bⱼ = bⱼ` and `zᵀ M z = ∑ⱼ ⟪bⱼ, z⟫²`. -/
theorem exists_orthonormal_quadForm_eq {M : Matrix ι ι ℝ} (hsymm : Mᵀ = M) (hidem : M * M = M) :
    ∃ b : Fin M.rank → EuclideanSpace ℝ ι, Orthonormal ℝ b ∧
      (∀ j, M *ᵥ WithLp.ofLp (b j) = WithLp.ofLp (b j)) ∧
      ∀ z, quadForm M z = ∑ j, ⟪b j, z⟫ ^ 2 := by
  classical
  set L := Matrix.toEuclideanLin M with hL
  set W : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range L
  have hfin : Module.finrank ℝ W = M.rank := by
    rw [Matrix.rank_eq_finrank_range_toLin M (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun ι ℝ).toBasis]
    rfl
  set B := (stdOrthonormalBasis ℝ W).reindex (finCongr hfin)
  set b : Fin M.rank → EuclideanSpace ℝ ι := fun j => (B j : EuclideanSpace ℝ ι)
  have hb : Orthonormal ℝ b := B.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  have hLapp : ∀ x, L x = WithLp.toLp 2 (M *ᵥ WithLp.ofLp x) := fun x => rfl
  have hLL : ∀ x, L (L x) = L x := by
    intro x
    rw [hLapp, hLapp, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hidem]
  have hsym : ∀ x y, ⟪L x, y⟫ = ⟪x, L y⟫ := by
    intro x y
    simp only [hLapp, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
  have hfix : ∀ j, L (b j) = b j := by
    intro j
    obtain ⟨w, hw⟩ := (B j).2
    rw [show b j = L w from hw.symm, hLL]
  refine ⟨b, hb, fun j => ?_, fun z => ?_⟩
  · have h := congrArg WithLp.ofLp (hfix j)
    rwa [hLapp, WithLp.ofLp_toLp] at h
  have hmem : L z ∈ W := LinearMap.mem_range_self L z
  have hj : ∀ j, ⟪b j, z⟫ = ⟪B j, (⟨L z, hmem⟩ : W)⟫ := by
    intro j
    rw [Submodule.coe_inner]
    change ⟪b j, z⟫ = ⟪b j, L z⟫
    rw [← hsym, hfix]
  simp only [hj]
  rw [B.sum_sq_inner_right, ← Submodule.norm_coe, ← real_inner_self_eq_norm_sq]
  change _ = ⟪L z, L z⟫
  rw [hsym, hLL, hLapp, EuclideanSpace.inner_eq_star_dotProduct, quadForm]
  simp only [star_trivial]
  exact dotProduct_comm _ _

/-- `⟪u, v⟫ = 0` when `v = M v` and `M u = 0` for a symmetric `M`. -/
theorem inner_eq_zero_of_mulVec {M : Matrix ι ι ℝ} (hsymm : Mᵀ = M) {u v : EuclideanSpace ℝ ι}
    (hMu : M *ᵥ WithLp.ofLp u = 0) (hv : M *ᵥ WithLp.ofLp v = WithLp.ofLp v) : ⟪u, v⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ← hv, mulVec_dotProduct_eq, hsymm,
    hMu, dotProduct_zero]

/-- **The `t` ratio of a projection**: for a symmetric idempotent `M`, a unit vector `u` with
`M u = 0` and `Z ~ N(0, I)`, `⟪u, Z⟫ / √(Zᵀ M Z / rank M) ~ t_{rank M}`. -/
theorem stdGaussian_map_tRatio {M : Matrix ι ι ℝ} (hsymm : Mᵀ = M) (hidem : M * M = M)
    {u : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) (hMu : M *ᵥ WithLp.ofLp u = 0) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun z => ⟪u, z⟫ / √(quadForm M z / M.rank)) =
      studentT M.rank := by
  classical
  obtain ⟨b, hb, hf, hq⟩ := exists_orthonormal_quadForm_eq hsymm hidem
  have hub : ∀ j, ⟪u, b j⟫ = 0 := fun j => inner_eq_zero_of_mulVec hsymm hMu (hf j)
  have hc : Orthonormal ℝ (Fin.cons u b : Fin (M.rank + 1) → EuclideanSpace ℝ ι) := by
    rw [orthonormal_iff_ite] at hb ⊢
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [hu]
    · simp [hub, (Fin.succ_ne_zero j).symm]
    · simp [real_inner_comm, hub, Fin.succ_ne_zero i]
    · simp [hb]
  simp only [hq]
  exact stdGaussian_map_tStat hc

/-- **The `F` ratio of two orthogonal projections**: for symmetric idempotent `M₁`, `M₂` with
`M₁ M₂ = 0` and `Z ~ N(0, I)`, `(Zᵀ M₁ Z / r₁) / (Zᵀ M₂ Z / r₂) ~ F(r₁, r₂)` with `rᵢ = rank Mᵢ`.
The two orthonormal bases together are orthonormal, so the coordinates are independent standard
Gaussians indexed by `Fin r₁ ⊕ Fin r₂`. -/
theorem stdGaussian_map_fRatio {M₁ M₂ : Matrix ι ι ℝ} (h1s : M₁ᵀ = M₁) (h1i : M₁ * M₁ = M₁)
    (h2s : M₂ᵀ = M₂) (h2i : M₂ * M₂ = M₂) (h12 : M₁ * M₂ = 0) :
    (stdGaussian (EuclideanSpace ℝ ι)).map
      (fun z => (quadForm M₁ z / M₁.rank) / (quadForm M₂ z / M₂.rank)) =
        fLaw M₁.rank M₂.rank := by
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
  have hfun : (fun z => (quadForm M₁ z / M₁.rank) / (quadForm M₂ z / M₂.rank)) =
      (fun x : ℝ × ℝ => (x.1 / M₁.rank) / (x.2 / M₂.rank)) ∘
        ((Prod.map (fun x : Fin M₁.rank → ℝ => ∑ i, x i ^ 2)
          (fun x : Fin M₂.rank → ℝ => ∑ j, x j ^ 2)) ∘
        ((MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ) ∘ (WithLp.ofLp ∘
          fun z => WithLp.toLp 2 fun k => ⟪c k, z⟫))) := by
    ext z
    simp [hq₁, hq₂, c, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
  have hsplit := measurePreserving_sumPiEquivProdPi
    (fun _ : Fin M₁.rank ⊕ Fin M₂.rank => gaussianReal 0 1)
  have hprod := Measure.map_prod_map (Measure.pi fun _ : Fin M₁.rank => gaussianReal 0 1)
    (Measure.pi fun _ : Fin M₂.rank => gaussianReal 0 1)
    (show Measurable fun x : Fin M₁.rank → ℝ => ∑ i, x i ^ 2 by fun_prop)
    (show Measurable fun x : Fin M₂.rank → ℝ => ∑ j, x j ^ 2 by fun_prop)
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map hsplit.measurable (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), stdGaussian_map_inner_orthonormal hc, hpi,
    hsplit.map_eq, ← hprod, ← chiSquared_eq_map_pi, ← chiSquared_eq_map_pi]
  rfl

end Quadratic

/-! ### Whitened statistics -/

section Whitened

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
  {X : Matrix n p ℝ} {L : Matrix n n ℝ}

omit [Fintype p] [DecidableEq p] in
/-- `Xᵀ (L Lᵀ)⁻¹ X = (L⁻¹ X)ᵀ (L⁻¹ X)`. -/
theorem gram_mul_transpose (X : Matrix n p ℝ) (L : Matrix n n ℝ) :
    Xᵀ * (L * Lᵀ)⁻¹ * X = (L⁻¹ * X)ᵀ * (L⁻¹ * X) := by
  rw [inv_mul_transpose_self, transpose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq n] [DecidableEq p] in
/-- `(A v)ᵀ K (A v) = vᵀ (Aᵀ K A) v`. -/
theorem dotProduct_mulVec_conj {q : Type*} [Fintype q] (A : Matrix q n ℝ) (K : Matrix q q ℝ)
    (v : n → ℝ) : (A *ᵥ v) ⬝ᵥ (K *ᵥ (A *ᵥ v)) = v ⬝ᵥ ((Aᵀ * K * A) *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_dotProduct_eq]

/-- `(Xᵀ X)⁻¹ = G Gᵀ` for the ordinary least squares matrix `G = (Xᵀ X)⁻¹ Xᵀ`. -/
theorem inv_gram_eq_glsMatrix_mul (hX : Function.Injective X.mulVec) :
    (Xᵀ * X)⁻¹ = glsMatrix X 1 * (glsMatrix X 1)ᵀ := by
  have h := glsMatrix_mul_mul_transpose (V := (1 : Matrix n n ℝ)) PosDef.one hX
  rw [Matrix.mul_one, inv_one, Matrix.mul_one] at h
  exact h.symm

/-- `G (I - X G) = 0` for the ordinary least squares matrix. -/
theorem glsMatrix_one_mul_residualMaker (hX : Function.Injective X.mulVec) :
    glsMatrix X 1 * residualMaker X = 0 := by
  rw [residualMaker, hatMatrix, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    glsMatrix_one_mul_self hX, Matrix.one_mul, sub_self]

/-- `(I - X G) Gᵀ = 0` for the ordinary least squares matrix. -/
theorem residualMaker_mul_transpose_glsMatrix (hX : Function.Injective X.mulVec) :
    residualMaker X * (glsMatrix X 1)ᵀ = 0 := by
  rw [← transpose_residualMaker X, ← transpose_mul, glsMatrix_one_mul_residualMaker hX,
    transpose_zero]

/-- **The estimate at whitened data**: `β̂(X β + σ L z) = β + σ G̃ z` with `G̃` the ordinary least
squares matrix of `L⁻¹ X`. -/
theorem glsEstimate_whiten (hL : IsUnit L.det) (hX : Function.Injective X.mulVec) (β : p → ℝ)
    (s : ℝ) (z : EuclideanSpace ℝ n) :
    glsEstimate X (L * Lᵀ) (WithLp.ofLp (WithLp.toLp 2 (X *ᵥ β) + matrixCLM (s • L) z)) =
      β + s • (glsMatrix (L⁻¹ * X) 1 *ᵥ WithLp.ofLp z) := by
  rw [glsEstimate_mul_transpose, inv_mulVec_whiten hL,
    glsEstimate_one_add (injective_inv_mul hL hX), mulVec_smul]

/-- **The residual sum of squares at whitened data**: `RSS_V(X β + σ L z) = σ² zᵀ M̃ z` with `M̃`
the residual maker of `L⁻¹ X`. -/
theorem residualSS_whiten (hL : IsUnit L.det) (hX : Function.Injective X.mulVec) (β : p → ℝ)
    {σ2 : ℝ} (hσ : 0 ≤ σ2) (z : EuclideanSpace ℝ n) :
    residualSS X (L * Lᵀ) (WithLp.ofLp (WithLp.toLp 2 (X *ᵥ β) + matrixCLM (√σ2 • L) z)) =
      σ2 * quadForm (residualMaker (L⁻¹ * X)) z := by
  have hXt := injective_inv_mul hL hX
  rw [residualSS_mul_transpose, inv_mulVec_whiten hL, residualSS_one_add hXt,
    residualSS_one_smul hXt, Real.sq_sqrt hσ, (residualSS_one_eq hXt _).2, quadForm]

end Whitened

/-! ### The `t` test -/

section TTest

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ n}
  {X : Matrix n p ℝ} {V : Matrix n n ℝ} {β : p → ℝ} {σ2 : ℝ}

/-- The **`t` statistic** for `cᵀ β = θ`: `(cᵀ β̂ - θ) / √(s² cᵀ (Xᵀ V⁻¹ X)⁻¹ c)` with the residual
mean square `s²`. -/
noncomputable def tStat (X : Matrix n p ℝ) (V : Matrix n n ℝ) (c : p → ℝ) (θ : ℝ)
    (y : n → ℝ) : ℝ :=
  (c ⬝ᵥ glsEstimate X V y - θ) /
    √(residualMeanSquare X V y * (c ⬝ᵥ ((Xᵀ * V⁻¹ * X)⁻¹ *ᵥ c)))

theorem measurable_residualSS (X : Matrix n p ℝ) (V : Matrix n n ℝ) :
    Measurable (residualSS X V) := by
  rw [show residualSS X V = _ from funext (residualSS_eq_dotProduct X V)]
  fun_prop

theorem measurable_tStat (X : Matrix n p ℝ) (V : Matrix n n ℝ) (c : p → ℝ)
    (θ : ℝ) : Measurable (tStat X V c θ) := by
  have h := measurable_residualSS X V
  unfold tStat residualMeanSquare glsEstimate
  fun_prop

/-- **The `t` statistic has Student's law** (Fisher 1925): if `Y ~ N(X β, σ² V)` with `V`
positive definite, `σ² > 0`, `X` of full column rank and `n = p + (m + 1)` (at least one residual
degree of freedom), then for every `c ≠ 0`, `(cᵀ β̂ - cᵀ β) / √(s² cᵀ (Xᵀ V⁻¹ X)⁻¹ c) ~ t_{m+1}`. -/
theorem hasLaw_tStat {m : ℕ} (hcard : Fintype.card n = Fintype.card p + (m + 1)) (hV : V.PosDef)
    (hX : Function.Injective X.mulVec) (hσ : 0 < σ2) {c : p → ℝ} (hc : c ≠ 0)
    (hY : HasLaw Y (multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (σ2 • V)) P) :
    HasLaw (fun ω => tStat X V c (c ⬝ᵥ β) (WithLp.ofLp (Y ω))) (studentT (m + 1)) P := by
  generalize m + 1 = k at hcard ⊢
  obtain ⟨L, hL, rfl⟩ := exists_mul_transpose_eq_of_posDef hV
  set Xt := L⁻¹ * X
  have hXt : Function.Injective Xt.mulVec := injective_inv_mul hL hX
  set G := glsMatrix Xt 1
  set R := residualMaker Xt
  set w := Gᵀ *ᵥ c
  have hw : w ≠ 0 := by
    intro h0
    apply hc
    have h1 : Xtᵀ *ᵥ w = c := by
      rw [mulVec_mulVec, ← transpose_mul, glsMatrix_one_mul_self hXt, transpose_one, one_mulVec]
    rw [← h1, h0, mulVec_zero]
  set nw := √(w ⬝ᵥ w)
  have hww : 0 < w ⬝ᵥ w :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      (Ne.symm (mt dotProduct_self_eq_zero.1 hw))
  have hnw : 0 < nw := Real.sqrt_pos.2 hww
  set u : EuclideanSpace ℝ n := WithLp.toLp 2 (nw⁻¹ • w)
  have hu : ‖u‖ = 1 := by
    have h2 : ‖u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        WithLp.ofLp_toLp, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hww.le, inv_mul_cancel₀ hww.ne']
    rwa [pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h2
  have hRu : R *ᵥ WithLp.ofLp u = 0 := by
    rw [WithLp.ofLp_toLp, mulVec_smul, mulVec_mulVec, residualMaker_mul_transpose_glsMatrix hXt,
      zero_mulVec, smul_zero]
  have hrank : R.rank = k := by
    rw [(rank_residualMaker hXt).2, hcard]
    omega
  have hm : ((Fintype.card n : ℝ) - Fintype.card p) = k := by
    rw [hcard]
    push_cast
    ring
  have h : HasLaw (fun ω => tStat X (L * Lᵀ) c (c ⬝ᵥ β) (WithLp.ofLp (Y ω)))
      ((stdGaussian (EuclideanSpace ℝ n)).map fun z => tStat X (L * Lᵀ) c (c ⬝ᵥ β)
        (WithLp.ofLp (WithLp.toLp 2 (X *ᵥ β) + matrixCLM (√σ2 • L) z))) P :=
    hY.map_stdGaussian_of_mul_transpose hσ.le
      (T := fun y => tStat X (L * Lᵀ) c (c ⬝ᵥ β) (WithLp.ofLp y))
      ((measurable_tStat X (L * Lᵀ) c (c ⬝ᵥ β)).comp (by fun_prop))
  have hfun : (fun z : EuclideanSpace ℝ n => tStat X (L * Lᵀ) c (c ⬝ᵥ β)
      (WithLp.ofLp (WithLp.toLp 2 (X *ᵥ β) + matrixCLM (√σ2 • L) z))) =
      fun z => ⟪u, z⟫ / √(quadForm R z / R.rank) := by
    funext z
    have hs : 0 < √σ2 := Real.sqrt_pos.2 hσ
    have hcz : c ⬝ᵥ (G *ᵥ WithLp.ofLp z) = w ⬝ᵥ WithLp.ofLp z := by
      rw [dotProduct_comm, mulVec_dotProduct_eq, dotProduct_comm]
    have hcc : c ⬝ᵥ ((Xᵀ * (L * Lᵀ)⁻¹ * X)⁻¹ *ᵥ c) = nw ^ 2 := by
      rw [gram_mul_transpose, inv_gram_eq_glsMatrix_mul hXt, ← mulVec_mulVec, Real.sq_sqrt hww.le,
        dotProduct_comm, mulVec_dotProduct_eq, dotProduct_comm]
    have hin : ⟪u, z⟫ = nw⁻¹ * (w ⬝ᵥ WithLp.ofLp z) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
        dotProduct_smul, smul_eq_mul, dotProduct_comm]
    simp only [tStat, residualMeanSquare]
    rw [glsEstimate_whiten hL hX, residualSS_whiten hL hX β hσ.le, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hcz, hcc, hm, hrank, add_sub_cancel_left, hin]
    set Q := quadForm R z
    have hsq : σ2 * Q / k * nw ^ 2 = (√σ2 * nw) ^ 2 * (Q / k) := by
      rw [mul_pow, Real.sq_sqrt hσ.le]
      ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hs hnw).le]
    field_simp
  rw [hfun, stdGaussian_map_tRatio (transpose_residualMaker Xt) (residualMaker_mul_self hXt) hu hRu,
    hrank] at h
  exact h

/-- **Exact coverage of the `t` interval**: under the hypotheses of `hasLaw_tStat`, for every `q`
the interval `cᵀ β̂ ± q √(s² cᵀ (Xᵀ V⁻¹ X)⁻¹ c)` covers `cᵀ β` with probability exactly
`t_{m+1}([-q, q])`. Proof: off the null event `{s² = 0}` the coverage event is
`{|T| ≤ q}`. -/
theorem measure_tStat_coverage {m : ℕ} (hcard : Fintype.card n = Fintype.card p + (m + 1))
    (hV : V.PosDef) (hX : Function.Injective X.mulVec) (hσ : 0 < σ2) {c : p → ℝ}
    (hc : c ≠ 0) (hY : HasLaw Y (multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (σ2 • V)) P)
    (q : ℝ) :
    P {ω | |c ⬝ᵥ glsEstimate X V (WithLp.ofLp (Y ω)) - c ⬝ᵥ β| ≤
        q * √(residualMeanSquare X V (WithLp.ofLp (Y ω)) *
          (c ⬝ᵥ ((Xᵀ * V⁻¹ * X)⁻¹ *ᵥ c)))} = studentT (m + 1) (Set.Icc (-q) q) := by
  have hT := hasLaw_tStat hcard hV hX hσ hc hY
  have hchi := hasLaw_residualSS_div hcard hV hX hσ hY
  have hT' : P {ω | |tStat X V c (c ⬝ᵥ β) (WithLp.ofLp (Y ω))| ≤ q} =
      studentT (m + 1) (Set.Icc (-q) q) := by
    have hset : {ω | |tStat X V c (c ⬝ᵥ β) (WithLp.ofLp (Y ω))| ≤ q} =
        (fun ω => tStat X V c (c ⬝ᵥ β) (WithLp.ofLp (Y ω))) ⁻¹' Set.Icc (-q) q := by
      ext ω
      simp [abs_le]
    rw [hset, ← Measure.map_apply_of_aemeasurable hT.aemeasurable measurableSet_Icc, hT.map_eq]
  rw [← hT']
  refine measure_congr ?_
  have hnull : P {ω | residualSS X V (WithLp.ofLp (Y ω)) / σ2 = 0} = 0 := by
    have hset : {ω | residualSS X V (WithLp.ofLp (Y ω)) / σ2 = 0} =
        (fun ω => residualSS X V (WithLp.ofLp (Y ω)) / σ2) ⁻¹' {0} := rfl
    rw [hset, ← Measure.map_apply_of_aemeasurable hchi.aemeasurable (measurableSet_singleton 0),
      hchi.map_eq]
    exact chiSquared_singleton_zero (Nat.le_add_left 1 m)
  have hae : ∀ᵐ ω ∂P, residualSS X V (WithLp.ofLp (Y ω)) / σ2 ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using hnull
  have hCpos : 0 < c ⬝ᵥ ((Xᵀ * V⁻¹ * X)⁻¹ *ᵥ c) := by
    have := (posDef_inv_gram_inv hV hX).dotProduct_mulVec_pos hc
    simpa using this
  have hnm : (0 : ℝ) < (Fintype.card n : ℝ) - Fintype.card p := by
    rw [hcard]
    push_cast
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  filter_upwards [hae] with ω hω
  have hRSS : 0 < residualSS X V (WithLp.ofLp (Y ω)) := by
    have h0 : 0 ≤ residualSS X V (WithLp.ofLp (Y ω)) := by
      rw [residualSS, glsObjective]
      simpa using hV.inv.posSemidef.dotProduct_mulVec_nonneg
        (WithLp.ofLp (Y ω) - X *ᵥ glsEstimate X V (WithLp.ofLp (Y ω)))
    rcases h0.lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [← h, zero_div]) hω
  have hsq : 0 < √(residualMeanSquare X V (WithLp.ofLp (Y ω)) *
      (c ⬝ᵥ ((Xᵀ * V⁻¹ * X)⁻¹ *ᵥ c))) :=
    Real.sqrt_pos.2 (mul_pos (div_pos hRSS hnm) hCpos)
  change _ ↔ |tStat X V c (c ⬝ᵥ β) (WithLp.ofLp (Y ω))| ≤ q
  rw [tStat, abs_div, abs_of_pos hsq, div_le_iff₀ hsq]

end TTest

/-! ### The `F` test of a general linear hypothesis -/

section FTest

variable {n p q : Type*} [Fintype n] [Fintype p] [Fintype q] [DecidableEq n] [DecidableEq p]
  [DecidableEq q] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ n}
  {X : Matrix n p ℝ} {V : Matrix n n ℝ} {β : p → ℝ} {σ2 : ℝ}

/-- The **`F` statistic** for the hypothesis `C β = d`:
`((C β̂ - d)ᵀ (C (Xᵀ V⁻¹ X)⁻¹ Cᵀ)⁻¹ (C β̂ - d) / q) / s²`. -/
noncomputable def fStat (X : Matrix n p ℝ) (V : Matrix n n ℝ) (C : Matrix q p ℝ) (d : q → ℝ)
    (y : n → ℝ) : ℝ :=
  ((C *ᵥ glsEstimate X V y - d) ⬝ᵥ ((C * (Xᵀ * V⁻¹ * X)⁻¹ * Cᵀ)⁻¹ *ᵥ
    (C *ᵥ glsEstimate X V y - d)) / Fintype.card q) / residualMeanSquare X V y

theorem measurable_fStat (X : Matrix n p ℝ) (V : Matrix n n ℝ)
    (C : Matrix q p ℝ) (d : q → ℝ) : Measurable (fStat X V C d) := by
  have h := measurable_residualSS X V
  unfold fStat residualMeanSquare glsEstimate
  fun_prop

omit [DecidableEq n] in
/-- The projection `Aᵀ (A Aᵀ)⁻¹ A` onto the row space of a matrix `A` of full row rank:
symmetric, idempotent, of rank `q`. -/
theorem rowProjection_spec {A : Matrix q n ℝ} (hA : Function.Injective Aᵀ.mulVec) :
    (Aᵀ * (A * Aᵀ)⁻¹ * A)ᵀ = Aᵀ * (A * Aᵀ)⁻¹ * A ∧
      (Aᵀ * (A * Aᵀ)⁻¹ * A) * (Aᵀ * (A * Aᵀ)⁻¹ * A) = Aᵀ * (A * Aᵀ)⁻¹ * A ∧
      (Aᵀ * (A * Aᵀ)⁻¹ * A).rank = Fintype.card q := by
  classical
  have hu : IsUnit (A * Aᵀ) := by
    have h := isUnit_gram_inv (V := (1 : Matrix n n ℝ)) PosDef.one hA
    simpa using h
  have hdet := (isUnit_iff_isUnit_det _).1 hu
  have hidem : (Aᵀ * (A * Aᵀ)⁻¹ * A) * (Aᵀ * (A * Aᵀ)⁻¹ * A) = Aᵀ * (A * Aᵀ)⁻¹ * A := by
    rw [show Aᵀ * (A * Aᵀ)⁻¹ * A * (Aᵀ * (A * Aᵀ)⁻¹ * A) =
        Aᵀ * ((A * Aᵀ)⁻¹ * (A * Aᵀ)) * (A * Aᵀ)⁻¹ * A by simp only [Matrix.mul_assoc],
      nonsing_inv_mul _ hdet, Matrix.mul_one]
  refine ⟨?_, hidem, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv, transpose_mul,
      transpose_transpose, Matrix.mul_assoc]
  · have ht : (Aᵀ * (A * Aᵀ)⁻¹ * A).trace = Fintype.card q := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul _ hdet,
        trace_one]
    have h := rank_eq_trace_of_mul_self hidem
    rw [ht] at h
    exact_mod_cast h

/-- **The `F` test of a general linear hypothesis** (Scheffé 1959): if `Y ~ N(X β, σ² V)` with
`V` positive definite, `σ² > 0`, `X` of full column rank, `n = p + (m + 1)`, `C` a matrix of full
row rank with `r + 1` rows and `C β = d`, then the `F` statistic has the law `F(r + 1, m + 1)`. -/
theorem hasLaw_fStat {m r : ℕ} (hcard : Fintype.card n = Fintype.card p + (m + 1)) (hV : V.PosDef)
    (hX : Function.Injective X.mulVec) (hσ : 0 < σ2) {C : Matrix q p ℝ}
    (hC : Function.Injective Cᵀ.mulVec) {d : q → ℝ} (hβ : C *ᵥ β = d) (hq : Fintype.card q = r + 1)
    (hY : HasLaw Y (multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (σ2 • V)) P) :
    HasLaw (fun ω => fStat X V C d (WithLp.ofLp (Y ω))) (fLaw (r + 1) (m + 1)) P := by
  rw [← hq]
  generalize m + 1 = k at hcard ⊢
  obtain ⟨L, hL, rfl⟩ := exists_mul_transpose_eq_of_posDef hV
  set Xt := L⁻¹ * X
  have hXt : Function.Injective Xt.mulVec := injective_inv_mul hL hX
  set G := glsMatrix Xt 1
  set R := residualMaker Xt
  set A := C * G
  have hA : Function.Injective Aᵀ.mulVec := by
    intro a b h
    apply hC
    have hGX : G * Xt = 1 := glsMatrix_one_mul_self hXt
    have hCA : A * Xt = C := by rw [Matrix.mul_assoc, hGX, Matrix.mul_one]
    have h' := congrArg (Xtᵀ *ᵥ ·) h
    simp only [mulVec_mulVec, ← transpose_mul, hCA] at h'
    exact h'
  obtain ⟨h1s, h1i, h1r⟩ := rowProjection_spec hA
  have hGR : G * R = 0 := glsMatrix_one_mul_residualMaker hXt
  have hAR0 : A * R = 0 := by rw [Matrix.mul_assoc, hGR, Matrix.mul_zero]
  have hAR : (Aᵀ * (A * Aᵀ)⁻¹ * A) * R = 0 := by
    rw [Matrix.mul_assoc _ A R, hAR0, Matrix.mul_zero]
  have hrank : R.rank = k := by
    rw [(rank_residualMaker hXt).2, hcard]
    omega
  have hm : ((Fintype.card n : ℝ) - Fintype.card p) = k := by
    rw [hcard]
    push_cast
    ring
  have h : HasLaw (fun ω => fStat X (L * Lᵀ) C d (WithLp.ofLp (Y ω)))
      ((stdGaussian (EuclideanSpace ℝ n)).map fun z => fStat X (L * Lᵀ) C d
        (WithLp.ofLp (WithLp.toLp 2 (X *ᵥ β) + matrixCLM (√σ2 • L) z))) P :=
    hY.map_stdGaussian_of_mul_transpose hσ.le
      (T := fun y => fStat X (L * Lᵀ) C d (WithLp.ofLp y))
      ((measurable_fStat X (L * Lᵀ) C d).comp (by fun_prop))
  have hfun : (fun z : EuclideanSpace ℝ n => fStat X (L * Lᵀ) C d
      (WithLp.ofLp (WithLp.toLp 2 (X *ᵥ β) + matrixCLM (√σ2 • L) z))) =
      fun z => (quadForm (Aᵀ * (A * Aᵀ)⁻¹ * A) z / (Aᵀ * (A * Aᵀ)⁻¹ * A).rank) /
        (quadForm R z / R.rank) := by
    funext z
    have hW : C * (Xᵀ * (L * Lᵀ)⁻¹ * X)⁻¹ * Cᵀ = A * Aᵀ := by
      rw [gram_mul_transpose, inv_gram_eq_glsMatrix_mul hXt, transpose_mul]
      simp only [A, Matrix.mul_assoc]
      rfl
    have hd : C *ᵥ (β + √σ2 • (G *ᵥ WithLp.ofLp z)) - d = √σ2 • (A *ᵥ WithLp.ofLp z) := by
      rw [mulVec_add, hβ, add_sub_cancel_left, mulVec_smul, mulVec_mulVec]
    have hQ : (√σ2 • (A *ᵥ WithLp.ofLp z)) ⬝ᵥ ((A * Aᵀ)⁻¹ *ᵥ (√σ2 • (A *ᵥ WithLp.ofLp z))) =
        σ2 * quadForm (Aᵀ * (A * Aᵀ)⁻¹ * A) z := by
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        Real.mul_self_sqrt hσ.le, quadForm, dotProduct_mulVec_conj]
    simp only [fStat, residualMeanSquare]
    rw [glsEstimate_whiten hL hX, residualSS_whiten hL hX β hσ.le, hW, hd, hQ, hm, h1r, hrank]
    rw [mul_div_assoc σ2 _ (k : ℝ), mul_div_assoc σ2 _ (Fintype.card q : ℝ),
      mul_div_mul_left _ _ hσ.ne']
  rw [hfun, stdGaussian_map_fRatio h1s h1i (transpose_residualMaker Xt)
    (residualMaker_mul_self hXt) hAR, h1r, hrank] at h
  exact h

end FTest

end NetworkMetaAnalysis

end CausalInference
