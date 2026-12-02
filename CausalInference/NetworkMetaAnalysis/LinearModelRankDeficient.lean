/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.LinearModelProjection

/-!
# The linear model with a rank deficient design

For a design `X` of any rank the least squares objective `‖y - X b‖²` still has minimizers: they
are exactly the solutions of the normal equations `Xᵀ X b = Xᵀ y`
(`glsObjective_one_le_iff`), which are consistent (`exists_normalEquations`) and form the
affine subspace `b₀ + ker X` (`normalEquations_iff`). The estimate `glsEstimate X 1` is only
meaningful for full column rank (otherwise the inverse of `Xᵀ X` is the singular inverse
convention), so the results here are stated for solutions of the normal equations.

* **Invariance of fitted values.** All solutions have the same fitted values `X b`, which are
  the orthogonal projection of `y` onto the column space (`toLp_mulVec_eq_starProjection`), and
  the same residual sum of squares.
* **Estimable functions.** `cᵀ β` is estimable, meaning that `cᵀ b` is the same for all solutions
  of the normal equations for every data vector (`IsEstimable`), exactly when `c` lies in the
  row space `C(Xᵀ)` (`isEstimable_iff`), and exactly when some linear statistic `aᵀ y` is unbiased
  for `cᵀ β` at every `β` in a linear model (`IsLinearModel.exists_unbiased_iff`).
* **The minimum norm solution.** With the inverse of `Xᵀ X` on its range given by the functional
  calculus, `(Xᵀ X)⁺ = f(Xᵀ X)` for `f(λ) = λ⁻¹` (`f(0) = 0`), the vector
  `b⁺ = (Xᵀ X)⁺ Xᵀ y` (`minNormSolution`) solves the normal equations, lies in `C(Xᵀ)`, and has
  strictly smaller Euclidean norm than every other solution (`minNormSolution_spec`); for full
  column rank it is the least squares estimate (`minNormSolution_eq_glsEstimate`).

## Main definitions

* `IsEstimable`, `minNormSolution`.

## Main results

* `glsObjective_one_le_iff`, `exists_normalEquations`, `normalEquations_iff`,
  `mulVec_eq_of_normalEquations`, `toLp_mulVec_eq_starProjection`.
* `isEstimable_iff`, `IsLinearModel.exists_unbiased_iff`.
* `minNormSolution_spec`, `minNormSolution_eq_glsEstimate`.

## References

* C. R. Rao, *Linear Statistical Inference and its Applications*, second edition, Wiley (1973).
* G. A. F. Seber and A. J. Lee, *Linear Regression Analysis*, second edition, Wiley (2003).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory

section NormalEquations

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]

omit [DecidableEq n] in
/-- `vᵀ v ≥ 0`. -/
theorem dotProduct_self_nonneg' (v : n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

omit [DecidableEq n] in
/-- Moving a matrix across a dot product: `(Xᵀ a) ⬝ v = a ⬝ (X v)`. -/
theorem transpose_mulVec_dotProduct (X : Matrix n p ℝ) (a : n → ℝ) (v : p → ℝ) :
    (Xᵀ *ᵥ a) ⬝ᵥ v = a ⬝ᵥ (X *ᵥ v) := by
  rw [dotProduct_comm, ← mulVec_dotProduct_eq, dotProduct_comm]

/-- **Minimizers of the least squares objective are the solutions of the normal equations**,
for a design of any rank. Proof: `‖y - X (b + d)‖² = ‖y - X b‖² - 2 gᵀ d + ‖X d‖²` with
`g = Xᵀ (y - X b)`; if `g ≠ 0`, a small step along `g` decreases the objective. -/
theorem glsObjective_one_le_iff (X : Matrix n p ℝ) (y : n → ℝ) (b : p → ℝ) :
    (∀ b', glsObjective X 1 y b ≤ glsObjective X 1 y b') ↔ (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ y := by
  have hexp : ∀ d, glsObjective X 1 y (b + d) = glsObjective X 1 y b -
      2 * ((Xᵀ *ᵥ (y - X *ᵥ b)) ⬝ᵥ d) + (X *ᵥ d) ⬝ᵥ (X *ᵥ d) := by
    intro d
    have h : y - X *ᵥ (b + d) = (y - X *ᵥ b) - X *ᵥ d := by rw [mulVec_add]; abel
    rw [glsObjective_one, glsObjective_one, h, transpose_mulVec_dotProduct]
    simp only [sub_dotProduct, dotProduct_sub]
    rw [dotProduct_comm (X *ᵥ d) y, dotProduct_comm (X *ᵥ d) (X *ᵥ b),
      dotProduct_comm (X *ᵥ b) y]
    ring
  have hne : (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ y ↔ Xᵀ *ᵥ (y - X *ᵥ b) = 0 := by
    rw [mulVec_sub, ← mulVec_mulVec, sub_eq_zero, eq_comm]
  rw [hne]
  classical
  constructor
  · intro hmin
    by_contra hg
    set g := Xᵀ *ᵥ (y - X *ᵥ b)
    have ha : 0 < g ⬝ᵥ g :=
      lt_of_le_of_ne (dotProduct_self_nonneg' g) (Ne.symm (mt dotProduct_self_eq_zero.1 hg))
    set c := (X *ᵥ g) ⬝ᵥ (X *ᵥ g)
    have hc : 0 ≤ c := dotProduct_self_nonneg' _
    set t := g ⬝ᵥ g / (c + 1)
    have ht : 0 < t := div_pos ha (by linarith)
    have htc : t * c ≤ g ⬝ᵥ g := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    have h1 := hmin (b + t • g)
    rw [hexp, dotProduct_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul] at h1
    have : t * (t * c) ≤ t * (g ⬝ᵥ g) := mul_le_mul_of_nonneg_left htc ht.le
    nlinarith
  · intro hg b'
    have h := hexp (b' - b)
    rw [add_sub_cancel, hg, zero_dotProduct, mul_zero, sub_zero] at h
    rw [h]
    linarith [dotProduct_self_nonneg' (X *ᵥ (b' - b))]

omit [DecidableEq n] in
/-- **The normal equations are consistent**: `Xᵀ y` lies in the range of `Xᵀ X`. Proof: the
range of `Xᵀ X` has the dimension of the range of `Xᵀ` (`rank_transpose_mul_mul`) and is
contained in it. -/
theorem exists_normalEquations (X : Matrix n p ℝ) (y : n → ℝ) :
    ∃ b, (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ y := by
  classical
  have hle : LinearMap.range (Xᵀ * X).mulVecLin ≤ LinearMap.range Xᵀ.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact ⟨X *ᵥ v, by simp⟩
  have heq : LinearMap.range (Xᵀ * X).mulVecLin = LinearMap.range Xᵀ.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    change (Xᵀ * X).rank = Xᵀ.rank
    have h := rank_transpose_mul_mul (X := X) (W := (1 : Matrix n n ℝ)) PosDef.one
    rw [Matrix.mul_one] at h
    rw [h, rank_transpose]
  have hy : Xᵀ *ᵥ y ∈ LinearMap.range (Xᵀ * X).mulVecLin := by rw [heq]; exact ⟨y, rfl⟩
  obtain ⟨b, hb⟩ := hy
  exact ⟨b, hb⟩

omit [DecidableEq n] in
/-- Two solutions of the normal equations differ by a vector of the kernel of `X`. -/
theorem mulVec_sub_eq_zero_of_normalEquations {X : Matrix n p ℝ} {y : n → ℝ} {b b' : p → ℝ}
    (hb : (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ y) (hb' : (Xᵀ * X) *ᵥ b' = Xᵀ *ᵥ y) :
    X *ᵥ (b' - b) = 0 := by
  classical
  have hk : b' - b ∈ LinearMap.ker (Xᵀ * (1 : Matrix n n ℝ) * X).mulVecLin := by
    rw [Matrix.mul_one, LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, hb, hb', sub_self]
  rw [ker_transpose_mul_mul PosDef.one] at hk
  exact hk

omit [DecidableEq n] in
/-- **The solution set of the normal equations** is `b₀ + ker X` for any particular solution. -/
theorem normalEquations_iff {X : Matrix n p ℝ} {y : n → ℝ} {b₀ : p → ℝ}
    (hb₀ : (Xᵀ * X) *ᵥ b₀ = Xᵀ *ᵥ y) (b : p → ℝ) :
    (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ y ↔ ∃ v, X *ᵥ v = 0 ∧ b = b₀ + v := by
  classical
  constructor
  · intro hb
    exact ⟨b - b₀, mulVec_sub_eq_zero_of_normalEquations hb₀ hb, by abel⟩
  · rintro ⟨v, hv, rfl⟩
    rw [mulVec_add, hb₀, ← mulVec_mulVec, hv, mulVec_zero, add_zero]

/-- **Invariance of the fitted values**: all solutions of the normal equations have the same
fitted values and the same residual sum of squares. -/
theorem mulVec_eq_of_normalEquations {X : Matrix n p ℝ} {y : n → ℝ} {b b' : p → ℝ}
    (hb : (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ y) (hb' : (Xᵀ * X) *ᵥ b' = Xᵀ *ᵥ y) :
    X *ᵥ b = X *ᵥ b' ∧ glsObjective X 1 y b = glsObjective X 1 y b' := by
  have h := mulVec_sub_eq_zero_of_normalEquations hb hb'
  rw [mulVec_sub, sub_eq_zero] at h
  exact ⟨h.symm, by rw [glsObjective_one, glsObjective_one, h]⟩

omit [DecidableEq n] in
/-- **The fitted values are the orthogonal projection onto the column space**, for every
solution of the normal equations and a design of any rank. -/
theorem toLp_mulVec_eq_starProjection [DecidableEq p] {X : Matrix n p ℝ} {y : n → ℝ}
    {b : p → ℝ} (hb : (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ y) :
    WithLp.toLp 2 (X *ᵥ b) =
      (LinearMap.range (Matrix.toEuclideanLin X)).starProjection (WithLp.toLp 2 y) := by
  have hr : Xᵀ *ᵥ (y - X *ᵥ b) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, hb, sub_self]
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨WithLp.toLp 2 b, rfl⟩ ?_
  rintro _ ⟨v, rfl⟩
  change inner ℝ (WithLp.toLp 2 y - WithLp.toLp 2 (X *ᵥ b))
    (WithLp.toLp 2 (X *ᵥ WithLp.ofLp v)) = 0
  rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_sub, WithLp.ofLp_toLp,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, star_trivial, mulVec_dotProduct_eq, hr, dotProduct_zero]

end NormalEquations

/-! ### Estimable functions -/

section Estimable

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]

/-- A linear function `cᵀ β` is **estimable** for the design `X` if, for every data vector,
`cᵀ b` takes the same value at every solution of the normal equations. -/
def IsEstimable (X : Matrix n p ℝ) (c : p → ℝ) : Prop :=
  ∀ y b b', (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ y → (Xᵀ * X) *ᵥ b' = Xᵀ *ᵥ y → c ⬝ᵥ b = c ⬝ᵥ b'

omit [DecidableEq n] in
/-- A vector orthogonal to the kernel of `X` lies in the row space `C(Xᵀ)`. Proof: write `c`
through the consistent normal equations of the design `Xᵀ`. -/
theorem mem_range_transpose_of_orthogonal {X : Matrix n p ℝ} {c : p → ℝ}
    (hc : ∀ v, X *ᵥ v = 0 → c ⬝ᵥ v = 0) : c ∈ LinearMap.range Xᵀ.mulVecLin := by
  classical
  obtain ⟨w, hw⟩ := exists_normalEquations Xᵀ c
  rw [transpose_transpose] at hw
  have hv : X *ᵥ (c - Xᵀ *ᵥ w) = 0 := by rw [mulVec_sub, mulVec_mulVec, hw, sub_self]
  have h1 := hc _ hv
  have h2 : (Xᵀ *ᵥ w) ⬝ᵥ (c - Xᵀ *ᵥ w) = 0 := by
    rw [transpose_mulVec_dotProduct, hv, dotProduct_zero]
  have h3 : (c - Xᵀ *ᵥ w) ⬝ᵥ (c - Xᵀ *ᵥ w) = 0 := by rw [sub_dotProduct, h1, h2, sub_zero]
  rw [dotProduct_self_eq_zero, sub_eq_zero] at h3
  exact ⟨w, h3.symm⟩

omit [DecidableEq n] in
/-- **Estimable functions are the row space**: `cᵀ β` is estimable exactly when `c = Xᵀ a` for
some `a`. -/
theorem isEstimable_iff (X : Matrix n p ℝ) (c : p → ℝ) :
    IsEstimable X c ↔ c ∈ LinearMap.range Xᵀ.mulVecLin := by
  classical
  constructor
  · intro hc
    refine mem_range_transpose_of_orthogonal fun v hv => ?_
    obtain ⟨b₀, hb₀⟩ := exists_normalEquations X 0
    have hbv : (Xᵀ * X) *ᵥ (b₀ + v) = Xᵀ *ᵥ 0 := by
      rw [mulVec_add, hb₀, ← mulVec_mulVec, hv, mulVec_zero, add_zero]
    have := hc 0 b₀ (b₀ + v) hb₀ hbv
    rw [dotProduct_add] at this
    linarith
  · rintro ⟨a, rfl⟩ y b b' hb hb'
    change (Xᵀ *ᵥ a) ⬝ᵥ b = (Xᵀ *ᵥ a) ⬝ᵥ b'
    rw [transpose_mulVec_dotProduct, transpose_mulVec_dotProduct,
      (mulVec_eq_of_normalEquations hb hb').1]

omit [DecidableEq n] in
/-- **Estimable functions are those with a linear unbiased estimator**: in a linear model
(`IsLinearModel`, design of any rank), some `aᵀ y` has mean `cᵀ β` at every `β` exactly when
`cᵀ β` is estimable. -/
theorem IsLinearModel.exists_unbiased_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : (p → ℝ) → Measure Ω} {Y : n → Ω → ℝ} {X : Matrix n p ℝ} {V : Matrix n n ℝ}
    (h : IsLinearModel n P Y X V) (c : p → ℝ) :
    (∃ a : n → ℝ, ∀ β, ∫ ω, a ⬝ᵥ (fun i => Y i ω) ∂P β = c ⬝ᵥ β) ↔ IsEstimable X c := by
  classical
  have hint : ∀ β (a : n → ℝ), ∫ ω, a ⬝ᵥ (fun i => Y i ω) ∂P β = (Xᵀ *ᵥ a) ⬝ᵥ β := by
    intro β a
    have := h.isProbabilityMeasure β
    simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ => ((h.memLp β i).integrable one_le_two).const_mul _]
    simp only [integral_const_mul, h.integral_eq]
    simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [isEstimable_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, funext fun k => ?_⟩
    have := ha (Pi.single k 1)
    rwa [hint, dotProduct_single, dotProduct_single, mul_one, mul_one] at this
  · rintro ⟨a, ha⟩
    exact ⟨a, fun β => by rw [hint]; rw [mulVecLin_apply] at ha; rw [ha]⟩

end Estimable

/-! ### The minimum norm solution -/

section MinNorm

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

/-- The **minimum norm least squares solution** `b⁺ = (Xᵀ X)⁺ Xᵀ y`, with `(Xᵀ X)⁺ = f(Xᵀ X)`
by the functional calculus of the symmetric matrix `Xᵀ X` for `f(λ) = λ⁻¹` (`f(0) = 0`): on an
eigenbasis it inverts the nonzero eigenvalues and keeps the kernel. -/
noncomputable def minNormSolution (X : Matrix n p ℝ) (y : n → ℝ) : p → ℝ :=
  cfc (fun t : ℝ => t⁻¹) (Xᵀ * X) *ᵥ (Xᵀ *ᵥ y)

omit [Fintype p] in
/-- For a symmetric `G` and `G⁺ = f(G)`, `f(λ) = λ⁻¹`: `G G⁺ G = G` and `G⁺ = G G⁺ G⁺`. -/
theorem cfc_inv_spec [Fintype p] {G : Matrix p p ℝ} (hG : G.IsHermitian) :
    G * cfc (fun t : ℝ => t⁻¹) G * G = G ∧
      cfc (fun t : ℝ => t⁻¹) G = G * (cfc (fun t : ℝ => t⁻¹) G * cfc (fun t : ℝ => t⁻¹) G) := by
  have hsa : IsSelfAdjoint G := hG
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ G) := fun f =>
    (Matrix.finite_spectrum G).continuousOn _
  have e : ∀ f g : ℝ → ℝ, cfc f G * cfc g G = cfc (fun x => f x * g x) G := fun f g =>
    (cfc_mul f g G (hc f) (hc g)).symm
  have hid : G = cfc (fun x : ℝ => x) G := (cfc_id' ℝ G).symm
  constructor
  · calc G * cfc (fun t : ℝ => t⁻¹) G * G
        = cfc (fun x : ℝ => x) G * cfc (fun t : ℝ => t⁻¹) G * cfc (fun x : ℝ => x) G := by
          rw [← hid]
      _ = cfc (fun x : ℝ => x * x⁻¹ * x) G := by rw [e, e]
      _ = cfc (fun x : ℝ => x) G := cfc_congr fun x _ => by
          rcases eq_or_ne x 0 with rfl | hx
          · simp
          · field_simp
      _ = G := hid.symm
  · symm
    calc G * (cfc (fun t : ℝ => t⁻¹) G * cfc (fun t : ℝ => t⁻¹) G)
        = cfc (fun x : ℝ => x) G * cfc (fun x : ℝ => x⁻¹ * x⁻¹) G := by rw [e, ← hid]
      _ = cfc (fun x : ℝ => x * (x⁻¹ * x⁻¹)) G := e _ _
      _ = cfc (fun t : ℝ => t⁻¹) G := cfc_congr fun x _ => by
          rcases eq_or_ne x 0 with rfl | hx
          · simp
          · field_simp

omit [DecidableEq n] in
/-- **The minimum norm solution**: `b⁺` solves the normal equations, lies in the row space
`C(Xᵀ)`, and every other solution has strictly larger Euclidean norm. Proof: two solutions differ
by `v ∈ ker X`, which is orthogonal to `C(Xᵀ)`, so `‖b⁺ + v‖² = ‖b⁺‖² + ‖v‖²`. -/
theorem minNormSolution_spec (X : Matrix n p ℝ) (y : n → ℝ) :
    (Xᵀ * X) *ᵥ minNormSolution X y = Xᵀ *ᵥ y ∧
      minNormSolution X y ∈ LinearMap.range Xᵀ.mulVecLin ∧
      ∀ b, (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ y → b ≠ minNormSolution X y →
        minNormSolution X y ⬝ᵥ minNormSolution X y < b ⬝ᵥ b := by
  classical
  have hG : (Xᵀ * X).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  obtain ⟨h1, h2⟩ := cfc_inv_spec hG
  set Gp := cfc (fun t : ℝ => t⁻¹) (Xᵀ * X)
  obtain ⟨b₀, hb₀⟩ := exists_normalEquations X y
  have hsol : (Xᵀ * X) *ᵥ minNormSolution X y = Xᵀ *ᵥ y := by
    have e : (Xᵀ * X) *ᵥ minNormSolution X y = (Xᵀ * X * Gp * (Xᵀ * X)) *ᵥ b₀ := by
      rw [minNormSolution, ← hb₀]
      simp only [mulVec_mulVec, Matrix.mul_assoc, Gp]
    rw [e, h1, hb₀]
  have hmem : minNormSolution X y ∈ LinearMap.range Xᵀ.mulVecLin := by
    refine ⟨X *ᵥ ((Gp * Gp) *ᵥ (Xᵀ *ᵥ y)), ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, minNormSolution]
    change _ = Gp *ᵥ (Xᵀ *ᵥ y)
    conv_rhs => rw [h2]
  refine ⟨hsol, hmem, fun b hb hne => ?_⟩
  obtain ⟨w, hw⟩ := hmem
  rw [mulVecLin_apply] at hw
  set v := b - minNormSolution X y
  have hv : X *ᵥ v = 0 := mulVec_sub_eq_zero_of_normalEquations hsol hb
  have hv0 : 0 < v ⬝ᵥ v := lt_of_le_of_ne (dotProduct_self_nonneg' v)
    (Ne.symm (mt dotProduct_self_eq_zero.1 (sub_ne_zero.2 hne)))
  have h0 : minNormSolution X y ⬝ᵥ v = 0 := by
    rw [← hw, transpose_mulVec_dotProduct, hv, dotProduct_zero]
  have hb' : b = minNormSolution X y + v := by simp [v]
  rw [hb', add_dotProduct, dotProduct_add, dotProduct_add, h0, dotProduct_comm v, h0]
  linarith

/-- **Full column rank**: the minimum norm solution is the least squares estimate. Proof: for an
invertible `G`, `G G⁺ G = G` forces `G⁺ = G⁻¹`. -/
theorem minNormSolution_eq_glsEstimate {X : Matrix n p ℝ} (hX : Function.Injective X.mulVec)
    (y : n → ℝ) : minNormSolution X y = glsEstimate X 1 y := by
  have hG : (Xᵀ * X).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  have hu : IsUnit (Xᵀ * X) := by
    have h := isUnit_gram_inv (V := (1 : Matrix n n ℝ)) PosDef.one hX
    simpa using h
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hu
  set Gp := cfc (fun t : ℝ => t⁻¹) (Xᵀ * X)
  have h1 := (cfc_inv_spec hG).1
  have hGp : Gp = (Xᵀ * X)⁻¹ := by
    calc Gp = (Xᵀ * X)⁻¹ * (Xᵀ * X * Gp * (Xᵀ * X)) * (Xᵀ * X)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
            Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = (Xᵀ * X)⁻¹ := by
          rw [h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  rw [minNormSolution, glsEstimate, glsMatrix_one, ← mulVec_mulVec]
  change Gp *ᵥ _ = _
  rw [hGp]

omit [DecidableEq n] in
/-- **The solution of the normal equations in the row space is the minimum norm solution**. -/
theorem eq_minNormSolution_of_mem_range {X : Matrix n p ℝ} {y : n → ℝ} {b : p → ℝ}
    (hb : (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ y) (hmem : b ∈ LinearMap.range Xᵀ.mulVecLin) :
    b = minNormSolution X y := by
  classical
  obtain ⟨hsol, ⟨w, hw⟩, -⟩ := minNormSolution_spec X y
  obtain ⟨a, ha⟩ := hmem
  rw [mulVecLin_apply] at hw ha
  have hk := mulVec_sub_eq_zero_of_normalEquations hsol hb
  have hd : b - minNormSolution X y = Xᵀ *ᵥ (a - w) := by rw [mulVec_sub, ha, hw]
  have h0 : (Xᵀ *ᵥ (a - w)) ⬝ᵥ (b - minNormSolution X y) = 0 := by
    rw [transpose_mulVec_dotProduct, hk, dotProduct_zero]
  rw [← hd] at h0
  rw [dotProduct_self_eq_zero, sub_eq_zero] at h0
  exact h0

/-- **Full column rank**: a solution of the normal equations is the least squares estimate. -/
theorem glsEstimate_one_eq_of_normalEquations {X : Matrix n p ℝ}
    (hX : Function.Injective X.mulVec) {y : n → ℝ} {b : p → ℝ}
    (hb : (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ y) : glsEstimate X 1 y = b := by
  have hu : IsUnit (Xᵀ * X) := by
    have h := isUnit_gram_inv (V := (1 : Matrix n n ℝ)) PosDef.one hX
    simpa using h
  rw [glsEstimate, glsMatrix_one, ← mulVec_mulVec, ← hb, mulVec_mulVec,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hu), one_mulVec]

end MinNorm

end NetworkMetaAnalysis

end CausalInference
