/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ArmContrastEquivalence

/-!
# Random against fixed baselines: shifts and balance

**Characterizing the estimate.** For `V` positive definite and `X` of full column rank, `β` is
the generalized least squares estimate of `y` as soon as some `w` satisfies `V w = y - X β` and
`Xᵀ w = 0` (`glsEstimate_eq_of_residual`). This avoids computing `V⁻¹`.

**The bias from a shift of the means** (`integral_glsEstimate_shift`): if the data have means
`X β + s` instead of `X β`, the expected estimate is `β + G s` with `G` the generalized least
squares matrix; when `s = X γ` lies in the column space the bias is exactly `γ`
(`integral_glsEstimate_shift_of_mem`). A shift of the baselines of a whole component is of this
kind (factor one); a shift of the baselines of some studies of a connected network is not, and
then the factor depends on the design (see the single arm example in the examples file).

**Balance: random baselines do not change a complete block design.** In a design where every
study `j ∈ J` has an arm for every treatment `k ∈ K` (index `J × K`), with homoscedastic arm
errors of variance `v > 0`:

* fixed baselines (free study intercepts, covariance `v I`, `blockFixedDesign`) and random
  baselines (a common baseline mean, covariance `v I + σ² Z Zᵀ` with the study incidence `Z`,
  `blockRandomDesign`, `blockRandomCov`) give the same estimate of every basic parameter, the
  difference of treatment column means `ȳ_{·k} - ȳ_{·r}`
  (`blockFixed_glsEstimate_inr`, `blockRandom_glsEstimate_inr`,
  `blockRandom_glsEstimate_eq_blockFixed`), for every `σ² ≥ 0`.

Without balance the two estimates differ: a design with a two arm study and a single arm study
gives `1` with fixed baselines and `1/4` with random baselines for the same data (in the
examples file). This is the joint modeling of baselines and relative effects that Dias et al.
(2013) and Dias and Ades (2016) advise against.

## Main definitions

* `blockFixedDesign`, `blockRandomDesign`, `blockStudyMatrix`, `blockRandomCov`,
  `blockColumnMean`.

## Main results

* `glsEstimate_eq_of_residual`, `integral_glsEstimate_shift`,
  `integral_glsEstimate_shift_of_mem`.
* `posDef_smul_one_add_smul_mul_transpose`, `blockFixed_glsEstimate_inr`,
  `blockRandom_glsEstimate_inr`, `blockRandom_glsEstimate_eq_blockFixed`.

## References

* S. Dias, N. J. Welton, A. J. Sutton and A. E. Ades, *Evidence Synthesis for Decision Making 5:
  The Baseline Natural History Model*, Medical Decision Making 33 (2013).
* S. Dias and A. E. Ades, *Absolute or relative effects? Arm-based synthesis of trial data*,
  Research Synthesis Methods 7 (2016).
* A. Béliveau, S. Goring, R. W. Platt and P. Gustafson, *Network meta-analysis of disconnected
  networks: How dangerous are random baseline treatment effects?*, Research Synthesis Methods
  8 (2017).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory

section Characterization

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

/-- **The generalized least squares estimate from a residual certificate.** If `V` is positive
definite, `X` has full column rank, and some `w` satisfies `V w = y - X β` and `Xᵀ w = 0`, then
`β` is the generalized least squares estimate of `y`. -/
theorem glsEstimate_eq_of_residual {X : Matrix n p ℝ} {V : Matrix n n ℝ} (hV : V.PosDef)
    (hX : Function.Injective X.mulVec) {y : n → ℝ} {β : p → ℝ} {w : n → ℝ}
    (hw : V *ᵥ w = y - X *ᵥ β) (hXw : Xᵀ *ᵥ w = 0) : glsEstimate X V y = β := by
  have hM := isUnit_gram_inv hV hX
  have hVinv : V⁻¹ *ᵥ (y - X *ᵥ β) = w := by
    rw [← hw, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hV.isUnit),
      one_mulVec]
  have key : (Xᵀ * V⁻¹ * X) *ᵥ β = Xᵀ *ᵥ (V⁻¹ *ᵥ y) := by
    have h0 : Xᵀ *ᵥ (V⁻¹ *ᵥ (y - X *ᵥ β)) = 0 := by rw [hVinv, hXw]
    rw [mulVec_sub, mulVec_sub, sub_eq_zero] at h0
    rw [h0, mulVec_mulVec, mulVec_mulVec]
  exact mulVec_injective_iff_isUnit.2 hM ((gram_mulVec_glsEstimate hM y).trans key.symm)

/-- **The bias from a shift of the means.** If the integrable data `Y` have means `X β + s`, the
expected generalized least squares estimate is `β + G s`, with `G = (Xᵀ V⁻¹ X)⁻¹ Xᵀ V⁻¹`. -/
theorem integral_glsEstimate_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : n → Ω → ℝ} (hY : ∀ i, Integrable (Y i) μ) {X : Matrix n p ℝ} {V : Matrix n n ℝ}
    (hV : V.PosDef) (hX : Function.Injective X.mulVec) {β : p → ℝ} {s : n → ℝ}
    (hmean : ∀ i, ∫ ω, Y i ω ∂μ = (X *ᵥ β) i + s i) (k : p) :
    ∫ ω, glsEstimate X V (fun i => Y i ω) k ∂μ = β k + (glsMatrix X V *ᵥ s) k := by
  simp only [glsEstimate]
  rw [integral_matrix_mulVec hY, show (fun i => ∫ ω, Y i ω ∂μ) = X *ᵥ β + s from funext hmean,
    mulVec_add, mulVec_mulVec, glsMatrix_mul_self hV hX, one_mulVec, Pi.add_apply]

/-- **A shift in the column space passes in full.** If the means are `X β + X γ`, the expected
generalized least squares estimate is `β + γ`. -/
theorem integral_glsEstimate_shift_of_mem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : n → Ω → ℝ} (hY : ∀ i, Integrable (Y i) μ) {X : Matrix n p ℝ} {V : Matrix n n ℝ}
    (hV : V.PosDef) (hX : Function.Injective X.mulVec) {β γ : p → ℝ}
    (hmean : ∀ i, ∫ ω, Y i ω ∂μ = (X *ᵥ β) i + (X *ᵥ γ) i) (k : p) :
    ∫ ω, glsEstimate X V (fun i => Y i ω) k ∂μ = β k + γ k := by
  rw [integral_glsEstimate_shift hY hV hX hmean, mulVec_mulVec, glsMatrix_mul_self hV hX,
    one_mulVec]

omit [Fintype n] in
/-- **The covariance of a random baseline is positive definite**: `v I + σ² Z Zᵀ` for `v > 0`,
`σ² ≥ 0` and any matrix `Z`. -/
theorem posDef_smul_one_add_smul_mul_transpose {m : Type*} [Fintype m] {v σ2 : ℝ} (hv : 0 < v)
    (hσ : 0 ≤ σ2) (Z : Matrix n m ℝ) : (v • (1 : Matrix n n ℝ) + σ2 • (Z * Zᵀ)).PosDef := by
  refine (Matrix.PosDef.one.smul hv).add_posSemidef (Matrix.PosSemidef.smul ?_ hσ)
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose Z

end Characterization

/-! ### Complete block designs -/

section Block

variable {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

/-- The sum of the indicator coefficients of the basic parameters is the padded parameter. -/
theorem sum_ite_val_eq_padReference (r : K) (g : {k // k ≠ r} → ℝ) (t : K) :
    ∑ k : {k // k ≠ r}, (if k.1 = t then g k else 0) = padReference r g t := by
  by_cases ht : t = r
  · subst ht
    rw [padReference_self]
    exact Finset.sum_eq_zero fun k _ => ite_eq_right_iff.2 fun h => absurd h k.2
  · rw [padReference_of_ne ht, Fintype.sum_eq_single ⟨t, ht⟩]
    · simp
    · intro k hk
      exact ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) hk

/-- The **fixed baseline design of a complete block**: arm `(j, k)` has mean `μ_j + d̃_k`. -/
def blockFixedDesign (r : K) : Matrix (J × K) (J ⊕ {k // k ≠ r}) ℝ :=
  Matrix.of fun x => Sum.elim (fun j => if j = x.1 then 1 else 0)
    (fun k => if k.1 = x.2 then 1 else 0)

/-- The **random baseline design of a complete block**: arm `(j, k)` has mean `m + d̃_k`. -/
def blockRandomDesign (r : K) : Matrix (J × K) (Unit ⊕ {k // k ≠ r}) ℝ :=
  Matrix.of fun x => Sum.elim (fun _ => 1) (fun k => if k.1 = x.2 then 1 else 0)

/-- The **study incidence** `Z` of a complete block: `Z_{(j, k), j'} = 1[j = j']`. -/
def blockStudyMatrix : Matrix (J × K) J ℝ := Matrix.of fun x j => if x.1 = j then 1 else 0

/-- The **covariance of the arm estimates with a random baseline**: `v I + σ² Z Zᵀ`, arm errors of
variance `v` and a study baseline of variance `σ²` shared by the arms of a study. -/
def blockRandomCov (v σ2 : ℝ) : Matrix (J × K) (J × K) ℝ :=
  v • 1 + σ2 • (blockStudyMatrix * blockStudyMatrixᵀ)

/-- The **treatment column mean** `ȳ_{·k}` of a complete block. -/
noncomputable def blockColumnMean (y : J × K → ℝ) (k : K) : ℝ :=
  (∑ j, y (j, k)) / Fintype.card J

theorem blockFixedDesign_mulVec (r : K) (β : J ⊕ {k // k ≠ r} → ℝ) (x : J × K) :
    (blockFixedDesign r *ᵥ β) x = β (Sum.inl x.1) + padReference r (β ∘ Sum.inr) x.2 := by
  simp only [blockFixedDesign, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [sum_ite_val_eq_padReference]
  rfl

omit [Fintype J] [DecidableEq J] in
theorem blockRandomDesign_mulVec (r : K) (β : Unit ⊕ {k // k ≠ r} → ℝ) (x : J × K) :
    (blockRandomDesign r *ᵥ β) x = β (Sum.inl ()) + padReference r (β ∘ Sum.inr) x.2 := by
  simp only [blockRandomDesign, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.univ_unique,
    Finset.sum_singleton]
  rw [sum_ite_val_eq_padReference]
  rfl

omit [DecidableEq K] in
theorem blockStudyMatrix_transpose_mulVec (u : J × K → ℝ) (j : J) :
    (blockStudyMatrixᵀ *ᵥ u) j = ∑ k, u (j, k) := by
  simp only [blockStudyMatrix, mulVec, dotProduct, transpose_apply, Matrix.of_apply, ite_mul,
    one_mul, zero_mul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    exact Finset.sum_eq_zero fun k _ => by simp [hj']
  · simp

theorem blockRandomCov_mulVec (v σ2 : ℝ) (w : J × K → ℝ) (x : J × K) :
    (blockRandomCov v σ2 *ᵥ w) x = v * w x + σ2 * ∑ k, w (x.1, k) := by
  rw [blockRandomCov, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 2
  simp only [mulVec, dotProduct, blockStudyMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact blockStudyMatrix_transpose_mulVec w x.1

/-- The fixed baseline design of a complete block with at least one study has full column rank. -/
theorem blockFixedDesign_injective [Nonempty J] (r : K) :
    Function.Injective (blockFixedDesign (J := J) r).mulVec := by
  intro β β' h
  have e : ∀ x : J × K, β (Sum.inl x.1) + padReference r (β ∘ Sum.inr) x.2 =
      β' (Sum.inl x.1) + padReference r (β' ∘ Sum.inr) x.2 := fun x => by
    rw [← blockFixedDesign_mulVec, ← blockFixedDesign_mulVec, h]
  have hμ : ∀ j, β (Sum.inl j) = β' (Sum.inl j) := fun j => by simpa using e (j, r)
  funext i
  rcases i with j | k
  · exact hμ j
  · obtain ⟨j⟩ := ‹Nonempty J›
    have := e (j, k.1)
    simp only [padReference_val, Function.comp_apply, hμ j] at this
    linarith

omit [Fintype J] [DecidableEq J] in
/-- The random baseline design of a complete block with at least one study has full column
rank. -/
theorem blockRandomDesign_injective [Nonempty J] (r : K) :
    Function.Injective (blockRandomDesign (J := J) r).mulVec := by
  intro β β' h
  have e : ∀ x : J × K, β (Sum.inl ()) + padReference r (β ∘ Sum.inr) x.2 =
      β' (Sum.inl ()) + padReference r (β' ∘ Sum.inr) x.2 := fun x => by
    rw [← blockRandomDesign_mulVec, ← blockRandomDesign_mulVec, h]
  obtain ⟨j⟩ := ‹Nonempty J›
  have hm : β (Sum.inl ()) = β' (Sum.inl ()) := by simpa using e (j, r)
  funext i
  rcases i with ⟨⟩ | k
  · exact hm
  · have := e (j, k.1)
    simp only [padReference_val, Function.comp_apply, hm] at this
    linarith

omit [Fintype K] [DecidableEq J] [DecidableEq K] in
/-- The column deviations of a complete block sum to zero over the studies. -/
theorem sum_sub_blockColumnMean [Nonempty J] (y : J × K → ℝ) (k : K) :
    ∑ j, (y (j, k) - blockColumnMean y k) = 0 := by
  have hJ : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, blockColumnMean,
    mul_div_cancel₀ _ hJ, sub_self]

/-- **Fixed baselines in a complete block**: the estimate of the basic parameter of `k ≠ r` is the
difference of column means `ȳ_{·k} - ȳ_{·r}`, for every arm variance `v > 0`. -/
theorem blockFixed_glsEstimate_inr [Nonempty J] (r : K) {v : ℝ} (hv : 0 < v) (y : J × K → ℝ)
    (k : {k // k ≠ r}) :
    glsEstimate (blockFixedDesign r) (v • (1 : Matrix (J × K) (J × K) ℝ)) y (Sum.inr k) =
      blockColumnMean y k.1 - blockColumnMean y r := by
  have : Nonempty K := ⟨r⟩
  have hK : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set c : K → ℝ := blockColumnMean y with hc
  set ρ : J → ℝ := fun j => (∑ k, y (j, k)) / Fintype.card K with hρ
  set g : ℝ := (∑ k, c k) / Fintype.card K with hg
  let β : J ⊕ {k // k ≠ r} → ℝ := Sum.elim (fun j => ρ j - g + c r) (fun k => c k.1 - c r)
  have hpad : ∀ t, padReference r (β ∘ Sum.inr) t = c t - c r := fun t => by
    by_cases ht : t = r
    · subst ht; simp
    · simp [padReference_of_ne ht, β]
  have hfit : ∀ x : J × K, (blockFixedDesign r *ᵥ β) x = ρ x.1 - g + c x.2 := fun x => by
    rw [blockFixedDesign_mulVec, hpad]; simp only [β, Sum.elim_inl]; ring
  let e : J × K → ℝ := fun x => y x - (ρ x.1 - g + c x.2)
  have hrow : ∀ j, ∑ k, e (j, k) = 0 := fun j => by
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [hρ, hg]
    field_simp
    ring
  have hcol : ∀ k, ∑ j, e (j, k) = 0 := fun k => by
    have hsum : ∑ j, ρ j = Fintype.card J * g := by
      simp only [hρ, hg, hc, blockColumnMean, ← Finset.sum_div]
      rw [Finset.sum_comm]
      have hJ : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      field_simp
    have := sum_sub_blockColumnMean y k
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at this ⊢
    rw [hsum]
    linarith
  have hres : glsEstimate (blockFixedDesign r) (v • (1 : Matrix (J × K) (J × K) ℝ)) y = β := by
    refine glsEstimate_eq_of_residual (w := fun x => e x / v) (Matrix.PosDef.one.smul hv)
      (blockFixedDesign_injective r) ?_ ?_
    · funext x
      rw [smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hfit]
      simp only [e]
      field_simp
    · funext i
      simp only [mulVec, dotProduct, transpose_apply, blockFixedDesign, Matrix.of_apply,
        Pi.zero_apply, Fintype.sum_prod_type]
      rcases i with j | k
      · simp only [Sum.elim_inl, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single j]
        · simp only [ite_true]
          rw [← Finset.sum_div, hrow, zero_div]
        · intro j' _ hj'; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hj']
        · simp
      · simp only [Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        rw [← Finset.sum_div, hcol, zero_div]
  rw [hres]
  rfl

/-- **Random baselines in a complete block**: with covariance `v I + σ² Z Zᵀ`, `v > 0` and
`σ² ≥ 0`, the estimate of the basic parameter of `k ≠ r` is the difference of column means
`ȳ_{·k} - ȳ_{·r}`. -/
theorem blockRandom_glsEstimate_inr [Nonempty J] (r : K) {v σ2 : ℝ} (hv : 0 < v) (hσ : 0 ≤ σ2)
    (y : J × K → ℝ) (k : {k // k ≠ r}) :
    glsEstimate (blockRandomDesign r) (blockRandomCov v σ2) y (Sum.inr k) =
      blockColumnMean y k.1 - blockColumnMean y r := by
  set c : K → ℝ := blockColumnMean y with hc
  let β : Unit ⊕ {k // k ≠ r} → ℝ := Sum.elim (fun _ => c r) (fun k => c k.1 - c r)
  have hpad : ∀ t, padReference r (β ∘ Sum.inr) t = c t - c r := fun t => by
    by_cases ht : t = r
    · subst ht; simp
    · simp [padReference_of_ne ht, β]
  have hfit : ∀ x : J × K, (blockRandomDesign r *ᵥ β) x = c x.2 := fun x => by
    rw [blockRandomDesign_mulVec, hpad]; simp only [β, Sum.elim_inl]; ring
  let e : J × K → ℝ := fun x => y x - c x.2
  let sj : J → ℝ := fun j => ∑ k, e (j, k)
  have hcol : ∀ k, ∑ j, e (j, k) = 0 := fun k => sum_sub_blockColumnMean y k
  have hS : ∑ j, sj j = 0 := by
    simp only [sj]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ => hcol k
  have hden : 0 < v + Fintype.card K * σ2 := by
    have := mul_nonneg (Nat.cast_nonneg (Fintype.card K) : (0 : ℝ) ≤ Fintype.card K) hσ
    linarith
  set α : ℝ := σ2 / (v + Fintype.card K * σ2) with hα
  let w : J × K → ℝ := fun x => (e x - α * sj x.1) / v
  have hwsum : ∀ j, ∑ k, w (j, k) = (sj j - Fintype.card K * (α * sj j)) / v := fun j => by
    simp only [w, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, sj]
  have hres : glsEstimate (blockRandomDesign r) (blockRandomCov v σ2) y = β := by
    refine glsEstimate_eq_of_residual (w := w)
      (posDef_smul_one_add_smul_mul_transpose hv hσ _) (blockRandomDesign_injective r) ?_ ?_
    · funext x
      change (blockRandomCov v σ2 *ᵥ w) x = _
      rw [blockRandomCov_mulVec, hwsum, Pi.sub_apply, hfit]
      simp only [w, e, hα]
      field_simp
      ring
    · funext i
      simp only [mulVec, dotProduct, transpose_apply, blockRandomDesign, Matrix.of_apply,
        Pi.zero_apply, Fintype.sum_prod_type]
      rcases i with ⟨⟩ | k
      · simp only [Sum.elim_inl, one_mul]
        rw [Finset.sum_congr rfl fun j _ => hwsum j, ← Finset.sum_div]
        simp only [← mul_assoc, ← one_sub_mul, ← Finset.mul_sum]
        rw [hS]
        simp
      · simp only [Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        simp only [w, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hcol, hS]
        simp
  rw [hres]
  rfl

/-- **Balance: random baselines do not change a complete block design.** If every study has an
arm for every treatment, fixed baselines (covariance `v I`) and random baselines (covariance
`v I + σ² Z Zᵀ`, any `σ² ≥ 0`) give the same estimate of every basic parameter. -/
theorem blockRandom_glsEstimate_eq_blockFixed [Nonempty J] (r : K) {v σ2 : ℝ} (hv : 0 < v)
    (hσ : 0 ≤ σ2) (y : J × K → ℝ) (k : {k // k ≠ r}) :
    glsEstimate (blockRandomDesign r) (blockRandomCov v σ2) y (Sum.inr k) =
      glsEstimate (blockFixedDesign r) (v • (1 : Matrix (J × K) (J × K) ℝ)) y (Sum.inr k) := by
  rw [blockRandom_glsEstimate_inr r hv hσ, blockFixed_glsEstimate_inr r hv]

end Block

end NetworkMetaAnalysis

end CausalInference
