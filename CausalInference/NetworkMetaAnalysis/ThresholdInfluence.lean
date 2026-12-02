/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ArmContrastEquivalence
public import CausalInference.NetworkMetaAnalysis.ThresholdDecision

/-!
# The influence of a data point on a network estimate

The generalized least squares estimate `β̂(y) = G y`, `G = (Xᵀ V⁻¹ X)⁻¹ Xᵀ V⁻¹` (`glsMatrix`),
is linear in the data. Moving data point `m` by `β` therefore moves the estimate by `β` times
column `m` of `G`, and a perturbation vector `δ` moves it by `G δ`. This is the exact form of
the influence used in threshold analysis (Phillippo et al. 2018); for the decision it reduces
the question of `ThresholdDecision.lean` to the thresholds `-(d̂_k - d̂_a) / (G_{k m} - G_{a m})`.

In a network with reference treatment `r` the estimated level of treatment `k` is the padded
estimate `networkLevels` (`0` at `r`). Its contrasts, and hence every recommendation and every
invariant interval, do not depend on the reference treatment of a connected network.

## Main definitions

* `glsInfluence X V m`: column `m` of `glsMatrix X V`, the influence of data point `m`.
* `networkLevels tail head r V y`: the estimated levels with reference `r`.
* `changeReference r r'`: the matrix taking basic parameters with reference `r` to those with
  reference `r'`.

## Main results

* `glsEstimate_add_data`, `glsEstimate_smul_data`: linearity in the data.
* `glsEstimate_add_smul_single`: moving data point `m` by `β` moves the estimate by
  `β • glsInfluence X V m`; `glsEstimate_add_perturbation`: a perturbation `δ` moves it by
  `G δ`; `glsEstimate_bias_adjust`: subtracting a bias `b` from data point `m` is the move
  `β = -b`.
* `isBest_glsEstimate_iff`, `mem_decisionRegion_glsEstimate_iff`: the recommendation after the
  move is unchanged exactly when `β` is in the invariant interval of the influence column (when
  `δ` is in the decision region of `G`).
* `glsInvariantSet_smul`: rescaling the data rescales the invariant interval.
* `glsEstimate_eq_mulVec_of_mul_eq`: two designs with the same column space give estimates
  related by the change of parameters.
* `networkLevels_changeReference`, `networkLevels_sub_eq`: the levels with reference `r'` are
  those with reference `r` shifted by a constant, so the contrasts are the same;
  `isBest_networkLevels_iff`: the recommendation, and every invariant interval, is the same for
  every reference treatment.

## References

* D. M. Phillippo, S. Dias, A. E. Ades, V. Didelez and N. J. Welton, *Sensitivity of treatment
  recommendations to bias in network meta-analysis*, Journal of the Royal Statistical Society
  Series A 181 (2018).
* D. M. Caldwell, A. E. Ades, S. Dias, S. Watkins, T. Li, K. Taske, R. Naidoo and N. J. Welton,
  *A threshold analysis assessed the credibility of conclusions from network meta-analysis*,
  Journal of Clinical Epidemiology 80 (2016).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix

open scoped Pointwise

/-! ### Linearity in the data -/

section Linear

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
  (X : Matrix n p ℝ) (V : Matrix n n ℝ)

/-- The **influence of data point `m`**: column `m` of the generalized least squares matrix,
the change of the estimate per unit change of `y_m`. -/
noncomputable def glsInfluence (m : n) : p → ℝ := fun j => glsMatrix X V j m

theorem glsEstimate_add_data (y y' : n → ℝ) :
    glsEstimate X V (y + y') = glsEstimate X V y + glsEstimate X V y' := by
  simp [glsEstimate, mulVec_add]

theorem glsEstimate_smul_data (c : ℝ) (y : n → ℝ) :
    glsEstimate X V (c • y) = c • glsEstimate X V y := by
  simp [glsEstimate, mulVec_smul]

/-- **A perturbation vector moves the estimate by `G δ`.** -/
theorem glsEstimate_add_perturbation (y δ : n → ℝ) :
    glsEstimate X V (y + δ) = glsEstimate X V y + glsMatrix X V *ᵥ δ :=
  glsEstimate_add_data X V y δ

/-- **Moving one data point.** If data point `m` moves by `β`, the estimate moves by `β` times
the influence of `m`. -/
theorem glsEstimate_add_smul_single (y : n → ℝ) (m : n) (β : ℝ) :
    glsEstimate X V (y + β • Pi.single m 1) = glsEstimate X V y + β • glsInfluence X V m := by
  rw [glsEstimate_add_perturbation, mulVec_smul, mulVec_single_one]
  rfl

/-- **Bias adjustment is the same operation.** Adjusting data point `m` for a bias `b`
(replacing `y_m` by `y_m - b`) is the move `β = -b`: the adjusted estimate is
`β̂(y) - b • glsInfluence m`. The threshold for the bias `b` is minus the threshold for the
move `β`. -/
theorem glsEstimate_bias_adjust (y : n → ℝ) (m : n) (b : ℝ) :
    glsEstimate X V (y - Pi.single m b) = glsEstimate X V y + (-b) • glsInfluence X V m := by
  rw [← glsEstimate_add_smul_single, sub_eq_add_neg]
  congr 2
  ext i
  by_cases h : i = m
  · subst h; simp
  · simp [h]

/-- **The recommendation after moving one data point.** `k` is strictly best after the move
`β` of data point `m` exactly when `β` lies in the invariant set of the influence of `m`; by
`decisionInvariantSet_eq_of_isBest` this is the open interval between the greatest negative and
the least positive threshold `-(β̂_k - β̂_a) / (G_{k m} - G_{a m})`. -/
theorem isBest_glsEstimate_iff (y : n → ℝ) (m : n) (k : p) (β : ℝ) :
    IsBest (glsEstimate X V (y + β • Pi.single m 1)) k ↔
      β ∈ decisionInvariantSet (glsEstimate X V y) (glsInfluence X V m) k := by
  rw [glsEstimate_add_smul_single]
  rfl

/-- **Several data points at once**: `k` stays strictly best after the perturbation `δ` exactly
when `δ` is in the decision region of `G`, an open convex set (`convex_decisionRegion`,
`isOpen_decisionRegion`). -/
theorem mem_decisionRegion_glsEstimate_iff (y δ : n → ℝ) (k : p) :
    IsBest (glsEstimate X V (y + δ)) k ↔
      δ ∈ decisionRegion (glsEstimate X V y) (glsMatrix X V) k := by
  rw [glsEstimate_add_perturbation]
  rfl

/-- **Rescaling the data rescales the invariant interval.** For `c > 0`, the invariant set of the
data `c • y` is `c` times that of `y`: thresholds are in the units of the data. -/
theorem glsInvariantSet_smul (y : n → ℝ) (m : n) (k : p) {c : ℝ} (hc : 0 < c) :
    decisionInvariantSet (glsEstimate X V (c • y)) (glsInfluence X V m) k =
      c • decisionInvariantSet (glsEstimate X V y) (glsInfluence X V m) k := by
  rw [glsEstimate_smul_data]
  exact (decisionInvariantSet_smul _ _ k hc).2

end Linear

/-! ### Change of parameters -/

section Reparam

variable {n p q : Type*} [Fintype n] [Fintype p] [Fintype q] [DecidableEq n] [DecidableEq p]
  [DecidableEq q]

/-- **Designs with the same column space.** If `X = X' T`, `X' = X T'` and both Gram matrices
are invertible, the estimate with design `X'` is `T` times the estimate with design `X`. -/
theorem glsEstimate_eq_mulVec_of_mul_eq {X : Matrix n p ℝ} {X' : Matrix n q ℝ}
    {V : Matrix n n ℝ} {T : Matrix q p ℝ} {T' : Matrix p q ℝ} (hXT : X = X' * T)
    (hX'T : X' = X * T') (hM : IsUnit (Xᵀ * V⁻¹ * X)) (hM' : IsUnit (X'ᵀ * V⁻¹ * X'))
    (y : n → ℝ) : glsEstimate X' V y = T *ᵥ glsEstimate X V y := by
  refine glsEstimate_eq_of_normal hM' ?_
  have hn := gram_mulVec_glsEstimate hM y
  calc (X'ᵀ * V⁻¹ * X') *ᵥ (T *ᵥ glsEstimate X V y)
      = X'ᵀ *ᵥ (V⁻¹ *ᵥ (X *ᵥ glsEstimate X V y)) := by
        rw [hXT]; simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = T'ᵀ *ᵥ ((Xᵀ * V⁻¹ * X) *ᵥ glsEstimate X V y) := by
        rw [hX'T, transpose_mul]; simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = X'ᵀ *ᵥ (V⁻¹ *ᵥ y) := by
        rw [hn, hX'T, transpose_mul]; simp only [mulVec_mulVec, Matrix.mul_assoc]

end Reparam

/-! ### The reference treatment -/

section Reference

variable {E K : Type*} [Fintype E] [Fintype K] [DecidableEq E] [DecidableEq K]

/-- The **estimated levels** of a network with reference treatment `r`: the generalized least
squares estimate of the basic parameters, padded with `0` at `r`. -/
noncomputable def networkLevels (tail head : E → K) (r : K) (V : Matrix E E ℝ) (y : E → ℝ) :
    K → ℝ :=
  padReference r (glsEstimate (reducedDesign tail head r) V y)

/-- The **change of reference treatment** from `r` to `r'`: it takes basic parameters `φ` with
reference `r` to `φ'_j = φ̃_j - φ̃_{r'}`, with `φ̃` the padded levels
(`padReference_changeReference`). -/
def changeReference (r r' : K) : Matrix {k // k ≠ r'} {k // k ≠ r} ℝ :=
  Matrix.of fun j i => (if i.1 = j.1 then 1 else 0) - (if i.1 = r' then 1 else 0)

theorem sum_indicator_padReference (r k : K) (φ : {k // k ≠ r} → ℝ) :
    ∑ i : {k // k ≠ r}, (if i.1 = k then 1 else 0) * φ i = padReference r φ k := by
  by_cases hk : k = r
  · subst hk
    rw [padReference_self]
    exact Finset.sum_eq_zero fun i _ => by simp [i.2]
  · rw [padReference_of_ne hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hi
      have : i.1 ≠ k := fun h => hi (Subtype.ext h)
      simp [this]
    · simp

theorem padReference_changeReference (r r' : K) (φ : {k // k ≠ r} → ℝ) (k : K) :
    padReference r' (changeReference r r' *ᵥ φ) k = padReference r φ k - padReference r φ r' := by
  by_cases hk : k = r'
  · subst hk; simp
  · rw [padReference_of_ne hk]
    simp only [mulVec, dotProduct, changeReference, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib]
    rw [sum_indicator_padReference, sum_indicator_padReference]

omit [Fintype E] [DecidableEq E] in
theorem reducedDesign_eq_mul_changeReference (tail head : E → K) (r r' : K) :
    reducedDesign tail head r = reducedDesign tail head r' * changeReference r r' := by
  have key : ∀ φ, reducedDesign tail head r *ᵥ φ =
      (reducedDesign tail head r' * changeReference r r') *ᵥ φ := by
    intro φ
    funext e
    rw [← mulVec_mulVec, reducedDesign_mulVec_apply, reducedDesign_mulVec_apply,
      padReference_changeReference, padReference_changeReference]
    ring
  ext e i
  have := congrFun (key (Pi.single i 1)) e
  simpa [mulVec_single_one] using this

/-- **Changing the reference treatment shifts the levels by a constant.** In a connected network
with positive definite `V`, the levels with reference `r'` are those with reference `r` minus
the level of `r'`. -/
theorem networkLevels_changeReference {tail head : E → K}
    (hconn : (comparisonGraph tail head).Connected) {V : Matrix E E ℝ} (hV : V.PosDef)
    (r r' : K) (y : E → ℝ) (k : K) :
    networkLevels tail head r' V y k =
      networkLevels tail head r V y k - networkLevels tail head r V y r' := by
  have hM : ∀ s, IsUnit ((reducedDesign tail head s)ᵀ * V⁻¹ * reducedDesign tail head s) :=
    fun s => isUnit_gram_inv hV ((reducedDesign_injective_iff tail head s).2 hconn)
  rw [networkLevels, glsEstimate_eq_mulVec_of_mul_eq (reducedDesign_eq_mul_changeReference _ _ r r')
    (reducedDesign_eq_mul_changeReference _ _ r' r) (hM r) (hM r') y,
    padReference_changeReference]
  rfl

/-- **The contrasts do not depend on the reference treatment** of a connected network. -/
theorem networkLevels_sub_eq {tail head : E → K} (hconn : (comparisonGraph tail head).Connected)
    {V : Matrix E E ℝ} (hV : V.PosDef) (r r' : K) (y : E → ℝ) (k a : K) :
    networkLevels tail head r' V y k - networkLevels tail head r' V y a =
      networkLevels tail head r V y k - networkLevels tail head r V y a := by
  rw [networkLevels_changeReference hconn hV r r', networkLevels_changeReference hconn hV r r']
  ring

/-- **The recommendation does not depend on the reference treatment.** In a connected network
with positive definite `V`, `k` is strictly best with reference `r'` exactly when it is with
reference `r`, for every data vector; in particular the invariant set
`{β | IsBest (networkLevels … (y + β • Pi.single m 1)) k}` and the decision region of a
perturbation are the same for every reference. -/
theorem isBest_networkLevels_iff {tail head : E → K}
    (hconn : (comparisonGraph tail head).Connected) {V : Matrix E E ℝ} (hV : V.PosDef)
    (r r' : K) (y : E → ℝ) (k : K) :
    IsBest (networkLevels tail head r' V y) k ↔ IsBest (networkLevels tail head r V y) k := by
  refine forall_congr' fun a => imp_congr_right fun _ => ?_
  rw [← sub_pos, networkLevels_sub_eq hconn hV r r' y k a, sub_pos]

/-- **The influence on the levels.** Moving data point `m` by `β` moves the levels with
reference `r` by `β` times the padded influence of `m`. -/
theorem networkLevels_add_smul_single (tail head : E → K) (r : K) (V : Matrix E E ℝ)
    (y : E → ℝ) (m : E) (β : ℝ) :
    networkLevels tail head r V (y + β • Pi.single m 1) =
      networkLevels tail head r V y +
        β • padReference r (glsInfluence (reducedDesign tail head r) V m) := by
  rw [networkLevels, glsEstimate_add_smul_single, padReference_add, padReference_smul]
  rfl

end Reference

end NetworkMetaAnalysis

end CausalInference
