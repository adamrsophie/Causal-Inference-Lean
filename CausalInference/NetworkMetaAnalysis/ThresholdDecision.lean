/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Instances.Matrix

/-!
# Decision thresholds for a recommendation that moves linearly

A treatment recommendation is read off a vector of estimates `d : ι → ℝ`: the treatment `k`
with the greatest estimate (for an outcome where larger is better). When one data point moves
by `β`, every estimate moves linearly, `d + β • h`, where `h` is the influence of that data
point on the estimates (`ThresholdInfluence.lean` computes `h` for generalized least squares
and for the penalized estimate with a normal prior). This file is the algebra of the question
asked by threshold analysis (Caldwell et al. 2016; Phillippo et al. 2018): for which `β` is the
recommendation unchanged?

For each other treatment `a` the gap `g_a = d_k - d_a` becomes `g_a + β s_a` with slope
`s_a = h_k - h_a`. When `s_a ≠ 0` the gap vanishes at the **threshold**
`u_a = -(d_k - d_a) / (h_k - h_a)`; when `s_a = 0` the treatment `a` never overtakes `k`.

## Main definitions

* `thresholdLower g s`, `thresholdUpper g s`: the greatest of the thresholds `-g_j / s_j` with
  `s_j > 0`, and the least of those with `s_j < 0`, in `EReal` (`⊥` and `⊤` when there is none).
* `IsBest d k`: `k` has strictly the greatest estimate. `IsWeakBest d k`: `k` has a greatest
  estimate, ties allowed. `IsBestWithin c d k`: no other treatment exceeds `k` by `c` or more
  (a decision rule with an important difference `c`).
* `KeepsOrder d P`: every pair `(x, y)` of a finite set `P` is ordered, `d y < d x`. The
  recommendation of a single best treatment, of an unordered set of the top `j` treatments
  (`topSetPairs`) and of an ordered top `j` list are instances.
* `decisionThreshold d h k a`: the threshold `-(d_k - d_a) / (h_k - h_a)`.
* `decisionInvariantSet d h k`: the set of `β` with `IsBest (d + β • h) k`.
* `decisionRegion d H k`: the perturbation vectors `δ` with `IsBest (d + H δ) k`.

## Main results

* `forall_pos_iff_threshold`, `forall_nonneg_iff_threshold`: a finite family of affine
  functions `g_j + β s_j` is positive (nonnegative) exactly when `β` lies strictly (weakly)
  between `thresholdLower` and `thresholdUpper` and the constant members are positive
  (nonnegative).
* `mem_decisionInvariantSet_iff`, `decisionInvariantSet_eq_of_isBest`: the invariant interval is
  the open interval between the greatest threshold below `0` and the least threshold above `0`
  (`thresholdLower_eq_sup_neg`, `thresholdUpper_eq_inf_pos`); a treatment with zero slope never
  overtakes (`not_overtakes_of_slope_eq`). `isWeakBest_add_smul_iff` is the closed interval for
  ties.
* `overtakes_beyond_threshold`, `eventually_isBest_nhdsGT_threshold`,
  `eventually_isBest_nhdsLT_threshold`: beyond an endpoint the treatment attaining it overtakes
  `k`; if several attain it, the one with the steepest slope becomes the unique best just beyond
  it; `affine_eq_of_tie_of_slope_eq`: two attainers with equal slopes tie for every `β`.
* `mem_bestWithin_iff`, `bestWithin_mono`: the same for the rule with an important
  difference, whose interval widens with the difference; `keepsOrder_add_smul_iff`: the same
  for any set of ordered pairs, in particular for top `j` sets and lists.
* Properties: `zero_mem_decisionInvariantSet`, `decisionInvariantSet_smul` (rescaling the
  estimates rescales the interval), `decisionInvariantSet_eq_univ` (zero influence on every
  decision contrast gives an unbounded interval), `decisionInvariantSet_mono` (the interval
  grows with the gaps).
* Multivariate perturbations: `decisionRegion_eq_iInter` (an intersection of open half-spaces),
  `convex_decisionRegion`, `isOpen_decisionRegion`, `zero_mem_decisionRegion`,
  `smul_mem_decisionRegion_iff` (along a direction the scalar result holds).

## References

* D. M. Caldwell, A. E. Ades, S. Dias, S. Watkins, T. Li, N. Taske, B. Naidoo and N. J. Welton,
  *A threshold analysis assessed the credibility of conclusions from network meta-analysis*,
  Journal of Clinical Epidemiology 80 (2016).
* D. M. Phillippo, S. Dias, A. E. Ades, V. Didelez and N. J. Welton, *Sensitivity of treatment
  recommendations to bias in network meta-analysis*, Journal of the Royal Statistical Society
  Series A 181 (2018).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Filter Topology Set Matrix

open scoped Pointwise

/-! ### Positivity of a finite family of affine functions -/

section Affine

variable {J : Type*} [Fintype J]

/-- The **lower end** of the set of `β` keeping every `g_j + β s_j` positive: the greatest
threshold `-g_j / s_j` over the members with `s_j > 0` (`⊥` if there is none). -/
noncomputable def thresholdLower (g s : J → ℝ) : EReal :=
  open Classical in
  (Finset.univ.filter fun j => 0 < s j).sup fun j => ((-g j / s j : ℝ) : EReal)

/-- The **upper end** of the set of `β` keeping every `g_j + β s_j` positive: the least
threshold `-g_j / s_j` over the members with `s_j < 0` (`⊤` if there is none). -/
noncomputable def thresholdUpper (g s : J → ℝ) : EReal :=
  open Classical in
  (Finset.univ.filter fun j => s j < 0).inf fun j => ((-g j / s j : ℝ) : EReal)

theorem pos_add_mul_iff_of_pos {g s β : ℝ} (hs : 0 < s) : 0 < g + β * s ↔ -g / s < β := by
  rw [div_lt_iff₀ hs]; constructor <;> intro h <;> linarith

theorem pos_add_mul_iff_of_neg {g s β : ℝ} (hs : s < 0) : 0 < g + β * s ↔ β < -g / s := by
  rw [lt_div_iff_of_neg hs]; constructor <;> intro h <;> linarith

theorem nonneg_add_mul_iff_of_pos {g s β : ℝ} (hs : 0 < s) : 0 ≤ g + β * s ↔ -g / s ≤ β := by
  rw [div_le_iff₀ hs]; constructor <;> intro h <;> linarith

theorem nonneg_add_mul_iff_of_neg {g s β : ℝ} (hs : s < 0) : 0 ≤ g + β * s ↔ β ≤ -g / s := by
  rw [le_div_iff_of_neg hs]; constructor <;> intro h <;> linarith

theorem coe_lt_thresholdUpper_iff {g s : J → ℝ} {β : ℝ} :
    (β : EReal) < thresholdUpper g s ↔ ∀ j, s j < 0 → β < -g j / s j := by
  classical
  rw [thresholdUpper, Finset.lt_inf_iff (EReal.coe_lt_top β)]
  simp [EReal.coe_lt_coe_iff]

theorem thresholdLower_lt_coe_iff {g s : J → ℝ} {β : ℝ} :
    thresholdLower g s < β ↔ ∀ j, 0 < s j → -g j / s j < β := by
  classical
  rw [thresholdLower, Finset.sup_lt_iff (EReal.bot_lt_coe β)]
  simp [EReal.coe_lt_coe_iff]

theorem coe_le_thresholdUpper_iff {g s : J → ℝ} {β : ℝ} :
    (β : EReal) ≤ thresholdUpper g s ↔ ∀ j, s j < 0 → β ≤ -g j / s j := by
  classical
  rw [thresholdUpper, Finset.le_inf_iff]
  simp [EReal.coe_le_coe_iff]

theorem thresholdLower_le_coe_iff {g s : J → ℝ} {β : ℝ} :
    thresholdLower g s ≤ β ↔ ∀ j, 0 < s j → -g j / s j ≤ β := by
  classical
  rw [thresholdLower, Finset.sup_le_iff]
  simp [EReal.coe_le_coe_iff]

/-- **Positivity of a finite family of affine functions.** Every `g_j + β s_j` is positive
exactly when the constant members (`s_j = 0`) are positive and `β` lies strictly between the
greatest threshold `-g_j / s_j` with `s_j > 0` and the least threshold with `s_j < 0`. -/
theorem forall_pos_iff_threshold (g s : J → ℝ) (β : ℝ) :
    (∀ j, 0 < g j + β * s j) ↔
      (∀ j, s j = 0 → 0 < g j) ∧ thresholdLower g s < β ∧ (β : EReal) < thresholdUpper g s := by
  rw [thresholdLower_lt_coe_iff, coe_lt_thresholdUpper_iff]
  constructor
  · intro h
    refine ⟨fun j hj => by simpa [hj] using h j, fun j hj => (pos_add_mul_iff_of_pos hj).1 (h j),
      fun j hj => (pos_add_mul_iff_of_neg hj).1 (h j)⟩
  · rintro ⟨h0, hlo, hhi⟩ j
    rcases lt_trichotomy (s j) 0 with hj | hj | hj
    · exact (pos_add_mul_iff_of_neg hj).2 (hhi j hj)
    · simpa [hj] using h0 j hj
    · exact (pos_add_mul_iff_of_pos hj).2 (hlo j hj)

/-- **Nonnegativity of a finite family of affine functions**, the closed form of
`forall_pos_iff_threshold`. -/
theorem forall_nonneg_iff_threshold (g s : J → ℝ) (β : ℝ) :
    (∀ j, 0 ≤ g j + β * s j) ↔
      (∀ j, s j = 0 → 0 ≤ g j) ∧ thresholdLower g s ≤ β ∧ (β : EReal) ≤ thresholdUpper g s := by
  rw [thresholdLower_le_coe_iff, coe_le_thresholdUpper_iff]
  constructor
  · intro h
    refine ⟨fun j hj => by simpa [hj] using h j,
      fun j hj => (nonneg_add_mul_iff_of_pos hj).1 (h j),
      fun j hj => (nonneg_add_mul_iff_of_neg hj).1 (h j)⟩
  · rintro ⟨h0, hlo, hhi⟩ j
    rcases lt_trichotomy (s j) 0 with hj | hj | hj
    · exact (nonneg_add_mul_iff_of_neg hj).2 (hhi j hj)
    · simpa [hj] using h0 j hj
    · exact (nonneg_add_mul_iff_of_pos hj).2 (hlo j hj)

/-- With positive constants (`g_j > 0` for all `j`), every threshold with `s_j > 0` is negative
and every threshold with `s_j < 0` is positive, so `0` lies strictly inside. -/
theorem thresholdLower_lt_zero_lt_thresholdUpper {g s : J → ℝ} (hg : ∀ j, 0 < g j) :
    thresholdLower g s < (0 : ℝ) ∧ ((0 : ℝ) : EReal) < thresholdUpper g s := by
  have := (forall_pos_iff_threshold g s 0).1 fun j => by simpa using hg j
  exact ⟨this.2.1, this.2.2⟩

/-- With positive constants the lower end is the greatest **negative** threshold: the members
with `s_j ≠ 0` and a negative threshold are exactly those with `s_j > 0`. -/
theorem thresholdLower_eq_sup_neg {g s : J → ℝ} (hg : ∀ j, 0 < g j) :
    thresholdLower g s = (Finset.univ.filter fun j => s j ≠ 0 ∧ -g j / s j < 0).sup
      fun j => ((-g j / s j : ℝ) : EReal) := by
  classical
  rw [thresholdLower]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hj
    exact ⟨hj.ne', div_neg_of_neg_of_pos (by linarith [hg j]) hj⟩
  · rintro ⟨hj, hneg⟩
    by_contra hle
    have : s j < 0 := lt_of_le_of_ne (not_lt.1 hle) hj
    have := div_pos_of_neg_of_neg (by linarith [hg j] : -g j < 0) this
    linarith

/-- With positive constants the upper end is the least **positive** threshold. -/
theorem thresholdUpper_eq_inf_pos {g s : J → ℝ} (hg : ∀ j, 0 < g j) :
    thresholdUpper g s = (Finset.univ.filter fun j => s j ≠ 0 ∧ 0 < -g j / s j).inf
      fun j => ((-g j / s j : ℝ) : EReal) := by
  classical
  rw [thresholdUpper]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hj
    exact ⟨hj.ne, div_pos_of_neg_of_neg (by linarith [hg j]) hj⟩
  · rintro ⟨hj, hpos⟩
    by_contra hle
    have : 0 < s j := lt_of_le_of_ne (not_lt.1 hle) hj.symm
    have := div_neg_of_neg_of_pos (by linarith [hg j] : -g j < 0) this
    linarith

end Affine

/-! ### The best treatment under a linear perturbation -/

section Decision

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `k` has **strictly the greatest** estimate. -/
def IsBest (d : ι → ℝ) (k : ι) : Prop := ∀ a, a ≠ k → d a < d k

/-- `k` has **a greatest** estimate; ties are allowed. -/
def IsWeakBest (d : ι → ℝ) (k : ι) : Prop := ∀ a, d a ≤ d k

/-- The **threshold** of treatment `a` against the recommended `k`: the shift `β` at which
`d_a + β h_a = d_k + β h_k`, namely `-(d_k - d_a) / (h_k - h_a)`. It is a threshold only when
`h_k ≠ h_a`; the results using it assume this. -/
noncomputable def decisionThreshold (d h : ι → ℝ) (k a : ι) : ℝ :=
  -(d k - d a) / (h k - h a)

/-- The **invariant set**: the shifts `β` of the data point with influence `h` for which `k`
stays strictly best. -/
def decisionInvariantSet (d h : ι → ℝ) (k : ι) : Set ℝ := {β | IsBest (d + β • h) k}

/-- The gaps `d_k - d_a`, indexed by the treatments other than `k`. -/
def decisionGap (d : ι → ℝ) (k : ι) (a : {a // a ≠ k}) : ℝ := d k - d a

omit [Fintype ι] [DecidableEq ι] in
theorem add_smul_lt_iff (d h : ι → ℝ) (β : ℝ) (k a : ι) :
    (d + β • h) a < (d + β • h) k ↔ 0 < (d k - d a) + β * (h k - h a) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> intro h <;> linarith

omit [Fintype ι] [DecidableEq ι] in
theorem add_smul_le_iff (d h : ι → ℝ) (β : ℝ) (k a : ι) :
    (d + β • h) a ≤ (d + β • h) k ↔ 0 ≤ (d k - d a) + β * (h k - h a) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> intro h <;> linarith

/-- **The invariant interval.** The treatment `k` stays strictly best after the shift `β` exactly
when every treatment with the same influence as `k` (zero slope) is below `k`, and `β` lies
strictly between the greatest threshold of the treatments with `h_a < h_k` and the least
threshold of those with `h_a > h_k`. -/
theorem mem_decisionInvariantSet_iff (d h : ι → ℝ) (k : ι) (β : ℝ) :
    β ∈ decisionInvariantSet d h k ↔
      (∀ a, a ≠ k → h k - h a = 0 → d a < d k) ∧
        thresholdLower (decisionGap d k) (decisionGap h k) < β ∧
          (β : EReal) < thresholdUpper (decisionGap d k) (decisionGap h k) := by
  have e1 : β ∈ decisionInvariantSet d h k ↔
      ∀ a : {a // a ≠ k}, 0 < decisionGap d k a + β * decisionGap h k a :=
    ⟨fun H a => (add_smul_lt_iff d h β k a).1 (H a a.2),
      fun H a ha => (add_smul_lt_iff d h β k a).2 (H ⟨a, ha⟩)⟩
  have e2 : (∀ a, a ≠ k → h k - h a = 0 → d a < d k) ↔
      ∀ a : {a // a ≠ k}, decisionGap h k a = 0 → 0 < decisionGap d k a :=
    ⟨fun H a ha => sub_pos.2 (H a a.2 ha), fun H a ha h0 => sub_pos.1 (H ⟨a, ha⟩ h0)⟩
  rw [e1, forall_pos_iff_threshold, e2]

/-- **The invariant interval of a strict recommendation.** If `k` is strictly best at `β = 0`,
the invariant set is the open interval between `thresholdLower` and `thresholdUpper` of the
gaps and slopes, and this interval contains `0`. By `thresholdLower_eq_sup_neg` and
`thresholdUpper_eq_inf_pos` its ends are the greatest negative and the least positive
threshold. -/
theorem decisionInvariantSet_eq_of_isBest {d : ι → ℝ} (h : ι → ℝ) {k : ι} (hk : IsBest d k) :
    decisionInvariantSet d h k =
      {β : ℝ | thresholdLower (decisionGap d k) (decisionGap h k) < (β : EReal) ∧
        (β : EReal) < thresholdUpper (decisionGap d k) (decisionGap h k)} ∧
    thresholdLower (decisionGap d k) (decisionGap h k) < ((0 : ℝ) : EReal) ∧
      ((0 : ℝ) : EReal) < thresholdUpper (decisionGap d k) (decisionGap h k) := by
  have hg : ∀ a, 0 < decisionGap d k a := fun a => sub_pos.2 (hk a a.2)
  refine ⟨?_, (thresholdLower_lt_zero_lt_thresholdUpper hg).1,
    (thresholdLower_lt_zero_lt_thresholdUpper hg).2⟩
  ext β
  rw [mem_decisionInvariantSet_iff]
  simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
  exact fun _ a ha _ => hk a ha

omit [Fintype ι] [DecidableEq ι] in
/-- **Zero slope: never overtakes.** A treatment with the same influence as `k` stays below `k`
for every shift exactly when it is below `k` at `β = 0`. -/
theorem not_overtakes_of_slope_eq {d h : ι → ℝ} {k a : ι} (hs : h a = h k) :
    (∀ β : ℝ, (d + β • h) a < (d + β • h) k) ↔ d a < d k := by
  refine ⟨fun H => by simpa using H 0, fun H β => ?_⟩
  rw [add_smul_lt_iff, hs, sub_self, mul_zero, add_zero]
  exact sub_pos.2 H

/-- **Ties: the closed interval.** `k` keeps a greatest estimate (ties allowed) exactly when the
treatments with zero slope are not above `k` and `β` lies in the closed interval between
`thresholdLower` and `thresholdUpper`. -/
theorem isWeakBest_add_smul_iff (d h : ι → ℝ) (k : ι) (β : ℝ) :
    IsWeakBest (d + β • h) k ↔
      (∀ a, a ≠ k → h k - h a = 0 → d a ≤ d k) ∧
        thresholdLower (decisionGap d k) (decisionGap h k) ≤ β ∧
          (β : EReal) ≤ thresholdUpper (decisionGap d k) (decisionGap h k) := by
  have e1 : IsWeakBest (d + β • h) k ↔
      ∀ a : {a // a ≠ k}, 0 ≤ decisionGap d k a + β * decisionGap h k a :=
    ⟨fun H a => (add_smul_le_iff d h β k a).1 (H a), fun H a => by
      by_cases ha : a = k
      · rw [ha]
      · exact (add_smul_le_iff d h β k a).2 (H ⟨a, ha⟩)⟩
  have e2 : (∀ a, a ≠ k → h k - h a = 0 → d a ≤ d k) ↔
      ∀ a : {a // a ≠ k}, decisionGap h k a = 0 → 0 ≤ decisionGap d k a :=
    ⟨fun H a ha => sub_nonneg.2 (H a a.2 ha), fun H a ha h0 => sub_nonneg.1 (H ⟨a, ha⟩ h0)⟩
  rw [e1, forall_nonneg_iff_threshold, e2]

omit [Fintype ι] [DecidableEq ι] in
/-- At its threshold a treatment ties with `k`. -/
theorem add_smul_eq_at_threshold (d h : ι → ℝ) {k a : ι} (hs : h k ≠ h a) :
    (d + decisionThreshold d h k a • h) a = (d + decisionThreshold d h k a • h) k := by
  have hs' : h k - h a ≠ 0 := sub_ne_zero.2 hs
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, decisionThreshold]
  field_simp
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- **Beyond the threshold, the treatment overtakes `k`.** If `a` gains on `k` as `β` grows
(`h_a > h_k`), `a` is above `k` for every `β` greater than its threshold; if `a` loses on `k`
(`h_a < h_k`), for every `β` less than its threshold. -/
theorem overtakes_beyond_threshold (d h : ι → ℝ) {k a : ι} :
    (h k < h a → ∀ β, decisionThreshold d h k a < β → (d + β • h) k < (d + β • h) a) ∧
      (h a < h k → ∀ β, β < decisionThreshold d h k a → (d + β • h) k < (d + β • h) a) := by
  refine ⟨fun hs β hβ => ?_, fun hs β hβ => ?_⟩
  · rw [add_smul_lt_iff]
    have hs' : h k - h a < 0 := sub_neg.2 hs
    rw [decisionThreshold, div_lt_iff_of_neg hs'] at hβ
    nlinarith
  · rw [add_smul_lt_iff]
    have hs' : 0 < h k - h a := sub_pos.2 hs
    rw [decisionThreshold, lt_div_iff₀ hs'] at hβ
    nlinarith

omit [Fintype ι] [DecidableEq ι] in
/-- **The steepest of the tied treatments becomes the unique best just beyond a point.** If `a`
has a greatest value of `d_b + β₀ h_b` and every other treatment tied with it at `β₀` has a
smaller slope, then for all `β > β₀` close enough to `β₀`, `a` is strictly best. -/
theorem eventually_isBest_nhdsGT [Finite ι] {d h : ι → ℝ} {a : ι} {β₀ : ℝ}
    (hweak : IsWeakBest (d + β₀ • h) a)
    (hsteep : ∀ b, b ≠ a → (d + β₀ • h) b = (d + β₀ • h) a → h b < h a) :
    ∀ᶠ β in 𝓝[>] β₀, IsBest (d + β • h) a := by
  simp only [IsBest]
  refine Filter.eventually_all.2 fun b => ?_
  by_cases hb : b = a
  · exact Filter.Eventually.of_forall fun _ hne => absurd hb hne
  rcases (hweak b).lt_or_eq with hlt | heq
  · have hc : Continuous fun β : ℝ => (d + β • h) a - (d + β • h) b := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    have := (hc.tendsto β₀).eventually (lt_mem_nhds (sub_pos.2 hlt))
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun β hβ _ => sub_pos.1 hβ
  · have hs := hsteep b hb heq
    refine eventually_nhdsWithin_of_forall fun β (hβ : β₀ < β) _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at heq ⊢
    nlinarith

omit [Fintype ι] [DecidableEq ι] in
/-- The mirror image of `eventually_isBest_nhdsGT`: just below `β₀` the tied treatment with the
least slope becomes the unique best. -/
theorem eventually_isBest_nhdsLT [Finite ι] {d h : ι → ℝ} {a : ι} {β₀ : ℝ}
    (hweak : IsWeakBest (d + β₀ • h) a)
    (hsteep : ∀ b, b ≠ a → (d + β₀ • h) b = (d + β₀ • h) a → h a < h b) :
    ∀ᶠ β in 𝓝[<] β₀, IsBest (d + β • h) a := by
  simp only [IsBest]
  refine Filter.eventually_all.2 fun b => ?_
  by_cases hb : b = a
  · exact Filter.Eventually.of_forall fun _ hne => absurd hb hne
  rcases (hweak b).lt_or_eq with hlt | heq
  · have hc : Continuous fun β : ℝ => (d + β • h) a - (d + β • h) b := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    have := (hc.tendsto β₀).eventually (lt_mem_nhds (sub_pos.2 hlt))
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun β hβ _ => sub_pos.1 hβ
  · have hs := hsteep b hb heq
    refine eventually_nhdsWithin_of_forall fun β (hβ : β < β₀) _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at heq ⊢
    nlinarith

omit [Fintype ι] [DecidableEq ι] in
/-- **Two attainers with equal slopes tie for every shift**: if `a` and `b` tie at `β₀` and
have the same influence, they tie at every `β`, so neither becomes the unique best. -/
theorem affine_eq_of_tie_of_slope_eq {d h : ι → ℝ} {a b : ι} {β₀ : ℝ}
    (htie : (d + β₀ • h) b = (d + β₀ • h) a) (hs : h b = h a) (β : ℝ) :
    (d + β • h) b = (d + β • h) a := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at htie ⊢
  rw [hs] at htie ⊢
  linarith

/-- **The treatment attaining the upper end becomes best just beyond it.** Let `k` be strictly
best and let `a` have `h_a > h_k` with the least threshold among the treatments with
`h_b > h_k`, and with the greatest slope among those attaining it. Then the upper end of the
invariant interval is the threshold of `a`, and for `β` just above it, `a` is strictly best. -/
theorem eventually_isBest_nhdsGT_threshold {d h : ι → ℝ} {k a : ι} (hk : IsBest d k)
    (hak : a ≠ k) (ha : h k < h a)
    (hmin : ∀ b, b ≠ k → h k < h b → decisionThreshold d h k a ≤ decisionThreshold d h k b)
    (hsteep : ∀ b, b ≠ k → b ≠ a → h k < h b →
      decisionThreshold d h k b = decisionThreshold d h k a → h b < h a) :
    thresholdUpper (decisionGap d k) (decisionGap h k) = (decisionThreshold d h k a : EReal) ∧
      ∀ᶠ β in 𝓝[>] decisionThreshold d h k a, IsBest (d + β • h) a := by
  set u := decisionThreshold d h k a with hu
  have hga : 0 < d k - d a := sub_pos.2 (hk a hak)
  have hsa : h k - h a < 0 := sub_neg.2 ha
  have hu0 : 0 < u := div_pos_of_neg_of_neg (by linarith) hsa
  -- `k` is weakly best at `u`, and ties there only with `a` and the other attainers
  have hgap : ∀ b, b ≠ k → 0 ≤ (d k - d b) + u * (h k - h b) ∧
      ((d k - d b) + u * (h k - h b) = 0 → h k < h b ∧ decisionThreshold d h k b = u) := by
    intro b hb
    have hgb : 0 < d k - d b := sub_pos.2 (hk b hb)
    rcases lt_trichotomy (h k) (h b) with hs | hs | hs
    · have hsb : h k - h b < 0 := sub_neg.2 hs
      have hle := hmin b hb hs
      have h1 := (nonneg_add_mul_iff_of_neg hsb).2 hle
      refine ⟨h1, fun h0 => ⟨hs, ?_⟩⟩
      rw [decisionThreshold, div_eq_iff hsb.ne]
      linarith
    · rw [hs, sub_self, mul_zero, add_zero]
      exact ⟨hgb.le, fun h0 => absurd h0 hgb.ne'⟩
    · have hsb : 0 < h k - h b := sub_pos.2 hs
      have : 0 < (d k - d b) + u * (h k - h b) := by positivity
      exact ⟨this.le, fun h0 => absurd h0 this.ne'⟩
  have htie : (d + u • h) a = (d + u • h) k := add_smul_eq_at_threshold d h ha.ne
  refine ⟨?_, eventually_isBest_nhdsGT (fun b => ?_) (fun b hb hbt => ?_)⟩
  · apply le_antisymm
    · unfold thresholdUpper
      exact Finset.inf_le (f := fun j : {a // a ≠ k} =>
        ((-decisionGap d k j / decisionGap h k j : ℝ) : EReal)) (b := ⟨a, hak⟩)
        (by simpa [decisionGap] using ha)
    · rw [coe_le_thresholdUpper_iff]
      intro j hj
      exact hmin j j.2 (sub_neg.1 hj)
  · rw [htie]
    by_cases hb : b = k
    · rw [hb]
    · exact (add_smul_le_iff d h u k b).2 (hgap b hb).1
  · by_cases hbk : b = k
    · rw [hbk]; exact ha
    · rw [htie] at hbt
      have h0 : (d k - d b) + u * (h k - h b) = 0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hbt
        linarith
      have := (hgap b hbk).2 h0
      exact hsteep b hbk hb this.1 this.2

/-- **The treatment attaining the lower end becomes best just below it**, the mirror image of
`eventually_isBest_nhdsGT_threshold`: for `a` with `h_a < h_k`, the greatest threshold among
the treatments with `h_b < h_k`, and the least slope among those attaining it, the lower end of
the invariant interval is the threshold of `a` and `a` is strictly best just below it. -/
theorem eventually_isBest_nhdsLT_threshold {d h : ι → ℝ} {k a : ι} (hk : IsBest d k)
    (hak : a ≠ k) (ha : h a < h k)
    (hmax : ∀ b, b ≠ k → h b < h k → decisionThreshold d h k b ≤ decisionThreshold d h k a)
    (hsteep : ∀ b, b ≠ k → b ≠ a → h b < h k →
      decisionThreshold d h k b = decisionThreshold d h k a → h a < h b) :
    thresholdLower (decisionGap d k) (decisionGap h k) = (decisionThreshold d h k a : EReal) ∧
      ∀ᶠ β in 𝓝[<] decisionThreshold d h k a, IsBest (d + β • h) a := by
  set u := decisionThreshold d h k a with hu
  have hga : 0 < d k - d a := sub_pos.2 (hk a hak)
  have hsa : 0 < h k - h a := sub_pos.2 ha
  have hu0 : u < 0 := div_neg_of_neg_of_pos (by linarith) hsa
  have hgap : ∀ b, b ≠ k → 0 ≤ (d k - d b) + u * (h k - h b) ∧
      ((d k - d b) + u * (h k - h b) = 0 → h b < h k ∧ decisionThreshold d h k b = u) := by
    intro b hb
    have hgb : 0 < d k - d b := sub_pos.2 (hk b hb)
    rcases lt_trichotomy (h b) (h k) with hs | hs | hs
    · have hsb : 0 < h k - h b := sub_pos.2 hs
      have h1 := (nonneg_add_mul_iff_of_pos hsb).2 (hmax b hb hs)
      refine ⟨h1, fun h0 => ⟨hs, ?_⟩⟩
      rw [decisionThreshold, div_eq_iff hsb.ne']
      linarith
    · rw [hs, sub_self, mul_zero, add_zero]
      exact ⟨hgb.le, fun h0 => absurd h0 hgb.ne'⟩
    · have hsb : h k - h b < 0 := sub_neg.2 hs
      have : 0 < (d k - d b) + u * (h k - h b) := by nlinarith
      exact ⟨this.le, fun h0 => absurd h0 this.ne'⟩
  have htie : (d + u • h) a = (d + u • h) k := add_smul_eq_at_threshold d h ha.ne'
  refine ⟨?_, eventually_isBest_nhdsLT (fun b => ?_) (fun b hb hbt => ?_)⟩
  · apply le_antisymm
    · rw [thresholdLower_le_coe_iff]
      intro j hj
      exact hmax j j.2 (sub_pos.1 hj)
    · unfold thresholdLower
      exact Finset.le_sup (f := fun j : {a // a ≠ k} =>
        ((-decisionGap d k j / decisionGap h k j : ℝ) : EReal)) (b := ⟨a, hak⟩)
        (by simpa [decisionGap] using ha)
  · rw [htie]
    by_cases hb : b = k
    · rw [hb]
    · exact (add_smul_le_iff d h u k b).2 (hgap b hb).1
  · by_cases hbk : b = k
    · rw [hbk]; exact ha
    · rw [htie] at hbt
      have h0 : (d k - d b) + u * (h k - h b) = 0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hbt
        linarith
      have := (hgap b hbk).2 h0
      exact hsteep b hbk hb this.1 this.2

/-! ### Other decision rules -/

/-- **A decision rule with an important difference** `c`: no other treatment exceeds `k`
by `c` or more. With `c = 0` it is `IsBest`. -/
def IsBestWithin (c : ℝ) (d : ι → ℝ) (k : ι) : Prop := ∀ a, a ≠ k → d a < d k + c

/-- **The invariant interval with an important difference**: the gaps `d_k - d_a` are
replaced by `d_k - d_a + c`, so the thresholds are `-(d_k - d_a + c) / (h_k - h_a)`. -/
theorem mem_bestWithin_iff (c : ℝ) (d h : ι → ℝ) (k : ι) (β : ℝ) :
    IsBestWithin c (d + β • h) k ↔
      (∀ a, a ≠ k → h k - h a = 0 → d a < d k + c) ∧
        thresholdLower (fun a => decisionGap d k a + c) (decisionGap h k) < β ∧
          (β : EReal) < thresholdUpper (fun a => decisionGap d k a + c) (decisionGap h k) := by
  have e1 : IsBestWithin c (d + β • h) k ↔
      ∀ a : {a // a ≠ k}, 0 < (decisionGap d k a + c) + β * decisionGap h k a := by
    refine ⟨fun H a => ?_, fun H a ha => ?_⟩
    · have := H a a.2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, decisionGap] at this ⊢
      linarith
    · have := H ⟨a, ha⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, decisionGap] at this ⊢
      linarith
  have e2 : (∀ a, a ≠ k → h k - h a = 0 → d a < d k + c) ↔
      ∀ a : {a // a ≠ k}, decisionGap h k a = 0 → 0 < decisionGap d k a + c := by
    refine ⟨fun H a ha => ?_, fun H a ha h0 => ?_⟩
    · have := H a a.2 ha; simp only [decisionGap]; linarith
    · have := H ⟨a, ha⟩ h0; simp only [decisionGap] at this; linarith
  rw [e1, forall_pos_iff_threshold, e2]

omit [Fintype ι] [DecidableEq ι] in
/-- **A larger important difference gives a larger invariant set.** -/
theorem bestWithin_mono {c c' : ℝ} (hc : c ≤ c') {d h : ι → ℝ} {k : ι} :
    {β : ℝ | IsBestWithin c (d + β • h) k} ⊆ {β : ℝ | IsBestWithin c' (d + β • h) k} :=
  fun _ hβ a ha => (hβ a ha).trans_le (by linarith)

/-- **Order of a set of pairs**: `d y < d x` for every pair `(x, y)` in `P`. -/
def KeepsOrder (d : ι → ℝ) (P : Finset (ι × ι)) : Prop := ∀ p ∈ P, d p.2 < d p.1

/-- The pairs `(x, y)` with `x` in a set `S` and `y` outside it: the set `S` of top treatments
is unchanged exactly when these pairs keep their order (`keepsOrder_topSetPairs_iff`). -/
def topSetPairs (S : Finset ι) : Finset (ι × ι) := S ×ˢ Sᶜ

/-- The pairs of an ordered top list `σ 0, σ 1, …`: `(σ i, σ i')` for `i < i'`, and
`(σ i, y)` for `y` outside the list. -/
def topListPairs {j : ℕ} (σ : Fin j → ι) : Finset (ι × ι) :=
  (Finset.univ.filter fun q : Fin j × Fin j => q.1 < q.2).image (fun q => (σ q.1, σ q.2)) ∪
    topSetPairs (Finset.univ.image σ)

omit [Fintype ι] in
theorem keepsOrder_topSetPairs_iff [Fintype ι] (d : ι → ℝ) (S : Finset ι) :
    KeepsOrder d (topSetPairs S) ↔ ∀ x ∈ S, ∀ y ∉ S, d y < d x := by
  simp only [KeepsOrder, topSetPairs, Finset.mem_product, Finset.mem_compl, Prod.forall]
  exact ⟨fun H x hx y hy => H x y ⟨hx, hy⟩, fun H x y hxy => H x hxy.1 y hxy.2⟩

theorem keepsOrder_topListPairs_iff {j : ℕ} (d : ι → ℝ) (σ : Fin j → ι) :
    KeepsOrder d (topListPairs σ) ↔
      (∀ i i' : Fin j, i < i' → d (σ i') < d (σ i)) ∧ ∀ i, ∀ y, (∀ i', σ i' ≠ y) → d y < d (σ i)
    := by
  simp only [KeepsOrder, topListPairs, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, topSetPairs, Finset.mem_product, Finset.mem_compl]
  constructor
  · intro H
    refine ⟨fun i i' hii' => H _ (Or.inl ⟨(i, i'), hii', rfl⟩), fun i y hy => H (σ i, y)
      (Or.inr ⟨⟨i, rfl⟩, fun ⟨i', hi'⟩ => hy i' hi'⟩)⟩
  · rintro ⟨H1, H2⟩ p (⟨q, hq, rfl⟩ | ⟨⟨i, hi⟩, hy⟩)
    · exact H1 _ _ hq
    · rw [← hi]
      exact H2 i p.2 fun i' hi' => hy ⟨i', hi'⟩

omit [Fintype ι] [DecidableEq ι] in
/-- **The invariant interval of any set of ordered pairs**, in particular of a top `j` set
(`topSetPairs`) or an ordered top `j` list (`topListPairs`): the thresholds are
`-(d_x - d_y) / (h_x - h_y)` over the pairs `(x, y)` of `P`. -/
theorem keepsOrder_add_smul_iff (d h : ι → ℝ) (P : Finset (ι × ι)) (β : ℝ) :
    KeepsOrder (d + β • h) P ↔
      (∀ p ∈ P, h p.1 - h p.2 = 0 → d p.2 < d p.1) ∧
        thresholdLower (fun p : P => d p.1.1 - d p.1.2) (fun p : P => h p.1.1 - h p.1.2) < β ∧
          (β : EReal) <
            thresholdUpper (fun p : P => d p.1.1 - d p.1.2) (fun p : P => h p.1.1 - h p.1.2) := by
  have e1 : KeepsOrder (d + β • h) P ↔
      ∀ p : P, 0 < (d p.1.1 - d p.1.2) + β * (h p.1.1 - h p.1.2) :=
    ⟨fun H p => (add_smul_lt_iff d h β _ _).1 (H p.1 p.2),
      fun H p hp => (add_smul_lt_iff d h β _ _).2 (H ⟨p, hp⟩)⟩
  have e2 : (∀ p ∈ P, h p.1 - h p.2 = 0 → d p.2 < d p.1) ↔
      ∀ p : P, h p.1.1 - h p.1.2 = 0 → 0 < d p.1.1 - d p.1.2 :=
    ⟨fun H p hp => sub_pos.2 (H p.1 p.2 hp), fun H p hp h0 => sub_pos.1 (H ⟨p, hp⟩ h0)⟩
  rw [e1, forall_pos_iff_threshold, e2]

/-! ### Properties of the invariant interval -/

omit [Fintype ι] [DecidableEq ι] in
/-- The invariant set of a strict recommendation contains `0`. -/
theorem zero_mem_decisionInvariantSet {d : ι → ℝ} (h : ι → ℝ) {k : ι} (hk : IsBest d k) :
    (0 : ℝ) ∈ decisionInvariantSet d h k := by
  simpa [decisionInvariantSet] using hk

omit [Fintype ι] [DecidableEq ι] in
/-- **Rescaling.** Multiplying every estimate by `c > 0` (as rescaling the data does for an
estimate linear in the data, with an unchanged influence) multiplies the invariant set by
`c`. -/
theorem decisionInvariantSet_smul (d h : ι → ℝ) (k : ι) {c : ℝ} (hc : 0 < c) :
    decisionInvariantSet (c • d) (c • h) k = decisionInvariantSet d h k ∧
      decisionInvariantSet (c • d) h k = c • decisionInvariantSet d h k := by
  have key : ∀ (d' : ι → ℝ), IsBest (c • d') k ↔ IsBest d' k := fun d' =>
    ⟨fun H a ha => by simpa [hc] using H a ha, fun H a ha => by
      simpa [Pi.smul_apply, smul_eq_mul] using mul_lt_mul_of_pos_left (H a ha) hc⟩
  refine ⟨Set.ext fun β => ?_, Set.ext fun β => ?_⟩
  · simp only [decisionInvariantSet, Set.mem_ofPred_eq]
    rw [← smul_comm, ← smul_add, key]
  · rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
    simp only [decisionInvariantSet, Set.mem_ofPred_eq, smul_eq_mul]
    have : c • d + β • h = c • (d + (c⁻¹ * β) • h) := by
      rw [smul_add, smul_smul, mul_inv_cancel_left₀ hc.ne']
    rw [this, key]

omit [Fintype ι] [DecidableEq ι] in
/-- **Zero influence on every decision contrast.** If the data point moves every estimate by the
same amount (`h_a = h_k` for all `a`), a strict recommendation never changes: the invariant set
is all of `ℝ`. -/
theorem decisionInvariantSet_eq_univ {d h : ι → ℝ} {k : ι} (hk : IsBest d k)
    (hh : ∀ a, h a = h k) : decisionInvariantSet d h k = Set.univ :=
  Set.eq_univ_of_forall fun _ a ha => (not_overtakes_of_slope_eq (hh a)).2 (hk a ha) _

omit [Fintype ι] [DecidableEq ι] in
/-- **Monotonicity in the gaps.** If every gap `d'_k - d'_a` is at least `d_k - d_a`, the
invariant set for `d'` contains that for `d`. -/
theorem decisionInvariantSet_mono {d d' h : ι → ℝ} {k : ι}
    (hg : ∀ a, d k - d a ≤ d' k - d' a) :
    decisionInvariantSet d h k ⊆ decisionInvariantSet d' h k := fun β hβ a ha => by
  have := hβ a ha
  rw [add_smul_lt_iff] at this ⊢
  linarith [hg a]

/-! ### Perturbation of several data points -/

/-- **The decision region**: the perturbation vectors `δ` of the data for which `k` stays
strictly best, when the estimates move by `H δ`. -/
def decisionRegion {n : Type*} [Fintype n] (d : ι → ℝ) (H : Matrix ι n ℝ) (k : ι) :
    Set (n → ℝ) := {δ | IsBest (d + H *ᵥ δ) k}

variable {n : Type*} [Fintype n]

omit [Fintype ι] [DecidableEq ι] in
/-- **The decision region is an intersection of open half-spaces**: one for each other
treatment `a`, `(H_a - H_k) ⬝ δ < d_k - d_a`, with `H_a` the row of `a`. -/
theorem decisionRegion_eq_iInter (d : ι → ℝ) (H : Matrix ι n ℝ) (k : ι) :
    decisionRegion d H k = ⋂ a : {a // a ≠ k}, {δ | (H a - H k) ⬝ᵥ δ < d k - d a} := by
  ext δ
  simp only [decisionRegion, Set.mem_ofPred_eq, Set.mem_iInter, IsBest, Pi.add_apply,
    sub_dotProduct]
  refine ⟨fun h a => ?_, fun h a ha => ?_⟩
  · have := h a a.2
    simp only [mulVec] at this
    linarith
  · have := h ⟨a, ha⟩
    simp only [mulVec]
    linarith

omit [Fintype ι] [DecidableEq ι] in
/-- **The decision region is convex**: a mixture of two perturbations that each keep the
recommendation keeps it. -/
theorem convex_decisionRegion (d : ι → ℝ) (H : Matrix ι n ℝ) (k : ι) :
    Convex ℝ (decisionRegion d H k) := by
  rw [decisionRegion_eq_iInter]
  refine convex_iInter fun a => convex_halfSpace_lt ?_ _
  exact ⟨fun x y => dotProduct_add _ x y, fun c x => dotProduct_smul c _ x⟩

omit [Fintype ι] [DecidableEq ι] in
/-- **The decision region is open**: a perturbation that keeps the recommendation keeps it after
any small enough further perturbation. -/
theorem isOpen_decisionRegion [Finite ι] (d : ι → ℝ) (H : Matrix ι n ℝ) (k : ι) :
    IsOpen (decisionRegion d H k) := by
  classical
  rw [decisionRegion_eq_iInter]
  exact isOpen_iInter_of_finite fun a => isOpen_lt
    (continuous_const.dotProduct continuous_id) continuous_const

omit [Fintype ι] [DecidableEq ι] in
theorem zero_mem_decisionRegion {d : ι → ℝ} (H : Matrix ι n ℝ) {k : ι} (hk : IsBest d k) :
    (0 : n → ℝ) ∈ decisionRegion d H k := by
  simpa [decisionRegion] using hk

omit [Fintype ι] [DecidableEq ι] in
/-- **Along a direction the scalar result holds**: `β δ` is in the decision region exactly when
`β` is in the invariant set of the influence `H δ`. -/
theorem smul_mem_decisionRegion_iff (d : ι → ℝ) (H : Matrix ι n ℝ) (k : ι) (δ : n → ℝ)
    (β : ℝ) : β • δ ∈ decisionRegion d H k ↔ β ∈ decisionInvariantSet d (H *ᵥ δ) k := by
  simp [decisionRegion, decisionInvariantSet, mulVec_smul]

end Decision

end NetworkMetaAnalysis

end CausalInference
