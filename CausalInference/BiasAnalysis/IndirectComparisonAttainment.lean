/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.IndirectComparisonBound

/-!
# The unanchored product bound with a common target prevalence

In the unanchored indirect comparison of `unanchored_indirect_bias_le`, arm `A` is observed in a
population where the binary covariate `U` has prevalence `p₁`, arm `B` in one where it has
prevalence `p₂`, and both arm level quantities are wanted in one target population with
prevalence `q`. The bias ratio
`(R_A(p₁) / R_B(p₂)) / (R_A(q) / R_B(q)) = (R_A(p₁) / R_A(q)) (R_B(q) / R_B(p₂))` is at most
`boundingFactor L_A K₁ * boundingFactor L_B K₂`. This file decides whether that product is
attained when the target prevalence `q ∈ (0, 1)` is shared by the two arms. It is not, except in
a degenerate case:

* The first factor `R_A(p₁) / R_A(q)` reaches `boundingFactor L_A K₁` (at `p₁ = 1`, `q = 1 / K₁`,
  `prevMean_div_eq_boundingFactor`), but the second factor `R_B(q) / R_B(p₂)` has the target in
  the role of the source population, and for `0 < q < 1` it stays strictly below its bounding
  factor (`targetFactor_lt_boundingFactor`). Hence for `0 < q < 1` the bias ratio is strictly
  below the product as soon as `R_B` is not constant and `p₂ ≠ q`
  (`unanchored_indirect_bias_lt`); equality forces one of these degeneracies
  (`eq_or_eq_of_unanchored_bias_eq`), and in the degenerate case the product is attained
  (`unanchored_indirect_bias_eq_of_inert`).
* For a given target prevalence `q`, the greatest bias ratio over all models whose risk ratio
  parameters are `L_A`, `L_B` and whose prevalence ratio parameters are at most `K₁`, `K₂` is
  `commonTargetBound L_A K₁ L_B K₂ q`, the product of a factor for each arm maximized over the
  two codings of `U` (`isGreatest_commonTargetBound`). It is strictly smaller than the product
  of bounding factors when `L_B > 1` and `K₂ > 1` (`commonTargetBound_lt_mul_boundingFactor`).

## Main definitions

* `sourceFactor L K x = (1 + min 1 (K x) (L - 1)) / (1 + x (L - 1))`: the attained bound on the
  ratio of the risk of an arm in a source population to its risk in a target with prevalence `x`.
* `targetFactor L K x = K (1 + x (L - 1)) / (K + x (L - 1))`: the attained bound on the ratio of
  the risk of an arm in a target with prevalence `x` to its risk in a source population.
* `commonTargetBound`.

## Main results

* `unanchored_indirect_bias_le_commonTargetBound`, `commonTargetBound_attained`,
  `isGreatest_commonTargetBound`: the bound for a common target prevalence and its attainment.
* `sourceFactor_le_boundingFactor`, `targetFactor_lt_boundingFactor`,
  `commonTargetBound_lt_mul_boundingFactor`: comparison with the product of bounding factors.
* `unanchored_indirect_bias_lt`, `eq_or_eq_of_unanchored_bias_eq`,
  `prevMean_div_eq_boundingFactor`, `unanchored_indirect_bias_eq_of_inert`: when the product
  bound is attained.

## References

* P. Ding and T. J. VanderWeele, *Sensitivity analysis without assumptions*, Epidemiology 27
  (2016).
-/

@[expose] public section

namespace CausalInference

namespace BiasAnalysis

namespace IndirectComparisonBias

open Set BiasFormulas ExternalAdjustment

/-- The bound `(1 + min 1 (K x) (L - 1)) / (1 + x (L - 1))` on the ratio `R(p) / R(q)` of the
risk of an arm in a source population with prevalence `p` to its risk in a target with
prevalence `x = q`, for risks with `R(0) ≤ R(1) ≤ L R(0)` and sources with `p ≤ K x`
(`prevMean_div_le_sourceFactor_of_le`); it is attained at `R = (1, L)`, `p = min 1 (K x)`
(`exists_prevMean_div_eq_max_sourceFactor`). -/
noncomputable def sourceFactor (L K x : ℝ) : ℝ :=
  (1 + min 1 (K * x) * (L - 1)) / (1 + x * (L - 1))

/-- The bound `K (1 + x (L - 1)) / (K + x (L - 1))` on the ratio `R(q) / R(p)` of the risk of an
arm in a target with prevalence `x = q` to its risk in a source population with prevalence
`p ≥ x / K`, for risks with `R(0) ≤ R(1) ≤ L R(0)` (`prevMean_div_le_targetFactor_of_le`); it is
attained at `R = (1, L)`, `p = x / K` (`exists_prevMean_div_eq_max_targetFactor`). -/
noncomputable def targetFactor (L K x : ℝ) : ℝ :=
  K * (1 + x * (L - 1)) / (K + x * (L - 1))

/-- The bound on the unanchored bias ratio for a common target prevalence `q`: the larger of
the two codings of `U` for each arm, `max (sourceFactor L_A K₁ q) (sourceFactor L_A K₁ (1 - q))`
for arm `A` and `max (targetFactor L_B K₂ q) (targetFactor L_B K₂ (1 - q))` for arm `B`. -/
noncomputable def commonTargetBound (LA K₁ LB K₂ q : ℝ) : ℝ :=
  max (sourceFactor LA K₁ q) (sourceFactor LA K₁ (1 - q)) *
    max (targetFactor LB K₂ q) (targetFactor LB K₂ (1 - q))

/-- Recoding `U` as `1 - U` exchanges the stratum risks and replaces `p` by `1 - p`. -/
lemma prevMean_swap (R : Bool → ℝ) (p : ℝ) :
    prevMean (fun u => R (!u)) (1 - p) = prevMean R p := by
  simp only [prevMean, Bool.not_true, Bool.not_false]
  ring

/-- `prevMean R p = R(0) + p (R(1) - R(0))`. -/
lemma prevMean_eq_add (R : Bool → ℝ) (p : ℝ) :
    prevMean R p = R false + p * (R true - R false) := by
  simp only [prevMean]
  ring

/-- A risk ratio parameter bounding `R(0) ≤ R(1) ≤ L R(0)` with `R(0) > 0` is at least one. -/
lemma one_le_of_le_mul {R : Bool → ℝ} {L : ℝ} (hR₀ : 0 < R false) (hle : R false ≤ R true)
    (hL : R true ≤ L * R false) : 1 ≤ L := by
  by_contra h
  rw [not_le] at h
  nlinarith

/-! ### The factor of the source arm -/

/-- The source factor bound when `R(0) ≤ R(1)`. -/
lemma prevMean_div_le_sourceFactor_of_le {R : Bool → ℝ} {L K p q : ℝ} (hR₀ : 0 < R false)
    (hle : R false ≤ R true) (hL : R true ≤ L * R false) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hK : p ≤ K * q) (hK1 : 1 ≤ K) :
    prevMean R p / prevMean R q ≤ sourceFactor L K q := by
  have hL1 := one_le_of_le_mul hR₀ hle hL
  set d := R true - R false with hd
  set m := min 1 (K * q) with hm
  have hd0 : 0 ≤ d := sub_nonneg.2 hle
  have hda : 0 ≤ (L - 1) * R false - d := by rw [hd]; linarith
  have hpm : p ≤ m := le_min hp1 hK
  have hqm : q ≤ m := le_min hq1 (by nlinarith)
  have f1 : 0 ≤ (m - q) * ((L - 1) * R false - d) := mul_nonneg (by linarith) hda
  have f2 : 0 ≤ d * (m - p) := mul_nonneg hd0 (by linarith)
  have f3 : 0 ≤ d * q * (L - 1) * (m - p) :=
    mul_nonneg (mul_nonneg (mul_nonneg hd0 hq) (by linarith)) (by linarith)
  have hpos : 0 < 1 + q * (L - 1) := by nlinarith
  rw [prevMean_eq_add, prevMean_eq_add, ← hd, sourceFactor, ← hm,
    div_le_div_iff₀ (by nlinarith) hpos]
  nlinarith

/-- **The factor of the source arm.** For positive stratum risks with risk ratio parameter `L`
(`R(1) ≤ L R(0)` and `R(0) ≤ L R(1)`), prevalences `p, q ∈ [0, 1]` and a prevalence ratio
parameter `K` (`p ≤ K q` and `1 - p ≤ K (1 - q)`), the ratio `R(p) / R(q)` is at most
`max (sourceFactor L K q) (sourceFactor L K (1 - q))`. -/
theorem prevMean_div_le_max_sourceFactor {R : Bool → ℝ} {L K p q : ℝ} (hR₀ : 0 < R false)
    (hR₁ : 0 < R true) (hL : R true ≤ L * R false ∧ R false ≤ L * R true) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hK : p ≤ K * q ∧ 1 - p ≤ K * (1 - q)) :
    prevMean R p / prevMean R q ≤ max (sourceFactor L K q) (sourceFactor L K (1 - q)) := by
  have hK1 := one_le_of_prevalence_bounds hK.1 hK.2
  rcases le_total (R false) (R true) with h | h
  · exact le_max_of_le_left
      (prevMean_div_le_sourceFactor_of_le hR₀ h hL.1 hp1 hq hq1 hK.1 hK1)
  · refine le_max_of_le_right ?_
    have := prevMean_div_le_sourceFactor_of_le (R := fun u => R (!u)) (L := L) (K := K)
      (p := 1 - p) (q := 1 - q) hR₁ h hL.2 (by linarith) (by linarith) (by linarith)
      hK.2 hK1
    rwa [prevMean_swap, prevMean_swap] at this

/-! ### The factor of the target arm -/

/-- The target factor bound when `R(0) ≤ R(1)`. -/
lemma prevMean_div_le_targetFactor_of_le {R : Bool → ℝ} {L K p q : ℝ} (hR₀ : 0 < R false)
    (hle : R false ≤ R true) (hL : R true ≤ L * R false) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hK : q ≤ K * p) (hK1 : 1 ≤ K) :
    prevMean R q / prevMean R p ≤ targetFactor L K q := by
  have hL1 := one_le_of_le_mul hR₀ hle hL
  set d := R true - R false with hd
  have hd0 : 0 ≤ d := sub_nonneg.2 hle
  have hda : 0 ≤ (L - 1) * R false - d := by rw [hd]; linarith
  have hqa : 0 ≤ q * (L - 1) := mul_nonneg hq (by linarith)
  have f1 : 0 ≤ (1 + q * (L - 1)) * d * (K * p - q) :=
    mul_nonneg (mul_nonneg (by linarith) hd0) (by linarith)
  have f2 : 0 ≤ q * (K - 1) * ((L - 1) * R false - d) :=
    mul_nonneg (mul_nonneg hq (by linarith)) hda
  rw [prevMean_eq_add, prevMean_eq_add, ← hd, targetFactor,
    div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith

/-- **The factor of the target arm.** For positive stratum risks with risk ratio parameter `L`,
prevalences `p, q ∈ [0, 1]` and a prevalence ratio parameter `K` of the target against the
source (`q ≤ K p` and `1 - q ≤ K (1 - p)`), the ratio `R(q) / R(p)` is at most
`max (targetFactor L K q) (targetFactor L K (1 - q))`. -/
theorem prevMean_div_le_max_targetFactor {R : Bool → ℝ} {L K p q : ℝ} (hR₀ : 0 < R false)
    (hR₁ : 0 < R true) (hL : R true ≤ L * R false ∧ R false ≤ L * R true) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hK : q ≤ K * p ∧ 1 - q ≤ K * (1 - p)) :
    prevMean R q / prevMean R p ≤ max (targetFactor L K q) (targetFactor L K (1 - q)) := by
  have hK1 := one_le_of_prevalence_bounds hK.1 hK.2
  rcases le_total (R false) (R true) with h | h
  · exact le_max_of_le_left
      (prevMean_div_le_targetFactor_of_le hR₀ h hL.1 hp hq hK.1 hK1)
  · refine le_max_of_le_right ?_
    have := prevMean_div_le_targetFactor_of_le (R := fun u => R (!u)) (L := L) (K := K)
      (p := 1 - p) (q := 1 - q) hR₁ h hL.2 (by linarith) (by linarith) hK.2 hK1
    rwa [prevMean_swap, prevMean_swap] at this

/-! ### The bound for a common target prevalence and its attainment -/

/-- The unanchored bias ratio factors into the two arm factors. -/
lemma unanchored_bias_eq_mul {RA RB : Bool → ℝ} {p₁ p₂ q : ℝ} (hAq : prevMean RA q ≠ 0)
    (hBp : prevMean RB p₂ ≠ 0) (hBq : prevMean RB q ≠ 0) :
    (prevMean RA p₁ / prevMean RB p₂) / (prevMean RA q / prevMean RB q) =
      (prevMean RA p₁ / prevMean RA q) * (prevMean RB q / prevMean RB p₂) := by
  field_simp

/-- **The bound for a common target prevalence.** With positive stratum risks, risk ratio
parameters `L_A`, `L_B`, prevalences `p₁, p₂, q ∈ [0, 1]`, a prevalence ratio parameter `K₁` of
the first source against the target and `K₂` of the target against the second source, the
unanchored bias ratio is at most `commonTargetBound L_A K₁ L_B K₂ q`. -/
theorem unanchored_indirect_bias_le_commonTargetBound {RA RB : Bool → ℝ}
    {p₁ p₂ q LA K₁ LB K₂ : ℝ} (hA₀ : 0 < RA false) (hA₁ : 0 < RA true) (hB₀ : 0 < RB false)
    (hB₁ : 0 < RB true) (hq : 0 ≤ q) (hq' : q ≤ 1) (hp₁ : 0 ≤ p₁) (hp₁' : p₁ ≤ 1)
    (hp₂ : 0 ≤ p₂) (hp₂' : p₂ ≤ 1) (hLA : RA true ≤ LA * RA false ∧ RA false ≤ LA * RA true)
    (hLB : RB true ≤ LB * RB false ∧ RB false ≤ LB * RB true)
    (hK₁ : p₁ ≤ K₁ * q ∧ 1 - p₁ ≤ K₁ * (1 - q)) (hK₂ : q ≤ K₂ * p₂ ∧ 1 - q ≤ K₂ * (1 - p₂)) :
    (prevMean RA p₁ / prevMean RB p₂) / (prevMean RA q / prevMean RB q) ≤
      commonTargetBound LA K₁ LB K₂ q := by
  have hAp := prevMean_pos hA₀ hA₁ hp₁ hp₁'
  have hAq := prevMean_pos hA₀ hA₁ hq hq'
  have hBp := prevMean_pos hB₀ hB₁ hp₂ hp₂'
  have hBq := prevMean_pos hB₀ hB₁ hq hq'
  have hA := prevMean_div_le_max_sourceFactor hA₀ hA₁ hLA hp₁ hp₁' hq hq' hK₁
  have hB := prevMean_div_le_max_targetFactor hB₀ hB₁ hLB hp₂ hp₂' hq hq' hK₂
  rw [unanchored_bias_eq_mul hAq.ne' hBp.ne' hBq.ne', commonTargetBound]
  exact mul_le_mul hA hB (div_pos hBq hBp).le ((div_pos hAp hAq).le.trans hA)

/-- The risk ratio parameter of the stratum risks `(1, L)` is `L`. -/
lemma max_div_cond (L : ℝ) (hL : 1 ≤ L) :
    max ((fun u : Bool => cond u L 1) true / (fun u : Bool => cond u L 1) false)
      ((fun u : Bool => cond u L 1) false / (fun u : Bool => cond u L 1) true) = L := by
  simp only [Bool.cond_true, Bool.cond_false, div_one]
  exact max_eq_left ((one_div_le_one_div_of_le zero_lt_one hL).trans (by simpa using hL))

/-- The risk ratio parameter of the stratum risks `(L, 1)` is `L`. -/
lemma max_div_cond_swap (L : ℝ) (hL : 1 ≤ L) :
    max ((fun u : Bool => cond u 1 L) true / (fun u : Bool => cond u 1 L) false)
      ((fun u : Bool => cond u 1 L) false / (fun u : Bool => cond u 1 L) true) = L := by
  simp only [Bool.cond_true, Bool.cond_false, div_one]
  exact max_eq_right ((one_div_le_one_div_of_le zero_lt_one hL).trans (by simpa using hL))

/-- **The source factor is attained.** For `L, K ≥ 1` and `q ∈ [0, 1]` there are positive
stratum risks with risk ratio parameter exactly `L` and a source prevalence `p ∈ [0, 1]` with
`p ≤ K q`, `1 - p ≤ K (1 - q)` and `R(p) / R(q) = max (sourceFactor L K q)
(sourceFactor L K (1 - q))`: `R = (1, L)`, `p = min 1 (K q)` for the first coding, and
`R = (L, 1)`, `p = 1 - min 1 (K (1 - q))` for the second. -/
theorem exists_prevMean_div_eq_max_sourceFactor {L K q : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ (R : Bool → ℝ) (p : ℝ), 0 < R false ∧ 0 < R true ∧
      max (R true / R false) (R false / R true) = L ∧ 0 ≤ p ∧ p ≤ 1 ∧ p ≤ K * q ∧
      1 - p ≤ K * (1 - q) ∧
      prevMean R p / prevMean R q = max (sourceFactor L K q) (sourceFactor L K (1 - q)) := by
  rcases max_choice (sourceFactor L K q) (sourceFactor L K (1 - q)) with h | h <;> rw [h]
  · refine ⟨fun u => cond u L 1, min 1 (K * q), one_pos, by simp; linarith, max_div_cond L hL,
      le_min zero_le_one (by nlinarith), min_le_left _ _, min_le_right _ _, ?_, ?_⟩
    · have : q ≤ min 1 (K * q) := le_min hq1 (by nlinarith)
      nlinarith
    · simp only [prevMean, sourceFactor, Bool.cond_true, Bool.cond_false]
      congr 1 <;> ring
  · refine ⟨fun u => cond u 1 L, 1 - min 1 (K * (1 - q)), by simp; linarith, one_pos,
      max_div_cond_swap L hL, by linarith [min_le_left 1 (K * (1 - q))], ?_, ?_,
      by linarith [min_le_right 1 (K * (1 - q))], ?_⟩
    · linarith [le_min zero_le_one (by nlinarith : (0 : ℝ) ≤ K * (1 - q))]
    · have : 1 - q ≤ min 1 (K * (1 - q)) := le_min (by linarith) (by nlinarith)
      nlinarith
    · simp only [prevMean, sourceFactor, Bool.cond_true, Bool.cond_false]
      congr 1 <;> ring

/-- **The target factor is attained.** For `L, K ≥ 1` and `q ∈ (0, 1)` there are positive
stratum risks with risk ratio parameter exactly `L` and a source prevalence `p ∈ (0, 1)` with
`q ≤ K p`, `1 - q ≤ K (1 - p)` and `R(q) / R(p) = max (targetFactor L K q)
(targetFactor L K (1 - q))`: `R = (1, L)`, `p = q / K`, or `R = (L, 1)`,
`p = 1 - (1 - q) / K`. -/
theorem exists_prevMean_div_eq_max_targetFactor {L K q : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hq : 0 < q) (hq1 : q < 1) :
    ∃ (R : Bool → ℝ) (p : ℝ), 0 < R false ∧ 0 < R true ∧
      max (R true / R false) (R false / R true) = L ∧ 0 < p ∧ p < 1 ∧ q ≤ K * p ∧
      1 - q ≤ K * (1 - p) ∧
      prevMean R q / prevMean R p = max (targetFactor L K q) (targetFactor L K (1 - q)) := by
  have hK0 : 0 < K := by linarith
  rcases max_choice (targetFactor L K q) (targetFactor L K (1 - q)) with h | h <;> rw [h]
  · have hle : q / K ≤ q := div_le_self hq.le hK
    refine ⟨fun u => cond u L 1, q / K, one_pos, by simp; linarith, max_div_cond L hL,
      div_pos hq hK0, hle.trans_lt hq1, by rw [mul_div_cancel₀ _ hK0.ne'], ?_, ?_⟩
    · rw [mul_sub, mul_div_cancel₀ _ hK0.ne']; linarith
    · simp only [prevMean, targetFactor, Bool.cond_true, Bool.cond_false]
      rw [div_eq_div_iff (by nlinarith [div_pos hq hK0]) (by nlinarith)]
      field_simp
      ring
  · have hle : (1 - q) / K ≤ 1 - q := div_le_self (by linarith) hK
    have hpos : 0 < (1 - q) / K := div_pos (by linarith) hK0
    refine ⟨fun u => cond u 1 L, 1 - (1 - q) / K, by simp; linarith, one_pos,
      max_div_cond_swap L hL, by linarith, by linarith, ?_, ?_, ?_⟩
    · rw [mul_sub, mul_div_cancel₀ _ hK0.ne']; linarith
    · rw [sub_sub_cancel, mul_div_cancel₀ _ hK0.ne']
    · simp only [prevMean, targetFactor, Bool.cond_true, Bool.cond_false]
      rw [div_eq_div_iff (by nlinarith) (by nlinarith)]
      field_simp
      ring

/-- **The common target bound is attained.** For `L_A, L_B, K₁, K₂ ≥ 1` and a target prevalence
`q ∈ (0, 1)` there is an unanchored model (positive stratum risks with risk ratio parameters
exactly `L_A` and `L_B`, prevalences `p₁ ∈ [0, 1]`, `p₂ ∈ (0, 1)` with prevalence ratio
parameters at most `K₁` and `K₂`) whose bias ratio equals `commonTargetBound L_A K₁ L_B K₂ q`. -/
theorem commonTargetBound_attained {LA K₁ LB K₂ q : ℝ} (hLA : 1 ≤ LA) (hK₁ : 1 ≤ K₁)
    (hLB : 1 ≤ LB) (hK₂ : 1 ≤ K₂) (hq : 0 < q) (hq' : q < 1) :
    ∃ (RA RB : Bool → ℝ) (p₁ p₂ : ℝ), 0 < RA false ∧ 0 < RA true ∧ 0 < RB false ∧
      0 < RB true ∧ max (RA true / RA false) (RA false / RA true) = LA ∧
      max (RB true / RB false) (RB false / RB true) = LB ∧ 0 ≤ p₁ ∧ p₁ ≤ 1 ∧ 0 < p₂ ∧
      p₂ < 1 ∧ p₁ ≤ K₁ * q ∧ 1 - p₁ ≤ K₁ * (1 - q) ∧ q ≤ K₂ * p₂ ∧ 1 - q ≤ K₂ * (1 - p₂) ∧
      (prevMean RA p₁ / prevMean RB p₂) / (prevMean RA q / prevMean RB q) =
        commonTargetBound LA K₁ LB K₂ q := by
  obtain ⟨RA, p₁, hA₀, hA₁, hLA', hp₁, hp₁', hK₁a, hK₁b, hA⟩ :=
    exists_prevMean_div_eq_max_sourceFactor hLA hK₁ hq.le hq'.le
  obtain ⟨RB, p₂, hB₀, hB₁, hLB', hp₂, hp₂', hK₂a, hK₂b, hB⟩ :=
    exists_prevMean_div_eq_max_targetFactor hLB hK₂ hq hq'
  refine ⟨RA, RB, p₁, p₂, hA₀, hA₁, hB₀, hB₁, hLA', hLB', hp₁, hp₁', hp₂, hp₂', hK₁a, hK₁b,
    hK₂a, hK₂b, ?_⟩
  rw [unanchored_bias_eq_mul (prevMean_pos hA₀ hA₁ hq.le hq'.le).ne'
    (prevMean_pos hB₀ hB₁ hp₂.le hp₂'.le).ne' (prevMean_pos hB₀ hB₁ hq.le hq'.le).ne', hA, hB,
    commonTargetBound]

/-- A risk ratio parameter `L = max (R(1)/R(0)) (R(0)/R(1))` bounds both directions. -/
lemma le_mul_max_div {R : Bool → ℝ} (hR₀ : 0 < R false) (hR₁ : 0 < R true) :
    R true ≤ max (R true / R false) (R false / R true) * R false ∧
      R false ≤ max (R true / R false) (R false / R true) * R true :=
  ⟨(div_le_iff₀ hR₀).1 (le_max_left _ _), (div_le_iff₀ hR₁).1 (le_max_right _ _)⟩

/-- **The greatest bias ratio for a common target prevalence.** For `L_A, L_B, K₁, K₂ ≥ 1` and
`q ∈ (0, 1)`, `commonTargetBound L_A K₁ L_B K₂ q` is the greatest unanchored bias ratio over all
models with positive stratum risks bounded by the risk ratio parameters `L_A`, `L_B`, source
prevalences `p₁ ∈ [0, 1]`, `p₂ ∈ (0, 1)` and prevalence ratio parameters at most `K₁`, `K₂`. -/
theorem isGreatest_commonTargetBound {LA K₁ LB K₂ q : ℝ} (hLA : 1 ≤ LA) (hK₁ : 1 ≤ K₁)
    (hLB : 1 ≤ LB) (hK₂ : 1 ≤ K₂) (hq : 0 < q) (hq' : q < 1) :
    IsGreatest {r | ∃ (RA RB : Bool → ℝ) (p₁ p₂ : ℝ), 0 < RA false ∧ 0 < RA true ∧
      0 < RB false ∧ 0 < RB true ∧ (RA true ≤ LA * RA false ∧ RA false ≤ LA * RA true) ∧
      (RB true ≤ LB * RB false ∧ RB false ≤ LB * RB true) ∧ 0 ≤ p₁ ∧ p₁ ≤ 1 ∧ 0 < p₂ ∧
      p₂ < 1 ∧ (p₁ ≤ K₁ * q ∧ 1 - p₁ ≤ K₁ * (1 - q)) ∧ (q ≤ K₂ * p₂ ∧ 1 - q ≤ K₂ * (1 - p₂)) ∧
      r = (prevMean RA p₁ / prevMean RB p₂) / (prevMean RA q / prevMean RB q)}
      (commonTargetBound LA K₁ LB K₂ q) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨RA, RB, p₁, p₂, hA₀, hA₁, hB₀, hB₁, hLA', hLB', hp₁, hp₁', hp₂, hp₂', h1, h2, h3,
      h4, he⟩ := commonTargetBound_attained hLA hK₁ hLB hK₂ hq hq'
    refine ⟨RA, RB, p₁, p₂, hA₀, hA₁, hB₀, hB₁, ?_, ?_, hp₁, hp₁', hp₂, hp₂', ⟨h1, h2⟩,
      ⟨h3, h4⟩, he.symm⟩
    · rw [← hLA']; exact le_mul_max_div hA₀ hA₁
    · rw [← hLB']; exact le_mul_max_div hB₀ hB₁
  · rintro r ⟨RA, RB, p₁, p₂, hA₀, hA₁, hB₀, hB₁, hLA', hLB', hp₁, hp₁', hp₂, hp₂', hK₁', hK₂',
      rfl⟩
    exact unanchored_indirect_bias_le_commonTargetBound hA₀ hA₁ hB₀ hB₁ hq.le hq'.le hp₁ hp₁'
      hp₂.le hp₂'.le hLA' hLB' hK₁' hK₂'

/-! ### Comparison with the product of bounding factors -/

/-- **The source factor is at most the bounding factor**: for `L, K ≥ 1` and `x ∈ [0, 1]`,
`sourceFactor L K x ≤ boundingFactor L K`, with equality at `x = 1 / K`. -/
theorem sourceFactor_le_boundingFactor {L K x : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hx : 0 ≤ x) :
    sourceFactor L K x ≤ boundingFactor L K := by
  have hxa : 0 ≤ x * (L - 1) := mul_nonneg hx (by linarith)
  rw [sourceFactor, boundingFactor, div_le_div_iff₀ (by linarith) (by linarith)]
  rcases le_total 1 (K * x) with h | h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ L) (by linarith : (0 : ℝ) ≤ L - 1))
      (by linarith : (0 : ℝ) ≤ K * x - 1)]
  · rw [min_eq_right h]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ L - 1)
      (by linarith : (0 : ℝ) ≤ K - 1)) (by linarith : (0 : ℝ) ≤ 1 - K * x)]

/-- **The target factor is below the bounding factor** for a target prevalence `x < 1`: for
`L, K > 1` and `x ∈ [0, 1)`, `targetFactor L K x < boundingFactor L K`. -/
theorem targetFactor_lt_boundingFactor {L K x : ℝ} (hL : 1 < L) (hK : 1 < K) (hx : 0 ≤ x)
    (hx1 : x < 1) : targetFactor L K x < boundingFactor L K := by
  have hxa : 0 ≤ x * (L - 1) := mul_nonneg hx (by linarith)
  rw [targetFactor, boundingFactor, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos (mul_pos (mul_pos (by linarith : (0 : ℝ) < K) (by linarith : (0 : ℝ) < L - 1))
    (by linarith : (0 : ℝ) < K - 1)) (by linarith : (0 : ℝ) < 1 - x)]

/-- The source factor is positive for `L ≥ 1`, `K ≥ 0` and `x ≥ 0`. -/
lemma sourceFactor_pos {L K x : ℝ} (hL : 1 ≤ L) (hK : 0 ≤ K) (hx : 0 ≤ x) :
    0 < sourceFactor L K x := by
  have hm : 0 ≤ min 1 (K * x) := le_min zero_le_one (mul_nonneg hK hx)
  exact div_pos (by nlinarith) (by nlinarith)

/-- The target factor is positive for `L ≥ 1`, `K > 0` and `x ≥ 0`. -/
lemma targetFactor_pos {L K x : ℝ} (hL : 1 ≤ L) (hK : 0 < K) (hx : 0 ≤ x) :
    0 < targetFactor L K x :=
  div_pos (mul_pos hK (by nlinarith)) (by nlinarith)

/-- **The common target bound is strictly below the product of bounding factors** when the
second arm is not degenerate: for `L_A, K₁ ≥ 1`, `L_B, K₂ > 1` and `q ∈ (0, 1)`,
`commonTargetBound L_A K₁ L_B K₂ q < boundingFactor L_A K₁ * boundingFactor L_B K₂`. -/
theorem commonTargetBound_lt_mul_boundingFactor {LA K₁ LB K₂ q : ℝ} (hLA : 1 ≤ LA)
    (hK₁ : 1 ≤ K₁) (hLB : 1 < LB) (hK₂ : 1 < K₂) (hq : 0 < q) (hq' : q < 1) :
    commonTargetBound LA K₁ LB K₂ q < boundingFactor LA K₁ * boundingFactor LB K₂ := by
  have hA : max (sourceFactor LA K₁ q) (sourceFactor LA K₁ (1 - q)) ≤ boundingFactor LA K₁ :=
    max_le (sourceFactor_le_boundingFactor hLA hK₁ hq.le)
      (sourceFactor_le_boundingFactor hLA hK₁ (by linarith))
  have hB : max (targetFactor LB K₂ q) (targetFactor LB K₂ (1 - q)) < boundingFactor LB K₂ :=
    max_lt (targetFactor_lt_boundingFactor hLB hK₂ hq.le hq')
      (targetFactor_lt_boundingFactor hLB hK₂ (by linarith) (by linarith))
  have hA0 : 0 < max (sourceFactor LA K₁ q) (sourceFactor LA K₁ (1 - q)) :=
    lt_max_of_lt_left (sourceFactor_pos hLA (by linarith) hq.le)
  have hB0 : 0 < max (targetFactor LB K₂ q) (targetFactor LB K₂ (1 - q)) :=
    lt_max_of_lt_left (targetFactor_pos hLB.le (by linarith) hq.le)
  rw [commonTargetBound]
  calc _ < max (sourceFactor LA K₁ q) (sourceFactor LA K₁ (1 - q)) * boundingFactor LB K₂ :=
        mul_lt_mul_of_pos_left hB hA0
    _ ≤ boundingFactor LA K₁ * boundingFactor LB K₂ :=
        mul_le_mul_of_nonneg_right hA (hB0.trans hB).le

/-! ### When the product bound is attained -/

/-- **The product bound is not attained with a common target prevalence.** Under the hypotheses
of `unanchored_indirect_bias_le` (with `0 < q < 1`), if the stratum risks of arm `B` differ and
the second source prevalence differs from the target one (`p₂ ≠ q`), the bias ratio is strictly
below the product of the two bounding factors. -/
theorem unanchored_indirect_bias_lt {RA RB : Bool → ℝ} {p₁ p₂ q : ℝ} (hA₀ : 0 < RA false)
    (hA₁ : 0 < RA true) (hB₀ : 0 < RB false) (hB₁ : 0 < RB true) (hq : 0 < q) (hq' : q < 1)
    (hp₁ : 0 ≤ p₁) (hp₁' : p₁ ≤ 1) (hp₂ : 0 < p₂) (hp₂' : p₂ < 1)
    (hRB : RB true ≠ RB false) (hpq : p₂ ≠ q) :
    (prevMean RA p₁ / prevMean RB p₂) / (prevMean RA q / prevMean RB q) <
      boundingFactor (max (RA true / RA false) (RA false / RA true))
          (max (p₁ / q) ((1 - p₁) / (1 - q))) *
        boundingFactor (max (RB true / RB false) (RB false / RB true))
          (max (q / p₂) ((1 - q) / (1 - p₂))) := by
  have hq1 : 0 < 1 - q := by linarith
  have hp1 : 0 < 1 - p₂ := by linarith
  have hK₁ : p₁ ≤ max (p₁ / q) ((1 - p₁) / (1 - q)) * q ∧
      1 - p₁ ≤ max (p₁ / q) ((1 - p₁) / (1 - q)) * (1 - q) :=
    ⟨(div_le_iff₀ hq).1 (le_max_left _ _), (div_le_iff₀ hq1).1 (le_max_right _ _)⟩
  have hK₂ : q ≤ max (q / p₂) ((1 - q) / (1 - p₂)) * p₂ ∧
      1 - q ≤ max (q / p₂) ((1 - q) / (1 - p₂)) * (1 - p₂) :=
    ⟨(div_le_iff₀ hp₂).1 (le_max_left _ _), (div_le_iff₀ hp1).1 (le_max_right _ _)⟩
  have hLB : 1 < max (RB true / RB false) (RB false / RB true) := by
    rcases lt_or_gt_of_ne hRB with h | h
    · exact lt_max_of_lt_right ((one_lt_div hB₁).2 h)
    · exact lt_max_of_lt_left ((one_lt_div hB₀).2 h)
  have hK₂1 : 1 < max (q / p₂) ((1 - q) / (1 - p₂)) := by
    rcases lt_or_gt_of_ne hpq with h | h
    · exact lt_max_of_lt_left ((one_lt_div hp₂).2 h)
    · exact lt_max_of_lt_right ((one_lt_div hp1).2 (by linarith))
  refine (unanchored_indirect_bias_le_commonTargetBound hA₀ hA₁ hB₀ hB₁ hq.le hq'.le hp₁ hp₁'
    hp₂.le hp₂'.le (le_mul_max_div hA₀ hA₁) (le_mul_max_div hB₀ hB₁) hK₁ hK₂).trans_lt ?_
  exact commonTargetBound_lt_mul_boundingFactor (one_le_max_div hA₁ hA₀)
    (one_le_max_prevRatio hq hq') hLB hK₂1 hq hq'

/-- **Equality in the product bound forces a degenerate second arm.** Under the hypotheses of
`unanchored_indirect_bias_le` (with `0 < q < 1`), if the bias ratio equals the product of the
two bounding factors, then `R_B(1) = R_B(0)` or `p₂ = q`. -/
theorem eq_or_eq_of_unanchored_bias_eq {RA RB : Bool → ℝ} {p₁ p₂ q : ℝ} (hA₀ : 0 < RA false)
    (hA₁ : 0 < RA true) (hB₀ : 0 < RB false) (hB₁ : 0 < RB true) (hq : 0 < q) (hq' : q < 1)
    (hp₁ : 0 ≤ p₁) (hp₁' : p₁ ≤ 1) (hp₂ : 0 < p₂) (hp₂' : p₂ < 1)
    (heq : (prevMean RA p₁ / prevMean RB p₂) / (prevMean RA q / prevMean RB q) =
      boundingFactor (max (RA true / RA false) (RA false / RA true))
          (max (p₁ / q) ((1 - p₁) / (1 - q))) *
        boundingFactor (max (RB true / RB false) (RB false / RB true))
          (max (q / p₂) ((1 - q) / (1 - p₂)))) :
    RB true = RB false ∨ p₂ = q := by
  by_contra h
  rw [not_or] at h
  exact (unanchored_indirect_bias_lt hA₀ hA₁ hB₀ hB₁ hq hq' hp₁ hp₁' hp₂ hp₂' h.1 h.2).ne heq

/-- **One arm attains its bounding factor.** For `L, K ≥ 1`, the stratum risks `(1, L)` with
source prevalence `1` and target prevalence `1 / K` give `R(1) / R(1/K) = boundingFactor L K`. -/
theorem prevMean_div_eq_boundingFactor {L K : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K) :
    prevMean (fun u => cond u L 1) 1 / prevMean (fun u => cond u L 1) K⁻¹ =
      boundingFactor L K := by
  have hK0 : K ≠ 0 := by positivity
  simp only [prevMean, Bool.cond_true, Bool.cond_false, boundingFactor]
  have h1 := inv_pos.2 (by linarith : (0 : ℝ) < K)
  have h2 := inv_le_one_of_one_le₀ hK
  have hd : 0 < K⁻¹ * L + (1 - K⁻¹) * 1 := by nlinarith
  rw [div_eq_div_iff hd.ne' (by linarith)]
  field_simp
  ring

/-- **The product bound is attained when the second arm is degenerate.** For `L ≥ 1`, `K > 1`
and any `p₂ ∈ (0, 1)`, take arm `A` with stratum risks `(1, L)` observed at prevalence `1`, arm
`B` with constant risk `1`, and target prevalence `q = 1 / K`. The bias ratio equals the product
of the two bounding factors of `unanchored_indirect_bias_le`, namely `boundingFactor L K * 1`. -/
theorem unanchored_indirect_bias_eq_of_inert {L K p₂ : ℝ} (hL : 1 ≤ L) (hK : 1 < K)
    (hp₂ : 0 < p₂) (hp₂' : p₂ < 1) :
    let RA : Bool → ℝ := fun u => cond u L 1
    let RB : Bool → ℝ := fun _ => 1
    let q := K⁻¹
    (prevMean RA 1 / prevMean RB p₂) / (prevMean RA q / prevMean RB q) =
        boundingFactor (max (RA true / RA false) (RA false / RA true))
            (max (1 / q) ((1 - 1) / (1 - q))) *
          boundingFactor (max (RB true / RB false) (RB false / RB true))
            (max (q / p₂) ((1 - q) / (1 - p₂))) ∧
      (prevMean RA 1 / prevMean RB p₂) / (prevMean RA q / prevMean RB q) = boundingFactor L K := by
  intro RA RB q
  have hq : 0 < q := inv_pos.2 (by linarith)
  have hq' : q < 1 := inv_lt_one_of_one_lt₀ hK
  have hB : ∀ p, prevMean RB p = 1 := fun p => by simp [RB, prevMean]
  have hlhs : (prevMean RA 1 / prevMean RB p₂) / (prevMean RA q / prevMean RB q) =
      boundingFactor L K := by
    rw [hB, hB, div_one, div_one]
    exact prevMean_div_eq_boundingFactor hL hK.le
  refine ⟨?_, hlhs⟩
  have hKq : max (1 / q) ((1 - 1) / (1 - q)) = K := by
    simp only [q, one_div, inv_inv, sub_self, zero_div]
    exact max_eq_left (by linarith)
  have h1 : max (RB true / RB false) (RB false / RB true) = 1 := by simp [RB]
  have hM := one_le_max_prevRatio (p₁ := q) hp₂ hp₂'
  have hBF1 : boundingFactor 1 (max (q / p₂) ((1 - q) / (1 - p₂))) = 1 := by
    rw [boundingFactor, one_mul, add_sub_cancel_left, div_self (by linarith)]
  rw [hlhs, max_div_cond L hL, hKq, h1, hBF1, mul_one]

end IndirectComparisonBias

end BiasAnalysis

end CausalInference
