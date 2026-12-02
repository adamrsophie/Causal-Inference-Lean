/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.RestrictedLikelihoodUniqueNearEqual
public import CausalInference.MetaAnalysis.RestrictedLikelihoodTie
public import CausalInference.MetaAnalysis.RestrictedLikelihoodUniqueCritical

/-!
# Unique restricted maximum likelihood estimates: three study instances

Instances, with numbers recomputed by exact rational arithmetic, of the uniqueness conditions of
`MetaAnalysis.RestrictedLikelihoodUnique` for three studies with pairwise distinct within study
variances, and their comparison with the data of `MetaAnalysis.RestrictedLikelihoodTie` that
have two distinct maximizers.

* **Spread at most two, located** (`example_unique_reml_le_two_mul`): `v = (1, 3/2, 2)`,
  `y = (0, 2, 5)`. The restricted score is `1156/185761 > 0` at `9/2` and `-410/64009 < 0` at `5`;
  the restricted log likelihood has exactly one maximizer on `[0, ∞)`, and it lies in `(9/2, 5)`.
* **Spread five, the data condition, located** (`example_unique_reml_data_condition`):
  `v = (1, 2, 5)`, `y = (0, 4, 8)`, `T = 5 - 2 = 3`. The slope at `0` is `16/17` and
  `R(3) = 536/529 > 16/17`; the restricted score is `1572/410881 > 0` at `12` and
  `-89/133956 < 0` at `13`, so the unique maximizer lies in `(12, 13)`.
* **An open set of three study data** (`isOpen_box_three`,
  `existsUnique_isMaxOn_restrictedLogLik_of_mem_box`, `exists_injective_mem_box`): the data
  `(v, y)` with `1 < v₁ < v₂ < v₃ < 2` form a nonempty open subset of `ℝ³ × ℝ³`; every point of it
  has pairwise distinct variances and a unique maximizer.
* **The spread condition is not necessary** (`example_unique_reml_spread_above_two`): for
  `v = (1, 6/5, 5/2)` and equal estimates, `max vᵢ > 2 min vᵢ` and the maximizer `0` is unique
  (`restrictedLogLik_lt_zero_of_spread`).
* **Near equal variances** (`example_unique_reml_abs_sub_le`): `(1, 11/10, 6/5)` is within
  `1/10` of `11/10`, so the maximizer is unique for every data vector, here `(0, 2, 5)`.
* **Critical points** (`twoPeak_card_restrictedScore_eq_zero`): for `v = (1/10, 1/10, 10)`,
  `y = (0, 1/2, 10)` the restricted score has at most `3` zeros in `[0, ∞)`, and `3` in `(0, ∞)`.
* **The two maximizer data violate both conditions** (`twoPeak_violates_uniqueness_conditions`,
  `exists_two_isMaxOn_restrictedLogLik_violates`): for `v = (1/10, 1/10, 10)` every admissible
  `v₋, v₊` has `v₊ > 2 v₋`, and for the estimates `s (0, 1/2, 10)`, `s ∈ [0, 1]`, every admissible
  `T ≥ v₊ - 2 v₋` has `R(T) < 680/67 = c(0)`; at `T = 49/5`, `R = 2294/9801`. In particular the
  data with two distinct global maximizers of `exists_two_isMaxOn_restrictedLogLik_twoPeak`
  satisfy neither condition, as they must.

## Main results

* `example_unique_reml_le_two_mul`, `example_unique_reml_data_condition`.
* `isOpen_box_three`, `existsUnique_isMaxOn_restrictedLogLik_of_mem_box`,
  `exists_injective_mem_box`.
* `example_unique_reml_spread_above_two`, `example_unique_reml_abs_sub_le`.
* `twoPeak_card_restrictedScore_eq_zero`, `twoPeak_card_isLocalMax_and_score_neg`.
* `example_unique_reml_le_two_mul_all`, `example_strictAntiOn_scaledRestrictedScore`,
  `example_scaledRestrictedScore_deriv_bound`.
* `twoPeak_violates_uniqueness_conditions`, `exists_two_isMaxOn_restrictedLogLik_violates`.

## References

* H. D. Patterson and R. Thompson, *Recovery of inter-block information when block sizes are
  unequal*, Biometrika 58 (1971).
-/

@[expose] public section

namespace CausalInference

namespace MetaAnalysis

open Set

/-! ### Spread at most two -/

/-- **A located unique maximizer with spread two**: for `v = (1, 3/2, 2)` and `y = (0, 2, 5)`
the restricted score is `1156/185761` at `9/2` and `-410/64009` at `5`, and there is
`c ∈ (9/2, 5)` such that `t ≥ 0` maximizes the restricted log likelihood on `[0, ∞)` exactly
when `t = c`. -/
theorem example_unique_reml_le_two_mul :
    restrictedScore ![1, 3 / 2, 2] ![0, 2, 5] (9 / 2) = 1156 / 185761 ∧
      restrictedScore ![1, 3 / 2, 2] ![0, 2, 5] 5 = -410 / 64009 ∧
      ∃ c ∈ Ioo (9 / 2 : ℝ) 5, ∀ t, 0 ≤ t →
        (IsMaxOn (restrictedLogLik ![1, 3 / 2, 2] ![0, 2, 5]) (Ici 0) t ↔ t = c) := by
  have hs : restrictedScore ![1, 3 / 2, 2] ![0, 2, 5] (9 / 2) = 1156 / 185761 ∧
      restrictedScore ![1, 3 / 2, 2] ![0, 2, 5] 5 = -410 / 64009 := by
    refine ⟨?_, ?_⟩ <;>
    · simp only [restrictedScore, cochranQSlope, ivwEstimate, PopulationAdjustment.weightedMean,
        ivWeight, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      norm_num
  have hv : ∀ i, 0 < (![1, 3 / 2, 2] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  obtain ⟨c, hc, hpos, hneg, hiff⟩ := restrictedScore_sign_of_le_two_mul hv (by simp)
    (vmin := 1) (vmax := 2) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (by norm_num) ![0, 2, 5]
  refine ⟨hs.1, hs.2, c, mem_Ioo_of_restrictedScore_sign hv _ hc ((hiff c hc).2 rfl) hpos hneg
    (by norm_num) (by norm_num) (by rw [hs.1]; norm_num) (by rw [hs.2]; norm_num), hiff⟩

/-! ### Spread five: the data condition -/

/-- **A located unique maximizer from the data condition**: for `v = (1, 2, 5)` (spread `5`) and
`y = (0, 4, 8)`, with `T = 5 - 2 · 1 = 3`: the slope at `0` is `16/17`, `R(3) = 536/529`, so
`c(0) < R(T)`; the restricted score is `1572/410881` at `12` and `-89/133956` at `13`; and there is
`c ∈ (12, 13)` such that `t ≥ 0` maximizes the restricted log likelihood on `[0, ∞)` exactly
when `t = c`. -/
theorem example_unique_reml_data_condition :
    cochranQSlope (![1, 2, 5] : Fin 3 → ℝ) = 16 / 17 ∧
      residualSqSum (fun i => (![1, 2, 5] : Fin 3 → ℝ) i + 3) ![0, 4, 8] = 536 / 529 ∧
      restrictedScore ![1, 2, 5] ![0, 4, 8] 12 = 1572 / 410881 ∧
      restrictedScore ![1, 2, 5] ![0, 4, 8] 13 = -89 / 133956 ∧
      ∃ c ∈ Ioo (12 : ℝ) 13, ∀ t, 0 ≤ t →
        (IsMaxOn (restrictedLogLik ![1, 2, 5] ![0, 4, 8]) (Ici 0) t ↔ t = c) := by
  have hc0 : cochranQSlope (![1, 2, 5] : Fin 3 → ℝ) = 16 / 17 := by
    simp only [cochranQSlope, ivWeight, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  have hR : residualSqSum (fun i => (![1, 2, 5] : Fin 3 → ℝ) i + 3) ![0, 4, 8] = 536 / 529 := by
    simp only [residualSqSum, ivwEstimate, PopulationAdjustment.weightedMean, ivWeight,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num
  have hs : restrictedScore ![1, 2, 5] ![0, 4, 8] 12 = 1572 / 410881 ∧
      restrictedScore ![1, 2, 5] ![0, 4, 8] 13 = -89 / 133956 := by
    refine ⟨?_, ?_⟩ <;>
    · simp only [restrictedScore, cochranQSlope, ivwEstimate, PopulationAdjustment.weightedMean,
        ivWeight, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      norm_num
  have hv : ∀ i, 0 < (![1, 2, 5] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  obtain ⟨-, c, hcT, -, hpos, hneg, hiff⟩ := restrictedScore_sign_of_slope_lt_residualSqSum hv
    (by simp) (vmin := 1) (vmax := 5) one_pos (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) ![0, 4, 8] (T := 3) (by norm_num) (by norm_num)
    (by rw [hc0, hR]; norm_num)
  have hc : 0 ≤ c := by linarith
  exact ⟨hc0, hR, hs.1, hs.2, c, mem_Ioo_of_restrictedScore_sign hv _ hc ((hiff c hc).2 rfl)
    hpos hneg (by norm_num) (by norm_num) (by rw [hs.1]; norm_num) (by rw [hs.2]; norm_num),
    hiff⟩

/-! ### Near equal variances -/

/-- **The tolerance form on data**: the variances `(1, 11/10, 6/5)` are within `ε = 1/10` of
`v₀ = 11/10`, and `3 ε ≤ v₀`; so for the estimates `(0, 2, 5)` the restricted log likelihood has
exactly one maximizer on `[0, ∞)`. -/
theorem example_unique_reml_abs_sub_le :
    ∃! t, 0 ≤ t ∧ IsMaxOn (restrictedLogLik ![1, 11 / 10, 6 / 5] ![0, 2, 5]) (Ici 0) t :=
  existsUnique_isMaxOn_restrictedLogLik_of_abs_sub_le (v₀ := 11 / 10) (ε := 1 / 10)
    (by norm_num) (by norm_num) (by simp)
    (fun i => by fin_cases i <;> norm_num [abs_le]) _

/-! ### An open set of three study data -/

/-- **An open set of three study data**: the data `(v, y)` with `1 < v₁ < v₂ < v₃ < 2` form an
open subset of `ℝ³ × ℝ³`. -/
theorem isOpen_box_three :
    IsOpen {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
      1 < p.1 0 ∧ p.1 0 < p.1 1 ∧ p.1 1 < p.1 2 ∧ p.1 2 < 2} := by
  have hc : ∀ i : Fin 3, Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => p.1 i := fun i =>
    (continuous_apply i).comp continuous_fst
  exact (isOpen_lt continuous_const (hc 0)).inter ((isOpen_lt (hc 0) (hc 1)).inter
    ((isOpen_lt (hc 1) (hc 2)).inter (isOpen_lt (hc 2) continuous_const)))

/-- **Every point of the open set has pairwise distinct variances and a unique maximizer**: if
`1 < v₁ < v₂ < v₃ < 2`, the variances are pairwise distinct and the restricted log likelihood
has exactly one maximizer on `[0, ∞)`, for all estimates. -/
theorem existsUnique_isMaxOn_restrictedLogLik_of_mem_box {p : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hp : p ∈ {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
      1 < p.1 0 ∧ p.1 0 < p.1 1 ∧ p.1 1 < p.1 2 ∧ p.1 2 < 2}) :
    Function.Injective p.1 ∧ ∃! t, 0 ≤ t ∧ IsMaxOn (restrictedLogLik p.1 p.2) (Ici 0) t := by
  obtain ⟨h0, h1, h2, h3⟩ := hp
  have hb : ∀ i, 1 < p.1 i ∧ p.1 i < 2 := fun i => by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      constructor <;> linarith
  refine ⟨fun i j h => ?_, existsUnique_isMaxOn_restrictedLogLik_of_le_two_mul
    (fun i => one_pos.trans (hb i).1) (by simp) (vmin := 1) (vmax := 2) (fun i => (hb i).1.le)
    (fun i => (hb i).2.le) (by norm_num) p.2⟩
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h ⊢ <;> linarith

/-- **The open set is nonempty**: it contains `(6/5, 3/2, 9/5)` with any estimates. -/
theorem exists_injective_mem_box (y : Fin 3 → ℝ) :
    ((![6 / 5, 3 / 2, 9 / 5], y) : (Fin 3 → ℝ) × (Fin 3 → ℝ)) ∈
      {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | 1 < p.1 0 ∧ p.1 0 < p.1 1 ∧ p.1 1 < p.1 2 ∧ p.1 2 < 2} := by
  simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-! ### The spread condition is not necessary -/

/-- **A unique maximizer with spread above two**: for `v = (1, 6/5, 5/2)` every admissible
`v₋ ≤ vᵢ ≤ v₊` has `2 v₋ < v₊`, yet for the equal estimates `(0, 0, 0)` the restricted log
likelihood has the unique maximizer `0` on `[0, ∞)`: the spread condition of
`restrictedLogLik_lt_zero_of_spread` holds with `D = 0 < 1 - (5/2) / 3`. -/
theorem example_unique_reml_spread_above_two :
    (∀ vmin vmax : ℝ, (∀ i, vmin ≤ (![1, 6 / 5, 5 / 2] : Fin 3 → ℝ) i) →
        (∀ i, (![1, 6 / 5, 5 / 2] : Fin 3 → ℝ) i ≤ vmax) → 2 * vmin < vmax) ∧
      ∀ t, 0 ≤ t →
        (IsMaxOn (restrictedLogLik ![1, 6 / 5, 5 / 2] ![0, 0, 0]) (Ici 0) t ↔ t = 0) := by
  refine ⟨fun vmin vmax hmin hmax => ?_, fun t ht => ?_⟩
  · have h0 := hmin 0
    have h2 := hmax 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h0 h2
    linarith
  · have hlt : ∀ u, 0 < u → restrictedLogLik ![1, 6 / 5, 5 / 2] ![0, 0, 0] u <
        restrictedLogLik ![1, 6 / 5, 5 / 2] ![0, 0, 0] 0 := fun u hu =>
      restrictedLogLik_lt_zero_of_spread (vmin := 1) (vmax := 5 / 2) (D := 0)
        (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
        (fun i j => by fin_cases i <;> fin_cases j <;> norm_num) (by norm_num) hu
    constructor
    · intro hmax
      by_contra hne
      exact absurd (hmax (show (0 : ℝ) ∈ Ici 0 from le_rfl))
        (not_le.2 (hlt t (lt_of_le_of_ne ht (Ne.symm hne))))
    · rintro rfl
      intro u hu
      rcases (mem_Ici.1 hu).lt_or_eq with h | h
      · exact (hlt u h).le
      · change restrictedLogLik _ _ u ≤ restrictedLogLik _ _ 0
        rw [← h]

/-! ### Instances of the auxiliary results -/

/-- **The ratio form on data**: for `v = (1, 3/2, 2)` every ratio `vᵢ / vⱼ` is at most `2`, so
for the estimates `(0, 2, 5)` the maximizer is unique. -/
theorem example_unique_reml_le_two_mul_all :
    ∃! t, 0 ≤ t ∧ IsMaxOn (restrictedLogLik ![1, 3 / 2, 2] ![0, 2, 5]) (Ici 0) t :=
  existsUnique_isMaxOn_restrictedLogLik_of_le_two_mul_all
    (fun i => by fin_cases i <;> norm_num) (by simp)
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num) _

/-- **The scaled score on data**: for `v = (1, 2, 5)` and `y = (0, 4, 8)`,
`t ↦ (5 + t)² ℓ_R'(t)` is strictly decreasing on `[3, ∞)`, `3 = 5 - 2 · 1`. -/
theorem example_strictAntiOn_scaledRestrictedScore :
    StrictAntiOn (scaledRestrictedScore 5 ![1, 2, 5] ![0, 4, 8]) (Ici 3) :=
  strictAntiOn_scaledRestrictedScore (by simp) (vmin := 1) one_pos
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) _
    (by norm_num) (by norm_num)

/-- **The key bound on data**: for the variances `s = (1, 3/2, 2)`, `s₋ = 1`, `s₊ = 2` and the
estimates `(0, 2, 5)`, `s₋ (2 s₊ · ½ (R - c) + s₊² (½ T - C)) ≤ s₊ c (s₊ / 2 - s₋) = 0`. -/
theorem example_scaledRestrictedScore_deriv_bound :
    1 * (2 * 2 * (1 / 2 * (residualSqSum ![1, 3 / 2, 2] ![0, 2, 5] -
        cochranQSlope (![1, 3 / 2, 2] : Fin 3 → ℝ))) +
      2 ^ 2 * (1 / 2 * slopeTraceSq (![1, 3 / 2, 2] : Fin 3 → ℝ) -
        residualCubeForm ![1, 3 / 2, 2] ![0, 2, 5])) ≤ 0 := by
  have h := scaledRestrictedScore_deriv_bound (s := (![1, 3 / 2, 2] : Fin 3 → ℝ))
    (fun i => by fin_cases i <;> norm_num) (smin := 1) (smax := 2) one_pos
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) ![0, 2, 5]
  norm_num at h ⊢
  linarith

/-! ### Critical points -/

/-- **The critical point bound on data**: for `v = (1/10, 1/10, 10)` and `y = (0, 1/2, 10)`
every finite set of zeros of the restricted score in `[0, ∞)` has at most `2 · 3 - 3 = 3`
elements, and some set of three zeros in `(0, ∞)` exists. -/
theorem twoPeak_card_restrictedScore_eq_zero :
    (∀ Z : Finset ℝ, (∀ t ∈ Z, 0 ≤ t ∧ restrictedScore twoPeakVar twoPeakEst t = 0) →
        Z.card ≤ 3) ∧
      ∃ Z : Finset ℝ, Z.card = 3 ∧ ∀ t ∈ Z, 0 < t ∧ restrictedScore twoPeakVar twoPeakEst t = 0 :=
  ⟨fun _ hZ => card_le_of_restrictedScore_eq_zero twoPeakVar_pos (by simp) twoPeakEst hZ,
    exists_card_eq_restrictedScore_eq_zero_twoPeak⟩

/-- **Local maximizers and a negative score far out, on data**: for `v = (1/10, 1/10, 10)` and
`y = (0, 1/2, 10)` every finite set of local maximizers `t > 0` of the restricted log likelihood
has at most `3` elements, and the restricted score is negative at some `T > 0`. -/
theorem twoPeak_card_isLocalMax_and_score_neg :
    (∀ M : Finset ℝ, (∀ t ∈ M, 0 < t ∧ IsLocalMax (restrictedLogLik twoPeakVar twoPeakEst) t) →
        M.card ≤ 3) ∧
      ∃ T, 0 < T ∧ restrictedScore twoPeakVar twoPeakEst T < 0 :=
  ⟨fun _ hM => card_le_of_isLocalMax_restrictedLogLik twoPeakVar_pos (by simp) twoPeakEst hM,
    exists_restrictedScore_neg twoPeakVar_pos (by simp) twoPeakEst⟩

/-! ### The data with two maximizers -/

/-- **The two maximizer data violate both uniqueness conditions**: for the variances
`(1/10, 1/10, 10)` and any `v₋ ≤ vᵢ ≤ v₊`, `2 v₋ < v₊`; and for the estimates `s (0, 1/2, 10)`
with `s ∈ [0, 1]` and any `T ≥ v₊ - 2 v₋`, `R(T) < c(0)`: in fact
`R(T) ≤ R(49/5) = 2294/9801 < 680/67 = c(0)`. -/
theorem twoPeak_violates_uniqueness_conditions {vmin vmax : ℝ}
    (hmin : ∀ i, vmin ≤ twoPeakVar i) (hmax : ∀ i, twoPeakVar i ≤ vmax) :
    cochranQSlope twoPeakVar = 680 / 67 ∧
      residualSqSum (fun i => twoPeakVar i + 49 / 5) twoPeakEst = 2294 / 9801 ∧
      2 * vmin < vmax ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ T, vmax - 2 * vmin ≤ T →
        residualSqSum (fun i => twoPeakVar i + T) (s • twoPeakEst) <
          cochranQSlope twoPeakVar := by
  have h0 := hmin 0
  have h2 := hmax 2
  simp only [twoPeakVar, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h0 h2
  have hc : cochranQSlope twoPeakVar = 680 / 67 := by
    simp only [cochranQSlope, ivWeight, Fin.sum_univ_three, twoPeakVar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  have hR : residualSqSum (fun i => twoPeakVar i + 49 / 5) twoPeakEst = 2294 / 9801 := by
    simp only [residualSqSum, ivwEstimate, PopulationAdjustment.weightedMean, ivWeight,
      Fin.sum_univ_three, twoPeakVar, twoPeakEst, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  refine ⟨hc, hR, by linarith, fun s hs T hT => ?_⟩
  have hanti := antitoneOn_residualSqSum twoPeakVar_pos twoPeakEst
    (show (49 / 5 : ℝ) ∈ Ici 0 by norm_num) (show T ∈ Ici (0 : ℝ) by
      simp only [mem_Ici]; linarith) (by linarith)
  simp only at hanti
  have hRT := residualSqSum_nonneg (fun i => twoPeakVar i + T) twoPeakEst
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  rw [residualSqSum_smul, hc]
  rw [hR] at hanti
  nlinarith [mul_le_mul_of_nonneg_right hs2 hRT, sq_nonneg s]

/-- **Consistency with the data with two maximizers**: there are a scale `s ∈ (0, 1)` and two
distinct maximizers of the restricted log likelihood of `v = (1/10, 1/10, 10)`,
`y = s (0, 1/2, 10)` on `[0, ∞)` (`exists_two_isMaxOn_restrictedLogLik_twoPeak`), and these data
satisfy neither the spread condition `v₊ ≤ 2 v₋` nor the data condition `c(0) < R(T)`. -/
theorem exists_two_isMaxOn_restrictedLogLik_violates :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ t₁ ≠ t₂ ∧
      IsMaxOn (restrictedLogLik twoPeakVar (s • twoPeakEst)) (Ici 0) t₁ ∧
      IsMaxOn (restrictedLogLik twoPeakVar (s • twoPeakEst)) (Ici 0) t₂ ∧
      ∀ vmin vmax : ℝ, (∀ i, vmin ≤ twoPeakVar i) → (∀ i, twoPeakVar i ≤ vmax) →
        ¬ vmax ≤ 2 * vmin ∧ ∀ T, vmax - 2 * vmin ≤ T →
          ¬ cochranQSlope twoPeakVar < residualSqSum (fun i => twoPeakVar i + T)
            (s • twoPeakEst) := by
  obtain ⟨s, hs, t₁, t₂, h0, h1, h2, hm₁, hm₂⟩ := exists_two_isMaxOn_restrictedLogLik_twoPeak
  refine ⟨s, hs, t₁, t₂, h0, by linarith, by linarith, hm₁, hm₂, fun vmin vmax hmin hmax => ?_⟩
  obtain ⟨-, -, hr, hR⟩ := twoPeak_violates_uniqueness_conditions hmin hmax
  exact ⟨not_le.2 hr, fun T hT => not_lt.2 (hR s ⟨hs.1.le, hs.2.le⟩ T hT).le⟩

end MetaAnalysis

end CausalInference
