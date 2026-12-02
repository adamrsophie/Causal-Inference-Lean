/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ThresholdBayes
public import CausalInference.NetworkMetaAnalysis.ThresholdContrast
public import CausalInference.NetworkMetaAnalysis.Pooling

/-!
# Threshold analysis: worked instances

## A network of four treatments

Treatments `A, B, C, D` (`0, 1, 2, 3`); comparisons `A → B`, `A → C`, `B → C` and `C → D`, one
data point each, with independent unit variances (`V = 1`). With reference `A` the basic
parameters are `(d_AB, d_AC, d_AD)` and the design is `fourDesign`. The generalized least squares
matrix is `fourGls` (`glsMatrix_fourDesign`):

```
        y_AB  y_AC  y_BC  y_CD
d_AB    2/3   1/3  -1/3    0
d_AC    1/3   2/3   1/3    0
d_AD    1/3   2/3   1/3    1
```

For the data `y = (1, 2, 1, -1)` the levels are `(0, 1, 2, 1)` (`fourLevels_eq`), so `C` is
recommended. Moving `y_AB` by `β` moves the levels by `β (0, 2/3, 1/3, 1/3)`: the thresholds are
`-6` for `A`, `3` for `B`, and `D` has a zero denominator, so it never overtakes `C`
(`four_zero_denominator`); the invariant interval is `(-6, 3)` (`four_invariant_AB`). Just above
`3` the new best treatment is `B`, just below `-6` it is `A`
(`four_new_best_above`, `four_new_best_below`). Moving `y_CD` gives the interval `(-∞, 1)`, with
zero denominators for `A` and `B` and `D` best above `1` (`four_invariant_CD`); moving `y_BC`
gives `(-3/2, ∞)` (`four_invariant_BC`).

The remaining sections are instances of the other general results: the rule with an
important difference, a top set, rescaling, zero influence, the decision region, reference
invariance in the triangle, a prior that is not reference invariant, the bridge to the scalar
posterior mean, two stages, two treatments, the bias threshold under uncertain bias, the
meta-regression on a binary covariate, and the precision of an indirect comparison.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

namespace ThresholdExamples

open Matrix MetaAnalysis

/-! ### The four treatment network -/

/-- The design of the four treatment network with reference `A`. -/
def fourDesign : Matrix (Fin 4) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; -1, 1, 0; 0, -1, 1]

/-- Its generalized least squares matrix with unit variances. -/
noncomputable def fourGls : Matrix (Fin 3) (Fin 4) ℝ :=
  !![2 / 3, 1 / 3, -1 / 3, 0; 1 / 3, 2 / 3, 1 / 3, 0; 1 / 3, 2 / 3, 1 / 3, 1]

/-- The levels at `β = 0`. -/
def fourBase : Fin 4 → ℝ := ![0, 1, 2, 1]

/-- The data. -/
def fourY : Fin 4 → ℝ := ![1, 2, 1, -1]

theorem glsMatrix_fourDesign : glsMatrix fourDesign 1 = fourGls := by
  have hinv : (fourDesignᵀ * fourDesign)⁻¹ =
      !![2 / 3, 1 / 3, 1 / 3; 1 / 3, 2 / 3, 2 / 3; 1 / 3, 2 / 3, 5 / 3] := by
    refine inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fourDesign, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  rw [glsMatrix, inv_one, Matrix.mul_one, Matrix.mul_one, hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fourDesign, fourGls, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

theorem glsEstimate_fourY : glsEstimate fourDesign 1 fourY = ![1, 2, 1] := by
  rw [glsEstimate, glsMatrix_fourDesign]
  ext i
  fin_cases i <;> simp [fourGls, fourY, mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-- The levels `(0, d̂_AB, d̂_AC, d̂_AD)`. -/
noncomputable def fourLevels (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Fin.cons 0 (glsEstimate fourDesign 1 y)

theorem fourLevels_eq : fourLevels fourY = fourBase := by
  rw [fourLevels, glsEstimate_fourY]
  ext i
  fin_cases i <;> rfl

/-- **The influence of data point `m` on the levels**: `0` for `A`, then column `m` of
`fourGls`. -/
theorem fourLevels_add_smul_single (m : Fin 4) (β : ℝ) :
    fourLevels (fourY + β • Pi.single m 1) =
      fourBase + β • ![0, fourGls 0 m, fourGls 1 m, fourGls 2 m] := by
  have hI : glsInfluence fourDesign 1 m = fun j => fourGls j m := by
    unfold glsInfluence; rw [glsMatrix_fourDesign]
  rw [fourLevels, glsEstimate_add_smul_single, glsEstimate_fourY, hI]
  ext i
  fin_cases i <;> simp [fourBase, Matrix.vecHead, Matrix.vecTail]

/-- At `β = 0`, `C` is strictly best. -/
theorem four_isBest : IsBest fourBase 2 := by
  intro a ha
  fin_cases a <;> norm_num [fourBase] at *

/-- The influence of `y_AB` on the levels. -/
noncomputable def hAB : Fin 4 → ℝ := ![0, 2 / 3, 1 / 3, 1 / 3]

theorem fourLevels_AB (β : ℝ) :
    fourLevels (fourY + β • Pi.single 0 1) = fourBase + β • hAB := by
  rw [fourLevels_add_smul_single]
  simp [fourGls, hAB, fourBase]

/-- **The thresholds of `y_AB`**: `-6` for `A` and `3` for `B`. -/
theorem four_thresholds_AB :
    decisionThreshold fourBase hAB 2 0 = -6 ∧ decisionThreshold fourBase hAB 2 1 = 3 :=
  by constructor <;> norm_num [decisionThreshold, hAB, fourBase]

/-- **A zero denominator**: `y_AB` moves `C` and `D` alike, so `D` never overtakes `C`. -/
theorem four_zero_denominator (β : ℝ) :
    (fourBase + β • hAB) 3 < (fourBase + β • hAB) 2 :=
  (not_overtakes_of_slope_eq (d := fourBase) (h := hAB) (k := 2) (a := 3)
    (by simp [hAB])).2 (by norm_num [fourBase]) β

/-- **The invariant interval of `y_AB`** is `(-6, 3)`. -/
theorem four_invariant_AB :
    {β : ℝ | IsBest (fourLevels (fourY + β • Pi.single 0 1)) 2} = Set.Ioo (-6) 3 := by
  ext β
  simp only [fourLevels_AB, Set.mem_ofPred_eq, Set.mem_Ioo, IsBest]
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    norm_num [hAB, fourBase] at h0 h1
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ a ha
    fin_cases a <;> norm_num [hAB, fourBase] at * <;> linarith

/-- **The new best treatment above the interval is `B`**, by
`eventually_isBest_nhdsGT_threshold`: `B` alone attains the upper end `3`. -/
theorem four_new_best_above :
    thresholdUpper (decisionGap fourBase 2) (decisionGap hAB 2) = ((3 : ℝ) : EReal) ∧
      ∀ᶠ β : ℝ in nhdsWithin 3 (Set.Ioi 3), IsBest (fourBase + β • hAB) 1 := by
  have h := eventually_isBest_nhdsGT_threshold (d := fourBase) (h := hAB) (k := 2) (a := 1)
    four_isBest (by decide) (by simp [hAB]; norm_num)
    (fun b hb hbk => by fin_cases b <;> norm_num [hAB, decisionThreshold, fourBase] at *)
    (fun b hb hba hbk _ => by fin_cases b <;> norm_num [hAB] at *)
  rwa [four_thresholds_AB.2] at h

/-- **The new best treatment below the interval is `A`**: `A` alone attains the lower end
`-6`. -/
theorem four_new_best_below :
    thresholdLower (decisionGap fourBase 2) (decisionGap hAB 2) = ((-6 : ℝ) : EReal) ∧
      ∀ᶠ β : ℝ in nhdsWithin (-6) (Set.Iio (-6)), IsBest (fourBase + β • hAB) 0 := by
  have h := eventually_isBest_nhdsLT_threshold (d := fourBase) (h := hAB) (k := 2) (a := 0)
    four_isBest (by decide) (by simp [hAB])
    (fun b hb hbk => by fin_cases b <;> norm_num [hAB, decisionThreshold, fourBase] at *)
    (fun b hb hba hbk _ => by fin_cases b <;> norm_num [hAB] at *)
  rwa [four_thresholds_AB.1] at h

/-- The influence of `y_CD` on the levels. -/
def hCD : Fin 4 → ℝ := ![0, 0, 0, 1]

/-- **The invariant interval of `y_CD`** is `(-∞, 1)`: `A` and `B` have zero denominators, and
above `1` the new best treatment is `D`. -/
theorem four_invariant_CD :
    {β : ℝ | IsBest (fourLevels (fourY + β • Pi.single 3 1)) 2} = Set.Iio 1 ∧
      ∀ᶠ β : ℝ in nhdsWithin 1 (Set.Ioi 1), IsBest (fourBase + β • hCD) 3 := by
  have hL : ∀ β : ℝ, fourLevels (fourY + β • Pi.single 3 1) = fourBase + β • hCD := by
    intro β
    rw [fourLevels_add_smul_single]
    simp [fourGls, hCD, fourBase]
  refine ⟨?_, ?_⟩
  · ext β
    simp only [hL, Set.mem_ofPred_eq, Set.mem_Iio, IsBest]
    constructor
    · intro h
      have h3 := h 3 (by decide)
      norm_num [hCD, fourBase] at h3
      linarith
    · intro h a ha
      fin_cases a <;> norm_num [hCD, fourBase] at *
      linarith
  · have h := eventually_isBest_nhdsGT_threshold (d := fourBase) (h := hCD) (k := 2)
      (a := 3) four_isBest (by decide) (by simp [hCD])
      (fun b hb hbk => by fin_cases b <;> norm_num [hCD] at *)
      (fun b hb hba hbk _ => by fin_cases b <;> norm_num [hCD] at *)
    have h1 : decisionThreshold fourBase hCD 2 3 = 1 := by
      norm_num [decisionThreshold, hCD, fourBase]
    rw [h1] at h
    exact h.2

/-- **The invariant interval of `y_BC`** is `(-3/2, ∞)`. -/
theorem four_invariant_BC :
    {β : ℝ | IsBest (fourLevels (fourY + β • Pi.single 2 1)) 2} = Set.Ioi (-3 / 2) := by
  have hL : ∀ β : ℝ, fourLevels (fourY + β • Pi.single 2 1) =
      fourBase + β • ![0, -1 / 3, 1 / 3, 1 / 3] := by
    intro β
    rw [fourLevels_add_smul_single]
    simp [fourGls, fourBase]
  ext β
  simp only [hL, Set.mem_ofPred_eq, Set.mem_Ioi, IsBest]
  constructor
  · intro h
    have h1 := h 1 (by decide)
    norm_num [fourBase] at h1
    linarith
  · intro h a ha
    fin_cases a <;> norm_num [fourBase] at * <;> linarith

/-! ### Other decision rules and properties, with the influence of `y_AB` -/

/-- **The invariant set of `y_AB`** as a `decisionInvariantSet`. -/
theorem four_decisionInvariantSet : decisionInvariantSet fourBase hAB 2 = Set.Ioo (-6) 3 := by
  rw [← four_invariant_AB]
  ext β
  simp only [Set.mem_ofPred_eq, fourLevels_AB]
  rfl

/-- **An important difference of `1/2`** (`mem_bestWithin_iff`) widens the interval to
`(-15/2, 9/2)`: the thresholds become `-(2 + 1/2) / (1/3)` and `-(1 + 1/2) / (-1/3)`. -/
theorem four_bestWithin :
    {β : ℝ | IsBestWithin (1 / 2) (fourBase + β • hAB) 2} = Set.Ioo (-15 / 2) (9 / 2) := by
  ext β
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo, IsBestWithin]
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    norm_num [hAB, fourBase] at h0 h1
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ a ha
    fin_cases a <;> norm_num [hAB, fourBase] at *
    all_goals linarith

/-- **The top three set** `{B, C, D}` (`keepsOrder_topSetPairs_iff`) is unchanged by moving
`y_AB` exactly on `(-3/2, ∞)`: the binding pair is `B` above `A`. -/
theorem four_topSet :
    {β : ℝ | KeepsOrder (fourBase + β • hAB) (topSetPairs {1, 2, 3})} = Set.Ioi (-3 / 2) := by
  ext β
  simp only [Set.mem_ofPred_eq, Set.mem_Ioi, keepsOrder_topSetPairs_iff]
  constructor
  · intro h
    have := h 1 (by decide) 0 (by decide)
    norm_num [hAB, fourBase] at this
    linarith
  · intro h x hx y hy
    have hy0 : y = 0 := by fin_cases y <;> simp_all
    subst hy0
    fin_cases x <;> norm_num [hAB, fourBase] at *
    all_goals linarith

/-- **Rescaling** (`decisionInvariantSet_smul`): doubling the levels doubles the interval. -/
theorem four_smul : decisionInvariantSet ((2 : ℝ) • fourBase) hAB 2 = Set.Ioo (-12) 6 := by
  rw [(decisionInvariantSet_smul fourBase hAB 2 two_pos).2, four_decisionInvariantSet]
  ext β
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ two_ne_zero]
  simp only [Set.mem_Ioo, smul_eq_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Zero influence on every decision contrast** (`decisionInvariantSet_eq_univ`): a data point
moving every level by the same amount never changes the recommendation. -/
theorem four_eq_univ : decisionInvariantSet fourBase (fun _ => 1) 2 = Set.univ :=
  decisionInvariantSet_eq_univ four_isBest fun _ => rfl

/-- **Monotonicity in the gaps** (`decisionInvariantSet_mono`): raising the level of `C` by `1`
keeps `(-6, 3)` invariant. -/
theorem four_mono : Set.Ioo (-6) 3 ⊆ decisionInvariantSet (fourBase + Pi.single 2 1) hAB 2 := by
  rw [← four_decisionInvariantSet]
  refine decisionInvariantSet_mono fun a => ?_
  fin_cases a <;> norm_num [fourBase]

/-- The padded influence matrix of the four treatment network. -/
noncomputable def fourH : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; 2 / 3, 1 / 3, -1 / 3, 0; 1 / 3, 2 / 3, 1 / 3, 0; 1 / 3, 2 / 3, 1 / 3, 1]

/-- **Along a direction the scalar result holds** (`smul_mem_decisionRegion_iff`): moving the
data along `y_AB` keeps the recommendation exactly on `(-6, 3)`; and since the region is convex
(`convex_decisionRegion`), the midpoint of the moves `2` of `y_AB` and `1/2` of `y_CD` keeps it
too. -/
theorem four_region :
    (∀ β : ℝ, β • Pi.single 0 1 ∈ decisionRegion fourBase fourH 2 ↔ β ∈ Set.Ioo (-6) 3) ∧
      (1 / 2 : ℝ) • ((2 : ℝ) • Pi.single (0 : Fin 4) 1) +
        (1 / 2 : ℝ) • ((1 / 2 : ℝ) • Pi.single (3 : Fin 4) 1) ∈
          decisionRegion fourBase fourH 2 := by
  have hcol0 : fourH *ᵥ Pi.single 0 1 = hAB := by
    ext i; fin_cases i <;> simp [fourH, hAB, mulVec, dotProduct, Fin.sum_univ_succ]
  have hcol3 : fourH *ᵥ Pi.single 3 1 = hCD := by
    ext i; fin_cases i <;> simp [fourH, hCD, mulVec, dotProduct, Fin.sum_univ_succ]
  have h1 : ∀ β : ℝ, β • Pi.single 0 1 ∈ decisionRegion fourBase fourH 2 ↔
      β ∈ Set.Ioo (-6) 3 := fun β => by
    rw [smul_mem_decisionRegion_iff, hcol0, four_decisionInvariantSet]
  refine ⟨h1, (convex_decisionRegion fourBase fourH 2) ((h1 2).2 (by norm_num)) ?_
    (by norm_num) (by norm_num) (by norm_num)⟩
  rw [smul_mem_decisionRegion_iff, hcol3]
  intro a ha
  fin_cases a <;> norm_num [hCD, fourBase] at *

/-! ### The reference treatment in the triangle -/

/-- **Reference invariance** (`networkLevels_sub_eq`) in the connected triangle of
`Pooling.lean` with unit variances: the contrasts of the levels with reference `a` and with
reference `b` agree for every data vector. -/
theorem triangle_reference_invariant (y : Fin 3 → ℝ) (k a : Fin 3) :
    networkLevels triangleTail triangleHead 1 1 y k -
        networkLevels triangleTail triangleHead 1 1 y a =
      networkLevels triangleTail triangleHead 0 1 y k -
        networkLevels triangleTail triangleHead 0 1 y a :=
  networkLevels_sub_eq comparisonGraph_triangle_connected PosDef.one 0 1 y k a

/-- The triangle design with reference `b`, in the basic parameters `(d_ba, d_bc)`. -/
def triangleDesignB : Matrix (Fin 3) (Fin 2) ℝ := !![-1, 0; -1, 1; 0, 1]

/-- The two designs have the same column space: `X_b = X_a T` with `T` the change of
reference. -/
theorem triangleDesignB_eq : triangleDesignB = triangleDesign * !![(-1 : ℝ), 0; -1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [triangleDesignB, triangleDesign, Matrix.mul_apply, Fin.sum_univ_succ]

/-- **A prior on the basic parameters is not reference invariant.** With unit variances, the
prior `N(0, I)` on the basic parameters and the data `y = (-3, 0, 2)`, the penalized levels with
reference `a` are `(0, -13/8, 1/8)`, recommending `c`, while with reference `b` they are
`(11/8, 0, 9/8)`, recommending `a`. -/
theorem triangle_prior_not_invariant :
    penalizedEstimate triangleDesign 1 1 0 ![-3, 0, 2] = ![-13 / 8, 1 / 8] ∧
      penalizedEstimate triangleDesignB 1 1 0 ![-3, 0, 2] = ![11 / 8, 9 / 8] ∧
      IsBest (![0, -13 / 8, 1 / 8] : Fin 3 → ℝ) 2 ∧ IsBest (![11 / 8, 0, 9 / 8] : Fin 3 → ℝ) 0 := by
  have hu : ∀ X : Matrix (Fin 3) (Fin 2) ℝ,
      IsUnit (Xᵀ * (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ * X + 1) :=
    fun X => (posDef_gram_add PosDef.one PosDef.one).isUnit
  refine ⟨penalizedEstimate_eq_of_normal (hu _) ?_, penalizedEstimate_eq_of_normal (hu _) ?_,
    fun a ha => ?_, fun a ha => ?_⟩
  · ext i; fin_cases i <;>
      simp [triangleDesign, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.one_apply] <;> norm_num
  · ext i; fin_cases i <;>
      simp [triangleDesignB, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.one_apply] <;> norm_num
  · fin_cases a <;> norm_num at *
  · fin_cases a <;> norm_num at *

/-- **The penalized estimate is the unique minimizer** (`penalizedObjective_le`), here with the
triangle, unit variances and the prior `N(0, I)`. -/
theorem triangle_penalized_min (β : Fin 2 → ℝ) :
    penalizedObjective triangleDesign 1 1 0 ![-3, 0, 2] ![-13 / 8, 1 / 8] ≤
      penalizedObjective triangleDesign 1 1 0 ![-3, 0, 2] β := by
  rw [← triangle_prior_not_invariant.1]
  exact (penalizedObjective_le PosDef.one transpose_one
    (posDef_gram_add PosDef.one PosDef.one) 0 _ β).1

/-- **The bridge to the posterior mean** (`penalizedEstimate_ones_eq_posteriorMean`): two
estimates `1` and `3` with unit variances and the prior `N(0, 1)` give `4 / 3`. -/
theorem ones_posteriorMean :
    penalizedEstimate (Matrix.of fun (_ : Fin 2) (_ : Unit) => (1 : ℝ)) (diagonal ![1, 1])
        (Matrix.of fun _ _ => 1 / 1) (fun _ => 0) ![1, 3] = fun _ => 4 / 3 := by
  rw [penalizedEstimate_ones_eq_posteriorMean one_pos (fun i => by fin_cases i <;> norm_num)]
  funext
  simp [posteriorMean, posteriorPrecision, ivwEstimate_eq_sum, ivWeight, Fin.sum_univ_two]
  norm_num

/-! ### Two stages -/

/-- Three studies: studies `0` and `1` compare the first pair of treatments, study `2` the
second. -/
def studyContrast : Fin 3 → Fin 2 := ![0, 0, 1]

/-- **Shares of studies** (`studyShare_lt_one`, `studyShare_eq_one_iff`): with unit variances,
each of the two studies of the first comparison has share `1/2`, so its thresholds are twice
those of the contrast, and the single study of the second comparison has share `1`. -/
theorem studyShare_example :
    studyShare studyContrast (fun _ => 1) 0 = 1 / 2 ∧
      studyShare studyContrast (fun _ => 1) 0 < 1 ∧
        studyShare studyContrast (fun _ => 1) 2 = 1 := by
  refine ⟨?_, studyShare_lt_one (fun _ => one_pos) (j := 1) (by decide) rfl,
    (studyShare_eq_one_iff (fun _ => one_pos) 2).2 (fun j hj => by fin_cases j <;> simp_all
      [studyContrast])⟩
  have hc : (Finset.univ.filter fun i : Fin 3 => studyContrast i = studyContrast 0).card = 2 := by
    decide
  simp only [studyShare, contrastWeight, div_one, Finset.sum_const, nsmul_eq_mul, hc]
  norm_num

/-- **One stage equals two stages** (`glsEstimate_studyDesign`) for the three studies, with any
design of the two comparisons. -/
theorem studyDesign_example (X : Matrix (Fin 2) (Fin 1) ℝ) (z : Fin 3 → ℝ) :
    glsEstimate (Matrix.of fun i j => X (studyContrast i) j) (diagonal fun _ => 1) z =
      glsEstimate X (diagonal fun e => 1 / contrastWeight studyContrast (fun _ => 1) e)
        (studyPooledContrast studyContrast (fun _ => 1) z) :=
  glsEstimate_studyDesign X (fun e => by fin_cases e; exacts [⟨0, rfl⟩, ⟨2, rfl⟩])
    (fun _ => one_pos) z

/-- **Two treatments** (`twoTreatment_threshold`): two studies with unit variances and estimates
`1` and `-1/2` pool to `1/4`; the first study has normalized weight `1/2`, so its threshold is
`-(1/4) / (1/2) = -1/2`. -/
theorem twoTreatment_example (β : ℝ) :
    0 < ivwEstimate (fun _ => 1) (![1, -1 / 2] + β • Pi.single 0 1) ↔ -1 / 2 < β := by
  have h := (twoTreatment_threshold (v := fun _ : Fin 2 => (1 : ℝ)) (fun _ => one_pos)
    ![1, -1 / 2] 0 β).1
  have hv : ivwEstimate (fun _ : Fin 2 => (1 : ℝ)) ![1, -1 / 2] = 1 / 4 := by
    simp [ivwEstimate_eq_sum, ivWeight, Fin.sum_univ_two]; norm_num
  have hω : ivWeight (fun _ : Fin 2 => (1 : ℝ)) 0 / ∑ j, ivWeight (fun _ : Fin 2 => (1 : ℝ)) j =
      1 / 2 := by simp [ivWeight]
  rw [h, hv, hω]
  norm_num

/-! ### Uncertain bias -/

/-- **Allowing for bias uncertainty can lower the threshold.** One study with estimate `1` and
weight `1`, the rest of the evidence with weight `1` and estimate `-1/2` (`R = -1/2`). With a
known bias the pooled estimate `1/4` is positive and the bias threshold is `1/2`; inflating the
variance of the study by `2` (weight `1/3`) makes the pooled estimate `-1/8` with no bias at all,
and the threshold drops to `-1/2` (`biasThreshold_lt_iff` with `R < 0`). -/
theorem bias_uncertainty_example :
    twoArmBiasEstimate (-1 / 2) 1 1 1 0 = 1 / 4 ∧
      twoArmBiasEstimate (-1 / 2) 1 1 (1 / 3) 0 = -1 / 8 ∧
      (1 : ℝ) + (-1 / 2) / 1 = 1 / 2 ∧ (1 : ℝ) + (-1 / 2) / (1 / 3) = -1 / 2 ∧
      ¬ ((1 : ℝ) + (-1 / 2) / 1 < 1 + (-1 / 2) / (1 / 3)) ∧
      (∀ β : ℝ, 0 < twoArmBiasEstimate (-1 / 2) 1 1 (1 / 3) β ↔ β < 1 + (-1 / 2) / (1 / 3)) := by
  refine ⟨by norm_num [twoArmBiasEstimate], by norm_num [twoArmBiasEstimate], by norm_num,
    by norm_num, fun h => ?_, fun β => twoArmBiasEstimate_pos_iff one_pos (by norm_num)⟩
  have := (biasThreshold_lt_iff (R := -1 / 2) (y := 1) (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1)).1 h
  norm_num at this

/-! ### Meta-regression on a binary covariate -/

instance : Nonempty {i : Fin 3 // i = 0} := ⟨⟨0, rfl⟩⟩

instance : Nonempty {i : Fin 3 // ¬ i = 0} := ⟨⟨1, by decide⟩⟩

/-- **The meta-regression gives the adjusted indirect comparison** (`glsEstimate_groupDesign`):
one study of `A` against `B` with estimate `3` and two of `A` against `C` with estimates `0` and
`2`, all with unit variances, give the intercept `1` (the pooled `A` against `C` estimate) and
the coefficient `2 = 3 - 1`. -/
theorem groupDesign_example :
    glsEstimate (groupDesign fun i : Fin 3 => i = 0) (diagonal fun _ => 1) ![3, 0, 2] = ![1, 2] ∧
      glsEstimate (groupDesign fun i : Fin 3 => i = 0) (diagonal fun _ => 1) ![3, 0, 2] =
        ![ivwEstimate (fun _ : {i : Fin 3 // ¬ i = 0} => (1 : ℝ)) (fun i => ![3, 0, 2] i.1),
          ivwEstimate (fun _ : {i : Fin 3 // i = 0} => (1 : ℝ)) (fun i => ![3, 0, 2] i.1) -
            ivwEstimate (fun _ : {i : Fin 3 // ¬ i = 0} => (1 : ℝ)) (fun i => ![3, 0, 2] i.1)] := by
  refine ⟨?_, glsEstimate_groupDesign (fun _ => one_pos) _⟩
  have hG : groupDesign (fun i : Fin 3 => i = 0) = !![1, 1; 1, 0; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [groupDesign]
  have hV : (diagonal fun _ : Fin 3 => (1 : ℝ)) = 1 := diagonal_one
  have hX : Function.Injective (groupDesign fun i : Fin 3 => i = 0).mulVec := by
    intro β β' h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [groupDesign, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    funext j; fin_cases j
    · simpa using h1
    · simp; linarith
  refine glsEstimate_eq_of_normal (isUnit_gram_inv (by rw [hV]; exact PosDef.one) hX) ?_
  rw [hV, inv_one]
  rw [hG]
  ext j; fin_cases j <;>
    simp [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-! ### Precision of an indirect comparison -/

open BiasAnalysis.VarianceFormulas in
/-- **One direct study is worth four indirect ones** (`ivPooledVariance_indirect_eq`): with unit
variances, one study on each side of an indirect comparison gives variance `2`, four times the
variance `1/2` of the direct comparison from the same two studies. -/
theorem indirect_precision_example :
    ivPooledVariance (fun _ : Fin 1 => (1 : ℝ)) + ivPooledVariance (fun _ : Fin 1 => (1 : ℝ)) = 2 ∧
      ivPooledVariance (fun _ : Fin (2 * 1) => (1 : ℝ)) = 1 / 2 := by
  have h := ivPooledVariance_indirect_eq (σ2 := 1) one_pos (k := 1) one_pos
  have h1 : ivPooledVariance (fun _ : Fin 1 => (1 : ℝ)) = 1 := by
    simp [ivPooledVariance_eq, ivWeight]
  rw [h1] at h ⊢
  constructor
  · norm_num
  · linarith

end ThresholdExamples

end NetworkMetaAnalysis

end CausalInference
