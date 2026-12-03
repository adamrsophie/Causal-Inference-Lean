/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ComponentIdentification
public import CausalInference.BiasAnalysis.DistributionsExamples

/-!
# Component network meta-analysis: treatment hierarchies

A treatment hierarchy ranks a finite set `T` of treatments from estimated levels `θ` (larger is
better) and their covariance `V`.

* The **rank** of `i` is `|T| - #{j : θ_j < θ_i}` (`hierarchyRank`).
* The **P-score** of `i` is `(1 / (|T| - 1)) ∑_{j ≠ i} Φ((θ_i - θ_j) / σ_ij)` with
  `σ_ij² = V_ii + V_jj - V_ij - V_ji` (`pScore`, `pairwiseSE`).
* The **SUCRA** of an expected rank `e` is `(|T| - e) / (|T| - 1)` (`sucra`).

Two values are conventions of the definitions. For a pair with `σ_ij = 0` the term of `j` in the
P-score is `Φ(0) = 1 / 2`, since `x / 0 = 0` (`cdf_div_pairwiseSE_of_eq_zero` in
`ComponentCompletionRanking`); `σ_ij = 0` exactly when `V_ii + V_jj - V_ij - V_ji ≤ 0`
(`pairwiseSE_eq_zero_iff`). With one treatment the denominator `|T| - 1` is `0`, and the P-score
and the SUCRA are `0` (`pScore_of_card_eq_one`, `sucra_one`).

**Invariance and identification.** The rank and the P-score depend on the levels only through
the relative effects `θ_i - θ_j` (`hierarchyRank_congr`, `pScore_congr`), so they are unchanged
by a common shift of the levels. In the additive component model, when every relative effect
among the ranked treatments is estimable, the P-scores of the additive levels `C γ` take the same
value for all component effects with the same mean vector (`pScore_identified`). It suffices to
check the relative effects against one reference treatment `r`: the row of the relative effect
of `j` against `i` is the difference of the rows against `r`
(`treatmentContrast_sub_treatmentContrast`), and the estimable rows are closed under
differences (`IsLinearEstimable.sub`), so the relative effects against `r` being estimable makes all
of them estimable (`isEstimable_treatmentContrast_of_reference`).

**Sums.** For at least two treatments the P-scores sum to `|T| / 2` (`sum_pScore`), using
`Φ(x) + Φ(-x) = 1`; a pair with `σ_ij = 0` contributes `Φ(0) + Φ(0) = 1` through the convention
above. With distinct levels the ranks sum to `|T| (|T| + 1) / 2`
(`sum_hierarchyRank`).

**SUCRA and P-scores.** For random levels `θ` the expected rank of `i` is
`|T| - ∑_j P(θ_j < θ_i)` (`integral_hierarchyRank`), which is the expected rank built from the
pairwise probabilities `π_ij = P(θ_j < θ_i)` (`integral_hierarchyRank_eq_expectedRank`). The
SUCRA of the expected rank built from pairwise probabilities `π_ij` is
`(1 / (|T| - 1)) ∑_{j ≠ i} π_ij` (`sucra_expectedRank`); with
`π_ij = Φ((θ_i - θ_j) / σ_ij)` this is the P-score (`pScore_eq_sucra`).

## Main definitions

* `hierarchyRank`, `pairwiseSE`, `pScore`, `sucra`, `expectedRank`.

## Main results

* `hierarchyRank_congr`, `pScore_congr`, `pScore_identified`.
* `treatmentContrast_sub_treatmentContrast`, `IsLinearEstimable.sub`,
  `isEstimable_treatmentContrast_of_reference`.
* `sum_pScore`, `sum_hierarchyRank`.
* `integral_hierarchyRank`, `integral_hierarchyRank_eq_expectedRank`, `sucra_expectedRank`,
  `pScore_eq_sucra`.

## References

* A. Wigle, A. Béliveau, A. Nikolakopoulou and L. Lin, *Creating treatment and component
  hierarchies in component network meta-analysis*, arXiv 2605.15142 (2026).
* G. Rücker and G. Schwarzer, *Ranking treatments in frequentist network meta-analysis works
  without resampling methods*, BMC Medical Research Methodology 15 (2015).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory BiasAnalysis.Distributions

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- The **rank** of treatment `i` (larger levels are better): `|T| - #{j : θ_j < θ_i}`. -/
noncomputable def hierarchyRank (θ : T → ℝ) (i : T) : ℝ :=
  Fintype.card T - (Finset.univ.filter fun j => θ j < θ i).card

/-- The standard error `√(V_ii + V_jj - V_ij - V_ji)` of the relative effect of `i` and `j`.
It is `0` exactly when `V_ii + V_jj - V_ij - V_ji ≤ 0` (`pairwiseSE_eq_zero_iff`), since
`Real.sqrt` is `0` on the nonpositive reals. -/
noncomputable def pairwiseSE (V : Matrix T T ℝ) (i j : T) : ℝ :=
  Real.sqrt (V i i + V j j - V i j - V j i)

/-- The **P-score** of treatment `i`: `(1 / (|T| - 1)) ∑_{j ≠ i} Φ((θ_i - θ_j) / σ_ij)`, for at
least two treatments and `σ_ij ≠ 0`. Outside these cases the value is a convention: a pair with
`σ_ij = 0` contributes the term `Φ(0) = 1 / 2` (`cdf_div_pairwiseSE_of_eq_zero`), whatever the
order of `θ_i` and `θ_j`, and with one treatment the P-score is `0`, a division by `0`
(`pScore_of_card_eq_one`). -/
noncomputable def pScore (θ : T → ℝ) (V : Matrix T T ℝ) (i : T) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, cdf (gaussianReal 0 1) ((θ i - θ j) / pairwiseSE V i j)) /
    (Fintype.card T - 1)

/-- The **SUCRA** of the expected rank `e` among `n` treatments: `(n - e) / (n - 1)`, for
`n ≥ 2`. With one treatment it is `0`, a division by `0` (`sucra_one`). -/
noncomputable def sucra (n : ℕ) (e : ℝ) : ℝ := (n - e) / (n - 1)

/-- The **expected rank** of `i` built from the probabilities `π_ij` that `i` beats `j`:
`|T| - ∑_{j ≠ i} π_ij`. -/
def expectedRank (π : T → T → ℝ) (i : T) : ℝ :=
  Fintype.card T - ∑ j ∈ Finset.univ.erase i, π i j

/-! ### Invariance and identification -/

omit [DecidableEq T] in
/-- **The rank depends only on the relative effects.** -/
theorem hierarchyRank_congr {θ θ' : T → ℝ} (h : ∀ i j, θ i - θ j = θ' i - θ' j) (i : T) :
    hierarchyRank θ i = hierarchyRank θ' i := by
  have hf : (Finset.univ.filter fun j => θ j < θ i) = Finset.univ.filter fun j => θ' j < θ' i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← sub_pos, h i j, sub_pos]
  rw [hierarchyRank, hierarchyRank, hf]

/-- **The P-score depends only on the relative effects.** -/
theorem pScore_congr {θ θ' : T → ℝ} (h : ∀ i j, θ i - θ j = θ' i - θ' j) (V : Matrix T T ℝ)
    (i : T) : pScore θ V i = pScore θ' V i := by
  simp only [pScore, h]

/-- **The P-scores of the additive levels are identified** when every relative effect among the
ranked treatments `ι i` is estimable: component effects with the same mean vector give the same
P-scores. -/
theorem pScore_identified {E K Comp : Type*} [Fintype E] [Fintype K] [DecidableEq K]
    [Fintype Comp] {tail head : E → K} {C : Matrix K Comp ℝ} {ι : T → K}
    (hest : ∀ i j,
      IsLinearEstimable (componentDesign tail head C) (treatmentContrast C (ι j) (ι i)))
    {γ γ' : Comp → ℝ}
    (hγ : componentDesign tail head C *ᵥ γ = componentDesign tail head C *ᵥ γ')
    (V : Matrix T T ℝ) (i : T) :
    pScore (fun k => (C *ᵥ γ) (ι k)) V i = pScore (fun k => (C *ᵥ γ') (ι k)) V i := by
  refine pScore_congr (fun a b => ?_) V i
  have := (isEstimable_iff_identified _ _).1 (hest a b) γ γ' hγ
  rwa [treatmentContrast_dotProduct, treatmentContrast_dotProduct] at this

omit [Fintype T] [DecidableEq T] in
/-- **The rows of relative effects against a reference**:
`(C_j - C_r) - (C_i - C_r) = C_j - C_i`. -/
theorem treatmentContrast_sub_treatmentContrast {K Comp : Type*} (C : Matrix K Comp ℝ)
    (r i j : K) :
    treatmentContrast C r j - treatmentContrast C r i = treatmentContrast C i j := by
  funext c
  simp only [Pi.sub_apply, treatmentContrast]
  ring

omit [Fintype T] [DecidableEq T] in
/-- The estimable rows are closed under differences. -/
theorem IsLinearEstimable.sub {n p : Type*} [Fintype n] {X : Matrix n p ℝ} {c₁ c₂ : p → ℝ}
    (h₁ : IsLinearEstimable X c₁) (h₂ : IsLinearEstimable X c₂) :
    IsLinearEstimable X (c₁ - c₂) := by
  obtain ⟨a₁, ha₁⟩ := h₁
  obtain ⟨a₂, ha₂⟩ := h₂
  exact ⟨a₁ - a₂, by rw [mulVec_sub, ha₁, ha₂]⟩

omit [Fintype T] [DecidableEq T] in
/-- **It suffices to check the relative effects against a reference**: if the relative effects of
`i` and `j` against `r` are estimable, so is the relative effect of `j` against `i`. -/
theorem isEstimable_treatmentContrast_of_reference {E K Comp : Type*} [Fintype E] [Fintype K]
    [DecidableEq K] [Finite Comp] {tail head : E → K} {C : Matrix K Comp ℝ} {r i j : K}
    (hi : IsLinearEstimable (componentDesign tail head C) (treatmentContrast C r i))
    (hj : IsLinearEstimable (componentDesign tail head C) (treatmentContrast C r j)) :
    IsLinearEstimable (componentDesign tail head C) (treatmentContrast C i j) := by
  have := Fintype.ofFinite Comp
  rw [← treatmentContrast_sub_treatmentContrast C r i j]
  exact hj.sub hi

/-! ### Sums of P-scores and of ranks -/

/-- The sum of a function over the ordered pairs of distinct treatments, written over rows. -/
theorem sum_erase_eq_sum_ite (f : T → T → ℝ) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, f i j = ∑ i, ∑ j, if j ≠ i then f i j else 0 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  congr 1
  ext j
  simp [and_comm]

/-- **A symmetric sum over ordered pairs**: if `f i j + f j i = 1` for `i ≠ j`, the sum over the
ordered pairs of distinct treatments is `|T| (|T| - 1) / 2`. -/
theorem sum_erase_of_add_eq_one {f : T → T → ℝ} (h : ∀ i j, i ≠ j → f i j + f j i = 1) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, f i j =
      (Fintype.card T : ℝ) * (Fintype.card T - 1) / 2 := by
  have hswap : ∑ i : T, ∑ j : T, (if j ≠ i then f i j else 0) =
      ∑ i : T, ∑ j : T, (if j ≠ i then f j i else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      by_cases hij : j = i
      · simp [hij]
      · simp [hij, Ne.symm hij]
  have hsum : ∑ i : T, ∑ j : T, ((if j ≠ i then f i j else 0) + (if j ≠ i then f j i else 0)) =
      ∑ i : T, ∑ j ∈ Finset.univ.erase i, (1 : ℝ) := by
    rw [sum_erase_eq_sum_ite]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      by_cases hij : j = i
      · simp [hij]
      · simp only [ne_eq, hij, not_false_eq_true, ite_true]
        exact h i j (Ne.symm hij)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem
    (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  rw [← hswap] at hsum
  rw [sum_erase_eq_sum_ite]
  have hcard : 1 ≤ Fintype.card T ∨ Fintype.card T = 0 := by omega
  rcases hcard with hc | hc
  · rw [Nat.cast_sub hc] at hsum
    push_cast at hsum
    linarith
  · have : IsEmpty T := Fintype.card_eq_zero_iff.1 hc
    simp

/-- **The P-scores sum to half the number of treatments**, for at least two treatments: the
terms of `i` against `j` and of `j` against `i` sum to `Φ(x) + Φ(-x) = 1`; for a pair with
`σ_ij = 0` this is `Φ(0) + Φ(0) = 1` through the convention of `pScore`. -/
theorem sum_pScore (θ : T → ℝ) (V : Matrix T T ℝ) (hT : 2 ≤ Fintype.card T) :
    ∑ i, pScore θ V i = Fintype.card T / 2 := by
  have hsym : ∀ i j, pairwiseSE V i j = pairwiseSE V j i := fun i j => by
    rw [pairwiseSE, pairwiseSE]
    congr 1
    ring
  have h := sum_erase_of_add_eq_one (T := T)
    (f := fun i j => cdf (gaussianReal 0 1) ((θ i - θ j) / pairwiseSE V i j)) fun i j _ => by
      rw [hsym j i, ← neg_sub (θ i), neg_div, cdf_stdNormal_neg]
      ring
  have hn : (Fintype.card T : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card T := by exact_mod_cast hT
    linarith
  simp only [pScore, ← Finset.sum_div, h]
  field_simp

omit [DecidableEq T] in
/-- **The ranks of distinct levels sum to `|T| (|T| + 1) / 2`.** -/
theorem sum_hierarchyRank {θ : T → ℝ} (hθ : Function.Injective θ) :
    ∑ i, hierarchyRank θ i = (Fintype.card T : ℝ) * (Fintype.card T + 1) / 2 := by
  classical
  have hcount : ∀ i, ((Finset.univ.filter fun j => θ j < θ i).card : ℝ) =
      ∑ j ∈ Finset.univ.erase i, if θ j < θ i then 1 else 0 := by
    intro i
    rw [Finset.natCast_card_filter]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp
  have h := sum_erase_of_add_eq_one (T := T)
    (f := fun i j => if θ j < θ i then (1 : ℝ) else 0) fun i j hij => by
      rcases lt_trichotomy (θ i) (θ j) with hlt | heq | hgt
      · simp [hlt, not_lt.2 hlt.le]
      · exact absurd (hθ heq) hij
      · simp [hgt, not_lt.2 hgt.le]
  simp only [hierarchyRank, Finset.sum_sub_distrib, hcount, h, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-! ### SUCRA and P-scores -/

/-- **The SUCRA of the expected rank** from pairwise probabilities `π_ij` is
`(1 / (|T| - 1)) ∑_{j ≠ i} π_ij`. -/
theorem sucra_expectedRank (π : T → T → ℝ) (i : T) :
    sucra (Fintype.card T) (expectedRank π i) =
      (∑ j ∈ Finset.univ.erase i, π i j) / (Fintype.card T - 1) := by
  rw [sucra, expectedRank, sub_sub_cancel]

/-- **The P-score is the SUCRA of the expected rank** built from the pairwise probabilities
`Φ((θ_i - θ_j) / σ_ij)`. -/
theorem pScore_eq_sucra (θ : T → ℝ) (V : Matrix T T ℝ) (i : T) :
    pScore θ V i = sucra (Fintype.card T)
      (expectedRank (fun i j => cdf (gaussianReal 0 1) ((θ i - θ j) / pairwiseSE V i j)) i) := by
  rw [sucra_expectedRank, pScore]

omit [DecidableEq T] in
/-- **The expected rank of random levels**: `E rank(i) = |T| - ∑_j P(θ_j < θ_i)`. -/
theorem integral_hierarchyRank {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {θ : Ω → T → ℝ} (hθ : ∀ j, Measurable fun ω => θ ω j) (i : T) :
    ∫ ω, hierarchyRank (θ ω) i ∂P =
      Fintype.card T - ∑ j, P.real {ω | θ ω j < θ ω i} := by
  have hs : ∀ j, MeasurableSet {ω | θ ω j < θ ω i} := fun j => measurableSet_lt (hθ j) (hθ i)
  have hpt : ∀ ω, hierarchyRank (θ ω) i =
      Fintype.card T - ∑ j, {ω | θ ω j < θ ω i}.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    rw [hierarchyRank, Finset.natCast_card_filter]
    congr 1
  simp_rw [hpt]
  rw [integral_sub (integrable_const _)
    (integrable_finsetSum _ fun j _ => (integrable_const 1).indicator (hs j)),
    integral_finsetSum _ fun j _ => (integrable_const 1).indicator (hs j), integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [integral_indicator_const 1 (hs j), smul_eq_mul,
    mul_one]

/-- **The expected rank of random levels is the expected rank of the pairwise probabilities**
`π_ij = P(θ_j < θ_i)`. -/
theorem integral_hierarchyRank_eq_expectedRank {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {θ : Ω → T → ℝ} (hθ : ∀ j, Measurable fun ω => θ ω j) (i : T) :
    ∫ ω, hierarchyRank (θ ω) i ∂P =
      expectedRank (fun i j => P.real {ω | θ ω j < θ ω i}) i := by
  rw [integral_hierarchyRank P hθ i, expectedRank,
    Finset.sum_erase (f := fun j => P.real {ω | θ ω j < θ ω i}) _ (by simp)]

end NetworkMetaAnalysis

end CausalInference
