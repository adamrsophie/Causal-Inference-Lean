/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.IndirectComparisonAttainment

/-!
# The common target bound over all target prevalences

`commonTargetBound L_A K₁ L_B K₂ q` is the greatest unanchored bias ratio for a common target
prevalence `q` (`isGreatest_commonTargetBound`). This file studies its supremum over the target
prevalence, `commonTargetSup L_A K₁ L_B K₂ = sup_{q ∈ [0, 1]} commonTargetBound L_A K₁ L_B K₂ q`,
for `L_A, K₁, L_B, K₂ ≥ 1`.

* **Structure in `q`**: the bound is symmetric under `q ↦ 1 - q`
  (`commonTargetBound_one_sub`), equals `boundingFactor L_B K₂` at `q = 0` and `q = 1`
  (`commonTargetBound_zero`, `commonTargetBound_one`) and is continuous on `[0, 1]`
  (`continuousOn_commonTargetBound`). Hence the supremum over `[0, 1]` is a maximum
  (`exists_commonTargetSup_eq`), and it equals the supremum over `(0, 1)`
  (`sSup_image_Ioo_commonTargetBound`).
* **Monotonicity**: the source and target factors are nondecreasing in `L` and `K`
  (`sourceFactor_le_sourceFactor`, `targetFactor_le_targetFactor`), so the bound and its
  supremum are nondecreasing in each of the four parameters (`commonTargetBound_mono`,
  `commonTargetSup_mono`).
* **Comparison with the product of bounding factors**: `commonTargetSup ≤ BF_A BF_B`
  (`commonTargetSup_le_mul_boundingFactor`), with equality if and only if one of `L_A`, `K₁`,
  `L_B`, `K₂` equals `1` (`commonTargetSup_eq_mul_boundingFactor_iff`); otherwise the inequality
  is strict (`commonTargetSup_lt_mul_boundingFactor`).
* **Closed forms in the degenerate cases**: if `L_A = 1` or `K₁ = 1` the supremum is
  `boundingFactor L_B K₂`, attained at `q = 0` and `q = 1` and, for `L_B, K₂ > 1`, at no
  `q ∈ (0, 1)` (`commonTargetSup_of_source_eq_one`, `commonTargetBound_lt_commonTargetSup`);
  if `L_B = 1` or `K₂ = 1` it is `boundingFactor L_A K₁`, attained at `q = 1 / K₁`
  (`commonTargetSup_of_target_eq_one`).
* **A lower bound in general**:
  `max (BF_B) (BF_A max (t_B(1/K₁)) (t_B(1 - 1/K₁))) ≤ commonTargetSup`, with `t_B` the target
  factor of arm `B` (`le_commonTargetSup`).
* **Numeric instances**: `commonTargetSup 2 2 2 2 = 8/5`, attained at `q = 1/2`, below the
  product `16/9` (`commonTargetSup_two`); `commonTargetSup 1 4 3 2 = 3/2` with no maximizer in
  `(0, 1)`; `commonTargetSup 3 2 1 5 = 3/2` attained at `q = 1/2`.

## Main definitions

* `commonTargetSup`.
-/

@[expose] public section

namespace CausalInference

namespace BiasAnalysis

namespace IndirectComparisonBias

open Set BiasFormulas ExternalAdjustment Filter Topology

/-- The supremum of the common target bound over the target prevalence `q ∈ [0, 1]`. -/
noncomputable def commonTargetSup (LA K₁ LB K₂ : ℝ) : ℝ :=
  sSup (commonTargetBound LA K₁ LB K₂ '' Icc 0 1)

/-! ### Values of the factors -/

theorem sourceFactor_zero (L K : ℝ) : sourceFactor L K 0 = 1 := by
  simp [sourceFactor]

theorem sourceFactor_one {L K : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K) : sourceFactor L K 1 = 1 := by
  rw [sourceFactor, mul_one, min_eq_left hK, one_mul]
  exact div_self (by linarith)

/-- The source factor at `x = 1 / K` is the bounding factor. -/
theorem sourceFactor_inv_self {L K : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K) :
    sourceFactor L K K⁻¹ = boundingFactor L K := by
  have hK0 : K ≠ 0 := by positivity
  rw [sourceFactor, mul_inv_cancel₀ hK0, min_self, boundingFactor]
  have h1 : 1 + K⁻¹ * (L - 1) ≠ 0 := by
    have : 0 ≤ K⁻¹ * (L - 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  have h2 : L + K - 1 ≠ 0 := by linarith
  field_simp
  ring

theorem targetFactor_zero (L : ℝ) {K : ℝ} (hK : 0 < K) : targetFactor L K 0 = 1 := by
  simp [targetFactor, hK.ne']

theorem targetFactor_one (L K : ℝ) : targetFactor L K 1 = boundingFactor L K := by
  rw [targetFactor, boundingFactor]
  congr 1 <;> ring

/-- The target factor is nondecreasing in the prevalence for `L, K ≥ 1`. -/
theorem targetFactor_le_targetFactor_of_le {L K x y : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hx : 0 ≤ x) (hxy : x ≤ y) : targetFactor L K x ≤ targetFactor L K y := by
  have hy : 0 ≤ y := hx.trans hxy
  have h1 : 0 ≤ x * (L - 1) := mul_nonneg hx (by linarith)
  have h2 : 0 ≤ y * (L - 1) := mul_nonneg hy (by linarith)
  rw [targetFactor, targetFactor, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ L - 1)
    (by linarith : (0 : ℝ) ≤ y - x)) (by linarith : (0 : ℝ) ≤ K - 1), (by linarith : (0 : ℝ) ≤ K)]

/-- The target factor is at most the bounding factor for `x ∈ [0, 1]`. -/
theorem targetFactor_le_boundingFactor {L K x : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hx : 0 ≤ x)
    (hx1 : x ≤ 1) : targetFactor L K x ≤ boundingFactor L K :=
  (targetFactor_le_targetFactor_of_le hL hK hx hx1).trans_eq (targetFactor_one L K)

/-- The source factor is `1` when `L = 1` or `K = 1`, for `x ∈ [0, 1]`. -/
theorem sourceFactor_eq_one {L K x : ℝ} (h : L = 1 ∨ K = 1) (hL : 1 ≤ L) (hx : 0 ≤ x)
    (hx1 : x ≤ 1) : sourceFactor L K x = 1 := by
  have hd : 1 + x * (L - 1) ≠ 0 := by nlinarith
  rcases h with h | h
  · subst h; simp [sourceFactor]
  · subst h
    rw [sourceFactor, one_mul, min_eq_right hx1]
    exact div_self hd

/-- The target factor is `1` when `L = 1` or `K = 1`, for `K > 0` and `x ≥ 0`. -/
theorem targetFactor_eq_one {L K x : ℝ} (h : L = 1 ∨ K = 1) (hL : 1 ≤ L) (hK : 0 < K)
    (hx : 0 ≤ x) : targetFactor L K x = 1 := by
  rcases h with h | h
  · subst h; simp [targetFactor, hK.ne']
  · subst h
    rw [targetFactor, one_mul]
    exact div_self (by nlinarith)

/-- The bounding factor is `1` when `L = 1` or `K = 1`. -/
theorem boundingFactor_eq_one {L K : ℝ} (h : L = 1 ∨ K = 1) (hL : 1 ≤ L) (hK : 1 ≤ K) :
    boundingFactor L K = 1 := by
  rcases h with h | h <;> subst h <;> simp only [boundingFactor] <;>
    [exact (by rw [one_mul, add_sub_cancel_left]; exact div_self (by linarith));
     exact (by rw [mul_one, add_sub_cancel_right]; exact div_self (by linarith))]

/-- The bounding factor exceeds `1` when `L, K > 1`. -/
theorem one_lt_boundingFactor {L K : ℝ} (hL : 1 < L) (hK : 1 < K) : 1 < boundingFactor L K := by
  rw [boundingFactor, one_lt_div (by linarith)]
  nlinarith [mul_pos (by linarith : (0 : ℝ) < L - 1) (by linarith : (0 : ℝ) < K - 1)]

/-! ### Monotonicity in the parameters -/

/-- **The source factor is nondecreasing in `L` and `K`** for `x ∈ [0, 1]`. -/
theorem sourceFactor_le_sourceFactor {L L' K K' x : ℝ} (hL : 1 ≤ L) (hLL : L ≤ L')
    (hK : 1 ≤ K) (hKK : K ≤ K') (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    sourceFactor L K x ≤ sourceFactor L' K' x := by
  have hmK : min 1 (K * x) ≤ min 1 (K' * x) :=
    min_le_min le_rfl (mul_le_mul_of_nonneg_right hKK hx)
  have hmx : x ≤ min 1 (K * x) := le_min hx1 (by nlinarith)
  have h1 : sourceFactor L K x ≤ sourceFactor L' K x := by
    rw [sourceFactor, sourceFactor, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ min 1 (K * x) - x)
      (by linarith : (0 : ℝ) ≤ L' - L)]
  refine h1.trans ?_
  rw [sourceFactor, sourceFactor]
  exact div_le_div_of_nonneg_right (by nlinarith) (by nlinarith)

/-- **The target factor is nondecreasing in `L` and `K`** for `x ≥ 0`. -/
theorem targetFactor_le_targetFactor {L L' K K' x : ℝ} (hL : 1 ≤ L) (hLL : L ≤ L')
    (hK : 1 ≤ K) (hKK : K ≤ K') (hx : 0 ≤ x) :
    targetFactor L K x ≤ targetFactor L' K' x := by
  have h1 : targetFactor L K x ≤ targetFactor L' K x := by
    rw [targetFactor, targetFactor, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith [mul_nonneg (mul_nonneg hx (by linarith : (0 : ℝ) ≤ L' - L))
      (by linarith : (0 : ℝ) ≤ K - 1), (by linarith : (0 : ℝ) ≤ K)]
  refine h1.trans ?_
  rw [targetFactor, targetFactor, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  have hb : 0 ≤ x * (L' - 1) := mul_nonneg hx (by linarith)
  nlinarith [mul_nonneg (mul_nonneg hb (by linarith : (0 : ℝ) ≤ K' - K))
    (by nlinarith : (0 : ℝ) ≤ 1 + x * (L' - 1))]

/-! ### Structure in the prevalence -/

/-- The common target bound is symmetric under `q ↦ 1 - q`. -/
theorem commonTargetBound_one_sub (LA K₁ LB K₂ q : ℝ) :
    commonTargetBound LA K₁ LB K₂ (1 - q) = commonTargetBound LA K₁ LB K₂ q := by
  rw [commonTargetBound, commonTargetBound, sub_sub_cancel, max_comm (sourceFactor LA K₁ _),
    max_comm (targetFactor LB K₂ _)]

/-- At `q = 0` the common target bound is `boundingFactor L_B K₂`. -/
theorem commonTargetBound_zero {LA K₁ LB K₂ : ℝ} (hLA : 1 ≤ LA) (hK₁ : 1 ≤ K₁) (hLB : 1 ≤ LB)
    (hK₂ : 1 ≤ K₂) : commonTargetBound LA K₁ LB K₂ 0 = boundingFactor LB K₂ := by
  rw [commonTargetBound, sub_zero, sourceFactor_zero, sourceFactor_one hLA hK₁, max_self,
    one_mul, targetFactor_zero LB (by linarith), targetFactor_one,
    max_eq_right (one_le_boundingFactor hLB hK₂)]

/-- At `q = 1` the common target bound is `boundingFactor L_B K₂`. -/
theorem commonTargetBound_one {LA K₁ LB K₂ : ℝ} (hLA : 1 ≤ LA) (hK₁ : 1 ≤ K₁) (hLB : 1 ≤ LB)
    (hK₂ : 1 ≤ K₂) : commonTargetBound LA K₁ LB K₂ 1 = boundingFactor LB K₂ := by
  rw [← commonTargetBound_one_sub, sub_self, commonTargetBound_zero hLA hK₁ hLB hK₂]

theorem continuousOn_sourceFactor {L : ℝ} (hL : 1 ≤ L) (K : ℝ) :
    ContinuousOn (sourceFactor L K) (Ici 0) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => by
    have : 0 ≤ x * (L - 1) := mul_nonneg hx (by linarith)
    linarith

theorem continuousOn_targetFactor {L K : ℝ} (hL : 1 ≤ L) (hK : 0 < K) :
    ContinuousOn (targetFactor L K) (Ici 0) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => by
    have : 0 ≤ x * (L - 1) := mul_nonneg hx (by linarith)
    linarith

/-- The common target bound is continuous on `[0, 1]`. -/
theorem continuousOn_commonTargetBound {LA K₁ LB K₂ : ℝ} (hLA : 1 ≤ LA) (hLB : 1 ≤ LB)
    (hK₂ : 1 ≤ K₂) : ContinuousOn (commonTargetBound LA K₁ LB K₂) (Icc 0 1) := by
  have hm : MapsTo (fun q : ℝ => 1 - q) (Icc 0 1) (Ici 0) := fun q hq => by
    simp only [mem_Ici]; linarith [hq.2]
  have hs := continuousOn_sourceFactor hLA K₁
  have ht := continuousOn_targetFactor hLB (by linarith : (0 : ℝ) < K₂)
  have hc : ContinuousOn (fun q : ℝ => 1 - q) (Icc 0 1) := by fun_prop
  have h1 : ContinuousOn (sourceFactor LA K₁) (Icc 0 1) := hs.mono Icc_subset_Ici_self
  have h2 : ContinuousOn (fun q => sourceFactor LA K₁ (1 - q)) (Icc 0 1) := hs.comp hc hm
  have h3 : ContinuousOn (targetFactor LB K₂) (Icc 0 1) := ht.mono Icc_subset_Ici_self
  have h4 : ContinuousOn (fun q => targetFactor LB K₂ (1 - q)) (Icc 0 1) := ht.comp hc hm
  exact ContinuousOn.mul (continuous_max.comp_continuousOn (h1.prodMk h2))
    (continuous_max.comp_continuousOn (h3.prodMk h4))

/-- **The supremum is a maximum**: there is `q* ∈ [0, 1]` maximizing the common target bound on
`[0, 1]`, and `commonTargetSup` is its value. -/
theorem exists_commonTargetSup_eq {LA K₁ LB K₂ : ℝ} (hLA : 1 ≤ LA) (hLB : 1 ≤ LB)
    (hK₂ : 1 ≤ K₂) : ∃ q ∈ Icc (0 : ℝ) 1, IsMaxOn (commonTargetBound LA K₁ LB K₂) (Icc 0 1) q ∧
      commonTargetSup LA K₁ LB K₂ = commonTargetBound LA K₁ LB K₂ q := by
  obtain ⟨q, hq, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (continuousOn_commonTargetBound (K₁ := K₁) hLA hLB hK₂)
  refine ⟨q, hq, hmax, ?_⟩
  refine IsGreatest.csSup_eq ⟨mem_image_of_mem _ hq, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact hmax hr

theorem bddAbove_commonTargetBound {LA K₁ LB K₂ : ℝ} (hLA : 1 ≤ LA) (hLB : 1 ≤ LB)
    (hK₂ : 1 ≤ K₂) : BddAbove (commonTargetBound LA K₁ LB K₂ '' Icc 0 1) := by
  obtain ⟨q, -, hmax, -⟩ := exists_commonTargetSup_eq (K₁ := K₁) hLA hLB hK₂
  exact ⟨_, by rintro _ ⟨r, hr, rfl⟩; exact hmax hr⟩

theorem commonTargetBound_le_commonTargetSup {LA K₁ LB K₂ q : ℝ} (hLA : 1 ≤ LA) (hLB : 1 ≤ LB)
    (hK₂ : 1 ≤ K₂) (hq : q ∈ Icc (0 : ℝ) 1) :
    commonTargetBound LA K₁ LB K₂ q ≤ commonTargetSup LA K₁ LB K₂ :=
  le_csSup (bddAbove_commonTargetBound hLA hLB hK₂) (mem_image_of_mem _ hq)

/-- **The supremum over `(0, 1)` equals the supremum over `[0, 1]`.** -/
theorem sSup_image_Ioo_commonTargetBound {LA K₁ LB K₂ : ℝ} (hLA : 1 ≤ LA) (hLB : 1 ≤ LB)
    (hK₂ : 1 ≤ K₂) :
    sSup (commonTargetBound LA K₁ LB K₂ '' Ioo 0 1) = commonTargetSup LA K₁ LB K₂ := by
  have hbdd := bddAbove_commonTargetBound (K₁ := K₁) hLA hLB hK₂
  have hne : (commonTargetBound LA K₁ LB K₂ '' Ioo 0 1).Nonempty :=
    (nonempty_Ioo.2 zero_lt_one).image _
  have hbdd' := hbdd.mono (image_mono Ioo_subset_Icc_self)
  refine le_antisymm (csSup_le_csSup hbdd hne (image_mono Ioo_subset_Icc_self)) ?_
  refine csSup_le ((nonempty_Icc.2 zero_le_one).image _) fun y hy => ?_
  have hcl : commonTargetBound LA K₁ LB K₂ '' Icc 0 1 ⊆
      closure (commonTargetBound LA K₁ LB K₂ '' Ioo 0 1) := by
    have hc := continuousOn_commonTargetBound (K₁ := K₁) hLA hLB hK₂
    rw [← closure_Ioo zero_ne_one] at hc
    have h := hc.image_closure
    rwa [closure_Ioo zero_ne_one] at h
  exact (isClosed_Iic.closure_subset_iff.2 fun z hz => le_csSup hbdd' hz) (hcl hy)

/-! ### Monotonicity of the bound and its supremum -/

/-- **The common target bound is nondecreasing in each parameter** at every `q ∈ [0, 1]`. -/
theorem commonTargetBound_mono {LA LA' K₁ K₁' LB LB' K₂ K₂' q : ℝ} (hLA : 1 ≤ LA)
    (hLA' : LA ≤ LA') (hK₁ : 1 ≤ K₁) (hK₁' : K₁ ≤ K₁') (hLB : 1 ≤ LB) (hLB' : LB ≤ LB')
    (hK₂ : 1 ≤ K₂) (hK₂' : K₂ ≤ K₂') (hq : q ∈ Icc (0 : ℝ) 1) :
    commonTargetBound LA K₁ LB K₂ q ≤ commonTargetBound LA' K₁' LB' K₂' q := by
  have h0 : 0 ≤ q := hq.1
  have h1 : 0 ≤ 1 - q := by linarith [hq.2]
  rw [commonTargetBound, commonTargetBound]
  refine mul_le_mul (max_le_max (sourceFactor_le_sourceFactor hLA hLA' hK₁ hK₁' h0 hq.2)
    (sourceFactor_le_sourceFactor hLA hLA' hK₁ hK₁' h1 (by linarith)))
    (max_le_max (targetFactor_le_targetFactor hLB hLB' hK₂ hK₂' h0)
      (targetFactor_le_targetFactor hLB hLB' hK₂ hK₂' h1))
    (le_max_of_le_left (targetFactor_pos hLB (by linarith) h0).le)
    (le_max_of_le_left (sourceFactor_pos (hLA.trans hLA') (by linarith) h0).le)

/-- **The supremum is nondecreasing in each parameter.** -/
theorem commonTargetSup_mono {LA LA' K₁ K₁' LB LB' K₂ K₂' : ℝ} (hLA : 1 ≤ LA)
    (hLA' : LA ≤ LA') (hK₁ : 1 ≤ K₁) (hK₁' : K₁ ≤ K₁') (hLB : 1 ≤ LB) (hLB' : LB ≤ LB')
    (hK₂ : 1 ≤ K₂) (hK₂' : K₂ ≤ K₂') :
    commonTargetSup LA K₁ LB K₂ ≤ commonTargetSup LA' K₁' LB' K₂' := by
  obtain ⟨q, hq, -, he⟩ := exists_commonTargetSup_eq (K₁ := K₁) hLA hLB hK₂
  rw [he]
  exact (commonTargetBound_mono hLA hLA' hK₁ hK₁' hLB hLB' hK₂ hK₂' hq).trans
    (commonTargetBound_le_commonTargetSup (hLA.trans hLA') (hLB.trans hLB') (hK₂.trans hK₂') hq)

/-! ### Comparison with the product of bounding factors -/

theorem commonTargetBound_le_mul_boundingFactor {LA K₁ LB K₂ q : ℝ} (hLA : 1 ≤ LA)
    (hK₁ : 1 ≤ K₁) (hLB : 1 ≤ LB) (hK₂ : 1 ≤ K₂) (hq : q ∈ Icc (0 : ℝ) 1) :
    commonTargetBound LA K₁ LB K₂ q ≤ boundingFactor LA K₁ * boundingFactor LB K₂ := by
  have h1 : 0 ≤ 1 - q := by linarith [hq.2]
  rw [commonTargetBound]
  exact mul_le_mul (max_le (sourceFactor_le_boundingFactor hLA hK₁ hq.1)
      (sourceFactor_le_boundingFactor hLA hK₁ h1))
    (max_le (targetFactor_le_boundingFactor hLB hK₂ hq.1 hq.2)
      (targetFactor_le_boundingFactor hLB hK₂ h1 (by linarith [hq.1])))
    (le_max_of_le_left (targetFactor_pos hLB (by linarith) hq.1).le)
    (by linarith [one_le_boundingFactor hLA hK₁])

/-- **The supremum is at most the product of bounding factors.** -/
theorem commonTargetSup_le_mul_boundingFactor {LA K₁ LB K₂ : ℝ} (hLA : 1 ≤ LA) (hK₁ : 1 ≤ K₁)
    (hLB : 1 ≤ LB) (hK₂ : 1 ≤ K₂) :
    commonTargetSup LA K₁ LB K₂ ≤ boundingFactor LA K₁ * boundingFactor LB K₂ := by
  obtain ⟨q, hq, -, he⟩ := exists_commonTargetSup_eq (K₁ := K₁) hLA hLB hK₂
  rw [he]
  exact commonTargetBound_le_mul_boundingFactor hLA hK₁ hLB hK₂ hq

/-- **The supremum is strictly below the product** when `L_A, K₁, L_B, K₂ > 1`. -/
theorem commonTargetSup_lt_mul_boundingFactor {LA K₁ LB K₂ : ℝ} (hLA : 1 < LA) (hK₁ : 1 < K₁)
    (hLB : 1 < LB) (hK₂ : 1 < K₂) :
    commonTargetSup LA K₁ LB K₂ < boundingFactor LA K₁ * boundingFactor LB K₂ := by
  obtain ⟨q, hq, -, he⟩ := exists_commonTargetSup_eq (K₁ := K₁) hLA.le hLB.le hK₂.le
  rw [he]
  have hend : boundingFactor LB K₂ < boundingFactor LA K₁ * boundingFactor LB K₂ := by
    have := one_lt_boundingFactor hLA hK₁
    have := one_le_boundingFactor hLB.le hK₂.le
    nlinarith
  rcases eq_or_lt_of_le hq.1 with h0 | h0
  · rw [← h0, commonTargetBound_zero hLA.le hK₁.le hLB.le hK₂.le]; exact hend
  rcases eq_or_lt_of_le hq.2 with h1 | h1
  · rw [h1, commonTargetBound_one hLA.le hK₁.le hLB.le hK₂.le]; exact hend
  exact commonTargetBound_lt_mul_boundingFactor hLA.le hK₁.le hLB hK₂ h0 h1

/-- **Degenerate first arm**: if `L_A = 1` or `K₁ = 1`, the supremum is
`boundingFactor L_B K₂`, the value at `q = 0` and `q = 1`. -/
theorem commonTargetSup_of_source_eq_one {LA K₁ LB K₂ : ℝ} (h : LA = 1 ∨ K₁ = 1)
    (hLA : 1 ≤ LA) (hK₁ : 1 ≤ K₁) (hLB : 1 ≤ LB) (hK₂ : 1 ≤ K₂) :
    commonTargetSup LA K₁ LB K₂ = boundingFactor LB K₂ := by
  refine le_antisymm ?_ ((commonTargetBound_zero hLA hK₁ hLB hK₂).symm.trans_le
    (commonTargetBound_le_commonTargetSup hLA hLB hK₂ ⟨le_rfl, zero_le_one⟩))
  refine (commonTargetSup_le_mul_boundingFactor hLA hK₁ hLB hK₂).trans_eq ?_
  rw [boundingFactor_eq_one h hLA hK₁, one_mul]

/-- **No maximizer in `(0, 1)` for a degenerate first arm**: if `L_A = 1` or `K₁ = 1` and
`L_B, K₂ > 1`, the bound at every `q ∈ (0, 1)` is strictly below the supremum. -/
theorem commonTargetBound_lt_commonTargetSup {LA K₁ LB K₂ q : ℝ} (h : LA = 1 ∨ K₁ = 1)
    (hLA : 1 ≤ LA) (hK₁ : 1 ≤ K₁) (hLB : 1 < LB) (hK₂ : 1 < K₂) (hq : q ∈ Ioo (0 : ℝ) 1) :
    commonTargetBound LA K₁ LB K₂ q < commonTargetSup LA K₁ LB K₂ := by
  rw [commonTargetSup_of_source_eq_one h hLA hK₁ hLB.le hK₂.le, commonTargetBound,
    sourceFactor_eq_one h hLA hq.1.le hq.2.le,
    sourceFactor_eq_one h hLA (by linarith [hq.2]) (by linarith [hq.1]), max_self, one_mul]
  exact max_lt (targetFactor_lt_boundingFactor hLB hK₂ hq.1.le hq.2)
    (targetFactor_lt_boundingFactor hLB hK₂ (by linarith [hq.2]) (by linarith [hq.1]))

/-- **Degenerate second arm**: if `L_B = 1` or `K₂ = 1`, the supremum is
`boundingFactor L_A K₁`, attained at `q = 1 / K₁`. -/
theorem commonTargetSup_of_target_eq_one {LA K₁ LB K₂ : ℝ} (h : LB = 1 ∨ K₂ = 1)
    (hLA : 1 ≤ LA) (hK₁ : 1 ≤ K₁) (hLB : 1 ≤ LB) (hK₂ : 1 ≤ K₂) :
    commonTargetSup LA K₁ LB K₂ = boundingFactor LA K₁ ∧
      commonTargetBound LA K₁ LB K₂ K₁⁻¹ = boundingFactor LA K₁ := by
  have hK0 : (0 : ℝ) < K₁⁻¹ := by positivity
  have hK1 : K₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK₁
  have hval : commonTargetBound LA K₁ LB K₂ K₁⁻¹ = boundingFactor LA K₁ := by
    rw [commonTargetBound, targetFactor_eq_one h hLB (by linarith) hK0.le,
      targetFactor_eq_one h hLB (by linarith) (by linarith), max_self, mul_one,
      sourceFactor_inv_self hLA hK₁]
    exact max_eq_left (sourceFactor_le_boundingFactor hLA hK₁ (by linarith))
  refine ⟨le_antisymm ?_ (hval.symm.trans_le
    (commonTargetBound_le_commonTargetSup hLA hLB hK₂ ⟨hK0.le, hK1⟩)), hval⟩
  refine (commonTargetSup_le_mul_boundingFactor hLA hK₁ hLB hK₂).trans_eq ?_
  rw [boundingFactor_eq_one h hLB hK₂, mul_one]

/-- **The equality case of the product bound**: for `L_A, K₁, L_B, K₂ ≥ 1`,
`commonTargetSup = boundingFactor L_A K₁ * boundingFactor L_B K₂` if and only if one of the four
parameters equals `1`. -/
theorem commonTargetSup_eq_mul_boundingFactor_iff {LA K₁ LB K₂ : ℝ} (hLA : 1 ≤ LA)
    (hK₁ : 1 ≤ K₁) (hLB : 1 ≤ LB) (hK₂ : 1 ≤ K₂) :
    commonTargetSup LA K₁ LB K₂ = boundingFactor LA K₁ * boundingFactor LB K₂ ↔
      LA = 1 ∨ K₁ = 1 ∨ LB = 1 ∨ K₂ = 1 := by
  constructor
  · intro he
    by_contra hne
    push Not at hne
    exact (commonTargetSup_lt_mul_boundingFactor (lt_of_le_of_ne hLA hne.1.symm)
      (lt_of_le_of_ne hK₁ hne.2.1.symm) (lt_of_le_of_ne hLB hne.2.2.1.symm)
      (lt_of_le_of_ne hK₂ hne.2.2.2.symm)).ne he
  · rintro (h | h | h | h)
    · rw [commonTargetSup_of_source_eq_one (Or.inl h) hLA hK₁ hLB hK₂,
        boundingFactor_eq_one (Or.inl h) hLA hK₁, one_mul]
    · rw [commonTargetSup_of_source_eq_one (Or.inr h) hLA hK₁ hLB hK₂,
        boundingFactor_eq_one (Or.inr h) hLA hK₁, one_mul]
    · rw [(commonTargetSup_of_target_eq_one (Or.inl h) hLA hK₁ hLB hK₂).1,
        boundingFactor_eq_one (Or.inl h) hLB hK₂, mul_one]
    · rw [(commonTargetSup_of_target_eq_one (Or.inr h) hLA hK₁ hLB hK₂).1,
        boundingFactor_eq_one (Or.inr h) hLB hK₂, mul_one]

/-- **A lower bound on the supremum**: the values at `q = 0` and `q = 1 / K₁` give
`max (BF_B) (BF_A max (t_B(1/K₁)) (t_B(1 - 1/K₁))) ≤ commonTargetSup`. -/
theorem le_commonTargetSup {LA K₁ LB K₂ : ℝ} (hLA : 1 ≤ LA) (hK₁ : 1 ≤ K₁) (hLB : 1 ≤ LB)
    (hK₂ : 1 ≤ K₂) :
    max (boundingFactor LB K₂) (boundingFactor LA K₁ *
      max (targetFactor LB K₂ K₁⁻¹) (targetFactor LB K₂ (1 - K₁⁻¹))) ≤
      commonTargetSup LA K₁ LB K₂ := by
  have hK0 : (0 : ℝ) < K₁⁻¹ := by positivity
  have hK1 : K₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK₁
  refine max_le ((commonTargetBound_zero hLA hK₁ hLB hK₂).symm.trans_le
    (commonTargetBound_le_commonTargetSup hLA hLB hK₂ ⟨le_rfl, zero_le_one⟩)) ?_
  refine le_trans ?_ (commonTargetBound_le_commonTargetSup hLA hLB hK₂ ⟨hK0.le, hK1⟩)
  rw [commonTargetBound, sourceFactor_inv_self hLA hK₁]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (le_max_of_le_left (targetFactor_pos hLB (by linarith) hK0.le).le)

/-! ### Numeric instances -/

/-- On `q ∈ [1/2, 1]` the common target bound with all parameters `2` is at most `8/5`. -/
theorem commonTargetBound_two_le_of_half_le {q : ℝ} (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1) :
    commonTargetBound 2 2 2 2 q ≤ 8 / 5 := by
  have ht : max (targetFactor 2 2 q) (targetFactor 2 2 (1 - q)) = targetFactor 2 2 q :=
    max_eq_left (targetFactor_le_targetFactor_of_le (by norm_num) (by norm_num)
      (by linarith) (by linarith))
  rw [commonTargetBound, ht, max_mul_of_nonneg _ _
    (targetFactor_pos (by norm_num) (by norm_num) (by linarith)).le]
  refine max_le ?_ ?_
  · rw [sourceFactor, targetFactor, min_eq_left (by linarith : (1 : ℝ) ≤ 2 * q),
      div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith
  · rw [sourceFactor, targetFactor, min_eq_right (by linarith : 2 * (1 - q) ≤ (1 : ℝ)),
      div_mul_div_comm, div_le_iff₀ (by nlinarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * q - 1) (by linarith : (0 : ℝ) ≤ 3 * q - 1)]

/-- **All parameters `2`**: `commonTargetSup 2 2 2 2 = 8/5`, attained at `q = 1/2`, and the
product of bounding factors is `16/9 > 8/5`. -/
theorem commonTargetSup_two :
    commonTargetSup 2 2 2 2 = 8 / 5 ∧ commonTargetBound 2 2 2 2 (1 / 2) = 8 / 5 ∧
      boundingFactor 2 2 * boundingFactor 2 2 = 16 / 9 := by
  have hval : commonTargetBound 2 2 2 2 (1 / 2) = 8 / 5 := by
    norm_num [commonTargetBound, sourceFactor, targetFactor]
  refine ⟨IsGreatest.csSup_eq ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, hval⟩, ?_⟩, hval,
    by norm_num [boundingFactor]⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases le_total (1 / 2) q with h | h
  · exact commonTargetBound_two_le_of_half_le h hq.2
  · rw [← commonTargetBound_one_sub]
    exact commonTargetBound_two_le_of_half_le (by linarith) (by linarith [hq.1])

/-- **A degenerate first arm**: `commonTargetSup 1 4 3 2 = 3/2`, and no `q ∈ (0, 1)` attains
it. -/
theorem commonTargetSup_one_four_three_two :
    commonTargetSup 1 4 3 2 = 3 / 2 ∧
      ∀ q ∈ Ioo (0 : ℝ) 1, commonTargetBound 1 4 3 2 q < commonTargetSup 1 4 3 2 := by
  refine ⟨?_, fun q hq => commonTargetBound_lt_commonTargetSup (Or.inl rfl) le_rfl
    (by norm_num) (by norm_num) (by norm_num) hq⟩
  rw [commonTargetSup_of_source_eq_one (Or.inl rfl) le_rfl (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num [boundingFactor]

/-- **A degenerate second arm**: `commonTargetSup 3 2 1 5 = 3/2`, attained at `q = 1/2`. -/
theorem commonTargetSup_three_two_one_five :
    commonTargetSup 3 2 1 5 = 3 / 2 ∧ commonTargetBound 3 2 1 5 2⁻¹ = 3 / 2 := by
  obtain ⟨h1, h2⟩ := commonTargetSup_of_target_eq_one (LA := 3) (K₁ := 2) (LB := 1) (K₂ := 5)
    (Or.inl rfl) (by norm_num) (by norm_num) le_rfl (by norm_num)
  have hb : boundingFactor 3 2 = 3 / 2 := by norm_num [boundingFactor]
  exact ⟨h1.trans hb, h2.trans hb⟩

end IndirectComparisonBias

end BiasAnalysis

end CausalInference
