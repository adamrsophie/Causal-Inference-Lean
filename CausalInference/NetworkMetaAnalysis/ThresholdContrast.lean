/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ThresholdInfluence
public import CausalInference.MetaAnalysis.CommonEffect

/-!
# Thresholds at the level of studies and of contrasts

In the two-stage form of a network meta-analysis (Caldwell et al. 2016) the studies `i` of each
comparison `e = c i` are first pooled by inverse variance into a contrast estimate
`ȳ_e = (∑_{c i = e} z_i / v_i) / W_e`, `W_e = ∑_{c i = e} 1 / v_i` (`studyPooledContrast`), and the
network estimate is the generalized least squares estimate from the contrast estimates. Moving
study `m` by `β` moves `ȳ_{c m}` by `β ω_m`, with `ω_m = (1 / v_m) / W_{c m}` the share of study
`m` in its contrast (`studyShare`), so the influence passes through the second stage and the
study threshold is the contrast threshold divided by `ω_m`.

## Main definitions

* `contrastWeight c v e`, `studyPooledContrast c v z e`, `studyShare c v m`.
* `twoArmBiasEstimate R W y w β`: the inverse variance pooled estimate of a two treatment network
  when one study (estimate `y`, weight `w`) is adjusted for a bias `β` and the rest of the
  evidence has weight `W` and weighted sum `R`.
* `groupDesign p`: the design of a meta-regression on one binary study level covariate `p`.

## Main results

* `studyPooledContrast_add_smul_single`, `glsEstimate_studyPooledContrast_add_smul_single`:
  the influence of a study passes through the second stage.
* `isBest_studyPooledContrast_iff`, `studyInvariantSet_eq`: the invariant set of study `m` is
  that of its contrast scaled by `1 / ω_m`; `decisionThreshold_smul_influence`: each study
  threshold is the contrast threshold divided by `ω_m`.
* `studyShare_eq_one_iff`, `studyInvariantSet_eq_of_single`: a contrast with one study has the
  same thresholds as the study; `studyShare_lt_one`: with several studies `ω_m < 1`, so every
  study threshold is larger in magnitude than the contrast threshold, by the factor
  `W_{c m} v_m`.
* `glsEstimate_studyDesign`: with known variances the one-stage estimate from the studies is the
  two-stage estimate from the pooled contrasts.
* `ivwEstimate_add_smul_single`, `twoTreatment_threshold`: in a network of two treatments the
  threshold of study `m` is `-d̂ / ω_m`, the pooled estimate divided by the normalized weight of
  the study, with a minus sign.
* `twoArmBiasEstimate_pos_iff`, `biasThreshold_lt_iff`: with uncertain bias the weight of the
  adjusted study drops, and the bias threshold `y + R / w` grows exactly when the rest of the
  evidence supports the recommendation (`R > 0`); allowing for bias uncertainty is not
  conservative in general.
* `glsEstimate_groupDesign`: the meta-regression on a binary covariate gives the difference of
  the two inverse variance pooled estimates, the adjusted indirect comparison
  (Glenny et al. 2005).
* `ivPooledVariance_indirect_eq`, `ivPooledVariance_indirect_eq_iff`: with equal study variances
  an indirect comparison from `k` studies on each side has four times the variance of a direct
  comparison from the same `2 k` studies, and matches a direct comparison from `k'` studies
  exactly when `k = 2 k'`.

## References

* D. M. Caldwell, A. E. Ades, S. Dias, S. Watkins, T. Li, K. Taske, R. Naidoo and N. J. Welton,
  *A threshold analysis assessed the credibility of conclusions from network meta-analysis*,
  Journal of Clinical Epidemiology 80 (2016).
* A. M. Glenny, D. G. Altman, F. Song, C. Sakarovitch, J. J. Deeks, R. D'Amico, M. Bradburn and
  A. J. Eastwood, *Indirect comparisons of competing interventions*, Health Technology Assessment
  9 (2005).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MetaAnalysis

open scoped Pointwise

/-! ### Pooling the studies of each contrast -/

section TwoStage

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E]

/-- The **total inverse variance weight** `W_e = ∑_{c i = e} 1 / v_i` of the studies of
comparison `e`. -/
noncomputable def contrastWeight (c : S → E) (v : S → ℝ) (e : E) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => c i = e), 1 / v i

/-- The **pooled contrast estimate** `(∑_{c i = e} z_i / v_i) / W_e`. -/
noncomputable def studyPooledContrast (c : S → E) (v z : S → ℝ) (e : E) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i => c i = e), z i / v i) / contrastWeight c v e

/-- The **share of study `m`** in its comparison: `ω_m = (1 / v_m) / W_{c m}`. -/
noncomputable def studyShare (c : S → E) (v : S → ℝ) (m : S) : ℝ :=
  (1 / v m) / contrastWeight c v (c m)

omit [Fintype E] [DecidableEq S] in
theorem contrastWeight_pos {c : S → E} {v : S → ℝ} (hv : ∀ i, 0 < v i) (m : S) :
    0 < contrastWeight c v (c m) :=
  Finset.sum_pos (fun i _ => one_div_pos.2 (hv i)) ⟨m, by simp⟩

omit [Fintype E] [DecidableEq S] in
theorem studyShare_pos {c : S → E} {v : S → ℝ} (hv : ∀ i, 0 < v i) (m : S) :
    0 < studyShare c v m :=
  div_pos (one_div_pos.2 (hv m)) (contrastWeight_pos hv m)

omit [Fintype E] in
/-- **A study moves its pooled contrast by its share.** -/
theorem studyPooledContrast_add_smul_single (c : S → E) (v z : S → ℝ) (m : S) (β : ℝ) :
    studyPooledContrast c v (z + β • Pi.single m 1) =
      studyPooledContrast c v z + (β * studyShare c v m) • Pi.single (c m) 1 := by
  funext e
  simp only [studyPooledContrast, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div,
    Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_div, zero_div]
  rw [Finset.sum_ite_eq']
  by_cases he : c m = e
  · subst he
    simp [studyShare, div_eq_mul_inv, mul_assoc]
  · have : ¬ e = c m := fun h => he h.symm
    simp [he, this]

/-- **The influence passes through the second stage.** Moving study `m` by `β` moves the
estimate from the pooled contrasts by `β ω_m` times the influence of the contrast `c m`. -/
theorem glsEstimate_studyPooledContrast_add_smul_single {p : Type*} [Fintype p] [DecidableEq p]
    (X : Matrix E p ℝ) (V : Matrix E E ℝ) (c : S → E) (v z : S → ℝ) (m : S) (β : ℝ) :
    glsEstimate X V (studyPooledContrast c v (z + β • Pi.single m 1)) =
      glsEstimate X V (studyPooledContrast c v z) +
        (β * studyShare c v m) • glsInfluence X V (c m) := by
  rw [studyPooledContrast_add_smul_single, glsEstimate_add_smul_single]

/-- **The study invariant set.** After moving study `m` by `β`, `k` stays strictly best exactly
when `β ω_m` is in the invariant set of the contrast `c m`. -/
theorem isBest_studyPooledContrast_iff {p : Type*} [Fintype p] [DecidableEq p] (X : Matrix E p ℝ)
    (V : Matrix E E ℝ) (c : S → E) (v z : S → ℝ) (m : S) (k : p) (β : ℝ) :
    IsBest (glsEstimate X V (studyPooledContrast c v (z + β • Pi.single m 1))) k ↔
      β * studyShare c v m ∈
        decisionInvariantSet (glsEstimate X V (studyPooledContrast c v z))
          (glsInfluence X V (c m)) k :=
  by rw [studyPooledContrast_add_smul_single, isBest_glsEstimate_iff]

/-- **Study and contrast invariant sets.** For positive variances the invariant set of study `m`
is the invariant set of its contrast scaled by `1 / ω_m`. -/
theorem studyInvariantSet_eq {p : Type*} [Fintype p] [DecidableEq p] (X : Matrix E p ℝ)
    (V : Matrix E E ℝ) {c : S → E} {v : S → ℝ} (hv : ∀ i, 0 < v i) (z : S → ℝ) (m : S) (k : p) :
    {β : ℝ | IsBest (glsEstimate X V (studyPooledContrast c v (z + β • Pi.single m 1))) k} =
      (studyShare c v m)⁻¹ •
        decisionInvariantSet (glsEstimate X V (studyPooledContrast c v z))
          (glsInfluence X V (c m)) k
    := by
  ext β
  rw [Set.mem_inv_smul_set_iff₀ (studyShare_pos hv m).ne', Set.mem_ofPred_eq,
    isBest_studyPooledContrast_iff, smul_eq_mul, mul_comm]

omit [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E] in
/-- **Each study threshold is the contrast threshold divided by the share.** -/
theorem decisionThreshold_smul_influence {ι : Type*} (d h : ι → ℝ) (k a : ι) (ω : ℝ) :
    decisionThreshold d (ω • h) k a = decisionThreshold d h k a / ω := by
  simp only [decisionThreshold, Pi.smul_apply, smul_eq_mul, ← mul_sub]
  rw [div_div, mul_comm ω]

omit [Fintype E] [DecidableEq S] in
/-- **One study in its comparison.** For positive variances, `ω_m = 1` exactly when `m` is the
only study of its comparison. -/
theorem studyShare_eq_one_iff {c : S → E} {v : S → ℝ} (hv : ∀ i, 0 < v i) (m : S) :
    studyShare c v m = 1 ↔ ∀ j, c j = c m → j = m := by
  classical
  have hW := contrastWeight_pos (c := c) hv m
  rw [studyShare, div_eq_one_iff_eq hW.ne', contrastWeight,
    ← Finset.add_sum_erase _ _ (by simp : m ∈ Finset.univ.filter fun i => c i = c m)]
  constructor
  · intro h j hj
    by_contra hjm
    have hpos : 0 < ∑ i ∈ (Finset.univ.filter fun i => c i = c m).erase m, 1 / v i :=
      Finset.sum_pos (fun i _ => one_div_pos.2 (hv i)) ⟨j, by simp [hj, hjm]⟩
    linarith
  · intro h
    rw [Finset.sum_eq_zero fun i hi => ?_, add_zero]
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact absurd (h i hi.2) hi.1

omit [Fintype E] [DecidableEq S] in
/-- **Several studies in a comparison**: if another study shares the comparison of `m`, then
`ω_m < 1`, so each threshold of `m` is the contrast threshold multiplied by `1 / ω_m > 1`. -/
theorem studyShare_lt_one {c : S → E} {v : S → ℝ} (hv : ∀ i, 0 < v i) {m j : S} (hjm : j ≠ m)
    (hj : c j = c m) : studyShare c v m < 1 := by
  classical
  have hW := contrastWeight_pos (c := c) hv m
  rw [studyShare, div_lt_one hW, contrastWeight,
    ← Finset.add_sum_erase _ _ (by simp : m ∈ Finset.univ.filter fun i => c i = c m)]
  have hpos : 0 < ∑ i ∈ (Finset.univ.filter fun i => c i = c m).erase m, 1 / v i :=
    Finset.sum_pos (fun i _ => one_div_pos.2 (hv i)) ⟨j, by simp [hj, hjm]⟩
  linarith

/-- **A comparison with one study**: the study and contrast invariant sets coincide. -/
theorem studyInvariantSet_eq_of_single {p : Type*} [Fintype p] [DecidableEq p]
    (X : Matrix E p ℝ) (V : Matrix E E ℝ) {c : S → E} {v : S → ℝ} (hv : ∀ i, 0 < v i)
    (z : S → ℝ) {m : S} (hm : ∀ j, c j = c m → j = m) (k : p) :
    {β : ℝ | IsBest (glsEstimate X V (studyPooledContrast c v (z + β • Pi.single m 1))) k} =
      decisionInvariantSet (glsEstimate X V (studyPooledContrast c v z))
          (glsInfluence X V (c m)) k :=
  by rw [studyInvariantSet_eq X V hv, (studyShare_eq_one_iff hv m).2 hm, inv_one, one_smul]

omit [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E] in
theorem glsEstimate_eq_inv_mulVec {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    [DecidableEq p] (X : Matrix n p ℝ) (V : Matrix n n ℝ) (y : n → ℝ) :
    glsEstimate X V y = (Xᵀ * V⁻¹ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (V⁻¹ *ᵥ y)) := by
  simp [glsEstimate, glsMatrix, mulVec_mulVec, Matrix.mul_assoc]

/-- **One stage equals two stages.** With known positive study variances and every comparison
observed (`c` surjective), the generalized least squares estimate from the studies, each with
the design row of its comparison, equals the estimate from the pooled contrasts with variances
`1 / W_e`. -/
theorem glsEstimate_studyDesign {p : Type*} [Fintype p] [DecidableEq p] (X : Matrix E p ℝ)
    {c : S → E} (hc : Function.Surjective c) {v : S → ℝ} (hv : ∀ i, 0 < v i) (z : S → ℝ) :
    glsEstimate (Matrix.of fun i j => X (c i) j) (diagonal v) z =
      glsEstimate X (diagonal fun e => 1 / contrastWeight c v e) (studyPooledContrast c v z) := by
  have hW : ∀ e, 0 < contrastWeight c v e := fun e => by
    obtain ⟨m, rfl⟩ := hc e; exact contrastWeight_pos hv m
  have hinv1 := inv_diagonal_eq (fun i => (hv i).ne')
  have hinv2 := inv_diagonal_eq (n := E) (v := fun e => 1 / contrastWeight c v e)
    (fun e => (one_div_pos.2 (hW e)).ne')
  have hgram : (Matrix.of fun i j => X (c i) j)ᵀ * (diagonal v)⁻¹ *
      (Matrix.of fun i j => X (c i) j) =
      Xᵀ * (diagonal fun e => 1 / contrastWeight c v e)⁻¹ * X := by
    rw [hinv1, hinv2]
    ext j j'
    simp only [Matrix.mul_apply, transpose_apply, Matrix.of_apply, one_div, inv_inv,
      diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_fiberwise Finset.univ c]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [contrastWeight, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
    simp only [one_div]
  have hrhs : (Matrix.of fun i j => X (c i) j)ᵀ *ᵥ ((diagonal v)⁻¹ *ᵥ z) =
      Xᵀ *ᵥ ((diagonal fun e => 1 / contrastWeight c v e)⁻¹ *ᵥ studyPooledContrast c v z) := by
    rw [hinv1, hinv2]
    funext j
    simp only [mulVec, dotProduct, transpose_apply, Matrix.of_apply, diagonal_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, one_div, inv_inv]
    rw [← Finset.sum_fiberwise Finset.univ c]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [studyPooledContrast, mul_div_cancel₀ _ (hW e).ne', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
    ring
  rw [glsEstimate_eq_inv_mulVec, glsEstimate_eq_inv_mulVec, hgram, hrhs]

end TwoStage

/-! ### Two treatments -/

section TwoTreatments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A study moves the pooled estimate by its normalized weight** `w_m / ∑ w`. -/
theorem ivwEstimate_add_smul_single (v z : ι → ℝ) (m : ι) (β : ℝ) :
    ivwEstimate v (z + β • Pi.single m 1) =
      ivwEstimate v z + β * (ivWeight v m / ∑ j, ivWeight v j) := by
  rw [ivwEstimate_eq_sum, ivwEstimate_eq_sum]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_add,
    Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  ring

/-- **The threshold in a network of two treatments.** With levels `0` for the reference and `d̂`
(the pooled estimate) for the other treatment, the pooled estimate after moving study `m` by `β`
is positive exactly when `β > -d̂ / ω_m`, with
`ω_m = w_m / ∑ w` the normalized weight of the study; and `-d̂ / ω_m` is the threshold
`decisionThreshold` of the reference against the recommended treatment. -/
theorem twoTreatment_threshold {v : ι → ℝ} (hv : ∀ i, 0 < v i) (z : ι → ℝ) (m : ι) (β : ℝ) :
    (0 < ivwEstimate v (z + β • Pi.single m 1) ↔
        -ivwEstimate v z / (ivWeight v m / ∑ j, ivWeight v j) < β) ∧
      decisionThreshold ![0, ivwEstimate v z] ![0, ivWeight v m / ∑ j, ivWeight v j] 1 0 =
        -ivwEstimate v z / (ivWeight v m / ∑ j, ivWeight v j) := by
  have hω : 0 < ivWeight v m / ∑ j, ivWeight v j :=
    div_pos (ivWeight_pos hv m) (Finset.sum_pos (fun i _ => ivWeight_pos hv i) ⟨m, by simp⟩)
  refine ⟨?_, by simp [decisionThreshold]⟩
  rw [ivwEstimate_add_smul_single, div_lt_iff₀ hω]
  constructor <;> intro h <;> linarith

end TwoTreatments

/-! ### Uncertain bias in a network of two treatments -/

/-- The pooled estimate of a two treatment network when one study, with estimate `y` and weight
`w`, is adjusted for a bias `β` (to `y - β`), and the rest of the evidence has weight `W` and
weighted sum `R` (so the rest pools to `R / W`). -/
noncomputable def twoArmBiasEstimate (R W y w β : ℝ) : ℝ := (R + w * (y - β)) / (W + w)

/-- **The bias threshold.** For positive weights, the adjusted estimate stays positive (the
recommendation is unchanged) exactly when `β < y + R / w`. -/
theorem twoArmBiasEstimate_pos_iff {R W y w β : ℝ} (hW : 0 < W) (hw : 0 < w) :
    0 < twoArmBiasEstimate R W y w β ↔ β < y + R / w := by
  rw [twoArmBiasEstimate, div_pos_iff_of_pos_right (by linarith : 0 < W + w)]
  have e : y + R / w - β = (R + w * (y - β)) / w := by field_simp; ring
  constructor
  · intro h
    have := div_pos h hw
    rw [← e] at this
    linarith
  · intro h
    have : 0 < (R + w * (y - β)) / w := by rw [← e]; linarith
    exact (div_pos_iff_of_pos_right hw).1 this

/-- **Allowing for bias uncertainty is not conservative in general.** Inflating the variance of
the adjusted study (its weight drops from `w` to `w' < w`) raises the threshold `y + R / w`
exactly when the rest of the evidence supports the recommendation, `R > 0`; it lowers it when
`R < 0`. -/
theorem biasThreshold_lt_iff {R y w w' : ℝ} (hw' : 0 < w') (hww : w' < w) :
    y + R / w < y + R / w' ↔ 0 < R := by
  have hw : 0 < w := hw'.trans hww
  rw [add_lt_add_iff_left, div_lt_div_iff₀ hw hw']
  constructor
  · intro h; by_contra hR; nlinarith [not_lt.1 hR]
  · intro h; nlinarith

/-! ### Meta-regression on a binary covariate -/

section Group

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → Prop) [DecidablePred q]

/-- The **design of a meta-regression** on one binary study level covariate: row `i` is
`(1, 1)` when `q i` (say, studies of `A` against `B`) and `(1, 0)` otherwise (studies of `A`
against `C`). -/
def groupDesign : Matrix ι (Fin 2) ℝ := Matrix.of fun i j => ![1, if q i then 1 else 0] j

variable {q}

omit [DecidableEq ι] in
theorem sum_subtype_ivw {p : ι → Prop} [DecidablePred p] [Nonempty {i // p i}] {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (y : ι → ℝ) :
    ∑ i, (if p i then (v i)⁻¹ * ivwEstimate (fun i : {i // p i} => v i) (fun i => y i) else 0) =
      ∑ i, (if p i then (v i)⁻¹ * y i else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_mul]
  have hs : (∑ i : {i // p i}, ivWeight (fun i : {i // p i} => v i) i) *
      ivwEstimate (fun i : {i // p i} => v i) (fun i => y i) =
      ∑ i : {i // p i}, ivWeight (fun i : {i // p i} => v i) i * y i := by
    rw [ivwEstimate_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := sum_ivWeight_pos (v := fun i : {i // p i} => v i) fun i => hv i
    field_simp
  simp only [ivWeight, one_div] at hs
  rw [Finset.sum_subtype (p := p) _ (fun i => by simp) (fun i => (v i)⁻¹),
    Finset.sum_subtype (p := p) _ (fun i => by simp) (fun i => (v i)⁻¹ * y i)]
  exact hs

/-- **The meta-regression on a binary covariate is the adjusted indirect comparison**
(Glenny et al. 2005). With positive variances and studies in both groups, the generalized least
squares estimate of the meta-regression with design `groupDesign q` and covariance `diag(v)` is
`(μ̂₀, μ̂₁ - μ̂₀)`, with `μ̂₁`, `μ̂₀` the inverse variance pooled estimates of the studies with and
without `q`: the coefficient of the covariate is the difference of the two pooled estimates. -/
theorem glsEstimate_groupDesign [Nonempty {i // q i}] [Nonempty {i // ¬ q i}] {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (y : ι → ℝ) :
    glsEstimate (groupDesign q) (diagonal v) y =
      ![ivwEstimate (fun i : {i // ¬ q i} => v i) (fun i => y i),
        ivwEstimate (fun i : {i // q i} => v i) (fun i => y i) -
          ivwEstimate (fun i : {i // ¬ q i} => v i) (fun i => y i)] := by
  have e1 := sum_subtype_ivw (p := q) hv y
  have e0 := sum_subtype_ivw (p := fun i => ¬ q i) hv y
  set μ0 := ivwEstimate (fun i : {i // ¬ q i} => v i) (fun i => y i)
  set μ1 := ivwEstimate (fun i : {i // q i} => v i) (fun i => y i)
  have hV : (diagonal v).PosDef := posDef_diagonal_iff.2 hv
  have hinv := inv_diagonal_eq (fun i => (hv i).ne')
  have hX : Function.Injective (groupDesign q).mulVec := by
    intro β β' h
    obtain ⟨⟨i1, hi1⟩⟩ := ‹Nonempty {i // q i}›
    obtain ⟨⟨i0, hi0⟩⟩ := ‹Nonempty {i // ¬ q i}›
    have h1 := congrFun h i1
    have h0 := congrFun h i0
    simp [groupDesign, mulVec, dotProduct, Fin.sum_univ_two, hi1, hi0] at h1 h0
    funext j
    fin_cases j
    · simpa using h0
    · simp; linarith
  refine glsEstimate_eq_of_normal (isUnit_gram_inv hV hX) ?_
  have hfit : groupDesign q *ᵥ ![μ0, μ1 - μ0] = fun i => if q i then μ1 else μ0 := by
    funext i
    by_cases hi : q i <;> simp [groupDesign, mulVec, dotProduct, Fin.sum_univ_two, hi]
  rw [← mulVec_mulVec, ← mulVec_mulVec, hfit, hinv]
  funext j
  fin_cases j
  · simp only [mulVec, dotProduct, transpose_apply, groupDesign, Matrix.of_apply, diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fin.zero_eta,
      Matrix.cons_val_zero, one_mul]
    refine Eq.trans (b := (∑ i, if q i then (v i)⁻¹ * μ1 else 0) +
      ∑ i, (if ¬ q i then (v i)⁻¹ * μ0 else 0)) ?_ ?_
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by by_cases hi : q i <;> simp [hi]
    · rw [e1, e0, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by by_cases hi : q i <;> simp [hi]
  · simp only [mulVec, dotProduct, transpose_apply, groupDesign, Matrix.of_apply, diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fin.mk_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      (e1.trans (Finset.sum_congr rfl fun i _ => ?_))
    · by_cases hi : q i <;> simp [hi]
    · by_cases hi : q i <;> simp [hi]

end Group

/-! ### Precision of an indirect comparison -/

open BiasAnalysis.VarianceFormulas in
/-- **One direct study is worth four in an indirect comparison** (Glenny et al. 2005). With
equal study variances `σ² > 0`, an indirect comparison from `k` studies on each side, with
variance the sum of the two pooled variances, has four times the variance of the direct
comparison pooling the same `2 k` studies. -/
theorem ivPooledVariance_indirect_eq {σ2 : ℝ} (hσ : 0 < σ2) {k : ℕ} (hk : 0 < k) :
    ivPooledVariance (fun _ : Fin k => σ2) + ivPooledVariance (fun _ : Fin k => σ2) =
      4 * ivPooledVariance (fun _ : Fin (2 * k) => σ2) := by
  simp only [ivPooledVariance_eq, ivWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  push_cast
  field_simp
  ring

open BiasAnalysis.VarianceFormulas in
/-- **Equal precision needs twice the studies on each side.** With equal study variances, the
indirect comparison from `k` studies on each side has the variance of a direct comparison from
`k'` studies exactly when `k = 2 k'`: four times as many studies in all. -/
theorem ivPooledVariance_indirect_eq_iff {σ2 : ℝ} (hσ : 0 < σ2) {k k' : ℕ} (hk : 0 < k)
    (hk' : 0 < k') :
    ivPooledVariance (fun _ : Fin k => σ2) + ivPooledVariance (fun _ : Fin k => σ2) =
      ivPooledVariance (fun _ : Fin k' => σ2) ↔ k = 2 * k' := by
  simp only [ivPooledVariance_eq, ivWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h1 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h2 : (0 : ℝ) < k' := Nat.cast_pos.2 hk'
  rw [show 1 / (k * (1 / σ2)) + 1 / (k * (1 / σ2)) = 2 * σ2 / k by field_simp; ring,
    show 1 / (k' * (1 / σ2)) = σ2 / k' by field_simp, div_eq_div_iff h1.ne' h2.ne']
  constructor
  · intro h
    have : (k : ℝ) = 2 * k' := by
      have := mul_left_cancel₀ hσ.ne' (show σ2 * (2 * k') = σ2 * k by linarith)
      linarith
    exact_mod_cast this
  · intro h; subst h; push_cast; ring

end NetworkMetaAnalysis

end CausalInference
