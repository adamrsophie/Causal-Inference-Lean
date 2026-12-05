/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.VarianceComponentMultivariate
public import Mathlib.Analysis.Matrix.Normed

/-!
# Existence for the multivariate random effects likelihood

## Main results

* `isCompact_mvMlLogLik_superlevel`, `exists_isMaxOn_mvMlLogLik`.

## References

* E. Demidenko, *Mixed Models: Theory and Applications*, Wiley (2004), pp. 278 to 283.
-/

@[expose] public section

namespace CausalInference
namespace MetaAnalysis

open Matrix Set
open scoped Matrix.Norms.Elementwise

variable {ι p : Type*} [Fintype ι] [Fintype p] [DecidableEq p]

private theorem psd_shift_iff {A : Matrix p p ℝ} (hA : A.IsHermitian) (m : ℝ) :
    (A - m • (1 : Matrix p p ℝ)).PosSemidef ↔ ∀ j, m ≤ hA.eigenvalues j := by
  let U := hA.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℝ (Matrix p p ℝ) U
  have he : diagonal (fun j => hA.eigenvalues j - m) =
      diagonal (RCLike.ofReal ∘ hA.eigenvalues) - m • (1 : Matrix p p ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [RCLike.ofReal]
    · simp [hij]
  have hform : A - m • (1 : Matrix p p ℝ) =
      F (diagonal (fun j => hA.eigenvalues j - m)) := by
    rw [he, map_sub, map_smul, map_one, ← hA.spectral_theorem]
  have hback : F.symm (A - m • (1 : Matrix p p ℝ)) =
      diagonal (fun j => hA.eigenvalues j - m) := by
    rw [hform, StarAlgEquiv.symm_apply_apply]
  constructor
  · intro h j
    have hh : (F.symm (A - m • (1 : Matrix p p ℝ))).PosSemidef := by
      change (Unitary.conjStarAlgAut ℝ _ (star U) _).PosSemidef
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      exact h.mul_mul_conjTranspose_same _
    rw [hback, posSemidef_diagonal_iff] at hh
    exact sub_nonneg.1 (hh j)
  · intro h
    rw [hform]
    change (Unitary.conjStarAlgAut ℝ _ U _).PosSemidef
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    exact (Matrix.PosSemidef.diagonal fun j => sub_nonneg.2 (h j)).mul_mul_conjTranspose_same _

omit [Fintype ι] [Fintype p] in
private theorem exists_uniform_shift [Finite ι] [Finite p]
    {V : ι → Matrix p p ℝ} (hV : ∀ i, (V i).PosDef) :
    ∃ m : ℝ, 0 < m ∧ ∀ i, (V i - m • (1 : Matrix p p ℝ)).PosSemidef := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite p
  let vals : Finset ℝ :=
    insert 1 (Finset.univ.image (fun ij : ι × p => (hV ij.1).isHermitian.eigenvalues ij.2))
  have hn : vals.Nonempty := Finset.insert_nonempty _ _
  have hpos : ∀ x ∈ vals, 0 < x := by
    intro x hx
    simp only [vals, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨ij, rfl⟩
    · exact one_pos
    · exact (hV ij.1).eigenvalues_pos ij.2
  refine ⟨vals.min' hn, hpos _ (vals.min'_mem hn), fun i => (psd_shift_iff (hV i).1 _).2 ?_⟩
  intro j
  exact vals.min'_le _ (Finset.mem_insert_of_mem 
    (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))

private theorem eigen_floor {V T : Matrix p p ℝ} {m : ℝ} (hV : V.PosDef)
    (hm : (V - m • (1 : Matrix p p ℝ)).PosSemidef) (hT : T.PosSemidef) (j : p) :
    m ≤ (hV.add_posSemidef hT).isHermitian.eigenvalues j := by
  apply (psd_shift_iff (hV.add_posSemidef hT).isHermitian _).1 _ j
  rw [show V + T - m • (1 : Matrix p p ℝ) = V - m • (1 : Matrix p p ℝ) + T by abel]
  exact hm.add hT

private theorem det_floor {A : Matrix p p ℝ} (hA : A.IsHermitian) {m : ℝ} (hm : 0 < m)
    (hlo : ∀ j, m ≤ hA.eigenvalues j) :
    m ^ Fintype.card p ≤ A.det := by
  rw [hA.det_eq_prod_eigenvalues, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hm.le) fun j _ => by simpa using hlo j

private theorem eigen_upper_by_det {A : Matrix p p ℝ} (hA : A.IsHermitian)
    {m : ℝ} (hm : 0 < m) (hlo : ∀ j, m ≤ hA.eigenvalues j) (j : p) :
    hA.eigenvalues j * m ^ (Finset.univ.erase j).card ≤ A.det := by
  have hprod : m ^ (Finset.univ.erase j).card ≤
      ∏ i ∈ Finset.univ.erase j, hA.eigenvalues i := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hm.le) fun i _ => hlo i
  have he := hA.det_eq_prod_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at he
  rw [he, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact mul_le_mul_of_nonneg_left hprod (hm.le.trans (hlo j))

private theorem norm_le_of_eigen_upper {A : Matrix p p ℝ} (hA : A.PosDef) {D : ℝ}
    (hD : 0 ≤ D) (he : ∀ j, hA.isHermitian.eigenvalues j ≤ D) :
    ‖A‖ ≤ (Fintype.card p : ℝ) * D := by
  let U := (Fintype.card p : ℝ) * D
  have hU : 0 ≤ U := mul_nonneg (Nat.cast_nonneg _) hD
  have htr : A.trace ≤ U := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    simpa [U] using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => he j)
  have hd : ∀ j, A j j ≤ U := fun j =>
    (Finset.single_le_sum (f := fun k => A k k)
      (fun k _ => hA.posSemidef.diag_nonneg (i := k)) (Finset.mem_univ j)).trans htr
  refine (Matrix.norm_le_iff hU).2 fun j k => ?_
  have hcs := hA.star_dotProduct_mulVec_mul_le (Pi.single j 1) (Pi.single k 1)
  simp only [star_trivial, single_one_dotProduct, mulVec_single_one, Matrix.col_apply] at hcs
  have hle : (A j k) ^ 2 ≤ U ^ 2 := by
    simpa only [pow_two] using hcs.trans
      (mul_le_mul (hd j) (hd k) hA.posSemidef.diag_nonneg hU)
  exact abs_le_of_sq_le_sq hle hU

private theorem sq_apply_le_quad {A : Matrix p p ℝ} (hA : A.PosDef) (x : p → ℝ) (j : p) :
    x j ^ 2 ≤ A j j * (x ⬝ᵥ (A⁻¹ *ᵥ x)) := by
  let z : p → ℝ := Pi.single j 1
  have hz : A⁻¹ *ᵥ (A *ᵥ z) = z := by
    rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hA.isUnit), one_mulVec]
  have hsym : (A *ᵥ z) ⬝ᵥ (A⁻¹ *ᵥ x) = x ⬝ᵥ (A⁻¹ *ᵥ (A *ᵥ z)) := by
    conv_rhs =>
      rw [← NetworkMetaAnalysis.transpose_eq_of_posDef hA.inv, dotProduct_transpose_mulVec]
  have h := hA.inv.star_dotProduct_mulVec_mul_le (A *ᵥ z) x
  simp only [star_trivial] at h
  simp only [hsym, hz] at h
  simp only [z, dotProduct_single_one, mulVec_single_one, Matrix.col_apply] at h
  simpa only [pow_two] using h

private theorem continuousOn_mvMlLogLik {V : ι → Matrix p p ℝ} (hV : ∀ i, (V i).PosDef)
    (y : ι → p → ℝ) :
    ContinuousOn (fun q => mvMlLogLik V y q.1 q.2) (mvMlDomain p) := by
  intro q hq
  have hpd (i : ι) := (hV i).add_posSemidef (show q.2.PosSemidef from hq)
  have hC (i : ι) : Continuous (fun z : (p → ℝ) × Matrix p p ℝ => V i + z.2) :=
    continuous_const.add continuous_snd
  have hL (i : ι) : ContinuousAt (fun z : (p → ℝ) × Matrix p p ℝ =>
      Real.log (V i + z.2).det) q := by
    have hd : ContinuousAt (fun z : (p → ℝ) × Matrix p p ℝ => (V i + z.2).det) q :=
      (hC i).matrix_det.continuousAt
    exact (Real.continuousAt_log (hpd i).det_pos.ne').comp_of_eq hd rfl
  have hW (i : ι) : ContinuousAt
      (fun z : (p → ℝ) × Matrix p p ℝ => (V i + z.2)⁻¹) q := by
    have hCq := (hC i).continuousAt (x := q)
    refine (continuousAt_matrix_inv (V i + q.2) ?_).comp_of_eq hCq rfl
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hpd i).det_pos.ne'
  have hQ (i : ι) : ContinuousAt
      (fun z : (p → ℝ) × Matrix p p ℝ =>
        (y i - z.1) ⬝ᵥ ((V i + z.2)⁻¹ *ᵥ (y i - z.1))) q := by
    have hx : Continuous (fun z : (p → ℝ) × Matrix p p ℝ => y i - z.1) :=
      continuous_const.sub continuous_fst
    have hc : Continuous (fun w : Matrix p p ℝ × (p → ℝ) => w.1 *ᵥ w.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    have hd : Continuous (fun w : (p → ℝ) × (p → ℝ) => w.1 ⬝ᵥ w.2) :=
      continuous_fst.dotProduct continuous_snd
    exact hd.continuousAt.comp (hx.continuousAt.prodMk
      (hc.continuousAt.comp ((hW i).prodMk hx.continuousAt)))
  have hsum : ContinuousAt (fun z : (p → ℝ) × Matrix p p ℝ =>
      ∑ i, (Real.log (V i + z.2).det +
        (y i - z.1) ⬝ᵥ ((V i + z.2)⁻¹ *ᵥ (y i - z.1)))) q := by
    exact tendsto_finsetSum Finset.univ fun i _ => (hL i).add (hQ i)
  apply ContinuousAt.continuousWithinAt
  simpa only [mvMlLogLik, NetworkMetaAnalysis.glsObjective, one_mulVec] using
    hsum.const_mul (-(1 / 2) : ℝ)

private theorem bounded_mvMlLogLik_superlevel [Nonempty ι] {V : ι → Matrix p p ℝ}
    (hV : ∀ i, (V i).PosDef) (y : ι → p → ℝ) (c : ℝ) :
    Bornology.IsBounded {q ∈ mvMlDomain p | c ≤ mvMlLogLik V y q.1 q.2} := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨m, hm, hshift⟩ := exists_uniform_shift hV
  let L := Real.log (m ^ Fintype.card p)
  let B := -2 * c - ((Fintype.card ι : ℝ) - 1) * L
  let R := max 0 (B - L)
  let D := Real.exp B / m ^ (Fintype.card p - 1)
  let U := (Fintype.card p : ℝ) * D
  have hD : 0 ≤ D := (div_pos (Real.exp_pos _) (pow_pos hm _)).le
  have hU : 0 ≤ U := mul_nonneg (Nat.cast_nonneg _) hD
  have hR : 0 ≤ R := le_max_left _ _
  let E := √(U * R)
  refine (Metric.isBounded_iff_subset_closedBall 0).2
    ⟨max (‖y i₀‖ + E) (U + ‖V i₀‖), ?_⟩
  rintro ⟨β, T⟩ ⟨hT, hc⟩
  change T.PosSemidef at hT
  let A (i : ι) := V i + T
  let Q (i : ι) := (y i - β) ⬝ᵥ ((A i)⁻¹ *ᵥ (y i - β))
  let f (i : ι) := Real.log (A i).det + Q i
  have ha (i : ι) : (A i).PosDef := (hV i).add_posSemidef hT
  have heig (i : ι) (j : p) : m ≤ (ha i).isHermitian.eigenvalues j :=
    eigen_floor (hV i) (hshift i) hT j
  have hlog (i : ι) : L ≤ Real.log (A i).det :=
    Real.log_le_log (pow_pos hm _) (det_floor (ha i).isHermitian hm (heig i))
  have hQ (i : ι) : 0 ≤ Q i := by
    simpa only [star_trivial, Q] using
      (ha i).inv.posSemidef.dotProduct_mulVec_nonneg (y i - β)
  have hsum : ∑ i, f i ≤ -2 * c := by
    simp only [mvMlLogLik, NetworkMetaAnalysis.glsObjective, one_mulVec] at hc
    change c ≤ -(1 / 2) * ∑ i, f i at hc
    linarith
  have hf : f i₀ ≤ B := by
    have hsingle := Finset.single_le_sum (f := fun i => f i - L)
      (fun i _ => show 0 ≤ f i - L by dsimp [f]; linarith [hlog i, hQ i]) (Finset.mem_univ i₀)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsingle
    dsimp only [B]
    linarith
  have hdet : (A i₀).det ≤ Real.exp B := by
    refine (Real.log_le_log_iff (ha i₀).det_pos (Real.exp_pos _)).1 ?_
    rw [Real.log_exp]
    dsimp only [f] at hf
    linarith [hQ i₀]
  have hqu : Q i₀ ≤ R := by
    refine le_trans ?_ (le_max_right 0 (B - L))
    dsimp only [f] at hf
    linarith [hlog i₀]
  have hA : ‖A i₀‖ ≤ U := by
    refine norm_le_of_eigen_upper (ha i₀) hD fun j => ?_
    have h := (eigen_upper_by_det (ha i₀).isHermitian hm (heig i₀) j).trans hdet
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ] at h
    exact (le_div_iff₀ (pow_pos hm _)).2 h
  have hTnorm : ‖T‖ ≤ U + ‖V i₀‖ := by
    calc
      ‖T‖ = ‖A i₀ - V i₀‖ := by dsimp [A]; rw [add_sub_cancel_left]
      _ ≤ ‖A i₀‖ + ‖V i₀‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hx : ‖y i₀ - β‖ ≤ E := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    have hj : A i₀ j j ≤ U := (le_abs_self _).trans ((Matrix.norm_le_iff hU).1 hA j j)
    have hsq := (sq_apply_le_quad (ha i₀) (y i₀ - β) j).trans
      (mul_le_mul hj hqu (hQ i₀) hU)
    rw [Real.norm_eq_abs]
    apply abs_le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [show E ^ 2 = U * R from Real.sq_sqrt (mul_nonneg hU hR)]
    exact hsq
  have hb : ‖β‖ ≤ ‖y i₀‖ + E := by
    calc
      ‖β‖ = ‖y i₀ - (y i₀ - β)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖y i₀‖ + ‖y i₀ - β‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le_max hb hTnorm

/-- Every joint log likelihood superlevel set on the feasible domain is compact.
Known within study covariances must be positive definite, and at least one study is required. -/
theorem isCompact_mvMlLogLik_superlevel [Nonempty ι] {V : ι → Matrix p p ℝ}
    (hV : ∀ i, (V i).PosDef) (y : ι → p → ℝ) (c : ℝ) :
    IsCompact {q ∈ mvMlDomain p | c ≤ mvMlLogLik V y q.1 q.2} := by
  let f := fun q : (p → ℝ) × Matrix p p ℝ => mvMlLogLik V y q.1 q.2
  have hclosed : IsClosed (mvMlDomain p) :=
    isClosed_setOfPred_posSemidef.preimage continuous_snd
  have hsub : Continuous (fun q : mvMlDomain p => f q) :=
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_mvMlLogLik hV y)
  have hc := hclosed.isClosedMap_subtype_val _ (isClosed_Ici.preimage hsub : IsClosed
    ((fun q : mvMlDomain p => f q) ⁻¹' Ici c))
  have he : Subtype.val '' ((fun q : mvMlDomain p => f q) ⁻¹' Ici c) =
      {q ∈ mvMlDomain p | c ≤ f q} := by
    ext q
    constructor
    · rintro ⟨⟨u, hu⟩, h, rfl⟩
      exact ⟨hu, h⟩
    · rintro ⟨hq, h⟩
      exact ⟨⟨q, hq⟩, h, rfl⟩
  rw [he] at hc
  exact Metric.isCompact_iff_isClosed_bounded.2 ⟨hc, bounded_mvMlLogLik_superlevel hV y c⟩

/-- With positive definite known covariances, the Gaussian log likelihood attains its
joint maximum over the common mean and positive semidefinite heterogeneity, for any data. -/
theorem exists_isMaxOn_mvMlLogLik [Nonempty ι] {V : ι → Matrix p p ℝ}
    (hV : ∀ i, (V i).PosDef) (y : ι → p → ℝ) :
    ∃ q ∈ mvMlDomain p, IsMaxOn (fun q => mvMlLogLik V y q.1 q.2) (mvMlDomain p) q := by
  let f := fun q : (p → ℝ) × Matrix p p ℝ => mvMlLogLik V y q.1 q.2
  let z : (p → ℝ) × Matrix p p ℝ := (0, 0)
  let S := {q ∈ mvMlDomain p | f z ≤ f q}
  have hz : z ∈ mvMlDomain p := Matrix.PosSemidef.zero
  have hS : IsCompact S := isCompact_mvMlLogLik_superlevel hV y (f z)
  have hcont : ContinuousOn f S := (continuousOn_mvMlLogLik hV y).mono fun _ h => h.1
  obtain ⟨q, hq, hmax⟩ := hS.exists_isMaxOn ⟨z, hz, le_rfl⟩ hcont
  refine ⟨q, hq.1, fun r hr => ?_⟩
  rcases le_or_gt (f z) (f r) with h | h
  · exact hmax (show r ∈ S from ⟨hr, h⟩)
  · exact h.le.trans hq.2

end MetaAnalysis
end CausalInference
