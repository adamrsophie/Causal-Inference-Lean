/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.VarianceComponentUniqueness
public import CausalInference.MetaAnalysis.RestrictedLikelihoodUniqueMaximizers

/-!
# Uniqueness with within study variance ratio at most two

## Main results

* `existsUnique_isMaxOn_mlLogLik_of_variance_ratio_le_two`.

## References

* E. Demidenko, *Mixed Models: Theory and Applications*, Wiley (2004), pp. 249 to 253.
-/

@[expose] public section

namespace CausalInference
namespace MetaAnalysis

open Filter Topology Set

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private theorem scaled_score_strictAntiOn {v : ι → ℝ} {m : ℝ} (hm : 0 < m)
    (hlo : ∀ i, m ≤ v i) (hhi : ∀ i, v i ≤ 2 * m) (y : ι → ℝ) :
    StrictAntiOn (fun t => (2 * m + t) ^ 2 * mlProfileScore v y t) (Ici 0) := by
  let R (t : ℝ) := (2 * m + t) ^ 2 * residualSqSum (fun i => v i + t) y
  let W (t : ℝ) := (2 * m + t) ^ 2 * ∑ i, ivWeight (fun j => v j + t) i
  have hp : ∀ t ≥ 0, ∀ i, 0 < v i + t :=
    fun t ht i => add_pos_of_pos_of_nonneg (hm.trans_le (hlo i)) ht
  have hR (t : ℝ) (ht : 0 ≤ t) := (((hasDerivAt_id t).const_add (2 * m)).pow 2).fun_mul
    (hasDerivAt_residualSqSum y (hp t ht))
  have hRa : AntitoneOn R (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t ht => ?_)
      (fun t ht => ?_) (fun t ht => ?_)
    · exact (hR t ht).continuousAt.continuousWithinAt
    · rw [interior_Ici] at ht
      exact (hR t ht.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      have hdr : HasDerivAt R _ t := hR t ht.le
      rw [hdr.deriv]
      have hb := residualSqSum_le_mul_residualCubeForm (hp t ht.le)
        (smax := 2 * m + t) (fun i => add_le_add_left (hhi i) t) y
      have hc := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 2 * (2 * m + t) by linarith [show 0 < t from ht]) (sub_nonpos.2 hb)
      simp only [id, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one] at *
      linarith
  have hterm (t : ℝ) (ht : 0 ≤ t) (i : ι) :
      HasDerivAt (fun u => (2 * m + u) ^ 2 * ivWeight (fun j => v j + u) i)
        ((2 * m + t) * (2 * v i + t - 2 * m) / (v i + t) ^ 2) t := by
    convert (((hasDerivAt_id t).const_add (2 * m)).pow 2).fun_mul
      (hasDerivAt_ivWeight_add (hp t ht) i) using 1
    · rfl
    · have hi := (hp t ht i).ne'
      simp only [id, ivWeight, Pi.pow_apply, Nat.reduceSub]
      field_simp
      ring
  have hW (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt W (∑ i, (2 * m + t) * (2 * v i + t - 2 * m) / (v i + t) ^ 2) t := by
    have he : W = fun u => ∑ i, (2 * m + u) ^ 2 * ivWeight (fun j => v j + u) i :=
      funext fun u => Finset.mul_sum _ _ _
    rw [he]
    exact HasDerivAt.fun_sum fun i _ => hterm t ht i
  have hWa : StrictMonoOn W (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun t ht => ?_) (fun t ht => ?_)
    · exact (hW t ht).continuousAt.continuousWithinAt
    · rw [interior_Ici] at ht
      rw [(hW t ht.le).deriv]
      refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
      exact div_pos (mul_pos (by linarith [show 0 < t from ht])
        (by linarith [hlo i, show 0 < t from ht])) (pow_pos (hp t ht.le i) 2)
  have he (t : ℝ) (ht : t ∈ Ici 0) :
      (2 * m + t) ^ 2 * mlProfileScore v y t = (R t - W t) / 2 := by
    rw [mlProfileScore_eq_residualSqSum y (hp t ht)]
    dsimp only [R, W]
    ring
  intro a ha b hb hab
  change (2 * m + b) ^ 2 * mlProfileScore v y b < (2 * m + a) ^ 2 * mlProfileScore v y a
  rw [he a ha, he b hb]
  linarith [hRa ha hb hab.le, hWa ha hb hab]

private theorem max_mlLogLik_iff {v : ι → ℝ} (hv : ∀ i, 0 < v i) (y : ι → ℝ)
    {t β : ℝ} (ht : 0 ≤ t) :
    IsMaxOn (fun p : ℝ × ℝ => mlLogLik v y p.1 p.2) (univ ×ˢ Ici 0) (β, t) ↔
      β = ivwEstimate (fun i => v i + t) y ∧ IsMaxOn (mlProfile v y) (Ici 0) t := by
  have hp : ∀ s ≥ 0, ∀ i, 0 < v i + s :=
    fun s hs i => add_pos_of_pos_of_nonneg (hv i) hs
  constructor
  · intro h
    let b := ivwEstimate (fun i => v i + t) y
    have hb : mlLogLik v y b t ≤ mlLogLik v y β t := h (show (b, t) ∈ _ from ⟨trivial, ht⟩)
    rw [mlLogLik_eq y b (hp t ht), mlLogLik_eq y β (hp t ht)] at hb
    have hq := cochranQ_eq_sub (hp t ht) y β
    change cochranQ (fun i => v i + t) y =
      _ - (∑ i, ivWeight (fun j => v j + t) i) * (b - β) ^ 2 at hq
    have hbβ : β = b := by
      by_contra hne
      have hpos := mul_pos (sum_ivWeight_pos (hp t ht))
        (sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm hne)))
      change _ < (∑ i, ivWeight (fun j => v j + t) i) * (b - β) ^ 2 at hpos
      change -(1 / 2) * (∑ i, Real.log (v i + t)) - 1 / 2 * cochranQ (fun i => v i + t) y ≤
        _ at hb
      linarith
    subst β
    refine ⟨rfl, fun s hs => ?_⟩
    change mlProfile v y s ≤ mlProfile v y t
    rw [← mlLogLik_ivwEstimate y (hp s hs), ← mlLogLik_ivwEstimate y (hp t ht)]
    exact h (show (_, s) ∈ _ from ⟨trivial, hs⟩)
  · rintro ⟨rfl, h⟩ ⟨β', t'⟩ hp'
    change mlLogLik v y β' t' ≤ mlLogLik v y _ t
    rw [mlLogLik_ivwEstimate y (hp t ht)]
    exact (mlLogLik_le_profile y (hp t' hp'.2) β').trans (h hp'.2)

/-- The joint maximum is unique when all within study variances lie in a positive interval
`[m, 2m]`. This includes unequal variances and arbitrary observed estimates. -/
theorem existsUnique_isMaxOn_mlLogLik_of_variance_ratio_le_two {v : ι → ℝ} {m : ℝ}
    (hm : 0 < m) (hlo : ∀ i, m ≤ v i) (hhi : ∀ i, v i ≤ 2 * m) (y : ι → ℝ) :
    ∃! p : ℝ × ℝ, 0 ≤ p.2 ∧
      IsMaxOn (fun q : ℝ × ℝ => mlLogLik v y q.1 q.2) (univ ×ˢ Ici 0) p := by
  have hv : ∀ i, 0 < v i := fun i => hm.trans_le (hlo i)
  have hs := scaled_score_strictAntiOn hm hlo hhi y
  have hd := (mlProfile_firstOrder hv y).1
  have hlt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
      (hA : IsMaxOn (mlProfile v y) (Ici 0) a) (hB : IsMaxOn (mlProfile v y) (Ici 0) b) :
      False := by
    have h₁ : ∀ᶠ x in 𝓝[>] a, mlProfile v y x ≤ mlProfile v y a :=
      Filter.mem_of_superset self_mem_nhdsWithin fun x hx => hA (ha.trans (le_of_lt hx))
    have hb : 0 < b := ha.trans_lt hab
    have h₂ : ∀ᶠ x in 𝓝[<] b, mlProfile v y x ≤ mlProfile v y b :=
      nhdsWithin_le_nhds (hB.isLocalMax (Ici_mem_nhds hb))
    obtain ⟨c, hc, hmin⟩ := exists_mem_Ioo_isMinOn_of_le hab
      ((continuousOn_mlProfile hv y).mono (fun _ hx => ha.trans hx.1)) h₁ h₂
    have hc0 : 0 ≤ c := ha.trans hc.1.le
    have hcz := (hmin.isLocalMin (Icc_mem_nhds hc.1 hc.2)).hasDerivAt_eq_zero (hd c hc0)
    have hbz := (hB.isLocalMax (Ici_mem_nhds hb)).hasDerivAt_eq_zero (hd b hb.le)
    simpa [hcz, hbz] using hs hc0 hb.le hc.2
  obtain ⟨β, t, ht, h⟩ := exists_isMaxOn_mlLogLik hv y
  refine ⟨(β, t), ⟨ht, h⟩, ?_⟩
  rintro ⟨β', t'⟩ ⟨ht', h'⟩
  obtain ⟨hβ, hp⟩ := (max_mlLogLik_iff hv y ht).1 h
  obtain ⟨hβ', hp'⟩ := (max_mlLogLik_iff hv y ht').1 h'
  rcases lt_trichotomy t' t with hlt' | rfl | hgt'
  · exact (hlt ht' hlt' hp' hp).elim
  · simp [hβ, hβ']
  · exact (hlt ht hgt' hp hp').elim

end MetaAnalysis
end CausalInference
