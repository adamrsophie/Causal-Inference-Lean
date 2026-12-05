/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.VarianceComponentUniquenessPeaks
public import CausalInference.MetaAnalysis.RestrictedLikelihoodTie

/-!
# Nonuniqueness of the global maximum likelihood estimate

Paired observations with unequal within study variances can give both a boundary maximizer
and a positive global maximizer.

## Main result

* `exists_two_global_maximizers_mlLogLik_paired`.

## References

* E. Demidenko, *Mixed Models: Theory and Applications*, Wiley (2004), p. 251.
-/

@[expose] public section

namespace CausalInference
namespace MetaAnalysis

open Set Filter Topology

private noncomputable def tieProfile (r t : ℝ) : ℝ :=
  -Real.log (1 + t) - Real.log (1000 + t) - r / (1000 + t)

private theorem tieProfile_eq {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    tieProfile r t = mlProfile mlPeakVar (mlPairedEstimates 0 (√r)) t := by
  rw [← mlLogLik_ivwEstimate _ (fun i => add_pos_of_pos_of_nonneg (mlPeakVar_pos i) ht),
    ivwEstimate_mlPairedEstimates]
  simp only [tieProfile, mlLogLik, mlPeakVar, mlPairedEstimates, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, sub_zero, neg_sq, Real.sq_sqrt hr,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero]
  ring

private theorem tieProfile_left_strict {r : ℝ} (hr : r ≤ 30000) :
    StrictAntiOn (tieProfile r) (Icc 0 1) := by
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (tieProfile r)
      (-(1 / (1 + t)) - 1 / (1000 + t) + r / (1000 + t) ^ 2) t := by
    have h₁ : HasDerivAt (fun u => 1 + u) 1 t := (hasDerivAt_id' t).const_add 1
    have h₂ : HasDerivAt (fun u => 1000 + u) 1 t := (hasDerivAt_id' t).const_add 1000
    have hp : 0 < 1000 + t := by linarith
    have h := ((h₁.log (by linarith : 1 + t ≠ 0)).neg.sub (h₂.log hp.ne')).sub
      ((h₂.inv hp.ne').const_mul r)
    convert h using 1
    · funext u
      simp [tieProfile, div_eq_mul_inv]
    · simp [div_eq_mul_inv]
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun t ht => ?_) (fun t ht => ?_)
  · exact (hd t ht.1).continuousAt.continuousWithinAt
  · rw [interior_Icc] at ht
    rw [(hd t ht.1.le).deriv]
    have h₁ : (1 / 2 : ℝ) ≤ 1 / (1 + t) :=
      one_div_le_one_div_of_le (by linarith [ht.1]) (by linarith [ht.2])
    have h₂ : r / (1000 + t) ^ 2 ≤ 3 / 100 := by
      have hpow : (1000000 : ℝ) ≤ (1000 + t) ^ 2 := by nlinarith [ht.1, sq_nonneg t]
      rw [div_le_iff₀ (by positivity : 0 < (1000 + t) ^ 2)]
      linarith
    have h₃ : 0 < 1 / (1000 + t) := by have := ht.1; positivity
    linarith

private theorem tieProfile_exists_right (r : ℝ) (hr : 0 ≤ r) :
    ∃ t ∈ Ici (1 : ℝ), IsMaxOn (tieProfile r) (Ici 1) t := by
  let f := mlProfile mlPeakVar (mlPairedEstimates 0 (√r))
  have he : Set.EqOn (tieProfile r) f (Ici 1) :=
    fun t ht => tieProfile_eq hr (zero_le_one.trans (show 1 ≤ t from ht))
  have hcont : ContinuousOn (tieProfile r) (Ici 1) :=
    ((continuousOn_mlProfile mlPeakVar_pos _).mono (Ici_subset_Ici.2 zero_le_one)).congr he
  have hsmall : ∀ᶠ x in cocompact ℝ ⊓ 𝓟 (Ici 1), tieProfile r x ≤ tieProfile r 1 := by
    rw [cocompact_eq_atBot_atTop, inf_sup_right, eventually_sup]
    refine ⟨eventually_inf_principal.2 ?_, eventually_inf_principal.2 ?_⟩
    · filter_upwards [eventually_lt_atBot (1 : ℝ)] with x hx hx'
      exact (not_le_of_gt hx hx').elim
    · have hbot := tendsto_mlProfile_atTop mlPeakVar_pos (mlPairedEstimates 0 (√r))
      filter_upwards [hbot.eventually
        (eventually_le_atBot (tieProfile r 1))] with x hx hx'
      exact (he hx').trans_le hx
  exact hcont.exists_isMaxOn' isClosed_Ici (mem_Ici.2 le_rfl) hsmall

private noncomputable def tieRight (r : ℝ) : ℝ :=
  sSup (tieProfile r '' Ici 1)

private theorem tieRight_continuous : ContinuousOn tieRight (Icc 0 30000) := by
  refine (lipschitzOnWith_sSup_image_of_isMaxOn (I := Icc 0 30000) (K := 1 / 1000)
    (fun r hr => tieProfile_exists_right r hr.1) ?_).continuousOn
  intro r _ s _ t ht
  have ht' : 1 ≤ t := ht
  have hp : 0 < 1000 + t := by linarith
  have hden : 1 / (1000 + t) ≤ (1 / 1000 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [Real.dist_eq, tieProfile, tieProfile]
  have h := (mul_le_mul_of_nonneg_right (neg_le_abs (r - s)) (one_div_nonneg.2 hp.le)).trans
    (mul_le_mul_of_nonneg_left hden (abs_nonneg (r - s)))
  simp only [div_eq_mul_inv, one_mul] at h ⊢
  linarith

private theorem tieRight_zero : tieRight 0 < tieProfile 0 0 := by
  obtain ⟨t, ht, hmax⟩ := tieProfile_exists_right 0 le_rfl
  rw [tieRight, sSup_image_eq_of_isMaxOn ht hmax]
  have ht' : 1 ≤ t := ht
  have h₁ : Real.log 1 < Real.log (1 + t) := Real.log_lt_log one_pos (by linarith)
  have h₂ : Real.log 1000 ≤ Real.log (1000 + t) :=
    Real.log_le_log (by norm_num) (by linarith)
  simp only [tieProfile, add_zero, zero_div, sub_zero]
  linarith

private theorem tieRight_large : tieProfile 30000 0 < tieRight 30000 := by
  obtain ⟨t, ht, hmax⟩ := tieProfile_exists_right 30000 (by norm_num)
  rw [tieRight, sSup_image_eq_of_isMaxOn ht hmax]
  refine lt_of_lt_of_le ?_ (hmax (show (1000 : ℝ) ∈ Ici 1 by norm_num))
  have h₁ : Real.log 1001 ≤ 10 * Real.log 2 := by
    have he := Real.log_pow (2 : ℝ) 10
    norm_num at he
    rw [← he]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h₂ : Real.log 2000 = Real.log 2 + Real.log 1000 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h₃ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num [tieProfile]
  linarith

/-- For variances `(1, 1, 1000, 1000)`, some observations `(0, 0, -√r, √r)` give
two global ML fits, both with mean zero, one with zero and one with positive heterogeneity. -/
theorem exists_two_global_maximizers_mlLogLik_paired :
    ∃ r ∈ Ioo (0 : ℝ) 30000, ∃ t : ℝ, 1 < t ∧
      IsMaxOn (fun q : ℝ × ℝ => mlLogLik mlPeakVar (mlPairedEstimates 0 (√r)) q.1 q.2)
        (univ ×ˢ Ici 0) (0, 0) ∧
      IsMaxOn (fun q : ℝ × ℝ => mlLogLik mlPeakVar (mlPairedEstimates 0 (√r)) q.1 q.2)
        (univ ×ˢ Ici 0) (0, t) := by
  have hL : Continuous (fun r => tieProfile r 0) := by
    unfold tieProfile
    fun_prop
  have hD := hL.continuousOn.sub tieRight_continuous
  obtain ⟨r, hr, hd⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 30000) hD
    (show (0 : ℝ) ∈ Icc (tieProfile 30000 0 - tieRight 30000)
      (tieProfile 0 0 - tieRight 0) from
        ⟨sub_nonpos.2 tieRight_large.le, sub_nonneg.2 tieRight_zero.le⟩)
  change tieProfile r 0 - tieRight r = 0 at hd
  have hr0 : r ≠ 0 := fun h => by rw [h] at hd; linarith [tieRight_zero]
  have hr1 : r ≠ 30000 := fun h => by rw [h] at hd; linarith [tieRight_large]
  obtain ⟨t, ht, hmax⟩ := tieProfile_exists_right r hr.1
  rw [tieRight, sSup_image_eq_of_isMaxOn ht hmax] at hd
  have hval : tieProfile r 0 = tieProfile r t := sub_eq_zero.1 hd
  have hleft := tieProfile_left_strict hr.2
  have hlt : tieProfile r 1 < tieProfile r 0 :=
    hleft (by norm_num : (0 : ℝ) ∈ Icc 0 1) (by norm_num : (1 : ℝ) ∈ Icc 0 1) zero_lt_one
  have ht' : 1 < t := lt_of_le_of_ne ht (fun h => by rw [← h] at hval; linarith)
  have hprof (u : ℝ) (hu : 0 ≤ u) : tieProfile r u ≤ tieProfile r 0 := by
    rcases le_total u 1 with h | h
    · exact hleft.antitoneOn (by norm_num : (0 : ℝ) ∈ Icc 0 1) ⟨hu, h⟩ hu
    · rw [hval]
      exact hmax h
  let y := mlPairedEstimates 0 (√r)
  have hp (u : ℝ) (hu : 0 ≤ u) : ∀ i, 0 < mlPeakVar i + u :=
    fun i => add_pos_of_pos_of_nonneg (mlPeakVar_pos i) hu
  have hb (u : ℝ) (hu : 0 ≤ u) : mlLogLik mlPeakVar y 0 u = tieProfile r u := by
    rw [tieProfile_eq hr.1 hu, ← mlLogLik_ivwEstimate y (hp u hu), ivwEstimate_mlPairedEstimates]
  have hj (β u : ℝ) (hu : 0 ≤ u) : mlLogLik mlPeakVar y β u ≤ tieProfile r 0 :=
    (mlLogLik_le_profile y (hp u hu) β).trans ((tieProfile_eq hr.1 hu).symm.trans_le (hprof u hu))
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 hr0.symm, lt_of_le_of_ne hr.2 hr1⟩, t, ht', ?_, ?_⟩
  · rintro ⟨β, u⟩ hu
    change mlLogLik mlPeakVar y β u ≤ mlLogLik mlPeakVar y 0 0
    rw [hb 0 le_rfl]
    exact hj β u hu.2
  · rintro ⟨β, u⟩ hu
    change mlLogLik mlPeakVar y β u ≤ mlLogLik mlPeakVar y 0 t
    rw [hb t (zero_le_one.trans ht), ← hval]
    exact hj β u hu.2

end MetaAnalysis
end CausalInference
