/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.PredictiveCriterionCompletionConjugate
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Dependence of conjugate leave one out on prior precision

## Main definitions and results

* `conjLooScore` is the leave one out log predictive density as a function of prior weight.
* `conjLooSlopeNumerator` is the numerator of its derivative after setting `x = m/(m+n)`.
* `hasDerivWithinAt_conjLooScore` computes the derivative on the nonnegative half line.
* `conjLooScore_monotonicity` classifies the score and identifies any maximizer by a unique root.
* `conjLooScore_strictMonoOn_of_eq_mean` handles a prior centered at the sample mean.
* `conjLooScore_zero_not_max` rules out zero as the maximizing prior weight.

## References

* A. Gelman, J. Hwang and A. Vehtari, *Understanding predictive information criteria for
  Bayesian models*, Statistics and Computing 24 (2014), 997 to 1016, sections 3.8 and 4.2.
-/

@[expose] public section

namespace CausalInference.NetworkMetaAnalysis

open Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Leave one out log predictive density as a function of the prior weight. -/
noncomputable def conjLooScore (s μ0 : ℝ) (y : ι → ℝ) (m : ℝ) : ℝ :=
  lppdLoo (conjLooPosterior s m μ0 y) (normalMeanDensity s) y

/-- The derivative numerator at the shrinkage fraction `x`, with `D = n (ȳ - μ₀)²`. -/
def conjLooSlopeNumerator (n S D s x : ℝ) : ℝ :=
  S + s * (n - 1 + x) - D * x * (2 * (n - 1) + x)

private theorem conjLoo_closed_derivative {n S D s x : ℝ} (hn : 0 < n)
    (hs : 0 < s) (hx : 0 < n - 1 + x) :
    HasDerivAt (fun z => n * Real.log ((n - 1 + z) / n) / 2 -
      (S + D * z ^ 2) / (2 * s * ((n - 1 + z) / n)))
      (n * conjLooSlopeNumerator n S D s x / (2 * s * (n - 1 + x) ^ 2)) x := by
  have ha : HasDerivAt (fun z => (n - 1 + z) / n) (1 / n) x :=
    ((hasDerivAt_id x).const_add (n - 1)).div_const n
  have hnumer := (((hasDerivAt_id x).pow 2).const_mul D).const_add S
  have h := ((ha.log (div_pos hx hn).ne').const_mul n |>.div_const 2).sub
    (hnumer.div (ha.const_mul (2 * s)) (by positivity))
  convert h using 1
  · rfl
  · unfold conjLooSlopeNumerator
    simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat]
    field_simp [hn.ne', hs.ne', hx.ne']
    ring

/-- At `m ≥ 0` the leave one out score has derivative `Q(m/(m+n))/(2s(m+n-1)²)`,
where `Q` is `conjLooSlopeNumerator`. At zero this is the right derivative. -/
theorem hasDerivWithinAt_conjLooScore {s m : ℝ} (hs : 0 < s) (hn : 2 ≤ Fintype.card ι)
    (hm : 0 ≤ m) (μ0 : ℝ) (y : ι → ℝ) :
    let n : ℝ := Fintype.card ι
    let D := n * (MetaAnalysis.regMean y - μ0) ^ 2
    HasDerivWithinAt (conjLooScore s μ0 y)
      (conjLooSlopeNumerator n (withinSS y) D s (m / (m + n)) /
        (2 * s * (m + n - 1) ^ 2)) (Ici 0) m := by
  let n : ℝ := Fintype.card ι
  let D := n * (MetaAnalysis.regMean y - μ0) ^ 2
  change HasDerivWithinAt _ (conjLooSlopeNumerator n (withinSS y) D s (m / (m + n)) /
    (2 * s * (m + n - 1) ^ 2)) _ _
  have h1 : 0 < n - 1 := card_sub_one_pos hn
  have hn0 : 0 < n := by linarith
  have ht : 0 < m + n := by positivity
  have ht1 : 0 < m + n - 1 := by linarith
  have hx : 0 < n - 1 + m / (m + n) := by positivity
  have hfrac : HasDerivAt (fun z : ℝ => z / (z + n)) (n / (m + n) ^ 2) m := by
    convert (hasDerivAt_id m).div ((hasDerivAt_id m).add_const n) ht.ne' using 1
    · rfl
    · simp only [id_eq, one_mul, mul_one, add_sub_cancel_left]
  have h := ((conjLoo_closed_derivative (S := withinSS y) (D := D) hn0 hs hx).comp m hfrac)
    |>.const_add (-(n * Real.log (2 * Real.pi * s)) / 2)
  have hscale (z : ℝ) (hz : 0 < z + n) :
      n - 1 + z / (z + n) = n * (z + n - 1) / (z + n) := by
    field_simp
    ring
  have hval : n * conjLooSlopeNumerator n (withinSS y) D s (m / (m + n)) /
      (2 * s * (n - 1 + m / (m + n)) ^ 2) * (n / (m + n) ^ 2) =
      conjLooSlopeNumerator n (withinSS y) D s (m / (m + n)) / (2 * s * (m + n - 1) ^ 2) := by
    rw [hscale m ht]
    field_simp [hn0.ne', ht.ne', ht1.ne', hs.ne']
  rw [hval] at h
  have hEq (z : ℝ) (hz : z ∈ Ici (0 : ℝ)) :
      conjLooScore s μ0 y z = -(n * Real.log (2 * Real.pi * s)) / 2 +
        (n * Real.log ((n - 1 + z / (z + n)) / n) / 2 -
          (withinSS y + D * (z / (z + n)) ^ 2) /
            (2 * s * ((n - 1 + z / (z + n)) / n))) := by
    have hz0 : 0 ≤ z := hz
    have hzt : 0 < z + n := by positivity
    have hzt1 : 0 < z + n - 1 := by linarith
    rw [conjLooScore, lppdLoo_conjLooPosterior hs hz0 hn]
    change -(n * Real.log (2 * Real.pi * s)) / 2 +
        n * Real.log (1 - 1 / (z + n)) / 2 -
        (z + n) / (2 * s * (z + n - 1)) *
          (withinSS y + n * z ^ 2 * (MetaAnalysis.regMean y - μ0) ^ 2 / (z + n) ^ 2) = _
    have ha : (n - 1 + z / (z + n)) / n = (z + n - 1) / (z + n) := by
      rw [hscale z hzt, mul_div_assoc, mul_div_cancel_left₀ _ hn0.ne']
    have hb : 1 - 1 / (z + n) = (z + n - 1) / (z + n) := by field_simp
    rw [ha, hb]
    dsimp only [D]
    field_simp [hzt.ne', hzt1.ne', hs.ne']
    ring
  exact h.hasDerivWithinAt.congr hEq (hEq m hm)

private theorem slope_cross_lt {n S D s x z : ℝ} (hA : 0 < S + s * (n - 1))
    (hD : 0 ≤ D) (hx : 0 ≤ x) (hxz : x < z) :
    x * conjLooSlopeNumerator n S D s z < z * conjLooSlopeNumerator n S D s x := by
  have hz : 0 < z := hx.trans_lt hxz
  have hh : 0 < (z - x) * (S + s * (n - 1) + D * x * z) :=
    mul_pos (sub_pos.mpr hxz) (add_pos_of_pos_of_nonneg hA (by positivity))
  have he : z * conjLooSlopeNumerator n S D s x - x * conjLooSlopeNumerator n S D s z =
      (z - x) * (S + s * (n - 1) + D * x * z) := by
    unfold conjLooSlopeNumerator
    ring
  linarith

/-- If `Q(1) ≥ 0` the score strictly increases and has no finite maximizer. Otherwise it strictly
increases to its unique maximum and strictly decreases thereafter. The maximum is at the unique
positive weight solving `Q(m/(m+n)) = 0`. -/
theorem conjLooScore_monotonicity {s : ℝ} (hs : 0 < s) (hn : 2 ≤ Fintype.card ι)
    (μ0 : ℝ) (y : ι → ℝ) :
    let n : ℝ := Fintype.card ι
    let Q := conjLooSlopeNumerator n (withinSS y) (n * (MetaAnalysis.regMean y - μ0) ^ 2) s
    let L := conjLooScore s μ0 y
    (if 0 ≤ Q 1 then
      StrictMonoOn L (Ici 0) ∧ ∀ m ∈ Ici 0, ¬ IsMaxOn L (Ici 0) m
    else
      ∃ r > 0, (∀ m ∈ Ici 0, Q (m / (m + n)) = 0 ↔ m = r) ∧
        StrictMonoOn L (Icc 0 r) ∧ StrictAntiOn L (Ici r) ∧
        (∀ m ∈ Ici 0, IsMaxOn L (Ici 0) m ↔ m = r)) := by
  intro n Q L
  have hn1 : 0 < n - 1 := card_sub_one_pos hn
  have hn0 : 0 < n := by linarith
  have hA : 0 < withinSS y + s * (n - 1) :=
    add_pos_of_nonneg_of_pos (withinSS_nonneg y) (mul_pos hs hn1)
  have hD : 0 ≤ n * (MetaAnalysis.regMean y - μ0) ^ 2 := by positivity
  have hQ0 : 0 < Q 0 := by simpa [Q, conjLooSlopeNumerator] using hA
  let x (m : ℝ) := m / (m + n)
  have hx0 {m : ℝ} (hm : 0 ≤ m) : 0 ≤ x m := by dsimp [x]; positivity
  have hx1 {m : ℝ} (hm : 0 ≤ m) : x m < 1 := by
    dsimp [x]
    rw [div_lt_one (by positivity)]
    linarith
  have hxm : StrictMonoOn x (Ici 0) := by
    intro a ha b hb hab
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    dsimp [x]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hn0 (sub_pos.mpr hab)]
  have hder {m : ℝ} (hm : m ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt L (Q (x m) / (2 * s * (m + n - 1) ^ 2)) (Ici 0) m :=
    hasDerivWithinAt_conjLooScore hs hn hm μ0 y
  have hC : ContinuousOn L (Ici 0) := fun m hm => (hder hm).continuousWithinAt
  have hden {m : ℝ} (hm : 0 ≤ m) : 0 < 2 * s * (m + n - 1) ^ 2 := by
    have : 0 < m + n - 1 := by linarith
    positivity
  by_cases hQ1 : 0 ≤ Q 1
  · rw [ite_eq_left hQ1]
    have hmon : StrictMonoOn L (Ici 0) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _) hC
        (fun m hm => (hder (interior_subset hm)).mono interior_subset) ?_
      intro m hm
      have h0 : 0 ≤ m := interior_subset hm
      have h := slope_cross_lt hA hD (hx0 h0) (hx1 h0)
      exact div_pos (by simpa using (mul_nonneg (hx0 h0) hQ1).trans_lt h) (hden h0)
    refine ⟨hmon, fun m hm hmax => ?_⟩
    have h0 : 0 ≤ m := hm
    have hm1 : m + 1 ∈ Ici (0 : ℝ) := by change 0 ≤ m + 1; positivity
    exact (not_le_of_gt (hmon hm hm1 (by linarith))) (hmax hm1)
  · rw [ite_eq_right hQ1]
    have hcQ : Continuous Q := by unfold Q conjLooSlopeNumerator; fun_prop
    obtain ⟨u, hu, hroot⟩ := intermediate_value_Icc' (f := Q) zero_le_one hcQ.continuousOn
      (show 0 ∈ Icc (Q 1) (Q 0) from ⟨le_of_not_ge hQ1, hQ0.le⟩)
    have hu0 : 0 < u := lt_of_le_of_ne hu.1 (by rintro rfl; exact hQ0.ne' hroot)
    have hu1 : u < 1 := lt_of_le_of_ne hu.2 (by rintro rfl; exact hQ1 hroot.ge)
    let r := n * u / (1 - u)
    have hr : 0 < r := div_pos (mul_pos hn0 hu0) (sub_pos.mpr hu1)
    have hr' : r ∈ Ici (0 : ℝ) := hr.le
    have hxr : x r = u := by
      have hp : 0 < r + n := by positivity
      change r / (r + n) = u
      rw [div_eq_iff hp.ne']
      dsimp only [r]
      field_simp [(sub_pos.mpr hu1).ne']
      ring
    have hbefore {m : ℝ} (hm : m ∈ Ici (0 : ℝ)) (hmr : m < r) : 0 < Q (x m) := by
      have hlt := hxm hm hr' hmr
      rw [hxr] at hlt
      have hh := slope_cross_lt hA hD (hx0 hm) hlt
      change x m * Q u < u * Q (x m) at hh
      rw [hroot, mul_zero] at hh
      exact pos_of_mul_pos_right hh hu0.le
    have hafter {m : ℝ} (hmr : r < m) : Q (x m) < 0 := by
      have hm : m ∈ Ici (0 : ℝ) := (hr.trans hmr).le
      have hlt := hxm hr' hm hmr
      rw [hxr] at hlt
      have hh := slope_cross_lt hA hD hu0.le hlt
      change u * Q (x m) < x m * Q u at hh
      rw [hroot, mul_zero] at hh
      exact neg_of_mul_neg_right hh hu0.le
    have hsub₁ : Icc 0 r ⊆ Ici 0 := fun _ hm => hm.1
    have hsub₂ : Ici r ⊆ Ici 0 := Ici_subset_Ici.mpr hr.le
    have hi₁ : interior (Icc 0 r) ⊆ Ici 0 := interior_subset.trans hsub₁
    have hi₂ : interior (Ici r) ⊆ Ici 0 := interior_subset.trans hsub₂
    have hmono : StrictMonoOn L (Icc 0 r) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (hC.mono hsub₁)
        (fun m hm => (hder (hi₁ hm)).mono hi₁) ?_
      intro m hm
      rw [interior_Icc] at hm
      exact div_pos (hbefore hm.1.le hm.2) (hden hm.1.le)
    have hanti : StrictAntiOn L (Ici r) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _) (hC.mono hsub₂)
        (fun m hm => (hder (hi₂ hm)).mono hi₂) ?_
      intro m hm
      rw [interior_Ici] at hm
      exact div_neg_of_neg_of_pos (hafter hm) (hden (hr.trans hm).le)
    have hstrict {m : ℝ} (hm : m ∈ Ici (0 : ℝ)) (hne : m ≠ r) : L m < L r := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hmono ⟨hm, h.le⟩ ⟨hr.le, le_rfl⟩ h
      · exact hanti le_rfl h.le h
    refine ⟨r, hr, ?_, hmono, hanti, ?_⟩
    · intro m hm
      constructor
      · intro he
        rcases lt_trichotomy m r with h | h | h
        · exact ((hbefore hm h).ne' he).elim
        · exact h
        · exact ((hafter h).ne he).elim
      · rintro rfl
        change Q (x r) = 0
        rw [hxr, hroot]
    · intro m hm
      constructor
      · intro hmax
        by_contra hne
        exact (not_le_of_gt (hstrict hm hne)) (hmax hr')
      · rintro rfl
        intro t ht
        by_cases h : t = r
        · exact le_of_eq (congrArg L h)
        · exact (hstrict ht h).le

/-- Centering the prior at the sample mean gives a strictly increasing leave one out score. -/
theorem conjLooScore_strictMonoOn_of_eq_mean {s : ℝ} (hs : 0 < s) (hn : 2 ≤ Fintype.card ι)
    (y : ι → ℝ) :
    StrictMonoOn (conjLooScore s (MetaAnalysis.regMean y) y) (Ici 0) := by
  have h := conjLooScore_monotonicity hs hn (MetaAnalysis.regMean y) y
  dsimp only at h
  have hn0 : (0 : ℝ) < Fintype.card ι := by linarith [card_sub_one_pos hn]
  have hq : 0 ≤ conjLooSlopeNumerator (Fintype.card ι) (withinSS y)
      (Fintype.card ι * (MetaAnalysis.regMean y - MetaAnalysis.regMean y) ^ 2) s 1 := by
    have he : (Fintype.card ι : ℝ) - 1 + 1 = Fintype.card ι := by ring
    simp only [conjLooSlopeNumerator, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero,
      zero_mul, sub_zero, he]
    exact add_nonneg (withinSS_nonneg y) (mul_pos hs hn0).le
  rw [ite_eq_left hq] at h
  exact h.1

/-- A flat prior never maximizes the fixed data leave one out score for finite prior mean. -/
theorem conjLooScore_zero_not_max {s : ℝ} (hs : 0 < s) (hn : 2 ≤ Fintype.card ι)
    (μ0 : ℝ) (y : ι → ℝ) :
    ¬ IsMaxOn (conjLooScore s μ0 y) (Ici 0) 0 := by
  have h := conjLooScore_monotonicity hs hn μ0 y
  dsimp only at h
  split at h
  · exact h.2 0 le_rfl
  · obtain ⟨r, hr, -, -, -, hmax⟩ := h
    exact fun h0 => hr.ne' ((hmax 0 le_rfl).mp h0).symm

end CausalInference.NetworkMetaAnalysis
