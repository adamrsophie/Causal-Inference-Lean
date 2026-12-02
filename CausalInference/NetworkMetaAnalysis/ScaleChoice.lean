/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Measures.OddsRatioLink
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The choice of scale for a binary outcome

A trial with control risk `p` and treated risk `p'` has a risk difference `p' - p`, a risk ratio
of the event `p' / p` (harm, `RR(H)`), a risk ratio of the complementary event
`(1 - p') / (1 - p)` (benefit, `RR(B)`) and an odds ratio (`EffectMeasure.riskDiff`,
`riskRatio`, `oddsRatio`). A model with a constant effect on one scale lets the effect on the
other scales vary with the control risk (Deeks 2002; Caldwell et al. 2012). This file proves
which pairs of scales can both be constant, the ranges of the constant effect models, the effect
of recoding the event, and the patterns of absolute benefit of Deeks (2002).

## Main results

* **Two constant scales.** For two trials with control risks `p`, `q` in `(0, 1)` and treated
  risks in `(0, 1)`, equal effects on two scales force no effect or equal control risks, for five
  of the six pairs: `riskDiff_riskRatio_const`, `riskDiff_riskRatioB_const`,
  `riskRatio_oddsRatio_const`, `riskRatioB_oddsRatio_const`, `riskRatio_riskRatioB_const`.
  For the risk difference and the odds ratio this is false: with equal risk differences the odds
  ratios are equal exactly when there is no effect, the control risks are equal, or the trials
  are mirror images, `p' + q = 1` (`oddsRatio_eq_iff_of_riskDiff_eq`); three distinct control
  risks force no effect (`riskDiff_oddsRatio_const_three`).
* **Ranges.** A constant risk difference `δ ≠ 0` gives an impossible risk at some control risk
  (`exists_not_mem_Ioo_add`); a constant `RR(H) > 1` too (`exists_not_mem_Ioo_mul`), and the
  treated risk is a risk exactly when `RR(H) ≤ 1 / p` (`mul_lt_one_iff_lt_inv`); a constant
  `RR(H) ≤ 1` never does (`mul_mem_Ioo_of_le_one`), and the same for `RR(B)` on the complement;
  a constant odds ratio (`riskOfOddsRatio_mem_Ioo`) and a constant hazard ratio
  (`one_sub_rpow_mem_Ioo`) never do.
* **Recoding the event.** The risk difference changes sign (`riskDiff_one_sub`), the odds ratio
  is inverted (`oddsRatio_one_sub` of `Measures`) so the log odds ratio changes sign
  (`log_oddsRatio_one_sub`); the risk ratio is not a function of the risk ratio of the recoded
  event (`riskRatio_one_sub_not_determined` of `Measures`). The two risk ratios always agree on
  the direction of the effect (`riskRatio_lt_one_iff_one_lt_riskRatio_one_sub`).
* **Absolute benefit.** `oddsRatioBenefit_eq` (the decrease in risk under a constant odds ratio,
  Deeks 2002, eq. (1a)), `riskOfOddsRatio_sub_eq` (the increase in risk under a constant odds
  ratio; eq. (2a) of Deeks 2002 has the denominator `p (OR - 1) - 1`, the negative of the
  correct `1 + p (OR - 1)`), `oddsRatioBenefit_le` (for `OR < 1` the decrease is greatest at
  `p = 1 / (√OR + 1)`, with value `(1 - √OR) / (1 + √OR)`), and the linear patterns of the risk
  ratios `riskRatio_benefit_eq`.

## References

* J. J. Deeks, *Issues in the selection of a summary statistic for meta-analysis of clinical
  trials with binary outcomes*, Statistics in Medicine 21 (2002).
* D. M. Caldwell, N. J. Welton, S. Dias and A. E. Ades, *Selecting the best scale for measuring
  treatment effect in a network meta-analysis: a case study in childhood nocturnal enuresis*,
  Research Synthesis Methods 3 (2012).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open EffectMeasure

/-! ### Two scales with a constant effect -/

section TwoScales

variable {p p' q q' : ℝ}

/-- **Risk difference and risk ratio.** Equal risk differences and equal risk ratios in two
trials with positive control risks force no effect or equal control risks. -/
theorem riskDiff_riskRatio_const (hp : 0 < p) (hq : 0 < q)
    (hd : riskDiff p' p = riskDiff q' q) (hr : riskRatio p' p = riskRatio q' q) :
    (p' = p ∧ q' = q) ∨ p = q := by
  unfold riskDiff at hd
  unfold riskRatio at hr
  set ρ := p' / p with hρ
  have h1 : p' = ρ * p := by rw [hρ]; field_simp
  have h2 : q' = ρ * q := by rw [hr]; field_simp
  have : (ρ - 1) * (p - q) = 0 := by rw [h1, h2] at hd; linarith
  rcases mul_eq_zero.1 this with h | h
  · have hρ1 : ρ = 1 := by linarith
    left; rw [h1, h2, hρ1, one_mul, one_mul]; exact ⟨rfl, rfl⟩
  · right; linarith

/-- **Risk difference and risk ratio of the complementary event** (`RR(B)`). -/
theorem riskDiff_riskRatioB_const (hp : p < 1) (hq : q < 1)
    (hd : riskDiff p' p = riskDiff q' q)
    (hr : riskRatio (1 - p') (1 - p) = riskRatio (1 - q') (1 - q)) :
    (p' = p ∧ q' = q) ∨ p = q := by
  have hd' : riskDiff (1 - p') (1 - p) = riskDiff (1 - q') (1 - q) := by
    unfold riskDiff at hd ⊢; linarith
  rcases riskDiff_riskRatio_const (by linarith) (by linarith) hd' hr with ⟨h1, h2⟩ | h
  · left; constructor <;> linarith
  · right; linarith

/-- **Risk ratio and odds ratio.** For risks in `(0, 1)`, equal risk ratios and equal odds ratios
force no effect or equal control risks. -/
theorem riskRatio_oddsRatio_const (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hp'0 : 0 < p') (hp'1 : p' < 1) (hq'1 : q' < 1)
    (hr : riskRatio p' p = riskRatio q' q) (ho : oddsRatio p' p = oddsRatio q' q) :
    (p' = p ∧ q' = q) ∨ p = q := by
  unfold riskRatio at hr
  rw [oddsRatio_eq_cross hp'1 hp0 hp1, oddsRatio_eq_cross hq'1 hq0 hq1,
    div_eq_div_iff (by nlinarith) (by nlinarith)] at ho
  set ρ := p' / p with hρ
  have hρ0 : 0 < ρ := div_pos hp'0 hp0
  have h1 : p' = ρ * p := by rw [hρ]; field_simp
  have h2 : q' = ρ * q := by rw [hr]; field_simp
  rw [h1, h2] at ho
  have : ρ * p * q * ((ρ - 1) * (p - q)) = 0 := by linear_combination ho
  rcases mul_eq_zero.1 this with h | h
  · exfalso; have : 0 < ρ * p * q := by positivity
    linarith
  rcases mul_eq_zero.1 h with h | h
  · left; have : ρ = 1 := by linarith
    rw [h1, h2, this, one_mul, one_mul]; exact ⟨rfl, rfl⟩
  · right; linarith

/-- **Risk ratio of the complementary event and odds ratio**, by recoding the event
(`oddsRatio_one_sub`). -/
theorem riskRatioB_oddsRatio_const (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hp'0 : 0 < p') (hp'1 : p' < 1) (hq'0 : 0 < q') (hq'1 : q' < 1)
    (hr : riskRatio (1 - p') (1 - p) = riskRatio (1 - q') (1 - q))
    (ho : oddsRatio p' p = oddsRatio q' q) :
    (p' = p ∧ q' = q) ∨ p = q := by
  have ho' : oddsRatio (1 - p') (1 - p) = oddsRatio (1 - q') (1 - q) := by
    rw [oddsRatio_one_sub hp'0 hp'1 hp0 hp1, oddsRatio_one_sub hq'0 hq'1 hq0 hq1, ho]
  rcases riskRatio_oddsRatio_const (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) hr ho' with ⟨h1, h2⟩ | h
  · left; constructor <;> linarith
  · right; linarith

/-- **The two risk ratios.** For control risks in `(0, 1)`, equal `RR(H)` and equal `RR(B)` force
no effect or equal control risks. -/
theorem riskRatio_riskRatioB_const (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hr : riskRatio p' p = riskRatio q' q)
    (hb : riskRatio (1 - p') (1 - p) = riskRatio (1 - q') (1 - q)) :
    (p' = p ∧ q' = q) ∨ p = q := by
  unfold riskRatio at hr hb
  set ρ := p' / p with hρ
  set σ := (1 - p') / (1 - p) with hσ
  have h1 : p' = ρ * p := by rw [hρ]; field_simp
  have h2 : q' = ρ * q := by rw [hr]; field_simp
  have h3 : 1 - p' = σ * (1 - p) := by rw [hσ]; field_simp [show (1 - p) ≠ 0 by linarith]
  have h4 : 1 - q' = σ * (1 - q) := by rw [hb]; field_simp [show (1 - q) ≠ 0 by linarith]
  have : (ρ - σ) * (p - q) = 0 := by rw [h1] at h3; rw [h2] at h4; linear_combination h4 - h3
  rcases mul_eq_zero.1 this with h | h
  · have hρσ : ρ = σ := by linarith
    have hρ1 : ρ = 1 := by
      rw [h1, ← hρσ] at h3
      have : (1 - ρ) * 1 = 0 := by linear_combination h3
      linarith
    left; rw [h1, h2, hρ1, one_mul, one_mul]; exact ⟨rfl, rfl⟩
  · right; linarith

/-- **Risk difference and odds ratio: the mirror trials.** For risks in `(0, 1)` and equal risk
differences, the odds ratios are equal exactly when there is no effect, the control risks are
equal, or the second trial is the mirror image of the first, `q = 1 - p'` (and then
`q' = 1 - p`). The claim that equal risk differences and equal odds ratios force no effect or
equal control risks is therefore false. -/
theorem oddsRatio_eq_iff_of_riskDiff_eq (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hp'1 : p' < 1) (hq'1 : q' < 1) (hd : riskDiff p' p = riskDiff q' q) :
    oddsRatio p' p = oddsRatio q' q ↔ p' = p ∨ p = q ∨ p' + q = 1 := by
  unfold riskDiff at hd
  have hq' : q' = q + p' - p := by linarith
  rw [oddsRatio_eq_cross hp'1 hp0 hp1, oddsRatio_eq_cross hq'1 hq0 hq1,
    div_eq_div_iff (by nlinarith) (by nlinarith), hq']
  have key : p' * (1 - p) * (q * (1 - (q + p' - p))) - (q + p' - p) * (1 - q) * (p * (1 - p')) =
      (p' - p) * (p - q) * (p' + q - 1) := by ring
  rw [← sub_eq_zero, key, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero,
    or_assoc]

/-- **Three distinct control risks force no effect.** If three trials with distinct control risks
in `(0, 1)` and treated risks in `(0, 1)` have equal risk differences and equal odds ratios,
there is no effect. -/
theorem riskDiff_oddsRatio_const_three {r r' : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hr0 : 0 < r) (hr1 : r < 1) (hp'1 : p' < 1) (hq'1 : q' < 1) (hr'1 : r' < 1)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hd1 : riskDiff p' p = riskDiff q' q) (hd2 : riskDiff p' p = riskDiff r' r)
    (ho1 : oddsRatio p' p = oddsRatio q' q) (ho2 : oddsRatio p' p = oddsRatio r' r) :
    p' = p := by
  rcases (oddsRatio_eq_iff_of_riskDiff_eq hp0 hp1 hq0 hq1 hp'1 hq'1 hd1).1 ho1 with h | h | h1
  · exact h
  · exact absurd h hpq
  rcases (oddsRatio_eq_iff_of_riskDiff_eq hp0 hp1 hr0 hr1 hp'1 hr'1 hd2).1 ho2 with h | h | h2
  · exact h
  · exact absurd h hpr
  · exact absurd (by linarith) hqr

end TwoScales

/-! ### Ranges of the constant effect models -/

section Ranges

/-- **A constant risk difference leaves the risks** for some control risk: for `δ ≠ 0` there is
`p ∈ (0, 1)` with `p + δ ∉ (0, 1)`. -/
theorem exists_not_mem_Ioo_add {δ : ℝ} (hδ : δ ≠ 0) :
    ∃ p ∈ Set.Ioo (0 : ℝ) 1, p + δ ∉ Set.Ioo 0 1 := by
  rcases lt_or_gt_of_ne hδ with h | h
  · by_cases h1 : -δ < 1
    · refine ⟨-δ / 2, ⟨by linarith, by linarith⟩, fun hm => ?_⟩
      have := hm.1; linarith
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun hm => ?_⟩
      have := hm.1; linarith
  · by_cases h1 : δ < 1
    · refine ⟨1 - δ / 2, ⟨by linarith, by linarith⟩, fun hm => ?_⟩
      have := hm.2; linarith
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun hm => ?_⟩
      have := hm.2; linarith

/-- **A constant risk ratio above `1` leaves the risks** for some control risk. -/
theorem exists_not_mem_Ioo_mul {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ p ∈ Set.Ioo (0 : ℝ) 1, ρ * p ∉ Set.Ioo 0 1 := by
  refine ⟨1 / ρ + (1 - 1 / ρ) / 2, ⟨?_, ?_⟩, fun hm => ?_⟩
  · have : 0 < 1 / ρ := by positivity
    have : 1 / ρ < 1 := by rw [div_lt_one (by linarith)]; exact hρ
    linarith
  · have : 1 / ρ < 1 := by rw [div_lt_one (by linarith)]; exact hρ
    linarith
  · have h2 := hm.2
    have : 1 / ρ < 1 := by rw [div_lt_one (by linarith)]; exact hρ
    have : ρ * (1 / ρ) = 1 := by field_simp
    nlinarith

/-- The treated risk `ρ p` of a constant risk ratio is below `1` exactly when `ρ < 1 / p`. -/
theorem mul_lt_one_iff_lt_inv {ρ p : ℝ} (hp : 0 < p) : ρ * p < 1 ↔ ρ < 1 / p := by
  rw [lt_div_iff₀ hp]

/-- **A constant risk ratio at most `1` never leaves the risks.** -/
theorem mul_mem_Ioo_of_le_one {ρ p : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ρ * p ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨mul_pos hρ0 hp.1, by nlinarith [hp.1, hp.2]⟩

/-- **A constant odds ratio never leaves the risks.** -/
theorem riskOfOddsRatio_mem_Ioo {ψ p : ℝ} (hψ : 0 < ψ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    riskOfOddsRatio ψ p ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨riskOfOddsRatio_pos hψ hp.1 hp.2.le, riskOfOddsRatio_lt_one hψ hp.1.le hp.2⟩

/-- **A constant hazard ratio never leaves the risks**: for `h > 0`, the treated risk
`1 - (1 - p) ^ h` of a control risk `p ∈ (0, 1)` lies in `(0, 1)`. -/
theorem one_sub_rpow_mem_Ioo {h p : ℝ} (hh : 0 < h) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    1 - (1 - p) ^ h ∈ Set.Ioo (0 : ℝ) 1 := by
  have h0 : 0 < 1 - p := by linarith [hp.2]
  have h1 : 1 - p < 1 := by linarith [hp.1]
  refine ⟨by linarith [Real.rpow_lt_one h0.le h1 hh], by linarith [Real.rpow_pos_of_pos h0 h]⟩

end Ranges

/-! ### Recoding the event -/

/-- Recoding the event changes the sign of the risk difference. -/
theorem riskDiff_one_sub (p₁ p₀ : ℝ) : riskDiff (1 - p₁) (1 - p₀) = -riskDiff p₁ p₀ := by
  unfold riskDiff; ring

/-- Recoding the event changes the sign of the log odds ratio. -/
theorem log_oddsRatio_one_sub {p₁ p₀ : ℝ} (h₁0 : 0 < p₁) (h₁1 : p₁ < 1) (h₀0 : 0 < p₀)
    (h₀1 : p₀ < 1) : Real.log (oddsRatio (1 - p₁) (1 - p₀)) = -Real.log (oddsRatio p₁ p₀) := by
  rw [oddsRatio_one_sub h₁0 h₁1 h₀0 h₀1, Real.log_inv]

/-- **The two risk ratios agree on the direction.** For control risk in `(0, 1)` and `p₁ < 1`,
the treatment lowers the risk of the event (`RR(H) < 1`) exactly when it raises the chance of the
complementary event (`RR(B) > 1`). -/
theorem riskRatio_lt_one_iff_one_lt_riskRatio_one_sub {p₁ p₀ : ℝ} (h₀0 : 0 < p₀) (h₀1 : p₀ < 1) :
    riskRatio p₁ p₀ < 1 ↔ 1 < riskRatio (1 - p₁) (1 - p₀) := by
  rw [riskRatio_lt_one_iff h₀0, one_lt_riskRatio_iff (by linarith)]
  unfold riskDiff
  constructor <;> intro h <;> linarith

/-! ### Absolute benefit -/

section Benefit

/-- The **decrease in risk** under a constant odds ratio `ψ` at control risk `p`. -/
noncomputable def oddsRatioBenefit (ψ p : ℝ) : ℝ := p - riskOfOddsRatio ψ p

/-- **Deeks (2002), eq. (1a)**: the decrease in risk under a constant odds ratio is
`p (1 - p) (1 - ψ) / (1 - p (1 - ψ))`. -/
theorem oddsRatioBenefit_eq {ψ p : ℝ} (hψ : 0 < ψ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    oddsRatioBenefit ψ p = p * (1 - p) * (1 - ψ) / (1 - p * (1 - ψ)) := by
  have hD := riskOfOddsRatio_denom_pos hψ hp0 hp1
  rw [oddsRatioBenefit, riskOfOddsRatio, show 1 - p * (1 - ψ) = 1 + (ψ - 1) * p by ring,
    eq_div_iff hD.ne', sub_mul, div_mul_cancel₀ _ hD.ne']
  ring

/-- **The increase in risk under a constant odds ratio** is
`p (1 - p) (ψ - 1) / (1 + p (ψ - 1))`. Eq. (2a) of Deeks (2002) prints the denominator as
`p (ψ - 1) - 1`, the negative of this one; `riskOfOddsRatio_sub_ne_printed` in
`ScaleChoiceExamples.lean` gives a numeric case. -/
theorem riskOfOddsRatio_sub_eq {ψ p : ℝ} (hψ : 0 < ψ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    riskOfOddsRatio ψ p - p = p * (1 - p) * (ψ - 1) / (1 + p * (ψ - 1)) := by
  have hD := riskOfOddsRatio_denom_pos hψ hp0 hp1
  rw [riskOfOddsRatio, show 1 + p * (ψ - 1) = 1 + (ψ - 1) * p by ring,
    eq_div_iff hD.ne', sub_mul, div_mul_cancel₀ _ hD.ne']
  ring

/-- **The decrease in risk vanishes at the ends** of the range of control risks. -/
theorem oddsRatioBenefit_zero_one {ψ : ℝ} (hψ : 0 < ψ) :
    oddsRatioBenefit ψ 0 = 0 ∧ oddsRatioBenefit ψ 1 = 0 := by
  refine ⟨by simp [oddsRatioBenefit, riskOfOddsRatio], ?_⟩
  simp [oddsRatioBenefit, riskOfOddsRatio, hψ.ne']

/-- **The greatest decrease in risk** (Deeks 2002). For `0 < ψ < 1` the decrease in risk under a
constant odds ratio is greatest at the control risk `1 / (√ψ + 1)`, where it is
`(1 - √ψ) / (1 + √ψ)`. -/
theorem oddsRatioBenefit_le {ψ p : ℝ} (hψ0 : 0 < ψ) (hψ1 : ψ < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    oddsRatioBenefit ψ p ≤ oddsRatioBenefit ψ (1 / (Real.sqrt ψ + 1)) ∧
      oddsRatioBenefit ψ (1 / (Real.sqrt ψ + 1)) = (1 - Real.sqrt ψ) / (1 + Real.sqrt ψ) := by
  set s := Real.sqrt ψ with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hψ0
  have hss : s * s = ψ := Real.mul_self_sqrt hψ0.le
  have hs1 : s < 1 := by nlinarith
  have hm0 : (0 : ℝ) ≤ 1 / (s + 1) := by positivity
  have hm1 : 1 / (s + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hval : oddsRatioBenefit ψ (1 / (s + 1)) = (1 - s) / (1 + s) := by
    have hs' : s ≠ 0 := hs0.ne'
    have hs1' : s + 1 ≠ 0 := by linarith
    have e1 : 1 - 1 / (s + 1) * (1 - s * s) = s := by field_simp; ring
    have e2 : 1 / (s + 1) * (1 - 1 / (s + 1)) * (1 - s * s) = s * (1 - s) / (s + 1) := by
      field_simp; ring
    rw [oddsRatioBenefit_eq hψ0 hm0 hm1, ← hss, e1, e2, div_div, add_comm 1 s,
      mul_comm (s + 1) s, mul_div_mul_left _ _ hs']
  refine ⟨?_, hval⟩
  rw [hval, oddsRatioBenefit_eq hψ0 hp0 hp1, ← hss]
  have hD : 0 < 1 - p * (1 - s * s) := by nlinarith
  rw [div_le_div_iff₀ hD (by linarith)]
  nlinarith [sq_nonneg (1 - (1 + s) * p), mul_pos hs0 hs0, sq_nonneg s]

/-- **The linear patterns of the risk ratios** (Deeks 2002, eqs. (1c), (1d), (2c), (2d)): the
decrease in risk is `p (1 - ρ)` under a constant `RR(H) = ρ`, vanishing at `p = 0`, and
`(1 - p) (σ - 1)` under a constant `RR(B) = σ`, vanishing at `p = 1`. -/
theorem riskRatio_benefit_eq (ρ σ p : ℝ) :
    p - ρ * p = p * (1 - ρ) ∧ p - (1 - σ * (1 - p)) = (1 - p) * (σ - 1) := by
  constructor <;> ring

end Benefit

end NetworkMetaAnalysis

end CausalInference
