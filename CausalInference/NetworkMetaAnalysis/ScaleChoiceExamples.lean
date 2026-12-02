/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ScaleChoice
public import CausalInference.NetworkMetaAnalysis.Consistency

/-!
# The choice of scale: worked instances

* **Two scales.** Pairs of trials with equal effects on one scale and different effects on the
  other (`rd_rr_example`, `rd_rrB_example`, `rr_or_example`, `rrB_or_example`,
  `rr_rrB_example`), and the mirror trials `1/10 → 3/10` and `7/10 → 9/10` with equal risk
  differences `1/5` and equal odds ratios `27/7` (`rd_or_mirror_example`); a third control risk
  breaks the equality (`rd_or_third_example`).
* **Ranges.** `ranges_example`.
* **Recoding.** `recoding_example`: two trials with risk ratio `2` whose recoded risk ratios are
  `8/9` and `3/4`.
* **Direction of the two risk ratios.** `box_example`: event risks `6/100` and `3/100` give
  `RR(H) = 1/2` and `RR(B) = 97/94 > 1`, both favoring the treatment.
* **Absolute benefit.** `riskOfOddsRatio_sub_ne_printed` (eq. (2a) of Deeks 2002 as printed
  gives `-3/4` where the increase in risk is `1/4`), `oddsRatioBenefit_example` (the greatest
  decrease in risk for `OR = 1/4` is `1/3`, at control risk `2/3`).
* **Consistency.** `consistency_scale_example`: a triangle of trials, at different control
  risks, consistent on the log odds scale and not on the risk difference scale;
  `consistency_same_risks_example`: trials sharing the arm risks are consistent on both scales
  with nonzero effects, so consistency on two scales does not force the effects to vanish.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

namespace ScaleChoiceExamples

open EffectMeasure

/-! ### Two scales -/

/-- Equal risk differences `1/10`, risk ratios `2` and `3/2`. -/
theorem rd_rr_example :
    riskDiff (2 / 10) (1 / 10) = riskDiff (3 / 10) (1 / 5) ∧
      riskRatio (2 / 10) (1 / 10) = 2 ∧ riskRatio (3 / 10) (1 / 5) = 3 / 2 := by
  norm_num [riskDiff, riskRatio]

/-- Equal risk differences `1/10`, risk ratios of the complementary event `8/9` and `7/8`. -/
theorem rd_rrB_example :
    riskDiff (2 / 10) (1 / 10) = riskDiff (3 / 10) (1 / 5) ∧
      riskRatio (1 - 2 / 10) (1 - 1 / 10) = 8 / 9 ∧ riskRatio (1 - 3 / 10) (1 - 1 / 5) = 7 / 8 := by
  norm_num [riskDiff, riskRatio]

/-- Equal risk ratios `2`, odds ratios `9/4` and `8/3`. -/
theorem rr_or_example :
    riskRatio (1 / 5) (1 / 10) = riskRatio (2 / 5) (1 / 5) ∧
      oddsRatio (1 / 5) (1 / 10) = 9 / 4 ∧ oddsRatio (2 / 5) (1 / 5) = 8 / 3 := by
  norm_num [riskRatio, oddsRatio, odds]

/-- Equal risk ratios of the complementary event `1/2`, odds ratios `6` and `8/3`. -/
theorem rrB_or_example :
    riskRatio (1 - 3 / 5) (1 - 1 / 5) = riskRatio (1 - 4 / 5) (1 - 3 / 5) ∧
      oddsRatio (3 / 5) (1 / 5) = 6 ∧ oddsRatio (4 / 5) (3 / 5) = 8 / 3 := by
  norm_num [riskRatio, oddsRatio, odds]

/-- Equal risk ratios `2`, risk ratios of the complementary event `8/9` and `3/4`. -/
theorem rr_rrB_example :
    riskRatio (1 / 5) (1 / 10) = riskRatio (2 / 5) (1 / 5) ∧
      riskRatio (1 - 1 / 5) (1 - 1 / 10) = 8 / 9 ∧ riskRatio (1 - 2 / 5) (1 - 1 / 5) = 3 / 4 := by
  norm_num [riskRatio]

/-- **The mirror trials** (`oddsRatio_eq_iff_of_riskDiff_eq`): `1/10 → 3/10` and `7/10 → 9/10`
have the risk difference `1/5` and the odds ratio `27/7`, with an effect and different control
risks. -/
theorem rd_or_mirror_example :
    riskDiff (3 / 10) (1 / 10) = riskDiff (9 / 10) (7 / 10) ∧
      oddsRatio (3 / 10) (1 / 10) = 27 / 7 ∧ oddsRatio (9 / 10) (7 / 10) = 27 / 7 ∧
      (3 / 10 : ℝ) ≠ 1 / 10 ∧ (1 / 10 : ℝ) ≠ 7 / 10 := by
  have hd : riskDiff (3 / 10 : ℝ) (1 / 10) = riskDiff (9 / 10) (7 / 10) := by
    norm_num [riskDiff]
  have ho := (oddsRatio_eq_iff_of_riskDiff_eq (p := 1 / 10) (q := 7 / 10) (p' := 3 / 10)
    (q' := 9 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hd).2 (Or.inr (Or.inr (by norm_num)))
  refine ⟨hd, ?_, ?_, by norm_num, by norm_num⟩
  · norm_num [oddsRatio, odds]
  · rw [← ho]; norm_num [oddsRatio, odds]

/-- **A third control risk breaks the equality** (`riskDiff_oddsRatio_const_three`): the trial
`1/5 → 2/5` has the risk difference `1/5` and the odds ratio `8/3 ≠ 27/7`. -/
theorem rd_or_third_example :
    riskDiff (2 / 5) (1 / 5) = riskDiff (3 / 10) (1 / 10) ∧ oddsRatio (2 / 5) (1 / 5) = 8 / 3 ∧
      (8 / 3 : ℝ) ≠ 27 / 7 := by
  norm_num [riskDiff, oddsRatio, odds]

/-- With no effect the hypotheses of `riskDiff_oddsRatio_const_three` hold at three distinct
control risks, and its conclusion is the absence of an effect. -/
theorem rd_or_three_null_example : (1 / 5 : ℝ) = 1 / 5 :=
  riskDiff_oddsRatio_const_three (q := 2 / 5) (q' := 2 / 5) (r := 3 / 5) (r' := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [riskDiff]) (by norm_num [riskDiff]) (by norm_num [oddsRatio, odds])
    (by norm_num [oddsRatio, odds])

/-! ### Ranges and recoding -/

/-- **Ranges**: the risk difference `1/5` at control risk `9/10` and the risk ratio `2` at `3/4`
give `11/10` and `3/2`; the bound `RR(H) < 1 / p` fails there; the odds ratio `3` and the hazard
ratio `2` at control risk `1/2` give `3/4`. -/
theorem ranges_example :
    (9 / 10 : ℝ) + 1 / 5 ∉ Set.Ioo (0 : ℝ) 1 ∧ (2 : ℝ) * (3 / 4) ∉ Set.Ioo (0 : ℝ) 1 ∧
      ¬ ((2 : ℝ) < 1 / (3 / 4)) ∧ riskOfOddsRatio 3 (1 / 2) = 3 / 4 ∧
      riskOfOddsRatio 3 (1 / 2) ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 - (1 - (1 / 2 : ℝ)) ^ (2 : ℝ) = 3 / 4 ∧
      1 - (1 - (1 / 2 : ℝ)) ^ (2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hr : (1 - (1 / 2 : ℝ)) ^ (2 : ℝ) = 1 / 4 := by
    rw [Real.rpow_two]; norm_num
  refine ⟨fun h => by norm_num at h, fun h => by norm_num at h,
    by rw [← mul_lt_one_iff_lt_inv (by norm_num)]; norm_num, by norm_num [riskOfOddsRatio],
    riskOfOddsRatio_mem_Ioo (by norm_num) ⟨by norm_num, by norm_num⟩, by rw [hr]; norm_num,
    one_sub_rpow_mem_Ioo (by norm_num) ⟨by norm_num, by norm_num⟩⟩

/-- **Recoding the event**: the trials `1/10 → 1/5` and `1/5 → 2/5` both have risk ratio `2`,
while their recoded risk ratios are `8/9` and `3/4`; the risk difference `1/10` becomes `-1/10`
and the log odds ratio changes sign. -/
theorem recoding_example :
    riskRatio (1 / 5) (1 / 10) = 2 ∧ riskRatio (2 / 5) (1 / 5) = 2 ∧
      riskRatio (1 - 1 / 5) (1 - 1 / 10) = 8 / 9 ∧ riskRatio (1 - 2 / 5) (1 - 1 / 5) = 3 / 4 ∧
      riskDiff (1 - 1 / 5) (1 - 1 / 10) = -(1 / 10) ∧
      Real.log (oddsRatio (1 - 1 / 5) (1 - 1 / 10)) = -Real.log (oddsRatio (1 / 5) (1 / 10)) := by
  refine ⟨by norm_num [riskRatio], by norm_num [riskRatio], by norm_num [riskRatio],
    by norm_num [riskRatio], ?_, log_oddsRatio_one_sub (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩
  rw [riskDiff_one_sub]; norm_num [riskDiff]

/-- **The two risk ratios agree on the direction**
(`riskRatio_lt_one_iff_one_lt_riskRatio_one_sub`): event risks `6/100` (control) and `3/100`
(treated) give `RR(H) = 1/2` and `RR(B) = 97/94 > 1`; both favor the treatment. -/
theorem box_example :
    riskRatio (3 / 100) (6 / 100) = 1 / 2 ∧ riskRatio (1 - 3 / 100) (1 - 6 / 100) = 97 / 94 ∧
      (riskRatio (3 / 100) (6 / 100) < 1 ↔ 1 < riskRatio (1 - 3 / 100) (1 - 6 / 100)) := by
  refine ⟨by norm_num [riskRatio], by norm_num [riskRatio],
    riskRatio_lt_one_iff_one_lt_riskRatio_one_sub (by norm_num) (by norm_num)⟩

/-! ### Absolute benefit -/

/-- **Eq. (2a) of Deeks (2002) as printed has the wrong sign.** For the odds ratio `3` and
control risk `1/4` the increase in risk is `1/4` (`riskOfOddsRatio_sub_eq`), while the printed
formula `p (1 - p) (OR - 1) / (p (OR - 1) - 1)` gives `-3/4`. -/
theorem riskOfOddsRatio_sub_ne_printed :
    riskOfOddsRatio 3 (1 / 4) - 1 / 4 = 1 / 4 ∧
      (1 / 4 : ℝ) * (1 - 1 / 4) * (3 - 1) / (1 + 1 / 4 * (3 - 1)) = 1 / 4 ∧
      (1 / 4 : ℝ) * (1 - 1 / 4) * (3 - 1) / (1 / 4 * (3 - 1) - 1) = -3 / 4 := by
  refine ⟨by norm_num [riskOfOddsRatio], by norm_num, by norm_num⟩

/-- **The greatest decrease in risk** (`oddsRatioBenefit_le`) for the odds ratio `1/4` is `1/3`,
at the control risk `1 / (√(1/4) + 1) = 2/3`; at control risk `1/2` it is `3/10`. Both ends give
`0` (`oddsRatioBenefit_zero_one`). -/
theorem oddsRatioBenefit_example :
    oddsRatioBenefit (1 / 4) (2 / 3) = 1 / 3 ∧ oddsRatioBenefit (1 / 4) (1 / 2) = 3 / 10 ∧
      (∀ p, 0 ≤ p → p ≤ 1 → oddsRatioBenefit (1 / 4) p ≤ 1 / 3) ∧
      oddsRatioBenefit (1 / 4) 0 = 0 ∧ oddsRatioBenefit (1 / 4) 1 = 0 := by
  have hs : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmax := fun p (h0 : (0 : ℝ) ≤ p) (h1 : p ≤ 1) =>
    oddsRatioBenefit_le (ψ := 1 / 4) (by norm_num) (by norm_num) h0 h1
  have hv : oddsRatioBenefit (1 / 4) (2 / 3) = 1 / 3 := by
    norm_num [oddsRatioBenefit, riskOfOddsRatio]
  refine ⟨hv, by norm_num [oddsRatioBenefit, riskOfOddsRatio], fun p h0 h1 => ?_,
    (oddsRatioBenefit_zero_one (by norm_num)).1, (oddsRatioBenefit_zero_one (by norm_num)).2⟩
  have := (hmax p h0 h1).1
  rw [hs, show (1 : ℝ) / (1 / 2 + 1) = 2 / 3 by norm_num, hv] at this
  exact this

/-! ### Consistency depends on the scale -/

/-- The log odds ratio contrasts of the triangle: levels `0`, `log 2`, `log 4`. -/
noncomputable def logOrLevel : Fin 3 → ℝ := ![0, Real.log 2, Real.log 4]

/-- The risk difference contrasts of the triangle, with `d a b` the effect of `b` against `a`. -/
noncomputable def rdContrast : Fin 3 → Fin 3 → ℝ :=
  ![![0, 1 / 6, 3 / 10], ![-1 / 6, 0, 1 / 6], ![-3 / 10, -1 / 6, 0]]

/-- **Consistency on one scale and not on the other.** Trials of `a` against `b` at risks
`1/2 → 2/3`, of `a` against `c` at `1/5 → 1/2`, and of `b` against `c` at `1/3 → 1/2`. Their log
odds ratios `log 2`, `log 4`, `log 2` are the contrasts of the levels `(0, log 2, log 4)`, a
consistent family (`isConsistent_sub`); their risk differences `1/6`, `3/10`, `1/6` are not
consistent, since `1/6 + 1/6 ≠ 3/10`. -/
theorem consistency_scale_example :
    Real.log (oddsRatio (2 / 3) (1 / 2)) = logOrLevel 1 - logOrLevel 0 ∧
      Real.log (oddsRatio (1 / 2) (1 / 5)) = logOrLevel 2 - logOrLevel 0 ∧
      Real.log (oddsRatio (1 / 2) (1 / 3)) = logOrLevel 2 - logOrLevel 1 ∧
      IsConsistent (fun a b => logOrLevel b - logOrLevel a) ∧
      riskDiff (2 / 3) (1 / 2) = rdContrast 0 1 ∧ riskDiff (1 / 2) (1 / 5) = rdContrast 0 2 ∧
      riskDiff (1 / 2) (1 / 3) = rdContrast 1 2 ∧ ¬ IsConsistent rdContrast := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  refine ⟨?_, ?_, ?_, isConsistent_sub _, ?_, ?_, ?_, fun h => ?_⟩
  · norm_num [oddsRatio, odds, logOrLevel]
  · norm_num [oddsRatio, odds, logOrLevel]
  · norm_num [oddsRatio, odds, logOrLevel, h4]; ring
  · norm_num [riskDiff, rdContrast]
  · norm_num [riskDiff, rdContrast]
  · norm_num [riskDiff, rdContrast]
  · have := h 0 2 1
    norm_num [rdContrast] at this

/-- **Consistency on two scales with nonzero effects.** Trials that share the arm risks
`(1/2, 2/3, 4/5)` give contrasts consistent on the risk difference scale and on the log odds
scale, with nonzero effects: consistency on two scales needs different control risks to fail. -/
theorem consistency_same_risks_example :
    IsConsistent (fun a b => (![1 / 2, 2 / 3, 4 / 5] : Fin 3 → ℝ) b - ![1 / 2, 2 / 3, 4 / 5] a) ∧
      IsConsistent (fun a b => logit ((![1 / 2, 2 / 3, 4 / 5] : Fin 3 → ℝ) b) -
        logit (![1 / 2, 2 / 3, 4 / 5] a)) ∧
      (![1 / 2, 2 / 3, 4 / 5] : Fin 3 → ℝ) 1 - ![1 / 2, 2 / 3, 4 / 5] 0 ≠ 0 := by
  refine ⟨isConsistent_sub _, isConsistent_sub fun a => logit _, by norm_num⟩

end ScaleChoiceExamples

end NetworkMetaAnalysis

end CausalInference
