/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Measures.Aggregation

/-!
# Direction of effect measure modification across scales

Two strata with risks `p₁` (unexposed) and `p₂` (exposed) in stratum 1 and `p₃`, `p₄` in
stratum 2, all in `(0, 1)`. The stratum risk ratios, odds ratios and risk differences are
`riskRatio p₂ p₁`, `oddsRatio p₂ p₁`, `riskDiff p₂ p₁` and the same with `p₄`, `p₃`. Brumback
and Berg (2008) compare the directions in which the three measures change from stratum 1 to
stratum 2: through the ratio of risk ratios `k`, the ratio of odds ratios `q`, the ratio of risk
differences `m` and the change of risk differences `s`. Below the comparisons are stated
directly between the stratum measures, so that no ratio with a zero denominator is formed.

## Main results

* `modification_agree_of_unexposed_eq`, `modification_agree_of_exposed_eq`: when the two
  strata share the unexposed risk (or the exposed risk) the three measures change in the same
  direction.
* `modification_decrease_of_opposite_effects`: an effect that is harmful in stratum 1 and
  protective in stratum 2 decreases on all three scales.
* `oddsRatioChange_eq_div`: the ratio of odds ratios is the ratio of risk ratios divided by the
  ratio of the risk ratios of the complementary events, the relation (1) of Brumback and Berg.
* `riskRatio_mul_one_sub_lt_of_oddsRatio_lt`: if the odds ratio decreases while exposure does
  not lower the risk in stratum 2, then `k (1 - p₂) < 1`; `riskRatio_lt_of_oddsRatio_lt_of_le`
  and `half_lt_of_oddsRatio_lt_of_two_mul_le` give the rare outcome bound `k < 10/9` and the
  statement that the risk ratio cannot double unless `p₂ > 1/2`.
* `riskRatio_lt_iff_mul_riskDiff_lt_left`, `riskRatio_lt_iff_mul_riskDiff_lt_right`: the risk
  ratio increases iff `p₃ < m p₁` iff `p₄ < m p₂`.
* `riskRatio_lt_of_riskDiff_lt_conditions`: if the risk ratio increases and the risk difference
  decreases, then `p₄ < p₂` and `k p₃ < p₁`.
* `riskDiff_eq_of_oddsRatio`: `p₂ - p₁ = p₁ (1 - p₁) (t - 1) / (1 + (t - 1) p₁)` with `t` the
  stratum odds ratio.
* `riskDiff_lt_of_oddsRatio_lt_of_le`: if the odds ratio increases, `p₃ ≤ p₁` and
  `p₁ (1 - p₁) ≤ p₃ (1 - p₃)`, the risk difference increases; in particular
  (`riskDiff_lt_of_oddsRatio_lt_of_half_le`) when `1/2 ≤ p₃ ≤ p₁`.
* `riskDiff_lt_of_oddsRatio_lt_of_mul_le`: if the odds ratio increases and
  `p₁ (t - 1) ≤ p₃ (t q - 1)` with `p₃ < p₁`, the risk difference increases.
* `oddsRatio_lt_of_riskRatio_lt_of_riskDiff_lt`, `oddsRatio_lt_of_riskRatio_lt_of_riskDiff_lt'`:
  if `p₁ + p₄ ≤ 1` or `p₂ + p₃ ≤ 1`, the risk ratio and the risk difference cannot move together
  against the odds ratio; `oddsRatio_lt_of_lt_half` is the case of risks below `1/2`.
* `baseline_eq_of_riskRatio_eq_of_oddsRatio_eq`: a nonnull common risk ratio and a common odds
  ratio force a common unexposed risk.
* `riskDiff_eq_oddsRatio_eq_iff`: a nonnull common risk difference comes with a common odds ratio
  exactly when the unexposed risks agree or the strata are complementary (`p₁ + p₄ = 1`).

## References

* B. Brumback and A. Berg, On effect-measure modification: relationships among changes in the
  relative risk, odds ratio, and risk difference, *Statistics in Medicine* 27 (2008) 3453 to 3465.
* K. J. Rothman and S. Greenland, *Modern Epidemiology*, 2nd ed. (1998).
-/

@[expose] public section

namespace CausalInference

namespace EffectMeasure

/-! ### Common unexposed or exposed risk; opposite effects -/

/-- With a common unexposed risk `b ∈ (0, 1)` and exposed risks `x, y ∈ (0, 1)`, each of the
three measures is larger in the second stratum exactly when `x < y`. -/
theorem modification_agree_of_unexposed_eq {b x y : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hx1 : x < 1) (hy1 : y < 1) :
    (riskRatio x b < riskRatio y b ↔ x < y) ∧ (oddsRatio x b < oddsRatio y b ↔ x < y) ∧
      (riskDiff x b < riskDiff y b ↔ x < y) := by
  refine ⟨div_lt_div_iff_of_pos_right hb0, ?_, sub_lt_sub_iff_right b⟩
  unfold oddsRatio
  rw [div_lt_div_iff_of_pos_right (odds_pos hb0 hb1), odds_lt_odds_iff hx1 hy1]

/-- With a common exposed risk `c ∈ (0, 1)` and unexposed risks `x, y ∈ (0, 1)`, each of the
three measures is larger in the second stratum exactly when `y < x`. -/
theorem modification_agree_of_exposed_eq {c x y : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    (riskRatio c x < riskRatio c y ↔ y < x) ∧ (oddsRatio c x < oddsRatio c y ↔ y < x) ∧
      (riskDiff c x < riskDiff c y ↔ y < x) := by
  refine ⟨div_lt_div_iff_of_pos_left hc0 hx0 hy0, ?_, sub_lt_sub_iff_left c⟩
  unfold oddsRatio
  rw [div_lt_div_iff_of_pos_left (odds_pos hc0 hc1) (odds_pos hx0 hx1) (odds_pos hy0 hy1),
    odds_lt_odds_iff hy1 hx1]

/-- **Opposite effects.** If exposure raises the risk in stratum 1 and lowers it in stratum 2,
all three measures decrease from stratum 1 to stratum 2. -/
theorem modification_decrease_of_opposite_effects {p₁ p₂ p₃ p₄ : ℝ} (h₁0 : 0 < p₁)
    (h₂1 : p₂ < 1) (h₃1 : p₃ < 1) (h₄0 : 0 < p₄) (h12 : p₁ < p₂) (h43 : p₄ < p₃) :
    riskRatio p₄ p₃ < riskRatio p₂ p₁ ∧ oddsRatio p₄ p₃ < oddsRatio p₂ p₁ ∧
      riskDiff p₄ p₃ < riskDiff p₂ p₁ := by
  have h₃0 : 0 < p₃ := h₄0.trans h43
  have h₁1 : p₁ < 1 := h12.trans h₂1
  refine ⟨?_, ?_, ?_⟩
  · exact ((riskRatio_lt_one_iff h₃0).2 (sub_neg.2 h43)).trans
      ((one_lt_riskRatio_iff h₁0).2 (sub_pos.2 h12))
  · exact ((oddsRatio_lt_one_iff (h43.trans h₃1) h₃0 h₃1).2 (sub_neg.2 h43)).trans
      ((one_lt_oddsRatio_iff h₂1 h₁0 h₁1).2 (sub_pos.2 h12))
  · unfold riskDiff; linarith

/-! ### Risk ratio and odds ratio -/

/-- **Relation (1) of Brumback and Berg.** The ratio of the stratum odds ratios equals the ratio
of the stratum risk ratios divided by the ratio of the stratum risk ratios of the complementary
events: `q = k / k'` with `k' = ((1 - p₄)/(1 - p₃)) / ((1 - p₂)/(1 - p₁))`. -/
theorem oddsRatioChange_eq_div {p₁ p₂ p₃ p₄ : ℝ} (h₁0 : 0 < p₁) (h₁1 : p₁ < 1)
    (h₂0 : 0 < p₂) (h₂1 : p₂ < 1) (h₃0 : 0 < p₃) (h₃1 : p₃ < 1) (h₄0 : 0 < p₄) (h₄1 : p₄ < 1) :
    oddsRatio p₄ p₃ / oddsRatio p₂ p₁ = (riskRatio p₄ p₃ / riskRatio p₂ p₁) /
      (riskRatio (1 - p₄) (1 - p₃) / riskRatio (1 - p₂) (1 - p₁)) := by
  rw [oddsRatio_eq_cross h₄1 h₃0 h₃1, oddsRatio_eq_cross h₂1 h₁0 h₁1]
  unfold riskRatio
  have := sub_pos.2 h₁1
  have := sub_pos.2 h₂1
  have := sub_pos.2 h₃1
  have := sub_pos.2 h₄1
  field_simp

/-- **A decreasing odds ratio bounds the increase of the risk ratio.** If exposure does not
lower the risk in stratum 2 (`p₃ ≤ p₄`) and the odds ratio decreases from stratum 1 to stratum 2,
then the ratio of risk ratios `k` satisfies `k (1 - p₂) < 1 - p₁`, so `k < 1 / (1 - p₂)`. -/
theorem riskRatio_mul_one_sub_lt_of_oddsRatio_lt {p₁ p₂ p₃ p₄ : ℝ} (h₁0 : 0 < p₁)
    (h₁1 : p₁ < 1) (h₂0 : 0 < p₂) (h₂1 : p₂ < 1) (h₃0 : 0 < p₃) (h₄1 : p₄ < 1) (h34 : p₃ ≤ p₄)
    (hq : oddsRatio p₄ p₃ < oddsRatio p₂ p₁) :
    riskRatio p₄ p₃ * (1 - p₂) < riskRatio p₂ p₁ * (1 - p₁) := by
  have h₃1 : p₃ < 1 := lt_of_le_of_lt h34 h₄1
  rw [oddsRatio_eq_cross h₄1 h₃0 h₃1, oddsRatio_eq_cross h₂1 h₁0 h₁1,
    div_lt_div_iff₀ (by nlinarith) (by nlinarith)] at hq
  unfold riskRatio
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ h₃0 h₁0]
  have hA : 0 < 1 - p₁ := sub_pos.2 h₁1
  have hB : 0 < 1 - p₂ := sub_pos.2 h₂1
  have hC : 0 < 1 - p₄ := sub_pos.2 h₄1
  -- `p₄ p₁ (1 - p₂)(1 - p₃) < p₂ p₃ (1 - p₁)(1 - p₄) ≤ p₂ p₃ (1 - p₁)(1 - p₃)` up to `1 - p₁`
  have key : p₄ * p₁ * (1 - p₂) * (1 - p₃) < p₂ * p₃ * (1 - p₁) * (1 - p₃) := by
    have h1 : p₄ * p₁ * (1 - p₂) * (1 - p₃) < p₂ * p₃ * (1 - p₁) * (1 - p₄) := by nlinarith
    have h2 : p₂ * p₃ * (1 - p₁) * (1 - p₄) ≤ p₂ * p₃ * (1 - p₁) * (1 - p₃) := by
      have : 0 ≤ p₂ * p₃ * (1 - p₁) := by positivity
      nlinarith
    linarith
  have hC3 : 0 < 1 - p₃ := sub_pos.2 h₃1
  have key' : p₄ * p₁ * (1 - p₂) < p₂ * p₃ * (1 - p₁) := by
    by_contra h
    push Not at h
    nlinarith
  nlinarith [mul_pos h₁0 hA]

/-- **Rare outcomes.** If exposure does not lower the risk in stratum 2, the odds ratio
decreases, and `p₂ ≤ 1/10`, then the risk ratio increases by a factor less than `10/9`. -/
theorem riskRatio_lt_of_oddsRatio_lt_of_le {p₁ p₂ p₃ p₄ : ℝ} (h₁0 : 0 < p₁)
    (h₁1 : p₁ < 1) (h₂0 : 0 < p₂) (h₂1 : p₂ ≤ 1 / 10) (h₃0 : 0 < p₃) (h₄1 : p₄ < 1)
    (h34 : p₃ ≤ p₄) (hq : oddsRatio p₄ p₃ < oddsRatio p₂ p₁) :
    riskRatio p₄ p₃ < 10 / 9 * riskRatio p₂ p₁ := by
  have h := riskRatio_mul_one_sub_lt_of_oddsRatio_lt h₁0 h₁1 h₂0 (by linarith) h₃0 h₄1 h34 hq
  have hR : 0 < riskRatio p₂ p₁ := div_pos h₂0 h₁0
  have hR4 : 0 ≤ riskRatio p₄ p₃ := div_nonneg (by linarith) h₃0.le
  nlinarith

/-- **The risk ratio cannot double against a decreasing odds ratio unless `p₂ > 1/2`.** -/
theorem half_lt_of_oddsRatio_lt_of_two_mul_le {p₁ p₂ p₃ p₄ : ℝ} (h₁0 : 0 < p₁)
    (h₁1 : p₁ < 1) (h₂0 : 0 < p₂) (h₂1 : p₂ < 1) (h₃0 : 0 < p₃) (h₄1 : p₄ < 1)
    (h34 : p₃ ≤ p₄) (hq : oddsRatio p₄ p₃ < oddsRatio p₂ p₁)
    (hk : 2 * riskRatio p₂ p₁ ≤ riskRatio p₄ p₃) : 1 / 2 < p₂ := by
  have h := riskRatio_mul_one_sub_lt_of_oddsRatio_lt h₁0 h₁1 h₂0 h₂1 h₃0 h₄1 h34 hq
  have hR : 0 < riskRatio p₂ p₁ := div_pos h₂0 h₁0
  by_contra hc
  push Not at hc
  nlinarith

/-! ### Risk ratio and risk difference -/

/-- **The risk ratio increases iff `p₃ < m p₁`**, where `m` is the ratio of risk differences,
written here as `p₃ (p₂ - p₁) < (p₄ - p₃) p₁` (for `p₁ < p₂`). -/
theorem riskRatio_lt_iff_mul_riskDiff_lt_left {p₁ p₂ p₃ p₄ : ℝ} (h₁0 : 0 < p₁)
    (h₃0 : 0 < p₃) :
    riskRatio p₂ p₁ < riskRatio p₄ p₃ ↔ p₃ * riskDiff p₂ p₁ < riskDiff p₄ p₃ * p₁ := by
  unfold riskRatio riskDiff
  rw [div_lt_div_iff₀ h₁0 h₃0]
  constructor <;> intro h <;> nlinarith

/-- **The risk ratio increases iff `p₄ < m p₂`**, written as `p₄ (p₂ - p₁) < (p₄ - p₃) p₂`. -/
theorem riskRatio_lt_iff_mul_riskDiff_lt_right {p₁ p₂ p₃ p₄ : ℝ} (h₁0 : 0 < p₁)
    (h₃0 : 0 < p₃) :
    riskRatio p₂ p₁ < riskRatio p₄ p₃ ↔ p₄ * riskDiff p₂ p₁ < riskDiff p₄ p₃ * p₂ := by
  unfold riskRatio riskDiff
  rw [div_lt_div_iff₀ h₁0 h₃0]
  constructor <;> intro h <;> nlinarith

/-- **Risk ratio up, risk difference down.** If the risk ratio increases and the risk
difference decreases, then `p₄ < p₂` and `k p₃ < p₁`, written `RR₂ p₃ < RR₁ p₁`. -/
theorem riskRatio_lt_of_riskDiff_lt_conditions {p₁ p₂ p₃ p₄ : ℝ} (h₁0 : 0 < p₁)
    (h₃0 : 0 < p₃) (h₁2 : p₁ < p₂) (hk : riskRatio p₂ p₁ < riskRatio p₄ p₃)
    (hm : riskDiff p₄ p₃ < riskDiff p₂ p₁) :
    p₄ < p₂ ∧ riskRatio p₄ p₃ * p₃ < riskRatio p₂ p₁ * p₁ := by
  unfold riskRatio at hk ⊢
  unfold riskDiff at hm
  rw [div_lt_div_iff₀ h₁0 h₃0] at hk
  have h4 : p₄ < p₂ := by
    by_contra hc
    push Not at hc
    nlinarith
  refine ⟨h4, ?_⟩
  rw [div_mul_cancel₀ _ h₃0.ne', div_mul_cancel₀ _ h₁0.ne']
  exact h4

/-! ### Odds ratio and risk difference -/

/-- **The risk difference in terms of the odds ratio.** With `t = oddsRatio p₂ p₁`,
`p₂ - p₁ = p₁ (1 - p₁) (t - 1) / (1 + (t - 1) p₁)`. -/
theorem riskDiff_eq_of_oddsRatio {p₁ p₂ : ℝ} (h₁0 : 0 < p₁) (h₁1 : p₁ < 1) (h₂0 : 0 < p₂)
    (h₂1 : p₂ < 1) :
    riskDiff p₂ p₁ = p₁ * (1 - p₁) * (oddsRatio p₂ p₁ - 1) /
      (1 + (oddsRatio p₂ p₁ - 1) * p₁) := by
  have ht : 0 < oddsRatio p₂ p₁ := div_pos (odds_pos h₂0 h₂1) (odds_pos h₁0 h₁1)
  have hD := riskOfOddsRatio_denom_pos ht h₁0.le h₁1.le
  rw [eq_div_iff hD.ne', oddsRatio_eq_cross h₂1 h₁0 h₁1]
  unfold riskDiff
  have := sub_pos.2 h₁1
  have := sub_pos.2 h₂1
  field_simp
  ring

/-- `x ↦ c x / (1 + x p)` is increasing in `x ≥ 0` and decreasing in `p ≥ 0`. -/
private lemma mul_div_one_add_le {c x y p r : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hp : 0 ≤ p) (hrp : r ≤ p) (hr : 0 ≤ r) :
    c * x / (1 + x * p) ≤ c * y / (1 + y * r) := by
  rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
  have : 0 ≤ c * (y - x + x * y * (p - r)) := by
    apply mul_nonneg hc
    nlinarith [mul_nonneg hx (le_trans hx hxy)]
  nlinarith

/-- **A necessary condition for the odds ratio to increase while the risk difference
decreases.** If exposure raises the risk in both strata, the odds ratio increases, `p₃ ≤ p₁` and
`p₁ (1 - p₁) ≤ p₃ (1 - p₃)`, then the risk difference increases. -/
theorem riskDiff_lt_of_oddsRatio_lt_of_le {p₁ p₂ p₃ p₄ : ℝ} (h₁0 : 0 < p₁)
    (h₂1 : p₂ < 1) (h₃0 : 0 < p₃) (h₄1 : p₄ < 1) (h12 : p₁ < p₂) (h34 : p₃ < p₄)
    (hq : oddsRatio p₂ p₁ < oddsRatio p₄ p₃) (h31 : p₃ ≤ p₁)
    (hv : p₁ * (1 - p₁) ≤ p₃ * (1 - p₃)) : riskDiff p₂ p₁ < riskDiff p₄ p₃ := by
  have h₁1 : p₁ < 1 := h12.trans h₂1
  have h₃1 : p₃ < 1 := h34.trans h₄1
  have ht : 1 < oddsRatio p₂ p₁ := (one_lt_oddsRatio_iff h₂1 h₁0 h₁1).2 (sub_pos.2 h12)
  rw [riskDiff_eq_of_oddsRatio h₁0 h₁1 (h₁0.trans h12) h₂1,
    riskDiff_eq_of_oddsRatio h₃0 h₃1 (h₃0.trans h34) h₄1]
  set t := oddsRatio p₂ p₁
  set u := oddsRatio p₄ p₃
  have hA : 0 < p₁ * (1 - p₁) := mul_pos h₁0 (sub_pos.2 h₁1)
  -- `a (t-1)/(1+(t-1)p₁) ≤ c (t-1)/(1+(t-1)p₃) < c (u-1)/(1+(u-1)p₃)`
  have step1 : p₁ * (1 - p₁) * (t - 1) / (1 + (t - 1) * p₁) ≤
      p₃ * (1 - p₃) * (t - 1) / (1 + (t - 1) * p₃) :=
    le_trans (div_le_div_of_nonneg_right (by nlinarith) (by nlinarith))
      (mul_div_one_add_le (by nlinarith) (by linarith) le_rfl h₁0.le h31 h₃0.le)
  have step2 : p₃ * (1 - p₃) * (t - 1) / (1 + (t - 1) * p₃) <
      p₃ * (1 - p₃) * (u - 1) / (1 + (u - 1) * p₃) := by
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    have hc : 0 < p₃ * (1 - p₃) := mul_pos h₃0 (sub_pos.2 h₃1)
    nlinarith [mul_pos hc (sub_pos.2 hq)]
  linarith

/-- **Risks above one half.** If exposure raises the risk in both strata, the odds ratio
increases and `1/2 ≤ p₃ ≤ p₁`, then the risk difference increases. -/
theorem riskDiff_lt_of_oddsRatio_lt_of_half_le {p₁ p₂ p₃ p₄ : ℝ} (h₂1 : p₂ < 1)
    (h₄1 : p₄ < 1) (h12 : p₁ < p₂) (h34 : p₃ < p₄)
    (hq : oddsRatio p₂ p₁ < oddsRatio p₄ p₃) (h3 : 1 / 2 ≤ p₃) (h31 : p₃ ≤ p₁) :
    riskDiff p₂ p₁ < riskDiff p₄ p₃ :=
  riskDiff_lt_of_oddsRatio_lt_of_le (by linarith) h₂1 (by linarith) h₄1 h12 h34 hq h31
    (by nlinarith)

/-- **A sufficient condition for agreement of the odds ratio and the risk difference.** If
exposure raises the risk in both strata, the odds ratio increases from `t` to `u = t q`, and
`p₃ < p₁` with `p₁ (t - 1) ≤ p₃ (u - 1)` (that is, `p₃ (t q - 1)/(t - 1) ≥ p₁`), then the risk
difference increases. -/
theorem riskDiff_lt_of_oddsRatio_lt_of_mul_le {p₁ p₂ p₃ p₄ : ℝ} (h₁0 : 0 < p₁)
    (h₂1 : p₂ < 1) (h₃0 : 0 < p₃) (h₄1 : p₄ < 1) (h12 : p₁ < p₂) (h34 : p₃ < p₄)
    (h31 : p₃ < p₁)
    (hle : p₁ * (oddsRatio p₂ p₁ - 1) ≤ p₃ * (oddsRatio p₄ p₃ - 1)) :
    riskDiff p₂ p₁ < riskDiff p₄ p₃ := by
  have h₁1 : p₁ < 1 := h12.trans h₂1
  have h₃1 : p₃ < 1 := h34.trans h₄1
  have ht : 1 < oddsRatio p₂ p₁ := (one_lt_oddsRatio_iff h₂1 h₁0 h₁1).2 (sub_pos.2 h12)
  rw [riskDiff_eq_of_oddsRatio h₁0 h₁1 (h₁0.trans h12) h₂1,
    riskDiff_eq_of_oddsRatio h₃0 h₃1 (h₃0.trans h34) h₄1]
  set t := oddsRatio p₂ p₁
  set u := oddsRatio p₄ p₃
  -- write each side as `(1 - p) x / (1 + x)` with `x = p (OR - 1)`
  have hx : 0 < p₁ * (t - 1) := mul_pos h₁0 (by linarith)
  rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
  have hy : p₁ * (t - 1) ≤ p₃ * (u - 1) := hle
  nlinarith [mul_pos hx (sub_pos.2 h31), mul_le_mul_of_nonneg_left hy (sub_pos.2 h₃1).le,
    mul_pos (mul_pos hx (sub_pos.2 h31)) (lt_of_lt_of_le hx hy)]

/-! ### All three measures -/

/-- **The inequality of Lemma 1 of Brumback and Berg.** For `0 < a < b` and `c < d` with
`c ≤ 1` or `d ≤ 1`, `a + b c < b + a d`. -/
theorem add_mul_lt_add_mul_of_lt_of_lt {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hcd : c < d)
    (h1 : c ≤ 1 ∨ d ≤ 1) : a + b * c < b + a * d := by
  rcases h1 with h | h
  · nlinarith [mul_nonneg (sub_pos.2 hab).le (sub_nonneg.2 h), mul_pos ha (sub_pos.2 hcd)]
  · nlinarith [mul_nonneg (sub_pos.2 hab).le (sub_nonneg.2 h),
      mul_pos (ha.trans hab) (sub_pos.2 hcd)]

/-- **The risk ratio and the risk difference cannot increase together against the odds
ratio** when `p₁ + p₄ ≤ 1` or `p₂ + p₃ ≤ 1`: if both increase, so does the odds ratio. -/
theorem oddsRatio_lt_of_riskRatio_lt_of_riskDiff_lt {p₁ p₂ p₃ p₄ : ℝ} (h₁0 : 0 < p₁)
    (h₁1 : p₁ < 1) (h₂0 : 0 < p₂) (h₂1 : p₂ < 1) (h₃0 : 0 < p₃) (h₃1 : p₃ < 1)
    (h₄1 : p₄ < 1) (hsum : p₁ + p₄ ≤ 1 ∨ p₂ + p₃ ≤ 1)
    (hk : riskRatio p₂ p₁ < riskRatio p₄ p₃) (hs : riskDiff p₂ p₁ < riskDiff p₄ p₃) :
    oddsRatio p₂ p₁ < oddsRatio p₄ p₃ := by
  unfold riskRatio at hk
  unfold riskDiff at hs
  rw [div_lt_div_iff₀ h₁0 h₃0] at hk
  rw [oddsRatio_eq_cross h₂1 h₁0 h₁1, oddsRatio_eq_cross h₄1 h₃0 h₃1,
    div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
  have := add_mul_lt_add_mul_of_lt_of_lt (a := p₂ * p₃) (b := p₁ * p₄) (c := p₂ + p₃)
    (d := p₁ + p₄) (mul_pos h₂0 h₃0) (by linarith) (by linarith) (by tauto)
  nlinarith

/-- **The mirror statement**: under `p₁ + p₄ ≤ 1` or `p₂ + p₃ ≤ 1`, if the risk ratio and the
risk difference both decrease, so does the odds ratio. -/
theorem oddsRatio_lt_of_riskRatio_lt_of_riskDiff_lt' {p₁ p₂ p₃ p₄ : ℝ} (h₁0 : 0 < p₁)
    (h₁1 : p₁ < 1) (h₂1 : p₂ < 1) (h₃0 : 0 < p₃) (h₃1 : p₃ < 1) (h₄0 : 0 < p₄)
    (h₄1 : p₄ < 1) (hsum : p₁ + p₄ ≤ 1 ∨ p₂ + p₃ ≤ 1)
    (hk : riskRatio p₄ p₃ < riskRatio p₂ p₁) (hs : riskDiff p₄ p₃ < riskDiff p₂ p₁) :
    oddsRatio p₄ p₃ < oddsRatio p₂ p₁ := by
  unfold riskRatio at hk
  unfold riskDiff at hs
  rw [div_lt_div_iff₀ h₃0 h₁0] at hk
  rw [oddsRatio_eq_cross h₂1 h₁0 h₁1, oddsRatio_eq_cross h₄1 h₃0 h₃1,
    div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
  have := add_mul_lt_add_mul_of_lt_of_lt (a := p₁ * p₄) (b := p₂ * p₃) (c := p₁ + p₄)
    (d := p₂ + p₃) (mul_pos h₁0 h₄0) (by linarith) (by linarith) hsum
  nlinarith

/-- **Risks below one half.** When all four risks lie in `(0, 1/2)`, the risk ratio and the risk
difference cannot both increase while the odds ratio does not. -/
theorem oddsRatio_lt_of_lt_half {p₁ p₂ p₃ p₄ : ℝ} (h₁0 : 0 < p₁) (h₁1 : p₁ < 1 / 2)
    (h₂0 : 0 < p₂) (h₂1 : p₂ < 1 / 2) (h₃0 : 0 < p₃) (h₃1 : p₃ < 1 / 2) (h₄1 : p₄ < 1 / 2)
    (hk : riskRatio p₂ p₁ < riskRatio p₄ p₃) (hs : riskDiff p₂ p₁ < riskDiff p₄ p₃) :
    oddsRatio p₂ p₁ < oddsRatio p₄ p₃ :=
  oddsRatio_lt_of_riskRatio_lt_of_riskDiff_lt h₁0 (by linarith) h₂0 (by linarith) h₃0
    (by linarith) (by linarith) (Or.inl (by linarith)) hk hs

/-! ### Two measures without modification -/

/-- **A common nonnull risk ratio and a common odds ratio force a common unexposed risk**
(the risk ratio part of the third fact that Brumback and Berg (2008) quote from Rothman and
Greenland). -/
theorem baseline_eq_of_riskRatio_eq_of_oddsRatio_eq {p₁ p₂ p₃ p₄ : ℝ} (h₁0 : 0 < p₁)
    (h₁1 : p₁ < 1) (h₂0 : 0 < p₂) (h₂1 : p₂ < 1) (h₃0 : 0 < p₃) (h₃1 : p₃ < 1)
    (h₄1 : p₄ < 1) (hnull : p₂ ≠ p₁) (hk : riskRatio p₂ p₁ = riskRatio p₄ p₃)
    (hq : oddsRatio p₂ p₁ = oddsRatio p₄ p₃) : p₁ = p₃ := by
  set r := riskRatio p₂ p₁ with hr
  have h2 : p₂ = r * p₁ := by rw [hr, riskRatio, div_mul_cancel₀ _ h₁0.ne']
  have h4 : p₄ = r * p₃ := by rw [hk, riskRatio, div_mul_cancel₀ _ h₃0.ne']
  have hr1 : r - 1 ≠ 0 := by
    intro h
    apply hnull
    rw [h2, show r = 1 by linarith, one_mul]
  rw [oddsRatio_eq_cross h₂1 h₁0 h₁1, oddsRatio_eq_cross h₄1 h₃0 h₃1,
    div_eq_div_iff (by nlinarith) (by nlinarith)] at hq
  have hr0 : r ≠ 0 := (div_pos h₂0 h₁0).ne'
  have hfac : p₁ * p₃ * r * (p₁ - p₃) * (r - 1) = 0 := by
    rw [h2, h4] at hq
    linear_combination hq
  rcases mul_eq_zero.1 hfac with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (mul_pos h₁0 h₃0).ne'
      · exact absurd h hr0
    · exact sub_eq_zero.1 h
  · exact absurd h hr1

/-- **A common nonnull risk difference and a common odds ratio.** If `p₂ - p₁ = p₄ - p₃ ≠ 0`, the
odds ratios agree exactly when `p₁ = p₃` or the strata are complementary, `p₁ + p₄ = 1`. So the
risk difference part of the third fact that Brumback and Berg (2008) quote from Rothman and
Greenland needs the exception `p₁ + p₄ = 1`. -/
theorem riskDiff_eq_oddsRatio_eq_iff {p₁ p₂ p₃ p₄ : ℝ} (h₁0 : 0 < p₁) (h₁1 : p₁ < 1)
    (h₂1 : p₂ < 1) (h₃0 : 0 < p₃) (h₃1 : p₃ < 1) (h₄1 : p₄ < 1) (hnull : p₂ ≠ p₁)
    (hs : riskDiff p₂ p₁ = riskDiff p₄ p₃) :
    oddsRatio p₂ p₁ = oddsRatio p₄ p₃ ↔ p₁ = p₃ ∨ p₁ + p₄ = 1 := by
  unfold riskDiff at hs
  rw [oddsRatio_eq_cross h₂1 h₁0 h₁1, oddsRatio_eq_cross h₄1 h₃0 h₃1,
    div_eq_div_iff (by nlinarith) (by nlinarith)]
  set d := p₂ - p₁ with hd
  have h2 : p₂ = p₁ + d := by rw [hd]; ring
  have h4 : p₄ = p₃ + d := by linarith
  have hd0 : d ≠ 0 := sub_ne_zero.2 hnull
  rw [h2, h4]
  constructor
  · intro h
    have hfac : d * (p₁ - p₃) * (d + p₁ + p₃ - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 hfac with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hd0
      · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · rw [h]
    · have : p₃ = 1 - p₁ - d := by linarith
      rw [this]
      ring

end EffectMeasure

end CausalInference
