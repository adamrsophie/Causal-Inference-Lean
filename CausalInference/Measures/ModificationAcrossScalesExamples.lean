/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Measures.ModificationAcrossScales

/-!
# Numerical examples of effect measure modification across scales

The hypothetical risks of Table I of Brumback and Berg (2008), the example of risks `0.2`, `0.3`
(men) and `0.05`, `0.1` (women), and a counterexample to the statement that a common risk
difference and a common odds ratio force a common unexposed risk. Each ratio of stratum measures
is computed exactly from the printed risks.

## Main results

* `modificationScales_tableI_one`: risks `(0.6, 0.8, 0.33, 0.5)`; `k = 25/22`, `q = 67/88`,
  `m = 17/20`: the risk ratio increases while the odds ratio and the risk difference decrease.
* `modificationScales_tableI_two`: risks `(0.6, 0.8, 0.79, 0.95)`; the odds ratio increases
  while the risk ratio and the risk difference decrease.
* `modificationScales_tableI_three`: the rare outcome row `(0.0157, 0.0963, 0.002, 0.0128)`;
  the risk ratio increases, the odds ratio decreases, and `k < 10/9` as
  `riskRatio_lt_of_oddsRatio_lt_of_le` requires.
* `modificationScales_tableI_four`, `modificationScales_tableI_five`: rows
  `(0.06, 0.19, 0.01, 0.11)` and `(0.03, 0.26, 0.28, 0.77)`.
* `modificationScales_men_women`: risks `(0.2, 0.3, 0.05, 0.1)`; the risk ratio and the odds
  ratio increase while the risk difference halves.
* `riskDiff_oddsRatio_common_example`: risks `(0.1, 0.3, 0.7, 0.9)` have risk difference `1/5`
  and odds ratio `27/7` in both strata although the unexposed risks differ, so neither measure is
  modified; the strata are complementary (`p₁ + p₄ = 1`), as `riskDiff_eq_oddsRatio_eq_iff`
  requires.

## References

* B. Brumback and A. Berg, On effect-measure modification: relationships among changes in the
  relative risk, odds ratio, and risk difference, *Statistics in Medicine* 27 (2008) 3453 to 3465,
  Table I.
-/

@[expose] public section

namespace CausalInference

namespace EffectMeasure

/-- Table I, row 1: `k = 25/22 ≈ 1.14`, `q = 67/88 ≈ 0.76`, `m = 17/20 = 0.85`. -/
theorem modificationScales_tableI_one :
    riskRatio 0.5 0.33 / riskRatio 0.8 0.6 = 25 / 22 ∧
      oddsRatio 0.5 0.33 / oddsRatio 0.8 0.6 = 67 / 88 ∧
      riskDiff 0.5 0.33 / riskDiff 0.8 0.6 = 17 / 20 := by
  norm_num [riskRatio, oddsRatio, odds, riskDiff]

/-- Table I, row 2: `k = 285/316 ≈ 0.90`, `q = 1197/632 ≈ 1.89`, `m = 4/5`. -/
theorem modificationScales_tableI_two :
    riskRatio 0.95 0.79 / riskRatio 0.8 0.6 = 285 / 316 ∧
      oddsRatio 0.95 0.79 / oddsRatio 0.8 0.6 = 1197 / 632 ∧
      riskDiff 0.95 0.79 / riskDiff 0.8 0.6 = 4 / 5 := by
  norm_num [riskRatio, oddsRatio, odds, riskDiff]

/-- Table I, row 3 (rare outcome): `1.04 < k < 1.05`, `0.96 < q < 0.98`, `0.13 < m < 0.14`. The
risk ratio increases and the odds ratio decreases, with `k < 10/9`. -/
theorem modificationScales_tableI_three :
    (1.04 < riskRatio 0.0128 0.002 / riskRatio 0.0963 0.0157 ∧
      riskRatio 0.0128 0.002 / riskRatio 0.0963 0.0157 < 1.05) ∧
    (0.96 < oddsRatio 0.0128 0.002 / oddsRatio 0.0963 0.0157 ∧
      oddsRatio 0.0128 0.002 / oddsRatio 0.0963 0.0157 < 0.98) ∧
    (0.13 < riskDiff 0.0128 0.002 / riskDiff 0.0963 0.0157 ∧
      riskDiff 0.0128 0.002 / riskDiff 0.0963 0.0157 < 0.14) ∧
    riskRatio 0.0128 0.002 < 10 / 9 * riskRatio 0.0963 0.0157 := by
  norm_num [riskRatio, oddsRatio, odds, riskDiff]

/-- Table I, row 4: `k = 66/19 ≈ 3.47`, `3.32 < q < 3.34`, `m = 10/13 ≈ 0.77`. -/
theorem modificationScales_tableI_four :
    riskRatio 0.11 0.01 / riskRatio 0.19 0.06 = 66 / 19 ∧
      (3.32 < oddsRatio 0.11 0.01 / oddsRatio 0.19 0.06 ∧
        oddsRatio 0.11 0.01 / oddsRatio 0.19 0.06 < 3.34) ∧
      riskDiff 0.11 0.01 / riskDiff 0.19 0.06 = 10 / 13 := by
  norm_num [riskRatio, oddsRatio, odds, riskDiff]

/-- Table I, row 5: `0.31 < k < 0.32`, `0.75 < q < 0.76`, `m = 49/23 ≈ 2.13`. -/
theorem modificationScales_tableI_five :
    (0.31 < riskRatio 0.77 0.28 / riskRatio 0.26 0.03 ∧
      riskRatio 0.77 0.28 / riskRatio 0.26 0.03 < 0.32) ∧
    (0.75 < oddsRatio 0.77 0.28 / oddsRatio 0.26 0.03 ∧
      oddsRatio 0.77 0.28 / oddsRatio 0.26 0.03 < 0.76) ∧
    riskDiff 0.77 0.28 / riskDiff 0.26 0.03 = 49 / 23 := by
  norm_num [riskRatio, oddsRatio, odds, riskDiff]

/-- Men with risks `0.2`, `0.3` and women with risks `0.05`, `0.1`: the risk ratio rises from
`3/2` to `2`, the odds ratio from `12/7` to `19/9`, and the risk difference falls from `1/10` to
`1/20`. -/
theorem modificationScales_men_women :
    riskRatio 0.3 0.2 = 3 / 2 ∧ riskRatio 0.1 0.05 = 2 ∧
      oddsRatio 0.3 0.2 = 12 / 7 ∧ oddsRatio 0.1 0.05 = 19 / 9 ∧
      riskDiff 0.3 0.2 = 1 / 10 ∧ riskDiff 0.1 0.05 = 1 / 20 := by
  norm_num [riskRatio, oddsRatio, odds, riskDiff]

/-- **A common risk difference and a common odds ratio with different unexposed risks.** The
risks `(0.1, 0.3)` and `(0.7, 0.9)` give risk difference `1/5` and odds ratio `27/7` in both
strata. -/
theorem riskDiff_oddsRatio_common_example :
    riskDiff 0.3 0.1 = 1 / 5 ∧ riskDiff 0.9 0.7 = 1 / 5 ∧
      oddsRatio 0.3 0.1 = 27 / 7 ∧ oddsRatio 0.9 0.7 = 27 / 7 ∧ (0.1 : ℝ) ≠ 0.7 ∧
      (0.1 : ℝ) + 0.9 = 1 := by
  norm_num [riskDiff, oddsRatio, odds]

end EffectMeasure

end CausalInference
