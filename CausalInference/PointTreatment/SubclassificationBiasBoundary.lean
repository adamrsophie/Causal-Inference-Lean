/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.SubclassificationBiasExamples
public import CausalInference.NetworkMetaRegression.CalibrationSurvival

/-!
# The best boundary for two subclasses of a normal covariate

Split a standard normal covariate into the two subclasses `x ≤ z` and `x > z`. One minus the
average within subclass variance, which for the normal law is also Cochran's small shift
proportion of bias removed `∑ (φᵢ₋₁ - φᵢ)² / Pᵢ` (Cochran, 1968, equations (4.7) and (6.5)), is
`φ(z)² / Φ(z) + φ(z)² / (1 - Φ(z)) = φ(z)² / (Φ(z) Φ(-z))` (`twoSubclass_one_sub_within`). This
file proves that it is largest exactly at the median split `z = 0`, with value `2 / π`.

The key inequality is `φ(z)² ≤ (2 / π) Φ(z) (1 - Φ(z))`, with equality only at `z = 0`. Its gap
`g = (2 / π) Φ (1 - Φ) - φ²` vanishes at `0`, is even, tends to `0` at infinity, and has
derivative `g' = φ h` with `h(z) = (2 / π)(1 - 2 Φ(z)) + 2 z φ(z)`. The slope `h` vanishes at `0`
and has derivative `φ(z) (2 - 4 / π - 2 z²)`, so on `[0, ∞)` it increases up to
`z₀ = √(1 - 2 / π)` and decreases afterwards. Hence `g` increases from `0` on `[0, z₀]`, and on
`[z₀, ∞)` it is either increasing up to `z` or decreasing from `z` to its limit `0`; in both
cases `g(z) > 0` for `z > 0`.

## Main definitions

* `twoSubclassGap z`: `(2 / π) Φ(z) (1 - Φ(z)) - φ(z)²`.
* `twoSubclassGapSlope z`: `(2 / π) (1 - 2 Φ(z)) + 2 z φ(z)`, so that `g' = φ h`.

## Main results

* `twoSubclassGap_pos`: `φ(z)² < (2 / π) Φ(z) (1 - Φ(z))` for every `z ≠ 0`.
* `twoSubclass_reduction_lt`: `φ(z)² / Φ(z) + φ(z)² / (1 - Φ(z)) < 2 / π` for `z ≠ 0`.
* `twoSubclass_one_sub_within_le`, `twoSubclass_one_sub_within_eq_iff`,
  `isGreatest_twoSubclass_one_sub_within`: for two subclasses of a standard normal covariate the
  proportion `1 - ∑ Pᵢ σᵢ²` is at most `2 / π ∈ (0.636, 0.637)`, attained exactly at the median
  split. Cochran (1968, Table 5) prints the optimum proportions `50%; 50%` and the maximum
  reduction `63.7%` for two subclasses.

## References

* W. G. Cochran, The effectiveness of adjustment by subclassification in removing bias in
  observational studies, *Biometrics* 24 (1968) 295 to 313.
-/

@[expose] public section

namespace CausalInference

namespace Subclassification

open MeasureTheory ProbabilityTheory Filter Set Real Topology

/-- The gap `(2 / π) Φ(z) (1 - Φ(z)) - φ(z)²` of the median boundary inequality. -/
noncomputable def twoSubclassGap (z : ℝ) : ℝ :=
  2 / π * cdf (gaussianReal 0 1) z * (1 - cdf (gaussianReal 0 1) z) - stdNormalPDF z ^ 2

/-- The slope factor `(2 / π) (1 - 2 Φ(z)) + 2 z φ(z)`: the derivative of the gap is `φ` times
it. -/
noncomputable def twoSubclassGapSlope (z : ℝ) : ℝ :=
  2 / π * (1 - 2 * cdf (gaussianReal 0 1) z) + 2 * z * stdNormalPDF z

theorem hasDerivAt_cdf_stdNormal_stdNormalPDF (z : ℝ) :
    HasDerivAt (cdf (gaussianReal 0 1)) (stdNormalPDF z) z := by
  rw [stdNormalPDF_eq_gaussianPDFReal]
  exact NetworkMetaRegression.hasDerivAt_cdf_stdNormal z

/-- `g' = φ h`. -/
theorem hasDerivAt_twoSubclassGap (z : ℝ) :
    HasDerivAt twoSubclassGap (stdNormalPDF z * twoSubclassGapSlope z) z := by
  have hΦ := hasDerivAt_cdf_stdNormal_stdNormalPDF z
  have h1 := ((hΦ.const_mul (2 / π)).mul ((hasDerivAt_const z (1 : ℝ)).sub hΦ)).sub
    ((hasDerivAt_stdNormalPDF z).pow 2)
  refine h1.congr_deriv ?_
  simp only [twoSubclassGapSlope, Pi.sub_apply]
  push_cast
  ring

/-- `h' = φ (2 - 4 / π - 2 z²)`. -/
theorem hasDerivAt_twoSubclassGapSlope (z : ℝ) :
    HasDerivAt twoSubclassGapSlope (stdNormalPDF z * (2 - 4 / π - 2 * z ^ 2)) z := by
  have hΦ := hasDerivAt_cdf_stdNormal_stdNormalPDF z
  have h1 := (((hasDerivAt_const z (1 : ℝ)).sub (hΦ.const_mul 2)).const_mul (2 / π)).add
    (((hasDerivAt_id z).const_mul 2).mul (hasDerivAt_stdNormalPDF z))
  refine h1.congr_deriv ?_
  simp only [id]
  ring

theorem continuous_cdf_stdNormal : Continuous (cdf (gaussianReal 0 1)) :=
  continuous_iff_continuousAt.2 fun z => (hasDerivAt_cdf_stdNormal_stdNormalPDF z).continuousAt

theorem continuous_twoSubclassGap : Continuous twoSubclassGap :=
  continuous_iff_continuousAt.2 fun z => (hasDerivAt_twoSubclassGap z).continuousAt

theorem continuous_twoSubclassGapSlope : Continuous twoSubclassGapSlope :=
  continuous_iff_continuousAt.2 fun z => (hasDerivAt_twoSubclassGapSlope z).continuousAt

theorem twoSubclassGap_zero : twoSubclassGap 0 = 0 := by
  rw [twoSubclassGap, BiasAnalysis.Distributions.cdf_stdNormal_zero, stdNormalPDF_zero,
    inv_sqrt_two_pi_sq]
  field_simp
  ring

theorem twoSubclassGapSlope_zero : twoSubclassGapSlope 0 = 0 := by
  rw [twoSubclassGapSlope, BiasAnalysis.Distributions.cdf_stdNormal_zero]
  ring

/-- The gap is even. -/
theorem twoSubclassGap_neg (z : ℝ) : twoSubclassGap (-z) = twoSubclassGap z := by
  rw [twoSubclassGap, twoSubclassGap, BiasAnalysis.Distributions.cdf_stdNormal_neg,
    stdNormalPDF_neg]
  ring

/-- The gap tends to `0` at infinity. -/
theorem tendsto_twoSubclassGap_atTop : Tendsto twoSubclassGap atTop (𝓝 0) := by
  have hΦ : Tendsto (cdf (gaussianReal 0 1)) atTop (𝓝 1) := tendsto_cdf_atTop _
  have h := ((hΦ.const_mul (2 / π)).mul (hΦ.const_sub 1)).sub
    (tendsto_stdNormalPDF_atTop.pow 2)
  unfold twoSubclassGap
  simpa using h

/-- The turning point `z₀ = √(1 - 2 / π)` of the slope factor. -/
theorem one_sub_two_div_pi_pos : 0 < 1 - 2 / π := by
  rw [sub_pos, div_lt_one pi_pos]
  linarith [pi_gt_three]

/-- The slope factor increases strictly on `[0, √(1 - 2 / π)]`. -/
theorem strictMonoOn_twoSubclassGapSlope :
    StrictMonoOn twoSubclassGapSlope (Icc 0 √(1 - 2 / π)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    continuous_twoSubclassGapSlope.continuousOn
    (fun x _ => (hasDerivAt_twoSubclassGapSlope x).hasDerivWithinAt) fun x hx => ?_
  rw [interior_Icc] at hx
  have hx2 : x ^ 2 < 1 - 2 / π := by
    have := pow_lt_pow_left₀ hx.2 hx.1.le two_ne_zero
    rwa [sq_sqrt one_sub_two_div_pi_pos.le] at this
  have e : 4 / π = 2 * (2 / π) := by ring
  exact mul_pos (stdNormalPDF_pos x) (by linarith)

/-- The slope factor decreases strictly on `[√(1 - 2 / π), ∞)`. -/
theorem strictAntiOn_twoSubclassGapSlope :
    StrictAntiOn twoSubclassGapSlope (Ici √(1 - 2 / π)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    continuous_twoSubclassGapSlope.continuousOn
    (fun x _ => (hasDerivAt_twoSubclassGapSlope x).hasDerivWithinAt) fun x hx => ?_
  rw [interior_Ici] at hx
  have hx2 : 1 - 2 / π < x ^ 2 := by
    have := pow_lt_pow_left₀ (mem_Ioi.1 hx) (sqrt_nonneg _) two_ne_zero
    rwa [sq_sqrt one_sub_two_div_pi_pos.le] at this
  have e : 4 / π = 2 * (2 / π) := by ring
  exact mul_neg_of_pos_of_neg (stdNormalPDF_pos x) (by linarith)

/-- On `(0, √(1 - 2 / π)]` the gap is positive. -/
theorem twoSubclassGap_pos_of_le {z : ℝ} (hz : 0 < z) (hz0 : z ≤ √(1 - 2 / π)) :
    0 < twoSubclassGap z := by
  have hmono : StrictMonoOn twoSubclassGap (Icc 0 z) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      continuous_twoSubclassGap.continuousOn
      (fun x _ => (hasDerivAt_twoSubclassGap x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    refine mul_pos (stdNormalPDF_pos x) ?_
    rw [← twoSubclassGapSlope_zero]
    exact strictMonoOn_twoSubclassGapSlope ⟨le_rfl, (sqrt_nonneg _)⟩
      ⟨hx.1.le, hx.2.le.trans hz0⟩ hx.1
  have := hmono ⟨le_rfl, hz.le⟩ ⟨hz.le, le_rfl⟩ hz
  rwa [twoSubclassGap_zero] at this

/-- **The gap is positive away from the median**: for `z > 0`. -/
theorem twoSubclassGap_pos_of_pos {z : ℝ} (hz : 0 < z) : 0 < twoSubclassGap z := by
  set z₀ := √(1 - 2 / π) with hz₀
  rcases le_or_gt z z₀ with h | h
  · exact twoSubclassGap_pos_of_le hz h
  have hz₀pos : 0 < z₀ := sqrt_pos.2 one_sub_two_div_pi_pos
  have hg₀ := twoSubclassGap_pos_of_le hz₀pos le_rfl
  rcases le_or_gt 0 (twoSubclassGapSlope z) with hs | hs
  · -- the slope factor is nonnegative on `[z₀, z]`: the gap increases there
    have hmono : MonotoneOn twoSubclassGap (Icc z₀ z) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        continuous_twoSubclassGap.continuousOn
        (fun x _ => (hasDerivAt_twoSubclassGap x).hasDerivWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      refine mul_nonneg (stdNormalPDF_pos x).le (hs.trans ?_)
      exact (strictAntiOn_twoSubclassGapSlope (mem_Ici.2 hx.1.le) (mem_Ici.2 h.le) hx.2).le
    exact hg₀.trans_le (hmono ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h.le)
  · -- the slope factor is negative on `[z, ∞)`: the gap decreases to its limit `0`
    have hanti : StrictAntiOn twoSubclassGap (Ici z) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
        continuous_twoSubclassGap.continuousOn
        (fun x _ => (hasDerivAt_twoSubclassGap x).hasDerivWithinAt) fun x hx => ?_
      rw [interior_Ici] at hx
      refine mul_neg_of_pos_of_neg (stdNormalPDF_pos x) ?_
      exact (strictAntiOn_twoSubclassGapSlope (mem_Ici.2 h.le)
        (mem_Ici.2 (h.le.trans (mem_Ioi.1 hx).le)) hx).trans hs
    have hlim : 0 ≤ twoSubclassGap (z + 1) := by
      refine le_of_tendsto tendsto_twoSubclassGap_atTop ?_
      filter_upwards [eventually_ge_atTop (z + 1)] with t ht
      exact hanti.antitoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) ht
    exact hlim.trans_lt (hanti (mem_Ici.2 le_rfl) (mem_Ici.2 (show z ≤ z + 1 by linarith))
      (show z < z + 1 by linarith))

/-- **The median boundary inequality**: `φ(z)² < (2 / π) Φ(z) (1 - Φ(z))` for every `z ≠ 0`. -/
theorem twoSubclassGap_pos {z : ℝ} (hz : z ≠ 0) : 0 < twoSubclassGap z := by
  rcases hz.lt_or_gt with h | h
  · rw [← twoSubclassGap_neg]
    exact twoSubclassGap_pos_of_pos (neg_pos.2 h)
  · exact twoSubclassGap_pos_of_pos h

/-- **Two subclasses: the closed form is below `2 / π` away from the median**:
`φ(z)² / Φ(z) + φ(z)² / (1 - Φ(z)) < 2 / π` for `z ≠ 0`. -/
theorem twoSubclass_reduction_lt {z : ℝ} (hz : z ≠ 0) :
    stdNormalPDF z ^ 2 / cdf (gaussianReal 0 1) z +
      stdNormalPDF z ^ 2 / (1 - cdf (gaussianReal 0 1) z) < 2 / π := by
  obtain ⟨h0, h1⟩ := NetworkMetaAnalysis.cdf_gaussianReal_mem_Ioo z
  have hg := twoSubclassGap_pos hz
  rw [twoSubclassGap, sub_pos] at hg
  have h1' : 0 < 1 - cdf (gaussianReal 0 1) z := by linarith
  rw [div_add_div _ _ h0.ne' h1'.ne', div_lt_iff₀ (by positivity)]
  nlinarith

/-- **The median split is the unique best boundary for two subclasses.** For a standard normal
covariate split at `z`, one minus the average within subclass variance (Cochran's proportion
`∑ (φᵢ₋₁ - φᵢ)² / Pᵢ`) is at most `2 / π`, with equality exactly when `z = 0`. -/
theorem twoSubclass_one_sub_within_le (z : ℝ) :
    1 - ∑ i, (∫ x in twoSubclass z ⁻¹' {i}, stdNormalPDF x) *
        ((∫ x in twoSubclass z ⁻¹' {i}, x ^ 2 * stdNormalPDF x) /
            (∫ x in twoSubclass z ⁻¹' {i}, stdNormalPDF x) -
          ((∫ x in twoSubclass z ⁻¹' {i}, x * stdNormalPDF x) /
            (∫ x in twoSubclass z ⁻¹' {i}, stdNormalPDF x)) ^ 2) ≤ 2 / π ∧
    (1 - ∑ i, (∫ x in twoSubclass z ⁻¹' {i}, stdNormalPDF x) *
        ((∫ x in twoSubclass z ⁻¹' {i}, x ^ 2 * stdNormalPDF x) /
            (∫ x in twoSubclass z ⁻¹' {i}, stdNormalPDF x) -
          ((∫ x in twoSubclass z ⁻¹' {i}, x * stdNormalPDF x) /
            (∫ x in twoSubclass z ⁻¹' {i}, stdNormalPDF x)) ^ 2) = 2 / π ↔ z = 0) := by
  rw [twoSubclass_one_sub_within]
  rcases eq_or_ne z 0 with h | h
  · subst h
    rw [twoSubclass_reduction_median]
    simp
  · have := twoSubclass_reduction_lt h
    exact ⟨this.le, ⟨fun e => absurd e this.ne, fun e => absurd e h⟩⟩

/-- **The value of the best boundary**: the largest proportion for two subclasses is
`2 / π ∈ (0.636, 0.637)`; it is the largest value over all boundaries `z` and is attained at the
median. -/
theorem isGreatest_twoSubclass_one_sub_within :
    IsGreatest (range fun z : ℝ => 1 - ∑ i, (∫ x in twoSubclass z ⁻¹' {i}, stdNormalPDF x) *
        ((∫ x in twoSubclass z ⁻¹' {i}, x ^ 2 * stdNormalPDF x) /
            (∫ x in twoSubclass z ⁻¹' {i}, stdNormalPDF x) -
          ((∫ x in twoSubclass z ⁻¹' {i}, x * stdNormalPDF x) /
            (∫ x in twoSubclass z ⁻¹' {i}, stdNormalPDF x)) ^ 2)) (2 / π) ∧
      0.636 < 2 / π ∧ 2 / π < 0.637 := by
  obtain ⟨-, hlo, hhi⟩ := subclassification_normal_two
  refine ⟨⟨⟨0, (twoSubclass_one_sub_within_le 0).2.2 rfl⟩, ?_⟩, hlo, hhi⟩
  rintro _ ⟨z, rfl⟩
  exact (twoSubclass_one_sub_within_le z).1

end Subclassification

end CausalInference
