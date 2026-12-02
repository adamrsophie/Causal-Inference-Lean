/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.SubclassificationBiasNormal
public import CausalInference.Interaction.SubgroupInteractionTestExamples

/-!
# Numerical examples of adjustment by subclassification

## Main results

* `subclassification_normal_two`: two subclasses split at the median of a normal covariate
  remove the proportion `2 / π ∈ (0.636, 0.637)` (Cochran, 1968, Table 5: `63.7%`).
* `subclassification_normal_three`, `subclassification_normal_four`,
  `subclassification_normal_five`, `subclassification_normal_six`: with `k = 3, 4, 5, 6`
  subclasses of equal probability `1 / k`, the value of `∑ (φᵢ₋₁ - φᵢ)² / Pᵢ` lies in
  `(0.79, 0.80)`, `(0.855, 0.865)`, `(0.89, 0.90)` and `(0.915, 0.925)` (Table 5: `79.3%`,
  `86.1%`, `89.7%`, `91.9%`).
* `subclassification_uniform_example`: for a uniform covariate, four subclasses and the shift
  `1/8`, the proportion of bias removed is `3/4` while the proportion of variance removed is
  `15/16`.
* `subclassification_linear_example`, `subclassification_refinement_example`,
  `subclassification_standardization_example`, `subclassification_shiftedMass_example`:
  instances of `biasReduction_affine`, `betweenMoment_le_of_refines`,
  `remainingBias_eq_sub_standardizedRisk`, `abs_remainingBias_le` and `hasDerivAt_shiftedMass`.
* `subclassification_smoking_example`: the Canadian study of Table 3: the cigar and pipe death
  rate `35.5` against `20.2` for non smokers becomes `24.0`, `21.2` and `19.8` with two, three
  and the largest available number of subclasses of age, removing the proportions `115/153`,
  `143/153` and `157/153` of the excess.

## References

* W. G. Cochran, The effectiveness of adjustment by subclassification in removing bias in
  observational studies, *Biometrics* 24 (1968) 295 to 313, Tables 3 and 5.
-/

@[expose] public section

namespace CausalInference

namespace Subclassification

open MeasureTheory ProbabilityTheory Real Finset BiasAnalysis.Distributions

/-! ### Numerical tools -/

theorem stdNormalPDF_neg (x : ℝ) : stdNormalPDF (-x) = stdNormalPDF x := by
  simp [stdNormalPDF]

/-- Bounds on `e^{-a}` for `0 ≤ a ≤ 1` from seven terms of the exponential series. -/
theorem exp_neg_mem_of_le_one {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    1 / (∑ i ∈ range 7, a ^ i / (i.factorial : ℝ) + a ^ 7 * (7 + 1) / ((7 : ℕ).factorial * 7)) ≤
        exp (-a) ∧
      exp (-a) ≤ 1 / ∑ i ∈ range 7, a ^ i / (i.factorial : ℝ) := by
  have hlo := Real.sum_le_exp_of_nonneg h0 7
  have hhi := Real.exp_bound' h0 h1 (n := 7) (by norm_num)
  have hpos : 0 < ∑ i ∈ range 7, a ^ i / (i.factorial : ℝ) := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => by positivity) one_pos
  rw [exp_neg]
  constructor
  · rw [one_div]
    exact inv_anti₀ (exp_pos a) hhi
  · rw [one_div]
    exact inv_anti₀ hpos hlo

/-- A quantile lies between two points whose distribution function values bracket it. -/
theorem quantile_mem {z p l u : ℝ} (hz : cdf (gaussianReal 0 1) z = p)
    (hl : cdf (gaussianReal 0 1) l < p) (hu : p < cdf (gaussianReal 0 1) u) : l < z ∧ z < u := by
  constructor
  · exact lt_of_not_ge fun h => by
      linarith [NetworkMetaAnalysis.strictMono_cdf_gaussianReal.monotone h]
  · exact lt_of_not_ge fun h => by
      linarith [NetworkMetaAnalysis.strictMono_cdf_gaussianReal.monotone h]

/-- `e^{-z²/2}` decreases in `z ≥ 0`. -/
theorem exp_sq_mem {z l u : ℝ} (hl0 : 0 ≤ l) (hlz : l < z) (hzu : z < u) :
    exp (-(u ^ 2 / 2)) < exp (-(z ^ 2 / 2)) ∧ exp (-(z ^ 2 / 2)) < exp (-(l ^ 2 / 2)) := by
  have hz0 : 0 < z := hl0.trans_lt hlz
  constructor
  · apply exp_lt_exp.2
    have : z ^ 2 < u ^ 2 := by nlinarith
    linarith
  · apply exp_lt_exp.2
    have : l ^ 2 < z ^ 2 := by nlinarith
    linarith

theorem stdNormalPDF_eq_mul (x : ℝ) :
    stdNormalPDF x = (√(2 * π))⁻¹ * exp (-(x ^ 2 / 2)) := rfl

theorem inv_sqrt_two_pi_sq : ((√(2 * π))⁻¹) ^ 2 = 1 / (2 * π) := by
  rw [inv_pow, sq_sqrt (by positivity), one_div]

theorem inv_sqrt_two_pi_sq_mem :
    1 / (2 * 3.141593) < ((√(2 * π))⁻¹) ^ 2 ∧ ((√(2 * π))⁻¹) ^ 2 < 1 / (2 * 3.141592) := by
  rw [inv_sqrt_two_pi_sq]
  constructor
  · exact one_div_lt_one_div_of_lt (by positivity) (by linarith [pi_lt_d6])
  · exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [pi_gt_d6])

theorem sq_mem_of_mem {x a b : ℝ} (ha : 0 ≤ a) (h : a < x ∧ x < b) :
    a ^ 2 < x ^ 2 ∧ x ^ 2 < b ^ 2 :=
  ⟨pow_lt_pow_left₀ h.1 ha two_ne_zero,
    pow_lt_pow_left₀ h.2 (ha.trans h.1.le) two_ne_zero⟩

theorem mul_mem_of_mem {c q cL cU qL qU : ℝ} (hc : cL < c ∧ c < cU) (hq : qL < q ∧ q < qU)
    (hcL : 0 ≤ cL) (hqL : 0 ≤ qL) : cL * qL < c * q ∧ c * q < cU * qU :=
  ⟨mul_lt_mul'' hc.1 hq.1 hcL hqL,
    mul_lt_mul'' hc.2 hq.2 (hcL.trans hc.1.le) (hqL.trans hq.1.le)⟩

/-- The value of `e^{-z²/2}` at a quantile `z` bracketed by `0 ≤ l < u`, through numerical
bounds `eU < e^{-u²/2}` and `e^{-l²/2} < eL`. -/
theorem exp_quantile_mem {z l u eL eU : ℝ} (hl0 : 0 ≤ l) (hlz : l < z) (hzu : z < u)
    (hu1 : u ^ 2 / 2 ≤ 1)
    (hU : eU < 1 / (∑ i ∈ range 7, (u ^ 2 / 2) ^ i / (i.factorial : ℝ) +
      (u ^ 2 / 2) ^ 7 * (7 + 1) / ((7 : ℕ).factorial * 7)))
    (hL : 1 / ∑ i ∈ range 7, (l ^ 2 / 2) ^ i / (i.factorial : ℝ) < eL) :
    eU < exp (-(z ^ 2 / 2)) ∧ exp (-(z ^ 2 / 2)) < eL := by
  obtain ⟨h1, h2⟩ := exp_sq_mem hl0 hlz hzu
  constructor
  · exact (hU.trans_le (exp_neg_mem_of_le_one (by positivity) hu1).1).trans h1
  · have hl1 : l ^ 2 / 2 ≤ 1 := by nlinarith
    exact h2.trans_le ((exp_neg_mem_of_le_one (by positivity) hl1).2) |>.trans hL

/-! ### The normal covariate -/

/-- **Two subclasses at the median: `2 / π`**, between `0.636` and `0.637`. -/
theorem subclassification_normal_two :
    stdNormalPDF 0 ^ 2 / cdf (gaussianReal 0 1) 0 +
        stdNormalPDF 0 ^ 2 / (1 - cdf (gaussianReal 0 1) 0) = 2 / π ∧
      0.636 < 2 / π ∧ 2 / π < 0.637 := by
  refine ⟨twoSubclass_reduction_median, ?_, ?_⟩
  · rw [lt_div_iff₀ pi_pos]; linarith [pi_lt_d6]
  · rw [div_lt_iff₀ pi_pos]; linarith [pi_gt_d6]

/-- **Three subclasses of probability `1/3`**: boundaries `-z`, `z` with `Φ(z) = 2/3`. -/
theorem subclassification_normal_three {z : ℝ} (hz : cdf (gaussianReal 0 1) z = 2 / 3) :
    0.79 < 3 * ((0 - stdNormalPDF (-z)) ^ 2 + (stdNormalPDF (-z) - stdNormalPDF z) ^ 2 +
        (stdNormalPDF z - 0) ^ 2) ∧
      3 * ((0 - stdNormalPDF (-z)) ^ 2 + (stdNormalPDF (-z) - stdNormalPDF z) ^ 2 +
        (stdNormalPDF z - 0) ^ 2) < 0.80 := by
  obtain ⟨hl, hu⟩ := quantile_mem hz
    (SubgroupInteraction.cdf_stdNormal_lt_of_poly (x := 0.429) (c := 2 / 3) 4 (by norm_num)
      (by norm_num) (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial]))
    (SubgroupInteraction.lt_cdf_stdNormal_of_poly (x := 0.433) 4 (by norm_num)
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial]))
  have he := exp_quantile_mem (eU := 0.910515) (eL := 0.912087) (by norm_num) hl hu
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [stdNormalPDF_neg, stdNormalPDF_eq_mul]
  have key := mul_mem_of_mem inv_sqrt_two_pi_sq_mem (sq_mem_of_mem (by norm_num) he)
    (by norm_num) (by norm_num)
  have e : 3 * ((0 - (√(2 * π))⁻¹ * exp (-(z ^ 2 / 2))) ^ 2 +
      ((√(2 * π))⁻¹ * exp (-(z ^ 2 / 2)) - (√(2 * π))⁻¹ * exp (-(z ^ 2 / 2))) ^ 2 +
      ((√(2 * π))⁻¹ * exp (-(z ^ 2 / 2)) - 0) ^ 2) =
      6 * (((√(2 * π))⁻¹) ^ 2 * exp (-(z ^ 2 / 2)) ^ 2) := by ring
  rw [e]
  constructor <;> norm_num at key ⊢ <;> linarith [key.1, key.2]

/-- **Four subclasses of probability `1/4`**: boundaries `-z`, `0`, `z` with `Φ(z) = 3/4`. -/
theorem subclassification_normal_four {z : ℝ} (hz : cdf (gaussianReal 0 1) z = 3 / 4) :
    0.855 < 4 * ((0 - stdNormalPDF (-z)) ^ 2 + (stdNormalPDF (-z) - stdNormalPDF 0) ^ 2 +
        (stdNormalPDF 0 - stdNormalPDF z) ^ 2 + (stdNormalPDF z - 0) ^ 2) ∧
      4 * ((0 - stdNormalPDF (-z)) ^ 2 + (stdNormalPDF (-z) - stdNormalPDF 0) ^ 2 +
        (stdNormalPDF 0 - stdNormalPDF z) ^ 2 + (stdNormalPDF z - 0) ^ 2) < 0.865 := by
  obtain ⟨hl, hu⟩ := quantile_mem hz
    (SubgroupInteraction.cdf_stdNormal_lt_of_poly (x := 0.672) (c := 3 / 4) 4 (by norm_num)
      (by norm_num) (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial]))
    (SubgroupInteraction.lt_cdf_stdNormal_of_poly (x := 0.676) 4 (by norm_num)
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial]))
  have he := exp_quantile_mem (eU := 0.795735) (eL := 0.797885) (by norm_num) hl hu
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  set e := exp (-(z ^ 2 / 2))
  have he1 : 1 - 0.797885 < 1 - e ∧ 1 - e < 1 - 0.795735 := ⟨by linarith, by linarith⟩
  have hq := sq_mem_of_mem (by norm_num) he
  have hq1 := sq_mem_of_mem (by norm_num) he1
  have hQ : 2 * 0.795735 ^ 2 + 2 * (1 - 0.797885) ^ 2 < 2 * e ^ 2 + 2 * (1 - e) ^ 2 ∧
      2 * e ^ 2 + 2 * (1 - e) ^ 2 < 2 * 0.797885 ^ 2 + 2 * (1 - 0.795735) ^ 2 :=
    ⟨by linarith [hq.1, hq1.1], by linarith [hq.2, hq1.2]⟩
  have key := mul_mem_of_mem inv_sqrt_two_pi_sq_mem hQ (by norm_num) (by norm_num)
  rw [stdNormalPDF_neg, stdNormalPDF_eq_mul z, stdNormalPDF_eq_mul 0]
  have e0 : exp (-((0 : ℝ) ^ 2 / 2)) = 1 := by simp
  rw [e0]
  have e' : 4 * ((0 - (√(2 * π))⁻¹ * e) ^ 2 + ((√(2 * π))⁻¹ * e - (√(2 * π))⁻¹ * 1) ^ 2 +
      ((√(2 * π))⁻¹ * 1 - (√(2 * π))⁻¹ * e) ^ 2 + ((√(2 * π))⁻¹ * e - 0) ^ 2) =
      4 * (((√(2 * π))⁻¹) ^ 2 * (2 * e ^ 2 + 2 * (1 - e) ^ 2)) := by ring
  rw [e']
  constructor <;> norm_num at key ⊢ <;> linarith [key.1, key.2]

/-- **Five subclasses of probability `1/5`**: boundaries `-z₂`, `-z₁`, `z₁`, `z₂` with
`Φ(z₁) = 3/5` and `Φ(z₂) = 4/5`. -/
theorem subclassification_normal_five {z₁ z₂ : ℝ} (h₁ : cdf (gaussianReal 0 1) z₁ = 3 / 5)
    (h₂ : cdf (gaussianReal 0 1) z₂ = 4 / 5) :
    0.89 < 5 * ((0 - stdNormalPDF (-z₂)) ^ 2 + (stdNormalPDF (-z₂) - stdNormalPDF (-z₁)) ^ 2 +
        (stdNormalPDF (-z₁) - stdNormalPDF z₁) ^ 2 + (stdNormalPDF z₁ - stdNormalPDF z₂) ^ 2 +
        (stdNormalPDF z₂ - 0) ^ 2) ∧
      5 * ((0 - stdNormalPDF (-z₂)) ^ 2 + (stdNormalPDF (-z₂) - stdNormalPDF (-z₁)) ^ 2 +
        (stdNormalPDF (-z₁) - stdNormalPDF z₁) ^ 2 + (stdNormalPDF z₁ - stdNormalPDF z₂) ^ 2 +
        (stdNormalPDF z₂ - 0) ^ 2) < 0.90 := by
  obtain ⟨hl₁, hu₁⟩ := quantile_mem h₁
    (SubgroupInteraction.cdf_stdNormal_lt_of_poly (x := 0.2523) (c := 3 / 5) 4 (by norm_num)
      (by norm_num) (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial]))
    (SubgroupInteraction.lt_cdf_stdNormal_of_poly (x := 0.2543) 4 (by norm_num)
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial]))
  obtain ⟨hl₂, hu₂⟩ := quantile_mem h₂
    (SubgroupInteraction.cdf_stdNormal_lt_of_poly (x := 0.8406) (c := 4 / 5) 5 (by norm_num)
      (by norm_num) (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial]))
    (SubgroupInteraction.lt_cdf_stdNormal_of_poly (x := 0.8426) 5 (by norm_num)
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial]))
  have he₁ := exp_quantile_mem (eU := 0.968182) (eL := 0.968674) (by norm_num) hl₁ hu₁
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have he₂ := exp_quantile_mem (eU := 0.701182) (eL := 0.702364) (by norm_num) hl₂ hu₂
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  set e₁ := exp (-(z₁ ^ 2 / 2))
  set e₂ := exp (-(z₂ ^ 2 / 2))
  have hd : 0.968182 - 0.702364 < e₁ - e₂ ∧ e₁ - e₂ < 0.968674 - 0.701182 :=
    ⟨by linarith [he₁.1, he₂.2], by linarith [he₁.2, he₂.1]⟩
  have hq := sq_mem_of_mem (by norm_num) he₂
  have hqd := sq_mem_of_mem (by norm_num) hd
  have hQ : 2 * 0.701182 ^ 2 + 2 * (0.968182 - 0.702364) ^ 2 < 2 * e₂ ^ 2 + 2 * (e₁ - e₂) ^ 2 ∧
      2 * e₂ ^ 2 + 2 * (e₁ - e₂) ^ 2 < 2 * 0.702364 ^ 2 + 2 * (0.968674 - 0.701182) ^ 2 :=
    ⟨by linarith [hq.1, hqd.1], by linarith [hq.2, hqd.2]⟩
  have key := mul_mem_of_mem inv_sqrt_two_pi_sq_mem hQ (by norm_num) (by norm_num)
  rw [stdNormalPDF_neg, stdNormalPDF_neg, stdNormalPDF_eq_mul z₁, stdNormalPDF_eq_mul z₂]
  have e' : 5 * ((0 - (√(2 * π))⁻¹ * e₂) ^ 2 + ((√(2 * π))⁻¹ * e₂ - (√(2 * π))⁻¹ * e₁) ^ 2 +
      ((√(2 * π))⁻¹ * e₁ - (√(2 * π))⁻¹ * e₁) ^ 2 + ((√(2 * π))⁻¹ * e₁ - (√(2 * π))⁻¹ * e₂) ^ 2 +
      ((√(2 * π))⁻¹ * e₂ - 0) ^ 2) =
      5 * (((√(2 * π))⁻¹) ^ 2 * (2 * e₂ ^ 2 + 2 * (e₁ - e₂) ^ 2)) := by ring
  rw [e']
  constructor <;> norm_num at key ⊢ <;> linarith [key.1, key.2]

/-- **Six subclasses of probability `1/6`**: boundaries `-z₂`, `-z₁`, `0`, `z₁`, `z₂` with
`Φ(z₁) = 2/3` and `Φ(z₂) = 5/6`. -/
theorem subclassification_normal_six {z₁ z₂ : ℝ} (h₁ : cdf (gaussianReal 0 1) z₁ = 2 / 3)
    (h₂ : cdf (gaussianReal 0 1) z₂ = 5 / 6) :
    0.915 < 6 * ((0 - stdNormalPDF (-z₂)) ^ 2 + (stdNormalPDF (-z₂) - stdNormalPDF (-z₁)) ^ 2 +
        (stdNormalPDF (-z₁) - stdNormalPDF 0) ^ 2 + (stdNormalPDF 0 - stdNormalPDF z₁) ^ 2 +
        (stdNormalPDF z₁ - stdNormalPDF z₂) ^ 2 + (stdNormalPDF z₂ - 0) ^ 2) ∧
      6 * ((0 - stdNormalPDF (-z₂)) ^ 2 + (stdNormalPDF (-z₂) - stdNormalPDF (-z₁)) ^ 2 +
        (stdNormalPDF (-z₁) - stdNormalPDF 0) ^ 2 + (stdNormalPDF 0 - stdNormalPDF z₁) ^ 2 +
        (stdNormalPDF z₁ - stdNormalPDF z₂) ^ 2 + (stdNormalPDF z₂ - 0) ^ 2) < 0.925 := by
  obtain ⟨hl₁, hu₁⟩ := quantile_mem h₁
    (SubgroupInteraction.cdf_stdNormal_lt_of_poly (x := 0.4297) (c := 2 / 3) 4 (by norm_num)
      (by norm_num) (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial]))
    (SubgroupInteraction.lt_cdf_stdNormal_of_poly (x := 0.4317) 4 (by norm_num)
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial]))
  obtain ⟨hl₂, hu₂⟩ := quantile_mem h₂
    (SubgroupInteraction.cdf_stdNormal_lt_of_poly (x := 0.9664) (c := 5 / 6) 5 (by norm_num)
      (by norm_num) (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial]))
    (SubgroupInteraction.lt_cdf_stdNormal_of_poly (x := 0.9684) 5 (by norm_num)
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [gaussIntPoly, Finset.sum_range_succ, Nat.factorial]))
  have he₁ := exp_quantile_mem (eU := 0.911027) (eL := 0.911813) (by norm_num) hl₁ hu₁
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have he₂ := exp_quantile_mem (eU := 0.62569) (eL := 0.626903) (by norm_num) hl₂ hu₂
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  set e₁ := exp (-(z₁ ^ 2 / 2))
  set e₂ := exp (-(z₂ ^ 2 / 2))
  have hd : 0.911027 - 0.626903 < e₁ - e₂ ∧ e₁ - e₂ < 0.911813 - 0.62569 :=
    ⟨by linarith [he₁.1, he₂.2], by linarith [he₁.2, he₂.1]⟩
  have hd1 : 1 - 0.911813 < 1 - e₁ ∧ 1 - e₁ < 1 - 0.911027 :=
    ⟨by linarith [he₁.2], by linarith [he₁.1]⟩
  have hq := sq_mem_of_mem (by norm_num) he₂
  have hqd := sq_mem_of_mem (by norm_num) hd
  have hqd1 := sq_mem_of_mem (by norm_num) hd1
  have hQ : 2 * 0.62569 ^ 2 + 2 * (0.911027 - 0.626903) ^ 2 + 2 * (1 - 0.911813) ^ 2 <
        2 * e₂ ^ 2 + 2 * (e₁ - e₂) ^ 2 + 2 * (1 - e₁) ^ 2 ∧
      2 * e₂ ^ 2 + 2 * (e₁ - e₂) ^ 2 + 2 * (1 - e₁) ^ 2 <
        2 * 0.626903 ^ 2 + 2 * (0.911813 - 0.62569) ^ 2 + 2 * (1 - 0.911027) ^ 2 :=
    ⟨by linarith [hq.1, hqd.1, hqd1.1], by linarith [hq.2, hqd.2, hqd1.2]⟩
  have key := mul_mem_of_mem inv_sqrt_two_pi_sq_mem hQ (by norm_num) (by norm_num)
  rw [stdNormalPDF_neg, stdNormalPDF_neg, stdNormalPDF_eq_mul z₁, stdNormalPDF_eq_mul z₂,
    stdNormalPDF_eq_mul 0]
  have e0 : exp (-((0 : ℝ) ^ 2 / 2)) = 1 := by simp
  rw [e0]
  have e' : 6 * ((0 - (√(2 * π))⁻¹ * e₂) ^ 2 + ((√(2 * π))⁻¹ * e₂ - (√(2 * π))⁻¹ * e₁) ^ 2 +
      ((√(2 * π))⁻¹ * e₁ - (√(2 * π))⁻¹ * 1) ^ 2 + ((√(2 * π))⁻¹ * 1 - (√(2 * π))⁻¹ * e₁) ^ 2 +
      ((√(2 * π))⁻¹ * e₁ - (√(2 * π))⁻¹ * e₂) ^ 2 + ((√(2 * π))⁻¹ * e₂ - 0) ^ 2) =
      6 * (((√(2 * π))⁻¹) ^ 2 * (2 * e₂ ^ 2 + 2 * (e₁ - e₂) ^ 2 + 2 * (1 - e₁) ^ 2)) := by ring
  rw [e']
  constructor <;> norm_num at key ⊢ <;> linarith [key.1, key.2]

/-! ### The uniform covariate -/

/-- **Four subclasses of a uniform covariate**, shift `θ = 1/8`: the remaining bias is `1/32`,
the proportion of bias removed is `3/4`, and the proportion of variance removed is `15/16`. -/
theorem subclassification_uniform_example :
    remainingBias (fun _ : Fin 4 => (1 : ℝ) / 4) (fun j => uniformStratumMean 4 0 j)
        (fun j => uniformStratumMean 4 (1 / 8) j) = 1 / 32 ∧
      biasReduction (fun _ : Fin 4 => (1 : ℝ) / 4) (fun j => uniformStratumMean 4 0 j)
        (fun j => uniformStratumMean 4 (1 / 8) j) (uniformMean 0 1)
        (uniformMean (1 / 8) (1 + 1 / 8)) = 3 / 4 ∧
      1 - (∑ j : Fin 4, 1 / (4 : ℝ) * uniformVariance (j / 4) ((j + 1) / 4)) /
        uniformVariance 0 1 = 15 / 16 := by
  have h1 := uniform_remainingBias (k := 4) (by norm_num) (θ := 1 / 8) (by norm_num)
    (by norm_num)
  have h2 := uniform_biasReduction (k := 4) (by norm_num) (θ := 1 / 8) (by norm_num)
    (by norm_num)
  have h3 := (uniform_varianceReduction (k := 4) (by norm_num)).1
  push_cast at h1 h2 h3
  refine ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, by rw [h3]; norm_num⟩

/-! ### Instances of the general identities -/

/-- **Bias reduction does not depend on the scale of `x`**: means `M₁ = (0, 1)`, `M₂ = (0, 2)`,
`X₁ = 0`, `X₂ = 4`, equal weights, and the affine map `x ↦ 3 + 2 x`. Both reductions are
`7 / 8`. -/
theorem subclassification_linear_example :
    biasReduction (fun _ : Fin 2 => (1 : ℝ) / 2) (fun i => 3 + 2 * ![0, 1] i)
        (fun i => 3 + 2 * ![0, 2] i) (3 + 2 * 0) (3 + 2 * 4) = 7 / 8 ∧
      biasReduction (fun _ : Fin 2 => (1 : ℝ) / 2) ![0, 1] ![0, 2] 0 4 = 7 / 8 := by
  have h := biasReduction_affine (fun _ : Fin 2 => (1 : ℝ) / 2) ![0, 1] ![0, 2] 0 4 3
    (b := 2) two_ne_zero
  have h0 : biasReduction (fun _ : Fin 2 => (1 : ℝ) / 2) ![0, 1] ![0, 2] 0 4 = 7 / 8 := by
    simp [biasReduction, remainingBias, Fin.sum_univ_succ]
    norm_num
  exact ⟨h.trans h0, h0⟩

/-- **Merging subclasses lowers `∑ Aᵢ² / Pᵢ`**: three subclasses with `P = (1/4, 1/4, 1/2)`,
`A = (-3/10, -1/10, 2/5)` give `18/25`; merging the first two gives `16/25`. -/
theorem subclassification_refinement_example :
    betweenMoment ![1 / 4, 1 / 4, 1 / 2] ![-3 / 10, -1 / 10, 2 / 5] = 18 / 25 ∧
      betweenMoment (fun j : Fin 2 => ∑ i with ![0, 0, 1] i = j, ![1 / 4, 1 / 4, 1 / 2] i)
        (fun j : Fin 2 => ∑ i with ![0, 0, 1] i = j, ![-3 / 10, -1 / 10, 2 / 5] i) = 16 / 25 ∧
      betweenMoment (fun j : Fin 2 => ∑ i with ![0, 0, 1] i = j, ![1 / 4, 1 / 4, 1 / 2] i)
        (fun j : Fin 2 => ∑ i with ![0, 0, 1] i = j, ![-3 / 10, -1 / 10, 2 / 5] i) ≤
        betweenMoment ![(1 : ℝ) / 4, 1 / 4, 1 / 2] ![-3 / 10, -1 / 10, 2 / 5] := by
  have hP : ∀ i : Fin 3, (0 : ℝ) < ![1 / 4, 1 / 4, 1 / 2] i := by
    intro i; fin_cases i <;> norm_num
  refine ⟨?_, ?_, betweenMoment_le_of_refines ![0, 0, 1] hP⟩
  · simp [betweenMoment, Fin.sum_univ_succ]; norm_num
  · simp [betweenMoment, Fin.sum_univ_succ, Finset.sum_filter]; norm_num

/-- **Remaining bias as a difference of standardized means**: weights `(1/2, 1/2)`, subclass
means `(1, 2)` and `(2, 4)` give remaining bias `3/2`, at most the largest subclass difference
`2`. -/
theorem subclassification_standardization_example :
    remainingBias ![1 / 2, 1 / 2] ![1, 2] ![2, 4] = 3 / 2 ∧
      remainingBias ![(1 : ℝ) / 2, 1 / 2] ![1, 2] ![2, 4] =
        EffectMeasure.standardizedRisk ![1 / 2, 1 / 2] ![2, 4] -
          EffectMeasure.standardizedRisk ![1 / 2, 1 / 2] ![1, 2] ∧
      |remainingBias ![(1 : ℝ) / 2, 1 / 2] ![1, 2] ![2, 4]| ≤ 2 := by
  refine ⟨?_, remainingBias_eq_sub_standardizedRisk _ _ _, ?_⟩
  · simp [remainingBias, Fin.sum_univ_succ]; norm_num
  · refine abs_remainingBias_le (fun i => by fin_cases i <;> norm_num)
      (by simp [Fin.sum_univ_succ]; norm_num) fun i => ?_
    fin_cases i <;> norm_num [abs_of_nonneg]

/-- **Equation (4.4) for the normal density** on the subclass `(0, 1]`: the derivative of the
shifted proportion is `φ(0) - φ(1) > 0`. -/
theorem subclassification_shiftedMass_example :
    HasDerivAt (fun θ => ∫ x in (0 - θ)..(1 - θ), stdNormalPDF x)
        (stdNormalPDF 0 - stdNormalPDF 1) 0 ∧
      0 < stdNormalPDF 0 - stdNormalPDF 1 := by
  refine ⟨hasDerivAt_shiftedMass continuous_stdNormalPDF 0 1, ?_⟩
  rw [sub_pos, stdNormalPDF_eq_mul, stdNormalPDF_eq_mul]
  exact mul_lt_mul_of_pos_left (exp_lt_exp.2 (by norm_num)) (by positivity)

/-! ### Death rates adjusted for age -/

/-- The proportion of the excess of the cigar and pipe death rate `35.5` over the non smoker
rate `20.2` removed when the adjusted rate is `a`. -/
noncomputable def excessRemoved (a : ℝ) : ℝ := (35.5 - a) / (35.5 - 20.2)

/-- **The Canadian study** (Table 3, deaths per 1000 person years): adjustment for age with
two, three and the largest available number of subclasses gives the cigar and pipe rates `24.0`,
`21.2` and `19.8`, removing the proportions `115/153`, `143/153` and `157/153` of the excess; the
last exceeds `1`. -/
theorem subclassification_smoking_example :
    excessRemoved 24.0 = 115 / 153 ∧ excessRemoved 21.2 = 143 / 153 ∧
      excessRemoved 19.8 = 157 / 153 ∧ 1 < excessRemoved 19.8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [excessRemoved]

end Subclassification

end CausalInference
