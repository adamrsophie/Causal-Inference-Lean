/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.ParameterUncertaintyCompletion
public import CausalInference.BiasAnalysis.DistributionsExamples
public import CausalInference.Estimation.ExponentialDispersionInstances
public import CausalInference.NetworkMetaAnalysis.ProbitAggregation

/-!
# Lower bound fitting in the tails of the logistic normal approximation

The probit approximation to the logit normal mean gives the unsquared equations
`μ - z s = B` and `μ = q √(s² + (M / q)²)`. For positive standard deviation, the admissible
lower bounds are the range of `q √(s² + (M / q)²) - z s` on `s > 0`.

## Main results

* `logitNormalFit_tail_exists_iff`: complete existence criterion for `z ≤ |q|`.
* `logit_strictMonoOn_unitInterval`, `logitNormalFit_probability_tail_exists_iff`: on the
  probability scale the negative tail requires `b < m`, the positive boundary requires
  `1/2 < b < m`, and the positive far tail has an attained lower threshold.
* `logitNormalFit_below_mean_not_sufficient`: a lower bound below the mean need not fit.

## References

* P. Doubilet, C. B. Begg, M. C. Weinstein, P. Braun and B. J. McNeil, *Probabilistic
  sensitivity analysis using Monte Carlo simulation: a practical approach*, Medical Decision
  Making 5 (1985), 157 to 177.
-/

@[expose] public section

namespace CausalInference.ParameterUncertaintyCompletion

open MeasureTheory ProbabilityTheory Set EffectMeasure

private theorem tail_range_neg {z q a B : ℝ} (hz : 0 < z) (hq : q < 0) (ha : 0 ≤ a) :
    (∃ s : ℝ, 0 < s ∧ q * √(s ^ 2 + a ^ 2) - z * s = B) ↔ B < q * a := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    have h := mul_le_mul_of_nonpos_left
      (Real.le_sqrt_of_sq_le (show a ^ 2 ≤ s ^ 2 + a ^ 2 by linarith [sq_nonneg s])) hq.le
    linarith [mul_pos hz hs]
  · intro hB
    let f := fun s : ℝ => q * √(s ^ 2 + a ^ 2) - z * s
    have hf : Continuous f := by dsimp [f]; fun_prop
    let r := (|B| + 1) / z
    have hr : 0 < r := div_pos (by linarith [abs_nonneg B]) hz
    have hf0 : B < f 0 := by simpa [f, Real.sqrt_sq ha] using hB
    have hfr : f r < B := by
      have he : z * r = |B| + 1 := by dsimp [r]; rw [mul_div_cancel₀ _ hz.ne']
      have hn := mul_nonpos_of_nonpos_of_nonneg hq.le (Real.sqrt_nonneg (r ^ 2 + a ^ 2))
      dsimp [f]
      linarith [neg_abs_le B]
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc' hr.le hf.continuousOn ⟨hfr.le, hf0.le⟩
    exact ⟨s, hs.1.lt_of_ne (fun e => (ne_of_gt hf0) (e ▸ he)), he⟩

private theorem tail_range_eq {z a B : ℝ} (hz : 0 < z) (ha : 0 < a) :
    (∃ s : ℝ, 0 < s ∧ z * √(s ^ 2 + a ^ 2) - z * s = B) ↔ 0 < B ∧ B < z * a := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    have h₁ : s < √(s ^ 2 + a ^ 2) := (Real.lt_sqrt hs.le).2 (by nlinarith)
    have h₂ : √(s ^ 2 + a ^ 2) < s + a := by
      apply (Real.sqrt_lt (by positivity) (by positivity)).2
      nlinarith [mul_pos hs ha]
    exact ⟨by linarith [mul_lt_mul_of_pos_left h₁ hz], by linarith [mul_lt_mul_of_pos_left h₂ hz]⟩
  · rintro ⟨hB, hBa⟩
    let t := B / z
    have ht : 0 < t := div_pos hB hz
    have hta : t < a := (div_lt_iff₀ hz).2 (by linarith)
    let s := (a ^ 2 - t ^ 2) / (2 * t)
    have hs : 0 < s :=
      div_pos (by nlinarith [mul_pos (sub_pos.2 hta) (add_pos ha ht)]) (by positivity)
    have he : s * (2 * t) = a ^ 2 - t ^ 2 := by dsimp [s]; field_simp
    have hsqrt : √(s ^ 2 + a ^ 2) = s + t := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      nlinarith
    have hzt : z * t = B := by dsimp [t]; rw [mul_div_cancel₀ _ hz.ne']
    exact ⟨s, hs, by rw [hsqrt, mul_add, hzt]; ring⟩

private theorem tail_range_pos {z q a B : ℝ} (hz : 0 < z) (hq : z < q) (ha : 0 < a) :
    (∃ s : ℝ, 0 < s ∧ q * √(s ^ 2 + a ^ 2) - z * s = B) ↔
      a * √(q ^ 2 - z ^ 2) ≤ B := by
  have hq0 := hz.trans hq
  have hd0 : 0 < q ^ 2 - z ^ 2 := by nlinarith [mul_pos (sub_pos.2 hq) (add_pos hq0 hz)]
  let d := √(q ^ 2 - z ^ 2)
  have hd : 0 < d := Real.sqrt_pos.2 hd0
  have hd2 : d ^ 2 = q ^ 2 - z ^ 2 := Real.sq_sqrt hd0.le
  let f := fun s : ℝ => q * √(s ^ 2 + a ^ 2) - z * s
  have f_sq (s : ℝ) :
      (q * √(s ^ 2 + a ^ 2)) ^ 2 - (z * s + a * d) ^ 2 = (d * s - z * a) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linear_combination -(a ^ 2 + s ^ 2) * hd2
  have flo (s : ℝ) (hs : 0 ≤ s) : a * d ≤ f s := by
    have hnon : 0 ≤ q * √(s ^ 2 + a ^ 2) := by positivity
    have hnon' : 0 ≤ z * s + a * d := by positivity
    dsimp [f]
    nlinarith [f_sq s, sq_nonneg (d * s - z * a)]
  change (∃ s : ℝ, 0 < s ∧ f s = B) ↔ _
  refine ⟨fun ⟨s, hs, he⟩ => he ▸ flo s hs.le, fun hB => ?_⟩
  let t := z * a / d
  have ht : 0 < t := by dsimp [t]; positivity
  have hdt : d * t = z * a := by dsimp [t]; rw [mul_div_cancel₀ _ hd.ne']
  have hft : f t = a * d := by
    have hh := f_sq t
    rw [hdt, sub_self] at hh
    have hnon : 0 ≤ q * √(t ^ 2 + a ^ 2) := by positivity
    have hnon' : 0 ≤ z * t + a * d := by positivity
    dsimp [f]
    nlinarith
  let r := t + (|B| + 1) / (q - z)
  have htr : t ≤ r := le_add_of_nonneg_right (div_nonneg (by positivity) (sub_nonneg.2 hq.le))
  have hfr : B ≤ f r := by
    have hr : 0 ≤ r := ht.le.trans htr
    have hle : r ≤ √(r ^ 2 + a ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg a])
    have he : (q - z) * r = (q - z) * t + (|B| + 1) := by
      dsimp [r]; rw [mul_add, mul_div_cancel₀ _ (sub_pos.2 hq).ne']
    have hh := mul_le_mul_of_nonneg_left hle hq0.le
    dsimp [f]
    nlinarith [le_abs_self B, mul_nonneg (sub_nonneg.2 hq.le) ht.le]
  have hf : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc htr hf.continuousOn ⟨hft ▸ hB, hfr⟩
  exact ⟨s, ht.trans_le hs.1, he⟩

/-- The lower bound on the logit scale for the two fitting equations when `z ≤ |q|`.
The positive critical index has a separate zero-logit case with constant bound. -/
theorem logitNormalFit_tail_exists_iff {z q B M : ℝ} (hz : 0 < z) (hq : z ≤ |q|) :
    (∃ μ s : ℝ, 0 < s ∧ μ - z * s = B ∧ μ = q * √(s ^ 2 + (M / q) ^ 2)) ↔
      if q < 0 then B < q * |M / q|
      else if q = z then
        if M = 0 then B = 0 else 0 < B ∧ B < |M|
      else if M = 0 then 0 < B else |M / q| * √(q ^ 2 - z ^ 2) ≤ B := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq; linarith
  let a := |M / q|
  have ha : 0 ≤ a := abs_nonneg _
  have ha2 : a ^ 2 = (M / q) ^ 2 := sq_abs _
  have hfit :
      (∃ μ s : ℝ, 0 < s ∧ μ - z * s = B ∧ μ = q * √(s ^ 2 + (M / q) ^ 2)) ↔
        ∃ s : ℝ, 0 < s ∧ q * √(s ^ 2 + a ^ 2) - z * s = B := by
    rw [ha2]
    exact ⟨fun ⟨μ, s, hs, hB, hμ⟩ => ⟨s, hs, hμ ▸ hB⟩, fun ⟨s, hs, hB⟩ =>
      ⟨_, s, hs, hB, rfl⟩⟩
  rw [hfit]
  split_ifs with hn he hm hm
  · exact tail_range_neg hz hn ha
  · subst q M
    simp only [a, zero_div, abs_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    exact ⟨fun ⟨s, hs, h⟩ => by rw [abs_of_pos hs, sub_self] at h; exact h.symm,
      fun h => ⟨1, one_pos, by simp [h]⟩⟩
  · subst q
    have ha' : 0 < a := abs_pos.2 (div_ne_zero hm hz.ne')
    have he : z * a = |M| := by
      dsimp [a]; rw [abs_div, abs_of_pos hz, mul_div_cancel₀ _ hz.ne']
    rw [← he]
    exact tail_range_eq hz ha'
  · subst M
    have hqz : z ≤ q := (abs_of_nonneg (not_lt.1 hn)) ▸ hq
    have hp : 0 < q - z := sub_pos.2 (lt_of_le_of_ne hqz (Ne.symm he))
    simp only [a, zero_div, abs_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    refine ⟨fun ⟨s, hs, h⟩ => ?_, fun hB => ⟨B / (q - z), div_pos hB hp, ?_⟩⟩
    · rw [abs_of_pos hs, ← sub_mul] at h
      exact h ▸ mul_pos hp hs
    · rw [abs_of_pos (div_pos hB hp), ← sub_mul, mul_div_cancel₀ _ hp.ne']
  · have hp : z < q := lt_of_le_of_ne ((abs_of_nonneg (not_lt.1 hn)) ▸ hq) (Ne.symm he)
    exact tail_range_pos hz hp (abs_pos.2 (div_ne_zero hm hq0))

/-- The logit is strictly increasing on the open probability interval. -/
theorem logit_strictMonoOn_unitInterval : StrictMonoOn logit (Ioo (0 : ℝ) 1) := by
  intro x hx y hy h
  rw [logit_eq_log_sub_log hx.1 hx.2, logit_eq_log_sub_log hy.1 hy.2]
  have hp := Real.log_lt_log hx.1 h
  have hn := Real.log_lt_log (sub_pos.2 hy.2) (sub_lt_sub_left h 1)
  linarith

/-- With `m = Φ(q)`, the negative tail requires a lower bound below the mean. At the
positive critical index the bound is between one half and the mean. Beyond that index,
the bound is at least the inverse logit of the attained minimum on the logit scale. -/
theorem logitNormalFit_probability_tail_exists_iff {z q b m : ℝ}
    (hz : 0 < z) (hq : z ≤ |q|) (hb : b ∈ Ioo (0 : ℝ) 1) (hm : m ∈ Ioo (0 : ℝ) 1)
    (hqm : cdf (gaussianReal 0 1) q = m) :
    (∃ μ s : ℝ, 0 < s ∧ μ - z * s = logit b ∧
      μ = q * √(s ^ 2 + (logit m / q) ^ 2)) ↔
      if q < 0 then b < m
      else if q = z then 1 / 2 < b ∧ b < m
      else Real.sigmoid (|logit m / q| * √(q ^ 2 - z ^ 2)) ≤ b := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hlog : logit (1 / 2) = 0 := by norm_num [logit_eq_log_div]
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq; linarith
  have hΦ : StrictMono (cdf (gaussianReal 0 1)) :=
    NetworkMetaAnalysis.strictMono_cdf_gaussianReal
  have hsign : (q < 0 → logit m < 0) ∧ (0 < q → 0 < logit m) := by
    constructor <;> intro h
    · have h' := hΦ h
      rw [hqm, BiasAnalysis.Distributions.cdf_stdNormal_zero] at h'
      simpa only [hlog] using logit_strictMonoOn_unitInterval hm hhalf h'
    · have h' := hΦ h
      rw [hqm, BiasAnalysis.Distributions.cdf_stdNormal_zero] at h'
      simpa only [hlog] using logit_strictMonoOn_unitInterval hhalf hm h'
  have hM : logit m ≠ 0 := (lt_or_gt_of_ne hq0).elim
    (fun h => (hsign.1 h).ne) (fun h => (hsign.2 h).ne')
  have hMq : 0 ≤ logit m * q := (lt_or_gt_of_ne hq0).elim
    (fun h => (mul_pos_of_neg_of_neg (hsign.1 h) h).le)
    (fun h => (mul_pos (hsign.2 h) h).le)
  rw [logitNormalFit_tail_exists_iff hz hq, mul_abs_div_of_mul_nonneg hq0 hMq]
  simp only [ite_eq_right hM]
  split_ifs with hn he
  · exact logit_strictMonoOn_unitInterval.lt_iff_lt hb hm
  · rw [abs_of_pos (hsign.2 (he.symm ▸ hz)), ← hlog]
    exact and_congr (logit_strictMonoOn_unitInterval.lt_iff_lt hhalf hb)
      (logit_strictMonoOn_unitInterval.lt_iff_lt hb hm)
  · have heq := ExpDispersion.sigmoid_logit hb.1 hb.2
    simpa only [heq] using
      (Real.sigmoid_strictMono.le_iff_le (a := |logit m / q| * √(q ^ 2 - z ^ 2))
        (b := logit b)).symm

/-- At the positive critical index `q = z = 1`, the lower bound `1/2` is below the mean
`Φ(1)`, but there is no positive standard deviation solving the two equations. -/
theorem logitNormalFit_below_mean_not_sufficient :
    let m := cdf (gaussianReal 0 1) 1
    (1 / 2 : ℝ) < m ∧ ¬ (∃ μ s : ℝ, 0 < s ∧ μ - 1 * s = logit (1 / 2) ∧
      μ = 1 * √(s ^ 2 + (logit m / 1) ^ 2)) := by
  intro m
  have hm : (1 / 2 : ℝ) < m := by
    have h := NetworkMetaAnalysis.strictMono_cdf_gaussianReal (show (0 : ℝ) < 1 by norm_num)
    rwa [BiasAnalysis.Distributions.cdf_stdNormal_zero] at h
  refine ⟨hm, ?_⟩
  rw [logitNormalFit_probability_tail_exists_iff (by norm_num) (by norm_num)
    (by constructor <;> norm_num) (NetworkMetaAnalysis.cdf_gaussianReal_mem_Ioo 1) rfl]
  norm_num

end CausalInference.ParameterUncertaintyCompletion
