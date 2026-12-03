/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.Distributions
public import CausalInference.BiasAnalysis.IndirectComparisonRankCorrelation

/-!
# Moments of the uniform and triangular laws on an interval

Uncertain inputs of a decision model are often given a uniform law on a range `[a, d]`, whose
variance `(d - a)² / 12` turns a reported range into a variance, or a triangular law with
minimum `a`, mode `m` and maximum `d`. The triangular law is the trapezoidal law
`BiasAnalysis.Distributions.trapezoidMeasure a m m d`, Lebesgue measure with the density
`triangularPDF a m d` (`trapezoidMeasure_eq_withDensity_triangularPDF`); it is a probability
measure and its distribution function is `trapezoidCDF a m m d` (`cdf_trapezoidMeasure`). This
file adds the closed form of that distribution function, the mode, and the first two moments.

## Main results

* `integral_id_cond_Icc`, `variance_id_cond_Icc`: the uniform law `volume[|Icc a d]` has mean
  `(a + d) / 2` and variance `(d - a)² / 12`.
* `cdf_triangular`: the distribution function is `0` up to `a`,
  `(x - a)² / ((d - a)(m - a))` on `[a, m]`, `1 - (d - x)² / ((d - a)(d - m))` on `[m, d]`, and
  `1` after `d`.
* `triangularPDF_le_mode`, `triangularPDF_mode`: the density is at most its value `2 / (d - a)`
  at the mode, right triangles `m = a` and `m = d` included.
* `integral_id_triangular`, `variance_id_triangular`: the mean is `(a + m + d) / 3` and the
  variance `(a² + m² + d² - a m - a d - m d) / 18`.
* `triangular_example`, `triangular_cdf_example`: the triangular law on `[0, 1]` with mode `1/4`
  has mean `5/12`, variance `13/288`, `F(1/8) = 1/16` and `F(1/2) = 2/3`; `uniform_example`: the
  uniform law on `[0.70, 0.95]` has variance `0.0625 / 12` and mean `0.825`.

## References

* G. C. Critchfield and K. E. Willard, *Probabilistic analysis of decision trees using Monte
  Carlo simulation*, Medical Decision Making 6 (1986), 85 to 92.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace CausalInference

namespace ParameterUncertaintyCompletion

open BiasAnalysis.Distributions

/-! ### The uniform law -/

/-- **Mean of the uniform law.** The uniform law on `[a, d]`, `a < d`, has mean `(a + d) / 2`. -/
theorem integral_id_cond_Icc {a d : ℝ} (had : a < d) :
    ∫ x, x ∂(volume[|Icc a d]) = (a + d) / 2 := by
  have hi : Integrable (fun x : ℝ => x) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (continuous_id.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one]⟩
  have h := BiasAnalysis.IndirectComparisonBias.integral_id_uniform
  simp only [id] at h
  rw [← map_affine_cond_Icc had, cond_Icc_zero_one,
    integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_const a) (hi.mul_const _), integral_const, integral_mul_const, h]
  simp
  ring

/-- **Variance of the uniform law.** The uniform law on `[a, d]`, `a < d`, has variance
`(d - a)² / 12`. -/
theorem variance_id_cond_Icc {a d : ℝ} (had : a < d) :
    Var[id; (volume[|Icc a d])] = (d - a) ^ 2 / 12 := by
  rw [← map_affine_cond_Icc had, cond_Icc_zero_one,
    variance_id_map (by fun_prop)]
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one]⟩
  change Var[fun u => a + id u * (d - a); _] = _
  rw [variance_const_add (by fun_prop), variance_mul_const,
    BiasAnalysis.IndirectComparisonBias.variance_id_uniform]
  ring

/-- **Instance.** The uniform law on `[0.70, 0.95]`, a range of width `0.25`, has variance
`0.25² / 12 = 0.0625 / 12` and mean `0.825`. -/
theorem uniform_example : Var[id; (volume[|Icc (0.70 : ℝ) 0.95])] = 0.0625 / 12 ∧
    ∫ x, x ∂(volume[|Icc (0.70 : ℝ) 0.95]) = 0.825 := by
  rw [variance_id_cond_Icc (by norm_num), integral_id_cond_Icc (by norm_num)]
  norm_num

/-! ### The triangular law -/

variable {a m d : ℝ}

/-- The triangular distribution function with minimum `a`, mode `m` and maximum `d`. -/
noncomputable def triangularCDF (a m d x : ℝ) : ℝ :=
  if x ≤ a then 0
  else if x ≤ m then (x - a) ^ 2 / ((d - a) * (m - a))
  else if x ≤ d then 1 - (d - x) ^ 2 / ((d - a) * (d - m))
  else 1

/-- **Distribution function of the triangular law.** -/
theorem cdf_triangular (ham : a ≤ m) (hmd : m ≤ d) (had : a < d) :
    (cdf (trapezoidMeasure a m m d) : ℝ → ℝ) = triangularCDF a m d := by
  rw [cdf_trapezoidMeasure ham le_rfl hmd had]
  funext x
  have hD : d + m - a - m = d - a := by ring
  unfold trapezoidCDF triangularCDF
  rw [hD]
  split_ifs <;> first | rfl | ring

/-- **The mode maximizes the triangular density.** -/
theorem triangularPDF_le_mode (ham : a ≤ m) (had : a < d) (x : ℝ) :
    triangularPDF a m d x ≤ triangularPDF a m d m := by
  rw [← trapezoidPDF_eq_triangularPDF, ← trapezoidPDF_eq_triangularPDF]
  exact trapezoidPDF_le_mode ham le_rfl had x ⟨le_rfl, le_rfl⟩

/-- The value of the triangular density at the mode is `2 / (d - a)`. -/
theorem triangularPDF_mode (ham : a ≤ m) : triangularPDF a m d m = 2 / (d - a) := by
  unfold triangularPDF
  rw [ite_eq_right (not_lt.2 ham), ite_eq_right (lt_irrefl m), ite_eq_left le_rfl]

lemma triangularPDF_nonneg (had : a < d) (x : ℝ) : 0 ≤ triangularPDF a m d x := by
  rw [← trapezoidPDF_eq_triangularPDF]; exact trapezoidPDF_nonneg le_rfl had x

lemma measurable_triangularPDF : Measurable (triangularPDF a m d) := by
  have h := measurable_trapezoidPDF a m m d
  have e : trapezoidPDF a m m d = triangularPDF a m d :=
    funext (trapezoidPDF_eq_triangularPDF a m d)
  rwa [e] at h

lemma triangularPDF_of_mem_left (x : ℝ) (hx : x ∈ Ioc a m) :
    triangularPDF a m d x = 2 * (x - a) / ((d - a) * (m - a)) := by
  obtain ⟨h1, h2⟩ := hx
  unfold triangularPDF
  rw [ite_eq_right (by linarith : ¬ x < a)]
  rcases h2.lt_or_eq with h | rfl
  · rw [ite_eq_left h]
  · rw [ite_eq_right (lt_irrefl x), ite_eq_left le_rfl]
    have : x - a ≠ 0 := by linarith
    field_simp

lemma triangularPDF_of_mem_right (ham : a ≤ m) (x : ℝ) (hx : x ∈ Ioc m d) :
    triangularPDF a m d x = 2 * (d - x) / ((d - a) * (d - m)) := by
  obtain ⟨h1, h2⟩ := hx
  unfold triangularPDF
  rw [ite_eq_right (by linarith : ¬ x < a), ite_eq_right (by linarith : ¬ x < m),
    ite_eq_right (by linarith : ¬ x ≤ m)]
  rcases h2.lt_or_eq with h | rfl
  · rw [ite_eq_left h]
  · rw [ite_eq_right (lt_irrefl x)]; simp

/-- **Integrals against the triangular law.** For a continuous `g`, the integral of `g` against
the triangular law is the sum of the integrals of `g` times the rising and the falling ramps. -/
theorem integral_triangular (ham : a ≤ m) (hmd : m ≤ d) (had : a < d) {g : ℝ → ℝ}
    (hg : Continuous g) :
    ∫ x, g x ∂(trapezoidMeasure a m m d) =
      (∫ x in a..m, g x * (2 * (x - a) / ((d - a) * (m - a)))) +
        ∫ x in m..d, g x * (2 * (d - x) / ((d - a) * (d - m))) := by
  rw [trapezoidMeasure_eq_withDensity_triangularPDF ham hmd had,
    integral_withDensity_eq_integral_toReal_smul measurable_triangularPDF.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (triangularPDF_nonneg had _), smul_eq_mul]
  have hout : ∀ x ∉ Icc a d, triangularPDF a m d x * g x = 0 := by
    intro x hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    unfold triangularPDF
    rcases hx with h | h
    · rw [ite_eq_left h, zero_mul]
    · rw [ite_eq_right (by linarith : ¬ x < a), ite_eq_right (by linarith : ¬ x < m),
        ite_eq_right (by linarith : ¬ x ≤ m), ite_eq_right (by linarith : ¬ x < d), zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le had.le]
  have hL : EqOn (fun x => g x * (2 * (x - a) / ((d - a) * (m - a))))
      (fun x => triangularPDF a m d x * g x) (Ι a m) := fun x hx => by
    rw [uIoc_of_le ham] at hx
    simp only [triangularPDF_of_mem_left x hx, mul_comm]
  have hR : EqOn (fun x => g x * (2 * (d - x) / ((d - a) * (d - m))))
      (fun x => triangularPDF a m d x * g x) (Ι m d) := fun x hx => by
    rw [uIoc_of_le hmd] at hx
    simp only [triangularPDF_of_mem_right ham x hx, mul_comm]
  have h1 : IntervalIntegrable (fun x => triangularPDF a m d x * g x) volume a m :=
    ((by fun_prop : Continuous fun x => g x * (2 * (x - a) / ((d - a) * (m - a))))
      |>.intervalIntegrable a m).congr hL
  have h2 : IntervalIntegrable (fun x => triangularPDF a m d x * g x) volume m d :=
    ((by fun_prop : Continuous fun x => g x * (2 * (d - x) / ((d - a) * (d - m))))
      |>.intervalIntegrable m d).congr hR
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => (hL hx).symm),
    intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => (hR hx).symm)]

lemma integral_left_ramp (k : ℕ) (a m d : ℝ) :
    ∫ x in a..m, x ^ k * (2 * (x - a) / ((d - a) * (m - a))) =
      2 / ((d - a) * (m - a)) * ((m ^ (k + 2) - a ^ (k + 2)) / (k + 2) -
        a * ((m ^ (k + 1) - a ^ (k + 1)) / (k + 1))) := by
  have e : (fun x : ℝ => x ^ k * (2 * (x - a) / ((d - a) * (m - a)))) =
      fun x => 2 / ((d - a) * (m - a)) * (x ^ (k + 1) - a * x ^ k) := by
    funext x; ring
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((continuous_pow _).intervalIntegrable _ _)
      (((continuous_pow _).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  push_cast
  ring

lemma integral_right_ramp (k : ℕ) (a m d : ℝ) :
    ∫ x in m..d, x ^ k * (2 * (d - x) / ((d - a) * (d - m))) =
      2 / ((d - a) * (d - m)) * (d * ((d ^ (k + 1) - m ^ (k + 1)) / (k + 1)) -
        (d ^ (k + 2) - m ^ (k + 2)) / (k + 2)) := by
  have e : (fun x : ℝ => x ^ k * (2 * (d - x) / ((d - a) * (d - m)))) =
      fun x => 2 / ((d - a) * (d - m)) * (d * x ^ k - x ^ (k + 1)) := by
    funext x; ring
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (((continuous_pow _).intervalIntegrable _ _).const_mul _)
      ((continuous_pow _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  push_cast
  ring

lemma integral_pow_triangular (ham : a ≤ m) (hmd : m ≤ d) (had : a < d) (k : ℕ) :
    ∫ x, x ^ k ∂(trapezoidMeasure a m m d) =
      2 / ((d - a) * (m - a)) * ((m ^ (k + 2) - a ^ (k + 2)) / (k + 2) -
          a * ((m ^ (k + 1) - a ^ (k + 1)) / (k + 1))) +
        2 / ((d - a) * (d - m)) * (d * ((d ^ (k + 1) - m ^ (k + 1)) / (k + 1)) -
          (d ^ (k + 2) - m ^ (k + 2)) / (k + 2)) := by
  rw [integral_triangular ham hmd had (continuous_pow k), integral_left_ramp, integral_right_ramp]

/-- **Mean of the triangular law.** For `a ≤ m ≤ d` with `a < d`, the triangular law with
minimum `a`, mode `m` and maximum `d` has mean `(a + m + d) / 3`. -/
theorem integral_id_triangular (ham : a ≤ m) (hmd : m ≤ d) (had : a < d) :
    ∫ x, x ∂(trapezoidMeasure a m m d) = (a + m + d) / 3 := by
  have h := integral_pow_triangular ham hmd had 1
  simp only [pow_one] at h
  rw [h]
  have hda : d - a ≠ 0 := by linarith
  rcases ham.lt_or_eq with ham' | rfl <;> rcases hmd.lt_or_eq with hmd' | rfl
  · have : m - a ≠ 0 := by linarith
    have : d - m ≠ 0 := by linarith
    field_simp; ring
  · simp; field_simp; ring
  · simp; field_simp; ring
  · exact absurd had (lt_irrefl _)

lemma integral_sq_triangular (ham : a ≤ m) (hmd : m ≤ d) (had : a < d) :
    ∫ x, x ^ 2 ∂(trapezoidMeasure a m m d) =
      (a ^ 2 + m ^ 2 + d ^ 2 + a * m + a * d + m * d) / 6 := by
  rw [integral_pow_triangular ham hmd had 2]
  have hda : d - a ≠ 0 := by linarith
  rcases ham.lt_or_eq with ham' | rfl <;> rcases hmd.lt_or_eq with hmd' | rfl
  · have : m - a ≠ 0 := by linarith
    have : d - m ≠ 0 := by linarith
    field_simp; ring
  · simp; field_simp; ring
  · simp; field_simp; ring
  · exact absurd had (lt_irrefl _)

lemma ae_mem_Icc_triangular (ham : a ≤ m) (hmd : m ≤ d) (had : a < d) :
    ∀ᵐ x ∂(trapezoidMeasure a m m d), x ∈ Icc a d := by
  rw [ae_iff]
  have hcompl : {x | ¬ x ∈ Icc a d} ⊆ Iic a \ {a} ∪ Ioi d := by
    intro x hx
    simp only [mem_ofPred_eq, mem_Icc, not_and_or, not_le] at hx
    rcases hx with h | h
    · left; exact ⟨h.le, h.ne⟩
    · right; exact h
  refine measure_mono_null hcompl (measure_union_null ?_ ?_)
  · refine measure_mono_null sdiff_subset ?_
    rw [trapezoidMeasure_Iic ham le_rfl hmd had, trapezoidCDF_of_le le_rfl, ENNReal.ofReal_zero]
  · rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
      trapezoidMeasure_Iic ham le_rfl hmd had, trapezoidCDF_of_ge ham le_rfl hmd had le_rfl,
      ENNReal.ofReal_one, tsub_self]

/-- **Variance of the triangular law.** For `a ≤ m ≤ d` with `a < d`, the triangular law has
variance `(a² + m² + d² - a m - a d - m d) / 18`. -/
theorem variance_id_triangular (ham : a ≤ m) (hmd : m ≤ d) (had : a < d) :
    Var[id; trapezoidMeasure a m m d] = (a ^ 2 + m ^ 2 + d ^ 2 - a * m - a * d - m * d) / 18 := by
  have hL : MemLp (id : ℝ → ℝ) 2 (trapezoidMeasure a m m d) := by
    refine MemLp.of_bound measurable_id.aestronglyMeasurable (max |a| |d|) ?_
    filter_upwards [ae_mem_Icc_triangular ham hmd had] with x hx
    rw [id, Real.norm_eq_abs, abs_le]
    constructor
    · linarith [le_max_left |a| |d|, neg_abs_le a, hx.1]
    · linarith [le_max_right |a| |d|, le_abs_self d, hx.2]
  rw [variance_eq_sub hL]
  have h1 := integral_id_triangular ham hmd had
  have h2 := integral_sq_triangular ham hmd had
  simp only [Pi.pow_apply, id] at h1 h2 ⊢
  rw [h1, h2]
  ring

/-- **Instance.** The triangular law on `[0, 1]` with mode `1/4` has mean `5/12` and variance
`(1/16 + 1 - 1/4) / 18 = 13/288`. -/
theorem triangular_example :
    ∫ x, x ∂(trapezoidMeasure 0 (1 / 4) (1 / 4) 1) = 5 / 12 ∧
      Var[id; trapezoidMeasure 0 (1 / 4) (1 / 4) 1] = 13 / 288 ∧
      triangularPDF 0 (1 / 4) 1 (1 / 4) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_id_triangular (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [variance_id_triangular (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [triangularPDF_mode (by norm_num)]; norm_num

/-- **Instance of the distribution function and of the mode.** For the triangular law on `[0, 1]`
with mode `1/4`, `F(1/8) = 1/16` and `F(1/2) = 2/3`, and the density at `1/2`, `4/3`, is at most
its value `2` at the mode. -/
theorem triangular_cdf_example :
    cdf (trapezoidMeasure 0 (1 / 4) (1 / 4) 1) (1 / 8) = 1 / 16 ∧
      cdf (trapezoidMeasure 0 (1 / 4) (1 / 4) 1) (1 / 2) = 2 / 3 ∧
      triangularPDF 0 (1 / 4) 1 (1 / 2) = 4 / 3 ∧
      triangularPDF 0 (1 / 4) 1 (1 / 2) ≤ triangularPDF 0 (1 / 4) 1 (1 / 4) := by
  rw [cdf_triangular (by norm_num) (by norm_num) (by norm_num)]
  refine ⟨?_, ?_, ?_, triangularPDF_le_mode (by norm_num) (by norm_num) _⟩
  · norm_num [triangularCDF]
  · norm_num [triangularCDF]
  · norm_num [triangularPDF]

end ParameterUncertaintyCompletion

end CausalInference
