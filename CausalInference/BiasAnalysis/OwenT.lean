/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.DistributionsExamples
public import CausalInference.NetworkMetaRegression.CalibrationSurvival
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Owen's T function

## Main definitions

* `owenKernel`: the unnormalized integrand.
* `owenT`: the oriented integral defining Owen's T function.

## Main results

* `owenT_zero_right`, `owenT_zero_left`, `owenT_neg_right`, `owenT_neg_left`: special values
  and symmetries.
* `strictMono_owenT`, `owenT_le_exp_mul_arctan`: monotonicity and an exponential bound.

* `hasDerivAt_owenT`, `owenT_one`: the threshold derivative and the value at unit slope.

## References

* D. B. Owen (1956), Tables for computing bivariate normal probabilities,
  Annals of Mathematical Statistics 27, 1075 to 1090.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Real

namespace CausalInference.BiasAnalysis

/-- The unnormalized integrand in Owen's T function. -/
noncomputable def owenKernel (h x : ℝ) : ℝ :=
  exp (-(h ^ 2 * (1 + x ^ 2) / 2)) / (1 + x ^ 2)

private theorem continuous_owenKernel (h : ℝ) : Continuous (owenKernel h) := by
  unfold owenKernel
  exact Continuous.div (by fun_prop) (by fun_prop) fun _ => by positivity

/-- Owen's T function, with an oriented integral for negative slopes. -/
noncomputable def owenT (h a : ℝ) : ℝ :=
  (∫ x in 0..a, owenKernel h x) / (2 * π)

/-- The T function vanishes at slope zero. -/
theorem owenT_zero_right (h : ℝ) : owenT h 0 = 0 := by simp [owenT]

/-- At threshold zero the T function is the arctangent divided by twice pi. -/
theorem owenT_zero_left (a : ℝ) : owenT 0 a = arctan a / (2 * π) := by
  simp [owenT, owenKernel, one_div, integral_inv_one_add_sq]

/-- The T function is odd in its slope. -/
theorem owenT_neg_right (h a : ℝ) : owenT h (-a) = -owenT h a := by
  have he : (fun x => owenKernel h (-x)) = owenKernel h := by
    funext x
    simp [owenKernel]
  have hi := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a) (owenKernel h)
  rw [he, neg_zero, intervalIntegral.integral_symm 0 (-a)] at hi
  rw [owenT, owenT, hi, neg_div, neg_neg]

/-- The T function is even in its threshold. -/
theorem owenT_neg_left (h a : ℝ) : owenT (-h) a = owenT h a := by
  simp [owenT, owenKernel]

/-- The T function is strictly increasing in its slope on the whole real line. -/
theorem strictMono_owenT (h : ℝ) : StrictMono (owenT h) := by
  intro a b hab
  have hc := continuous_owenKernel h
  have hp : 0 < ∫ x in a..b, owenKernel h x :=
    intervalIntegral.integral_pos hab hc.continuousOn
      (fun x _ => (div_pos (exp_pos _) (by positivity) : 0 < owenKernel h x).le)
      ⟨a, ⟨le_rfl, hab.le⟩, div_pos (exp_pos _) (by positivity)⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a b)
  unfold owenT
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- For nonnegative slopes, the threshold bounds the T function by a scaled arctangent. -/
theorem owenT_le_exp_mul_arctan (h : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    owenT h a ≤ (arctan a / (2 * π)) * exp (-(h ^ 2 / 2)) := by
  have hc : Continuous fun x : ℝ => exp (-(h ^ 2 / 2)) * owenKernel 0 x :=
    continuous_const.mul (continuous_owenKernel 0)
  have hi := intervalIntegral.integral_mono (μ := volume) ha
    ((continuous_owenKernel h).intervalIntegrable 0 a) (hc.intervalIntegrable 0 a)
    (show owenKernel h ≤ fun x => exp (-(h ^ 2 / 2)) * owenKernel 0 x from fun x => by
      simp only [owenKernel, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div, neg_zero,
        exp_zero, ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by nlinarith [sq_nonneg (h * x)]))
        (by positivity))
  rw [intervalIntegral.integral_const_mul] at hi
  have hb := div_le_div_of_nonneg_right hi (show 0 ≤ 2 * π by positivity)
  rw [mul_div_assoc, ← owenT, ← owenT, owenT_zero_left, mul_comm] at hb
  exact hb

private theorem hasDerivAt_owenKernel (h x : ℝ) :
    HasDerivAt (fun t => owenKernel t x) (-h * exp (-(h ^ 2 * (1 + x ^ 2) / 2))) h := by
  unfold owenKernel
  have hd := ((((hasDerivAt_id h).pow 2).mul_const (1 + x ^ 2)).div_const 2).neg.exp.div_const
    (1 + x ^ 2)
  convert hd using 1
  · rfl
  · simp only [Pi.neg_apply, Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, mul_one]
    have hx : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp
    ring

private theorem integral_owenKernel_derivative (h a : ℝ) :
    (∫ x in 0..a, -h * exp (-(h ^ 2 * (1 + x ^ 2) / 2))) =
      -(2 * π) * gaussianPDFReal 0 1 h * (cdf (gaussianReal 0 1) (a * h) - 1 / 2) := by
  set s := √(2 * π) with hsdef
  have hs : 0 < s := by positivity
  have hsq : s ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  have hp (x : ℝ) : gaussianPDFReal 0 1 x = s⁻¹ * exp (-(x ^ 2 / 2)) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, hsdef]
    ring_nf
  have hd (x : ℝ) :
      HasDerivAt (fun t => (-s * exp (-(h ^ 2 / 2))) * cdf (gaussianReal 0 1) (t * h))
        (-h * exp (-(h ^ 2 * (1 + x ^ 2) / 2))) x := by
    have H := ((NetworkMetaRegression.hasDerivAt_cdf_stdNormal (x * h)).comp x
      ((hasDerivAt_id x).mul_const h)).const_mul (-s * exp (-(h ^ 2 / 2)))
    convert H using 1
    · rfl
    · rw [hp, show -(h ^ 2 * (1 + x ^ 2) / 2) = -(h ^ 2 / 2) + -((x * h) ^ 2 / 2) by ring,
        exp_add]
      field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous fun x : ℝ =>
      -h * exp (-(h ^ 2 * (1 + x ^ 2) / 2))).intervalIntegrable 0 a),
    zero_mul, Distributions.cdf_stdNormal_zero, hp, ← hsq]
  field_simp
  ring

/-- The threshold derivative of Owen's T is a standard normal density times a centered CDF. -/
theorem hasDerivAt_owenT (h a : ℝ) :
    HasDerivAt (fun t => owenT t a)
      (-gaussianPDFReal 0 1 h * (cdf (gaussianReal 0 1) (a * h) - 1 / 2)) h := by
  let D (t x : ℝ) := -t * exp (-(t ^ 2 * (1 + x ^ 2) / 2))
  have hD (t : ℝ) : Continuous (D t) := by unfold D; fun_prop
  have hbound :
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.uIoc (0 : ℝ) a →
        ∀ t ∈ Metric.ball h 1, ‖D t x‖ ≤ |h| + 1 := by
    refine Eventually.of_forall fun x _ t ht => ?_
    have ht' : |t - h| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have he : exp (-(t ^ 2 * (1 + x ^ 2) / 2)) ≤ 1 :=
      exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    unfold D
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (exp_pos _)]
    calc
      _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left he (abs_nonneg _)
      _ ≤ |h| + 1 := by
        rw [mul_one]
        have hb := abs_add_le (t - h) h
        rw [sub_add_cancel] at hb
        linarith
  obtain ⟨_, hd⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := owenKernel) (F' := D) (a := 0) (b := a)
    (Metric.ball_mem_nhds h one_pos)
    (Eventually.of_forall fun t => (continuous_owenKernel t).aestronglyMeasurable)
    ((continuous_owenKernel h).intervalIntegrable 0 a) (hD h).aestronglyMeasurable
    (bound := fun _ => |h| + 1) hbound (intervalIntegrable_const)
    (Eventually.of_forall fun x _ t _ => hasDerivAt_owenKernel t x)
  change HasDerivAt _ (∫ x in 0..a, -h * exp (-(h ^ 2 * (1 + x ^ 2) / 2))) h at hd
  rw [integral_owenKernel_derivative] at hd
  convert hd.div_const (2 * π) using 1
  · rfl
  · field_simp

/-- At unit slope, Owen's T is half the variance of a Bernoulli variable with parameter Φ(h). -/
theorem owenT_one (h : ℝ) :
    owenT h 1 = cdf (gaussianReal 0 1) h * (1 - cdf (gaussianReal 0 1) h) / 2 := by
  let Φ := cdf (gaussianReal 0 1)
  have hf (t : ℝ) : HasDerivAt (fun x => owenT x 1)
      (-gaussianPDFReal 0 1 t * (Φ t - 1 / 2)) t := by
    simpa [Φ] using hasDerivAt_owenT t 1
  have hg (t : ℝ) : HasDerivAt (fun x => Φ x * (1 - Φ x) / 2)
      (-gaussianPDFReal 0 1 t * (Φ t - 1 / 2)) t := by
    have hd : HasDerivAt Φ (gaussianPDFReal 0 1 t) t :=
      NetworkMetaRegression.hasDerivAt_cdf_stdNormal t
    convert (hd.mul ((hasDerivAt_const t (1 : ℝ)).sub hd)).div_const 2 using 1
    simp only [Pi.sub_apply]
    ring
  exact isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
    (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
    (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
    (fun x _ => (hf x).deriv.trans (hg x).deriv.symm) (mem_univ (0 : ℝ))
    (by dsimp [Φ]; rw [owenT_zero_left, arctan_one, Distributions.cdf_stdNormal_zero]
        have := pi_pos
        field_simp
        norm_num) (mem_univ h)

end CausalInference.BiasAnalysis
