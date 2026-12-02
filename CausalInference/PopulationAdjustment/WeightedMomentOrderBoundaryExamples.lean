/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedMomentOrderBoundaryNormMoment

/-!
# Instances: the exponential law at `t = 2` and `t = 3`, and a law without a norm moment

**The exponential law.** The coin trial over the standard exponential law at the targets
`tₙ = t + 1/(n + 1) → t`:

* at `t = 2` the sample dual minimizer converges in probability to `β* = 1/2`
  (`momentOrderExpLaw_two_dualMinimizer`), at `t = 3` to `β* = 2/3`
  (`momentOrderExpLaw_three_dualMinimizer`);
* with `Y(true) = 1 + 2X` the weighted arm mean is consistent for `5` at `t = 2`
  (`momentOrderExpLaw_two_consistent`) and for `7` at `t = 3`
  (`momentOrderExpLaw_three_consistent`);
* with the bounded outcome `Y = exp(-X)` the weighted arm mean converges in probability to
  `1/(t + 1)` for every `t > 0` (`momentOrderExpLaw_tendstoInMeasure_expNeg`): `1/3` at `t = 2`
  and `1/4` at `t = 3` (`momentOrderExpLaw_two_expNeg`, `momentOrderExpLaw_three_expNeg`);
* with `Y(true) = 1 + 2X` at `t = 2` the tilted mean of the linear growth theorem equals `5`
  (`momentOrderExpLaw_two_linear`); with `Y = 1` at `t = 3` the bounded outcome theorem gives the
  limit `1` (`momentOrderExpLaw_three_bounded`);
* the effective sample size fraction of the sample weights tends to zero in probability at
  `t = 2` and `t = 3` (`momentOrderExpLaw_two_ess`, `momentOrderExpLaw_three_ess`);
* at `t = 2` the function `w*(X) (1{A = true} (Y - 5) - 2 (X - 2))` is not square integrable
  (`momentOrderExpLaw_two_influence`);
* at `t = 2` the balance `E[(X - 2) exp((X - 2)/2)] = 0` (`momentOrderExpLaw_two_balance`);
* at `t = 3/2`, `β* = 1/3`, the moment generating function on the ball of radius `1/2` gives
  `E[exp(|X - 3/2| / 6)] < ∞` (`momentOrderExpLaw_norm_of_mgf`).

**A law with the directional moment and without a norm moment.** The feature `X = -E²` with
probability `1/2` and `X = 1` with probability `1/2`, `E` standard exponential
(`heavyLeftLaw`), at the target `t = E[X e^X] / E[e^X]` (`heavyLeftTarget`, `t < 1`). Its
population dual minimizer is `β* = 1` (`isMinOn_sharpDualObjective_heavyLeftLaw`, by
`isMinOn_sharpDualObjective_of_balance`), the directional moment holds for every `ε > 0`
(`integrable_directional_heavyLeftLaw`), and `E[exp(s |X - t|)] = ∞` for every `s > 0`
(`not_integrable_exp_norm_heavyLeftLaw`). The weighted arm mean of the coin trial over this law
with `Y(true) = 1 + 2X` is consistent for `1 + 2t`
(`heavyLeftLaw_consistent_sharpInstOutcome`, by `momentOrderInst_consistent_of_directional_line`).

## Main results

* `momentOrderExpLaw_two_dualMinimizer`, `momentOrderExpLaw_three_dualMinimizer`,
  `momentOrderExpLaw_two_consistent`, `momentOrderExpLaw_three_consistent`,
  `integral_exp_affine_momentOrderExpLaw`, `momentOrderExpLaw_tendstoInMeasure_expNeg`,
  `momentOrderExpLaw_two_expNeg`, `momentOrderExpLaw_three_expNeg`,
  `eq_of_tendstoInMeasure_two`, `momentOrderExpLaw_two_linear`, `momentOrderExpLaw_three_bounded`,
  `momentOrderExpLaw_two_ess`, `momentOrderExpLaw_three_ess`,
  `momentOrderExpLaw_two_influence`, `momentOrderExpLaw_two_balance`,
  `momentOrderExpLaw_norm_of_mgf`.
* `heavyLeftLaw`, `heavyLeftTarget`, `heavyLeftTarget_lt_one`, `mem_interior_heavyLeftLaw`,
  `isMinOn_sharpDualObjective_heavyLeftLaw`, `integrable_directional_heavyLeftLaw`,
  `not_integrable_exp_norm_heavyLeftLaw`, `heavyLeftLaw_consistent_sharpInstOutcome`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

namespace CausalInference

namespace PopulationAdjustment

open PointTreatment IndirectComparison EffectMeasure

/-! ### The exponential law at `t = 2` and `t = 3` -/

/-- The targets `tₙ = t + 1/(n + 1)` converge to `t`. -/
theorem tendsto_featureLineVec_add_inv (t : ℝ) :
    Tendsto (fun n : ℕ => featureLineVec (t + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (featureLineVec t)) :=
  tendsto_pi_nhds.2 fun _ => by
    simpa [featureLineVec] using
      (tendsto_const_nhds (x := t)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- **The dual minimizer at `t = 2`** converges in probability to `β* = 1/2`. -/
theorem momentOrderExpLaw_two_dualMinimizer :
    TendstoInMeasure (sharpInstLaw momentOrderExpLaw sharpInstOutcome)
      (fun n ω => dualMinimizer fun i : Fin n =>
        id (sharpInstSample momentOrderExpLaw sharpInstOutcome i ω).1 -
          featureLineVec (2 + 1 / ((n : ℝ) + 1))) atTop
      (fun _ => featureLineVec (1 / 2)) := by
  have h := momentOrderExpLaw_tendstoInMeasure_dualMinimizer measurable_sharpInstOutcome
    (by norm_num : (0 : ℝ) < 2) (tendsto_featureLineVec_add_inv 2)
  norm_num at h ⊢
  exact h

/-- **The dual minimizer at `t = 3`** converges in probability to `β* = 2/3`. -/
theorem momentOrderExpLaw_three_dualMinimizer :
    TendstoInMeasure (sharpInstLaw momentOrderExpLaw sharpInstOutcome)
      (fun n ω => dualMinimizer fun i : Fin n =>
        id (sharpInstSample momentOrderExpLaw sharpInstOutcome i ω).1 -
          featureLineVec (3 + 1 / ((n : ℝ) + 1))) atTop
      (fun _ => featureLineVec (2 / 3)) := by
  have h := momentOrderExpLaw_tendstoInMeasure_dualMinimizer measurable_sharpInstOutcome
    (by norm_num : (0 : ℝ) < 3) (tendsto_featureLineVec_add_inv 3)
  norm_num at h ⊢
  exact h

/-- **Consistency at `t = 2`**: with `Y(true) = 1 + 2X` the weighted arm mean converges in
probability to `5`. -/
theorem momentOrderExpLaw_two_consistent :
    IsConsistent (fun n ω => sampleBalancedArmMean id (featureLineVec (2 + 1 / ((n : ℝ) + 1)))
      (sharpInstSample momentOrderExpLaw sharpInstOutcome) true n ω) 5
      (sharpInstLaw momentOrderExpLaw sharpInstOutcome) := by
  have h := momentOrderExpLaw_consistent_sharpInstOutcome (by norm_num : (0 : ℝ) < 2)
    (tendsto_featureLineVec_add_inv 2)
  rwa [show (1 : ℝ) + 2 * 2 = 5 by norm_num] at h

/-- **Consistency at `t = 3`**: with `Y(true) = 1 + 2X` the weighted arm mean converges in
probability to `7`. -/
theorem momentOrderExpLaw_three_consistent :
    IsConsistent (fun n ω => sampleBalancedArmMean id (featureLineVec (3 + 1 / ((n : ℝ) + 1)))
      (sharpInstSample momentOrderExpLaw sharpInstOutcome) true n ω) 7
      (sharpInstLaw momentOrderExpLaw sharpInstOutcome) := by
  have h := momentOrderExpLaw_consistent_sharpInstOutcome (by norm_num : (0 : ℝ) < 3)
    (tendsto_featureLineVec_add_inv 3)
  rwa [show (1 : ℝ) + 2 * 3 = 7 by norm_num] at h

/-- The exponential moments of the exponential feature law in closed form:
`E[exp(c X + u)] = e^u / (1 - c)` for `c < 1`. -/
theorem integral_exp_affine_momentOrderExpLaw {c : ℝ} (hc : c < 1) (u : ℝ) :
    ∫ y, Real.exp (c * y 0 + u) ∂momentOrderExpLaw = Real.exp u / (1 - c) := by
  have hm : Measurable fun y : Fin 1 → ℝ => Real.exp (c * y 0 + u) := by fun_prop
  rw [momentOrderExpLaw, integral_map measurable_featureLineVec.aemeasurable
    hm.aestronglyMeasurable]
  change ∫ x, Real.exp (c * x + u) ∂expMeasure 1 = _
  simp only [Real.exp_add]
  rw [integral_mul_const]
  have hi := integrable_exp_mul_expMeasure_iff.2 hc
  have hc' : 0 < 1 - c := by linarith
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
    hi.aestronglyMeasurable, lintegral_exp_mul_expMeasure_of_lt hc,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **The bounded outcome `exp(-X)` at every target.** In the coin trial over the standard
exponential law with `Y(a) = exp(-X)` for both arms, at targets `tₙ → t` with `t > 0`, the
weighted arm mean of each arm converges in probability to `1/(t + 1)`. -/
theorem momentOrderExpLaw_tendstoInMeasure_expNeg {t : ℝ} (ht : 0 < t) {tn : ℕ → Fin 1 → ℝ}
    (htn : Tendsto tn atTop (𝓝 (featureLineVec t))) (a : Bool) :
    TendstoInMeasure (sharpInstLaw momentOrderExpLaw fun _ x => Real.exp (-x 0))
      (fun n ω => sampleBalancedArmMean id (tn n)
        (sharpInstSample momentOrderExpLaw fun _ x => Real.exp (-x 0)) a n ω) atTop
      (fun _ => 1 / (t + 1)) := by
  have hf : ∀ a : Bool, Measurable fun x : Fin 1 → ℝ => Real.exp (-x 0) := fun _ => by fun_prop
  have hdot : ∀ (γ y : Fin 1 → ℝ), γ ⬝ᵥ (y - featureLineVec t) = γ 0 * (y 0 - t) :=
    fun γ y => by simp [dotProduct, featureLineVec]
  have hr : (0 : ℝ) < 1 / (2 * t) := by positivity
  have h3 : 1 / (2 * t) < 1 / t := by rw [div_lt_div_iff₀ (by positivity) ht]; linarith
  have h := momentOrderInst_tendstoInMeasure_of_mgf hf (mem_interior_momentOrderExpLaw ht)
    (isMinOn_sharpDualObjective_momentOrderExpLaw ht) htn a hr fun β hβ => by
      have h1 := apply_zero_le_of_norm_sub_le hβ
      have h2 : featureLineVec (1 - 1 / t) 0 = 1 - 1 / t := rfl
      have i0 := integrable_exp_momentOrderExpLaw_of_le t (β := β) (by linarith)
      have i1 := integrable_exp_momentOrderExpLaw_of_le t (β := β - featureLineVec 1) (by
        change β 0 - 1 < 1; linarith)
      refine (i0.add (i1.mul_const (Real.exp (-t)))).congr (ae_of_all _ fun y => ?_)
      simp only [Pi.add_apply]
      rw [hdot, hdot, abs_of_pos (Real.exp_pos _)]
      change Real.exp (β 0 * (y 0 - t)) + Real.exp ((β 0 - 1) * (y 0 - t)) * Real.exp (-t) =
        (1 + Real.exp (-y 0)) * Real.exp (β 0 * (y 0 - t))
      rw [← Real.exp_add, add_mul, one_mul, ← Real.exp_add]
      ring_nf
  have hb : featureLineVec (1 - 1 / t) 0 = 1 - 1 / t := rfl
  have hnum : ∫ y, Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t)) *
      Real.exp (-y 0) ∂momentOrderExpLaw = Real.exp (-((1 - 1 / t) * t)) / (1 - (-1 / t)) := by
    rw [← integral_exp_affine_momentOrderExpLaw (c := -1 / t) (by
      have : 0 < 1 / t := by positivity
      rw [neg_div]; linarith)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [hdot, hb, ← Real.exp_add]
    ring_nf
  have hden : ∫ y, Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t))
      ∂momentOrderExpLaw = Real.exp (-((1 - 1 / t) * t)) / (1 - (1 - 1 / t)) := by
    rw [← integral_exp_affine_momentOrderExpLaw (c := 1 - 1 / t) (by
      have : 0 < 1 / t := by positivity
      linarith)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [hdot, hb]
    ring_nf
  rw [hnum, hden] at h
  convert h using 2
  field_simp
  ring_nf
  have h1 : (1 + t) ≠ 0 := by linarith
  rw [← add_one_mul, add_comm t 1, mul_inv_cancel₀ h1]

/-- **The bounded outcome at `t = 2`**: the weighted arm mean converges in probability to
`1/3`. -/
theorem momentOrderExpLaw_two_expNeg (a : Bool) :
    TendstoInMeasure (sharpInstLaw momentOrderExpLaw fun _ x => Real.exp (-x 0))
      (fun (n : ℕ) ω => sampleBalancedArmMean id (featureLineVec (2 + 1 / ((n : ℝ) + 1)))
        (sharpInstSample momentOrderExpLaw fun _ x => Real.exp (-x 0)) a n ω) atTop
      (fun _ => 1 / 3) := by
  have h := momentOrderExpLaw_tendstoInMeasure_expNeg (by norm_num : (0 : ℝ) < 2)
    (tendsto_featureLineVec_add_inv 2) a
  norm_num at h ⊢
  exact h

/-- **The bounded outcome at `t = 3`**: the weighted arm mean converges in probability to
`1/4`. -/
theorem momentOrderExpLaw_three_expNeg (a : Bool) :
    TendstoInMeasure (sharpInstLaw momentOrderExpLaw fun _ x => Real.exp (-x 0))
      (fun (n : ℕ) ω => sampleBalancedArmMean id (featureLineVec (3 + 1 / ((n : ℝ) + 1)))
        (sharpInstSample momentOrderExpLaw fun _ x => Real.exp (-x 0)) a n ω) atTop
      (fun _ => 1 / 4) := by
  have h := momentOrderExpLaw_tendstoInMeasure_expNeg (by norm_num : (0 : ℝ) < 3)
    (tendsto_featureLineVec_add_inv 3) a
  norm_num at h ⊢
  exact h

/-- **The same limit along two routes.** If a real sequence converges in probability to `a` and
to `b`, then `a = b`. -/
theorem eq_of_tendstoInMeasure_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {a b : ℝ}
    (ha : TendstoInMeasure P X atTop (fun _ => a)) (hb : TendstoInMeasure P X atTop (fun _ => b)) :
    a = b := by
  have h := (ha.prodMk hb).comp_continuousAt (g := fun u : ℝ × ℝ => u.1 - u.2)
    (continuous_fst.sub continuous_snd).continuousAt
  simp only [sub_self] at h
  linarith [eq_of_tendstoInMeasure_const h]

/-- **Linear growth at `t = 2`.** With `Y(true) = 1 + 2X`, `|Y| ≤ 3 (1 + |X|)`, the tilted mean
`E[Y w*] / E[w*]` given by `momentOrderExpLaw_tendstoInMeasure_of_linear` equals `5`. -/
theorem momentOrderExpLaw_two_linear :
    (∫ y, Real.exp (featureLineVec (1 - 1 / 2) ⬝ᵥ (y - featureLineVec 2)) *
        sharpInstOutcome true y ∂momentOrderExpLaw) /
      ∫ y, Real.exp (featureLineVec (1 - 1 / 2) ⬝ᵥ (y - featureLineVec 2)) ∂momentOrderExpLaw =
      5 := by
  have h := momentOrderExpLaw_tendstoInMeasure_of_linear measurable_sharpInstOutcome
    (by norm_num : (0 : ℝ) < 2) (tendsto_featureLineVec_add_inv 2) true (C := 3) fun x => by
      simp only [sharpInstOutcome, ite_true]
      have := abs_add_le 1 (2 * x 0)
      rw [abs_mul, abs_two, abs_one] at this
      nlinarith [abs_nonneg (x 0)]
  exact eq_of_tendstoInMeasure_two h momentOrderExpLaw_two_consistent

/-- **A bounded outcome at `t = 3`.** With the constant outcome `Y = 1` the tilted mean given by
`momentOrderExpLaw_tendstoInMeasure_of_bounded` equals `1`, and the weighted arm mean converges in
probability to `1`. -/
theorem momentOrderExpLaw_three_bounded (a : Bool) :
    TendstoInMeasure (sharpInstLaw momentOrderExpLaw fun _ _ => 1)
      (fun (n : ℕ) ω => sampleBalancedArmMean id (featureLineVec (3 + 1 / ((n : ℝ) + 1)))
        (sharpInstSample momentOrderExpLaw fun _ _ => 1) a n ω) atTop (fun _ => 1) := by
  have h := momentOrderExpLaw_tendstoInMeasure_of_bounded (f := fun _ _ => (1 : ℝ))
    (fun _ => measurable_const) (by norm_num : (0 : ℝ) < 3) (tendsto_featureLineVec_add_inv 3) a
    (C := 1) fun _ => by norm_num
  have hpos : 0 < ∫ y, Real.exp (featureLineVec (1 - 1 / 3) ⬝ᵥ (y - featureLineVec 3))
      ∂momentOrderExpLaw := by
    rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
      (integrable_exp_momentOrderExpLaw_of_le 3 (by change (1 : ℝ) - 1 / 3 < 1; norm_num))]
    have : Function.support (fun y : Fin 1 → ℝ =>
        Real.exp (featureLineVec (1 - 1 / 3) ⬝ᵥ (y - featureLineVec 3))) = Set.univ :=
      Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
    rw [this, measure_univ]; exact one_pos
  simp only [mul_one] at h
  rwa [div_self hpos.ne'] at h

/-- **The effective sample size fraction at `t = 2`** tends to zero in probability. -/
theorem momentOrderExpLaw_two_ess :
    TendstoInMeasure (sharpInstLaw momentOrderExpLaw sharpInstOutcome)
      (fun n ω => ess (balancingWeights fun j : Fin n =>
        id (sharpInstSample momentOrderExpLaw sharpInstOutcome j ω).1 -
          featureLineVec (2 + 1 / ((n : ℝ) + 1))) / n) atTop (fun _ => 0) :=
  momentOrderExpLaw_ess_balancingWeights_div_tendsto_zero measurable_sharpInstOutcome le_rfl
    (tendsto_featureLineVec_add_inv 2)

/-- **The effective sample size fraction at `t = 3`** tends to zero in probability. -/
theorem momentOrderExpLaw_three_ess :
    TendstoInMeasure (sharpInstLaw momentOrderExpLaw sharpInstOutcome)
      (fun n ω => ess (balancingWeights fun j : Fin n =>
        id (sharpInstSample momentOrderExpLaw sharpInstOutcome j ω).1 -
          featureLineVec (3 + 1 / ((n : ℝ) + 1))) / n) atTop (fun _ => 0) :=
  momentOrderExpLaw_ess_balancingWeights_div_tendsto_zero measurable_sharpInstOutcome
    (by norm_num) (tendsto_featureLineVec_add_inv 3)

/-- **Infinite variance at `t = 2`**: with `w* = exp((X - 2)/2)`, the function
`w*(X) (1{A = true} (Y - 5) - 2 (X - 2))` is not square integrable. -/
theorem momentOrderExpLaw_two_influence :
    ¬ Integrable (fun z : (Fin 1 → ℝ) × Bool × ℝ =>
      (Real.exp (featureLineVec (1 / 2) ⬝ᵥ (z.1 - featureLineVec 2)) *
        (armIndObs true z * (z.2.2 - 5) - 2 * (z.1 0 - 2))) ^ 2)
      ((sharpInstLaw momentOrderExpLaw sharpInstOutcome).map
        (sharpInstSample momentOrderExpLaw sharpInstOutcome 0)) := by
  have h := not_integrable_sq_influence_momentOrderExpLaw (le_refl (2 : ℝ)) 5 2
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h

/-- **The balance at `t = 2`**: `E[(X - 2) exp((X - 2)/2)] = 0` under the standard exponential
law. -/
theorem momentOrderExpLaw_two_balance :
    ∫ y, (y - featureLineVec 2) 0 * Real.exp (featureLineVec (1 / 2) ⬝ᵥ (y - featureLineVec 2))
      ∂momentOrderExpLaw = 0 := by
  have ht : (0 : ℝ) < 2 := by norm_num
  have hi := mem_interior_momentOrderExpLaw ht
  obtain ⟨δ, hδ, hmargin⟩ := exists_margin_of_mem_interior_map (ν := momentOrderExpLaw)
    (t := featureLineVec 2) measurable_id (by rw [Measure.map_id]; exact hi)
  have hmin := isMinOn_sharpDualObjective_momentOrderExpLaw ht
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hmin
  have h := integral_feature_mul_exp_eq_zero_of_mgf (f := id) measurable_id hδ hmargin hmin
    (by norm_num : (0 : ℝ) < 1 / 4) (fun β hβ => integrable_exp_momentOrderExpLaw_of_le 2 (by
      have := apply_zero_le_of_norm_sub_le hβ
      have h2 : featureLineVec (1 / 2) 0 = 1 / 2 := rfl
      linarith)) 0
  exact h

/-- **The norm moment from the moment generating function near `β*`** at `t = 3/2`,
`β* = 1/3`: the moment generating function is finite on the ball of radius `1/2` around `β*`,
which contains the ball of radius `1/6` around the origin, so `E[exp(|X - 3/2| / 6)] < ∞`. -/
theorem momentOrderExpLaw_norm_of_mgf :
    Integrable (fun y : Fin 1 → ℝ => Real.exp (1 / 6 * ‖y - featureLineVec (3 / 2)‖))
      momentOrderExpLaw := by
  have h := integrable_exp_norm_of_mgf (ν := momentOrderExpLaw) (f := id) (t := featureLineVec
    (3 / 2)) measurable_id (βs := featureLineVec (1 / 3)) (r := 1 / 2) (s := 1 / 6)
    (by norm_num) (by rw [norm_featureLineVec]; norm_num [abs_of_pos])
    (fun β hβ => integrable_exp_momentOrderExpLaw_of_le (3 / 2) (by
      have := apply_zero_le_of_norm_sub_le hβ
      have h2 : featureLineVec (1 / 3) 0 = 1 / 3 := rfl
      linarith))
  exact h

/-! ### A law with the directional moment and without a norm moment -/

/-- The point of the heavy left law: `-x²` on heads, `1` on tails. -/
noncomputable def heavyLeftPoint (ω : ℝ × Bool) : Fin 1 → ℝ :=
  if ω.2 then featureLineVec (-ω.1 ^ 2) else featureLineVec 1

theorem measurable_heavyLeftPoint : Measurable heavyLeftPoint :=
  Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    (measurable_featureLineVec.comp (measurable_fst.pow_const 2).neg) measurable_const

theorem heavyLeftPoint_le (ω : ℝ × Bool) : heavyLeftPoint ω 0 ≤ 1 := by
  unfold heavyLeftPoint
  split_ifs
  · change -ω.1 ^ 2 ≤ 1; nlinarith [sq_nonneg ω.1]
  · exact le_rfl

/-- **The heavy left law**: the law of `-E²` with probability `1/2` and of `1` with probability
`1/2`, `E` standard exponential. -/
noncomputable def heavyLeftLaw : Measure (Fin 1 → ℝ) :=
  ((expMeasure 1).prod halfLaw).map heavyLeftPoint

instance : IsProbabilityMeasure heavyLeftLaw :=
  (Measure.isProbabilityMeasure_map_iff measurable_heavyLeftPoint.aemeasurable).2 inferInstance

/-- A measurable function bounded on `{y | y 0 ≤ 1}` is integrable under the heavy left law. -/
theorem integrable_heavyLeftLaw_of_bound {F : (Fin 1 → ℝ) → ℝ} (hF : Measurable F) (C : ℝ)
    (hC : ∀ y : Fin 1 → ℝ, y 0 ≤ 1 → |F y| ≤ C) : Integrable F heavyLeftLaw := by
  rw [heavyLeftLaw, integrable_map_measure hF.aestronglyMeasurable
    measurable_heavyLeftPoint.aemeasurable]
  exact Integrable.of_bound (hF.comp measurable_heavyLeftPoint).aestronglyMeasurable C
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hC _ (heavyLeftPoint_le ω))

/-- A bound for `u e^u` below a level `U`. -/
theorem abs_mul_exp_le_of_le {u U : ℝ} (h : u ≤ U) :
    |u * Real.exp u| ≤ 1 + |U| * Real.exp U := by
  have he := Real.exp_pos u
  have hU := Real.exp_pos U
  rw [abs_mul, abs_of_pos he]
  rcases lt_or_ge u 0 with hu | hu
  · have h1 := Real.add_one_le_exp (-u)
    have h2 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
    rw [abs_of_neg hu]
    have := mul_le_mul_of_nonneg_right (show -u ≤ Real.exp (-u) by linarith) he.le
    nlinarith [abs_nonneg U]
  · rw [abs_of_nonneg hu]
    have h1 : u ≤ |U| := h.trans (le_abs_self U)
    have h2 : Real.exp u ≤ Real.exp U := Real.exp_le_exp.2 h
    nlinarith [abs_nonneg U]

/-- **The target of the heavy left law**: `t = E[X e^X] / E[e^X]`. -/
noncomputable def heavyLeftTarget : ℝ :=
  (∫ y, y 0 * Real.exp (y 0) ∂heavyLeftLaw) / ∫ y, Real.exp (y 0) ∂heavyLeftLaw

theorem integrable_exp_heavyLeftLaw : Integrable (fun y : Fin 1 → ℝ => Real.exp (y 0))
    heavyLeftLaw :=
  integrable_heavyLeftLaw_of_bound (by fun_prop) (Real.exp 1) fun y hy => by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 hy

theorem integrable_mul_exp_heavyLeftLaw : Integrable (fun y : Fin 1 → ℝ => y 0 * Real.exp (y 0))
    heavyLeftLaw :=
  integrable_heavyLeftLaw_of_bound (by fun_prop) _ fun _ hy => abs_mul_exp_le_of_le hy

theorem integral_exp_heavyLeftLaw_pos : 0 < ∫ y, Real.exp (y 0) ∂heavyLeftLaw := by
  rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
    integrable_exp_heavyLeftLaw]
  have : Function.support (fun y : Fin 1 → ℝ => Real.exp (y 0)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
  rw [this, measure_univ]; exact one_pos

theorem halfLaw_singleton_pos (b : Bool) : 0 < halfLaw {b} := by
  cases b <;> simp [halfLaw, stratumLaw]

/-- The heavy left target is below the atom at `1`. -/
theorem heavyLeftTarget_lt_one : heavyLeftTarget < 1 := by
  have hD := integral_exp_heavyLeftLaw_pos
  rw [heavyLeftTarget, div_lt_one hD, ← sub_pos, ← integral_sub integrable_exp_heavyLeftLaw
    integrable_mul_exp_heavyLeftLaw]
  have hG : Measurable fun y : Fin 1 → ℝ => Real.exp (y 0) - y 0 * Real.exp (y 0) := by fun_prop
  rw [heavyLeftLaw, integral_map measurable_heavyLeftPoint.aemeasurable hG.aestronglyMeasurable]
  have hnn : ∀ ω : ℝ × Bool, 0 ≤ Real.exp (heavyLeftPoint ω 0) -
      heavyLeftPoint ω 0 * Real.exp (heavyLeftPoint ω 0) := fun ω => by
    have := heavyLeftPoint_le ω
    nlinarith [Real.exp_pos (heavyLeftPoint ω 0)]
  have hint : Integrable (fun ω : ℝ × Bool => Real.exp (heavyLeftPoint ω 0) -
      heavyLeftPoint ω 0 * Real.exp (heavyLeftPoint ω 0)) ((expMeasure 1).prod halfLaw) := by
    have h : Integrable (fun y : Fin 1 → ℝ => Real.exp (y 0) - y 0 * Real.exp (y 0))
        heavyLeftLaw := integrable_exp_heavyLeftLaw.sub integrable_mul_exp_heavyLeftLaw
    rw [heavyLeftLaw, integrable_map_measure hG.aestronglyMeasurable
      measurable_heavyLeftPoint.aemeasurable] at h
    exact h
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  have hsub : (Set.univ : Set ℝ) ×ˢ ({true} : Set Bool) ⊆ Function.support (fun ω : ℝ × Bool =>
      Real.exp (heavyLeftPoint ω 0) - heavyLeftPoint ω 0 * Real.exp (heavyLeftPoint ω 0)) := by
    rintro ⟨x, b⟩ ⟨-, hb⟩
    simp only [Set.mem_singleton_iff] at hb
    subst hb
    simp only [Function.mem_support, heavyLeftPoint, ite_true]
    change Real.exp (-x ^ 2) - -x ^ 2 * Real.exp (-x ^ 2) ≠ 0
    nlinarith [Real.exp_pos (-x ^ 2), sq_nonneg x]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.prod_prod, measure_univ, one_mul]
  exact halfLaw_singleton_pos true

/-- **The heavy left target is in the interior** of the closed convex hull of the support. -/
theorem mem_interior_heavyLeftLaw :
    featureLineVec heavyLeftTarget ∈ interior (closedConvexHull ℝ heavyLeftLaw.support) := by
  refine mem_interior_closedConvexHull_iff_measure_pos.2 fun v hv => ?_
  have hv0 : v 0 ≠ 0 := fun h => hv (funext fun i => by fin_cases i; exact h)
  set t := heavyLeftTarget
  have hset : MeasurableSet {y : Fin 1 → ℝ | 0 < v ⬝ᵥ (y - featureLineVec t)} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [heavyLeftLaw, Measure.map_apply measurable_heavyLeftPoint hset]
  rcases lt_or_gt_of_ne hv0 with hneg | hpos
  · set R : ℝ := |t| + 1
    have hsub : Set.Ioi R ×ˢ ({true} : Set Bool) ⊆
        heavyLeftPoint ⁻¹' {y | 0 < v ⬝ᵥ (y - featureLineVec t)} := by
      rintro ⟨x, b⟩ ⟨hx, hb⟩
      simp only [Set.mem_singleton_iff] at hb
      subst hb
      simp only [Set.mem_Ioi] at hx
      change 0 < v ⬝ᵥ (featureLineVec (-x ^ 2) - featureLineVec t)
      rw [dotProduct_featureLineVec_sub]
      have hR : R = |t| + 1 := rfl
      have h1 : 1 ≤ x := by linarith [abs_nonneg t]
      have h2 : -t ≤ |t| := neg_le_abs t
      have h3 : -x ^ 2 - t < 0 := by nlinarith
      exact mul_pos_of_neg_of_neg hneg h3
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (expMeasure_pos_of_Ioo_subset (by positivity) (lt_add_one R)
      measurableSet_Ioi Set.Ioo_subset_Ioi_self).ne' (halfLaw_singleton_pos true).ne'
  · have hsub : (Set.univ : Set ℝ) ×ˢ ({false} : Set Bool) ⊆
        heavyLeftPoint ⁻¹' {y | 0 < v ⬝ᵥ (y - featureLineVec t)} := by
      rintro ⟨x, b⟩ ⟨-, hb⟩
      simp only [Set.mem_singleton_iff] at hb
      subst hb
      change 0 < v ⬝ᵥ (featureLineVec 1 - featureLineVec t)
      rw [dotProduct_featureLineVec_sub]
      have := heavyLeftTarget_lt_one
      exact mul_pos hpos (by linarith)
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.prod_prod, measure_univ, one_mul]
    exact halfLaw_singleton_pos false

/-- The tilt of the heavy left law at `β = 1`. -/
theorem featureLineVec_one_dotProduct (y : Fin 1 → ℝ) (t : ℝ) :
    featureLineVec 1 ⬝ᵥ (y - featureLineVec t) = y 0 - t := by
  simp [dotProduct, featureLineVec]

/-- **The population dual minimizer of the heavy left law is `β* = 1`.** -/
theorem isMinOn_sharpDualObjective_heavyLeftLaw :
    IsMinOn (sharpDualObjective heavyLeftLaw id (featureLineVec heavyLeftTarget)) Set.univ
      (featureLineVec 1) := by
  set t := heavyLeftTarget with ht
  have hw : Integrable (fun y : Fin 1 → ℝ =>
      Real.exp (featureLineVec 1 ⬝ᵥ (id y - featureLineVec t))) heavyLeftLaw := by
    simp only [id, featureLineVec_one_dotProduct]
    exact integrable_heavyLeftLaw_of_bound (by fun_prop) (Real.exp (1 - t)) fun y hy => by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 (by linarith)
  have hk0 : Integrable (fun y : Fin 1 → ℝ => (id y - featureLineVec t) 0 *
      Real.exp (featureLineVec 1 ⬝ᵥ (id y - featureLineVec t))) heavyLeftLaw := by
    simp only [id, featureLineVec_one_dotProduct]
    exact integrable_heavyLeftLaw_of_bound (by fun_prop) _ fun y hy =>
      abs_mul_exp_le_of_le (U := 1 - t) (by change y 0 - t ≤ 1 - t; linarith)
  refine isMinOn_sharpDualObjective_of_balance measurable_id hw
    (fun k => by obtain rfl : k = 0 := Subsingleton.elim _ _; exact hk0) fun k => ?_
  obtain rfl : k = 0 := Subsingleton.elim _ _
  simp only [id, featureLineVec_one_dotProduct]
  have he : ∀ y : Fin 1 → ℝ, (y - featureLineVec t) 0 * Real.exp (y 0 - t) =
      Real.exp (-t) * (y 0 * Real.exp (y 0)) - Real.exp (-t) * t * Real.exp (y 0) := fun y => by
    change (y 0 - t) * Real.exp (y 0 - t) = _
    rw [sub_eq_add_neg (y 0) t, Real.exp_add]; ring
  simp only [he]
  rw [integral_sub (integrable_mul_exp_heavyLeftLaw.const_mul _)
    (integrable_exp_heavyLeftLaw.const_mul _), integral_const_mul, integral_const_mul]
  have hD := integral_exp_heavyLeftLaw_pos
  rw [ht, heavyLeftTarget]
  field_simp
  ring

/-- **The directional moment holds** for the heavy left law at `β* = 1`, for every `ε > 0`. -/
theorem integrable_directional_heavyLeftLaw {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun y : Fin 1 → ℝ => Real.exp (2 * (1 + ε) *
      (featureLineVec 1 ⬝ᵥ (y - featureLineVec heavyLeftTarget)))) heavyLeftLaw := by
  simp only [featureLineVec_one_dotProduct]
  exact integrable_heavyLeftLaw_of_bound (by fun_prop)
    (Real.exp (2 * (1 + ε) * (1 - heavyLeftTarget))) fun y hy => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- **No norm moment for the heavy left law**: `E[exp(s |X - t|)] = ∞` for every `s > 0` and
every real `t`. -/
theorem not_integrable_exp_norm_heavyLeftLaw (t : ℝ) {s : ℝ} (hs : 0 < s) :
    ¬ Integrable (fun y : Fin 1 → ℝ => Real.exp (s * ‖y - featureLineVec t‖)) heavyLeftLaw := by
  intro h
  have hm : Measurable fun y : Fin 1 → ℝ => Real.exp (s * ‖y - featureLineVec t‖) := by fun_prop
  rw [heavyLeftLaw, integrable_map_measure hm.aestronglyMeasurable
    measurable_heavyLeftPoint.aemeasurable] at h
  have hae := h.prod_left_ae
  rw [ae_iff_of_countable] at hae
  have h1 := hae true (halfLaw_singleton_pos true).ne'
  have hni : ¬ Integrable (fun x : ℝ => Real.exp (2 * x)) (expMeasure 1) := by
    rw [integrable_exp_mul_expMeasure_iff]; norm_num
  refine hni ((h1.const_mul (Real.exp (1 / s + s * |t|))).mono'
    (by fun_prop) (ae_of_all _ fun x => ?_))
  have hnorm : ‖heavyLeftPoint (x, true) - featureLineVec t‖ = |x ^ 2 + t| := by
    simp only [heavyLeftPoint, ite_true]
    rw [show featureLineVec (-x ^ 2) - featureLineVec t = featureLineVec (-x ^ 2 - t) from rfl,
      norm_featureLineVec, show -x ^ 2 - t = -(x ^ 2 + t) by ring, abs_neg]
  change ‖Real.exp (2 * x)‖ ≤ Real.exp (1 / s + s * |t|) *
    Real.exp (s * ‖heavyLeftPoint (x, true) - featureLineVec t‖)
  rw [hnorm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : 2 * x ≤ s * x ^ 2 + 1 / s := by
    refine (mul_le_mul_iff_of_pos_left hs).1 ?_
    rw [mul_add, mul_one_div_cancel hs.ne']
    nlinarith [sq_nonneg (s * x - 1)]
  have h3 : x ^ 2 + t ≤ |x ^ 2 + t| := le_abs_self _
  have h4 : -|t| ≤ t := neg_abs_le t
  nlinarith

/-- **Consistency on the heavy left law.** In the coin trial over the heavy left law with
`Y(true) = 1 + 2X` at the target `t = heavyLeftTarget`, the weighted arm mean of arm `true` is
consistent for `1 + 2t`, although `E[exp(s |X - t|)] = ∞` for every `s > 0`. -/
theorem heavyLeftLaw_consistent_sharpInstOutcome :
    IsConsistent (fun n ω => sampleBalancedArmMean id (featureLineVec heavyLeftTarget)
      (sharpInstSample heavyLeftLaw sharpInstOutcome) true n ω) (1 + 2 * heavyLeftTarget)
      (sharpInstLaw heavyLeftLaw sharpInstOutcome) := by
  have hβ : featureLineVec 1 ≠ 0 := fun h => by
    have := congrFun h 0
    simp [featureLineVec] at this
  have h := momentOrderInst_consistent_of_directional_line measurable_sharpInstOutcome
    mem_interior_heavyLeftLaw isMinOn_sharpDualObjective_heavyLeftLaw hβ one_pos
    (integrable_directional_heavyLeftLaw one_pos) tendsto_const_nhds true sharpInstOutcome_true
  have hv : 1 + featureLineVec 2 ⬝ᵥ featureLineVec heavyLeftTarget = 1 + 2 * heavyLeftTarget := by
    simp [featureLineVec, dotProduct]
  rwa [hv] at h

end PopulationAdjustment

end CausalInference
