/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Survival.SurvivalTimeGeneration
public import CausalInference.NetworkMetaAnalysis.Consistency

/-!
# Flexible parametric survival models: restricted cubic splines for the log cumulative hazard

The Royston and Parmar model writes the log cumulative hazard as a restricted cubic spline in
log time, `log H(t) = s(log t)`. With boundary knots `kmin < kmax` and interior knots
`k_j ∈ [kmin, kmax]`, the basis is `v₀(x) = x` and

  `v_j(x) = (x - k_j)₊³ - φ_j (x - kmin)₊³ - (1 - φ_j)(x - kmax)₊³`,
  `φ_j = (kmax - k_j) / (kmax - kmin)`,

and `s(x) = γ₀ + γ₁ x + ∑_j γ_{j+1} v_j(x)` (Freeman and Carpenter 2017, Supplement, and
Equations (1) to (3)).

## Main definitions

* `posPow n x = (max x 0)^n`; `rcsBasis kmin kmax k x`; `rcs`; its derivatives `rcsDeriv`,
  `rcsDeriv2`.
* `rpCumHazard s t = exp(s(log t))`.

## Main results

* `rcsBasis_of_le_kmin`, `rcsBasis_of_ge_kmax`: each basis function is `0` before `kmin` and
  the affine function `a³ - a D² - 3 a (k - kmin) (x - kmax)` after `kmax`
  (`a = kmax - k`, `D = kmax - kmin`); `rcs_affine_right`, `rcs_affine_left`: the spline is
  linear beyond the boundary knots.
* `hasDerivAt_posPow`, `hasDerivAt_rcs`, `hasDerivAt_rcsDeriv`, `continuous_rcsDeriv2`: the
  spline, its first and its second derivative are continuous; the spline is twice
  differentiable everywhere with continuous second derivative.
* `rpCumHazard_weibull`: with no interior knots `H(t) = e^{γ₀} t^{γ₁}`, a Weibull cumulative
  hazard, invertible for `γ₁ > 0` (`isInvertibleCumHazard_rp_weibull`).
* `rpCumHazard_ph`: a treatment term `β` on the log cumulative hazard scale multiplies the
  cumulative hazard by `e^β`; `hazardRatio_ph`: the hazard ratio is `e^β` at every time, so `β`
  is the log hazard ratio.
* `abs_rcsBasisDeriv_le`, `rpCumHazard_monotoneOn`: **a sufficient condition for
  monotonicity.** If `γ₁ ≥ 3 (kmax - kmin)² ∑_j |γ_{j+1}|` then `s' ≥ 0`, so `H` is
  nondecreasing on `(0, ∞)`. `rcs_not_monotone`: without such a condition the spline can
  decrease (knots `0, 1, 2`, `s = v₁`: `s(0) = 0 > s(1) = -1/2`), so `exp(s(log t))` is not a
  cumulative hazard.
* `hazardRatio_logTime_interaction`: **treatment by log time interaction.** With
  `log H(t; x) = s(log t) + β x + α x log t`, the cumulative hazard ratio is `e^β t^α` and the
  hazard ratio is `e^β t^α (1 + α / s'(log t))`, an explicit function of time.
* `log_density_rp`: the log density at an event time is
  `log s'(log t) + s(log t) - exp(s(log t)) - log t`; the event term of Freeman and Carpenter's
  Equation (4) omits `-log t`, a term free of the parameters.
* `isConsistent_logCumHazard_iff`: contrasts `d a b + α a b log t` on the log cumulative hazard
  scale satisfy the consistency equations of `NetworkMetaAnalysis.IsConsistent` at every time
  iff `d` and the log time interactions `α` do; `isConsistent_logCumHazard`: the network model
  `log H_k(t) = s(log t) + d_k + α_k log t` is consistent;
  `isConsistent_inconsistency_iff`: adding an inconsistency parameter `ω` to one comparison
  (Equation (10)) keeps consistency iff `ω = 0`.

## References

* P. Royston, M. K. B. Parmar, *Flexible parametric proportional-hazards and
  proportional-odds models for censored survival data*, Statistics in Medicine 21 (2002).
* S. C. Freeman, J. R. Carpenter, *Bayesian one-step IPD network meta-analysis of time-to-event
  data using Royston-Parmar models*, Research Synthesis Methods 8 (2017).
-/

@[expose] public section

open Set Filter Topology Asymptotics Real Finset

namespace CausalInference

namespace Survival

namespace RoystonParmar

/-- The truncated power `(max x 0)^n`. -/
noncomputable def posPow (n : ℕ) (x : ℝ) : ℝ := max x 0 ^ n

theorem posPow_of_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : posPow n x = x ^ n := by
  rw [posPow, max_eq_left hx]

theorem posPow_of_nonpos {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : x ≤ 0) : posPow n x = 0 := by
  rw [posPow, max_eq_right hx, zero_pow hn]

theorem continuous_posPow (n : ℕ) : Continuous (posPow n) := by
  unfold posPow; fun_prop

/-- **The truncated power is differentiable** for `n ≥ 2`, with derivative `n (max x 0)^(n-1)`,
also at the kink `x = 0`. -/
theorem hasDerivAt_posPow {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    HasDerivAt (posPow n) (n * posPow (n - 1) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [posPow_of_nonpos (by omega) hx.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with u hu
    exact posPow_of_nonpos (by omega) (le_of_lt hu)
  · rw [posPow_of_nonpos (by omega) le_rfl, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, posPow_of_nonpos (by omega : n ≠ 0) le_rfl, sub_zero, smul_zero]
    refine IsBigO.trans_isLittleO ?_ (isLittleO_pow_id (by omega : 1 < n))
    refine IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)
    rw [one_mul, posPow, norm_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      rcases le_total h 0 with hh | hh
      · rw [max_eq_right hh, abs_zero]; exact abs_nonneg _
      · rw [max_eq_left hh]) _
  · rw [posPow_of_nonneg _ hx.le]
    refine (hasDerivAt_pow n x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with u hu
    exact posPow_of_nonneg n (le_of_lt hu)

variable {kmin kmax : ℝ}

/-- The restricted cubic spline basis function for the interior knot `k`. -/
noncomputable def rcsBasis (kmin kmax k x : ℝ) : ℝ :=
  posPow 3 (x - k) - (kmax - k) / (kmax - kmin) * posPow 3 (x - kmin) -
    (1 - (kmax - k) / (kmax - kmin)) * posPow 3 (x - kmax)

/-- Its derivative. -/
noncomputable def rcsBasisDeriv (kmin kmax k x : ℝ) : ℝ :=
  3 * posPow 2 (x - k) - (kmax - k) / (kmax - kmin) * (3 * posPow 2 (x - kmin)) -
    (1 - (kmax - k) / (kmax - kmin)) * (3 * posPow 2 (x - kmax))

/-- Its second derivative. -/
noncomputable def rcsBasisDeriv2 (kmin kmax k x : ℝ) : ℝ :=
  6 * posPow 1 (x - k) - (kmax - k) / (kmax - kmin) * (6 * posPow 1 (x - kmin)) -
    (1 - (kmax - k) / (kmax - kmin)) * (6 * posPow 1 (x - kmax))

theorem hasDerivAt_posPow_sub {n : ℕ} (hn : 2 ≤ n) (a x : ℝ) :
    HasDerivAt (fun x => posPow n (x - a)) (n * posPow (n - 1) (x - a)) x := by
  exact HasDerivAt.comp_sub_const x a (hasDerivAt_posPow hn (x - a))

theorem hasDerivAt_rcsBasis (kmin kmax k x : ℝ) :
    HasDerivAt (rcsBasis kmin kmax k) (rcsBasisDeriv kmin kmax k x) x := by
  have h3 := fun a => hasDerivAt_posPow_sub (n := 3) (by norm_num) a x
  have := ((h3 k).sub ((h3 kmin).const_mul ((kmax - k) / (kmax - kmin)))).sub
    ((h3 kmax).const_mul (1 - (kmax - k) / (kmax - kmin)))
  convert this using 1
  · funext y; simp only [rcsBasis, Pi.sub_apply]
  · norm_num [rcsBasisDeriv]

theorem hasDerivAt_rcsBasisDeriv (kmin kmax k x : ℝ) :
    HasDerivAt (rcsBasisDeriv kmin kmax k) (rcsBasisDeriv2 kmin kmax k x) x := by
  have h2 := fun a => (hasDerivAt_posPow_sub (n := 2) le_rfl a x).const_mul (3 : ℝ)
  have := ((h2 k).sub ((h2 kmin).const_mul ((kmax - k) / (kmax - kmin)))).sub
    ((h2 kmax).const_mul (1 - (kmax - k) / (kmax - kmin)))
  convert this using 1
  · funext y; simp only [rcsBasisDeriv, Pi.sub_apply]
  · norm_num [rcsBasisDeriv2]
    ring

theorem continuous_rcsBasisDeriv2 (kmin kmax k : ℝ) : Continuous (rcsBasisDeriv2 kmin kmax k) := by
  unfold rcsBasisDeriv2
  have := continuous_posPow 1
  fun_prop

/-- **Zero before the first boundary knot.** -/
theorem rcsBasis_of_le_kmin {k x : ℝ} (hk : kmin ≤ k) (hk2 : k ≤ kmax) (hx : x ≤ kmin) :
    rcsBasis kmin kmax k x = 0 := by
  unfold rcsBasis
  rw [posPow_of_nonpos (by norm_num) (by linarith), posPow_of_nonpos (by norm_num) (by linarith),
    posPow_of_nonpos (by norm_num) (by linarith)]
  ring

/-- **Linear after the last boundary knot**: for `x ≥ kmax`,
`v(x) = a³ - a D² - 3 a (k - kmin) (x - kmax)` with `a = kmax - k`, `D = kmax - kmin`. -/
theorem rcsBasis_of_ge_kmax {k x : ℝ} (hlt : kmin < kmax) (hk2 : k ≤ kmax)
    (hx : kmax ≤ x) :
    rcsBasis kmin kmax k x = (kmax - k) ^ 3 - (kmax - k) * (kmax - kmin) ^ 2 -
      3 * (kmax - k) * (k - kmin) * (x - kmax) := by
  unfold rcsBasis
  rw [posPow_of_nonneg _ (by linarith), posPow_of_nonneg _ (by linarith),
    posPow_of_nonneg _ (by linarith)]
  have hD : kmax - kmin ≠ 0 := by linarith
  field_simp
  ring

/-- The restricted cubic spline `γ₀ + γ₁ x + ∑_j γ_j v_j(x)` with interior knots `k`. -/
noncomputable def rcs {p : ℕ} (kmin kmax : ℝ) (k : Fin p → ℝ) (γ₀ γ₁ : ℝ) (γ : Fin p → ℝ)
    (x : ℝ) : ℝ :=
  γ₀ + γ₁ * x + ∑ j, γ j * rcsBasis kmin kmax (k j) x

/-- The derivative of the spline. -/
noncomputable def rcsDeriv {p : ℕ} (kmin kmax : ℝ) (k : Fin p → ℝ) (γ₁ : ℝ) (γ : Fin p → ℝ)
    (x : ℝ) : ℝ :=
  γ₁ + ∑ j, γ j * rcsBasisDeriv kmin kmax (k j) x

/-- The second derivative of the spline. -/
noncomputable def rcsDeriv2 {p : ℕ} (kmin kmax : ℝ) (k : Fin p → ℝ) (γ : Fin p → ℝ) (x : ℝ) :
    ℝ :=
  ∑ j, γ j * rcsBasisDeriv2 kmin kmax (k j) x

variable {p : ℕ} {k : Fin p → ℝ}

/-- The spline is differentiable everywhere. -/
theorem hasDerivAt_rcs (k : Fin p → ℝ) (γ₀ γ₁ : ℝ) (γ : Fin p → ℝ) (x : ℝ) :
    HasDerivAt (rcs kmin kmax k γ₀ γ₁ γ) (rcsDeriv kmin kmax k γ₁ γ x) x := by
  have hs := HasDerivAt.fun_sum (u := univ) fun j _ =>
    (hasDerivAt_rcsBasis kmin kmax (k j) x).const_mul (γ j)
  have := ((hasDerivAt_id x).const_mul γ₁).const_add γ₀ |>.add hs
  convert this using 1
  · funext y; simp [rcs]
  · simp [rcsDeriv]

/-- The derivative of the spline is differentiable everywhere. -/
theorem hasDerivAt_rcsDeriv (k : Fin p → ℝ) (γ₁ : ℝ) (γ : Fin p → ℝ) (x : ℝ) :
    HasDerivAt (rcsDeriv kmin kmax k γ₁ γ) (rcsDeriv2 kmin kmax k γ x) x := by
  have hs := HasDerivAt.fun_sum (u := univ) fun j _ =>
    (hasDerivAt_rcsBasisDeriv kmin kmax (k j) x).const_mul (γ j)
  exact hs.const_add γ₁

/-- **Continuity of the second derivative.** Together with `hasDerivAt_rcs` and
`hasDerivAt_rcsDeriv`, the spline and its first two derivatives are continuous. -/
theorem continuous_rcsDeriv2 (k : Fin p → ℝ) (γ : Fin p → ℝ) :
    Continuous (rcsDeriv2 kmin kmax k γ) := by
  unfold rcsDeriv2
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_rcsBasisDeriv2 kmin kmax (k j))

/-- **Linear beyond the last boundary knot.** -/
theorem rcs_affine_right (hlt : kmin < kmax) (hk : ∀ j, k j ∈ Icc kmin kmax) (γ₀ γ₁ : ℝ)
    (γ : Fin p → ℝ) : ∃ A B, ∀ x, kmax ≤ x → rcs kmin kmax k γ₀ γ₁ γ x = A + B * x := by
  refine ⟨γ₀ + ∑ j, γ j * ((kmax - k j) ^ 3 - (kmax - k j) * (kmax - kmin) ^ 2 +
      3 * (kmax - k j) * (k j - kmin) * kmax),
    γ₁ - ∑ j, γ j * (3 * (kmax - k j) * (k j - kmin)), fun x hx => ?_⟩
  unfold rcs
  simp_rw [rcsBasis_of_ge_kmax hlt (hk _).2 hx]
  rw [sub_mul, Finset.sum_mul]
  have : ∑ j, γ j * ((kmax - k j) ^ 3 - (kmax - k j) * (kmax - kmin) ^ 2 -
      3 * (kmax - k j) * (k j - kmin) * (x - kmax)) =
      ∑ j, γ j * ((kmax - k j) ^ 3 - (kmax - k j) * (kmax - kmin) ^ 2 +
        3 * (kmax - k j) * (k j - kmin) * kmax) -
      ∑ j, γ j * (3 * (kmax - k j) * (k j - kmin)) * x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  ring

/-- **Linear before the first boundary knot**: there the spline is `γ₀ + γ₁ x`. -/
theorem rcs_affine_left (hk : ∀ j, k j ∈ Icc kmin kmax) (γ₀ γ₁ : ℝ) (γ : Fin p → ℝ) {x : ℝ}
    (hx : x ≤ kmin) : rcs kmin kmax k γ₀ γ₁ γ x = γ₀ + γ₁ * x := by
  unfold rcs
  simp [rcsBasis_of_le_kmin (hk _).1 (hk _).2 hx]

/-! ### The cumulative hazard -/

/-- The Royston and Parmar cumulative hazard `exp(s(log t))`. -/
noncomputable def rpCumHazard (s : ℝ → ℝ) (t : ℝ) : ℝ := exp (s (log t))

/-- **No interior knots is the Weibull model**: `exp(γ₀ + γ₁ log t) = e^{γ₀} t^{γ₁}`. -/
theorem rpCumHazard_weibull (γ₀ γ₁ : ℝ) {t : ℝ} (ht : 0 < t) :
    rpCumHazard (fun x => γ₀ + γ₁ * x) t = exp γ₀ * t ^ γ₁ := by
  rw [rpCumHazard, exp_add, rpow_def_of_pos ht, mul_comm γ₁]

/-- The Weibull cumulative hazard `e^{γ₀} t^{γ₁}` is invertible for `γ₁ > 0`, so
`TimeGeneration.genTime_weibull` generates its times. -/
theorem isInvertibleCumHazard_rp_weibull (γ₀ : ℝ) {γ₁ : ℝ} (hγ₁ : 0 < γ₁) :
    TimeGeneration.IsInvertibleCumHazard fun t => exp γ₀ * t ^ γ₁ :=
  TimeGeneration.isInvertibleCumHazard_weibull (exp_pos γ₀) hγ₁

/-- **The coefficient of a treatment is the log hazard ratio.** With `log H(t; x) = s(log t) + β x`
the cumulative hazard is `exp(β x) H₀(t)`: proportional hazards in the form of
`ContinuousTime.phSurvival`, whose hazard ratio is `exp(β x)` at every time
(`ContinuousTime.curveHazard_phSurvival_ratio`). -/
theorem rpCumHazard_ph (s : ℝ → ℝ) (β x t : ℝ) :
    rpCumHazard (fun y => s y + β * x) t = exp (β * x) * rpCumHazard s t := by
  rw [rpCumHazard, rpCumHazard, exp_add, mul_comm]

theorem rpCumHazard_ph_survival (s : ℝ → ℝ) (β x : ℝ) :
    ContinuousTime.expSurvival (rpCumHazard fun y => s y + β * x) =
      ContinuousTime.phSurvival (rpCumHazard s) (fun x => exp (β * x)) x := by
  funext t
  simp [ContinuousTime.expSurvival, ContinuousTime.phSurvival, rpCumHazard_ph]

/-! ### Monotonicity -/

/-- **A bound on the derivative of a basis function**: `|v'(x)| ≤ 3 (kmax - kmin)²`. -/
theorem abs_rcsBasisDeriv_le {kj x : ℝ} (hlt : kmin < kmax) (hk : kmin ≤ kj) (hk2 : kj ≤ kmax) :
    |rcsBasisDeriv kmin kmax kj x| ≤ 3 * (kmax - kmin) ^ 2 := by
  have hD : 0 < kmax - kmin := by linarith
  set φ := (kmax - kj) / (kmax - kmin) with hφ
  have hφ0 : 0 ≤ φ := div_nonneg (by linarith) hD.le
  have hφ1 : φ ≤ 1 := (div_le_one hD).2 (by linarith)
  unfold rcsBasisDeriv
  rw [← hφ]
  rcases le_total x kmin with h1 | h1
  · rw [posPow_of_nonpos (by norm_num) (by linarith), posPow_of_nonpos (by norm_num) (by linarith),
      posPow_of_nonpos (by norm_num) (by linarith)]
    simp only [mul_zero, sub_self, abs_zero]; positivity
  rcases le_total x kj with h2 | h2
  · rw [posPow_of_nonpos (by norm_num) (by linarith), posPow_of_nonneg _ (by linarith),
      posPow_of_nonpos (by norm_num) (by linarith)]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - kmin), mul_nonneg hφ0 (sq_nonneg
      (x - kmin))]
  rcases le_total x kmax with h3 | h3
  · rw [posPow_of_nonneg _ (by linarith), posPow_of_nonneg _ (by linarith),
      posPow_of_nonpos (by norm_num) (by linarith)]
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg hφ0 (sq_nonneg (x - kmin))]
  · rw [posPow_of_nonneg _ (by linarith), posPow_of_nonneg _ (by linarith),
      posPow_of_nonneg _ (by linarith)]
    have hval : 3 * (x - kj) ^ 2 - φ * (3 * (x - kmin) ^ 2) - (1 - φ) * (3 * (x - kmax) ^ 2) =
        -(3 * (kmax - kj) * (kj - kmin)) := by
      rw [hφ]; field_simp; ring
    rw [hval, abs_neg, abs_of_nonneg (by nlinarith)]
    nlinarith

/-- **A sufficient condition for monotonicity**: if `γ₁ ≥ 3 (kmax - kmin)² ∑_j |γ_j|`, then
`s' ≥ 0` everywhere. -/
theorem rcsDeriv_nonneg (hlt : kmin < kmax) (hk : ∀ j, k j ∈ Icc kmin kmax) {γ₁ : ℝ}
    {γ : Fin p → ℝ} (hγ : 3 * (kmax - kmin) ^ 2 * ∑ j, |γ j| ≤ γ₁) (x : ℝ) :
    0 ≤ rcsDeriv kmin kmax k γ₁ γ x := by
  unfold rcsDeriv
  have : -(∑ j, γ j * rcsBasisDeriv kmin kmax (k j) x) ≤ 3 * (kmax - kmin) ^ 2 * ∑ j, |γ j| := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hb := abs_rcsBasisDeriv_le (x := x) hlt (hk j).1 (hk j).2
    have := neg_abs_le (γ j * rcsBasisDeriv kmin kmax (k j) x)
    rw [abs_mul] at this
    nlinarith [abs_nonneg (γ j), abs_nonneg (rcsBasisDeriv kmin kmax (k j) x)]
  linarith

/-- Under the condition of `rcsDeriv_nonneg` the cumulative hazard `exp(s(log t))` is
nondecreasing on `(0, ∞)`. -/
theorem rpCumHazard_monotoneOn (hlt : kmin < kmax) (hk : ∀ j, k j ∈ Icc kmin kmax)
    {γ₀ γ₁ : ℝ} {γ : Fin p → ℝ} (hγ : 3 * (kmax - kmin) ^ 2 * ∑ j, |γ j| ≤ γ₁) :
    MonotoneOn (rpCumHazard (rcs kmin kmax k γ₀ γ₁ γ)) (Ioi 0) := by
  have hmono : Monotone (rcs kmin kmax k γ₀ γ₁ γ) :=
    monotone_of_deriv_nonneg (fun x => (hasDerivAt_rcs k γ₀ γ₁ γ x).differentiableAt)
      fun x => by rw [(hasDerivAt_rcs k γ₀ γ₁ γ x).deriv]; exact rcsDeriv_nonneg hlt hk hγ x
  intro a ha b _ hab
  exact exp_le_exp.2 (hmono (log_le_log ha hab))

/-- **A nonmonotone spline.** Knots `0, 1, 2` and `s = v₁`: `s(0) = 0 > s(1) = -1/2`, so
`exp(s(log t))` decreases from `t = 1` to `t = e`. -/
theorem rcs_not_monotone :
    rpCumHazard (rcs 0 2 ![1] 0 0 ![1]) (exp 1) < rpCumHazard (rcs 0 2 ![1] 0 0 ![1]) 1 := by
  unfold rpCumHazard rcs rcsBasis
  rw [log_exp, log_one]
  norm_num [posPow]

/-! ### Treatment by log time interaction -/

/-- **The hazard ratio under a treatment by log time interaction.** With
`log H(t; x) = s(log t) + β x + α x log t`, at `t > 0` with `s'(log t) ≠ 0` the cumulative
hazard ratio of `x = 1` to `x = 0` is `e^β t^α` and the hazard ratio is
`e^β t^α (1 + α / s'(log t))`. -/
theorem hazardRatio_logTime_interaction {s : ℝ → ℝ} {s' : ℝ} (β α : ℝ) {t : ℝ} (ht : 0 < t)
    (hs : HasDerivAt s s' (log t)) (hs0 : s' ≠ 0) :
    rpCumHazard (fun y => s y + β + α * y) t / rpCumHazard s t = exp β * t ^ α ∧
      ContinuousTime.curveHazard
          (ContinuousTime.expSurvival (rpCumHazard fun y => s y + β + α * y)) t /
        ContinuousTime.curveHazard (ContinuousTime.expSurvival (rpCumHazard s)) t =
        exp β * t ^ α * (1 + α / s') := by
  have hlog := Real.hasDerivAt_log ht.ne'
  have h0 : HasDerivAt (rpCumHazard s) (exp (s (log t)) * (s' * t⁻¹)) t :=
    (hs.comp t hlog).exp
  have hg : HasDerivAt (fun y => s y + β + α * y) (s' + α) (log t) := by
    have := (hs.add_const β).add ((hasDerivAt_id (log t)).const_mul α)
    simp only [id, mul_one] at this
    exact this
  have h1 : HasDerivAt (rpCumHazard fun y => s y + β + α * y)
      (exp (s (log t) + β + α * log t) * ((s' + α) * t⁻¹)) t :=
    (hg.comp t hlog).exp
  have hratio : rpCumHazard (fun y => s y + β + α * y) t / rpCumHazard s t = exp β * t ^ α := by
    unfold rpCumHazard
    rw [exp_add, exp_add, rpow_def_of_pos ht, mul_comm α]
    field_simp
  refine ⟨hratio, ?_⟩
  rw [ContinuousTime.curveHazard_expSurvival h1, ContinuousTime.curveHazard_expSurvival h0]
  rw [exp_add, exp_add, rpow_def_of_pos ht, mul_comm (log t) α]
  have := exp_pos (s (log t))
  field_simp

/-- **The coefficient is the log hazard ratio.** With `log H(t; x) = s(log t) + β x` and no
interaction, the hazard ratio of `x = 1` to `x = 0` is `e^β` at every `t > 0` with
`s'(log t) ≠ 0`. -/
theorem hazardRatio_ph {s : ℝ → ℝ} {s' : ℝ} (β : ℝ) {t : ℝ} (ht : 0 < t)
    (hs : HasDerivAt s s' (log t)) (hs0 : s' ≠ 0) :
    ContinuousTime.curveHazard (ContinuousTime.expSurvival (rpCumHazard fun y => s y + β)) t /
        ContinuousTime.curveHazard (ContinuousTime.expSurvival (rpCumHazard s)) t = exp β := by
  have h := (hazardRatio_logTime_interaction β 0 ht hs hs0).2
  rw [show (fun y => s y + β + 0 * y) = fun y => s y + β by funext y; ring, rpow_zero,
    zero_div, add_zero, mul_one, mul_one] at h
  exact h

/-- **The log density at an event time.** For `t > 0` with `s'(log t) > 0`, the density
`h(t) exp(-H(t))` of the model has logarithm `log s'(log t) + s(log t) - exp(s(log t)) - log t`.
Freeman and Carpenter's Equation (4) writes the event term without `-log t`, a term free of the
parameters. -/
theorem log_density_rp {s : ℝ → ℝ} {s' t : ℝ} (ht : 0 < t) (hs : HasDerivAt s s' (log t))
    (hs0 : 0 < s') :
    log (ContinuousTime.curveHazard (ContinuousTime.expSurvival (rpCumHazard s)) t *
        exp (-rpCumHazard s t)) =
      log s' + s (log t) - exp (s (log t)) - log t := by
  have h0 : HasDerivAt (rpCumHazard s) (exp (s (log t)) * (s' * t⁻¹)) t :=
    (hs.comp t (Real.hasDerivAt_log ht.ne')).exp
  rw [ContinuousTime.curveHazard_expSurvival h0, log_mul (by positivity) (exp_pos _).ne',
    log_mul (exp_pos _).ne' (by positivity), log_mul hs0.ne' (inv_pos.2 ht).ne', log_inv,
    log_exp, log_exp, rpCumHazard]
  ring

/-! ### Network consistency on the log cumulative hazard scale -/

/-- **Consistency at every time.** Log cumulative hazard contrasts
`d a b + α a b · log t` (Freeman and Carpenter, Equations (6) and (8), with a treatment by log
time interaction `α`) satisfy the consistency equations at every `t > 0` iff both the
contrasts `d` and the interaction contrasts `α` satisfy them. -/
theorem isConsistent_logCumHazard_iff {K : Type*} (d α : K → K → ℝ) :
    (∀ t, 0 < t → NetworkMetaAnalysis.IsConsistent fun a b => d a b + α a b * log t) ↔
      NetworkMetaAnalysis.IsConsistent d ∧ NetworkMetaAnalysis.IsConsistent α := by
  constructor
  · intro h
    have h1 := h 1 one_pos
    have he := h (exp 1) (exp_pos 1)
    simp only [log_one, mul_zero, add_zero, log_exp, mul_one] at h1 he
    refine ⟨fun a b c => h1 a b c, fun a b c => ?_⟩
    linarith [h1 a b c, he a b c]
  · rintro ⟨hd, hα⟩ t _ a b c
    beta_reduce
    rw [hd a b c, hα a b c]
    ring

/-- In the network model `log H_k(t) = s(log t) + d_k + α_k log t` the contrasts on the log
cumulative hazard scale are consistent at every time. -/
theorem isConsistent_logCumHazard {K : Type*} (s : ℝ → ℝ) (d α : K → ℝ) {t : ℝ} (ht : 0 < t) :
    NetworkMetaAnalysis.IsConsistent fun a b : K =>
      (s (log t) + d b + α b * log t) - (s (log t) + d a + α a * log t) := by
  have h := (isConsistent_logCumHazard_iff (fun a b : K => d b - d a)
    (fun a b => α b - α a)).2
    ⟨NetworkMetaAnalysis.isConsistent_sub d, NetworkMetaAnalysis.isConsistent_sub α⟩ t ht
  intro a b c
  have := h a b c
  simp only at this ⊢
  linarith

open NetworkMetaAnalysis in
/-- **The inconsistency parameter.** Adding `ω` to the comparison `a₀ → b₀` (and `-ω` to the
reverse) of consistent contrasts `θ_b - θ_a` (Freeman and Carpenter, Equation (10)) keeps the
consistency equations iff `ω = 0`, when a third treatment exists. -/
theorem isConsistent_inconsistency_iff {K : Type*} [DecidableEq K] (θ : K → ℝ) {a₀ b₀ c₀ : K}
    (hab : a₀ ≠ b₀) (hac : c₀ ≠ a₀) (hbc : c₀ ≠ b₀) (ω : ℝ) :
    NetworkMetaAnalysis.IsConsistent (fun a b : K =>
      θ b - θ a + (if a = a₀ ∧ b = b₀ then ω else 0) - (if a = b₀ ∧ b = a₀ then ω else 0)) ↔
      ω = 0 := by
  constructor
  · intro h
    have := h a₀ b₀ c₀
    simp [hab, hab.symm, hac, hbc] at this
    linarith
  · rintro rfl
    simpa using NetworkMetaAnalysis.isConsistent_sub θ

end RoystonParmar

end Survival

end CausalInference
