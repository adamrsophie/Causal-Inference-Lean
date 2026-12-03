/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelDevianceFamilies
public import CausalInference.NetworkMetaAnalysis.InformationCriterion
public import CausalInference.NetworkMetaAnalysis.RandomEffectsNetwork

/-!
# Likelihoods and links for network meta-analysis: deviances, leverage and multi-arm trials

A generalized linear model for network meta-analysis pairs a likelihood for the arm data with a
link function `g` and models `g(γ) = μ + δ` on the linear predictor scale. This file proves the
statements about the residual deviances, the leverages and the multi-arm random effects that
are used to fit and compare such models.

* **Poisson with exposure.** For a count `y ≥ 0` with fitted mean `μ = E e^η`, the deviance
  `2 (y log (y / μ) - (y - μ))` equals `2 μ φ(y / μ)` with the Kullback Leibler function `φ`
  (`poissonDeviance_eq_klFun`), so it is nonnegative and vanishes iff `μ = y`
  (`poissonDeviance_nonneg`, `poissonDeviance_eq_zero_iff`). A zero cell contributes `2 μ`
  (`poissonDeviance_zero`), which no finite linear predictor makes vanish. The deviance is the
  unit deviance of the Poisson family (`poissonDeviance_eq_unitDeviance`).
* **Multinomial.** For counts `r` summing to `n` and cell probabilities `p` summing to `1`, the
  deviance `2 ∑ r_m log (r_m / (n p_m))` equals `2 ∑ n p_m φ(r_m / (n p_m))`
  (`multinomialDeviance_eq_klFun`); it is nonnegative and vanishes iff `p_m = r_m / n` for every
  `m` (`multinomialDeviance_eq_zero_iff`). With two cells it is the binomial deviance
  (`binomialDeviance_eq_multinomialDeviance`).
* **Competing risks.** With constant hazards `λ_m > 0` over the time at risk `T`, the cause
  `m` occurs first with probability `(1 - e^{-Λ T}) λ_m / Λ`, `Λ = ∑ λ`, and no event occurs with
  probability `e^{-Λ T}`; these probabilities sum to `1` (`sum_competingRiskProb_add`).
* **Ordered categories.** For cutoffs `c₁ ≤ ⋯ ≤ c_J` and a distribution function `F`, the
  category probabilities `F(c_{j+1} - θ) - F(c_j - θ)` (with `F(c₀ - θ) = 0` and
  `F(c_{J+1} - θ) = 1`) are nonnegative and sum to `1` (`probitCategoryProb_nonneg`,
  `sum_probitCategoryProb`), and they are unchanged when `θ` and every cutoff are shifted by the
  same amount (`probitCategoryProb_add`): one cutoff has to be fixed.
* **Leverage.** For a deviance that is a sum of contributions `D = ∑ D_i`, the effective number
  of parameters is the sum of the leverages `p_{D,i} = D̄_i - D_i(θ̄)`
  (`effectiveParameters_sum`). With `x_i = ±√D̄_i` and `y_i = p_{D,i}`, every point lies on the
  parabola `x² + y = c_i` with `c_i` its contribution to the deviance information criterion, and
  `DIC = ∑ (x_i² + y_i)` (`devianceInformationCriterion_sum_sq_add`); `D̄_i ≥ 0` holds because
  every `D_i` is nonnegative. For a normal contribution `(y - θ_i)² / v` the leverage is
  `Var_π(θ_i) / v` (`effectiveParameters_normalContribution`).
* **Multi-arm trials.** For the trial specific effects `δ_2, …, δ_k` of a `k` arm trial, with
  variances `τ²` and covariances `τ² / 2`, the linear predictor of `δ_k` from the `m = k - 2`
  previous effects solves the normal equations `c (I + J) w = c 𝟙`, `c = τ² / 2`. Their unique
  solution is `w = 𝟙 / (m + 1) = 𝟙 / (k - 1)` (`smul_one_add_onesMatrix_mulVec_eq_const_iff`),
  and at the solution the variance `2c - 2 wᵀ(c 𝟙) + wᵀ c (I + J) w` of `δ_k - wᵀ δ` reduces to
  `2c - c ∑ w` (`residualVariance_eq_conditionalVariance`), which is `τ² k / (2 (k - 1))`
  (`conditionalVariance_multiArm`).

## Main definitions

* `poissonDeviance`, `multinomialDeviance`, `competingRiskProb`, `noEventProb`,
  `probitCumulative`, `probitCategoryProb`, `conditionalVariance`.

## Main results

* `poissonDeviance_eq_klFun`, `poissonDeviance_nonneg`, `poissonDeviance_eq_zero_iff`,
  `poissonDeviance_zero`, `poissonDeviance_eq_unitDeviance`.
* `multinomialDeviance_eq_klFun`, `multinomialDeviance_nonneg`,
  `multinomialDeviance_eq_zero_iff`, `binomialDeviance_eq_multinomialDeviance`.
* `sum_competingRiskProb_add`, `sum_probitCategoryProb`, `probitCategoryProb_nonneg`,
  `probitCategoryProb_add`.
* `effectiveParameters_sum`, `devianceInformationCriterion_sum_sq_add`,
  `effectiveParameters_normalContribution`.
* `smul_one_add_onesMatrix_mulVec_eq_const_iff`, `residualVariance_eq_conditionalVariance`,
  `conditionalVariance_multiArm`.

## References

* S. Dias, A. J. Sutton, A. E. Ades and N. J. Welton, *Evidence synthesis for decision making 2:
  a generalized linear modeling framework for pairwise and network meta-analysis of randomized
  controlled trials*, Medical Decision Making 33 (2013) 607 to 617.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Real Matrix MeasureTheory ProbabilityTheory InformationTheory

/-! ### The Poisson deviance -/

/-- The **Poisson deviance** of the count `y` at the fitted mean `μ`. -/
noncomputable def poissonDeviance (y μ : ℝ) : ℝ := 2 * (y * log (y / μ) - (y - μ))

theorem poissonDeviance_eq_klFun (y : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    poissonDeviance y μ = 2 * (μ * klFun (y / μ)) := by
  rw [poissonDeviance, mul_log_div_eq_klFun y hμ.ne']
  ring

/-- **A zero cell** contributes `2 μ`. -/
theorem poissonDeviance_zero (μ : ℝ) : poissonDeviance 0 μ = 2 * μ := by
  simp [poissonDeviance]

theorem poissonDeviance_nonneg {y μ : ℝ} (hy : 0 ≤ y) (hμ : 0 < μ) : 0 ≤ poissonDeviance y μ := by
  rw [poissonDeviance_eq_klFun y hμ]
  have := klFun_nonneg (div_nonneg hy hμ.le)
  positivity

/-- **The Poisson deviance vanishes exactly at the observed count.** -/
theorem poissonDeviance_eq_zero_iff {y μ : ℝ} (hy : 0 ≤ y) (hμ : 0 < μ) :
    poissonDeviance y μ = 0 ↔ μ = y := by
  rw [poissonDeviance_eq_klFun y hμ, mul_eq_zero, or_iff_right two_ne_zero, mul_eq_zero,
    or_iff_right hμ.ne', klFun_eq_zero_iff (div_nonneg hy hμ.le), div_eq_one_iff_eq hμ.ne',
    eq_comm]

/-- **The Poisson deviance is the unit deviance of the Poisson family**, the count `0`
included. -/
theorem poissonDeviance_eq_unitDeviance {y μ : ℝ} (hy : 0 ≤ y) (hμ : 0 < μ) :
    poissonDeviance y μ = GLM.unitDeviance exp Set.univ y μ := by
  rcases hy.eq_or_lt with h | h
  · rw [← h, poissonDeviance_zero, GLM.unitDeviance_poisson_zero hμ]
  · rw [GLM.unitDeviance_poisson h hμ, poissonDeviance]

/-! ### The multinomial deviance -/

section Multinomial

variable {M : Type*} [Fintype M]

/-- The **multinomial deviance** of the counts `r` out of `n` at the cell probabilities `p`. -/
noncomputable def multinomialDeviance (n : ℝ) (r p : M → ℝ) : ℝ :=
  2 * ∑ m, r m * log (r m / (n * p m))

theorem multinomialDeviance_eq_klFun {n : ℝ} {r p : M → ℝ} (hn : 0 < n) (hp : ∀ m, 0 < p m)
    (hp1 : ∑ m, p m = 1) (hr : ∑ m, r m = n) :
    multinomialDeviance n r p = 2 * ∑ m, n * p m * klFun (r m / (n * p m)) := by
  have hterm : ∀ m, r m * log (r m / (n * p m)) =
      n * p m * klFun (r m / (n * p m)) + (r m - n * p m) := fun m => by
    rw [mul_log_div_eq_klFun _ (mul_pos hn (hp m)).ne']
    ring
  have hzero : ∑ m, (r m - n * p m) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, hr]
    ring
  rw [multinomialDeviance, Finset.sum_congr rfl fun m _ => hterm m, Finset.sum_add_distrib, hzero,
    add_zero]

theorem multinomialDeviance_nonneg {n : ℝ} {r p : M → ℝ} (hn : 0 < n) (hr0 : ∀ m, 0 ≤ r m)
    (hp : ∀ m, 0 < p m) (hp1 : ∑ m, p m = 1) (hr : ∑ m, r m = n) :
    0 ≤ multinomialDeviance n r p := by
  rw [multinomialDeviance_eq_klFun hn hp hp1 hr]
  refine mul_nonneg zero_le_two (Finset.sum_nonneg fun m _ => ?_)
  have := klFun_nonneg (div_nonneg (hr0 m) (mul_pos hn (hp m)).le)
  have := hp m
  positivity

/-- **The multinomial deviance vanishes exactly at the observed proportions.** -/
theorem multinomialDeviance_eq_zero_iff {n : ℝ} {r p : M → ℝ} (hn : 0 < n) (hr0 : ∀ m, 0 ≤ r m)
    (hp : ∀ m, 0 < p m) (hp1 : ∑ m, p m = 1) (hr : ∑ m, r m = n) :
    multinomialDeviance n r p = 0 ↔ ∀ m, p m = r m / n := by
  have hnn : ∀ m, 0 ≤ n * p m * klFun (r m / (n * p m)) := fun m => by
    have := klFun_nonneg (div_nonneg (hr0 m) (mul_pos hn (hp m)).le)
    have := hp m
    positivity
  rw [multinomialDeviance_eq_klFun hn hp hp1 hr, mul_eq_zero, or_iff_right two_ne_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun m _ => hnn m]
  simp only [Finset.mem_univ, true_imp_iff]
  refine forall_congr' fun m => ?_
  have hnp : n * p m ≠ 0 := (mul_pos hn (hp m)).ne'
  rw [mul_eq_zero, or_iff_right hnp, klFun_eq_zero_iff (div_nonneg (hr0 m) (mul_pos hn (hp m)).le),
    div_eq_one_iff_eq hnp, eq_div_iff hn.ne', mul_comm, eq_comm]

end Multinomial

/-- **The binomial deviance is the multinomial deviance of two cells.** -/
theorem binomialDeviance_eq_multinomialDeviance (n y p : ℝ) :
    binomialDeviance n y p = multinomialDeviance n ![y, n - y] ![p, 1 - p] := by
  simp [binomialDeviance, multinomialDeviance, Fin.sum_univ_two]

/-! ### Competing risks -/

section CompetingRisks

variable {M : Type*} [Fintype M]

/-- The probability that the cause `m` occurs first during the time at risk `T`, with constant
cause specific hazards `λ`. -/
noncomputable def competingRiskProb (haz : M → ℝ) (T : ℝ) (m : M) : ℝ :=
  (1 - exp (-(∑ l, haz l) * T)) * (haz m / ∑ l, haz l)

/-- The probability that no event occurs during the time at risk `T`. -/
noncomputable def noEventProb (haz : M → ℝ) (T : ℝ) : ℝ := exp (-(∑ l, haz l) * T)

/-- **The outcome probabilities sum to one.** -/
theorem sum_competingRiskProb_add {haz : M → ℝ} (hhaz : ∑ l, haz l ≠ 0) (T : ℝ) :
    ∑ m, competingRiskProb haz T m + noEventProb haz T = 1 := by
  simp only [competingRiskProb, noEventProb]
  rw [← Finset.mul_sum, ← Finset.sum_div, div_self hhaz]
  ring

theorem competingRiskProb_pos {haz : M → ℝ} (hhaz : ∀ l, 0 < haz l) {T : ℝ} (hT : 0 < T) (m : M) :
    0 < competingRiskProb haz T m := by
  have hΛ : 0 < ∑ l, haz l := Finset.sum_pos (fun l _ => hhaz l) ⟨m, Finset.mem_univ m⟩
  have : exp (-(∑ l, haz l) * T) < 1 := exp_lt_one_iff.2 (by nlinarith)
  have := hhaz m
  unfold competingRiskProb
  apply mul_pos <;> [linarith; positivity]

end CompetingRisks

/-! ### Ordered categories -/

/-- The cumulative probability of the categories below `j` under the latent location `θ`, with
cutoffs `c 1, …, c J`: `0` for `j = 0`, `1` for `j > J`, `F(c_j - θ)` otherwise. -/
noncomputable def probitCumulative (F : ℝ → ℝ) (c : ℕ → ℝ) (J : ℕ) (θ : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if J < j then 1 else F (c j - θ)

/-- The probability of the category `j ∈ {0, …, J}`. -/
noncomputable def probitCategoryProb (F : ℝ → ℝ) (c : ℕ → ℝ) (J : ℕ) (θ : ℝ) (j : ℕ) : ℝ :=
  probitCumulative F c J θ (j + 1) - probitCumulative F c J θ j

/-- **The category probabilities sum to one.** -/
theorem sum_probitCategoryProb (F : ℝ → ℝ) (c : ℕ → ℝ) (J : ℕ) (θ : ℝ) :
    ∑ j ∈ Finset.range (J + 1), probitCategoryProb F c J θ j = 1 := by
  simp only [probitCategoryProb]
  rw [Finset.sum_range_sub (probitCumulative F c J θ)]
  simp [probitCumulative]

/-- **The category probabilities are nonnegative** for a monotone `F` with values in `[0, 1]`
and ordered cutoffs. -/
theorem probitCategoryProb_nonneg {F : ℝ → ℝ} (hF : Monotone F) (hF0 : ∀ x, 0 ≤ F x)
    (hF1 : ∀ x, F x ≤ 1) {c : ℕ → ℝ} (hc : Monotone c) (J : ℕ) (θ : ℝ) (j : ℕ) :
    0 ≤ probitCategoryProb F c J θ j := by
  unfold probitCategoryProb probitCumulative
  simp only [Nat.add_one_ne_zero, ite_false, sub_nonneg]
  have hcj : c j ≤ c (j + 1) := hc (Nat.le_succ j)
  split_ifs <;> first | exact le_rfl | exact hF1 _ | exact hF0 _ | exact zero_le_one | omega |
    exact hF (by linarith)

/-- **Location shift**: shifting the latent location and every cutoff by `a` leaves every
category probability unchanged. -/
theorem probitCategoryProb_add (F : ℝ → ℝ) (c : ℕ → ℝ) (J : ℕ) (θ a : ℝ) (j : ℕ) :
    probitCategoryProb F (fun i => c i + a) J (θ + a) j = probitCategoryProb F c J θ j := by
  simp [probitCategoryProb, probitCumulative, add_sub_add_right_eq_sub]

/-! ### Leverage and the deviance information criterion -/

section Leverage

variable {ι : Type*} {A : Type*} [Fintype A]

/-- **The effective number of parameters is the sum of the leverages** `p_{D,i} = D̄_i - D_i(θ̄)`
for a deviance `D = ∑ D_i` with posterior integrable contributions. -/
theorem effectiveParameters_sum {P : Measure (EuclideanSpace ℝ ι)}
    {D : A → EuclideanSpace ℝ ι → ℝ} (hD : ∀ a, Integrable (D a) P) :
    effectiveParameters P (fun θ => ∑ a, D a θ) = ∑ a, effectiveParameters P (D a) := by
  simp only [effectiveParameters, posteriorMeanDeviance,
    integral_finsetSum _ fun a _ => hD a, Finset.sum_sub_distrib]

/-- **The leverage plot.** With `x_i = ±√D̄_i` and `y_i = p_{D,i}`, the point `(x_i, y_i)` lies
on the parabola `x² + y = D̄_i + p_{D,i}`, and the deviance information criterion of
`D = ∑ D_i` is `∑ (x_i² + y_i)`. The posterior mean deviances `D̄_i` are nonnegative because the
contributions are. -/
theorem devianceInformationCriterion_sum_sq_add {P : Measure (EuclideanSpace ℝ ι)}
    {D : A → EuclideanSpace ℝ ι → ℝ} (hD : ∀ a, Integrable (D a) P) (hD0 : ∀ a θ, 0 ≤ D a θ)
    (s : A → ℝ) (hs : ∀ a, s a = 1 ∨ s a = -1) :
    (∀ a, (s a * √(posteriorMeanDeviance P (D a))) ^ 2 + effectiveParameters P (D a) =
      devianceInformationCriterion P (D a)) ∧
    devianceInformationCriterion P (fun θ => ∑ a, D a θ) =
      ∑ a, ((s a * √(posteriorMeanDeviance P (D a))) ^ 2 + effectiveParameters P (D a)) := by
  have hpt : ∀ a, (s a * √(posteriorMeanDeviance P (D a))) ^ 2 + effectiveParameters P (D a) =
      devianceInformationCriterion P (D a) := fun a => by
    have h0 : 0 ≤ posteriorMeanDeviance P (D a) := integral_nonneg (hD0 a)
    have hs2 : s a ^ 2 = 1 := by rcases hs a with h | h <;> simp [h]
    rw [mul_pow, hs2, one_mul, sq_sqrt h0, devianceInformationCriterion]
  refine ⟨hpt, ?_⟩
  simp only [devianceInformationCriterion, effectiveParameters_sum hD,
    Finset.sum_add_distrib]
  congr 1
  refine (integral_finsetSum _ fun a _ => hD a).trans (Finset.sum_congr rfl fun a _ => ?_)
  have h0 : 0 ≤ posteriorMeanDeviance P (D a) := integral_nonneg (hD0 a)
  have hs2 : s a ^ 2 = 1 := by rcases hs a with h | h <;> simp [h]
  rw [mul_pow, hs2, one_mul, sq_sqrt h0, posteriorMeanDeviance]

/-- **The leverage of a normal contribution** `(y - θ_i)² / v` with sampling variance `v > 0` is
`Var_π(θ_i) / v`, the ratio of the posterior variance to the sampling variance. -/
theorem effectiveParameters_normalContribution {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (i : ι) (hθ : MemLp (fun θ : EuclideanSpace ℝ ι => θ i) 2 P)
    (y : ℝ) {v : ℝ} (hv : 0 < v) :
    effectiveParameters P (fun θ => (y - θ i) ^ 2 / v) = Var[fun θ => θ i; P] / v := by
  have h := integral_sub_mul_sub_eq hθ hθ y y
  rw [covariance_self hθ.aemeasurable] at h
  simp only [effectiveParameters, posteriorMeanDeviance, posteriorMean, PiLp.toLp_apply]
  rw [integral_div, show (fun θ : EuclideanSpace ℝ ι => (y - θ i) ^ 2) =
    fun θ => (θ i - y) * (θ i - y) from funext fun θ => by ring, h]
  have := hv.ne'
  field_simp
  ring

end Leverage

/-! ### Multi-arm trials -/

section MultiArm

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The coefficients of the linear predictor of a new trial specific effect.** With
`m` previous effects of covariance `c (I + J)` and covariance `c` with the new effect, the normal
equations `c (I + J) w = c 𝟙` have the unique solution `w = 𝟙 / (m + 1)`. -/
theorem smul_one_add_onesMatrix_mulVec_eq_const_iff {c : ℝ} (hc : c ≠ 0) (w : m → ℝ) :
    (c • (1 + onesMatrix m)) *ᵥ w = (fun _ => c) ↔
      w = fun _ => ((Fintype.card m : ℝ) + 1)⁻¹ := by
  have hm : ((Fintype.card m : ℝ) + 1) ≠ 0 := by positivity
  rw [smul_one_add_onesMatrix_mulVec]
  constructor
  · intro h
    have hk : ∀ k, w k = 1 - ∑ i, w i := fun k => by
      have := congrFun h k
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at this
      have := mul_left_cancel₀ hc (this.trans (mul_one c).symm)
      linarith
    have hS : ∑ i, w i = Fintype.card m * (1 - ∑ i, w i) := by
      calc ∑ i, w i = ∑ _i : m, (1 - ∑ j, w j) := Finset.sum_congr rfl fun k _ => hk k
        _ = _ := by simp; ring
    funext k
    rw [hk k]
    field_simp
    linear_combination -hS
  · intro h
    funext k
    simp only [h, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
    ring

omit [DecidableEq m] in
/-- The **residual variance** of the linear predictor of a new effect of variance `2 c` from `m`
previous effects with weights `w`: `2 c - c ∑ w`. -/
def conditionalVariance (c : ℝ) (w : m → ℝ) : ℝ := 2 * c - c * ∑ i, w i

/-- **The residual variance at the normal equations.** If `w` solves `c (I + J) w = c 𝟙`, the
variance `2c - 2 wᵀ(c 𝟙) + wᵀ c (I + J) w` of `δ_new - wᵀ δ`, for `Var δ_new = 2c`,
`Cov(δ_new, δ) = c 𝟙` and `Cov δ = c (I + J)`, equals `2c - c ∑ w`. -/
theorem residualVariance_eq_conditionalVariance {c : ℝ} {w : m → ℝ}
    (hw : (c • (1 + onesMatrix m)) *ᵥ w = fun _ => c) :
    2 * c - 2 * (w ⬝ᵥ fun _ => c) + w ⬝ᵥ ((c • (1 + onesMatrix m)) *ᵥ w) =
      conditionalVariance c w := by
  rw [hw]
  simp only [dotProduct, conditionalVariance, ← Finset.sum_mul]
  ring

omit [DecidableEq m] in
/-- **The residual variance in a multi-arm trial.** For the effect of the arm `k = m + 2` with
variance `τ²`, predicted from the `m` previous effects, the residual variance is
`τ² k / (2 (k - 1))`. -/
theorem conditionalVariance_multiArm (τsq : ℝ) :
    conditionalVariance (τsq / 2) (fun _ : m => ((Fintype.card m : ℝ) + 1)⁻¹) =
      τsq * (Fintype.card m + 2) / (2 * (Fintype.card m + 1)) := by
  have hm : ((Fintype.card m : ℝ) + 1) ≠ 0 := by positivity
  simp only [conditionalVariance, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

end MultiArm

end NetworkMetaAnalysis

end CausalInference
