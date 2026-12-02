/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.InformationCriterion

/-!
# Predictive information criteria for a general posterior

Data `y₁, …, yₙ` (indexed by a finite type `ι`) are modeled as independent given a parameter
`θ ∈ Θ` with pointwise density `p(yᵢ | θ) = p θ (y i)`. The posterior is any probability measure
`π` on `Θ`. Following Gelman, Hwang and Vehtari (2014):

* the **predictive density** `p_post(ỹ) = E_π p(ỹ | θ)` (`predictiveDensity`);
* the **log pointwise predictive density** `lppd = ∑ᵢ log p_post(yᵢ)` (`lppd`);
* the **expected log pointwise predictive density** for new data `ỹᵢ ~ fᵢ`,
  `elppd = ∑ᵢ E_{fᵢ} log p_post(ỹᵢ)` (`elppd`);
* the **expected log predictive density given a point estimate** `θ̂`,
  `∑ᵢ E_{fᵢ} log p(ỹᵢ | θ̂)` (`elpdPlugIn`);
* the **log likelihood** `log p(y | θ) = ∑ᵢ log p(yᵢ | θ)` (`logLik`), and its posterior mean
  `∑ᵢ E_π log p(yᵢ | θ)` (`meanLogLik`);
* **AIC** `-2 log p(y | θ̂) + 2k` (`aic`);
* **DIC** with `p_DIC = 2 (log p(y | θ̂) - E_π log p(y | θ))` at a plug-in point `θ̂` (`pDic`,
  `dic`) and the variance form `p_DIC alt = 2 Var_π log p(y | θ)` (`pDicAlt`);
* **WAIC** with `p_WAIC1 = 2 ∑ᵢ (log E_π p(yᵢ | θ) - E_π log p(yᵢ | θ))` (`pWaic1`) and
  `p_WAIC2 = ∑ᵢ Var_π log p(yᵢ | θ)` (`pWaic2`), and `WAIC = -2 (lppd - p_WAIC)`;
* **leave one out cross validation** `lppd_loo = ∑ᵢ log p_post(-i)(yᵢ)` for a family of
  posteriors `π₋ᵢ` (`lppdLoo`), and `p_loo = lppd - lppd_loo` (`pLoo`).

## Main results

* **Jensen** (`integral_log_le_log_integral`, `integral_log_eq_log_integral_iff`): for a positive
  density, `E_π log p ≤ log E_π p`, with equality exactly when `p` is `π`-almost surely constant.
* `meanLogLik_le_lppd`, `integral_logLik_le_lppd`, `pWaic1_nonneg`, `pWaic1_eq_zero_iff`,
  `pWaic2_nonneg`, `pDicAlt_nonneg`.
* **Plug-in bounds**: `integral_logLik_le_logLik_of_isMaxOn` (the posterior mean log likelihood
  is at most the maximized log likelihood, so `p_DIC ≥ 0` at the maximum likelihood estimate,
  `pDic_nonneg_of_isMaxOn`), `log_integral_exp_logLik_le` (the joint log predictive density is at
  most the maximized log likelihood), and `lppd_le_sum_log_of_le` (the pointwise version bounds
  `lppd` by the sum of the pointwise maxima). The pointwise `lppd` itself can exceed the
  maximized log likelihood: see `PredictiveCriterionNormalMean`.
* **Bridges to the deviance information criterion of `InformationCriterion`**
  (`effectiveParameters_eq_pDic`, `devianceInformationCriterion_eq_dic`): with the deviance
  `D = -2 log p(y | θ)` and `θ̂` the posterior mean, `p_D = p_DIC` and
  `devianceInformationCriterion` is `dic`.

## References

* A. Gelman, J. Hwang and A. Vehtari, *Understanding predictive information criteria for
  Bayesian models*, Statistics and Computing 24 (2014), 997 to 1016.
* D. J. Spiegelhalter, N. G. Best, B. P. Carlin and A. van der Linde, *Bayesian measures of
  model complexity and fit*, Journal of the Royal Statistical Society B 64 (2002).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open MeasureTheory ProbabilityTheory

variable {Θ Y ι : Type*} [MeasurableSpace Θ] [Fintype ι]

/-! ### Definitions -/

/-- The **posterior predictive density** `p_post(ỹ) = ∫ p(ỹ | θ) dπ(θ)`. -/
noncomputable def predictiveDensity (π : Measure Θ) (p : Θ → Y → ℝ) (y : Y) : ℝ :=
  ∫ θ, p θ y ∂π

/-- The **log pointwise predictive density** `lppd = ∑ᵢ log p_post(yᵢ)`. -/
noncomputable def lppd (π : Measure Θ) (p : Θ → Y → ℝ) (y : ι → Y) : ℝ :=
  ∑ i, Real.log (predictiveDensity π p (y i))

/-- The **expected log pointwise predictive density** for new data `ỹᵢ ~ fᵢ`:
`elppd = ∑ᵢ ∫ log p_post(ỹ) dfᵢ(ỹ)`. -/
noncomputable def elppd [MeasurableSpace Y] (π : Measure Θ) (p : Θ → Y → ℝ)
    (f : ι → Measure Y) : ℝ :=
  ∑ i, ∫ z, Real.log (predictiveDensity π p z) ∂f i

/-- The **expected log predictive density given a point estimate** `θ̂`, for new data
`ỹᵢ ~ fᵢ`: `∑ᵢ ∫ log p(ỹ | θ̂) dfᵢ(ỹ)`. -/
noncomputable def elpdPlugIn [MeasurableSpace Y] (p : Θ → Y → ℝ) (θhat : Θ)
    (f : ι → Measure Y) : ℝ :=
  ∑ i, ∫ z, Real.log (p θhat z) ∂f i

/-- The **log likelihood** `log p(y | θ) = ∑ᵢ log p(yᵢ | θ)`. -/
noncomputable def logLik (p : Θ → Y → ℝ) (y : ι → Y) (θ : Θ) : ℝ :=
  ∑ i, Real.log (p θ (y i))

/-- The **posterior mean of the pointwise log likelihood**, `∑ᵢ E_π log p(yᵢ | θ)`. -/
noncomputable def meanLogLik (π : Measure Θ) (p : Θ → Y → ℝ) (y : ι → Y) : ℝ :=
  ∑ i, ∫ θ, Real.log (p θ (y i)) ∂π

/-- The **Akaike information criterion** `AIC = -2 log p(y | θ̂) + 2k` at the estimate `θ̂`. -/
noncomputable def aic (p : Θ → Y → ℝ) (y : ι → Y) (θhat : Θ) (k : ℝ) : ℝ :=
  -2 * logLik p y θhat + 2 * k

/-- The **DIC effective number of parameters** at a plug-in point `θ̂`:
`p_DIC = 2 (log p(y | θ̂) - E_π log p(y | θ))`. -/
noncomputable def pDic (π : Measure Θ) (p : Θ → Y → ℝ) (y : ι → Y) (θhat : Θ) : ℝ :=
  2 * (logLik p y θhat - ∫ θ, logLik p y θ ∂π)

/-- The **deviance information criterion** `DIC = -2 log p(y | θ̂) + 2 p_DIC`. -/
noncomputable def dic (π : Measure Θ) (p : Θ → Y → ℝ) (y : ι → Y) (θhat : Θ) : ℝ :=
  -2 * logLik p y θhat + 2 * pDic π p y θhat

/-- The **variance form of the DIC effective number of parameters**,
`p_DIC alt = 2 Var_π log p(y | θ)`. -/
noncomputable def pDicAlt (π : Measure Θ) (p : Θ → Y → ℝ) (y : ι → Y) : ℝ :=
  2 * variance (logLik p y) π

/-- The **first WAIC effective number of parameters**,
`p_WAIC1 = 2 ∑ᵢ (log E_π p(yᵢ | θ) - E_π log p(yᵢ | θ))`. -/
noncomputable def pWaic1 (π : Measure Θ) (p : Θ → Y → ℝ) (y : ι → Y) : ℝ :=
  2 * (lppd π p y - meanLogLik π p y)

/-- The **second WAIC effective number of parameters**, `p_WAIC2 = ∑ᵢ Var_π log p(yᵢ | θ)`. -/
noncomputable def pWaic2 (π : Measure Θ) (p : Θ → Y → ℝ) (y : ι → Y) : ℝ :=
  ∑ i, variance (fun θ => Real.log (p θ (y i))) π

/-- **WAIC** on the deviance scale with a given correction `p_WAIC`: `-2 (lppd - p_WAIC)`. -/
noncomputable def waic (π : Measure Θ) (p : Θ → Y → ℝ) (y : ι → Y) (pW : ℝ) : ℝ :=
  -2 * (lppd π p y - pW)

/-- The **leave one out log predictive density** `lppd_loo = ∑ᵢ log p_post(-i)(yᵢ)`, where
`πloo i` is the posterior given the data without the point `i`. -/
noncomputable def lppdLoo (πloo : ι → Measure Θ) (p : Θ → Y → ℝ) (y : ι → Y) : ℝ :=
  ∑ i, Real.log (predictiveDensity (πloo i) p (y i))

/-- The **leave one out effective number of parameters** `p_loo = lppd - lppd_loo`. -/
noncomputable def pLoo (π : Measure Θ) (πloo : ι → Measure Θ) (p : Θ → Y → ℝ) (y : ι → Y) :
    ℝ :=
  lppd π p y - lppdLoo πloo p y

/-! ### Jensen's inequality for the logarithm -/

section Jensen

variable {π : Measure Θ} [IsProbabilityMeasure π] {f : Θ → ℝ}

/-- `x - 1 - log x ≥ 0` for `x > 0`, written at `x = a / m`. -/
lemma log_le_log_add_div_sub_one {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    Real.log a ≤ Real.log m + a / m - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hm)
  rw [Real.log_div ha.ne' hm.ne'] at h
  linarith

/-- The mean of a positive integrable function is positive. -/
lemma integral_pos_of_pos (hpos : ∀ θ, 0 < f θ) (hf : Integrable f π) : 0 < ∫ θ, f θ ∂π := by
  rw [integral_pos_iff_support_of_nonneg (fun θ => (hpos θ).le) hf]
  have : Function.support f = Set.univ := Set.eq_univ_of_forall fun θ => (hpos θ).ne'
  simp [this]

/-- **Jensen's inequality for the logarithm**: for a positive function `f` with `f` and `log f`
integrable under a probability measure, `E log f ≤ log E f`. -/
theorem integral_log_le_log_integral (hpos : ∀ θ, 0 < f θ) (hf : Integrable f π)
    (hlog : Integrable (fun θ => Real.log (f θ)) π) :
    ∫ θ, Real.log (f θ) ∂π ≤ Real.log (∫ θ, f θ ∂π) := by
  set m := ∫ θ, f θ ∂π
  have hm : 0 < m := integral_pos_of_pos hpos hf
  have h1 : Integrable (fun θ => Real.log m + f θ / m) π :=
    (integrable_const _).add (hf.div_const m)
  have hint : Integrable (fun θ => Real.log m + f θ / m - 1) π := h1.sub (integrable_const _)
  calc ∫ θ, Real.log (f θ) ∂π ≤ ∫ θ, (Real.log m + f θ / m - 1) ∂π :=
        integral_mono hlog hint fun θ => log_le_log_add_div_sub_one (hpos θ) hm
    _ = Real.log m := by
        rw [integral_sub h1 (integrable_const _),
          integral_add (integrable_const _) (hf.div_const m), integral_div]
        simp [m, div_self hm.ne']

/-- **The equality case of Jensen's inequality for the logarithm**: under the hypotheses of
`integral_log_le_log_integral`, `E log f = log E f` exactly when `f` is almost surely
constant. -/
theorem integral_log_eq_log_integral_iff (hpos : ∀ θ, 0 < f θ) (hf : Integrable f π)
    (hlog : Integrable (fun θ => Real.log (f θ)) π) :
    ∫ θ, Real.log (f θ) ∂π = Real.log (∫ θ, f θ ∂π) ↔ ∃ c, ∀ᵐ θ ∂π, f θ = c := by
  set m := ∫ θ, f θ ∂π
  have hm : 0 < m := integral_pos_of_pos hpos hf
  constructor
  · intro heq
    refine ⟨m, ?_⟩
    set g : Θ → ℝ := fun θ => Real.log m + f θ / m - 1 - Real.log (f θ)
    have hg0 : 0 ≤ᵐ[π] g := Filter.Eventually.of_forall fun θ => by
      simp only [Pi.zero_apply, g]
      linarith [log_le_log_add_div_sub_one (hpos θ) hm]
    have h1 : Integrable (fun θ => Real.log m + f θ / m) π :=
      (integrable_const _).add (hf.div_const m)
    have h2 : Integrable (fun θ => Real.log m + f θ / m - 1) π := h1.sub (integrable_const _)
    have hgi : Integrable g π := h2.sub hlog
    have hgint : ∫ θ, g θ ∂π = 0 := by
      simp only [g]
      rw [integral_sub h2 hlog, integral_sub h1 (integrable_const _),
        integral_add (integrable_const _) (hf.div_const m), integral_div, heq]
      simp [m, div_self hm.ne']
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hg0 hgi).1 hgint
    filter_upwards [hzero] with θ hθ
    simp only [Pi.zero_apply, g] at hθ
    by_contra hne
    have hx : f θ / m ≠ 1 := fun h => hne (by field_simp at h; linarith)
    have hlt := Real.log_lt_sub_one_of_pos (div_pos (hpos θ) hm) hx
    rw [Real.log_div (hpos θ).ne' hm.ne'] at hlt
    linarith
  · rintro ⟨c, hc⟩
    have hm' : m = c := by
      simp only [m]
      rw [integral_congr_ae hc]
      simp
    rw [integral_congr_ae (hc.mono fun θ hθ => by rw [hθ]), hm']
    simp

end Jensen

/-! ### General facts -/

section General

variable {π : Measure Θ} [IsProbabilityMeasure π] {p : Θ → Y → ℝ} {y : ι → Y}

/-- **`lppd` dominates the posterior mean of the pointwise log likelihood**:
`∑ᵢ E_π log p(yᵢ | θ) ≤ lppd`, for positive densities with `p(yᵢ | ·)` and `log p(yᵢ | ·)`
integrable. -/
theorem meanLogLik_le_lppd (hpos : ∀ θ i, 0 < p θ (y i))
    (hint : ∀ i, Integrable (fun θ => p θ (y i)) π)
    (hlog : ∀ i, Integrable (fun θ => Real.log (p θ (y i))) π) :
    meanLogLik π p y ≤ lppd π p y :=
  Finset.sum_le_sum fun i _ =>
    integral_log_le_log_integral (fun θ => hpos θ i) (hint i) (hlog i)

omit [IsProbabilityMeasure π] in
/-- The posterior mean of the log likelihood is the sum of the pointwise posterior means. -/
theorem integral_logLik_eq_meanLogLik (hlog : ∀ i, Integrable (fun θ => Real.log (p θ (y i))) π) :
    ∫ θ, logLik p y θ ∂π = meanLogLik π p y := by
  simp only [logLik, meanLogLik]
  exact integral_finsetSum _ fun i _ => hlog i

/-- **`lppd ≥ E_π log p(y | θ)`**: the log pointwise predictive density is at least the
posterior mean of the log likelihood. -/
theorem integral_logLik_le_lppd (hpos : ∀ θ i, 0 < p θ (y i))
    (hint : ∀ i, Integrable (fun θ => p θ (y i)) π)
    (hlog : ∀ i, Integrable (fun θ => Real.log (p θ (y i))) π) :
    ∫ θ, logLik p y θ ∂π ≤ lppd π p y := by
  rw [integral_logLik_eq_meanLogLik hlog]
  exact meanLogLik_le_lppd hpos hint hlog

/-- **`p_WAIC1 ≥ 0`** (Jensen). -/
theorem pWaic1_nonneg (hpos : ∀ θ i, 0 < p θ (y i))
    (hint : ∀ i, Integrable (fun θ => p θ (y i)) π)
    (hlog : ∀ i, Integrable (fun θ => Real.log (p θ (y i))) π) :
    0 ≤ pWaic1 π p y := by
  have := meanLogLik_le_lppd hpos hint hlog
  simp only [pWaic1]
  linarith

/-- **`p_WAIC1 = 0` exactly when every pointwise likelihood `θ ↦ p(yᵢ | θ)` is almost surely
constant under the posterior.** -/
theorem pWaic1_eq_zero_iff (hpos : ∀ θ i, 0 < p θ (y i))
    (hint : ∀ i, Integrable (fun θ => p θ (y i)) π)
    (hlog : ∀ i, Integrable (fun θ => Real.log (p θ (y i))) π) :
    pWaic1 π p y = 0 ↔ ∀ i, ∃ c, ∀ᵐ θ ∂π, p θ (y i) = c := by
  have hterm : ∀ i, 0 ≤ Real.log (predictiveDensity π p (y i)) - ∫ θ, Real.log (p θ (y i)) ∂π :=
    fun i => sub_nonneg.2 (integral_log_le_log_integral (fun θ => hpos θ i) (hint i) (hlog i))
  have hsum : pWaic1 π p y = 2 * ∑ i, (Real.log (predictiveDensity π p (y i)) -
      ∫ θ, Real.log (p θ (y i)) ∂π) := by
    simp only [pWaic1, lppd, meanLogLik, Finset.sum_sub_distrib]
  rw [hsum, mul_eq_zero, or_iff_right (two_ne_zero), Finset.sum_eq_zero_iff_of_nonneg
    fun i _ => hterm i]
  refine forall_congr' fun i => ?_
  rw [← integral_log_eq_log_integral_iff (fun θ => hpos θ i) (hint i) (hlog i), sub_eq_zero,
    eq_comm, predictiveDensity]
  simp

/-- **`p_WAIC2 ≥ 0`**: a sum of variances. -/
theorem pWaic2_nonneg (π : Measure Θ) (p : Θ → Y → ℝ) (y : ι → Y) : 0 ≤ pWaic2 π p y :=
  Finset.sum_nonneg fun _ _ => variance_nonneg _ _

/-- **`p_DIC alt ≥ 0`**: twice a variance. -/
theorem pDicAlt_nonneg (π : Measure Θ) (p : Θ → Y → ℝ) (y : ι → Y) : 0 ≤ pDicAlt π p y :=
  mul_nonneg zero_le_two (variance_nonneg _ _)

/-- **The posterior mean log likelihood is at most the maximized log likelihood**: if `θ̂`
maximizes `log p(y | ·)` and the log likelihood is integrable, then
`E_π log p(y | θ) ≤ log p(y | θ̂)`. -/
theorem integral_logLik_le_logLik_of_isMaxOn {θhat : Θ}
    (hmax : IsMaxOn (logLik p y) Set.univ θhat) (hint : Integrable (logLik p y) π) :
    ∫ θ, logLik p y θ ∂π ≤ logLik p y θhat := by
  calc ∫ θ, logLik p y θ ∂π ≤ ∫ _θ, logLik p y θhat ∂π :=
        integral_mono hint (integrable_const _) fun θ => hmax (Set.mem_univ θ)
    _ = logLik p y θhat := by simp

/-- **`p_DIC ≥ 0` at the maximum likelihood estimate.** -/
theorem pDic_nonneg_of_isMaxOn {θhat : Θ} (hmax : IsMaxOn (logLik p y) Set.univ θhat)
    (hint : Integrable (logLik p y) π) : 0 ≤ pDic π p y θhat := by
  have := integral_logLik_le_logLik_of_isMaxOn hmax hint
  simp only [pDic]
  linarith

/-- **The joint log predictive density is at most the maximized log likelihood**:
`log E_π p(y | θ) ≤ log p(y | θ̂)` with `p(y | θ) = exp(log p(y | θ))`, if `θ̂` maximizes the
log likelihood and the likelihood is integrable. -/
theorem log_integral_exp_logLik_le {θhat : Θ} (hmax : IsMaxOn (logLik p y) Set.univ θhat)
    (hint : Integrable (fun θ => Real.exp (logLik p y θ)) π) :
    Real.log (∫ θ, Real.exp (logLik p y θ) ∂π) ≤ logLik p y θhat := by
  have hpos : 0 < ∫ θ, Real.exp (logLik p y θ) ∂π :=
    integral_pos_of_pos (fun θ => Real.exp_pos _) hint
  rw [Real.log_le_iff_le_exp hpos]
  calc ∫ θ, Real.exp (logLik p y θ) ∂π ≤ ∫ _θ, Real.exp (logLik p y θhat) ∂π :=
        integral_mono hint (integrable_const _) fun θ =>
          Real.exp_le_exp.2 (hmax (Set.mem_univ θ))
    _ = Real.exp (logLik p y θhat) := by simp

/-- **`lppd` is at most the sum of the logarithms of the pointwise maxima**: if
`p(yᵢ | θ) ≤ Mᵢ` for every `θ`, then `lppd ≤ ∑ᵢ log Mᵢ`. -/
theorem lppd_le_sum_log_of_le (hpos : ∀ θ i, 0 < p θ (y i))
    (hint : ∀ i, Integrable (fun θ => p θ (y i)) π) {M : ι → ℝ} (hM : ∀ θ i, p θ (y i) ≤ M i) :
    lppd π p y ≤ ∑ i, Real.log (M i) := by
  refine Finset.sum_le_sum fun i _ => ?_
  have hpd : 0 < predictiveDensity π p (y i) :=
    integral_pos_of_pos (fun θ => hpos θ i) (hint i)
  refine Real.log_le_log hpd ?_
  calc predictiveDensity π p (y i) ≤ ∫ _θ, M i ∂π :=
        integral_mono (hint i) (integrable_const _) fun θ => hM θ i
    _ = M i := by simp

end General

/-! ### Bridges to the deviance information criterion -/

section Bridge

variable {κ : Type*} {π : Measure (EuclideanSpace ℝ κ)}
  {p : EuclideanSpace ℝ κ → Y → ℝ} {y : ι → Y}

/-- **`p_D = p_DIC`**: with the deviance `D(θ) = -2 log p(y | θ)` and the posterior mean as the
plug-in point, the effective number of parameters of `InformationCriterion` is `pDic`. -/
theorem effectiveParameters_eq_pDic :
    effectiveParameters π (fun θ => -2 * logLik p y θ) = pDic π p y (posteriorMean π) := by
  simp only [effectiveParameters, posteriorMeanDeviance, pDic, integral_const_mul]
  ring

/-- **`devianceInformationCriterion` is `dic`** at the posterior mean, for the deviance
`D(θ) = -2 log p(y | θ)`. -/
theorem devianceInformationCriterion_eq_dic :
    devianceInformationCriterion π (fun θ => -2 * logLik p y θ) = dic π p y (posteriorMean π) := by
  rw [(devianceInformationCriterion_eq π _).1, effectiveParameters_eq_pDic, dic]

end Bridge

end NetworkMetaAnalysis

end CausalInference
