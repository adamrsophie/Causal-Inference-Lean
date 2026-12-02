/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelDeviance
public import CausalInference.Estimation.ExponentialDispersionInstancesCount
public import CausalInference.NetworkMetaAnalysis.Deviance

/-!
# Closed forms of the unit deviance for five families

The unit deviance `d(y, μ)` of `GLM.unitDeviance` in closed form, with the responses on the
boundary of the mean space computed from the saturated supremum itself.

* **Normal**: `d(y, μ) = (y - μ)²`.
* **Poisson**: the conjugate is `μ log μ - μ` (`conjugate_poisson`),
  `d(y, μ) = 2 (y log (y / μ) - (y - μ))` for `y > 0`, and `d(0, μ) = 2 μ`, where
  the saturated supremum `sup_θ (-e^θ) = 0` is not attained (`satTerm_poisson_zero_not_mem`).
* **Bernoulli**: `d(y, μ) = 2 (y log (y / μ) + (1 - y) log ((1 - y) / (1 - μ)))` for
  `0 < y < 1`, `d(0, μ) = -2 log (1 - μ)` and `d(1, μ) = -2 log μ`, where the saturated suprema
  `sup_θ (-log (1 + e^θ)) = 0` and `sup_θ (θ - log (1 + e^θ)) = 0` are not attained
  (`satTerm_bernoulli_zero_not_mem`, `satTerm_bernoulli_one_not_mem`).
* **Binomial**: for `n` trials, `y` successes with `0 ≤ y ≤ n` and success probability `p`, the
  library's `NetworkMetaAnalysis.binomialDeviance n y p` is `n d(y / n, p)`, the deviance of the
  binomial proportion family (cumulant function `log (1 + e^θ)`, dispersion `1 / n`,
  `ExpDispersion.cumulant_binomialBase`) with prior weight `n`
  (`binomialDeviance_eq_mul_unitDeviance`), boundary counts `0` and `n` included.
* **Gamma**: `d(y, μ) = 2 (-log (y / μ) + (y - μ) / μ)` for `y > 0`.

## References

* P. McCullagh and J. A. Nelder (1989), *Generalized Linear Models*, 2nd edition.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open Real Set ExpDispersion EffectMeasure

/-! ### Normal -/

/-- **The normal unit deviance** is `(y - μ)²`. -/
theorem unitDeviance_normal (y μ : ℝ) :
    unitDeviance (fun θ : ℝ => θ ^ 2 / 2) univ y μ = (y - μ) ^ 2 := by
  rw [unitDeviance_eq isCumulantFunction_normal (by rw [meanSpace_normal]; trivial),
    canonicalLink_normal, canonicalLink_normal]
  ring

/-! ### Poisson -/

/-- **The Poisson unit deviance** for a positive count: `2 (y log (y / μ) - (y - μ))`. -/
theorem unitDeviance_poisson {y μ : ℝ} (hy : 0 < y) (hμ : 0 < μ) :
    unitDeviance exp univ y μ = 2 * (y * log (y / μ) - (y - μ)) := by
  rw [unitDeviance_eq isCumulantFunction_poisson (by rw [meanSpace_poisson]; exact hy),
    canonicalLink_poisson hy, canonicalLink_poisson hμ, exp_log hy, exp_log hμ,
    log_div hy.ne' hμ.ne']
  ring

/-- **The Poisson conjugate** is `b*(μ) = μ log μ - μ` on `(0, ∞)`. -/
theorem conjugate_poisson {μ : ℝ} (hμ : 0 < μ) : conjugate exp univ μ = μ * log μ - μ := by
  rw [conjugate, canonicalLink_poisson hμ, exp_log hμ]

/-- The Poisson saturated supremum at the count `0`: `sup_θ (-e^θ) = 0`. -/
theorem satTerm_poisson_zero : satTerm exp univ 0 = 0 := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, mem_image_of_mem _ (mem_univ 0)⟩ ?_ ?_
  · rintro _ ⟨θ, -, rfl⟩
    simp only [zero_mul, zero_sub, neg_nonpos]
    exact (exp_pos θ).le
  · intro c hc
    refine ⟨_, mem_image_of_mem _ (mem_univ (log (-c / 2))), ?_⟩
    simp only [zero_mul, zero_sub]
    rw [exp_log (by linarith)]
    linarith

/-- The Poisson saturated supremum at the count `0` is not attained. -/
theorem satTerm_poisson_zero_not_mem : (0 : ℝ) ∉ (fun θ => 0 * θ - exp θ) '' univ := by
  rintro ⟨θ, -, h⟩
  simp only [zero_mul, zero_sub, neg_eq_zero] at h
  exact (exp_pos θ).ne' h

/-- **The Poisson unit deviance at the count `0`** is `2 μ`. -/
theorem unitDeviance_poisson_zero {μ : ℝ} (hμ : 0 < μ) : unitDeviance exp univ 0 μ = 2 * μ := by
  rw [unitDeviance, satTerm_poisson_zero, canonicalLink_poisson hμ, exp_log hμ]
  ring

/-! ### Bernoulli -/

theorem bernoulliCumulant_logit {μ : ℝ} (hμ : μ ∈ Ioo 0 1) :
    bernoulliCumulant (logit μ) = -log (1 - μ) := by
  have h1 : 0 < 1 - μ := sub_pos.2 hμ.2
  rw [bernoulliCumulant, logit_eq_log_div, exp_log (div_pos hμ.1 h1),
    show 1 + μ / (1 - μ) = (1 - μ)⁻¹ by field_simp; ring, log_inv]

/-- **The Bernoulli unit deviance** for a response in `(0, 1)`:
`2 (y log (y / μ) + (1 - y) log ((1 - y) / (1 - μ)))`. -/
theorem unitDeviance_bernoulli {y μ : ℝ} (hy : y ∈ Ioo 0 1) (hμ : μ ∈ Ioo 0 1) :
    unitDeviance bernoulliCumulant univ y μ =
      2 * (y * log (y / μ) + (1 - y) * log ((1 - y) / (1 - μ))) := by
  have hy1 : 0 < 1 - y := sub_pos.2 hy.2
  have hμ1 : 0 < 1 - μ := sub_pos.2 hμ.2
  rw [unitDeviance_eq isCumulantFunction_bernoulli (by rw [meanSpace_bernoulli]; exact hy),
    canonicalLink_bernoulli hy, canonicalLink_bernoulli hμ, bernoulliCumulant_logit hy,
    bernoulliCumulant_logit hμ, logit_eq_log_div, logit_eq_log_div, log_div hy.1.ne' hy1.ne',
    log_div hμ.1.ne' hμ1.ne', log_div hy.1.ne' hμ.1.ne', log_div hy1.ne' hμ1.ne']
  ring

/-- For `c < 0` some `θ` has `c < -log (1 + e^θ)`. -/
theorem exists_lt_neg_log_one_add_exp {c : ℝ} (hc : c < 0) : ∃ θ, c < -log (1 + exp θ) := by
  have he : 1 < exp (-c) := one_lt_exp_iff.2 (by linarith)
  refine ⟨log ((exp (-c) - 1) / 2), ?_⟩
  rw [exp_log (by linarith), lt_neg]
  calc log (1 + (exp (-c) - 1) / 2) < log (exp (-c)) := log_lt_log (by linarith) (by linarith)
    _ = -c := log_exp _

/-- The Bernoulli saturated supremum at the response `0`: `sup_θ (-log (1 + e^θ)) = 0`. -/
theorem satTerm_bernoulli_zero : satTerm bernoulliCumulant univ 0 = 0 := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, mem_image_of_mem _ (mem_univ 0)⟩ ?_ ?_
  · rintro _ ⟨θ, -, rfl⟩
    simp only [zero_mul, zero_sub, neg_nonpos, bernoulliCumulant]
    exact log_nonneg (by linarith [exp_pos θ])
  · intro c hc
    obtain ⟨θ, hθ⟩ := exists_lt_neg_log_one_add_exp hc
    exact ⟨_, mem_image_of_mem _ (mem_univ θ), by simpa [bernoulliCumulant] using hθ⟩

/-- `θ - log (1 + e^θ) = -log (1 + e^{-θ})`. -/
theorem sub_bernoulliCumulant (θ : ℝ) : θ - bernoulliCumulant θ = -log (1 + exp (-θ)) := by
  rw [bernoulliCumulant, show 1 + exp θ = exp θ * (1 + exp (-θ)) by
    rw [mul_add, mul_one, ← exp_add, add_neg_cancel, exp_zero, add_comm],
    log_mul (exp_pos θ).ne' (by positivity), log_exp]
  ring

/-- The Bernoulli saturated supremum at the response `1`: `sup_θ (θ - log (1 + e^θ)) = 0`. -/
theorem satTerm_bernoulli_one : satTerm bernoulliCumulant univ 1 = 0 := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, mem_image_of_mem _ (mem_univ 0)⟩ ?_ ?_
  · rintro _ ⟨θ, -, rfl⟩
    simp only [one_mul, sub_bernoulliCumulant, neg_nonpos]
    exact log_nonneg (by linarith [exp_pos (-θ)])
  · intro c hc
    obtain ⟨θ, hθ⟩ := exists_lt_neg_log_one_add_exp hc
    refine ⟨_, mem_image_of_mem _ (mem_univ (-θ)), ?_⟩
    simp only [one_mul, sub_bernoulliCumulant, neg_neg]
    exact hθ

/-- The Bernoulli saturated supremum at the response `0` is not attained. -/
theorem satTerm_bernoulli_zero_not_mem :
    (0 : ℝ) ∉ (fun θ => 0 * θ - bernoulliCumulant θ) '' univ := by
  rintro ⟨θ, -, h⟩
  simp only [zero_mul, zero_sub, neg_eq_zero, bernoulliCumulant] at h
  have : 1 < 1 + exp θ := by linarith [exp_pos θ]
  exact (log_pos this).ne' h

/-- The Bernoulli saturated supremum at the response `1` is not attained. -/
theorem satTerm_bernoulli_one_not_mem :
    (0 : ℝ) ∉ (fun θ => 1 * θ - bernoulliCumulant θ) '' univ := by
  rintro ⟨θ, -, h⟩
  simp only [one_mul, sub_bernoulliCumulant, neg_eq_zero] at h
  have : 1 < 1 + exp (-θ) := by linarith [exp_pos (-θ)]
  exact (log_pos this).ne' h

/-- **The Bernoulli unit deviance at the response `0`** is `-2 log (1 - μ)`. -/
theorem unitDeviance_bernoulli_zero {μ : ℝ} (hμ : μ ∈ Ioo 0 1) :
    unitDeviance bernoulliCumulant univ 0 μ = -2 * log (1 - μ) := by
  rw [unitDeviance, satTerm_bernoulli_zero, canonicalLink_bernoulli hμ, bernoulliCumulant_logit hμ]
  ring

/-- **The Bernoulli unit deviance at the response `1`** is `-2 log μ`. -/
theorem unitDeviance_bernoulli_one {μ : ℝ} (hμ : μ ∈ Ioo 0 1) :
    unitDeviance bernoulliCumulant univ 1 μ = -2 * log μ := by
  have hμ1 : 0 < 1 - μ := sub_pos.2 hμ.2
  rw [unitDeviance, satTerm_bernoulli_one, canonicalLink_bernoulli hμ, bernoulliCumulant_logit hμ,
    logit_eq_log_div, log_div hμ.1.ne' hμ1.ne']
  ring

/-! ### Binomial -/

/-- **The library's binomial deviance is the deviance of the binomial proportion family**: for
`n > 0` trials, `0 ≤ y ≤ n` successes and `0 < p < 1`,
`binomialDeviance n y p = n d(y / n, p)` with the Bernoulli cumulant function, including the
boundary counts `y = 0` and `y = n`. -/
theorem binomialDeviance_eq_mul_unitDeviance {n y p : ℝ} (hn : 0 < n) (hy0 : 0 ≤ y)
    (hyn : y ≤ n) (hp : p ∈ Ioo 0 1) :
    NetworkMetaAnalysis.binomialDeviance n y p =
      n * unitDeviance bernoulliCumulant univ (y / n) p := by
  have hp1 : 0 < 1 - p := sub_pos.2 hp.2
  rcases hy0.eq_or_lt with rfl | hy0
  · rw [zero_div, unitDeviance_bernoulli_zero hp, NetworkMetaAnalysis.binomialDeviance,
      sub_zero, div_mul_cancel_left₀ hn.ne', log_inv]
    simp
    ring
  rcases hyn.eq_or_lt with rfl | hyn
  · rw [div_self hn.ne', unitDeviance_bernoulli_one hp, NetworkMetaAnalysis.binomialDeviance,
      sub_self, div_mul_cancel_left₀ hn.ne', log_inv]
    simp
    ring
  have hyI : y / n ∈ Ioo 0 1 := ⟨div_pos hy0 hn, (div_lt_one hn).2 hyn⟩
  rw [unitDeviance_bernoulli hyI hp, NetworkMetaAnalysis.binomialDeviance,
    show y / n / p = y / (n * p) by field_simp,
    show (1 - y / n) / (1 - p) = (n - y) / (n * (1 - p)) by field_simp]
  field_simp

/-! ### Gamma -/

/-- **The gamma unit deviance** for a positive response: `2 (-log (y / μ) + (y - μ) / μ)`. -/
theorem unitDeviance_gamma {y μ : ℝ} (hy : 0 < y) (hμ : 0 < μ) :
    unitDeviance gammaCumulant (Iio 0) y μ = 2 * (-log (y / μ) + (y - μ) / μ) := by
  rw [unitDeviance_eq isCumulantFunction_gamma (by rw [meanSpace_gamma]; exact hy),
    canonicalLink_gamma hy, canonicalLink_gamma hμ, gammaCumulant, gammaCumulant, neg_neg,
    neg_neg, log_inv, log_inv, log_div hy.ne' hμ.ne']
  field_simp
  ring

end GLM

end CausalInference
