/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.ExponentialDispersionInstances
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Binomial
public import CausalInference.NetworkMetaRegression.AggregateCountBinomial

/-!
# The Poisson and binomial exponential dispersion families

Two count families built from discrete base measures `∑ₖ wₖ δ_{xₖ}` on `ℝ`, with the cumulant
function, the mean, the variance function and the canonical link, each tied to the Mathlib law
it describes.

* **Poisson.** Base measure `∑ₖ (1 / k!) δₖ`, dispersion `1`. The cumulant function is
  `b(θ) = e^θ` on all of `ℝ`, the member with natural parameter `θ` is Mathlib's Poisson law
  with rate `e^θ` (`law_poissonBase`), the mean is `e^θ`, the mean space is `(0, ∞)`, the
  variance function is `V(μ) = μ` and the canonical link is the logarithm.
* **Binomial proportion.** For `n ≥ 1` trials, base measure `∑ₖ C(n, k) δ_{k / n}`, dispersion
  `1 / n`. The cumulant function is the Bernoulli one, `b(θ) = log (1 + e^θ)`, so the mean is
  `σ(θ)`, the variance function is `μ (1 - μ)` and the canonical link is the logit; the member
  with natural parameter `θ` is the law of `R / n` with `R` binomial with `n` trials and success
  probability `σ(θ)` (`law_binomialBase`), its variance is `σ(θ) (1 - σ(θ)) / n`, and
  `C(n, k)` times its density at `k / n` is the library's `binomialDensity n σ(θ) k`
  (`binomialDensity_sigmoid`).

## Main definitions

* `ExpDispersion.poissonBase`, `ExpDispersion.binomialBase`.

## Main results

* `withDensity_sum_smul_dirac`: tilting a discrete base measure.
* `cumulant_poissonBase`, `isCumulantFunction_poisson`, `meanSpace_poisson`,
  `canonicalLink_poisson`, `varianceFunction_poisson`, `law_poissonBase`.
* `cumulant_binomialBase`, `law_binomialBase`, `integral_law_binomialBase`,
  `variance_law_binomialBase`, `binomialDensity_sigmoid`.

## References

* P. McCullagh and J. A. Nelder (1989), *Generalized Linear Models*, 2nd edition.
-/

@[expose] public section

namespace CausalInference

namespace ExpDispersion

open MeasureTheory ProbabilityTheory Real Set Filter Topology EffectMeasure
open scoped NNReal ENNReal Nat unitInterval

/-! ### Discrete base measures -/

/-- **Tilting a discrete base measure**: the base measure `∑ₖ wₖ δ_{xₖ}` with density `f` is the
image under `x` of the measure on `ℕ` with masses `wₖ f(xₖ)`. -/
theorem withDensity_sum_smul_dirac (w : ℕ → ℝ≥0∞) (x : ℕ → ℝ) (f : ℝ → ℝ≥0∞) :
    (Measure.sum fun k => w k • Measure.dirac (x k)).withDensity f =
      (Measure.sum fun k => (w k * f (x k)) • Measure.dirac k).map x := by
  rw [withDensity_sum, Measure.map_sum (measurable_from_nat (f := x)).aemeasurable]
  congr 1
  funext k
  rw [withDensity_smul_measure, dirac_withDensity, smul_smul,
    Measure.map_smul, Measure.map_dirac' (measurable_from_nat (f := x))]
  exact (measurable_from_nat (f := x)).aemeasurable

/-! ### The Poisson family -/

section Poisson

/-- The **Poisson base measure** `∑ₖ (1 / k!) δₖ` on `ℝ`. -/
noncomputable def poissonBase : Measure ℝ :=
  Measure.sum fun k : ℕ => ENNReal.ofReal (1 / k !) • Measure.dirac (k : ℝ)

theorem summable_poissonBase_exp (t : ℝ) :
    Summable fun k : ℕ => (ENNReal.ofReal (1 / k !)).toReal * ‖exp (t * k)‖ := by
  refine (Real.summable_pow_div_factorial (exp t)).congr fun k => ?_
  rw [ENNReal.toReal_ofReal (by positivity), norm_of_nonneg (exp_pos _).le, mul_comm t,
    exp_nat_mul]
  ring

theorem integrable_poissonBase_exp (t : ℝ) : Integrable (fun y => exp (t * y)) poissonBase :=
  (integrable_sum_dirac_iff (fun _ => ENNReal.ofReal_ne_top)).2 (summable_poissonBase_exp t)

theorem natParamSet_poissonBase : natParamSet poissonBase 1 = univ := by
  have h : integrableExpSet id poissonBase = univ :=
    eq_univ_of_forall fun t => integrable_poissonBase_exp t
  simp [natParamSet, h]

/-- The moment generating function of the Poisson base measure is `exp (e^t)`. -/
theorem mgf_id_poissonBase (t : ℝ) : mgf id poissonBase t = exp (exp t) := by
  rw [mgf, poissonBase, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  have h := NormedSpace.expSeries_div_hasSum_exp (exp t)
  rw [← Real.exp_eq_exp_ℝ] at h
  refine (h.congr_fun fun k => ?_).tsum_eq
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, id, mul_comm t, exp_nat_mul]
  ring

/-- **The Poisson cumulant function** is `b(θ) = e^θ`. -/
theorem cumulant_poissonBase : cumulant poissonBase 1 = exp := by
  funext θ
  rw [cumulant, cgf, div_one, one_mul, mgf_id_poissonBase, log_exp]

/-- **The Poisson cumulant function** satisfies `IsCumulantFunction` on `ℝ`. -/
theorem isCumulantFunction_poisson : IsCumulantFunction univ exp where
  isOpen := isOpen_univ
  convex := convex_univ
  analyticOnNhd _ _ := analyticAt_rexp
  deriv_deriv_pos θ _ := by
    rw [Real.deriv_exp, Real.deriv_exp]
    exact exp_pos θ

/-- The mean of the Poisson member is `e^θ`. -/
theorem integral_law_poissonBase (θ : ℝ) : ∫ y, y ∂law poissonBase 1 θ = exp θ := by
  rw [integral_law_id one_ne_zero (by rw [natParamSet_poissonBase]; trivial),
    cumulant_poissonBase, Real.deriv_exp]

/-- **The Poisson mean space is `(0, ∞)`.** -/
theorem meanSpace_poisson : meanSpace exp univ = Ioi 0 := by
  rw [meanSpace, Real.deriv_exp, image_univ, Real.range_exp]

/-- **The Poisson canonical link is the logarithm.** -/
theorem canonicalLink_poisson {μ : ℝ} (hμ : 0 < μ) : canonicalLink exp univ μ = log μ := by
  have := isCumulantFunction_poisson.canonicalLink_deriv (mem_univ (log μ))
  rwa [Real.deriv_exp, exp_log hμ] at this

/-- **The Poisson variance function is `V(μ) = μ`.** -/
theorem varianceFunction_poisson {μ : ℝ} (hμ : 0 < μ) : varianceFunction exp univ μ = μ := by
  rw [varianceFunction, canonicalLink_poisson hμ, Real.deriv_exp, Real.deriv_exp, exp_log hμ]

/-- **The member of the Poisson family is Mathlib's Poisson law** with rate `e^θ`. -/
theorem law_poissonBase (θ : ℝ) :
    law poissonBase 1 θ = (poissonMeasure (exp θ).toNNReal).map (Nat.cast : ℕ → ℝ) := by
  have hne : poissonBase ≠ 0 := by
    intro h
    have := mgf_id_poissonBase 0
    rw [h, mgf_zero_measure] at this
    simp only [Pi.zero_apply] at this
    exact (exp_pos _).ne this
  have hd : density poissonBase 1 θ = fun y => exp ((y * θ - exp θ) / 1) := by
    funext y
    rw [density, cumulant_poissonBase]
  rw [law_eq_withDensity hne one_ne_zero (by rw [natParamSet_poissonBase]; trivial), hd,
    poissonBase, withDensity_sum_smul_dirac]
  congr 1
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.sum_smul_dirac_singleton, poissonMeasure_singleton,
    ← ENNReal.ofReal_mul (by positivity)]
  beta_reduce
  rw [Real.coe_toNNReal _ (exp_pos θ).le, div_one, exp_sub, exp_nat_mul, exp_neg]
  congr 1
  ring

end Poisson

/-! ### The binomial proportion family -/

section Binomial

variable {n : ℕ}

/-- The **binomial base measure** `∑ₖ C(n, k) δ_{k / n}` of the proportion of successes in `n`
trials. -/
noncomputable def binomialBase (n : ℕ) : Measure ℝ :=
  Measure.sum fun k : ℕ => (n.choose k : ℝ≥0∞) • Measure.dirac ((k : ℝ) / n)

theorem sum_choose_mul_eq_tsum (n : ℕ) (g : ℕ → ℝ) :
    ∑' k : ℕ, (n.choose k : ℝ≥0∞).toReal • g k = ∑ k ∈ Finset.range (n + 1), n.choose k * g k := by
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · simp
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hk)]

theorem integrable_binomialBase (n : ℕ) (f : ℝ → ℝ) : Integrable f (binomialBase n) := by
  refine (integrable_sum_dirac_iff (fun _ => ENNReal.natCast_ne_top _)).2 ?_
  refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hk)]

theorem integral_binomialBase (n : ℕ) (f : ℝ → ℝ) :
    ∫ y, f y ∂binomialBase n = ∑ k ∈ Finset.range (n + 1), n.choose k * f (k / n) := by
  rw [binomialBase, integral_sum_dirac (fun _ => ENNReal.natCast_ne_top _),
    sum_choose_mul_eq_tsum n (fun k => f (k / n))]

theorem natParamSet_binomialBase (n : ℕ) : natParamSet (binomialBase n) (1 / n) = univ := by
  have h : integrableExpSet id (binomialBase n) = univ :=
    eq_univ_of_forall fun t => integrable_binomialBase n _
  simp [natParamSet, h]

/-- The moment generating function of the binomial base measure at `n θ` is `(1 + e^θ)^n`. -/
theorem mgf_id_binomialBase (hn : n ≠ 0) (θ : ℝ) :
    mgf id (binomialBase n) (θ / (1 / n)) = (1 + exp θ) ^ n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [mgf, integral_binomialBase, add_comm 1 (exp θ), add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, id, ← exp_nat_mul]
  rw [show θ / (1 / (n : ℝ)) * (k / n) = k * θ by field_simp]
  ring

/-- **The binomial proportion family has the Bernoulli cumulant function**
`b(θ) = log (1 + e^θ)`, with dispersion `1 / n`. -/
theorem cumulant_binomialBase (hn : n ≠ 0) :
    cumulant (binomialBase n) (1 / n) = bernoulliCumulant := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  funext θ
  rw [cumulant, cgf, mgf_id_binomialBase hn, log_pow, bernoulliCumulant]
  field_simp

/-- The mean of the binomial proportion is `σ(θ)`. -/
theorem integral_law_binomialBase (hn : n ≠ 0) (θ : ℝ) :
    ∫ y, y ∂law (binomialBase n) (1 / n) θ = sigmoid θ := by
  have hn' : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.2 hn)
  rw [integral_law_id hn' (by rw [natParamSet_binomialBase]; trivial), cumulant_binomialBase hn,
    deriv_bernoulliCumulant]

/-- The variance of the binomial proportion is `σ(θ) (1 - σ(θ)) / n`. -/
theorem variance_law_binomialBase (hn : n ≠ 0) (θ : ℝ) :
    variance id (law (binomialBase n) (1 / n) θ) = sigmoid θ * (1 - sigmoid θ) / n := by
  have hn' : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.2 hn)
  rw [variance_law hn' (by rw [natParamSet_binomialBase]; trivial), cumulant_binomialBase hn,
    deriv_deriv_bernoulliCumulant]
  ring

/-- **The binomial proportion density at `k / n` is the binomial mass**: for `k ≤ n`,
`C(n, k) f(k / n; θ) = C(n, k) σ(θ)^k (1 - σ(θ))^(n - k)`. -/
theorem choose_mul_density_binomialBase (hn : n ≠ 0) {k : ℕ} (hk : k ≤ n) (θ : ℝ) :
    n.choose k * density (binomialBase n) (1 / n) θ (k / n) =
      n.choose k * sigmoid θ ^ k * (1 - sigmoid θ) ^ (n - k) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hs : (0 : ℝ) < 1 + exp θ := one_add_exp_pos θ
  have e1 : sigmoid θ = exp θ / (1 + exp θ) := (exp_div_one_add_exp θ).symm
  have e2 : 1 - sigmoid θ = 1 / (1 + exp θ) := by
    rw [e1]; field_simp; ring
  rw [density, cumulant_binomialBase hn, e2, e1, bernoulliCumulant, mul_assoc]
  congr 1
  have hexp : exp (((k : ℝ) / n * θ - log (1 + exp θ)) / (1 / n)) =
      exp θ ^ k / (1 + exp θ) ^ n := by
    rw [show ((k : ℝ) / n * θ - log (1 + exp θ)) / (1 / n) =
        k * θ - n * log (1 + exp θ) by field_simp, exp_sub, exp_nat_mul, exp_nat_mul,
      exp_log hs]
  rw [hexp, div_pow, one_div_pow, ← pow_sub_mul_pow (1 + exp θ) hk]
  field_simp

/-- **The library's binomial summary density is the binomial proportion family**: for `k ≤ n`,
`NetworkMetaRegression.binomialDensity n σ(θ) k = C(n, k) f(k / n; θ)`. -/
theorem binomialDensity_sigmoid (hn : n ≠ 0) {k : ℕ} (hk : k ≤ n) (θ : ℝ) :
    NetworkMetaRegression.binomialDensity n (sigmoid θ) k =
      n.choose k * density (binomialBase n) (1 / n) θ (k / n) := by
  rw [choose_mul_density_binomialBase hn hk, NetworkMetaRegression.binomialDensity,
    Nat.floor_natCast]

/-- **The member of the binomial proportion family is the law of `R / n`** with `R` binomial with
`n` trials and success probability `σ(θ)` (Mathlib's `unitInterval.sigmoid θ`). -/
theorem law_binomialBase (hn : n ≠ 0) (θ : ℝ) :
    law (binomialBase n) (1 / n) θ =
      (binomial n (unitInterval.sigmoid θ)).map fun k : ℕ => (k : ℝ) / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hne : binomialBase n ≠ 0 := by
    intro h
    have := mgf_id_binomialBase hn 0
    rw [h, mgf_zero_measure] at this
    have hp : (0 : ℝ) < (1 + exp 0) ^ n := by positivity
    simp only [Pi.zero_apply] at this
    linarith
  rw [law_eq_withDensity hne (one_div_ne_zero hn') (by rw [natParamSet_binomialBase]; trivial),
    binomialBase, withDensity_sum_smul_dirac]
  congr 1
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.sum_smul_dirac_singleton, binomial_singleton]
  rcases le_or_gt k n with hk | hk
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact congrArg ENNReal.ofReal (choose_mul_density_binomialBase hn hk θ)
  · simp [Nat.choose_eq_zero_of_lt hk]

end Binomial

end ExpDispersion

end CausalInference
