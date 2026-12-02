/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.LawOfLargeNumbers
public import CausalInference.Estimation.MeanSquaredError
public import CausalInference.Estimation.Consistency

/-!
# Performance measures of a simulation study and their Monte Carlo error

A simulation study repeats a data generating mechanism `n` times (`n = n_sim` replications). The
`i`th replication produces a record `T i : 𝒪` (an estimate, its model based standard error, the
endpoints of an interval, a test decision), and the records `T 0, T 1, ...` form an i.i.d. sample
(`IsIIDSample`) under the probability measure of the random number generator. A performance
measure of a method is a functional of the law of one record, and its Monte Carlo estimate is the
corresponding functional of the `n` records. The estimate of the method is `est : 𝒪 → ℝ` and the
true value of the estimand is `θ`.

## Main definitions

* `biasEstimate est θ T n`: `θ̄ - θ`, with `θ̄` the mean of the `n` estimates.
* `empiricalVariance est T n` and `empiricalSE est T n`: `(n - 1)⁻¹ ∑ (θ̂ᵢ - θ̄)²` and its square
  root.
* `mseEstimate est θ T n`: `n⁻¹ ∑ (θ̂ᵢ - θ)²`.
* `coverSet lo up θ`: the records whose interval `[lo, up]` contains `θ`; `coverageEstimate` and
  `biasElimCoverageEstimate` (the interval is asked to contain `θ̄`).
* `rejectionRate R T n`: the proportion of replications in a set `R` of records (rejections of a
  test: the power, or the type I error rate under the null).
* `modelSEEstimate se T n`: `√(n⁻¹ ∑ seᵢ²)`, the root mean of the model based variances;
  `relErrorModelSE`: `ModSE / EmpSE - 1`.
* `relPrecision estA estB T n`: `EmpSE_A² / EmpSE_B² - 1`, the relative increase in precision of
  `B` over `A`, for two methods applied to the same simulated data sets.

## Main results

* `mseEstimate_eq_biasEstimate_sq_add`: the exact identity
  `MSE^ = Bias^² + ((n - 1)/n) EmpSE²` for `n ≥ 2`, and `n MSE^ = n Bias^² + ∑ (θ̂ᵢ - θ̄)²` for
  every `n`; `integral_sub_sq` (tracked) is the population identity
  `E(θ̂ - θ)² = Var θ̂ + (E θ̂ - θ)²`.
* `integral_sampleMean`, `variance_sampleMean`: the exact mean and variance `σ²/n` of the mean of
  `n` i.i.d. records. Hence `biasEstimate` is unbiased with variance `Var θ̂ / n`
  (`integral_biasEstimate`, `variance_biasEstimate`), `coverageEstimate` and `rejectionRate` with
  variance `p(1 - p)/n` (`variance_rate`), `mseEstimate` with variance `Var((θ̂ - θ)²)/n`, and the
  mean of the model based variances with variance `Var(se²)/n`.
* `integral_empiricalVariance`: `E EmpSE² = Var θ̂` for `n ≥ 2`.
* `isLeast_replications`, `isLeast_replications_rate`, `replications_rate_worst`: the least number
  of replications with Monte Carlo standard error at most a target is `⌈σ²/se²⌉`, and for a
  proportion at most `⌈1/(4 se²)⌉` whatever the true proportion.
* `variance_sampleMean_sub`, `variance_sampleMean_sub_of_indepFun`,
  `variance_paired_le_independent_iff`: comparing two methods on the same simulated data sets,
  the variance of the difference of two mean based measures is `(σ_A² + σ_B² - 2 c)/n`, and the
  paired design is at most as variable as the design with independent data sets exactly when the
  covariance `c` of the two methods' terms is nonnegative.

## References

* T. P. Morris, I. R. White and M. J. Crowther (2019), *Using simulation studies to evaluate
  statistical methods*, Statistics in Medicine 38, 2074 to 2102 (performance measures and their
  Monte Carlo standard errors, Table 6).
* A. Burton, D. G. Altman, P. Royston and R. L. Holder (2006), *The design of simulation studies
  in medical statistics*, Statistics in Medicine 25.
* E. Koehler, E. Brown and S. J.-P. A. Haneuse (2009), *On the assessment of Monte Carlo error in
  simulation-based statistical analyses*, The American Statistician 63.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal

namespace CausalInference

namespace SimulationPerformance

variable {Ω 𝒪 : Type*}

/-! ### Definitions -/

/-- The Monte Carlo estimate of the bias, `θ̄ - θ`, with `θ̄` the mean of the estimates of the
first `n` replications. -/
noncomputable def biasEstimate (est : 𝒪 → ℝ) (θ : ℝ) (T : ℕ → Ω → 𝒪) (n : ℕ) (ω : Ω) : ℝ :=
  sampleMean est T n ω - θ

/-- The empirical variance `(n - 1)⁻¹ ∑_{i < n} (θ̂ᵢ - θ̄)²` of the estimates of the first `n`
replications. -/
noncomputable def empiricalVariance (est : 𝒪 → ℝ) (T : ℕ → Ω → 𝒪) (n : ℕ) (ω : Ω) : ℝ :=
  ((n : ℝ) - 1)⁻¹ * ∑ i ∈ range n, (est (T i ω) - sampleMean est T n ω) ^ 2

/-- The empirical standard error, the square root of the empirical variance. -/
noncomputable def empiricalSE (est : 𝒪 → ℝ) (T : ℕ → Ω → 𝒪) (n : ℕ) (ω : Ω) : ℝ :=
  √(empiricalVariance est T n ω)

/-- The Monte Carlo estimate `n⁻¹ ∑_{i < n} (θ̂ᵢ - θ)²` of the mean squared error. -/
noncomputable def mseEstimate (est : 𝒪 → ℝ) (θ : ℝ) (T : ℕ → Ω → 𝒪) (n : ℕ) (ω : Ω) : ℝ :=
  sampleMean (fun x ↦ (est x - θ) ^ 2) T n ω

/-- The records whose interval `[lo, up]` contains the value `θ`. -/
def coverSet (lo up : 𝒪 → ℝ) (θ : ℝ) : Set 𝒪 := {x | lo x ≤ θ ∧ θ ≤ up x}

/-- The proportion of the first `n` replications whose record lies in the set `A`. -/
noncomputable def rejectionRate (A : Set 𝒪) (T : ℕ → Ω → 𝒪) (n : ℕ) (ω : Ω) : ℝ :=
  sampleMean (A.indicator 1) T n ω

/-- The Monte Carlo estimate of coverage: the proportion of the first `n` intervals that contain
the true value `θ`. -/
noncomputable def coverageEstimate (lo up : 𝒪 → ℝ) (θ : ℝ) (T : ℕ → Ω → 𝒪) (n : ℕ) (ω : Ω) : ℝ :=
  rejectionRate (coverSet lo up θ) T n ω

/-- The Monte Carlo estimate of bias eliminated coverage: the proportion of the first `n`
intervals that contain the mean `θ̄` of the first `n` estimates. -/
noncomputable def biasElimCoverageEstimate (lo up est : 𝒪 → ℝ) (T : ℕ → Ω → 𝒪) (n : ℕ)
    (ω : Ω) : ℝ :=
  rejectionRate (coverSet lo up (sampleMean est T n ω)) T n ω

/-- The average model based standard error `√(n⁻¹ ∑_{i < n} seᵢ²)`, the root of the mean of the
model based variances (Morris, White and Crowther 2019, Table 6). -/
noncomputable def modelSEEstimate (se : 𝒪 → ℝ) (T : ℕ → Ω → 𝒪) (n : ℕ) (ω : Ω) : ℝ :=
  √(sampleMean (fun x ↦ se x ^ 2) T n ω)

/-- The relative error of the average model based standard error, `ModSE / EmpSE - 1`. -/
noncomputable def relErrorModelSE (est se : 𝒪 → ℝ) (T : ℕ → Ω → 𝒪) (n : ℕ) (ω : Ω) : ℝ :=
  modelSEEstimate se T n ω / empiricalSE est T n ω - 1

/-- The relative increase in precision of method `B` over method `A`, `EmpSE_A² / EmpSE_B² - 1`,
for two methods applied to the same simulated data sets (the record carries both estimates). -/
noncomputable def relPrecision (estA estB : 𝒪 → ℝ) (T : ℕ → Ω → 𝒪) (n : ℕ) (ω : Ω) : ℝ :=
  empiricalVariance estA T n ω / empiricalVariance estB T n ω - 1

/-! ### Exact finite sample identities -/

/-- A sum over `n` records is `n` times their mean. -/
lemma sum_eq_mul_sampleMean (f : 𝒪 → ℝ) (T : ℕ → Ω → 𝒪) (n : ℕ) (ω : Ω) :
    ∑ i ∈ range n, f (T i ω) = n * sampleMean f T n ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sampleMean]
  · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [sampleMean]
    field_simp

/-- The sum of squared deviations about the mean:
`∑ (θ̂ᵢ - θ̄)² = n (n⁻¹ ∑ (θ̂ᵢ - θ)²) - n (θ̄ - θ)²` for every reference value `θ`. -/
lemma sum_sq_sub_sampleMean (est : 𝒪 → ℝ) (θ : ℝ) (T : ℕ → Ω → 𝒪) (n : ℕ) (ω : Ω) :
    ∑ i ∈ range n, (est (T i ω) - sampleMean est T n ω) ^ 2 =
      n * mseEstimate est θ T n ω - n * biasEstimate est θ T n ω ^ 2 := by
  set m := sampleMean est T n ω with hm
  have hs := sum_eq_mul_sampleMean est T n ω
  have hq := sum_eq_mul_sampleMean (fun x ↦ (est x - θ) ^ 2) T n ω
  rw [← hm] at hs
  have e : ∀ i ∈ range n, (est (T i ω) - m) ^ 2 =
      (est (T i ω) - θ) ^ 2 - 2 * (m - θ) * est (T i ω) + (m ^ 2 - θ ^ 2) := by
    intro i _; ring
  rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul, hq, hs, mseEstimate, biasEstimate]
  ring

/-- **The mean squared error identity, sum form.** For every number `n` of replications,
`n MSE^ = n Bias^² + ∑ (θ̂ᵢ - θ̄)²`. -/
theorem mul_mseEstimate_eq (est : 𝒪 → ℝ) (θ : ℝ) (T : ℕ → Ω → 𝒪) (n : ℕ) (ω : Ω) :
    n * mseEstimate est θ T n ω =
      n * biasEstimate est θ T n ω ^ 2 +
        ∑ i ∈ range n, (est (T i ω) - sampleMean est T n ω) ^ 2 := by
  rw [sum_sq_sub_sampleMean est θ]
  ring

/-- **The mean squared error identity.** For `n ≥ 2` replications,
`MSE^ = Bias^² + ((n - 1)/n) EmpSE²` exactly, for every outcome of the simulation. -/
theorem mseEstimate_eq_biasEstimate_sq_add (est : 𝒪 → ℝ) (θ : ℝ) (T : ℕ → Ω → 𝒪) {n : ℕ}
    (hn : 2 ≤ n) (ω : Ω) :
    mseEstimate est θ T n ω =
      biasEstimate est θ T n ω ^ 2 + ((n : ℝ) - 1) / n * empiricalSE est T n ω ^ 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have hnn : 0 ≤ empiricalVariance est T n ω :=
    mul_nonneg (inv_nonneg.2 (by linarith)) (sum_nonneg fun i _ ↦ sq_nonneg _)
  rw [empiricalSE, Real.sq_sqrt hnn, empiricalVariance, sum_sq_sub_sampleMean est θ]
  field_simp
  ring

/-- The empirical variance is nonnegative for `n ≥ 1`. -/
lemma empiricalVariance_nonneg (est : 𝒪 → ℝ) (T : ℕ → Ω → 𝒪) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    0 ≤ empiricalVariance est T n ω := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_nonneg (inv_nonneg.2 (by linarith)) (sum_nonneg fun i _ ↦ sq_nonneg _)

/-- The empirical variance is the plug in variance `sampleVariance` rescaled by `n / (n - 1)`. -/
theorem empiricalVariance_eq (est : 𝒪 → ℝ) (T : ℕ → Ω → 𝒪) (n : ℕ) (ω : Ω) :
    empiricalVariance est T n ω = n / ((n : ℝ) - 1) *
      (sampleMean (fun x ↦ est x ^ 2) T n ω - sampleMean est T n ω ^ 2) := by
  have h := sum_sq_sub_sampleMean est 0 T n ω
  simp only [mseEstimate, biasEstimate, sub_zero] at h
  rw [empiricalVariance, h, div_eq_mul_inv]
  ring

/-- The empirical standard error is the plug in standard deviation `sampleSD` rescaled by
`√(n / (n - 1))`, for `n ≥ 2`. -/
theorem empiricalSE_eq_sampleSD (est : 𝒪 → ℝ) (T : ℕ → Ω → 𝒪) {n : ℕ} (hn : 2 ≤ n) (ω : Ω) :
    empiricalSE est T n ω = √(n / ((n : ℝ) - 1)) * sampleSD est T n ω := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [empiricalSE, empiricalVariance_eq, sampleSD, Real.sqrt_mul (div_nonneg (by linarith)
    (by linarith))]

/-! ### Exact moments of mean based measures -/

section Moments

variable {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒪] {P : Measure Ω} {T : ℕ → Ω → 𝒪}

/-- Each replication inherits square integrability of a measurable functional from the first. -/
lemma memLp_replicate (hT : IsIIDSample T P) {f : 𝒪 → ℝ} (hf : Measurable f)
    {p : ℝ≥0∞} (h : MemLp (fun ω ↦ f (T 0 ω)) p P) (i : ℕ) : MemLp (fun ω ↦ f (T i ω)) p P :=
  ((hT.ident i).comp hf).symm.memLp_snd h

/-- The mean of `n ≥ 1` measurable functionals of the replications is measurable in `ω`. -/
lemma aemeasurable_sampleMean (hT : IsIIDSample T P) {f : 𝒪 → ℝ} (hf : Measurable f) (n : ℕ) :
    AEMeasurable (sampleMean f T n) P :=
  (Finset.aemeasurable_fun_sum _ fun i _ ↦ hf.comp_aemeasurable (hT.aemeasurable i)).const_mul _

/-- The mean of square integrable functionals of the replications is square integrable. -/
lemma memLp_sampleMean (hT : IsIIDSample T P) {f : 𝒪 → ℝ} (hf : Measurable f) {p : ℝ≥0∞}
    (h : MemLp (fun ω ↦ f (T 0 ω)) p P) (n : ℕ) : MemLp (sampleMean f T n) p P :=
  (memLp_finsetSum (range n) fun i _ ↦ memLp_replicate hT hf h i).const_mul _

/-- **The mean of the Monte Carlo average.** For `n ≥ 1` i.i.d. replications and an integrable
functional `f`, `E[n⁻¹ ∑ f(Tᵢ)] = E f(T₀)`. -/
theorem integral_sampleMean [IsProbabilityMeasure P] (hT : IsIIDSample T P) {f : 𝒪 → ℝ}
    (hf : Measurable f) (hi : Integrable (fun ω ↦ f (T 0 ω)) P) {n : ℕ} (hn : n ≠ 0) :
    P[sampleMean f T n] = P[fun ω ↦ f (T 0 ω)] := by
  have hint : ∀ i, Integrable (fun ω ↦ f (T i ω)) P := fun i ↦
    ((hT.ident i).comp hf).integrable_iff.2 hi
  have heq : ∀ i, P[fun ω ↦ f (T i ω)] = P[fun ω ↦ f (T 0 ω)] := fun i ↦
    ((hT.ident i).comp hf).integral_eq
  simp only [sampleMean]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
  simp only [heq, sum_const, card_range, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-- **The variance of the Monte Carlo average.** For `n ≥ 1` i.i.d. replications and a square
integrable functional `f`, `Var[n⁻¹ ∑ f(Tᵢ)] = Var f(T₀) / n`. -/
theorem variance_sampleMean [IsProbabilityMeasure P] (hT : IsIIDSample T P) {f : 𝒪 → ℝ}
    (hf : Measurable f) (h2 : MemLp (fun ω ↦ f (T 0 ω)) 2 P) {n : ℕ} (hn : n ≠ 0) :
    Var[sampleMean f T n; P] = Var[fun ω ↦ f (T 0 ω); P] / n := by
  have hfun : sampleMean f T n = fun ω ↦ (n : ℝ)⁻¹ * (∑ i ∈ range n, fun ω ↦ f (T i ω)) ω := by
    funext ω
    simp [sampleMean, Finset.sum_apply]
  have hpair : Set.Pairwise (↑(range n)) fun i j ↦
      IndepFun (fun ω ↦ f (T i ω)) (fun ω ↦ f (T j ω)) P :=
    fun i _ j _ hij ↦ hT.pairwise_indepFun hf hij
  rw [hfun, variance_const_mul, IndepFun.variance_sum (fun i _ ↦ memLp_replicate hT hf h2 i) hpair]
  have heq : ∀ i, Var[fun ω ↦ f (T i ω); P] = Var[fun ω ↦ f (T 0 ω); P] := fun i ↦
    ((hT.ident i).comp hf).variance_eq
  simp only [heq, sum_const, card_range, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-- **The bias estimate is unbiased.** For `n ≥ 1` replications with integrable estimates,
`E Bias^ = E θ̂ - θ`. -/
theorem integral_biasEstimate [IsProbabilityMeasure P] (hT : IsIIDSample T P) {est : 𝒪 → ℝ}
    (hest : Measurable est) (hi : Integrable (fun ω ↦ est (T 0 ω)) P) (θ : ℝ) {n : ℕ}
    (hn : n ≠ 0) : P[biasEstimate est θ T n] = P[fun ω ↦ est (T 0 ω)] - θ := by
  have hm := (memLp_one_iff_integrable.2 hi)
  have hint : Integrable (sampleMean est T n) P :=
    memLp_one_iff_integrable.1 (memLp_sampleMean hT hest hm n)
  simp only [biasEstimate]
  rw [integral_sub hint (integrable_const θ), integral_sampleMean hT hest hi hn]
  simp

/-- **The Monte Carlo variance of the bias estimate is `Var θ̂ / n`**, exactly, for `n ≥ 1`
replications with square integrable estimates. -/
theorem variance_biasEstimate [IsProbabilityMeasure P] (hT : IsIIDSample T P) {est : 𝒪 → ℝ}
    (hest : Measurable est) (h2 : MemLp (fun ω ↦ est (T 0 ω)) 2 P) (θ : ℝ) {n : ℕ}
    (hn : n ≠ 0) : Var[biasEstimate est θ T n; P] = Var[fun ω ↦ est (T 0 ω); P] / n := by
  have : biasEstimate est θ T n = fun ω ↦ sampleMean est T n ω - θ := rfl
  rw [this, variance_sub_const (aemeasurable_sampleMean hT hest n).aestronglyMeasurable,
    variance_sampleMean hT hest h2 hn]

/-- The mean of the indicator of a measurable set of records is its probability. -/
lemma integral_indicator_comp [IsProbabilityMeasure P] (hT : IsIIDSample T P) {A : Set 𝒪}
    (hA : MeasurableSet A) : P[fun ω ↦ A.indicator (1 : 𝒪 → ℝ) (T 0 ω)] = (P.map (T 0)).real A := by
  rw [← integral_map (hT.aemeasurable 0) (measurable_one.indicator hA).aestronglyMeasurable,
    integral_indicator_one hA]

/-- The indicator of a measurable set of records is bounded, hence square integrable. -/
lemma memLp_indicator_comp [IsProbabilityMeasure P] (hT : IsIIDSample T P) {A : Set 𝒪}
    (hA : MeasurableSet A) (p : ℝ≥0∞) : MemLp (fun ω ↦ A.indicator (1 : 𝒪 → ℝ) (T 0 ω)) p P := by
  refine MemLp.of_bound ((measurable_one.indicator hA).comp_aemeasurable
    (hT.aemeasurable 0)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  by_cases h : T 0 ω ∈ A <;> simp [h]

/-- The variance of the indicator of a measurable set of records of probability `p` is
`p (1 - p)`. -/
lemma variance_indicator_comp [IsProbabilityMeasure P] (hT : IsIIDSample T P) {A : Set 𝒪}
    (hA : MeasurableSet A) :
    Var[fun ω ↦ A.indicator (1 : 𝒪 → ℝ) (T 0 ω); P] =
      (P.map (T 0)).real A * (1 - (P.map (T 0)).real A) := by
  have hsq : (fun ω ↦ A.indicator (1 : 𝒪 → ℝ) (T 0 ω)) ^ 2 =
      fun ω ↦ A.indicator (1 : 𝒪 → ℝ) (T 0 ω) := by
    funext ω
    by_cases h : T 0 ω ∈ A <;> simp [h]
  rw [variance_eq_sub (memLp_indicator_comp hT hA 2), hsq, integral_indicator_comp hT hA]
  ring

/-- **The rate estimate (coverage, power, type I error) is unbiased.** For a measurable set `A`
of records and `n ≥ 1` replications, the mean of the proportion of replications in `A` is
`p = P(T₀ ∈ A)`. -/
theorem integral_rejectionRate [IsProbabilityMeasure P] (hT : IsIIDSample T P) {A : Set 𝒪}
    (hA : MeasurableSet A) {n : ℕ} (hn : n ≠ 0) :
    P[rejectionRate A T n] = (P.map (T 0)).real A := by
  unfold rejectionRate
  rw [integral_sampleMean hT (measurable_one.indicator hA)
    ((memLp_indicator_comp hT hA 1).integrable le_rfl) hn, integral_indicator_comp hT hA]

/-- **The Monte Carlo variance of a rate estimate is `p (1 - p) / n`**, exactly, for a
measurable set `A` of records of probability `p` and `n ≥ 1` replications. -/
theorem variance_rejectionRate [IsProbabilityMeasure P] (hT : IsIIDSample T P) {A : Set 𝒪}
    (hA : MeasurableSet A) {n : ℕ} (hn : n ≠ 0) :
    Var[rejectionRate A T n; P] =
      (P.map (T 0)).real A * (1 - (P.map (T 0)).real A) / n := by
  unfold rejectionRate
  rw [variance_sampleMean hT (measurable_one.indicator hA)
    (memLp_indicator_comp hT hA 2) hn, variance_indicator_comp hT hA]

/-- The set of records whose interval contains `θ` is measurable when the endpoints are. -/
lemma measurableSet_coverSet {lo up : 𝒪 → ℝ} (hlo : Measurable lo) (hup : Measurable up)
    (θ : ℝ) : MeasurableSet (coverSet lo up θ) :=
  (measurableSet_le hlo measurable_const).inter (measurableSet_le measurable_const hup)

/-- **Coverage: unbiasedness and the binomial Monte Carlo variance.** For measurable endpoints and
`n ≥ 1` replications, the coverage estimate has mean the true coverage
`p = P(lo(T₀) ≤ θ ≤ up(T₀))` and variance `p (1 - p) / n`. -/
theorem coverageEstimate_moments [IsProbabilityMeasure P] (hT : IsIIDSample T P)
    {lo up : 𝒪 → ℝ} (hlo : Measurable lo) (hup : Measurable up) (θ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    P[coverageEstimate lo up θ T n] = (P.map (T 0)).real (coverSet lo up θ) ∧
      Var[coverageEstimate lo up θ T n; P] = (P.map (T 0)).real (coverSet lo up θ) *
        (1 - (P.map (T 0)).real (coverSet lo up θ)) / n :=
  ⟨integral_rejectionRate hT (measurableSet_coverSet hlo hup θ) hn,
    variance_rejectionRate hT (measurableSet_coverSet hlo hup θ) hn⟩

/-- A fourth moment gives a square integrable square. -/
lemma memLp_sq_of_memLp_four {X : Ω → ℝ} (h4 : MemLp X 4 P) : MemLp (fun ω ↦ X ω ^ 2) 2 P := by
  have h4' : MemLp X ((4 : ℕ) : ℝ≥0∞) P := by exact_mod_cast h4
  refine (memLp_two_iff_integrable_sq (h4.aestronglyMeasurable.pow 2)).2 ?_
  convert h4'.integrable_norm_pow (by norm_num) using 2 with ω
  rw [Pi.pow_apply, Real.norm_eq_abs, ← pow_mul]
  exact (Even.pow_abs ⟨2, rfl⟩ _).symm

/-- **The mean squared error estimate: unbiasedness and its exact Monte Carlo variance.** For
`n ≥ 1` replications with estimates having a finite fourth moment, the MSE estimate has mean
`E(θ̂ - θ)² = Var θ̂ + (E θ̂ - θ)²` and variance `Var((θ̂ - θ)²) / n`. -/
theorem mseEstimate_moments [IsProbabilityMeasure P] (hT : IsIIDSample T P) {est : 𝒪 → ℝ}
    (hest : Measurable est) (h4 : MemLp (fun ω ↦ est (T 0 ω)) 4 P) (θ : ℝ) {n : ℕ}
    (hn : n ≠ 0) :
    P[mseEstimate est θ T n] =
        Var[fun ω ↦ est (T 0 ω); P] + (P[fun ω ↦ est (T 0 ω)] - θ) ^ 2 ∧
      Var[mseEstimate est θ T n; P] = Var[fun ω ↦ (est (T 0 ω) - θ) ^ 2; P] / n := by
  have h2 : MemLp (fun ω ↦ est (T 0 ω)) 2 P := h4.mono_exponent (by norm_num)
  have hq : Measurable fun x ↦ (est x - θ) ^ 2 := (hest.sub_const θ).pow_const 2
  have hq2 : MemLp (fun ω ↦ (est (T 0 ω) - θ) ^ 2) 2 P :=
    memLp_sq_of_memLp_four (h4.sub (memLp_const θ))
  refine ⟨?_, variance_sampleMean hT hq hq2 hn⟩
  unfold mseEstimate
  rw [integral_sampleMean hT hq (hq2.integrable one_le_two) hn]
  exact integral_sub_sq h2 θ

/-- **The empirical variance is unbiased.** For `n ≥ 2` replications with square integrable
estimates, `E EmpSE² = Var θ̂`. -/
theorem integral_empiricalVariance [IsProbabilityMeasure P] (hT : IsIIDSample T P)
    {est : 𝒪 → ℝ} (hest : Measurable est) (h2 : MemLp (fun ω ↦ est (T 0 ω)) 2 P) {n : ℕ}
    (hn : 2 ≤ n) : P[empiricalVariance est T n] = Var[fun ω ↦ est (T 0 ω); P] := by
  have hn0 : n ≠ 0 := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : Measurable fun x ↦ est x ^ 2 := hest.pow_const 2
  have hsqi : Integrable (fun ω ↦ est (T 0 ω) ^ 2) P := h2.integrable_sq
  have hmL := memLp_sampleMean hT hest h2 n
  have hA := integral_sampleMean hT hsq hsqi hn0
  have hB : P[fun ω ↦ sampleMean est T n ω ^ 2] =
      Var[fun ω ↦ est (T 0 ω); P] / n + P[fun ω ↦ est (T 0 ω)] ^ 2 := by
    have h := variance_eq_sub hmL
    rw [variance_sampleMean hT hest h2 hn0,
      integral_sampleMean hT hest (h2.integrable one_le_two) hn0] at h
    simp only [Pi.pow_apply] at h
    linarith
  have hV := variance_eq_sub h2
  simp only [Pi.pow_apply] at hV
  simp_rw [empiricalVariance_eq]
  rw [integral_const_mul, integral_sub (memLp_one_iff_integrable.1
    (memLp_sampleMean hT hsq (memLp_one_iff_integrable.2 hsqi) n)) hmL.integrable_sq, hA, hB, hV]
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (n : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- **The mean model based variance: unbiasedness and its exact Monte Carlo variance.** For
`n ≥ 1` replications with model based standard errors having a finite fourth moment, the square
of the average model based standard error has mean `E se²` and variance `Var(se²) / n`. -/
theorem modelSEEstimate_sq_moments [IsProbabilityMeasure P] (hT : IsIIDSample T P)
    {se : 𝒪 → ℝ} (hse : Measurable se) (h4 : MemLp (fun ω ↦ se (T 0 ω)) 4 P) {n : ℕ}
    (hn : n ≠ 0) :
    P[fun ω ↦ modelSEEstimate se T n ω ^ 2] = P[fun ω ↦ se (T 0 ω) ^ 2] ∧
      Var[fun ω ↦ modelSEEstimate se T n ω ^ 2; P] = Var[fun ω ↦ se (T 0 ω) ^ 2; P] / n := by
  have hsq : ∀ ω, modelSEEstimate se T n ω ^ 2 = sampleMean (fun x ↦ se x ^ 2) T n ω := by
    intro ω
    refine Real.sq_sqrt (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
      (sum_nonneg fun i _ ↦ sq_nonneg _))
  have hm : Measurable fun x ↦ se x ^ 2 := hse.pow_const 2
  have h22 := memLp_sq_of_memLp_four h4
  simp only [hsq]
  exact ⟨integral_sampleMean hT hm (h22.integrable one_le_two) hn,
    variance_sampleMean hT hm h22 hn⟩

/-! ### The number of replications -/

/-- **The least number of replications for a target Monte Carlo standard error.** If a Monte
Carlo estimate from `n` replications has standard error `√(v / n)` with `v > 0` (for instance
`v = Var θ̂` for the bias, `v = p (1 - p)` for a rate), then `⌈v / se²⌉` is the least positive `n`
with `√(v / n) ≤ se`, for a target `se > 0`. -/
theorem isLeast_replications {v se : ℝ} (hv : 0 < v) (hse : 0 < se) :
    IsLeast {n : ℕ | 0 < n ∧ √(v / n) ≤ se} ⌈v / se ^ 2⌉₊ := by
  have key : ∀ n : ℕ, 0 < n → (√(v / n) ≤ se ↔ v / se ^ 2 ≤ n) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.sqrt_le_left hse.le, div_le_iff₀ hn', div_le_iff₀ (by positivity), mul_comm]
  refine ⟨⟨Nat.ceil_pos.2 (by positivity), (key _ (Nat.ceil_pos.2 (by positivity))).2
    (Nat.le_ceil _)⟩, fun n ⟨hn, h⟩ ↦ Nat.ceil_le.2 ((key n hn).1 h)⟩

/-- **Replications for a rate (coverage, power, type I error).** For a measurable set `A` of
records with probability `p ∈ (0, 1)` and a target `se > 0`, the least number of replications
whose rate estimate has Monte Carlo standard error at most `se` is `⌈p (1 - p) / se²⌉`. -/
theorem isLeast_replications_rate [IsProbabilityMeasure P] (hT : IsIIDSample T P) {A : Set 𝒪}
    (hA : MeasurableSet A) (hp : (P.map (T 0)).real A ∈ Set.Ioo (0 : ℝ) 1) {se : ℝ}
    (hse : 0 < se) :
    IsLeast {n : ℕ | 0 < n ∧ √(Var[rejectionRate A T n; P]) ≤ se}
      ⌈(P.map (T 0)).real A * (1 - (P.map (T 0)).real A) / se ^ 2⌉₊ := by
  have h := isLeast_replications (v := (P.map (T 0)).real A * (1 - (P.map (T 0)).real A))
    (mul_pos hp.1 (by linarith [hp.2])) hse
  convert h using 3 with n
  constructor
  · rintro ⟨hn, h⟩
    exact ⟨hn, by rwa [variance_rejectionRate hT hA hn.ne'] at h⟩
  · rintro ⟨hn, h⟩
    exact ⟨hn, by rwa [variance_rejectionRate hT hA hn.ne']⟩

/-- **Replications for a rate, whatever the true rate.** Since `p (1 - p) ≤ 1/4`,
`⌈1 / (4 se²)⌉` replications give a rate estimate with Monte Carlo standard error at most `se`
for every set of records, and the threshold `⌈p (1 - p)/se²⌉` never exceeds `⌈1 / (4 se²)⌉`. -/
theorem replications_rate_worst [IsProbabilityMeasure P] (hT : IsIIDSample T P) {A : Set 𝒪}
    (hA : MeasurableSet A) {se : ℝ} (hse : 0 < se) :
    ⌈(P.map (T 0)).real A * (1 - (P.map (T 0)).real A) / se ^ 2⌉₊ ≤ ⌈1 / (4 * se ^ 2)⌉₊ ∧
      ∀ n : ℕ, ⌈1 / (4 * se ^ 2)⌉₊ ≤ n → √(Var[rejectionRate A T n; P]) ≤ se := by
  set p := (P.map (T 0)).real A
  have hq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hq' : p * (1 - p) / se ^ 2 ≤ 1 / (4 * se ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg se]
  refine ⟨Nat.ceil_mono hq', fun n hn ↦ ?_⟩
  have hpos : 0 < ⌈1 / (4 * se ^ 2)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hn0 : 0 < n := lt_of_lt_of_le hpos hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hle : 1 / (4 * se ^ 2) ≤ n := (Nat.ceil_le.1 hn)
  rw [variance_rejectionRate hT hA hn0.ne', Real.sqrt_le_left hse.le, div_le_iff₀ hn']
  have p0 : 0 ≤ p := measureReal_nonneg
  have : 1 / 4 ≤ se ^ 2 * n := by
    rw [div_le_iff₀ (by positivity)] at hle
    nlinarith
  linarith

/-- **Replications for the bias with a known variance bound.** If `Var θ̂ ≤ V` and `se > 0`, then
every `n ≥ ⌈V / se²⌉` (and `n ≥ 1`) gives a bias estimate with Monte Carlo standard error at most
`se`. -/
theorem replications_bias [IsProbabilityMeasure P] (hT : IsIIDSample T P) {est : 𝒪 → ℝ}
    (hest : Measurable est) (h2 : MemLp (fun ω ↦ est (T 0 ω)) 2 P) (θ : ℝ) {V se : ℝ}
    (hV : Var[fun ω ↦ est (T 0 ω); P] ≤ V) (hse : 0 < se) {n : ℕ} (hn0 : 0 < n)
    (hn : ⌈V / se ^ 2⌉₊ ≤ n) : √(Var[biasEstimate est θ T n; P]) ≤ se := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [variance_biasEstimate hT hest h2 θ hn0.ne', Real.sqrt_le_left hse.le, div_le_iff₀ hn']
  have hle := Nat.ceil_le.1 hn
  rw [div_le_iff₀ (by positivity)] at hle
  nlinarith

/-! ### Two methods on the same simulated data sets -/

/-- **Variance of a difference of two mean based measures.** For two methods whose terms
`f(Tᵢ)`, `g(Tᵢ)` (for instance their estimates, or their coverage indicators) are computed on the
same `n ≥ 1` simulated data sets, the difference of the two Monte Carlo means has variance
`(Var f + Var g - 2 cov(f, g)) / n`. -/
theorem variance_sampleMean_sub [IsProbabilityMeasure P] (hT : IsIIDSample T P) {f g : 𝒪 → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf2 : MemLp (fun ω ↦ f (T 0 ω)) 2 P)
    (hg2 : MemLp (fun ω ↦ g (T 0 ω)) 2 P) {n : ℕ} (hn : n ≠ 0) :
    Var[fun ω ↦ sampleMean f T n ω - sampleMean g T n ω; P] =
      (Var[fun ω ↦ f (T 0 ω); P] + Var[fun ω ↦ g (T 0 ω); P] -
        2 * cov[fun ω ↦ f (T 0 ω), fun ω ↦ g (T 0 ω); P]) / n := by
  have e : (fun ω ↦ sampleMean f T n ω - sampleMean g T n ω) =
      sampleMean (fun x ↦ f x - g x) T n := by
    funext ω
    simp only [sampleMean, sum_sub_distrib]
    ring
  rw [e, variance_sampleMean hT (f := fun x ↦ f x - g x) (hf.sub hg) (hf2.sub hg2) hn,
    variance_fun_sub hf2 hg2]
  ring

/-- **Variance of a difference when the two methods use independent data sets.** If at each
replication the terms of the two methods are independent (separate simulated data sets), the
difference of the Monte Carlo means has variance `(Var f + Var g) / n`. -/
theorem variance_sampleMean_sub_of_indepFun [IsProbabilityMeasure P] (hT : IsIIDSample T P)
    {f g : 𝒪 → ℝ} (hf : Measurable f) (hg : Measurable g) (hf2 : MemLp (fun ω ↦ f (T 0 ω)) 2 P)
    (hg2 : MemLp (fun ω ↦ g (T 0 ω)) 2 P)
    (hind : IndepFun (fun ω ↦ f (T 0 ω)) (fun ω ↦ g (T 0 ω)) P) {n : ℕ} (hn : n ≠ 0) :
    Var[fun ω ↦ sampleMean f T n ω - sampleMean g T n ω; P] =
      (Var[fun ω ↦ f (T 0 ω); P] + Var[fun ω ↦ g (T 0 ω); P]) / n := by
  rw [variance_sampleMean_sub hT hf hg hf2 hg2 hn, hind.covariance_eq_zero hf2 hg2]
  ring

/-- **A paired comparison is never worse than an independent one exactly when the covariance is
nonnegative.** Compare a paired design (records `T`, both methods on the same data set) with an
independent design (records `T'`, the two methods on independent data sets) whose terms have the
same marginal variances. For `n ≥ 1` replications, the paired difference of the Monte Carlo means
has variance at most that of the independent design if and only if the covariance of the two
methods' terms in the paired design is nonnegative; and the paired variance is
`(Var f + Var g) / n - 2 cov(f, g) / n`. -/
theorem variance_paired_le_independent_iff [IsProbabilityMeasure P] (hT : IsIIDSample T P)
    {T' : ℕ → Ω → 𝒪} (hT' : IsIIDSample T' P) {f g : 𝒪 → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf2 : MemLp (fun ω ↦ f (T 0 ω)) 2 P)
    (hg2 : MemLp (fun ω ↦ g (T 0 ω)) 2 P) (hf2' : MemLp (fun ω ↦ f (T' 0 ω)) 2 P)
    (hg2' : MemLp (fun ω ↦ g (T' 0 ω)) 2 P)
    (hind : IndepFun (fun ω ↦ f (T' 0 ω)) (fun ω ↦ g (T' 0 ω)) P)
    (hvf : Var[fun ω ↦ f (T' 0 ω); P] = Var[fun ω ↦ f (T 0 ω); P])
    (hvg : Var[fun ω ↦ g (T' 0 ω); P] = Var[fun ω ↦ g (T 0 ω); P]) {n : ℕ} (hn : n ≠ 0) :
    (Var[fun ω ↦ sampleMean f T n ω - sampleMean g T n ω; P] ≤
        Var[fun ω ↦ sampleMean f T' n ω - sampleMean g T' n ω; P] ↔
      0 ≤ cov[fun ω ↦ f (T 0 ω), fun ω ↦ g (T 0 ω); P]) ∧
      Var[fun ω ↦ sampleMean f T n ω - sampleMean g T n ω; P] =
        Var[fun ω ↦ sampleMean f T' n ω - sampleMean g T' n ω; P] -
          2 * cov[fun ω ↦ f (T 0 ω), fun ω ↦ g (T 0 ω); P] / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [variance_sampleMean_sub hT hf hg hf2 hg2 hn,
    variance_sampleMean_sub_of_indepFun hT' hf hg hf2' hg2' hind hn, hvf, hvg]
  refine ⟨?_, by ring⟩
  rw [div_le_div_iff_of_pos_right hn']
  constructor <;> intro h <;> linarith

end Moments

end SimulationPerformance

end CausalInference
