/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.GaussMarkov

/-!
# Reference prediction for disconnected studies

A disconnected study `s` (a randomized trial without the reference treatment, or a single arm
study) has arm `k` with mean `μ_s + d_k` on the link scale, where `μ_s` is the absolute effect of
the reference treatment in that study. **Reference prediction** (Thom et al. 2022; Dias et al.
2013) replaces the unobserved `μ_s` by a prediction from the reference arms `R_i` of the connected
studies `i`, with covariate values `x_i`:

* without covariates, the mean `R̄` of the reference arms (`refPredMeanEstimate`);
* with a covariate, the least squares line `m̂ + b̂ x` evaluated at `x_s`, which is the weighted sum
  `∑ ℓ_i(x_s) R_i` with weights `ℓ_i(x) = 1/n + (x - x̄)(x_i - x̄)/S_xx` (`refPredWeight`,
  `sum_refPredWeight_mul_eq`).

The estimate of `d_k` is `d̂_k = Y_{sk} - ∑ ℓ_i(x_s) R_i` (`refPredEstimate`).

* **Bias** (`integral_refPredEstimate`): if `E[R_i] = m + b x_i` and `E[Y_{sk}] = μ_s + d_k`, then
  `E[d̂_k] = d_k + (μ_s - (m + b x_s))`. The estimate is unbiased exactly when the reference
  absolute effect of the disconnected study lies on the regression line of the connected ones
  (`integral_refPredEstimate_eq_iff`): the absolute effects of the reference are conditionally
  constant given the covariate. A shift `g` of the disconnected studies (`μ_s = m + b x_s + g`)
  gives the bias `g` exactly (`integral_refPredEstimate_shift`).
* **Variance** (`variance_refPredEstimate`): with uncorrelated `Y_{sk}` and `R_i` of variances
  `v_Y` and `v_i`, `Var(d̂_k) = v_Y + ∑ ℓ_i(x_s)² v_i`; for a common variance `v_R` the
  contribution of the predicted reference arm is `v_R (1/n + (x_s - x̄)²/S_xx)`
  (`sum_refPredWeight_sq`).
* **Without covariates** the estimate `Y_{sk} - R̄` has expectation `d_k + (μ_s - m)` when
  `E[R_i] = m` (`integral_refPredMeanEstimate`) and variance `v_Y + (∑ v_i)/n²`
  (`variance_refPredMeanEstimate`).

## Main definitions

* `refPredMean`, `refPredSxx`, `refPredWeight`, `refPredEstimate`, `refPredMeanEstimate`.

## Main results

* `sum_refPredWeight`, `sum_refPredWeight_mul`, `sum_refPredWeight_sq`,
  `sum_refPredWeight_mul_eq`.
* `integral_refPredEstimate`, `integral_refPredEstimate_eq_iff`,
  `integral_refPredEstimate_shift`, `variance_sub_sum_mul`, `variance_refPredEstimate`.
* `integral_refPredMeanEstimate`, `variance_refPredMeanEstimate`.

## References

* H. Thom, J. Leahy and J. P. Jansen, *Network Meta-analysis on Disconnected Evidence Networks
  When Only Aggregate Data Are Available: Modified Methods to Include Disconnected Trials and
  Single-Arm Studies while Minimizing Bias*, Medical Decision Making 42 (2022).
* S. Dias, N. J. Welton, A. J. Sutton and A. E. Ades, *Evidence Synthesis for Decision Making 5:
  The Baseline Natural History Model*, Medical Decision Making 33 (2013).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory BiasAnalysis.MeasurementError

variable {ι : Type*} [Fintype ι]

/-- The mean `x̄` of the covariate values of the connected studies. -/
noncomputable def refPredMean (x : ι → ℝ) : ℝ := (∑ i, x i) / Fintype.card ι

/-- The sum of squares `S_xx = ∑ (x_i - x̄)²` of the covariate values. -/
noncomputable def refPredSxx (x : ι → ℝ) : ℝ := ∑ i, (x i - refPredMean x) ^ 2

/-- The **least squares prediction weight** `ℓ_i(x*) = 1/n + (x* - x̄)(x_i - x̄)/S_xx` of the
reference arm of study `i` at covariate value `x*`. -/
noncomputable def refPredWeight (x : ι → ℝ) (xs : ℝ) (i : ι) : ℝ :=
  1 / Fintype.card ι + (xs - refPredMean x) * (x i - refPredMean x) / refPredSxx x

/-- The **reference prediction estimate** `Y_{sk} - ∑ ℓ_i(x_s) R_i` of a relative effect from an
arm of a disconnected study. -/
noncomputable def refPredEstimate (x : ι → ℝ) (xs : ℝ) (Y : ℝ) (R : ι → ℝ) : ℝ :=
  Y - ∑ i, refPredWeight x xs i * R i

theorem sum_sub_refPredMean [Nonempty ι] (x : ι → ℝ) : ∑ i, (x i - refPredMean x) = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, refPredMean,
    mul_div_cancel₀ _ hn, sub_self]

/-- The prediction weights sum to one. -/
theorem sum_refPredWeight [Nonempty ι] (x : ι → ℝ) (xs : ℝ) : ∑ i, refPredWeight x xs i = 1 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [refPredWeight, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, sum_sub_refPredMean,
    zero_div, mul_zero, add_zero]
  field_simp

/-- The prediction weights reproduce the covariate: `∑ ℓ_i(x*) x_i = x*` when `S_xx ≠ 0`. -/
theorem sum_refPredWeight_mul [Nonempty ι] {x : ι → ℝ} (hS : refPredSxx x ≠ 0) (xs : ℝ) :
    ∑ i, refPredWeight x xs i * x i = xs := by
  have h1 : ∑ i, refPredWeight x xs i * x i =
      ∑ i, refPredWeight x xs i * (x i - refPredMean x) + refPredMean x := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_refPredWeight, one_mul]
    ring
  have h2 : ∑ i, refPredWeight x xs i * (x i - refPredMean x) = xs - refPredMean x := by
    simp only [refPredWeight, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_sub_refPredMean, mul_zero, zero_add]
    rw [Finset.sum_congr rfl fun i _ => by
      rw [show (xs - refPredMean x) * (x i - refPredMean x) / refPredSxx x * (x i - refPredMean x)
        = (xs - refPredMean x) / refPredSxx x * (x i - refPredMean x) ^ 2 by ring],
      ← Finset.mul_sum]
    rw [← refPredSxx, div_mul_cancel₀ _ hS]
  rw [h1, h2]
  ring

/-- **The variance factor of the predicted reference arm**:
`∑ ℓ_i(x*)² = 1/n + (x* - x̄)²/S_xx` when `S_xx ≠ 0`. -/
theorem sum_refPredWeight_sq [Nonempty ι] {x : ι → ℝ} (hS : refPredSxx x ≠ 0) (xs : ℝ) :
    ∑ i, refPredWeight x xs i ^ 2 =
      1 / Fintype.card ι + (xs - refPredMean x) ^ 2 / refPredSxx x := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : ∀ i, refPredWeight x xs i ^ 2 = 1 / (Fintype.card ι : ℝ) ^ 2 +
      2 * (xs - refPredMean x) / (Fintype.card ι * refPredSxx x) * (x i - refPredMean x) +
      (xs - refPredMean x) ^ 2 / refPredSxx x ^ 2 * (x i - refPredMean x) ^ 2 := fun i => by
    simp only [refPredWeight]
    field_simp
    ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, sum_sub_refPredMean, mul_zero, add_zero]
  rw [← refPredSxx]
  field_simp

/-- **The weighted sum is the least squares prediction**:
`∑ ℓ_i(x*) R_i = R̄ + b̂ (x* - x̄)` with `b̂ = ∑ (x_i - x̄) R_i / S_xx`. -/
theorem sum_refPredWeight_mul_eq (x : ι → ℝ) (xs : ℝ) (R : ι → ℝ) :
    ∑ i, refPredWeight x xs i * R i = (∑ i, R i) / Fintype.card ι +
      (∑ i, (x i - refPredMean x) * R i) / refPredSxx x * (xs - refPredMean x) := by
  simp only [refPredWeight, add_mul, Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- **The bias of reference prediction.** Let the reference arms of the connected studies have
means `E[R_i] = m + b x_i` and the arm of the disconnected study mean `E[Y] = μ_s + d_k`, all
integrable, with `S_xx ≠ 0`. Then `E[d̂_k] = d_k + (μ_s - (m + b x_s))`. -/
theorem integral_refPredEstimate [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x : ι → ℝ} (hS : refPredSxx x ≠ 0) (xs : ℝ) {Y : Ω → ℝ} {R : ι → Ω → ℝ}
    (hY : Integrable Y μ) (hR : ∀ i, Integrable (R i) μ) {m b μs dk : ℝ}
    (EY : ∫ ω, Y ω ∂μ = μs + dk) (ER : ∀ i, ∫ ω, R i ω ∂μ = m + b * x i) :
    ∫ ω, refPredEstimate x xs (Y ω) (fun i => R i ω) ∂μ = dk + (μs - (m + b * xs)) := by
  simp only [refPredEstimate]
  rw [integral_sub hY (integrable_finsetSum _ fun i _ => (hR i).const_mul _),
    integral_finsetSum _ fun i _ => (hR i).const_mul _]
  simp only [integral_const_mul, ER, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_refPredWeight, one_mul, EY]
  rw [show ∑ i, refPredWeight x xs i * (b * x i) = b * ∑ i, refPredWeight x xs i * x i by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring,
    sum_refPredWeight_mul hS]
  ring

/-- **Reference prediction is unbiased exactly under conditional constancy of the reference
absolute effect**: `E[d̂_k] = d_k` if and only if `μ_s = m + b x_s`. -/
theorem integral_refPredEstimate_eq_iff [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {x : ι → ℝ} (hS : refPredSxx x ≠ 0) (xs : ℝ) {Y : Ω → ℝ}
    {R : ι → Ω → ℝ} (hY : Integrable Y μ) (hR : ∀ i, Integrable (R i) μ) {m b μs dk : ℝ}
    (EY : ∫ ω, Y ω ∂μ = μs + dk) (ER : ∀ i, ∫ ω, R i ω ∂μ = m + b * x i) :
    ∫ ω, refPredEstimate x xs (Y ω) (fun i => R i ω) ∂μ = dk ↔ μs = m + b * xs := by
  rw [integral_refPredEstimate hS xs hY hR EY ER]
  constructor <;> intro h <;> linarith

/-- **A shift of the disconnected studies passes in full**: if `μ_s = m + b x_s + g`, the bias of
reference prediction is `g`. -/
theorem integral_refPredEstimate_shift [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {x : ι → ℝ} (hS : refPredSxx x ≠ 0) (xs : ℝ) {Y : Ω → ℝ}
    {R : ι → Ω → ℝ} (hY : Integrable Y μ) (hR : ∀ i, Integrable (R i) μ) {m b g dk : ℝ}
    (EY : ∫ ω, Y ω ∂μ = (m + b * xs + g) + dk) (ER : ∀ i, ∫ ω, R i ω ∂μ = m + b * x i) :
    ∫ ω, refPredEstimate x xs (Y ω) (fun i => R i ω) ∂μ - dk = g := by
  rw [integral_refPredEstimate hS xs hY hR EY ER]
  ring

/-- **The variance of an arm minus a weighted sum of arms.** If `Y` and the `R_i` are square
integrable and uncorrelated, with variances `v none` and `v (some i)` (covariance matrix `diag v`
of the family `Y, R_i`), then `Var(Y - ∑ w_i R_i) = v_Y + ∑ w_i² v_i`. -/
theorem variance_sub_sum_mul [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (w : ι → ℝ) {Y : Ω → ℝ} {R : ι → Ω → ℝ}
    (hY : MemLp Y 2 μ) (hR : ∀ i, MemLp (R i) 2 μ) (v : Option ι → ℝ)
    (hcov : covMatrix μ (fun o : Option ι => Option.elim o Y R) = Matrix.diagonal v) :
    Var[fun ω => Y ω - ∑ i, w i * R i ω; μ] = v none + ∑ i, w i ^ 2 * v (some i) := by
  classical
  let Z : Option ι → Ω → ℝ := fun o => Option.elim o Y R
  have hZ : ∀ o, MemLp (Z o) 2 μ := fun o => by cases o <;> simp [Z, hY, hR]
  let A : Matrix Unit (Option ι) ℝ := Matrix.of fun _ o => Option.elim o 1 fun i => -w i
  have hf : (fun ω => Y ω - ∑ i, w i * R i ω) = fun ω => (A *ᵥ fun o => Z o ω) () := by
    funext ω
    simp only [A, Z, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_option,
      Option.elim_none, Option.elim_some, one_mul, neg_mul, Finset.sum_neg_distrib]
    ring
  have hc := congrFun (congrFun (covMatrix_matrix_mulVec hZ A) ()) ()
  rw [hf, ← covariance_self ((memLp_matrix_mulVec hZ A ()).aestronglyMeasurable.aemeasurable)]
  change covMatrix μ (fun k ω => (A *ᵥ fun i => Z i ω) k) () () = _ at hc ⊢
  rw [hc, show covMatrix μ Z = Matrix.diagonal v from hcov]
  simp only [Matrix.mul_apply, transpose_apply, A, Matrix.of_apply, Fintype.sum_option,
    Option.elim_none, Option.elim_some, Matrix.diagonal_apply, ite_true, mul_zero, mul_ite,
    Finset.sum_ite_eq', Finset.mem_univ]
  ring_nf

/-- **The variance of reference prediction.** Under the hypotheses of `variance_sub_sum_mul`,
`Var(d̂_k) = v_Y + ∑ ℓ_i(x_s)² v_i`. -/
theorem variance_refPredEstimate [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (x : ι → ℝ) (xs : ℝ) {Y : Ω → ℝ} {R : ι → Ω → ℝ}
    (hY : MemLp Y 2 μ) (hR : ∀ i, MemLp (R i) 2 μ) (v : Option ι → ℝ)
    (hcov : covMatrix μ (fun o : Option ι => Option.elim o Y R) = Matrix.diagonal v) :
    Var[fun ω => refPredEstimate x xs (Y ω) (fun i => R i ω); μ] =
      v none + ∑ i, refPredWeight x xs i ^ 2 * v (some i) :=
  variance_sub_sum_mul _ hY hR v hcov

/-! ### Reference prediction without covariates -/

/-- The **reference prediction estimate without covariates** `Y_{sk} - R̄`: the arm of the
disconnected study minus the mean of the reference arms of the connected studies. -/
noncomputable def refPredMeanEstimate (Y : ℝ) (R : ι → ℝ) : ℝ := Y - (∑ i, R i) / Fintype.card ι

theorem refPredMeanEstimate_eq (Y : ℝ) (R : ι → ℝ) :
    refPredMeanEstimate Y R = Y - ∑ i, (1 / (Fintype.card ι : ℝ)) * R i := by
  rw [refPredMeanEstimate, ← Finset.mul_sum, one_div, inv_mul_eq_div]

/-- **The bias of reference prediction without covariates.** If the reference arms have mean
`E[R_i] = m` and the arm of the disconnected study has mean `μ_s + d_k`, then
`E[Y - R̄] = d_k + (μ_s - m)`: unbiased exactly when `μ_s = m`. -/
theorem integral_refPredMeanEstimate [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} {R : ι → Ω → ℝ} (hY : Integrable Y μ)
    (hR : ∀ i, Integrable (R i) μ) {m μs dk : ℝ} (EY : ∫ ω, Y ω ∂μ = μs + dk)
    (ER : ∀ i, ∫ ω, R i ω ∂μ = m) :
    ∫ ω, refPredMeanEstimate (Y ω) (fun i => R i ω) ∂μ = dk + (μs - m) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [refPredMeanEstimate]
  rw [integral_sub hY ((integrable_finsetSum _ fun i _ => hR i).div_const _), integral_div,
    integral_finsetSum _ fun i _ => hR i]
  simp only [ER, EY, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- **The variance of reference prediction without covariates**: with uncorrelated arms,
`Var(Y - R̄) = v_Y + (∑ v_i) / n²`; for a common variance `v_R` the predicted reference arm
contributes `v_R / n`. -/
theorem variance_refPredMeanEstimate [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ} {R : ι → Ω → ℝ}
    (hY : MemLp Y 2 μ) (hR : ∀ i, MemLp (R i) 2 μ) (v : Option ι → ℝ)
    (hcov : covMatrix μ (fun o : Option ι => Option.elim o Y R) = Matrix.diagonal v) :
    Var[fun ω => refPredMeanEstimate (Y ω) (fun i => R i ω); μ] =
      v none + (∑ i, v (some i)) / (Fintype.card ι : ℝ) ^ 2 := by
  simp only [refPredMeanEstimate_eq]
  rw [variance_sub_sum_mul _ hY hR v hcov, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end NetworkMetaAnalysis

end CausalInference
