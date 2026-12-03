/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.DisconnectedReferencePrediction
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The predictive variance of reference prediction

`n` connected studies `i` report a reference arm `R_i = μ_i + e_i` on the link scale: a study
baseline `μ_i` with mean `m` and between study variance `τ²`, and a sampling error `e_i` of mean
`0` and variance `s_i`. A disconnected study has baseline `μ_new` with the same mean `m` and
variance `τ²` and reports the arm `Y = μ_new + d + ε` of a treatment with effect `d` relative
to the reference, with sampling error `ε` of variance `v`. All components are uncorrelated.

Reference prediction estimates `d` by `d̂ = Y - R̄` (`refPredMeanEstimate`). Its error is the sum
of three uncorrelated parts, one for each source of uncertainty:

* **the uncertainty of the mean baseline**: `Var R̄ = (n τ² + ∑ s_i) / n²`
  (`variance_refArmMean`);
* **the between study variance**: the prediction error `μ_new - R̄` of the baseline of the new
  study has variance `τ² + Var R̄` (`variance_refPredictionError`);
* **the sampling variance** of the disconnected arm: `Var d̂ = v + τ² + Var R̄`
  (`variance_refPredMeanEstimate_components`).

With independent Gaussian components the prediction error has the law `N(0, τ² + Var R̄)` and the
estimate the law `N(d, v + τ² + Var R̄)` (`map_refPredictionError`, `map_refPredMeanEstimate`).

**Plugging in the mean baseline.** Treating `R̄` as if it were the baseline of the new study
(and adding only the sampling variances) understates the variance by exactly `τ²`
(`variance_refPredMeanEstimate_sub_plugIn`). Plugging in the reference arm `R_j` of a single
matched study, as in aggregate level matching, gives the variance `v + 2 τ² + s_j`
(`variance_matchedEstimate`), of which the sampling variances `v + s_j` miss exactly `2 τ²`
(`variance_matchedEstimate_sub_plugIn`). With a common sampling variance the reference
prediction estimate has the smaller variance (`variance_refPredMeanEstimate_le_matched`), and
the strictly smaller one when `n ≥ 2` and `τ² + s > 0`
(`variance_refPredMeanEstimate_lt_matched`). Within a disconnected trial the predicted baseline
cancels from every contrast (`refPredMeanEstimate_sub`).

## Main definitions

* `refArm Z i`, `newArm d Z`: the arms built from the components `Z`.

## Main results

* `variance_sum_mul_of_uncorrelated`: the variance of a linear combination of uncorrelated
  variables.
* `variance_refArmMean`, `variance_refPredictionError`,
  `variance_refPredMeanEstimate_components`, `variance_refPredMeanEstimate_sub_plugIn`.
* `map_refPredictionError`, `map_refPredMeanEstimate`.
* `variance_matchedEstimate`, `variance_matchedEstimate_sub_plugIn`,
  `variance_refPredMeanEstimate_le_matched`, `variance_refPredMeanEstimate_lt_matched`,
  `refPredMeanEstimate_sub`.

## References

* H. Thom, J. Leahy and J. P. Jansen, *Network Meta-analysis on Disconnected Evidence Networks
  When Only Aggregate Data Are Available: Modified Methods to Include Disconnected Trials and
  Single-Arm Studies while Minimizing Bias*, Medical Decision Making 42 (2022).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The variance of a linear combination of uncorrelated variables**:
`Var(∑ c_a Z_a) = ∑ c_a² w_a` when `Cov(Z_a, Z_b) = w_a 1[a = b]`. -/
theorem variance_sum_mul_of_uncorrelated {J : Type*} [Fintype J] [DecidableEq J]
    [IsFiniteMeasure P] {Z : J → Ω → ℝ} (hZ : ∀ a, MemLp (Z a) 2 P) (w : J → ℝ)
    (hcov : ∀ a b, cov[Z a, Z b; P] = if a = b then w a else 0) (c : J → ℝ) :
    Var[fun ω => ∑ a, c a * Z a ω; P] = ∑ a, c a ^ 2 * w a := by
  rw [variance_fun_sum fun a => (hZ a).const_mul (c a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov]
  simp [mul_ite, Finset.sum_ite_eq, sq]
  ring

variable {ι : Type*} [Fintype ι]

/-- The reference arm `R_i = μ_i + e_i` of connected study `i`, from the components
`Z (some i, false) = μ_i` and `Z (some i, true) = e_i`. -/
def refArm (Z : Option ι × Bool → Ω → ℝ) (i : ι) (ω : Ω) : ℝ :=
  Z (some i, false) ω + Z (some i, true) ω

/-- The arm `Y = μ_new + d + ε` of the disconnected study, from `Z (none, false) = μ_new` and
`Z (none, true) = ε`. -/
def newArm (d : ℝ) (Z : Option ι × Bool → Ω → ℝ) (ω : Ω) : ℝ :=
  Z (none, false) ω + d + Z (none, true) ω

/-- Sums over the components. -/
lemma sum_option_bool {M : Type*} [AddCommMonoid M] (f : Option ι × Bool → M) :
    ∑ a, f a = f (none, false) + f (none, true) + ∑ i, (f (some i, false) + f (some i, true)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp [add_comm]

/-- The coefficients of `μ_new - R̄` (with `p = 1`) and of `Y - R̄` (with `p = q = 1`). -/
noncomputable def refPredCoeff (p q : ℝ) (n : ℝ) : Option ι × Bool → ℝ
  | (none, false) => p
  | (none, true) => q
  | (some _, _) => -n⁻¹

lemma refArmMean_eq (Z : Option ι × Bool → Ω → ℝ) (ω : Ω) :
    (∑ i, refArm Z i ω) / Fintype.card ι =
      -∑ a, refPredCoeff 0 0 (Fintype.card ι) a * Z a ω := by
  rw [sum_option_bool]
  simp only [refPredCoeff, refArm, zero_mul, zero_add]
  rw [div_eq_mul_inv, Finset.sum_mul]
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma refPredictionError_eq (Z : Option ι × Bool → Ω → ℝ) (ω : Ω) :
    Z (none, false) ω - (∑ i, refArm Z i ω) / Fintype.card ι =
      ∑ a, refPredCoeff 1 0 (Fintype.card ι) a * Z a ω := by
  rw [refArmMean_eq, sum_option_bool, sum_option_bool]
  simp only [refPredCoeff]
  ring

lemma refPredMeanEstimate_newArm_eq (d : ℝ) (Z : Option ι × Bool → Ω → ℝ) (ω : Ω) :
    refPredMeanEstimate (newArm d Z ω) (fun i => refArm Z i ω) =
      (∑ a, refPredCoeff 1 1 (Fintype.card ι) a * Z a ω) + d := by
  rw [refPredMeanEstimate, refArmMean_eq, sum_option_bool, sum_option_bool, newArm]
  simp only [refPredCoeff]
  ring

variable [DecidableEq ι]

/-- The second moment assumptions: square integrable components, uncorrelated, baselines of
variance `τ²`. The sampling variances are `s_i = w (some i, true)` and `v = w (none, true)`. -/
structure IsRefPredModel (P : Measure Ω) (Z : Option ι × Bool → Ω → ℝ) (w : Option ι × Bool → ℝ)
    (τsq : ℝ) : Prop where
  memLp : ∀ a, MemLp (Z a) 2 P
  cov_eq : ∀ a b, cov[Z a, Z b; P] = if a = b then w a else 0
  baseline : ∀ o, w (o, false) = τsq

namespace IsRefPredModel

variable {Z : Option ι × Bool → Ω → ℝ} {w : Option ι × Bool → ℝ} {τsq : ℝ}

lemma memLp_sum_mul (h : IsRefPredModel P Z w τsq) (c : Option ι × Bool → ℝ) :
    MemLp (fun ω => ∑ a, c a * Z a ω) 2 P :=
  memLp_finsetSum _ fun a _ => (h.memLp a).const_mul (c a)

lemma sum_sq_mul (h : IsRefPredModel P Z w τsq) (p q : ℝ) :
    ∑ a, refPredCoeff p q (Fintype.card ι) a ^ 2 * w a =
      p ^ 2 * τsq + q ^ 2 * w (none, true) +
        (Fintype.card ι * τsq + ∑ i, w (some i, true)) / (Fintype.card ι : ℝ) ^ 2 := by
  rw [sum_option_bool]
  simp only [refPredCoeff, h.baseline]
  rw [add_div, Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  simp only [neg_sq, div_eq_inv_mul, inv_pow]
  ring

variable [IsFiniteMeasure P]

/-- **The uncertainty of the mean baseline**: `Var R̄ = (n τ² + ∑ s_i) / n²`. -/
theorem variance_refArmMean (h : IsRefPredModel P Z w τsq) :
    Var[fun ω => (∑ i, refArm Z i ω) / Fintype.card ι; P] =
      (Fintype.card ι * τsq + ∑ i, w (some i, true)) / (Fintype.card ι : ℝ) ^ 2 := by
  simp_rw [refArmMean_eq]
  rw [show (fun ω => -∑ a, refPredCoeff 0 0 (Fintype.card ι) a * Z a ω) =
      fun ω => ∑ a, (-refPredCoeff 0 0 (Fintype.card ι) a) * Z a ω from
    funext fun ω => by simp [Finset.sum_neg_distrib],
    variance_sum_mul_of_uncorrelated h.memLp w h.cov_eq]
  simp only [neg_sq]
  rw [h.sum_sq_mul]
  ring

/-- **The between study variance**: the prediction error `μ_new - R̄` of the baseline of the
disconnected study has variance `τ² + Var R̄`. -/
theorem variance_refPredictionError (h : IsRefPredModel P Z w τsq) :
    Var[fun ω => Z (none, false) ω - (∑ i, refArm Z i ω) / Fintype.card ι; P] =
      τsq + (Fintype.card ι * τsq + ∑ i, w (some i, true)) / (Fintype.card ι : ℝ) ^ 2 := by
  simp_rw [refPredictionError_eq]
  rw [variance_sum_mul_of_uncorrelated h.memLp w h.cov_eq, h.sum_sq_mul]
  ring

/-- **The sampling variance**: the reference prediction estimate `d̂ = Y - R̄` has variance
`v + τ² + Var R̄`. -/
theorem variance_refPredMeanEstimate_components [IsProbabilityMeasure P]
    (h : IsRefPredModel P Z w τsq) (d : ℝ) :
    Var[fun ω => refPredMeanEstimate (newArm d Z ω) (fun i => refArm Z i ω); P] =
      w (none, true) + τsq +
        (Fintype.card ι * τsq + ∑ i, w (some i, true)) / (Fintype.card ι : ℝ) ^ 2 := by
  simp_rw [refPredMeanEstimate_newArm_eq]
  rw [variance_add_const (h.memLp_sum_mul _).aestronglyMeasurable d,
    variance_sum_mul_of_uncorrelated h.memLp w h.cov_eq, h.sum_sq_mul]
  ring

/-- **Plugging in the mean baseline understates the variance by `τ²`**: the variance of `d̂` minus
the sampling variances `v + Var R̄` is exactly the between study variance. -/
theorem variance_refPredMeanEstimate_sub_plugIn [IsProbabilityMeasure P]
    (h : IsRefPredModel P Z w τsq) (d : ℝ) :
    Var[fun ω => refPredMeanEstimate (newArm d Z ω) (fun i => refArm Z i ω); P] -
      (w (none, true) + Var[fun ω => (∑ i, refArm Z i ω) / Fintype.card ι; P]) = τsq := by
  rw [h.variance_refPredMeanEstimate_components, h.variance_refArmMean]
  ring

omit [Fintype ι] in
/-- **The matched estimate** `Y - R_j` of aggregate level matching has variance
`v + 2 τ² + s_j`. -/
theorem variance_matchedEstimate [Finite ι] [IsProbabilityMeasure P]
    (h : IsRefPredModel P Z w τsq) (d : ℝ) (j : ι) :
    Var[fun ω => newArm d Z ω - refArm Z j ω; P] = w (none, true) + 2 * τsq + w (some j, true) := by
  let := Fintype.ofFinite ι
  let c : Option ι × Bool → ℝ := fun a => if a.1 = none then 1 else if a.1 = some j then -1 else 0
  have he : (fun ω => newArm d Z ω - refArm Z j ω) = fun ω => (∑ a, c a * Z a ω) + d := by
    funext ω
    rw [sum_option_bool, Fintype.sum_eq_single j fun i hi => by simp [c, hi]]
    simp [c, newArm, refArm]
    ring
  rw [he, variance_add_const (h.memLp_sum_mul c).aestronglyMeasurable d,
    variance_sum_mul_of_uncorrelated h.memLp w h.cov_eq, sum_option_bool,
    Fintype.sum_eq_single j fun i hi => by simp [c, hi]]
  simp [c, h.baseline]
  ring

omit [Fintype ι] in
/-- **The matched estimate understates by `2 τ²`**: its variance minus the sampling variances
`v + s_j` is twice the between study variance. -/
theorem variance_matchedEstimate_sub_plugIn [Finite ι] [IsProbabilityMeasure P]
    (h : IsRefPredModel P Z w τsq) (d : ℝ) (j : ι) :
    Var[fun ω => newArm d Z ω - refArm Z j ω; P] - (w (none, true) + w (some j, true)) =
      2 * τsq := by
  rw [h.variance_matchedEstimate]
  ring

/-- **Reference prediction against matching.** With a common sampling variance `s` of the
reference arms and `τ² + s ≥ 0`, the reference prediction estimate has variance at most that of
the matched estimate. -/
theorem variance_refPredMeanEstimate_le_matched [IsProbabilityMeasure P] [Nonempty ι]
    (h : IsRefPredModel P Z w τsq) {s : ℝ} (hs : ∀ i, w (some i, true) = s) (hτs : 0 ≤ τsq + s)
    (d : ℝ) (j : ι) :
    Var[fun ω => refPredMeanEstimate (newArm d Z ω) (fun i => refArm Z i ω); P] ≤
      Var[fun ω => newArm d Z ω - refArm Z j ω; P] := by
  rw [h.variance_refPredMeanEstimate_components, h.variance_matchedEstimate, hs]
  simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have key : (Fintype.card ι * τsq + Fintype.card ι * s) / (Fintype.card ι : ℝ) ^ 2 =
      (τsq + s) / Fintype.card ι := by
    field_simp
  rw [key]
  have : (τsq + s) / Fintype.card ι ≤ τsq + s := div_le_self hτs hn
  linarith

/-- With at least two connected studies and `τ² + s > 0` the inequality is strict. -/
theorem variance_refPredMeanEstimate_lt_matched [IsProbabilityMeasure P]
    (h : IsRefPredModel P Z w τsq) {s : ℝ} (hs : ∀ i, w (some i, true) = s) (hτs : 0 < τsq + s)
    (hn : 2 ≤ Fintype.card ι) (d : ℝ) (j : ι) :
    Var[fun ω => refPredMeanEstimate (newArm d Z ω) (fun i => refArm Z i ω); P] <
      Var[fun ω => newArm d Z ω - refArm Z j ω; P] := by
  rw [h.variance_refPredMeanEstimate_components, h.variance_matchedEstimate, hs]
  simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have key : (Fintype.card ι * τsq + Fintype.card ι * s) / (Fintype.card ι : ℝ) ^ 2 =
      (τsq + s) / Fintype.card ι := by
    have : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    field_simp
  rw [key]
  have : (τsq + s) / Fintype.card ι < τsq + s := div_lt_self hτs (by linarith)
  linarith

/-! ### The Gaussian predictive law -/

omit [DecidableEq ι] [IsFiniteMeasure P] in
lemma hasGaussianLaw_sum_mul [IsProbabilityMeasure P] (hG : ∀ a, HasGaussianLaw (Z a) P)
    (hind : iIndepFun Z P) (c : Option ι × Bool → ℝ) :
    HasGaussianLaw (fun ω => ∑ a, c a * Z a ω) P := by
  have hv := hind.hasGaussianLaw hG
  have := hv.map
    (∑ a, c a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι × Bool => ℝ) a)
  convert this using 1
  funext ω
  simp

lemma integral_sum_mul [IsProbabilityMeasure P] (h : IsRefPredModel P Z w τsq)
    (c : Option ι × Bool → ℝ) :
    ∫ ω, ∑ a, c a * Z a ω ∂P = ∑ a, c a * ∫ ω, Z a ω ∂P := by
  rw [integral_finsetSum _ fun a _ => ((h.memLp a).integrable one_le_two).const_mul (c a)]
  exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _

omit [DecidableEq ι] in
lemma sum_refPredCoeff_mul_mean [Nonempty ι] (p q m : ℝ) (μ : Option ι × Bool → ℝ)
    (hm : ∀ o, μ (o, false) = m) (h0 : ∀ o, μ (o, true) = 0) :
    ∑ a, refPredCoeff p q (Fintype.card ι) a * μ a = (p - 1) * m := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [sum_option_bool]
  simp only [refPredCoeff, hm, h0, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp
  ring

/-- **The predictive law of the baseline of the disconnected study.** With independent Gaussian
components, baselines of mean `m` and errors of mean `0`, the prediction error `μ_new - R̄` has
the law `N(0, τ² + Var R̄)`. -/
theorem map_refPredictionError [IsProbabilityMeasure P] [Nonempty ι]
    (h : IsRefPredModel P Z w τsq) (hG : ∀ a, HasGaussianLaw (Z a) P) (hind : iIndepFun Z P)
    {m : ℝ} (hm : ∀ o, ∫ ω, Z (o, false) ω ∂P = m) (h0 : ∀ o, ∫ ω, Z (o, true) ω ∂P = 0) :
    P.map (fun ω => Z (none, false) ω - (∑ i, refArm Z i ω) / Fintype.card ι) =
      gaussianReal 0 (τsq + (Fintype.card ι * τsq + ∑ i, w (some i, true)) /
        (Fintype.card ι : ℝ) ^ 2).toNNReal := by
  have hvar := h.variance_refPredictionError
  simp_rw [refPredictionError_eq] at hvar ⊢
  rw [(hasGaussianLaw_sum_mul hG hind _).map_eq_gaussianReal, hvar, h.integral_sum_mul,
    sum_refPredCoeff_mul_mean 1 0 m _ hm h0, sub_self, zero_mul]

/-- **The law of the reference prediction estimate**: `d̂ = Y - R̄` has the law
`N(d, v + τ² + Var R̄)`. -/
theorem map_refPredMeanEstimate [IsProbabilityMeasure P] [Nonempty ι]
    (h : IsRefPredModel P Z w τsq) (hG : ∀ a, HasGaussianLaw (Z a) P) (hind : iIndepFun Z P)
    {m : ℝ} (hm : ∀ o, ∫ ω, Z (o, false) ω ∂P = m) (h0 : ∀ o, ∫ ω, Z (o, true) ω ∂P = 0)
    (d : ℝ) :
    P.map (fun ω => refPredMeanEstimate (newArm d Z ω) (fun i => refArm Z i ω)) =
      gaussianReal d (w (none, true) + τsq + (Fintype.card ι * τsq + ∑ i, w (some i, true)) /
        (Fintype.card ι : ℝ) ^ 2).toNNReal := by
  have hvar := h.variance_refPredMeanEstimate_components d
  simp_rw [refPredMeanEstimate_newArm_eq] at hvar ⊢
  have hX := hasGaussianLaw_sum_mul hG hind (refPredCoeff 1 1 (Fintype.card ι))
  rw [← hvar, show (fun ω => (∑ a, refPredCoeff 1 1 (Fintype.card ι) a * Z a ω) + d) =
      (fun x => x + d) ∘ fun ω => ∑ a, refPredCoeff 1 1 (Fintype.card ι) a * Z a ω from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (g := fun x => x + d) (by fun_prop)
      hX.aemeasurable, hX.map_eq_gaussianReal, gaussianReal_map_add_const, h.integral_sum_mul,
    sum_refPredCoeff_mul_mean 1 1 m _ hm h0, sub_self, zero_mul, zero_add, Function.comp_def,
    variance_add_const (h.memLp_sum_mul _).aestronglyMeasurable d]

end IsRefPredModel

omit [DecidableEq ι] in
/-- **The predicted baseline cancels within a disconnected trial**: the difference of the
estimates of two arms is the difference of the arms. -/
theorem refPredMeanEstimate_sub (Y Y' : ℝ) (R : ι → ℝ) :
    refPredMeanEstimate Y R - refPredMeanEstimate Y' R = Y - Y' := by
  simp only [refPredMeanEstimate]
  ring

end NetworkMetaAnalysis

end CausalInference
