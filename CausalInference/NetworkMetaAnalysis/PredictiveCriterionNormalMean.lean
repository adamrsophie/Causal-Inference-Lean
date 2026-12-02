/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.PredictiveCriterionGaussian
public import CausalInference.MetaAnalysis.ConjugateNormalSample

/-!
# Predictive criteria in the normal mean model

Data `y₁, …, yₙ` with density `φ(yᵢ; θ, s)`, `s > 0` known. Write `ȳ` for the sample mean and
`S = ∑ᵢ (yᵢ - ȳ)²` (`withinSS`). For a posterior `θ ~ N(c, v)`:

* `lppd = -n log(2π (s + v))/2 - (S + n (ȳ - c)²)/(2 (s + v))` (`lppd_normalMean`);
* `p_WAIC1 = n (v/s - log(1 + v/s)) + v (S + n (ȳ - c)²)/(s (s + v))` (`pWaic1_normalMean`);
* `p_WAIC2 = n v²/(2 s²) + v (S + n (ȳ - c)²)/s²` (`pWaic2_normalMean`);
* `p_DIC = n v/s` at `θ̂ = c` (`pDic_normalMean`) and the variance form
  `p_DIC alt = n² (v² + 2 v (ȳ - c)²)/s²` (`pDicAlt_normalMean`).

**Flat prior** (`flatMeanPosterior`, `θ ~ N(ȳ, s/n)`): `p_DIC = p_DIC alt = 1`,
`p_WAIC1 = 1 - n log(1 + 1/n) + S/(s (n + 1))`, `p_WAIC2 = 1/(2n) + S/(s n)`. The log likelihood
is largest at `ȳ`, and `lppd - log p(y | ȳ) = -(n/2) log(1 + 1/n) + S/(2 s (n + 1))`, which is
positive when `S` is large (`lppd_sub_logLik_flatMeanPosterior`): the log pointwise predictive
density can exceed the log likelihood at the maximum likelihood estimate. Also
`p_WAIC1 - p_DIC = -n log(1 + 1/n) + S/(s (n + 1))`, of either sign.

**Conjugate prior** `N(μ₀, s/m)` (`conjugateMeanPosterior`, posterior
`N((m μ₀ + n ȳ)/(m + n), s/(m + n))`): `p_DIC = n/(m + n)`,
`p_WAIC2 = n/(2 (m + n)²) + (S + n m² (ȳ - μ₀)²/(m + n)²)/(s (m + n))` and
`p_WAIC1 = n/(m + n) - n log(1 + 1/(m + n)) + (S + n m² (ȳ - μ₀)²/(m + n)²)/(s (m + n + 1))`;
all three tend to `0` as `m → ∞`. For almost every sample this is the posterior of the i.i.d.
normal model (`posterior_iidNormal_eq_conjugateMeanPosterior`).

Leave one out cross validation in this model: `lppdLoo_looMeanPosterior`,
`waic2_sub_lppdLoo_bounds` and `waic1_sub_lppdLoo_bounds`.

## References

* A. Gelman, J. Hwang and A. Vehtari, *Understanding predictive information criteria for
  Bayesian models*, Statistics and Computing 24 (2014), 997 to 1016, section 4.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {ι : Type*} [Fintype ι]

/-! ### The model -/

section Model

/-- The **normal mean model**: a data point `z` has density `φ(z; θ, s)`. -/
noncomputable def normalMeanDensity (s : ℝ) : ℝ → ℝ → ℝ := normalDensity (fun θ _ => θ) id s

/-- The **within sum of squares** `S = ∑ᵢ (yᵢ - ȳ)²`. -/
noncomputable def withinSS (y : ι → ℝ) : ℝ := ∑ i, (y i - MetaAnalysis.regMean y) ^ 2

theorem withinSS_nonneg (y : ι → ℝ) : 0 ≤ withinSS y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sum_sub_regMean (y : ι → ℝ) : ∑ i, (y i - MetaAnalysis.regMean y) = 0 := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      MetaAnalysis.regMean, mul_div_cancel₀ _ hn, sub_self]

/-- `∑ᵢ (yᵢ - c)² = S + n (ȳ - c)²`. -/
theorem sum_sq_sub_eq (y : ι → ℝ) (c : ℝ) :
    ∑ i, (y i - c) ^ 2 = withinSS y + Fintype.card ι * (MetaAnalysis.regMean y - c) ^ 2 := by
  have e : ∀ i, (y i - c) ^ 2 = ((y i - MetaAnalysis.regMean y) ^ 2 +
      (2 * (MetaAnalysis.regMean y - c)) * (y i - MetaAnalysis.regMean y)) +
      (MetaAnalysis.regMean y - c) ^ 2 := fun i => by ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sub_regMean,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, withinSS]
  ring

/-- **The log likelihood of the normal mean model**:
`log p(y | θ) = -n log(2π s)/2 - (S + n (ȳ - θ)²)/(2s)`. -/
theorem logLik_normalMeanDensity {s : ℝ} (hs : 0 < s) (y : ι → ℝ) (θ : ℝ) :
    logLik (normalMeanDensity s) y θ = -(Fintype.card ι * Real.log (2 * Real.pi * s)) / 2 -
      (withinSS y + Fintype.card ι * (MetaAnalysis.regMean y - θ) ^ 2) / (2 * s) := by
  simp only [logLik, normalMeanDensity, normalDensity, id]
  simp_rw [log_gaussianPDFReal hs]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div Finset.univ (fun i => (y i - θ) ^ 2),
    sum_sq_sub_eq]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **The sample mean maximizes the likelihood of the normal mean model.** -/
theorem isMaxOn_logLik_regMean {s : ℝ} (hs : 0 < s) (y : ι → ℝ) :
    IsMaxOn (logLik (normalMeanDensity s) y) Set.univ (MetaAnalysis.regMean y) := by
  refine isMaxOn_iff.2 fun θ _ => ?_
  rw [logLik_normalMeanDensity hs, logLik_normalMeanDensity hs, sub_self]
  have : 0 ≤ (Fintype.card ι : ℝ) * (MetaAnalysis.regMean y - θ) ^ 2 := by positivity
  have h2 : (withinSS y + Fintype.card ι * (0 : ℝ) ^ 2) / (2 * s) ≤
      (withinSS y + Fintype.card ι * (MetaAnalysis.regMean y - θ) ^ 2) / (2 * s) :=
    div_le_div_of_nonneg_right (by simp [this]) (by positivity)
  linarith

end Model

/-! ### A normal posterior -/

section General

variable {s c v : ℝ} (hs : 0 < s) (hv : 0 ≤ v) (y : ι → ℝ)
include hs hv

/-- **`lppd` of the normal mean model under the posterior `N(c, v)`**. -/
theorem lppd_normalMean :
    lppd (gaussianReal c v.toNNReal) (normalMeanDensity s) y =
      -(Fintype.card ι * Real.log (2 * Real.pi * (s + v))) / 2 -
        (withinSS y + Fintype.card ι * (MetaAnalysis.regMean y - c) ^ 2) / (2 * (s + v)) := by
  rw [normalMeanDensity, lppd_normalDensity (m := fun _ => c) (v := fun _ => v) hs
    (fun _ => measurable_id) (fun _ => hv) (fun _ => Measure.map_id'),
    Finset.sum_sub_distrib]
  simp only [id]
  rw [← Finset.sum_div Finset.univ (fun i => (y i - c) ^ 2), sum_sq_sub_eq]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **`p_WAIC1` of the normal mean model under the posterior `N(c, v)`**. -/
theorem pWaic1_normalMean :
    pWaic1 (gaussianReal c v.toNNReal) (normalMeanDensity s) y =
      Fintype.card ι * (v / s - Real.log (1 + v / s)) +
        v * (withinSS y + Fintype.card ι * (MetaAnalysis.regMean y - c) ^ 2) /
          (s * (s + v)) := by
  rw [normalMeanDensity, pWaic1_normalDensity (m := fun _ => c) (v := fun _ => v) hs
    (fun _ => measurable_id) (fun _ => hv) (fun _ => Measure.map_id')]
  have e : ∀ i, v / s - Real.log (1 + v / s) + v * (id (y i) - c) ^ 2 / (s * (s + v)) =
      (v / s - Real.log (1 + v / s)) + (v / (s * (s + v))) * (y i - c) ^ 2 := fun i => by
    simp only [id]; ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_sq_sub_eq]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **`p_WAIC2` of the normal mean model under the posterior `N(c, v)`**. -/
theorem pWaic2_normalMean :
    pWaic2 (gaussianReal c v.toNNReal) (normalMeanDensity s) y =
      Fintype.card ι * v ^ 2 / (2 * s ^ 2) +
        v * (withinSS y + Fintype.card ι * (MetaAnalysis.regMean y - c) ^ 2) / s ^ 2 := by
  rw [normalMeanDensity, pWaic2_normalDensity (m := fun _ => c) (v := fun _ => v) hs
    (fun _ => measurable_id) (fun _ => hv) (fun _ => Measure.map_id')]
  have e : ∀ i, v ^ 2 / (2 * s ^ 2) + v * (id (y i) - c) ^ 2 / s ^ 2 =
      v ^ 2 / (2 * s ^ 2) + (v / s ^ 2) * (y i - c) ^ 2 := fun i => by
    simp only [id]; ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_sq_sub_eq]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **`p_DIC` of the normal mean model under the posterior `N(c, v)`**, at the posterior mean
`θ̂ = c`: `p_DIC = n v/s`. -/
theorem pDic_normalMean :
    pDic (gaussianReal c v.toNNReal) (normalMeanDensity s) y c = Fintype.card ι * v / s := by
  rw [normalMeanDensity, pDic_normalDensity (m := fun _ => c) (v := fun _ => v) hs
    (fun _ => measurable_id) (fun _ => hv) (fun _ => Measure.map_id') (fun _ => rfl)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **The variance form of `p_DIC` in the normal mean model under the posterior `N(c, v)`**:
`2 Var log p(y | θ) = n² (v² + 2 v (ȳ - c)²)/s²`. -/
theorem pDicAlt_normalMean :
    pDicAlt (gaussianReal c v.toNNReal) (normalMeanDensity s) y =
      (Fintype.card ι : ℝ) ^ 2 * (v ^ 2 + 2 * v * (MetaAnalysis.regMean y - c) ^ 2) / s ^ 2 := by
  have e : logLik (normalMeanDensity s) y = fun θ =>
      (-(Fintype.card ι * Real.log (2 * Real.pi * s)) / 2 - withinSS y / (2 * s)) +
        (-(Fintype.card ι / (2 * s))) * (MetaAnalysis.regMean y - θ) ^ 2 := by
    funext θ
    rw [logLik_normalMeanDensity hs]
    ring
  rw [pDicAlt, e, variance_const_add (by fun_prop), variance_const_mul,
    variance_sq_sub_gaussianReal _ _ hv]
  field_simp
  ring

end General

/-! ### The flat prior -/

section Flat

/-- The **posterior of the normal mean under a flat prior**, `N(ȳ, s/n)`. -/
noncomputable def flatMeanPosterior (s : ℝ) (y : ι → ℝ) : Measure ℝ :=
  gaussianReal (MetaAnalysis.regMean y) (s / Fintype.card ι).toNNReal

instance (s : ℝ) (y : ι → ℝ) : IsProbabilityMeasure (flatMeanPosterior s y) := by
  unfold flatMeanPosterior; infer_instance

variable [Nonempty ι] {s : ℝ} (hs : 0 < s) (y : ι → ℝ)
include hs

omit hs in
theorem card_pos_real : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos

theorem flat_var_nonneg : 0 ≤ s / Fintype.card ι := by
  have := card_pos_real (ι := ι)
  positivity

/-- **`lppd` under the flat prior**:
`lppd = -n log(2π s)/2 - (n/2) log(1 + 1/n) - n S/(2 s (n + 1))`. -/
theorem lppd_flatMeanPosterior :
    lppd (flatMeanPosterior s y) (normalMeanDensity s) y =
      -(Fintype.card ι * Real.log (2 * Real.pi * s)) / 2 -
        Fintype.card ι * Real.log (1 + 1 / Fintype.card ι) / 2 -
          Fintype.card ι * withinSS y / (2 * s * (Fintype.card ι + 1)) := by
  have hn := card_pos_real (ι := ι)
  rw [flatMeanPosterior, lppd_normalMean hs (flat_var_nonneg hs) y, sub_self]
  have h1 : Real.log (2 * Real.pi * (s + s / Fintype.card ι)) =
      Real.log (2 * Real.pi * s) + Real.log (1 + 1 / Fintype.card ι) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [h1]
  field_simp
  ring

/-- **`p_WAIC1` under the flat prior**: `p_WAIC1 = 1 - n log(1 + 1/n) + S/(s (n + 1))`. -/
theorem pWaic1_flatMeanPosterior :
    pWaic1 (flatMeanPosterior s y) (normalMeanDensity s) y =
      1 - Fintype.card ι * Real.log (1 + 1 / Fintype.card ι) +
        withinSS y / (s * (Fintype.card ι + 1)) := by
  have hn := card_pos_real (ι := ι)
  rw [flatMeanPosterior, pWaic1_normalMean hs (flat_var_nonneg hs) y, sub_self]
  have h1 : s / Fintype.card ι / s = 1 / Fintype.card ι := by field_simp
  rw [h1]
  field_simp
  ring

/-- **`p_WAIC2` under the flat prior**: `p_WAIC2 = 1/(2n) + S/(s n)`. -/
theorem pWaic2_flatMeanPosterior :
    pWaic2 (flatMeanPosterior s y) (normalMeanDensity s) y =
      1 / (2 * Fintype.card ι) + withinSS y / (s * Fintype.card ι) := by
  have hn := card_pos_real (ι := ι)
  rw [flatMeanPosterior, pWaic2_normalMean hs (flat_var_nonneg hs) y, sub_self]
  field_simp
  ring

/-- **`p_DIC` under the flat prior** is `1`. -/
theorem pDic_flatMeanPosterior :
    pDic (flatMeanPosterior s y) (normalMeanDensity s) y (MetaAnalysis.regMean y) = 1 := by
  have hn := card_pos_real (ι := ι)
  rw [flatMeanPosterior, pDic_normalMean hs (flat_var_nonneg hs) y]
  field_simp

/-- **The variance form of `p_DIC` under the flat prior** is `1`. -/
theorem pDicAlt_flatMeanPosterior :
    pDicAlt (flatMeanPosterior s y) (normalMeanDensity s) y = 1 := by
  have hn := card_pos_real (ι := ι)
  rw [flatMeanPosterior, pDicAlt_normalMean hs (flat_var_nonneg hs) y, sub_self]
  field_simp
  ring

/-- **`lppd` minus the maximized log likelihood under the flat prior**:
`lppd - log p(y | ȳ) = -(n/2) log(1 + 1/n) + S/(2 s (n + 1))`. -/
theorem lppd_sub_logLik_flatMeanPosterior :
    lppd (flatMeanPosterior s y) (normalMeanDensity s) y -
        logLik (normalMeanDensity s) y (MetaAnalysis.regMean y) =
      -(Fintype.card ι * Real.log (1 + 1 / Fintype.card ι)) / 2 +
        withinSS y / (2 * s * (Fintype.card ι + 1)) := by
  have hn := card_pos_real (ι := ι)
  rw [lppd_flatMeanPosterior hs, logLik_normalMeanDensity hs, sub_self]
  field_simp
  ring

/-- **`p_WAIC1` minus `p_DIC` under the flat prior**:
`p_WAIC1 - p_DIC = -n log(1 + 1/n) + S/(s (n + 1))`. -/
theorem pWaic1_sub_pDic_flatMeanPosterior :
    pWaic1 (flatMeanPosterior s y) (normalMeanDensity s) y -
        pDic (flatMeanPosterior s y) (normalMeanDensity s) y (MetaAnalysis.regMean y) =
      -(Fintype.card ι * Real.log (1 + 1 / Fintype.card ι)) +
        withinSS y / (s * (Fintype.card ι + 1)) := by
  rw [pWaic1_flatMeanPosterior hs, pDic_flatMeanPosterior hs]
  ring

end Flat

/-! ### The conjugate prior -/

section Conjugate

/-- The **posterior of the normal mean under the prior `N(μ₀, s/m)`**,
`N((m μ₀ + n ȳ)/(m + n), s/(m + n))`. With `m = 0` it is the flat posterior. -/
noncomputable def conjugateMeanPosterior (s m μ0 : ℝ) (y : ι → ℝ) : Measure ℝ :=
  gaussianReal ((m * μ0 + Fintype.card ι * MetaAnalysis.regMean y) / (m + Fintype.card ι))
    (s / (m + Fintype.card ι)).toNNReal

theorem conjugateMeanPosterior_zero [Nonempty ι] (s μ0 : ℝ) (y : ι → ℝ) :
    conjugateMeanPosterior s 0 μ0 y = flatMeanPosterior s y := by
  have hn := card_pos_real (ι := ι)
  simp only [conjugateMeanPosterior, flatMeanPosterior, zero_mul, zero_add]
  rw [mul_div_cancel_left₀ _ hn.ne']

/-- **For almost every sample the posterior of the i.i.d. normal model with prior
`N(θ₀, σ₀²)` is `conjugateMeanPosterior` with `s = σ²` and `m = σ²/σ₀²`.** -/
theorem posterior_iidNormal_eq_conjugateMeanPosterior [Nonempty ι] {θ0 σ02 σ2 : ℝ}
    (hσ0 : 0 < σ02) (hσ : 0 < σ2) :
    ∀ᵐ y ∂(MetaAnalysis.commonEffectKernel (fun _ : ι => σ2) ∘ₘ gaussianReal θ0 σ02.toNNReal),
      ProbabilityTheory.posterior (MetaAnalysis.commonEffectKernel fun _ : ι => σ2)
          (gaussianReal θ0 σ02.toNNReal) y =
        conjugateMeanPosterior σ2 (σ2 / σ02) θ0 y := by
  filter_upwards [MetaAnalysis.posterior_iidNormal (ι := ι) (θ0 := θ0) hσ0 hσ] with y hy
  rw [hy, conjugateMeanPosterior, MetaAnalysis.priorWeight]
  have hn := card_pos_real (ι := ι)
  congr 2
  · field_simp
    ring
  · field_simp

variable [Nonempty ι] {s m : ℝ} (hs : 0 < s) (hm : 0 ≤ m) (μ0 : ℝ) (y : ι → ℝ)
include hs hm

omit hs in
theorem conj_den_pos : 0 < m + Fintype.card ι := by
  have := card_pos_real (ι := ι)
  linarith

theorem conj_var_nonneg : 0 ≤ s / (m + Fintype.card ι) :=
  div_nonneg hs.le (conj_den_pos hm).le

omit hs in
theorem regMean_sub_conj_center :
    MetaAnalysis.regMean y - (m * μ0 + Fintype.card ι * MetaAnalysis.regMean y) /
        (m + Fintype.card ι) =
      m * (MetaAnalysis.regMean y - μ0) / (m + Fintype.card ι) := by
  have := card_pos_real (ι := ι)
  have h : m + Fintype.card ι ≠ 0 := by linarith
  field_simp
  ring

/-- **`p_DIC` under the conjugate prior**: `p_DIC = n/(m + n)`. -/
theorem pDic_conjugateMeanPosterior :
    pDic (conjugateMeanPosterior s m μ0 y) (normalMeanDensity s) y
        ((m * μ0 + Fintype.card ι * MetaAnalysis.regMean y) / (m + Fintype.card ι)) =
      Fintype.card ι / (m + Fintype.card ι) := by
  have := conj_den_pos (ι := ι) hm
  rw [conjugateMeanPosterior, pDic_normalMean hs (conj_var_nonneg hs hm) y]
  field_simp

/-- **`p_WAIC2` under the conjugate prior**:
`p_WAIC2 = n/(2 (m + n)²) + (S + n m² (ȳ - μ₀)²/(m + n)²)/(s (m + n))`. -/
theorem pWaic2_conjugateMeanPosterior :
    pWaic2 (conjugateMeanPosterior s m μ0 y) (normalMeanDensity s) y =
      Fintype.card ι / (2 * (m + Fintype.card ι) ^ 2) +
        (withinSS y + Fintype.card ι * m ^ 2 * (MetaAnalysis.regMean y - μ0) ^ 2 /
          (m + Fintype.card ι) ^ 2) / (s * (m + Fintype.card ι)) := by
  have := conj_den_pos (ι := ι) hm
  rw [conjugateMeanPosterior, pWaic2_normalMean hs (conj_var_nonneg hs hm) y,
    regMean_sub_conj_center hm]
  field_simp

/-- **`p_WAIC1` under the conjugate prior**: `p_WAIC1 = n/(m + n) - n log(1 + 1/(m + n)) +
(S + n m² (ȳ - μ₀)²/(m + n)²)/(s (m + n + 1))`. -/
theorem pWaic1_conjugateMeanPosterior :
    pWaic1 (conjugateMeanPosterior s m μ0 y) (normalMeanDensity s) y =
      Fintype.card ι / (m + Fintype.card ι) -
        Fintype.card ι * Real.log (1 + 1 / (m + Fintype.card ι)) +
        (withinSS y + Fintype.card ι * m ^ 2 * (MetaAnalysis.regMean y - μ0) ^ 2 /
          (m + Fintype.card ι) ^ 2) / (s * (m + Fintype.card ι + 1)) := by
  have := conj_den_pos (ι := ι) hm
  rw [conjugateMeanPosterior, pWaic1_normalMean hs (conj_var_nonneg hs hm) y,
    regMean_sub_conj_center hm]
  have h1 : s / (m + Fintype.card ι) / s = 1 / (m + Fintype.card ι) := by field_simp
  rw [h1]
  field_simp

/-- **`lppd` under the conjugate prior**: `lppd = -n log(2π s (m + n + 1)/(m + n))/2 -
(m + n) (S + n m² (ȳ - μ₀)²/(m + n)²)/(2 s (m + n + 1))`. -/
theorem lppd_conjugateMeanPosterior :
    lppd (conjugateMeanPosterior s m μ0 y) (normalMeanDensity s) y =
      -(Fintype.card ι * Real.log (2 * Real.pi * s * (m + Fintype.card ι + 1) /
          (m + Fintype.card ι))) / 2 -
        (m + Fintype.card ι) * (withinSS y + Fintype.card ι * m ^ 2 *
          (MetaAnalysis.regMean y - μ0) ^ 2 / (m + Fintype.card ι) ^ 2) /
          (2 * s * (m + Fintype.card ι + 1)) := by
  have := conj_den_pos (ι := ι) hm
  rw [conjugateMeanPosterior, lppd_normalMean hs (conj_var_nonneg hs hm) y,
    regMean_sub_conj_center hm]
  have h1 : 2 * Real.pi * (s + s / (m + Fintype.card ι)) =
      2 * Real.pi * s * (m + Fintype.card ι + 1) / (m + Fintype.card ι) := by
    field_simp
  rw [h1]
  field_simp

end Conjugate

section ConjugateLimit

variable [Nonempty ι] {s : ℝ} (hs : 0 < s) (μ0 : ℝ) (y : ι → ℝ)
include hs

omit [Nonempty ι] hs in
theorem tendsto_inv_add_card' :
    Tendsto (fun m : ℝ => 1 / (m + Fintype.card ι)) atTop (𝓝 0) := by
  have := (tendsto_atTop_add_const_right atTop (Fintype.card ι : ℝ) tendsto_id).inv_tendsto_atTop
  refine this.congr fun m => ?_
  simp [one_div]

omit hs in
/-- `m²/(m + n)² ≤ 1` for `m ≥ 0`. -/
theorem sq_div_sq_add_card_le {m : ℝ} (hm : 0 ≤ m) :
    m ^ 2 / (m + Fintype.card ι) ^ 2 ≤ 1 := by
  have := card_pos_real (ι := ι)
  rw [div_le_one (by positivity)]
  nlinarith

/-- **As the prior precision grows, `p_DIC`, `p_WAIC1` and `p_WAIC2` tend to `0`** under the
conjugate prior. -/
theorem tendsto_conjugateMeanPosterior :
    Tendsto (fun m => pDic (conjugateMeanPosterior s m μ0 y) (normalMeanDensity s) y
        ((m * μ0 + Fintype.card ι * MetaAnalysis.regMean y) / (m + Fintype.card ι)))
        atTop (𝓝 0) ∧
      Tendsto (fun m => pWaic1 (conjugateMeanPosterior s m μ0 y) (normalMeanDensity s) y)
        atTop (𝓝 0) ∧
      Tendsto (fun m => pWaic2 (conjugateMeanPosterior s m μ0 y) (normalMeanDensity s) y)
        atTop (𝓝 0) := by
  have hn := card_pos_real (ι := ι)
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  set d : ℝ := (MetaAnalysis.regMean y - μ0) ^ 2
  have t : Tendsto (fun m : ℝ => 1 / (m + n)) atTop (𝓝 0) := tendsto_inv_add_card' (ι := ι)
  have hB : ∀ᶠ m : ℝ in atTop, 0 ≤ m := eventually_ge_atTop 0
  have bnd : Tendsto (fun m : ℝ => (withinSS y + n * m ^ 2 * d / (m + n) ^ 2) *
      (1 / (m + n))) atTop (𝓝 0) := by
    have hle : ∀ᶠ m : ℝ in atTop, ‖(withinSS y + n * m ^ 2 * d / (m + n) ^ 2) *
        (1 / (m + n))‖ ≤ (withinSS y + n * d) * ‖1 / (m + n)‖ := by
      filter_upwards [hB] with m hm
      have h0 : 0 < m + n := by linarith
      have hq : m ^ 2 / (m + n) ^ 2 ≤ 1 := sq_div_sq_add_card_le (ι := ι) hm
      have hd : 0 ≤ d := sq_nonneg _
      have hS := withinSS_nonneg y
      have e : n * m ^ 2 * d / (m + n) ^ 2 = n * d * (m ^ 2 / (m + n) ^ 2) := by ring
      have hq0 : 0 ≤ m ^ 2 / (m + n) ^ 2 := by positivity
      rw [norm_mul, e, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [mul_le_mul_of_nonneg_left hq (mul_nonneg hn.le hd)]) (norm_nonneg _)
    refine squeeze_zero_norm' hle ?_
    simpa using (t.norm).const_mul (withinSS y + n * d)
  refine ⟨?_, ?_, ?_⟩
  · have t0 := t.const_mul n
    rw [mul_zero] at t0
    refine t0.congr' ?_
    filter_upwards [hB] with m hm
    rw [pDic_conjugateMeanPosterior hs hm]
    simp only [← hn_def]
    ring
  · have tl : Tendsto (fun m : ℝ => Real.log (1 + 1 / (m + n))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℝ => 1 + 1 / (m + n)) atTop (𝓝 1) := by
        simpa using t.const_add (1 : ℝ)
      have := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      rw [Real.log_one] at this
      exact this
    have t1 : Tendsto (fun m : ℝ => 1 / (m + n + 1)) atTop (𝓝 0) := by
      have := ((tendsto_atTop_add_const_right atTop n tendsto_id).atTop_add
          (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop
      refine this.congr fun m => ?_
      simp [one_div]
    have bnd1 : Tendsto (fun m : ℝ => (withinSS y + n * m ^ 2 * d / (m + n) ^ 2) /
        (s * (m + n + 1))) atTop (𝓝 0) := by
      have hle : ∀ᶠ m : ℝ in atTop, ‖(withinSS y + n * m ^ 2 * d / (m + n) ^ 2) /
          (s * (m + n + 1))‖ ≤ ((withinSS y + n * d) / s) * ‖1 / (m + n + 1)‖ := by
        filter_upwards [hB] with m hm
        have h0 : 0 < m + n + 1 := by linarith
        have hq : m ^ 2 / (m + n) ^ 2 ≤ 1 := sq_div_sq_add_card_le (ι := ι) hm
        have hq0 : 0 ≤ m ^ 2 / (m + n) ^ 2 := by positivity
        have hd : 0 ≤ d := sq_nonneg _
        have hS := withinSS_nonneg y
        have e : n * m ^ 2 * d / (m + n) ^ 2 = n * d * (m ^ 2 / (m + n) ^ 2) := by ring
        rw [e, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        rw [div_mul_div_comm, mul_one, div_le_div_iff_of_pos_right (by positivity)]
        nlinarith [mul_nonneg hn.le hd]
      refine squeeze_zero_norm' hle ?_
      simpa using (t1.norm).const_mul ((withinSS y + n * d) / s)
    have := ((t.const_mul n).sub (tl.const_mul n)).add bnd1
    simp only [mul_zero, sub_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [hB] with m hm
    rw [pWaic1_conjugateMeanPosterior hs hm]
    simp only [← hn_def]
    ring
  · have t2 : Tendsto (fun m : ℝ => n / 2 * (1 / (m + n)) ^ 2) atTop (𝓝 0) := by
      simpa using (t.pow 2).const_mul (n / 2)
    have := t2.add (bnd.div_const s)
    simp only [zero_div, add_zero] at this
    refine this.congr' ?_
    filter_upwards [hB] with m hm
    rw [pWaic2_conjugateMeanPosterior hs hm]
    simp only [← hn_def]
    have h0 : 0 < m + n := by linarith
    field_simp
    ring

end ConjugateLimit

end NetworkMetaAnalysis

end CausalInference
