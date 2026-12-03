/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.PredictiveCriterionCompletion

/-!
# Leave one out cross validation in the normal mean model with a conjugate prior

Data `y₁, …, yₙ`, `n ≥ 2`, density `φ(yᵢ; θ, s)`, prior `N(μ₀, s/m)` with `m ≥ 0`. The posterior
without `yᵢ` is `conjugateMeanPosterior` of the sample `(yⱼ)_{j ≠ i}` (`conjLooPosterior`); with
`m = 0` it is the flat posterior `looMeanPosterior` (`conjLooPosterior_zero`). For almost every
sample it is the posterior of the i.i.d. normal model of the remaining observations
(`posterior_iidNormal_eq_conjugateMeanPosterior`).

* `yᵢ - c₋ᵢ = (m + n)/(m + n - 1) (yᵢ - c)`, where `c₋ᵢ` and `c = (m μ₀ + n ȳ)/(m + n)` are the
  posterior means without and with `yᵢ` (`sub_conjLooCenter`).
* **Closed form**: `lppd_loo = -n log(2π s)/2 + (n/2) log(1 - 1/(m + n)) -
  (m + n)/(2 s (m + n - 1)) (S + n m² (ȳ - μ₀)²/(m + n)²)` (`lppdLoo_conjLooPosterior`).
* **Limit of a dominating prior**: as `m → ∞`, `lppd_loo → log p(y | μ₀)`
  (`tendsto_lppdLoo_conjLooPosterior`).

## References

* A. Gelman, J. Hwang and A. Vehtari, *Understanding predictive information criteria for
  Bayesian models*, Statistics and Computing 24 (2014), 997 to 1016.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **conjugate posterior without observation `i`**: `conjugateMeanPosterior` of the sample
`(yⱼ)_{j ≠ i}`. -/
noncomputable def conjLooPosterior (s m μ0 : ℝ) (y : ι → ℝ) (i : ι) : Measure ℝ :=
  conjugateMeanPosterior s m μ0 (fun j : {j // j ≠ i} => y j)

/-- The subsample without `i` has `n - 1` observations. -/
theorem card_subtype_ne_real (i : ι) :
    (Fintype.card {j // j ≠ i} : ℝ) = Fintype.card ι - 1 := by
  have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have h : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [h, Nat.cast_sub h1, Nat.cast_one]

/-- The mean of the subsample without `i` is `looMean y i`. -/
theorem regMean_subtype_ne (hn : 2 ≤ Fintype.card ι) (y : ι → ℝ) (i : ι) :
    MetaAnalysis.regMean (fun j : {j // j ≠ i} => y j) = looMean y i := by
  have h1 := (card_sub_one_pos hn).ne'
  rw [MetaAnalysis.regMean, looMean, card_subtype_ne_real,
    Fintype.sum_eq_add_sum_subtype_ne y i, div_left_inj₀ h1]
  ring

/-- **With a flat prior the conjugate leave one out posterior is `looMeanPosterior`.** -/
theorem conjLooPosterior_zero (hn : 2 ≤ Fintype.card ι) (s μ0 : ℝ) (y : ι → ℝ) (i : ι) :
    conjLooPosterior s 0 μ0 y i = looMeanPosterior s y i := by
  have : Nonempty {j // j ≠ i} := by
    rw [← Fintype.card_pos_iff, ← Nat.cast_pos (α := ℝ), card_subtype_ne_real]
    exact card_sub_one_pos hn
  rw [conjLooPosterior, conjugateMeanPosterior_zero, flatMeanPosterior, looMeanPosterior,
    regMean_subtype_ne hn, card_subtype_ne_real]

variable {s m : ℝ} (hs : 0 < s) (hm : 0 ≤ m) (hn : 2 ≤ Fintype.card ι) (μ0 : ℝ) (y : ι → ℝ)

omit [DecidableEq ι] in
include hm hn in
lemma conj_loo_den_pos : 0 < m + Fintype.card ι - 1 := by
  have := card_sub_one_pos hn
  linarith

omit [DecidableEq ι] in
include hm hn in
/-- `yᵢ - c₋ᵢ = (m + n)/(m + n - 1) (yᵢ - c)`, with `c₋ᵢ` the mean of `conjLooPosterior` and
`c = (m μ₀ + n ȳ)/(m + n)`. -/
theorem sub_conjLooCenter (i : ι) :
    y i - (m * μ0 + (Fintype.card ι - 1) * looMean y i) / (m + (Fintype.card ι - 1)) =
      (m + Fintype.card ι) / (m + Fintype.card ι - 1) *
        (y i - (m * μ0 + Fintype.card ι * MetaAnalysis.regMean y) / (m + Fintype.card ι)) := by
  have h1 := card_sub_one_pos hn
  have hd := conj_loo_den_pos hm hn
  have hN : (0 : ℝ) < Fintype.card ι := by linarith
  have hA : (0 : ℝ) < m + Fintype.card ι := by linarith
  have hl : (Fintype.card ι - 1) * looMean y i =
      Fintype.card ι * MetaAnalysis.regMean y - y i := by
    rw [looMean, MetaAnalysis.regMean]
    field_simp
  rw [hl, show m + ((Fintype.card ι : ℝ) - 1) = m + Fintype.card ι - 1 by ring]
  field_simp
  ring

include hs hm hn

/-- **The leave one out `lppd` under the conjugate prior**:
`lppd_loo = -n log(2π s)/2 + (n/2) log(1 - 1/(m + n)) -
(m + n)/(2 s (m + n - 1)) (S + n m² (ȳ - μ₀)²/(m + n)²)`. -/
theorem lppdLoo_conjLooPosterior :
    lppdLoo (conjLooPosterior s m μ0 y) (normalMeanDensity s) y =
      -(Fintype.card ι * Real.log (2 * Real.pi * s)) / 2 +
        Fintype.card ι * Real.log (1 - 1 / (m + Fintype.card ι)) / 2 -
        (m + Fintype.card ι) / (2 * s * (m + Fintype.card ι - 1)) *
          (withinSS y + Fintype.card ι * m ^ 2 * (MetaAnalysis.regMean y - μ0) ^ 2 /
            (m + Fintype.card ι) ^ 2) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have h1 := card_sub_one_pos hn
  have hd := conj_loo_den_pos hm hn
  have hN : (0 : ℝ) < Fintype.card ι := by linarith
  have hA : (0 : ℝ) < m + Fintype.card ι := by linarith
  set N : ℝ := (Fintype.card ι : ℝ)
  set c := (m * μ0 + N * MetaAnalysis.regMean y) / (m + N)
  have hv : 0 ≤ s / (m + (N - 1)) := div_nonneg hs.le (by linarith)
  have hsv : 0 < s + s / (m + (N - 1)) := by positivity
  have hvar : s + s / (m + (N - 1)) = s * (m + N) / (m + N - 1) := by
    field_simp
    ring
  have hlog : Real.log (2 * Real.pi * (s * (m + N) / (m + N - 1))) =
      Real.log (2 * Real.pi * s) - Real.log (1 - 1 / (m + N)) := by
    have e : 2 * Real.pi * (s * (m + N) / (m + N - 1)) = (2 * Real.pi * s) / (1 - 1 / (m + N)) := by
      field_simp
    have hpos : 0 < 1 - 1 / (m + N) := by
      rw [sub_pos, div_lt_one hA]; linarith
    rw [e, Real.log_div (by positivity) hpos.ne']
  have hpt : ∀ i, Real.log (predictiveDensity (conjLooPosterior s m μ0 y i) (normalMeanDensity s)
      (y i)) = -Real.log (2 * Real.pi * s) / 2 + Real.log (1 - 1 / (m + N)) / 2 -
        (m + N) / (2 * s * (m + N - 1)) * (y i - c) ^ 2 := by
    intro i
    rw [conjLooPosterior, conjugateMeanPosterior, regMean_subtype_ne hn, card_subtype_ne_real,
      normalMeanDensity, predictiveDensity_normalDensity hs measurable_id hv Measure.map_id',
      log_gaussianPDFReal hsv]
    simp only [id]
    rw [hvar, hlog, show (y i - (m * μ0 + (N - 1) * looMean y i) / (m + (N - 1))) ^ 2 =
      ((m + N) / (m + N - 1)) ^ 2 * (y i - c) ^ 2 by rw [sub_conjLooCenter hm hn]; ring]
    field_simp
    ring
  rw [lppdLoo]
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sq_sub_eq, regMean_sub_conj_center hm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

omit hm in
/-- **The dominating prior limit**: as `m → ∞`, the leave one out `lppd` under the prior
`N(μ₀, s/m)` tends to the log likelihood at `μ₀`,
`log p(y | μ₀) = -n log(2π s)/2 - (S + n (ȳ - μ₀)²)/(2s)`. -/
theorem tendsto_lppdLoo_conjLooPosterior :
    Tendsto (fun m => lppdLoo (conjLooPosterior s m μ0 y) (normalMeanDensity s) y) atTop
      (𝓝 (logLik (normalMeanDensity s) y μ0)) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have h1 := card_sub_one_pos hn
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN : 0 < N := by linarith
  set d := MetaAnalysis.regMean y - μ0
  let F : ℝ → ℝ := fun t => -(N * Real.log (2 * Real.pi * s)) / 2 +
    N * Real.log (1 - t) / 2 - (1 / (1 - t)) / (2 * s) * (withinSS y + N * (1 - N * t) ^ 2 * d ^ 2)
  have hF : ContinuousAt F 0 := by
    have hl : ContinuousAt (fun t : ℝ => Real.log (1 - t)) 0 :=
      (Real.continuousAt_log (by norm_num)).comp (by fun_prop)
    have hi : ContinuousAt (fun t : ℝ => 1 / (1 - t)) 0 :=
      continuousAt_const.div (by fun_prop) (by norm_num)
    exact ((continuousAt_const.add (continuousAt_const.mul hl |>.div_const _)).sub
      ((hi.div_const _).mul (by fun_prop)))
  have hF0 : F 0 = logLik (normalMeanDensity s) y μ0 := by
    simp only [F, sub_zero, Real.log_one, mul_zero, zero_div, add_zero, div_one, mul_zero,
      sub_zero, one_pow, mul_one]
    rw [logLik_normalMeanDensity hs]
    field_simp
    ring
  have ht : Tendsto (fun m : ℝ => 1 / (m + N)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ N tendsto_id)
  rw [← hF0]
  refine (hF.tendsto.comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with m hm
  have hA : 0 < m + N := by linarith
  have hd : 0 < m + N - 1 := by linarith
  have hlt : 1 / (m + N) < 1 := by rw [div_lt_one hA]; linarith
  have h1t : 1 - 1 / (m + N) ≠ 0 := (sub_pos.2 hlt).ne'
  simp only [Function.comp, F]
  rw [lppdLoo_conjLooPosterior hs hm hn, show ((Fintype.card ι : ℕ) : ℝ) = N from rfl]
  have e1 : 1 / (1 - 1 / (m + N)) = (m + N) / (m + N - 1) := by
    field_simp
  have e2 : 1 - N * (1 / (m + N)) = m / (m + N) := by
    field_simp
    ring
  rw [e1, e2]
  field_simp
  ring

end NetworkMetaAnalysis

end CausalInference
