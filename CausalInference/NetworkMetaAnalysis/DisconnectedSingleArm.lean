/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.IndirectComparison.Unanchored

/-!
# Single arm evidence by aggregate level matching

A single arm study `s` of treatment `k` (or a disconnected trial) is matched to a connected study
`m` on aggregate covariates, and the reference arm of `m` stands in for the absent comparator
(aggregate level matching; Leahy et al. 2019, Thom et al. 2022). In the library terms of the
additive arm model `g(E_j[Y(t)]) = base_j + α_t` (`AdditiveArmModel`), the plug in estimate
`g(E_s[Y(k)]) - g(E_m[Y(r)])` has bias `base_s - base_m`
(`AdditiveArmModel.unanchored_sub`, in the library). This file adds:

* **Covariate decomposition of the bias** (`matching_bias_eq`): if the baselines
  are affine in the aggregate covariates, `base_j = c + ∑ b_i x̄_{j i} + ρ_j`, the bias is
  `∑ b_i (x̄_{s i} - x̄_{m i}) + (ρ_s - ρ_m)`; with matched covariates only `ρ_s - ρ_m` remains
  (`matching_bias_eq_of_matched`), so the plug in estimate is unbiased exactly
  when the absolute effects are constant given the covariates.
* **The matching distance bounds the covariate part** (`matching_bias_le`): if
  every `|b_i| ≤ B`, the bias differs from `ρ_s - ρ_m` by at most `B ∑ |x̄_{s i} - x̄_{m i}|`, the
  distance used to choose the matched study by Leahy et al. (2019).
* **Down weighting the matched evidence** (`omegaPooled`, `integral_omegaPooled_sub`): pooling a
  randomized estimate `d_R` (variance `v_R`) with a matched estimate `d_M` whose variance is
  inflated to `v_M / ω`, as in the hierarchical model of Leahy et al. (2019), gives the bias
  `ω v_R b / (v_M + ω v_R)` when `d_M` has bias `b`. The factor `ω v_R / (v_M + ω v_R)` lies in
  `[0, 1)` (`omegaPooled_weight_mem`), so the pooled bias is at most `|b|`
  (`omegaPooled_bias_abs_le`), and it tends to `0` as `ω → 0` (`tendsto_omegaPooled_bias`).

## Main definitions

* `omegaPooled`.

## Main results

* `matching_bias_eq`, `matching_bias_eq_of_matched`,
  `matching_bias_le`.
* `omegaPooled_eq_precision`, `integral_omegaPooled_sub`, `omegaPooled_weight_mem`,
  `omegaPooled_bias_abs_le`,
  `tendsto_omegaPooled_bias`.

## References

* J. Leahy, H. Thom, J. P. Jansen, E. Gray, A. O'Leary, A. White and C. Walsh, *Incorporating
  single-arm evidence into a network meta-analysis using aggregate level matching: Assessing the
  impact*, Statistics in Medicine (2019).
* H. Thom, J. Leahy and J. P. Jansen, *Network Meta-analysis on Disconnected Evidence Networks
  When Only Aggregate Data Are Available: Modified Methods to Include Disconnected Trials and
  Single-Arm Studies while Minimizing Bias*, Medical Decision Making 42 (2022).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Finset IndirectComparison

variable {J ι 𝒳 : Type*} {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)] {g : ℝ → ℝ}
  {P : ∀ j, Population (Ω j) 𝒳 ι} {base : J → ℝ} {α : ι → ℝ} {r : ι}
  {L : Type*} [Fintype L]

/-- **The bias of aggregate level matching with affine baselines.** If
`base_j = c + ∑_i b_i x̄_{j i} + ρ_j`, then the plug in estimate of `k` against `r` from the arm
of `k` in study `s` and the reference arm of the matched study `m` has bias
`∑_i b_i (x̄_{s i} - x̄_{m i}) + (ρ_s - ρ_m)` for the effect of `k` against `r` in any study. -/
theorem matching_bias_eq (h : AdditiveArmModel g P base α r) {c : ℝ} {b : L → ℝ}
    {x : J → L → ℝ} {ρ : J → ℝ} (hbase : ∀ j, base j = c + ∑ i, b i * x j i + ρ j)
    (s m j : J) (k : ι) :
    g ((P s).armMean k) - g ((P m).armMean r) - (P j).marginalEffect g r k =
      ∑ i, b i * (x s i - x m i) + (ρ s - ρ m) := by
  rw [h.1, h.1, h.marginalEffect_ref, h.2, hbase, hbase]
  simp only [mul_sub, sum_sub_distrib]
  ring

/-- **With matched covariates only the residual baseline difference remains**: if
`x̄_s = x̄_m`, the bias is `ρ_s - ρ_m`, zero exactly when `ρ_s = ρ_m`. -/
theorem matching_bias_eq_of_matched (h : AdditiveArmModel g P base α r) {c : ℝ} {b : L → ℝ}
    {x : J → L → ℝ} {ρ : J → ℝ} (hbase : ∀ j, base j = c + ∑ i, b i * x j i + ρ j)
    {s m : J} (hx : x s = x m) (j : J) (k : ι) :
    g ((P s).armMean k) - g ((P m).armMean r) - (P j).marginalEffect g r k = ρ s - ρ m := by
  rw [matching_bias_eq h hbase s m j k, hx]
  simp

/-- **The matching distance bounds the covariate part of the bias.** If every `|b_i| ≤ B`, the
bias of aggregate level matching differs from `ρ_s - ρ_m` by at most
`B ∑_i |x̄_{s i} - x̄_{m i}|`. -/
theorem matching_bias_le (h : AdditiveArmModel g P base α r) {c B : ℝ} {b : L → ℝ}
    {x : J → L → ℝ} {ρ : J → ℝ} (hbase : ∀ j, base j = c + ∑ i, b i * x j i + ρ j)
    (hB : ∀ i, |b i| ≤ B) (s m j : J) (k : ι) :
    |g ((P s).armMean k) - g ((P m).armMean r) - (P j).marginalEffect g r k - (ρ s - ρ m)| ≤
      B * ∑ i, |x s i - x m i| := by
  rw [matching_bias_eq h hbase s m j k, add_sub_cancel_right, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hB i) (abs_nonneg _)

open MeasureTheory Filter
open scoped Topology

/-- The **down weighted pooled estimate**: the randomized estimate `d_R` of variance `v_R` and the
matched estimate `d_M` of variance inflated to `v_M / ω`, pooled by precision,
`(v_M d_R + ω v_R d_M) / (v_M + ω v_R)`. -/
noncomputable def omegaPooled (vR vM ω dR dM : ℝ) : ℝ := (vM * dR + ω * vR * dM) / (vM + ω * vR)

/-- The down weighted pooled estimate is the precision weighted average with precisions `1/v_R`
and `ω/v_M`. -/
theorem omegaPooled_eq_precision {vR vM ω : ℝ} (hR : 0 < vR) (hM : 0 < vM) (hω : 0 ≤ ω)
    (dR dM : ℝ) :
    omegaPooled vR vM ω dR dM = (dR / vR + ω / vM * dM) / (1 / vR + ω / vM) := by
  have : 0 < vM + ω * vR := by positivity
  unfold omegaPooled
  field_simp

/-- **The bias of down weighted pooling.** If `d_R` and `d_M` are integrable with means `d` and
`d + b`, the pooled estimate has expectation `d + ω v_R b / (v_M + ω v_R)`. -/
theorem integral_omegaPooled_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {vR vM ω : ℝ} (hR : 0 < vR) (hM : 0 < vM) (hω : 0 ≤ ω)
    {dR dM : Ω → ℝ} (hdR : Integrable dR μ) (hdM : Integrable dM μ) {d b : ℝ}
    (ER : ∫ ω', dR ω' ∂μ = d) (EM : ∫ ω', dM ω' ∂μ = d + b) :
    ∫ ω', omegaPooled vR vM ω (dR ω') (dM ω') ∂μ - d = ω * vR * b / (vM + ω * vR) := by
  have hpos : 0 < vM + ω * vR := by positivity
  simp only [omegaPooled, div_eq_mul_inv]
  rw [integral_mul_const, integral_add (hdR.const_mul _) (hdM.const_mul _), integral_const_mul,
    integral_const_mul, ER, EM]
  field_simp
  ring

/-- **The weight of the matched bias lies in `[0, 1)`**. -/
theorem omegaPooled_weight_mem {vR vM ω : ℝ} (hR : 0 < vR) (hM : 0 < vM) (hω : 0 ≤ ω) :
    0 ≤ ω * vR / (vM + ω * vR) ∧ ω * vR / (vM + ω * vR) < 1 := by
  have hpos : 0 < vM + ω * vR := by positivity
  exact ⟨by positivity, (div_lt_one hpos).2 (by linarith)⟩

/-- **The pooled bias is at most the matched bias**: `|ω v_R b / (v_M + ω v_R)| ≤ |b|`. -/
theorem omegaPooled_bias_abs_le {vR vM ω : ℝ} (hR : 0 < vR) (hM : 0 < vM) (hω : 0 ≤ ω) (b : ℝ) :
    |ω * vR * b / (vM + ω * vR)| ≤ |b| := by
  have hpos : 0 < vM + ω * vR := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_mul, abs_of_nonneg (by positivity)]
  nlinarith [abs_nonneg b]

/-- **Vanishing weight removes the bias**: `ω v_R b / (v_M + ω v_R) → 0` as `ω → 0`. -/
theorem tendsto_omegaPooled_bias {vR vM : ℝ} (hM : 0 < vM) (b : ℝ) :
    Tendsto (fun ω => ω * vR * b / (vM + ω * vR)) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (fun ω : ℝ => ω * vR * b / (vM + ω * vR)) 0 :=
    ((continuous_id.mul continuous_const).mul continuous_const).continuousAt.div
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt (by simp [hM.ne'])
  simpa using h.tendsto

end NetworkMetaAnalysis

end CausalInference
