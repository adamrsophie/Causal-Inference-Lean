/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.ProbabilisticMonteCarloFlatCdf
public import CausalInference.BiasAnalysis.ExternalAdjustment
public import CausalInference.Estimation.PosteriorLimitQuantile

/-!
# Examples: a probabilistic bias analysis for an unmeasured binary confounder

A binary confounder with confounder outcome risk ratio `2` and prevalences `0.4` among the
exposed and `0.2` among the unexposed has the bias factor `(2 · 0.4 + 0.6) / (2 · 0.2 + 0.8) = 7/6`
(`ExternalAdjustment.biasFactor`). The analysis places a normal prior with mean `log(7/6)` and
variance `1/100` on the log bias factor `b`, and adjusts the conventional log risk ratio `x` to
`x - b`. The adjusted draws then have the law `N(x - log(7/6), 1/100)`; with random error of
standard error `1/10` on the log scale, `N(x - log(7/6), 1/50)`. The results on adjusted and
random error draws of `ProbabilisticMonteCarlo` are instantiated with their hypotheses
discharged: the normal cdf is strictly increasing, so the quantile function is continuous and
every empirical quantile, the simulation interval and the Monte Carlo mean converge.
`exists_isIIDSample` provides the samples.

The counterexample of `ProbabilisticMonteCarloFlatCdf` is not vacuous either: an i.i.d. sample
with law `(δ₀ + δ₁) / 2` exists, and for it the empirical median converges to no constant.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace CausalInference

namespace BiasAnalysis

namespace ProbabilisticMonteCarlo

namespace Examples

open Distributions ExternalAdjustment

/-- The bias factor of the confounder: `7/6`. -/
example : biasFactor 2 (2 / 5) (1 / 5) = 7 / 6 := by
  norm_num [biasFactor, mixFactor]

/-- The prior of the log bias factor. -/
noncomputable def prior : Measure ℝ :=
  gaussianReal (Real.log (biasFactor 2 (2 / 5) (1 / 5))) (1 / 100)

instance : IsProbabilityMeasure prior := by unfold prior; infer_instance

/-- The adjustment of the conventional log risk ratio `x` by the log bias factor `b`. -/
def adjust (x b : ℝ) : ℝ := x - b

lemma measurable_adjust (x : ℝ) : Measurable (adjust x) := measurable_const_sub x

/-- **The law of the adjusted draws**: `N(x - log(7/6), 1/100)`. -/
lemma map_adjust (x : ℝ) :
    prior.map (adjust x) = gaussianReal (x - Real.log (7 / 6)) (1 / 100) := by
  rw [prior, show adjust x = fun b ↦ x - b from rfl, gaussianReal_map_const_sub]
  norm_num [biasFactor, mixFactor]

/-- With random error of standard error `1/10`, the law is `N(x - log(7/6), 1/50)`. -/
lemma conv_randomError (x : ℝ) :
    (prior.map (adjust x)).conv (gaussianReal 0 ⟨(1 / 10 : ℝ) ^ 2, sq_nonneg _⟩) =
      gaussianReal (x - Real.log (7 / 6)) (1 / 50) := by
  rw [map_adjust]
  have h := gaussianReal_conv_gaussianReal (m₁ := x - Real.log (7 / 6)) (m₂ := 0)
    (v₁ := 1 / 100) (v₂ := 1 / 100)
  convert h using 3
  · congr 1
    apply NNReal.eq
    change (1 / 10 : ℝ) ^ 2 = ((1 / 100 : ℝ≥0) : ℝ)
    push_cast
    norm_num
  all_goals (try ext)
  all_goals norm_num

lemma continuousAt_quantile_gaussian (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) : ContinuousAt (quantile (gaussianReal m v)) p :=
  continuousAt_quantile_of_strictMono _ (PosteriorLimit.cdf_gaussianReal_strictMono m hv) hp

lemma integrable_adjust (x : ℝ) : Integrable (adjust x) prior :=
  (integrable_const x).sub ((memLp_id_gaussianReal 1).integrable le_rfl)

lemma integral_adjust (x : ℝ) : ∫ b, adjust x b ∂prior = x - Real.log (7 / 6) := by
  have hi : Integrable (fun b : ℝ ↦ b) prior := (memLp_id_gaussianReal 1).integrable le_rfl
  simp only [adjust]
  rw [integral_sub (integrable_const x) hi, integral_const, prior, integral_id_gaussianReal]
  norm_num [biasFactor, mixFactor]

/-- The model is not vacuous: i.i.d. draws from the prior and i.i.d. draws from the prior paired
with independent standard normal errors exist. -/
example : (∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω, ∃ B : ℕ → Ω → ℝ,
      IsProbabilityMeasure P ∧ IsIIDSample B P ∧ HasLaw (B 0) prior P) ∧
    (∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω, ∃ W : ℕ → Ω → ℝ × ℝ,
      IsProbabilityMeasure P ∧ IsIIDSample W P ∧
        HasLaw (W 0) (prior.prod (gaussianReal 0 1)) P) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Ω, m, P, B, hP, _, hB, hlaw⟩ := exists_isIIDSample prior
    exact ⟨Ω, m, P, B, hP, hB, hlaw 0⟩
  · obtain ⟨Ω, m, P, W, hP, _, hW, hlaw⟩ := exists_isIIDSample (prior.prod (gaussianReal 0 1))
    exact ⟨Ω, m, P, W, hP, hW, hlaw 0⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Bias adjusted draws**: i.i.d. with law `N(x - log(7/6), 1/100)`; almost surely the
empirical cdf converges uniformly, the empirical median, the `95%` simulation interval and the
Monte Carlo mean converge, the last to `x - log(7/6)`. -/
example {B : ℕ → Ω → ℝ} (hB : IsIIDSample B P) (hπ : HasLaw (B 0) prior P) (x : ℝ) :
    HasLaw (fun ω ↦ adjust x (B 0 ω)) (gaussianReal (x - Real.log (7 / 6)) (1 / 100)) P ∧
    ∀ᵐ ω ∂P,
      TendstoUniformly (fun n t ↦ cdf (empiricalMeasure (fun i ω ↦ adjust x (B i ω)) n ω) t)
        (cdf (gaussianReal (x - Real.log (7 / 6)) (1 / 100))) atTop ∧
      Tendsto (fun n ↦ quantile (empiricalMeasure (fun i ω ↦ adjust x (B i ω)) n ω) (1 / 2))
        atTop (𝓝 (quantile (gaussianReal (x - Real.log (7 / 6)) (1 / 100)) (1 / 2))) ∧
      Tendsto (fun n ↦ (quantile (empiricalMeasure (fun i ω ↦ adjust x (B i ω)) n ω) (0.05 / 2),
        quantile (empiricalMeasure (fun i ω ↦ adjust x (B i ω)) n ω) (1 - 0.05 / 2))) atTop
        (𝓝 (quantile (gaussianReal (x - Real.log (7 / 6)) (1 / 100)) (0.05 / 2),
          quantile (gaussianReal (x - Real.log (7 / 6)) (1 / 100)) (1 - 0.05 / 2))) ∧
      Tendsto (fun n ↦ sampleMean (adjust x) B n ω) atTop (𝓝 (x - Real.log (7 / 6))) := by
  have hv : (1 / 100 : ℝ≥0) ≠ 0 := by norm_num
  obtain ⟨hA, hlaw⟩ := hasLaw_adjusted hB hπ (measurable_adjust x)
  rw [map_adjust] at hlaw
  refine ⟨hlaw, ?_⟩
  have h1 := tendstoUniformly_ae_cdf_adjusted hB hπ (measurable_adjust x)
  have h2 := tendsto_ae_quantile_adjusted hB hπ (measurable_adjust x)
    (p := 1 / 2) ⟨by norm_num, by norm_num⟩
    (by rw [map_adjust]; exact continuousAt_quantile_gaussian _ hv ⟨by norm_num, by norm_num⟩)
  have h3 := tendsto_ae_simulationInterval hA (α := 0.05) ⟨by norm_num, by norm_num⟩
    (by rw [hlaw.map_eq]; exact continuousAt_quantile_gaussian _ hv ⟨by norm_num, by norm_num⟩)
    (by rw [hlaw.map_eq]; exact continuousAt_quantile_gaussian _ hv ⟨by norm_num, by norm_num⟩)
  have h4 := tendsto_ae_mean_adjusted hB hπ (measurable_adjust x) (integrable_adjust x)
  rw [map_adjust] at h1 h2
  rw [hlaw.map_eq] at h3
  rw [integral_adjust] at h4
  filter_upwards [h1, h2, h3, h4] with ω a1 a2 a3 a4
  exact ⟨a1, a2, a3, a4⟩

/-- **With random error** of standard error `1/10`: the draws are i.i.d. with law
`N(x - log(7/6), 1/50)`, and almost surely the empirical cdf converges uniformly, the empirical
median and the Monte Carlo mean converge. -/
example {W : ℕ → Ω → ℝ × ℝ} (hW : IsIIDSample W P)
    (hπ : HasLaw (W 0) (prior.prod (gaussianReal 0 1)) P) (x : ℝ) :
    HasLaw (fun ω ↦ randomErrorDraw adjust x (1 / 10) (W 0 ω))
      (gaussianReal (x - Real.log (7 / 6)) (1 / 50)) P ∧
    ∀ᵐ ω ∂P,
      TendstoUniformly (fun n t ↦ cdf (empiricalMeasure
        (fun i ω ↦ randomErrorDraw adjust x (1 / 10) (W i ω)) n ω) t)
        (cdf (gaussianReal (x - Real.log (7 / 6)) (1 / 50))) atTop ∧
      Tendsto (fun n ↦ quantile (empiricalMeasure
        (fun i ω ↦ randomErrorDraw adjust x (1 / 10) (W i ω)) n ω) (1 / 2))
        atTop (𝓝 (quantile (gaussianReal (x - Real.log (7 / 6)) (1 / 50)) (1 / 2))) ∧
      Tendsto (fun n ↦ sampleMean (randomErrorDraw adjust x (1 / 10)) W n ω) atTop
        (𝓝 (x - Real.log (7 / 6))) := by
  have hv : (1 / 50 : ℝ≥0) ≠ 0 := by norm_num
  obtain ⟨-, hlaw⟩ := hasLaw_randomErrorDraw hW hπ (measurable_adjust x) (1 / 10)
  rw [conv_randomError] at hlaw
  refine ⟨hlaw, ?_⟩
  have h1 := tendstoUniformly_ae_cdf_randomError hW hπ (measurable_adjust x) (1 / 10)
  have h2 := tendsto_ae_quantile_randomError hW hπ (measurable_adjust x) (1 / 10)
    (p := 1 / 2) ⟨by norm_num, by norm_num⟩
    (by rw [conv_randomError]; exact continuousAt_quantile_gaussian _ hv ⟨by norm_num, by norm_num⟩)
  have h3 := tendsto_ae_mean_randomError hW hπ (measurable_adjust x) (integrable_adjust x)
    (1 / 10)
  rw [conv_randomError] at h1 h2
  rw [integral_adjust] at h3
  filter_upwards [h1, h2, h3] with ω a1 a2 a3
  exact ⟨a1, a2, a3⟩

/-- The bracketing bound with `k = 1` and `δ = 0` (no grid points): the two cdfs differ by at
most `1`. -/
example (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ) :
    |ν.real (Iic t) - μ.real (Iic t)| ≤ 1 := by
  have h := abs_measureReal_Iic_sub_le μ ν (k := 1) le_rfl le_rfl
    (by intro j hj; simp at hj; omega) (by intro j hj; simp at hj; omega) t
  simpa using h

/-- **The flat cdf counterexample is not vacuous**: there is an i.i.d. sample with law
`(δ₀ + δ₁) / 2`, its law has a strict crossing failure at the median, and its empirical median
converges neither in probability nor almost surely to `0`, `1/2` or any other constant. -/
example : ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω, ∃ D : ℕ → Ω → ℝ,
    IsProbabilityMeasure P ∧ IsIIDSample D P ∧ HasLaw (D 0) twoPoint P ∧
      ¬ ContinuousAt (quantile twoPoint) (1 / 2) ∧
      ∀ c : ℝ, ¬ TendstoInMeasure P (fun n ω ↦ quantile (empiricalMeasure D n ω) (1 / 2)) atTop
          (fun _ ↦ c) ∧
        ¬ ∀ᵐ ω ∂P, Tendsto (fun n ↦ quantile (empiricalMeasure D n ω) (1 / 2)) atTop (𝓝 c) := by
  obtain ⟨Ω, m, P, D, hP, _, hD, hlaw⟩ := exists_isIIDSample twoPoint
  exact ⟨Ω, m, P, D, hP, hD, hlaw 0, not_continuousAt_quantile_twoPoint, fun c ↦
    ⟨not_tendstoInMeasure_quantile_twoPoint hD (hlaw 0) c,
      not_tendsto_ae_quantile_twoPoint hD (hlaw 0) c⟩⟩

end Examples

end ProbabilisticMonteCarlo

end BiasAnalysis

end CausalInference
