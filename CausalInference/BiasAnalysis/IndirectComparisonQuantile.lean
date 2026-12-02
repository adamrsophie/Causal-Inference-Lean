/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.IndirectComparisonArcsine
public import CausalInference.NetworkMetaAnalysis.ProbitAggregation

/-!
# Rank correlation after quantile transforms of a Gaussian pair

Correlated bias parameters with given margins are simulated by drawing a standard Gaussian pair
`(V, Y)` with correlation `ρ` and setting `X₁ = Q₁(Φ(V))`, `X₂ = Q₂(Φ(Y))`, where `Φ` is the
standard normal distribution function and `Q₁`, `Q₂` are the quantile functions (`quantile`) of
the target laws `μ₁`, `μ₂`. This file proves that when the target distribution functions are
continuous the rank correlation of `(X₁, X₂)` is that of the Gaussian pair, namely
`(6/π) arcsin(ρ/2)`, whatever the margins.

The key fact is that the quantile function of a continuous distribution function is strictly
increasing on `(0, 1)`: it is monotone by the Galois property `quantile_le_iff`, and injective
there because `F(Q(u)) = u` (`cdf_quantile`). Since `Φ` is strictly increasing with values in
`(0, 1)`, the composite `Q ∘ Φ` is strictly increasing on `ℝ`, and `rankCorrelation_comp` applies.

## Main results

* `monotoneOn_quantile`, `strictMonoOn_quantile`: the quantile function is monotone on `(0, 1)`,
  and strictly increasing there when the distribution function is continuous.
* `strictMono_quantile_comp_cdf_gaussian`: `x ↦ Q(Φ(x))` is strictly increasing for a continuous
  distribution function.
* `rankCorrelation_quantile_comp`: for any measurable `X`, `Y` and continuous target
  distribution functions, the rank correlation of `(Q₁(Φ(X)), Q₂(Φ(Y)))` equals that of `(X, Y)`.
* `rankCorrelation_quantile_gaussian_pair`: for the Gaussian pair with correlation `ρ ∈ [-1, 1]`,
  the transformed pair has margins `μ₁`, `μ₂` and rank correlation `(6/π) arcsin(ρ/2)`;
  `rankCorrelation_quantile_gaussian_pair_target`: with `ρ = 2 sin(π ρ_S / 6)` the rank
  correlation is exactly `ρ_S`.
-/

@[expose] public section

namespace CausalInference

namespace BiasAnalysis

namespace IndirectComparisonBias

open MeasureTheory ProbabilityTheory Set Distributions NetworkMetaAnalysis

open scoped Real

/-- **The quantile function is monotone on `(0, 1)`**, for any measure on `ℝ`. -/
theorem monotoneOn_quantile (μ : Measure ℝ) : MonotoneOn (quantile μ) (Ioo 0 1) :=
  fun _ hu _ hv huv => (quantile_le_iff hu _).2 (huv.trans (le_cdf_quantile hv))

/-- **The quantile function of a continuous distribution function is strictly increasing on
`(0, 1)`**: it is monotone, and `F(Q(u)) = u` makes it injective there. -/
theorem strictMonoOn_quantile {μ : Measure ℝ} (hF : Continuous (cdf μ)) :
    StrictMonoOn (quantile μ) (Ioo 0 1) := by
  intro u hu v hv huv
  refine lt_of_le_of_ne (monotoneOn_quantile μ hu hv huv.le) fun h => huv.ne ?_
  rw [← cdf_quantile hu hF, ← cdf_quantile hv hF, h]

/-- **`x ↦ Q(Φ(x))` is strictly increasing** when the target distribution function is
continuous: `Φ` is strictly increasing with values in `(0, 1)`. -/
theorem strictMono_quantile_comp_cdf_gaussian {μ : Measure ℝ} (hF : Continuous (cdf μ)) :
    StrictMono fun x => quantile μ (cdf (gaussianReal 0 1) x) :=
  fun _ _ hxy => strictMonoOn_quantile hF (cdf_gaussianReal_mem_Ioo _)
    (cdf_gaussianReal_mem_Ioo _) (strictMono_cdf_gaussianReal hxy)

/-- **Quantile transforms do not change the rank correlation.** For a probability measure `P`,
measurable `X`, `Y`, and measures `μ₁`, `μ₂` on `ℝ` with continuous distribution functions, the
rank correlation of `(Q₁(Φ(X)), Q₂(Φ(Y)))` equals the rank correlation of `(X, Y)`. -/
theorem rankCorrelation_quantile_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {μ₁ μ₂ : Measure ℝ} (hF₁ : Continuous (cdf μ₁)) (hF₂ : Continuous (cdf μ₂)) :
    rankCorrelation (fun ω => quantile μ₁ (cdf (gaussianReal 0 1) (X ω)))
        (fun ω => quantile μ₂ (cdf (gaussianReal 0 1) (Y ω))) P = rankCorrelation X Y P := by
  have h := rankCorrelation_comp (P := P) hX hY (strictMono_quantile_comp_cdf_gaussian hF₁)
    (strictMono_quantile_comp_cdf_gaussian hF₂)
  simpa only [Function.comp_def] using h

/-- **The rank correlation of a Gaussian pair after quantile transforms.** For independent
standard normals `V`, `W`, `ρ ∈ [-1, 1]`, `Y = ρ V + √(1 - ρ²) W`, and probability measures
`μ₁`, `μ₂` on `ℝ` with continuous distribution functions, the pair `(Q₁(Φ(V)), Q₂(Φ(Y)))` has
margins `μ₁` and `μ₂`, and its rank correlation is `(6/π) arcsin(ρ/2)`, the rank correlation of
the Gaussian pair itself. -/
theorem rankCorrelation_quantile_gaussian_pair {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hF₁ : Continuous (cdf μ₁)) (hF₂ : Continuous (cdf μ₂)) :
    HasLaw (fun p : ℝ × ℝ => quantile μ₁ (cdf (gaussianReal 0 1) p.1)) μ₁ stdNormalPair ∧
      HasLaw (fun p : ℝ × ℝ => quantile μ₂ (cdf (gaussianReal 0 1) (ρ * p.1 + √(1 - ρ ^ 2) * p.2)))
        μ₂ stdNormalPair ∧
      rankCorrelation (fun p : ℝ × ℝ => quantile μ₁ (cdf (gaussianReal 0 1) p.1))
        (fun p => quantile μ₂ (cdf (gaussianReal 0 1) (ρ * p.1 + √(1 - ρ ^ 2) * p.2)))
        stdNormalPair = gaussianRankCorrelation ρ := by
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
  have hs : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  have hY : Measurable fun p : ℝ × ℝ => ρ * p.1 + √(1 - ρ ^ 2) * p.2 := by fun_prop
  have hlawV : HasLaw (fun p : ℝ × ℝ => p.1) (gaussianReal 0 1) stdNormalPair :=
    ⟨measurable_fst.aemeasurable, by simp [stdNormalPair, Measure.map_fst_prod]⟩
  have hlawY : HasLaw (fun p : ℝ × ℝ => ρ * p.1 + √(1 - ρ ^ 2) * p.2) (gaussianReal 0 1)
      stdNormalPair := ⟨hY.aemeasurable, map_pair_gaussian hs⟩
  refine ⟨hasLaw_quantile_cdf_gaussian hlawV μ₁, hasLaw_quantile_cdf_gaussian hlawY μ₂, ?_⟩
  rw [rankCorrelation_quantile_comp measurable_fst hY hF₁ hF₂]
  exact rankCorrelation_gaussian_pair hρ

/-- **Matching a target rank correlation with arbitrary continuous margins.** For a target
`ρ_S ∈ [-1, 1]` and `ρ = 2 sin(π ρ_S / 6)`, the pair `(Q₁(Φ(V)), Q₂(Φ(ρ V + √(1 - ρ²) W)))` has
rank correlation exactly `ρ_S`, for any probability measures `μ₁`, `μ₂` with continuous
distribution functions. -/
theorem rankCorrelation_quantile_gaussian_pair_target {ρS : ℝ} (hρS : ρS ∈ Icc (-1 : ℝ) 1)
    {μ₁ μ₂ : Measure ℝ} (hF₁ : Continuous (cdf μ₁)) (hF₂ : Continuous (cdf μ₂)) :
    let ρ := 2 * Real.sin (π * ρS / 6)
    rankCorrelation (fun p : ℝ × ℝ => quantile μ₁ (cdf (gaussianReal 0 1) p.1))
        (fun p => quantile μ₂ (cdf (gaussianReal 0 1) (ρ * p.1 + √(1 - ρ ^ 2) * p.2)))
        stdNormalPair = ρS := by
  intro ρ
  rw [rankCorrelation_quantile_comp measurable_fst (by fun_prop) hF₁ hF₂]
  exact (rankCorrelation_gaussian_pair_target hρS).2

end IndirectComparisonBias

end BiasAnalysis

end CausalInference
