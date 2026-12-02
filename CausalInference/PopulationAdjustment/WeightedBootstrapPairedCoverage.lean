/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedBootstrapPairedLinear

/-!
# Coverage of the bootstrap when the aggregate is resampled too

The unanchored comparison `c₀ - m₀` of a comparator mean `c₀ = E f(B)` with the weighted arm mean
`m₀` of the index trial is estimated by `B̄ₙ - m̂ₙ`. When the comparator records are resampled
together with the index records (the paired sample `O'ᵢ = (Oᵢ, Bcᵢ)`), the bootstrap law of
`T*ₙ = n⁻¹ ∑ᵢ f(B*ᵢ) - m*ₙ` given the data converges to `N(0, σ² + τ²)`, with
`σ² = weightedArmVariance` and `τ² = Var f(B)` (`pairedUnanchored_isBernsteinVonMisesWeak`): the
bootstrap now carries the variance of both samples. The percentile interval
`[q*(α/2), q*(1 - α/2)]` and the basic interval `[2 T̂ₙ - q*(1 - α/2), 2 T̂ₙ - q*(α/2)]`,
`T̂ₙ = B̄ₙ - m̂ₙ`, both cover `c₀ - m₀` with probability tending to `1 - α`
(`tendsto_pairedUnanchored_coverage`).

Every hypothesis is a model primitive: the hypotheses of the asymptotic normality theorem of the
weighted arm mean, measurable i.i.d. samples, `E f(B)² < ∞` and `σ² + τ² > 0`.

## Main results

* `pairedUnanchored_isBernsteinVonMisesWeak`: the conditional limit law `N(0, σ² + τ²)`.
* `tendsto_pairedUnanchored_coverage`: percentile and basic coverage `1 - α`.

## References

* B. Efron (1979), *Bootstrap methods: another look at the jackknife*, Annals of Statistics 7.
* P. J. Bickel and D. A. Freedman (1981), *Some asymptotic theory for the bootstrap*, Annals of
  Statistics 9.
* J. E. Signorovitch and coauthors, PharmacoEconomics 28 (2010).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Matrix Set
open scoped Topology ENNReal

namespace CausalInference

namespace PopulationAdjustment

open PointTreatment Bootstrap PosteriorLimit

variable {𝒳 𝒞 : Type*} {p : ℕ} [MeasurableSpace 𝒳] [MeasurableSpace 𝒞]
  {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
  {O : ℕ → Ω₁ → 𝒳 × Bool × ℝ} {Bc : ℕ → Ω₂ → 𝒞}

/-- **The conditional limit law with a resampled aggregate.** Let `O` (index records under `P₁`)
and `Bc` (comparator records under `P₂`) be measurable i.i.d. samples. Under the hypotheses of
the asymptotic normality theorem of the weighted arm mean in arm `a` and `E f(B)² < ∞`, the
bootstrap laws of `T*ₙ = n⁻¹ ∑ᵢ f(B*ᵢ) - m*ₙ` on the paired sample satisfy the weak Bernstein and
von Mises property with centering `B̄ₙ - m̂ₙ` and limit `N(0, σ² + τ²)`, with
`σ² = weightedArmVariance` and `τ² = Var f(B)`. -/
theorem pairedUnanchored_isBernsteinVonMisesWeak (hOm : ∀ i, Measurable (O i))
    (hO : IsIIDSample O P₁) {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ)
    (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 → δ ≤ (P₁.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)})
    (a : Bool) (hq : 0 < (P₁.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P₁.map (O 0)))
    (hBm : ∀ i, Measurable (Bc i)) (hBc : IsIIDSample Bc P₂) {f : 𝒞 → ℝ} (hf : Measurable f)
    (hf2 : MemLp f 2 (P₂.map (Bc 0))) :
    IsBernsteinVonMisesWeak (P₁.prod P₂)
      (bootstrapLaw (pairedUnanchoredStat φ t a f) (pairedSample O Bc))
      (fun n ω => sampleMean f Bc n ω.2 - sampleBalancedArmMean φ t O a n ω.1)
      (gaussianReal 0
        (weightedArmVariance (P₁.map (O 0)) φ t a + Var[f; P₂.map (Bc 0)]).toNNReal) := by
  have hO' := isIIDSample_pairedSample hOm hBm hO hBc
  have hAL := pairedUnanchored_isAsymptoticallyLinear (Bc := Bc) (P₂ := P₂) hO hφ hB hδ hmargin
    a hq hy (hBm 0) hf hf2
  have hlin := isBootstrapLinear_pairedUnanchoredStat (Bc := Bc) (P₂ := P₂) hO hφ hB hδ hmargin
    a hq hy f (∫ y, f y ∂(P₂.map (Bc 0)))
  have hvar : Var[fun ω => pairedInfluence (P₁.map (O 0)) φ t a f (∫ y, f y ∂(P₂.map (Bc 0)))
      (pairedSample O Bc 0 ω); P₁.prod P₂] =
        weightedArmVariance (P₁.map (O 0)) φ t a + Var[f; P₂.map (Bc 0)] := by
    rw [variance_of_integral_eq_zero hAL.memLp.aemeasurable hAL.integral_eq_zero]
    exact integral_sq_pairedInfluence hOm hO hφ hB hδ hmargin a hq hy hBm hf hf2
  have h := hlin.isBernsteinVonMisesWeak hO' (measurable_pairedUnanchoredStat hφ t a hf)
    hAL.measurable hAL.memLp
  rw [hvar] at h
  have e : (fun n ω => pairedUnanchoredStat φ t a f n (dataPrefix (pairedSample O Bc) n ω)) =
      fun n ω => sampleMean f Bc n ω.2 - sampleBalancedArmMean φ t O a n ω.1 := by
    funext n ω
    exact pairedUnanchoredStat_dataPrefix φ t a f n ω
  rwa [e] at h

/-- **Coverage of the bootstrap intervals when the aggregate is resampled too.** Let `O` (index
records under `P₁`) and `Bc` (comparator records under `P₂`) be measurable i.i.d. samples, and
resample the paired sample `O'ᵢ = (Oᵢ, Bcᵢ)` on `P₁ ⊗ P₂`. Under the hypotheses of the
asymptotic normality theorem of the weighted arm mean in arm `a`, `E f(B)² < ∞` and
`σ² + τ² > 0` (`σ² = weightedArmVariance`, `τ² = Var f(B)`), for `α ∈ (0, 1)` and
`Φ(z) = 1 - α/2` the bootstrap percentile and basic intervals of `T*ₙ = n⁻¹ ∑ᵢ f(B*ᵢ) - m*ₙ`
cover `c₀ - m₀`, `c₀ = E f(B)`, with probability tending to `1 - α`. -/
theorem tendsto_pairedUnanchored_coverage (hOm : ∀ i, Measurable (O i))
    (hO : IsIIDSample O P₁) {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ)
    (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 → δ ≤ (P₁.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)})
    (a : Bool) (hq : 0 < (P₁.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P₁.map (O 0)))
    (hBm : ∀ i, Measurable (Bc i)) (hBc : IsIIDSample Bc P₂) {f : 𝒞 → ℝ} (hf : Measurable f)
    (hf2 : MemLp f 2 (P₂.map (Bc 0)))
    (hσ : 0 < weightedArmVariance (P₁.map (O 0)) φ t a + Var[f; P₂.map (Bc 0)]) {α z : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun n => (P₁.prod P₂).real {ω | ∫ y, f y ∂(P₂.map (Bc 0)) -
        tiltArmMean (P₁.map (O 0)) φ t a (tiltMinimizer (P₁.map (O 0)) φ t) ∈
          percentileInterval (bootstrapLaw (pairedUnanchoredStat φ t a f) (pairedSample O Bc) n ω)
            α}) atTop (𝓝 (1 - α)) ∧
      Tendsto (fun n => (P₁.prod P₂).real {ω | ∫ y, f y ∂(P₂.map (Bc 0)) -
        tiltArmMean (P₁.map (O 0)) φ t a (tiltMinimizer (P₁.map (O 0)) φ t) ∈
          basicInterval (bootstrapLaw (pairedUnanchoredStat φ t a f) (pairedSample O Bc) n ω)
            (sampleMean f Bc n ω.2 - sampleBalancedArmMean φ t O a n ω.1) α}) atTop
        (𝓝 (1 - α)) := by
  have hO' := isIIDSample_pairedSample hOm hBm hO hBc
  have hAL := pairedUnanchored_isAsymptoticallyLinear (Bc := Bc) (P₂ := P₂) hO hφ hB hδ hmargin
    a hq hy (hBm 0) hf hf2
  have hlin := isBootstrapLinear_pairedUnanchoredStat (Bc := Bc) (P₂ := P₂) hO hφ hB hδ hmargin
    a hq hy f (∫ y, f y ∂(P₂.map (Bc 0)))
  have h := hlin.tendsto_coverage hO' (measurable_pairedUnanchoredStat hφ t a hf) hAL
    (by rwa [integral_sq_pairedInfluence hOm hO hφ hB hδ hmargin a hq hy hBm hf hf2]) hα hz
  simp only [pairedUnanchoredStat_dataPrefix] at h
  exact h

end PopulationAdjustment

end CausalInference
