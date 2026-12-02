/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedBootstrapAggregate

/-!
# The basic bootstrap interval with an estimated aggregate

The unanchored comparison `c₀ - m₀` is estimated by `Ĉₙ - m̂ₙ`, where the aggregate mean `Ĉₙ` is
an estimate independent of the individual records with `√n (Ĉₙ - c₀) → N(0, τ²)`. The bootstrap
resamples only the individual records and holds `Ĉₙ` fixed; `q*` are the quantiles of the
bootstrap law of the weighted arm mean. The percentile interval of this bootstrap is
`[Ĉₙ - q*(1 - α/2), Ĉₙ - q*(α/2)]`, and its reflection about `Ĉₙ - m̂ₙ`, the basic interval
`[Ĉₙ - 2 m̂ₙ + q*(α/2), Ĉₙ - 2 m̂ₙ + q*(1 - α/2)]`, contains `θ` exactly when `Ĉₙ - θ` lies in the
basic interval `[2 m̂ₙ - q*(1 - α/2), 2 m̂ₙ - q*(α/2)]` of the weighted arm mean
(`mem_Icc_reflect_iff_sub_mem_basicInterval`).

Its coverage of `c₀ - m₀` tends to `F(√σ² z) - F(-√σ² z)`, `F` the distribution function of
`N(0, σ² + τ²)` (`tendsto_bootstrapUnanchored_estimatedAggregate_basic_coverage`): the same limit
as for the percentile interval (`tendsto_bootstrapUnanchored_estimatedAggregate_coverage`), and
strictly below `1 - α` when `τ² > 0` (`cdf_sub_cdf_neg_lt_one_sub`). The basic interval
contains `c₀ - m₀` exactly when `√n (q*(α/2) - m̂ₙ) ≤ -√n ((Ĉₙ - c₀) - (m̂ₙ - m₀)) ≤
√n (q*(1 - α/2) - m̂ₙ)`, the percentile event with the sign reversed; the limit law
`N(0, σ² + τ²)` is symmetric.

## Main results

* `mem_Icc_reflect_iff_sub_mem_basicInterval`: the reflected interval about `Ĉ - m̂`.
* `tendsto_bootstrapUnanchored_estimatedAggregate_basic_coverage`: the limit of the coverage.

## References

* B. Efron (1979), *Bootstrap methods: another look at the jackknife*, Annals of Statistics 7.
* J. E. Signorovitch and coauthors, PharmacoEconomics 28 (2010).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Matrix Set
open scoped Topology ENNReal NNReal

namespace CausalInference

namespace PopulationAdjustment

open PointTreatment Bootstrap IndirectComparison PosteriorLimit BiasAnalysis.Distributions

/-- **The reflected interval around `C - m̂`.** For a law `Q` with quantiles `q`, the reflection
about `C - m̂` of `[C - q(1 - α/2), C - q(α/2)]`, the interval
`[2 (C - m̂) - (C - q(α/2)), 2 (C - m̂) - (C - q(1 - α/2))]`, contains `θ` exactly when `C - θ`
lies in the basic interval `[2 m̂ - q(1 - α/2), 2 m̂ - q(α/2)]` of `Q` around `m̂`. -/
theorem mem_Icc_reflect_iff_sub_mem_basicInterval (Q : Measure ℝ) (C m θ α : ℝ) :
    θ ∈ Icc (2 * (C - m) - (C - quantile Q (α / 2)))
        (2 * (C - m) - (C - quantile Q (1 - α / 2))) ↔
      C - θ ∈ basicInterval Q m α := by
  simp only [basicInterval, Set.mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

variable {𝒳 : Type*} {p : ℕ} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {O : ℕ → Ω → 𝒳 × Bool × ℝ}

/-- **Coverage of the basic bootstrap interval with an estimated aggregate.** Under the
hypotheses of the asymptotic normality theorem for the arm `true` with `σ² > 0`, an aggregate
estimate `Ĉₙ` independent of the first `n` records with `√n (Ĉₙ - c₀) → N(0, τ²)`, `τ² ≥ 0`, the
basic interval `[Ĉₙ - 2 m̂ₙ + q*(α/2), Ĉₙ - 2 m̂ₙ + q*(1 - α/2)]` that resamples only the records
contains `c₀ - m₀` with probability tending to `F(√σ² z) - F(-√σ² z)`, `F` the distribution
function of `N(0, σ² + τ²)`. -/
theorem tendsto_bootstrapUnanchored_estimatedAggregate_basic_coverage [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)})
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = true})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0)))
    (hσ : 0 < weightedArmVariance (P.map (O 0)) φ t true)
    {C : ℕ → Ω → ℝ} {c₀ τ2 : ℝ} (hτ : 0 ≤ τ2)
    (hindep : ∀ n, IndepFun (fun ω (i : Fin n) => O i ω) (C n) P)
    (hC : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * (C n ω - c₀)) atTop id
      (fun _ => P) (gaussianReal 0 τ2.toNNReal))
    {α z : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun n => P.real {ω | C n ω - (c₀ -
        tiltArmMean (P.map (O 0)) φ t true (tiltMinimizer (P.map (O 0)) φ t)) ∈
          basicInterval (bootstrapLaw (bootstrapArmMean φ t true) O n ω)
            (sampleBalancedArmMean φ t O true n ω) α}) atTop
      (𝓝 (cdf (gaussianReal 0 (weightedArmVariance (P.map (O 0)) φ t true + τ2).toNNReal)
          (√(weightedArmVariance (P.map (O 0)) φ t true) * z) -
        cdf (gaussianReal 0 (weightedArmVariance (P.map (O 0)) φ t true + τ2).toNNReal)
          (-(√(weightedArmVariance (P.map (O 0)) φ t true) * z)))) := by
  set σ2 := weightedArmVariance (P.map (O 0)) φ t true with hσ2
  set m₀ := tiltArmMean (P.map (O 0)) φ t true (tiltMinimizer (P.map (O 0)) φ t) with hm₀
  have hAL := sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin true hq hy
  have hBvM := bootstrapArmMean_isBernsteinVonMisesWeak hO hφ hB hδ hmargin true hq hy
  obtain ⟨hhi, hlo⟩ := hBvM.tendstoInMeasure_credibleInterval_endpoints hσ hz
  have hc : 0 < √σ2 * z := mul_pos (Real.sqrt_pos.2 hσ) (pos_of_cdf_eq hα hz)
  have hmeas : ∀ n, AEMeasurable (fun ω => sampleBalancedArmMean φ t O true n ω) P := fun n =>
    (measurable_bootstrapArmMean hφ t true n).comp_aemeasurable
      (AEMeasurable.of_eval fun i => hO.aemeasurable i)
  have hvar : P[fun ω => weightedArmInfluence (P.map (O 0)) φ t true (O 0 ω) ^ 2] = σ2 := by
    rw [integral_sq_comp_eq hO hAL.measurable]; rfl
  have hX := hAL.tendstoInDistribution hO hmeas (show HasLaw (id : ℝ → ℝ) (gaussianReal 0
    (P[fun ω => weightedArmInfluence (P.map (O 0)) φ t true (O 0 ω) ^ 2]).toNNReal)
    (gaussianReal 0 σ2.toNNReal) by rw [hvar]; exact HasLaw.id)
  have hZ := hX.continuous_comp continuous_neg
  have hlawZ : HasLaw ((fun x : ℝ => -x) ∘ id) (gaussianReal 0 σ2.toNNReal)
      (gaussianReal 0 σ2.toNNReal) := by
    have := gaussianReal_neg (HasLaw.id (μ := gaussianReal 0 σ2.toNNReal))
    rw [neg_zero] at this
    exact this
  have hind : ∀ n : ℕ, IndepFun (fun ω => √(n : ℝ) * (C n ω - c₀))
      ((fun x : ℝ => -x) ∘ fun ω => √(n : ℝ) * (sampleBalancedArmMean φ t O true n ω - m₀)) P :=
    fun n => (hindep n).symm.comp (φ := fun c => √(n : ℝ) * (c - c₀))
      (ψ := fun x => -(√(n : ℝ) * (bootstrapArmMean φ t true n x - m₀)))
      (measurable_const.mul (measurable_id.sub_const _))
      (((measurable_bootstrapArmMean hφ t true n).sub_const _).const_mul _).neg
  have hsum := tendstoInDistribution_add_of_indepFun hC hZ hind HasLaw.id hlawZ
    (HasLaw.id (μ := gaussianReal 0 (τ2.toNNReal + σ2.toNNReal)))
  have hv : (σ2 + τ2).toNNReal = τ2.toNNReal + σ2.toNNReal := by
    rw [Real.toNNReal_add hσ.le hτ, add_comm]
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (σ2 + τ2).toNNReal)
      (gaussianReal 0 (τ2.toNNReal + σ2.toNNReal)) := by
    rw [hv]; exact HasLaw.id
  refine tendsto_measureReal_squeeze (by linarith) hY hsum hc hlo hhi
    (R := fun n ω => -(√(n : ℝ) * (C n ω - c₀) + -(√(n : ℝ) *
      (sampleBalancedArmMean φ t O true n ω - m₀)))) (fun n ω => abs_neg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn ω
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  simp only [basicInterval, Set.mem_Icc]
  rw [show -(√(n : ℝ) * (C n ω - c₀) + -(√(n : ℝ) *
      (sampleBalancedArmMean φ t O true n ω - m₀))) =
      √(n : ℝ) * (sampleBalancedArmMean φ t O true n ω - (C n ω - (c₀ - m₀))) by ring,
    mul_le_mul_iff_right₀ hsq, mul_le_mul_iff_right₀ hsq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end PopulationAdjustment

end CausalInference
