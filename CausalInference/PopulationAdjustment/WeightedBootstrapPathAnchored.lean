/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedBootstrapPathModeAlmostSure
public import CausalInference.PopulationAdjustment.WeightedBootstrapComparisonScale

/-!
# The anchored comparison on a scale along almost every data path

For the weighted arm means `m*_false`, `m*_true` and a smooth scale `g`, the anchored comparison
`g(m*_false) - g(m*_true) - d` (with `d` a contrast reported in aggregate) has a bootstrap
distribution whose conditional limit law holds along almost every data path, not only in
probability.

* **The delta method along a path** (`IsPathBootstrapLinear.comp_hasStrictDerivAt`): if `T` is
  bootstrap linear with influence function `ψ` along almost every path, `T̂ₙ → θ` almost surely
  and `g` has strict derivative `g'` at `θ`, then `g ∘ T` is bootstrap linear with influence
  function `g' ψ` along almost every path. The `√n` bound on the resampled mean of `ψ` comes from
  the strong law for `ψ²` along the path (`resampleBounded_pathData_sqrt_mul`).
* **Strong consistency of the weighted arm mean** (`ae_tendsto_sampleBalancedArmMean`): under
  the model primitives of the asymptotic normality theorem, `m̂ₙ → m₀` almost surely.
* **The anchored comparison** (`isPathBootstrapLinear_bootstrapAnchored`,
  `ae_tendstoInDistribution_bootstrapAnchored`): for almost every path the law of
  `√n (T*ₙ - T̂ₙ)` under resampling converges weakly to `N(0, σ²)`,
  `σ² = E[(g'(m₀_false) IF_false - g'(m₀_true) IF_true)²]`.
* **The intervals along a path** (`IsPathBootstrapLinear.ae_tendsto_quantile_endpoints`,
  `ae_tendsto_bootstrapAnchored_percentile_endpoints`,
  `ae_tendsto_bootstrapAnchored_basic_endpoints`): for `σ² > 0` and `Φ(z) = 1 - α/2`, for almost
  every path the rescaled endpoints `√n (q*(1 - α/2) - T̂ₙ)` and `√n (q*(α/2) - T̂ₙ)` of the
  percentile interval converge to `σ z` and `-σ z`, the rescaled endpoints of the basic interval
  converge to `-σ z` and `σ z`, and every endpoint converges to the target
  `g(m₀_false) - g(m₀_true) - d`.

## Main results

* `IsBootstrapLinear.comp_hasStrictDerivAt_of_resampleBounded`,
  `IsPathBootstrapLinear.comp_hasStrictDerivAt`.
* `isBernsteinVonMisesWeak_pathData_of_tendstoInDistribution`,
  `IsPathBootstrapLinear.ae_tendsto_quantile_endpoints`, `tendsto_of_sqrt_mul_sub_tendsto`.
* `ae_tendsto_sampleBalancedArmMean`.
* `isPathBootstrapLinear_bootstrapAnchored`, `variance_bootstrapAnchoredInfluence`,
  `ae_tendstoInDistribution_bootstrapAnchored`,
  `ae_tendsto_bootstrapAnchored_percentile_endpoints`,
  `ae_tendsto_bootstrapAnchored_basic_endpoints`.

## References

* B. Efron (1979), *Bootstrap methods: another look at the jackknife*, Annals of Statistics 7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Matrix Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace CausalInference

namespace PopulationAdjustment

open PointTreatment Bootstrap PosteriorLimit BiasAnalysis.Distributions

section General

variable {Ω 𝒪 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒪] {P : Measure Ω}
  {O : ℕ → Ω → 𝒪}

/-- **The delta method for bootstrap linearity, from a `√n` bound.** If `T` is bootstrap linear
with influence function `ψ`, `√n (ψ̄*ₙ - ψ̄ₙ)` is bounded in conditional probability, in
probability, `T̂ₙ → θ` in probability and `g` has strict derivative `g'` at `θ`, then `g ∘ T` is
bootstrap linear with influence function `g' ψ`. -/
theorem IsBootstrapLinear.comp_hasStrictDerivAt_of_resampleBounded
    {T : (n : ℕ) → (Fin n → 𝒪) → ℝ} {ψ : 𝒪 → ℝ} (hlin : IsBootstrapLinear P O T ψ)
    (hS : ResampleBounded P O fun n ω y =>
      √(n : ℝ) * (resampleMean ψ n y - sampleMean ψ O n ω)) {θ : ℝ}
    (hθ' : TendstoInMeasure P (fun n ω => T n (dataPrefix O n ω)) atTop (fun _ => θ))
    {g : ℝ → ℝ} {g' : ℝ} (hg : HasStrictDerivAt g g' θ) :
    IsBootstrapLinear P O (fun n y => g (T n y)) (fun z => g' * ψ z) := by
  have hθ : ResampleTendstoZero P O fun n ω (_ : Fin n → 𝒪) => T n (dataPrefix O n ω) - θ :=
    ResampleTendstoZero.of_tendstoInMeasure hθ'
  have hR := hlin.resampleTendstoZero
  have hD : ResampleBounded P O fun n ω y => √(n : ℝ) * (T n y - T n (dataPrefix O n ω)) :=
    (hR.bounded.add hS).of_le (ResampleEventually.of_eventually
      (Eventually.of_forall fun n ω y => le_of_eq (by simp only [bootstrapRemainder]; ring_nf)))
  have hTd := hD.resampleTendstoZero_of_sqrt_mul
  have hTs := hTd.add hθ
  have hloc : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ a b : ℝ, |a - θ| < η → |b - θ| < η →
      |g a - g b - g' * (a - b)| ≤ ε * |a - b| := fun ε hε => by
    have h := hg.hasStrictFDerivAt.isLittleO.def hε
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨η, hη, fun a b ha hb => ?_⟩
    have hd : dist (a, b) (θ, θ) < η := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt ha hb
    have := hball hd
    simpa only [Real.norm_eq_abs, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_comm (a - b)] using this
  have hmain : ResampleTendstoZero P O fun n ω y => √(n : ℝ) *
      (g (T n y) - g (T n (dataPrefix O n ω)) - g' * (T n y - T n (dataPrefix O n ω))) := by
    refine ResampleTendstoZero.of_le_mul hD fun ε hε => ?_
    obtain ⟨η, hη, hgη⟩ := hloc ε hε
    refine ((hTs η hη).and (hθ η hη)).mono fun n ω y ⟨h1, h2⟩ => ?_
    simp only at h1 h2
    have h1' : |T n y - θ| < η := by
      have : T n y - T n (dataPrefix O n ω) + (T n (dataPrefix O n ω) - θ) = T n y - θ := by
        ring
      rwa [this] at h1
    have hsq := Real.sqrt_nonneg (n : ℝ)
    rw [abs_mul, abs_mul, abs_of_nonneg hsq]
    calc √(n : ℝ) * |g (T n y) - g (T n (dataPrefix O n ω)) -
          g' * (T n y - T n (dataPrefix O n ω))|
        ≤ √(n : ℝ) * (ε * |T n y - T n (dataPrefix O n ω)|) :=
          mul_le_mul_of_nonneg_left (hgη _ _ h1' h2) hsq
      _ = ε * (√(n : ℝ) * |T n y - T n (dataPrefix O n ω)|) := by ring
  refine isBootstrapLinear_of_resampleTendstoZero ((hmain.add (hR.const_mul g')).of_le
    (ResampleEventually.of_eventually (Eventually.of_forall fun n ω y => le_of_eq ?_)))
  congr 1
  simp only [bootstrapRemainder, resampleMean_const_mul, sampleMean_const_mul]
  ring

/-- **The delta method along almost every path.** Let `O` be an i.i.d. sample and `ψ`
measurable with `E[ψ(O_0)²] < ∞`. If `T` is bootstrap linear with influence function `ψ` along
almost every path, `T̂ₙ → θ` almost surely and `g` has strict derivative `g'` at `θ`, then
`g ∘ T` is bootstrap linear with influence function `g' ψ` along almost every path. -/
theorem IsPathBootstrapLinear.comp_hasStrictDerivAt [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) {T : (n : ℕ) → (Fin n → 𝒪) → ℝ} {ψ : 𝒪 → ℝ}
    (h : IsPathBootstrapLinear P O T ψ) (hψ : Measurable ψ)
    (hψ2 : MemLp (fun ω => ψ (O 0 ω)) 2 P) {θ : ℝ}
    (hθ : ∀ᵐ ω ∂P, Tendsto (fun n => T n (dataPrefix O n ω)) atTop (𝓝 θ))
    {g : ℝ → ℝ} {g' : ℝ} (hg : HasStrictDerivAt g g' θ) :
    IsPathBootstrapLinear P O (fun n y => g (T n y)) (fun z => g' * ψ z) := by
  have LY := hO.tendsto_ae_smul_sum (hψ.pow_const 2) hψ2.integrable_sq
  filter_upwards [h, hθ, LY] with ω h1 h2 h3
  have h3' : Tendsto (fun n => sampleMean (fun z => ψ z ^ 2) O n ω) atTop
      (𝓝 (P[fun ω => ψ (O 0 ω) ^ 2])) := by
    simpa only [sampleMean, smul_eq_mul] using h3
  have hK := h3'.eventually (eventually_le_nhds (lt_add_one (P[fun ω => ψ (O 0 ω) ^ 2])))
  exact IsBootstrapLinear.comp_hasStrictDerivAt_of_resampleBounded h1
    (resampleBounded_pathData_sqrt_mul (g := fun _ => ψ) (fun _ => hψ) hK)
    (tendstoInMeasure_dirac_of_tendsto h2) hg

/-- **The weak form of the conditional limit law at the point mass.** If along the path `ω` the
law of `√n (T*ₙ - θₙ)` under resampling converges weakly to `N`, then the bootstrap laws of `T`
along the path satisfy the weak normal approximation at the point mass with centers `θₙ`. -/
theorem isBernsteinVonMisesWeak_pathData_of_tendstoInDistribution {ω : Ω}
    {T : (n : ℕ) → (Fin n → 𝒪) → ℝ} (hT : ∀ n, Measurable (T n)) {θ : ℕ → ℝ} {N : Measure ℝ}
    [IsProbabilityMeasure N]
    (h : TendstoInDistribution (fun (n : ℕ) (y : Fin n → 𝒪) => √(n : ℝ) * (T n y - θ n))
      atTop (fun x => x) (fun n => resampleLaw O n ω) N) :
    IsBernsteinVonMisesWeak (Measure.dirac ()) (bootstrapLaw T (pathData O ω))
      (fun n _ => θ n) N := by
  refine ⟨fun _ _ => inferInstance, inferInstance, fun φ hφc hφb => ?_⟩
  obtain ⟨C, hC⟩ := hφb
  refine tendstoInMeasure_dirac_of_tendsto ?_
  set b : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨φ, hφc⟩ (2 * C) fun x y => by
    rw [Real.dist_eq]
    simp only [ContinuousMap.coe_mk]
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (hC x), abs_le.1 (hC y)]
  have h1 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable aemeasurable_id).1 h b
  simp only [b, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk] at h1
  refine h1.congr fun n => ?_
  rw [bootstrapLaw, integral_map (f := fun x => φ (√(n : ℝ) • (x - θ n))) (hT n).aemeasurable
    (hφc.comp (by fun_prop : Continuous fun x : ℝ => √(n : ℝ) • (x - θ n))).aestronglyMeasurable]
  simp only [smul_eq_mul]
  rfl

/-- **The percentile endpoints along almost every path.** Let `O` be an i.i.d. sample, `T`
measurable, `ψ` measurable with `v = Var ψ(O_0) > 0`, and `Φ(z) = 1 - α/2`. If `T` is
bootstrap linear with influence function `ψ` along almost every path, then for almost every
path `√n (q*ₙ(1 - α/2) - T̂ₙ) → √v z` and `√n (q*ₙ(α/2) - T̂ₙ) → -√v z`, where `q*ₙ` are the
quantiles of the bootstrap law of `T`. -/
theorem IsPathBootstrapLinear.ae_tendsto_quantile_endpoints [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) {T : (n : ℕ) → (Fin n → 𝒪) → ℝ} (hT : ∀ n, Measurable (T n))
    {ψ : 𝒪 → ℝ} (hψ : Measurable ψ) (hψ2 : MemLp (fun ω => ψ (O 0 ω)) 2 P)
    (h : IsPathBootstrapLinear P O T ψ) (hv : 0 < Var[fun ω => ψ (O 0 ω); P]) {α z : ℝ}
    (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => √(n : ℝ) * (quantile (bootstrapLaw T O n ω) (1 - α / 2) -
        T n (dataPrefix O n ω))) atTop (𝓝 (√(Var[fun ω => ψ (O 0 ω); P]) * z)) ∧
      Tendsto (fun n : ℕ => √(n : ℝ) * (quantile (bootstrapLaw T O n ω) (α / 2) -
        T n (dataPrefix O n ω))) atTop (𝓝 (-(√(Var[fun ω => ψ (O 0 ω); P]) * z))) := by
  filter_upwards [h.ae_tendstoInDistribution hO hT hψ hψ2] with ω hω
  have hB := isBernsteinVonMisesWeak_pathData_of_tendstoInDistribution hT hω
  obtain ⟨h1, h2⟩ := hB.tendstoInMeasure_credibleInterval_endpoints hv hz
  exact ⟨tendsto_of_tendstoInMeasure_dirac h1, tendsto_of_tendstoInMeasure_dirac h2⟩

/-- **Endpoints at `√n` distance converge to the limit of the center.** If `aₙ → θ` and
`√n (qₙ - aₙ)` converges, then `qₙ → θ`. -/
theorem tendsto_of_sqrt_mul_sub_tendsto {q a : ℕ → ℝ} {θ c : ℝ}
    (ha : Tendsto a atTop (𝓝 θ))
    (hq : Tendsto (fun n : ℕ => √(n : ℝ) * (q n - a n)) atTop (𝓝 c)) :
    Tendsto q atTop (𝓝 θ) := by
  have hinv : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h := ha.add (hinv.mul hq)
  rw [zero_mul, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  field_simp
  ring

end General

/-! ### Strong consistency of the weighted arm mean -/

section ArmMean

variable {Ω : Type*} [MeasurableSpace Ω] {𝒳 : Type*} {p : ℕ} [MeasurableSpace 𝒳]

/-- **Strong consistency of the weighted arm mean.** Under the model primitives of the
asymptotic normality theorem of the weighted arm mean (an i.i.d. sample, a measurable feature
with `‖φ(x) - t‖ ≤ B`, the margin condition, a positive probability of the arm and a square
integrable outcome), `m̂ₙ → m₀` almost surely, `m₀` the arm mean under the population tilt. -/
theorem ae_tendsto_sampleBalancedArmMean {P : Measure Ω} [IsProbabilityMeasure P]
    {O : ℕ → Ω → 𝒳 × Bool × ℝ} (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ}
    (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ} (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ}
    (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)}) (a : Bool)
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0))) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sampleBalancedArmMean φ t O a n ω) atTop
      (𝓝 (tiltArmMean (P.map (O 0)) φ t a (tiltMinimizer (P.map (O 0)) φ t))) := by
  have hν1 : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  set ν := P.map (O 0) with hν
  set β₀ := tiltMinimizer ν φ t with hβ₀
  set M := tiltedSecondMoment ν φ t β₀ with hM
  set m₀ := tiltArmMean ν φ t a β₀ with hm₀
  set qa := weightedArmMass ν φ t a with hqa
  set B' := |B| with hB'
  have hBB' : ∀ x, ‖φ x - t‖ ≤ B' := fun x => (hB x).trans (le_abs_self B)
  have hB'0 : 0 ≤ B' := abs_nonneg B
  have hΔ : ∀ x j, |φ x j - t j| ≤ B' := fun x j => abs_apply_le_of_norm_le (hBB' x) j
  set W0 := Real.exp (p * (‖β₀‖ * B')) with hW0
  have hw0 : ∀ x, 0 < tiltWeight φ t 0 β₀ x ∧ tiltWeight φ t 0 β₀ x ≤ W0 := fun x =>
    ⟨tiltWeight_pos _ _ _ _ _, (tiltWeight_mem_Icc (hBB' x) le_rfl).2⟩
  have hW00 : 0 ≤ W0 := by positivity
  have hqa0 : 0 < qa := integral_armIndObs_mul_tiltWeight_pos hφ hB β₀ hq
  set lam := Real.exp (-(p * (‖β₀‖ * B))) * δ ^ 3 with hlam
  have hlam0 : 0 < lam := by positivity
  have hquad : ∀ u : Fin p → ℝ, lam * ‖u‖ ^ 2 ≤ ∑ j, ∑ k, u j * u k * M j k := fun u => by
    have h := quadratic_le_tiltedSecondMoment hφ hB hδ hmargin β₀ u
    calc lam * ‖u‖ ^ 2 = Real.exp (-(p * (‖β₀‖ * B))) * (‖u‖ * δ) ^ 2 * δ := by
          rw [hlam]; ring
      _ ≤ _ := h
  have hmw : Measurable fun z : 𝒳 × Bool × ℝ => tiltWeight φ t 0 β₀ z.1 :=
    measurable_tiltWeight_fst hφ t β₀
  have hmΔ : ∀ j, Measurable fun z : 𝒳 × Bool × ℝ => φ z.1 j - t j := fun j =>
    (measurable_feature_fst hφ j).sub_const _
  have hmA : Measurable fun z : 𝒳 × Bool × ℝ => armIndObs a z :=
    PointTreatment.measurable_armIndObs a
  have hmY : Measurable fun z : 𝒳 × Bool × ℝ => z.2.2 := measurable_snd.snd
  have hA1 : ∀ z : 𝒳 × Bool × ℝ, |armIndObs a z| ≤ 1 := fun z => by
    rcases armIndObs_eq_zero_or_one a z with h | h <;> rw [h] <;> simp
  have hlin : ∀ f : 𝒳 × Bool × ℝ → ℝ, Measurable f → ∀ A C : ℝ,
      (∀ z, |f z| ≤ A * |z.2.2| + C) → MemLp f 2 ν := fun f hf A C h =>
    MemLp.mono ((hy.norm.const_mul A).add (memLp_const C)) hf.aestronglyMeasurable
      (ae_of_all _ fun z => by
        simp only [Real.norm_eq_abs, Pi.add_apply]
        exact (h z).trans (le_abs_self _))
  have hint1 : ∀ j, ∫ z, tiltWeight φ t 0 β₀ z.1 * (φ z.1 j - t j) ∂ν = 0 :=
    integral_tiltWeight_tiltMinimizer_mul_sub hφ hB hδ hmargin
  have hint2 : ∀ j k, ∫ z, tiltWeight φ t 0 β₀ z.1 * (φ z.1 j - t j) * (φ z.1 k - t k) ∂ν =
      M j k := fun j k => by simp [hM, tiltedSecondMoment]
  have hint3 : ∫ z, tiltWeight φ t 0 β₀ z.1 * armIndObs a z ∂ν = qa := by
    rw [hqa, weightedArmMass]
    exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  have hi4 : Integrable (fun z : 𝒳 × Bool × ℝ =>
      armIndObs a z * tiltWeight φ t 0 β₀ z.1 * z.2.2) ν :=
    (hlin _ ((hmA.mul hmw).mul hmY) W0 0 fun z => by
      simp only [Pi.mul_apply]
      rw [abs_mul, abs_mul, abs_of_pos (hw0 z.1).1, add_zero]
      have h1 : |armIndObs a z| * tiltWeight φ t 0 β₀ z.1 ≤ W0 := by
        have := hA1 z
        have := hw0 z.1
        nlinarith [abs_nonneg (armIndObs a z)]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).integrable one_le_two
  have hi3 : Integrable (fun z : 𝒳 × Bool × ℝ => armIndObs a z * tiltWeight φ t 0 β₀ z.1) ν :=
    (memLp_two_of_abs_le (hmA.mul hmw) (C := W0) fun z => by
      simp only [Pi.mul_apply]
      rw [abs_mul, abs_of_pos (hw0 z.1).1]
      have := hA1 z
      have := (hw0 z.1).2
      nlinarith [abs_nonneg (armIndObs a z)]).integrable one_le_two
  have hint8 : ∫ z, armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (z.2.2 - m₀) ∂ν = 0 := by
    have hqa' : ∫ z, armIndObs a z * tiltWeight φ t 0 β₀ z.1 ∂ν = qa := rfl
    calc ∫ z, armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (z.2.2 - m₀) ∂ν
        = ∫ z, (armIndObs a z * tiltWeight φ t 0 β₀ z.1 * z.2.2 -
            m₀ * (armIndObs a z * tiltWeight φ t 0 β₀ z.1)) ∂ν :=
          integral_congr_ae (ae_of_all _ fun z => by ring)
      _ = (∫ z, armIndObs a z * tiltWeight φ t 0 β₀ z.1 * z.2.2 ∂ν) - m₀ * qa := by
          rw [integral_sub hi4 (hi3.const_mul m₀), integral_const_mul, hqa']
      _ = 0 := by
          rw [hm₀, tiltArmMean, hqa']
          field_simp
          ring
  have hb1 : ∀ (z : 𝒳 × Bool × ℝ) j, |tiltWeight φ t 0 β₀ z.1 * (φ z.1 j - t j)| ≤ W0 * B' :=
    fun z j => by
      rw [abs_mul, abs_of_pos (hw0 z.1).1]
      exact mul_le_mul (hw0 z.1).2 (hΔ _ j) (abs_nonneg _) hW00
  have L1 := ae_all_iff.2 fun j => ae_resampleTendstoZero_pathData_sub_integral hO
    (f := fun z => tiltWeight φ t 0 β₀ z.1 * (φ z.1 j - t j)) (hmw.mul (hmΔ j))
    (memLp_two_of_abs_le (hmw.mul (hmΔ j)) fun z => hb1 z j)
  have L2 := ae_all_iff.2 fun j => ae_all_iff.2 fun k =>
    ae_resampleTendstoZero_pathData_sub_integral hO
      (f := fun z => tiltWeight φ t 0 β₀ z.1 * (φ z.1 j - t j) * (φ z.1 k - t k))
      ((hmw.mul (hmΔ j)).mul (hmΔ k))
      (memLp_two_of_abs_le ((hmw.mul (hmΔ j)).mul (hmΔ k)) (C := W0 * B' * B') fun z => by
        rw [abs_mul]
        exact mul_le_mul (hb1 z j) (hΔ _ k) (abs_nonneg _) (by positivity))
  have L3 := ae_resampleTendstoZero_pathData_sub_integral hO
    (f := fun z => tiltWeight φ t 0 β₀ z.1 * armIndObs a z) (hmw.mul hmA)
    (memLp_two_of_abs_le (hmw.mul hmA) (C := W0) fun z => by
      rw [abs_mul, abs_of_pos (hw0 z.1).1]
      have := hA1 z
      have := hw0 z.1
      nlinarith [abs_nonneg (armIndObs a z)])
  have L8 := ae_resampleTendstoZero_pathData_sub_integral hO
    (f := fun z => armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (z.2.2 - m₀))
    ((hmA.mul hmw).mul (hmY.sub_const _))
    (hlin _ ((hmA.mul hmw).mul (hmY.sub_const _)) W0 (W0 * |m₀|) fun z => by
      have h1 : |armIndObs a z * tiltWeight φ t 0 β₀ z.1| ≤ W0 := by
        rw [abs_mul, abs_of_pos (hw0 z.1).1]
        have := hA1 z
        have := hw0 z.1
        nlinarith [abs_nonneg (armIndObs a z)]
      rw [abs_mul]
      calc _ ≤ W0 * |z.2.2 - m₀| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ W0 * (|z.2.2| + |m₀|) := by gcongr; exact abs_sub _ _
        _ = _ := by ring)
  have hmYa : Measurable fun z : 𝒳 × Bool × ℝ => |z.2.2| := continuous_abs.measurable.comp hmY
  have L9 := ae_resampleTendstoZero_pathData_sub_integral hO (f := fun z => |z.2.2|) hmYa
    (hlin _ hmYa 1 0 fun z => by simp)
  filter_upwards [L1, L2, L3, L8, L9] with ω h1 h2 h3 h8 h9
  set yn : (n : ℕ) → Fin n → 𝒳 × Bool × ℝ := fun n => dataPrefix O n ω with hyn
  have hsm : ∀ (f : 𝒳 × Bool × ℝ → ℝ) n, sampleMean f O n ω = resampleMean f n (yn n) :=
    fun f n => sampleMean_eq_resampleMean_dataPrefix f O n ω
  have hrfun : ∀ {n : ℕ} (y : Fin n → 𝒳 × Bool × ℝ) {f g : 𝒳 × Bool × ℝ → ℝ},
      (∀ z, f z = g z) → resampleMean f n y = resampleMean g n y := by
    intro n y f g h
    exact congrArg (fun f => resampleMean f n y) (funext h)
  have hs : ∀ j, Tendsto (fun n => resampleMean (fun z => tiltWeight φ t 0 β₀ z.1 *
      (φ z.1 j - t j)) n (yn n)) atTop (𝓝 0) := fun j => by
    have := (h1 j).1
    rw [hint1 j] at this
    exact this.congr fun n => hsm _ n
  have hMs : ∀ j k, Tendsto (fun n => resampleMean (fun z => tiltWeight φ t 0 β₀ z.1 *
      (φ z.1 j - t j) * (φ z.1 k - t k)) n (yn n)) atTop (𝓝 (M j k)) := fun j k => by
    have := (h2 j k).1
    rw [hint2 j k] at this
    exact this.congr fun n => hsm _ n
  have hlocd : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 0 < n ∧
      (∃ q ∈ balancingSet (fun i : Fin n => φ (yn n i).1 - t), ∀ i, 0 < q i) ∧
        ‖bootstrapTilt φ t n (yn n) - β₀‖ < ε := fun ε hε =>
    eventually_bootstrapTilt_of_moments hB β₀ M hlam0 hquad yn hs hMs hε
  set bh : ℕ → Fin p → ℝ := fun n => bootstrapTilt φ t n (yn n) with hbh
  have hbt : Tendsto bh atTop (𝓝 β₀) := Metric.tendsto_nhds.2 fun ε hε =>
    (hlocd ε hε).mono fun n h => by rw [dist_eq_norm]; exact h.2.2
  have hEY := h9.1
  have hK1 : ∀ᶠ n in atTop, resampleMean (fun z => |armIndObs a z|) n (yn n) ≤ 1 :=
    (eventually_ge_atTop 1).mono fun n hn =>
      (resampleMean_mono _ fun i => hA1 _).trans (resampleMean_const _ hn 1).le
  have hYn : ∀ᶠ n in atTop, resampleMean (fun z => |z.2.2|) n (yn n) ≤
      (∫ z, |z.2.2| ∂ν) + 1 := by
    have := hEY.eventually (eventually_le_nhds (lt_add_one (∫ z, |z.2.2| ∂ν)))
    exact this.mono fun n hn => (hsm _ n) ▸ hn
  have hD : Tendsto (fun n => resampleMean (fun z => armIndObs a z *
      tiltWeight φ t 0 (bh n) z.1) n (yn n)) atTop (𝓝 qa) := by
    have tr := tendsto_resampleMean_tiltWeight_sub hB β₀ hbt yn
      (g := fun _ z => armIndObs a z) hK1
    have h3' : Tendsto (fun n => resampleMean (fun z => tiltWeight φ t 0 β₀ z.1 *
        armIndObs a z) n (yn n)) atTop (𝓝 qa) := by
      have := h3.1
      rw [hint3] at this
      exact this.congr fun n => hsm _ n
    have := tr.add h3'
    rw [zero_add] at this
    refine this.congr fun n => ?_
    rw [sub_add_cancel]
    exact hrfun _ fun z => mul_comm _ _
  have hG : Tendsto (fun n => resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 *
      (armIndObs a z * (z.2.2 - m₀))) n (yn n)) atTop (𝓝 0) := by
    have hK2 : ∀ᶠ n in atTop, resampleMean (fun z => |armIndObs a z * (z.2.2 - m₀)|) n (yn n) ≤
        (∫ z, |z.2.2| ∂ν) + 1 + |m₀| := by
      filter_upwards [hYn, eventually_ge_atTop 1] with n hn hn1
      calc _ ≤ resampleMean (fun z => |z.2.2| + |m₀|) n (yn n) :=
            resampleMean_mono _ fun i => by
              rw [abs_mul]
              calc |armIndObs a (yn n i)| * |(yn n i).2.2 - m₀| ≤ 1 * |(yn n i).2.2 - m₀| :=
                    mul_le_mul_of_nonneg_right (hA1 _) (abs_nonneg _)
                _ ≤ _ := by rw [one_mul]; exact abs_sub _ _
        _ = resampleMean (fun z => |z.2.2|) n (yn n) + |m₀| := by
            rw [resampleMean_add, resampleMean_const _ hn1]
        _ ≤ _ := by linarith
    have tr := tendsto_resampleMean_tiltWeight_sub hB β₀ hbt yn
      (g := fun _ z => armIndObs a z * (z.2.2 - m₀)) hK2
    have h8' : Tendsto (fun n => resampleMean (fun z => tiltWeight φ t 0 β₀ z.1 *
        (armIndObs a z * (z.2.2 - m₀))) n (yn n)) atTop (𝓝 0) := by
      have := h8.1
      rw [hint8] at this
      refine this.congr fun n => ?_
      rw [hsm]
      exact hrfun _ fun z => by ring
    have := tr.add h8'
    rw [zero_add] at this
    exact this.congr fun n => by rw [sub_add_cancel]
  set Th : ℕ → ℝ := fun n => bootstrapArmMean φ t a n (yn n) with hTh
  have hTG : ∀ n, resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 (bh n) z.1) n (yn n) ≠
      0 → Th n - m₀ = resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 *
        (armIndObs a z * (z.2.2 - m₀))) n (yn n) /
        resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 (bh n) z.1) n (yn n) :=
    fun n hD0 => by
      have e : resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 *
          (armIndObs a z * (z.2.2 - m₀))) n (yn n) =
          resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 (bh n) z.1 * z.2.2) n (yn n) -
            m₀ * resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 (bh n) z.1) n (yn n) := by
        rw [← resampleMean_const_mul, ← resampleMean_sub]
        exact hrfun _ fun z => by ring
      have hb : bootstrapTilt φ t n (yn n) = bh n := rfl
      rw [e, hTh]
      simp only
      rw [bootstrapArmMean_eq_div, hb]
      field_simp
  have hT : Tendsto Th atTop (𝓝 m₀) := by
    have hq := hG.div hD hqa0.ne'
    rw [zero_div] at hq
    have hq' := hq.add_const m₀
    rw [zero_add] at hq'
    refine hq'.congr' ?_
    filter_upwards [hD.eventually (lt_mem_nhds (half_lt_self hqa0))] with n hn
    rw [Pi.div_apply, ← hTG n (by linarith)]
    ring
  exact hT

/-! ### The anchored comparison on a scale -/

/-- **Bootstrap linearity of the anchored comparison along almost every path.** Under the model
primitives of the asymptotic normality theorem of the weighted arm mean, with both arms of
positive probability, a contrast `d` and a scale `g` with strict derivatives `g'_false`,
`g'_true` at `m₀_false`, `m₀_true`, the statistic `g(m*_false) - g(m*_true) - d` is bootstrap
linear with influence function `g'_false IF_false - g'_true IF_true` along almost every path. -/
theorem isPathBootstrapLinear_bootstrapAnchored {P : Measure Ω} [IsProbabilityMeasure P]
    {O : ℕ → Ω → 𝒳 × Bool × ℝ} (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ}
    (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ} (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ}
    (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)})
    (hq : ∀ a, 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0))) (d : ℝ)
    {g : ℝ → ℝ} {gf gt : ℝ}
    (hgf : HasStrictDerivAt g gf (tiltArmMean (P.map (O 0)) φ t false
      (tiltMinimizer (P.map (O 0)) φ t)))
    (hgt : HasStrictDerivAt g gt (tiltArmMean (P.map (O 0)) φ t true
      (tiltMinimizer (P.map (O 0)) φ t))) :
    IsPathBootstrapLinear P O (fun n y => g (bootstrapArmMean φ t false n y) -
        g (bootstrapArmMean φ t true n y) - d)
      (fun z => gf * weightedArmInfluence (P.map (O 0)) φ t false z -
        gt * weightedArmInfluence (P.map (O 0)) φ t true z) := by
  have hALF := sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin false
    (hq false) hy
  have hALT := sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin true
    (hq true) hy
  have hF := (isPathBootstrapLinear_bootstrapArmMean hO hφ hB hδ hmargin false (hq false)
    hy).comp_hasStrictDerivAt hO hALF.measurable hALF.memLp
    (ae_tendsto_sampleBalancedArmMean hO hφ hB hδ hmargin false (hq false) hy) hgf
  have hT := (isPathBootstrapLinear_bootstrapArmMean hO hφ hB hδ hmargin true (hq true)
    hy).comp_hasStrictDerivAt hO hALT.measurable hALT.memLp
    (ae_tendsto_sampleBalancedArmMean hO hφ hB hδ hmargin true (hq true) hy) hgt
  filter_upwards [hF, hT] with ω h1 h2
  have h := (h1.sub h2).sub (IsBootstrapLinear.const _ _ d)
  simpa only [sub_zero] using h

/-- **The limit variance of the anchored comparison**: the influence function
`g'_false IF_false - g'_true IF_true` has mean zero, so its variance at the observation is
`E[(g'_false IF_false - g'_true IF_true)²]` under the record law. -/
theorem variance_bootstrapAnchoredInfluence {P : Measure Ω} [IsProbabilityMeasure P]
    {O : ℕ → Ω → 𝒳 × Bool × ℝ} (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ}
    (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ} (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ}
    (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)})
    (hq : ∀ a, 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0))) (gf gt : ℝ) :
    Var[fun ω => (fun z => gf * weightedArmInfluence (P.map (O 0)) φ t false z -
        gt * weightedArmInfluence (P.map (O 0)) φ t true z) (O 0 ω); P] =
      ∫ z, (gf * weightedArmInfluence (P.map (O 0)) φ t false z -
        gt * weightedArmInfluence (P.map (O 0)) φ t true z) ^ 2 ∂(P.map (O 0)) := by
  have hALF := sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin false
    (hq false) hy
  have hALT := sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin true
    (hq true) hy
  have hm : Measurable fun z => gf * weightedArmInfluence (P.map (O 0)) φ t false z -
      gt * weightedArmInfluence (P.map (O 0)) φ t true z :=
    (hALF.measurable.const_mul gf).sub (hALT.measurable.const_mul gt)
  have hmean : P[fun ω => (fun z => gf * weightedArmInfluence (P.map (O 0)) φ t false z -
      gt * weightedArmInfluence (P.map (O 0)) φ t true z) (O 0 ω)] = 0 := by
    simp only
    rw [integral_sub ((hALF.memLp.integrable one_le_two).const_mul gf)
      ((hALT.memLp.integrable one_le_two).const_mul gt), integral_const_mul, integral_const_mul,
      hALF.integral_eq_zero, hALT.integral_eq_zero]
    ring
  exact (variance_of_integral_eq_zero (hm.comp_aemeasurable (hO.aemeasurable 0)) hmean).trans
    (integral_sq_comp_eq hO hm)

/-- **The almost sure conditional limit law of the anchored comparison on a scale.** Under the
hypotheses of `isPathBootstrapLinear_bootstrapAnchored`, with `g` measurable, for almost every
data path the law of `√n (T*ₙ - T̂ₙ)` under resampling, with `T = g(m_false) - g(m_true) - d`,
converges weakly to `N(0, σ²)`, `σ² = E[(g'_false IF_false - g'_true IF_true)²]`. -/
theorem ae_tendstoInDistribution_bootstrapAnchored {P : Measure Ω} [IsProbabilityMeasure P]
    {O : ℕ → Ω → 𝒳 × Bool × ℝ} (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ}
    (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ} (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ}
    (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)})
    (hq : ∀ a, 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0))) (d : ℝ)
    {g : ℝ → ℝ} (hgm : Measurable g) {gf gt : ℝ}
    (hgf : HasStrictDerivAt g gf (tiltArmMean (P.map (O 0)) φ t false
      (tiltMinimizer (P.map (O 0)) φ t)))
    (hgt : HasStrictDerivAt g gt (tiltArmMean (P.map (O 0)) φ t true
      (tiltMinimizer (P.map (O 0)) φ t))) :
    ∀ᵐ ω ∂P, TendstoInDistribution (fun (n : ℕ) (y : Fin n → 𝒳 × Bool × ℝ) =>
      √(n : ℝ) * ((g (bootstrapArmMean φ t false n y) - g (bootstrapArmMean φ t true n y) - d) -
        (g (sampleBalancedArmMean φ t O false n ω) -
          g (sampleBalancedArmMean φ t O true n ω) - d))) atTop (fun x => x)
      (fun n => resampleLaw O n ω)
      (gaussianReal 0 (∫ z, (gf * weightedArmInfluence (P.map (O 0)) φ t false z -
        gt * weightedArmInfluence (P.map (O 0)) φ t true z) ^ 2 ∂(P.map (O 0))).toNNReal) := by
  have hALF := sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin false
    (hq false) hy
  have hALT := sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin true
    (hq true) hy
  have h := IsPathBootstrapLinear.ae_tendstoInDistribution
    (T := fun n y => g (bootstrapArmMean φ t false n y) -
      g (bootstrapArmMean φ t true n y) - d)
    (ψ := fun z => gf * weightedArmInfluence (P.map (O 0)) φ t false z -
      gt * weightedArmInfluence (P.map (O 0)) φ t true z) hO
    (fun n => ((hgm.comp (measurable_bootstrapArmMean hφ t false n)).sub
      (hgm.comp (measurable_bootstrapArmMean hφ t true n))).sub_const d)
    ((hALF.measurable.const_mul gf).sub (hALT.measurable.const_mul gt))
    (((hALF.memLp.const_mul gf).sub (hALT.memLp.const_mul gt)))
    (isPathBootstrapLinear_bootstrapAnchored hO hφ hB hδ hmargin hq hy d hgf hgt)
  rw [variance_bootstrapAnchoredInfluence hO hφ hB hδ hmargin hq hy gf gt] at h
  exact h

/-- **The percentile interval of the anchored comparison along almost every path.** Under the
hypotheses of `ae_tendstoInDistribution_bootstrapAnchored`, with
`σ² = E[(g'_false IF_false - g'_true IF_true)²] > 0` and `Φ(z) = 1 - α/2`, for almost every
data path the rescaled endpoints of the percentile interval satisfy
`√n (q*ₙ(1 - α/2) - T̂ₙ) → σ z` and `√n (q*ₙ(α/2) - T̂ₙ) → -σ z`, and both endpoints converge to
the target `g(m₀_false) - g(m₀_true) - d`. -/
theorem ae_tendsto_bootstrapAnchored_percentile_endpoints {P : Measure Ω}
    [IsProbabilityMeasure P] {O : ℕ → Ω → 𝒳 × Bool × ℝ} (hO : IsIIDSample O P)
    {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ} (hB : ∀ x, ‖φ x - t‖ ≤ B)
    {δ : ℝ} (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)})
    (hq : ∀ a, 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0))) (d : ℝ)
    {g : ℝ → ℝ} (hgm : Measurable g) {gf gt : ℝ}
    (hgf : HasStrictDerivAt g gf (tiltArmMean (P.map (O 0)) φ t false
      (tiltMinimizer (P.map (O 0)) φ t)))
    (hgt : HasStrictDerivAt g gt (tiltArmMean (P.map (O 0)) φ t true
      (tiltMinimizer (P.map (O 0)) φ t)))
    (hσ : 0 < ∫ z, (gf * weightedArmInfluence (P.map (O 0)) φ t false z -
      gt * weightedArmInfluence (P.map (O 0)) φ t true z) ^ 2 ∂(P.map (O 0))) {α z : ℝ}
    (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => √(n : ℝ) * (quantile (bootstrapLaw (fun n y =>
          g (bootstrapArmMean φ t false n y) - g (bootstrapArmMean φ t true n y) - d) O n ω)
          (1 - α / 2) - (g (sampleBalancedArmMean φ t O false n ω) -
            g (sampleBalancedArmMean φ t O true n ω) - d))) atTop
        (𝓝 (√(∫ z, (gf * weightedArmInfluence (P.map (O 0)) φ t false z -
          gt * weightedArmInfluence (P.map (O 0)) φ t true z) ^ 2 ∂(P.map (O 0))) * z)) ∧
      Tendsto (fun n : ℕ => √(n : ℝ) * (quantile (bootstrapLaw (fun n y =>
          g (bootstrapArmMean φ t false n y) - g (bootstrapArmMean φ t true n y) - d) O n ω)
          (α / 2) - (g (sampleBalancedArmMean φ t O false n ω) -
            g (sampleBalancedArmMean φ t O true n ω) - d))) atTop
        (𝓝 (-(√(∫ z, (gf * weightedArmInfluence (P.map (O 0)) φ t false z -
          gt * weightedArmInfluence (P.map (O 0)) φ t true z) ^ 2 ∂(P.map (O 0))) * z))) ∧
      Tendsto (fun n : ℕ => quantile (bootstrapLaw (fun n y =>
          g (bootstrapArmMean φ t false n y) - g (bootstrapArmMean φ t true n y) - d) O n ω)
          (1 - α / 2)) atTop
        (𝓝 (g (tiltArmMean (P.map (O 0)) φ t false (tiltMinimizer (P.map (O 0)) φ t)) -
          g (tiltArmMean (P.map (O 0)) φ t true (tiltMinimizer (P.map (O 0)) φ t)) - d)) ∧
      Tendsto (fun n : ℕ => quantile (bootstrapLaw (fun n y =>
          g (bootstrapArmMean φ t false n y) - g (bootstrapArmMean φ t true n y) - d) O n ω)
          (α / 2)) atTop
        (𝓝 (g (tiltArmMean (P.map (O 0)) φ t false (tiltMinimizer (P.map (O 0)) φ t)) -
          g (tiltArmMean (P.map (O 0)) φ t true (tiltMinimizer (P.map (O 0)) φ t)) - d)) := by
  have hALF := sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin false
    (hq false) hy
  have hALT := sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin true
    (hq true) hy
  have hv := variance_bootstrapAnchoredInfluence hO hφ hB hδ hmargin hq hy gf gt
  have hE := IsPathBootstrapLinear.ae_tendsto_quantile_endpoints
    (T := fun n y => g (bootstrapArmMean φ t false n y) -
      g (bootstrapArmMean φ t true n y) - d)
    (ψ := fun z => gf * weightedArmInfluence (P.map (O 0)) φ t false z -
      gt * weightedArmInfluence (P.map (O 0)) φ t true z) hO
    (fun n => ((hgm.comp (measurable_bootstrapArmMean hφ t false n)).sub
      (hgm.comp (measurable_bootstrapArmMean hφ t true n))).sub_const d)
    ((hALF.measurable.const_mul gf).sub (hALT.measurable.const_mul gt))
    (((hALF.memLp.const_mul gf).sub (hALT.memLp.const_mul gt)))
    (isPathBootstrapLinear_bootstrapAnchored hO hφ hB hδ hmargin hq hy d hgf hgt)
    (by rw [hv]; exact hσ) hz
  rw [hv] at hE
  filter_upwards [hE, ae_tendsto_sampleBalancedArmMean hO hφ hB hδ hmargin false (hq false) hy,
    ae_tendsto_sampleBalancedArmMean hO hφ hB hδ hmargin true (hq true) hy] with ω h1 hf ht
  have hc : Tendsto (fun n => g (sampleBalancedArmMean φ t O false n ω) -
      g (sampleBalancedArmMean φ t O true n ω) - d) atTop
      (𝓝 (g (tiltArmMean (P.map (O 0)) φ t false (tiltMinimizer (P.map (O 0)) φ t)) -
        g (tiltArmMean (P.map (O 0)) φ t true (tiltMinimizer (P.map (O 0)) φ t)) - d)) :=
    (((hgf.hasDerivAt.continuousAt.tendsto.comp hf).sub
      (hgt.hasDerivAt.continuousAt.tendsto.comp ht)).sub_const d)
  exact ⟨h1.1, h1.2, tendsto_of_sqrt_mul_sub_tendsto hc h1.1,
    tendsto_of_sqrt_mul_sub_tendsto hc h1.2⟩

/-- **The basic interval of the anchored comparison along almost every path.** Under the
hypotheses of `ae_tendsto_bootstrapAnchored_percentile_endpoints`, for almost every data path
the endpoints `2 T̂ₙ - q*ₙ(1 - α/2)` and `2 T̂ₙ - q*ₙ(α/2)` of the basic interval satisfy
`√n ((2 T̂ₙ - q*ₙ(1 - α/2)) - T̂ₙ) → -σ z` and `√n ((2 T̂ₙ - q*ₙ(α/2)) - T̂ₙ) → σ z`, and both
converge to the target `g(m₀_false) - g(m₀_true) - d`. -/
theorem ae_tendsto_bootstrapAnchored_basic_endpoints {P : Measure Ω}
    [IsProbabilityMeasure P] {O : ℕ → Ω → 𝒳 × Bool × ℝ} (hO : IsIIDSample O P)
    {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ} (hB : ∀ x, ‖φ x - t‖ ≤ B)
    {δ : ℝ} (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)})
    (hq : ∀ a, 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0))) (d : ℝ)
    {g : ℝ → ℝ} (hgm : Measurable g) {gf gt : ℝ}
    (hgf : HasStrictDerivAt g gf (tiltArmMean (P.map (O 0)) φ t false
      (tiltMinimizer (P.map (O 0)) φ t)))
    (hgt : HasStrictDerivAt g gt (tiltArmMean (P.map (O 0)) φ t true
      (tiltMinimizer (P.map (O 0)) φ t)))
    (hσ : 0 < ∫ z, (gf * weightedArmInfluence (P.map (O 0)) φ t false z -
      gt * weightedArmInfluence (P.map (O 0)) φ t true z) ^ 2 ∂(P.map (O 0))) {α z : ℝ}
    (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => √(n : ℝ) * ((2 * (g (sampleBalancedArmMean φ t O false n ω) -
          g (sampleBalancedArmMean φ t O true n ω) - d) - quantile (bootstrapLaw (fun n y =>
          g (bootstrapArmMean φ t false n y) - g (bootstrapArmMean φ t true n y) - d) O n ω)
          (1 - α / 2)) - (g (sampleBalancedArmMean φ t O false n ω) -
            g (sampleBalancedArmMean φ t O true n ω) - d))) atTop
        (𝓝 (-(√(∫ z, (gf * weightedArmInfluence (P.map (O 0)) φ t false z -
          gt * weightedArmInfluence (P.map (O 0)) φ t true z) ^ 2 ∂(P.map (O 0))) * z))) ∧
      Tendsto (fun n : ℕ => √(n : ℝ) * ((2 * (g (sampleBalancedArmMean φ t O false n ω) -
          g (sampleBalancedArmMean φ t O true n ω) - d) - quantile (bootstrapLaw (fun n y =>
          g (bootstrapArmMean φ t false n y) - g (bootstrapArmMean φ t true n y) - d) O n ω)
          (α / 2)) - (g (sampleBalancedArmMean φ t O false n ω) -
            g (sampleBalancedArmMean φ t O true n ω) - d))) atTop
        (𝓝 (√(∫ z, (gf * weightedArmInfluence (P.map (O 0)) φ t false z -
          gt * weightedArmInfluence (P.map (O 0)) φ t true z) ^ 2 ∂(P.map (O 0))) * z)) ∧
      Tendsto (fun n : ℕ => 2 * (g (sampleBalancedArmMean φ t O false n ω) -
          g (sampleBalancedArmMean φ t O true n ω) - d) - quantile (bootstrapLaw (fun n y =>
          g (bootstrapArmMean φ t false n y) - g (bootstrapArmMean φ t true n y) - d) O n ω)
          (1 - α / 2)) atTop
        (𝓝 (g (tiltArmMean (P.map (O 0)) φ t false (tiltMinimizer (P.map (O 0)) φ t)) -
          g (tiltArmMean (P.map (O 0)) φ t true (tiltMinimizer (P.map (O 0)) φ t)) - d)) ∧
      Tendsto (fun n : ℕ => 2 * (g (sampleBalancedArmMean φ t O false n ω) -
          g (sampleBalancedArmMean φ t O true n ω) - d) - quantile (bootstrapLaw (fun n y =>
          g (bootstrapArmMean φ t false n y) - g (bootstrapArmMean φ t true n y) - d) O n ω)
          (α / 2)) atTop
        (𝓝 (g (tiltArmMean (P.map (O 0)) φ t false (tiltMinimizer (P.map (O 0)) φ t)) -
          g (tiltArmMean (P.map (O 0)) φ t true (tiltMinimizer (P.map (O 0)) φ t)) - d)) := by
  filter_upwards [ae_tendsto_bootstrapAnchored_percentile_endpoints hO hφ hB hδ hmargin hq hy d
    hgm hgf hgt hσ hz, ae_tendsto_sampleBalancedArmMean hO hφ hB hδ hmargin false (hq false) hy,
    ae_tendsto_sampleBalancedArmMean hO hφ hB hδ hmargin true (hq true) hy]
    with ω ⟨h1, h2, h3, h4⟩ hf ht
  have hc : Tendsto (fun n => g (sampleBalancedArmMean φ t O false n ω) -
      g (sampleBalancedArmMean φ t O true n ω) - d) atTop
      (𝓝 (g (tiltArmMean (P.map (O 0)) φ t false (tiltMinimizer (P.map (O 0)) φ t)) -
        g (tiltArmMean (P.map (O 0)) φ t true (tiltMinimizer (P.map (O 0)) φ t)) - d)) :=
    (((hgf.hasDerivAt.continuousAt.tendsto.comp hf).sub
      (hgt.hasDerivAt.continuousAt.tendsto.comp ht)).sub_const d)
  refine ⟨h1.neg.congr fun n => by ring, ?_, ?_, ?_⟩
  · have h := h2.neg
    rw [neg_neg] at h
    exact h.congr fun n => by ring
  · convert (hc.const_mul 2).sub h3 using 2
    ring
  · convert (hc.const_mul 2).sub h4 using 2
    ring

end ArmMean

end PopulationAdjustment

end CausalInference
