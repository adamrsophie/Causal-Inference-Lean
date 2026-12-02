/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedBootstrapExamples

/-!
# The bootstrap of the weighted arm mean along almost every data path

The conditional limit theorems of the bootstrap in the library hold in probability over the
data. This file gives the almost sure mode: under the model primitives of the asymptotic
normality theorem of the weighted arm mean, for almost every data path `ω` the law of
`√n (T*ₙ - m̂ₙ)` under resampling from the first `n` observations of the path converges weakly to
`N(0, σ²)`, `σ² = weightedArmVariance`; the same holds for the unanchored comparison `c - T`.

A fixed path is encoded as a sample on the one point space `Unit` under the point mass
(`pathData`): conditional probability tending to one along the path is then the order calculus
of the library (`ResampleEventually`, `ResampleTendstoZero`, `ResampleBounded`) at the point mass,
and bootstrap linearity at the point mass is bootstrap linearity along the path. The transfer of
a central limit theorem along a small remainder then applies along the path, with the path
central limit theorem of the bootstrap mean.

The expansion of the statistic is centered at the data, not at the population: with
`β̂ₙ = β(data)`, `u = β*(y) - β̂ₙ` and `K = w_{β̂} 1{A = a} (Y - m̂) - c ⬝ M⁻¹ (w_{β̂} Δ)`,
`√n (T*(y) - m̂ₙ) - √n K̄*/q → 0` (`bootstrapArmMean_linear_of_center`), and the data first order
conditions give `K̄ = 0` at the data. No term of the form `√n (sample mean - population mean)`
appears, so no almost sure rate is needed: the proof uses the strong law of large numbers for
finitely many functions, the conditional Chebyshev bound along the path and the deterministic
expansions of the tilt.

## Main definitions

* `pathData O ω`: the data path `ω` as a sample on `Unit`.
* `IsPathBootstrapLinear P O T ψ`: for almost every path, the bootstrap remainder of `T` with
  influence function `ψ` is small in conditional probability along the path.

## Main results

* `measureReal_le_sqrt_mul_abs_resampleMean_sub`: the conditional Chebyshev bound
  `P*(ρ ≤ √n |ḡ* - ḡ|) ≤ n⁻¹ ∑ g(Oₖ)² / ρ²`, for a function `g` that may depend on `n`.
* `resampleTendstoZero_pathData_resampleMean_sub`, `resampleBounded_pathData_sqrt_mul`,
  `resampleTendstoZero_pathData_sqrt_mul`: the path laws of large numbers and `√n` bounds.
* `ae_resampleTendstoZero_pathData_sub_integral`: the strong law and the resample law of large
  numbers along almost every path.
* `tendstoInDistribution_path_of_isBootstrapLinear`: Slutsky along a path.
* `IsPathBootstrapLinear.ae_tendstoInDistribution`: the almost sure conditional limit law.
* `IsPathBootstrapLinear.ae_tendstoInDistribution_const_sub`: the same for `c - T`.
* `bootstrapTilt_feasible_of_moments`, `resampleEventually_bootstrapTilt_of_moments`,
  `eventually_bootstrapTilt_of_moments`: localization of the dual minimizer from moments.
* `bootstrapTilt_linear_of_center`, `bootstrapArmMean_linear_of_center`: the linear expansions
  around a moving center.
* `tendsto_resampleMean_tiltWeight_sub`, `resampleTendstoZero_resampleMean_tiltWeight_sub`:
  transfers of the tilt.
* `isPathBootstrapLinear_bootstrapArmMean`: bootstrap linearity of the weighted arm mean along
  almost every path, from the model primitives.
* `ae_tendstoInDistribution_bootstrapArmMean`, `ae_tendstoInDistribution_bootstrapUnanchored`:
  the almost sure conditional limit laws `N(0, σ²)`.

## References

* B. Efron (1979), *Bootstrap methods: another look at the jackknife*, Annals of Statistics 7.
* P. J. Bickel and D. A. Freedman (1981), *Some asymptotic theory for the bootstrap*, Annals of
  Statistics 9.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Matrix Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace CausalInference

namespace PopulationAdjustment

open PointTreatment Bootstrap PosteriorLimit

variable {Ω 𝒪 : Type*}

/-! ### A data path as a sample on the one point space -/

/-- The data path `ω` as a sample on the one point space. -/
def pathData (O : ℕ → Ω → 𝒪) (ω : Ω) : ℕ → Unit → 𝒪 := fun k _ => O k ω

theorem resampleLaw_pathData [MeasurableSpace 𝒪] (O : ℕ → Ω → 𝒪) (ω : Ω) (n : ℕ) (u : Unit) :
    resampleLaw (pathData O ω) n u = resampleLaw O n ω := rfl

theorem sampleMean_pathData (f : 𝒪 → ℝ) (O : ℕ → Ω → 𝒪) (ω : Ω) (n : ℕ) (u : Unit) :
    sampleMean f (pathData O ω) n u = sampleMean f O n ω := rfl

theorem dataPrefix_pathData (O : ℕ → Ω → 𝒪) (ω : Ω) (n : ℕ) (u : Unit) :
    dataPrefix (pathData O ω) n u = dataPrefix O n ω := rfl

variable [MeasurableSpace 𝒪] {O : ℕ → Ω → 𝒪} {ω : Ω}

/-- **A fixed level along a path** gives the order statement at the point mass. -/
theorem resampleLikely_pathData_of {p : (n : ℕ) → Unit → (Fin n → 𝒪) → Prop} {κ : ℝ}
    (h : ∀ᶠ n in atTop, (resampleLaw O n ω).real {y | ¬ p n () y} < κ) :
    ResampleLikely (Measure.dirac ()) (pathData O ω) p κ := by
  filter_upwards [h] with n hn
  have : {u : Unit | κ ≤ (resampleLaw (pathData O ω) n u).real {y | ¬ p n u y}} = ∅ := by
    ext u
    cases u
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hn
  rw [this, measure_empty]
  exact bot_le

/-- **Conditional probability tending to one along a path** gives the order statement at the
point mass. -/
theorem resampleEventually_pathData_of {p : (n : ℕ) → Unit → (Fin n → 𝒪) → Prop}
    (h : ∀ κ : ℝ, 0 < κ → ∀ᶠ n in atTop, (resampleLaw O n ω).real {y | ¬ p n () y} < κ) :
    ResampleEventually (Measure.dirac ()) (pathData O ω) p := fun κ hκ =>
  resampleLikely_pathData_of (h κ hκ)

/-- **The order statement at the point mass** is conditional probability tending to one along
the path. -/
theorem ResampleEventually.pathData_lt {p : (n : ℕ) → Unit → (Fin n → 𝒪) → Prop}
    (h : ResampleEventually (Measure.dirac ()) (pathData O ω) p) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n in atTop, (resampleLaw O n ω).real {y | ¬ p n () y} < κ := by
  have hm : 0 < min κ (1 / 2) := lt_min hκ (by norm_num)
  filter_upwards [h _ hm] with n hn
  by_contra hle
  push Not at hle
  have hmem : () ∈ {u : Unit | min κ (1 / 2) ≤
      (resampleLaw (pathData O ω) n u).real {y | ¬ p n u y}} :=
    (min_le_left _ _).trans hle
  rw [Measure.dirac_apply_of_mem hmem] at hn
  have : ENNReal.ofReal (min κ (1 / 2)) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact (min_le_right _ _).trans_lt (by norm_num)
  exact absurd hn (not_le.2 this)

/-- Convergence in measure at the point mass is convergence of the value at the point. -/
theorem tendsto_of_tendstoInMeasure_dirac {f : ℕ → Unit → ℝ} {c : ℝ}
    (h : TendstoInMeasure (Measure.dirac ()) f atTop (fun _ => c)) :
    Tendsto (fun n => f n ()) atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h' := (tendstoInMeasure_iff_dist.1 h) ε hε
  filter_upwards [h'.eventually (gt_mem_nhds zero_lt_one)] with n hn
  by_contra hle
  push Not at hle
  have hmem : () ∈ {u : Unit | ε ≤ dist (f n u) c} := hle
  rw [Measure.dirac_apply_of_mem hmem] at hn
  exact lt_irrefl _ hn

/-- A convergent value at the point is convergence in measure at the point mass. -/
theorem tendstoInMeasure_dirac_of_tendsto {f : ℕ → Unit → ℝ} {c : ℝ}
    (h : Tendsto (fun n => f n ()) atTop (𝓝 c)) :
    TendstoInMeasure (Measure.dirac ()) f atTop (fun _ => c) :=
  tendstoInMeasure_of_tendsto_ae (fun n => (measurable_of_countable (f n)).aestronglyMeasurable)
    (ae_of_all _ fun u => by cases u; exact h)

/-! ### Laws of large numbers along a path -/

/-- **The conditional Chebyshev bound.** For `n > 0`, `ρ > 0` and every measurable `g`,
`P*(ρ ≤ √n |ḡ*ₙ - ḡₙ|) ≤ (n⁻¹ ∑_{k < n} g(Oₖ)²) / ρ²`. -/
theorem measureReal_le_sqrt_mul_abs_resampleMean_sub {g : 𝒪 → ℝ} (hg : Measurable g)
    (O : ℕ → Ω → 𝒪) {n : ℕ} (hn : 0 < n) (ω : Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    (resampleLaw O n ω).real {y | ρ ≤ √(n : ℝ) * |resampleMean g n y - sampleMean g O n ω|} ≤
      sampleMean (fun z => g z ^ 2) O n ω / ρ ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
  have hset : {y | ρ ≤ √(n : ℝ) * |resampleMean g n y - sampleMean g O n ω|} =
      {y | ρ / √(n : ℝ) ≤ |resampleMean g n y - sampleMean g O n ω|} := by
    ext y
    simp only [Set.mem_ofPred_eq]
    rw [div_le_iff₀ hs, mul_comm]
  have hS : 0 ≤ sampleMean (fun z => g z ^ 2) O n ω := by
    unfold sampleMean
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h := resampleLaw_le_abs_resampleMean_sub_le hg O hn ω (div_pos hρ hs)
  rw [hset, measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (le_of_eq ?_))
  congr 1
  rw [div_pow, Real.sq_sqrt hnR.le]
  field_simp

/-- **The path law of large numbers.** If `n⁻¹ ∑_{k < n} gₙ(Oₖ)²` is eventually bounded along the
path, then `ḡ*ₙ - ḡₙ → 0` in conditional probability along the path. -/
theorem resampleTendstoZero_pathData_resampleMean_sub {g : ℕ → 𝒪 → ℝ}
    (hg : ∀ n, Measurable (g n)) {K : ℝ}
    (hK : ∀ᶠ n in atTop, sampleMean (fun z => g n z ^ 2) O n ω ≤ K) :
    ResampleTendstoZero (Measure.dirac ()) (pathData O ω) fun n _ y =>
      resampleMean (g n) n y - sampleMean (g n) O n ω := fun ε hε =>
  resampleEventually_pathData_of fun κ hκ => by
    have hlim : Tendsto (fun n : ℕ => max K 0 / (ε ^ 2 * n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by positivity)
        tendsto_natCast_atTop_atTop)
    filter_upwards [hK, eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds hκ)] with n hn h1 h2
    have hn0 : 0 < n := h1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
    have hρ : 0 < ε * √(n : ℝ) := mul_pos hε hs
    have hb := measureReal_le_sqrt_mul_abs_resampleMean_sub (hg n) O hn0 ω hρ
    have hset : {y | ¬ |resampleMean (g n) n y - sampleMean (g n) O n ω| < ε} =
        {y | ε * √(n : ℝ) ≤ √(n : ℝ) * |resampleMean (g n) n y - sampleMean (g n) O n ω|} := by
      ext y
      simp only [Set.mem_ofPred_eq, not_lt]
      rw [mul_comm ε, mul_le_mul_iff_right₀ hs]
    rw [hset]
    refine hb.trans_lt (lt_of_le_of_lt ?_ h2)
    rw [mul_pow, Real.sq_sqrt hnR.le, mul_comm (ε ^ 2)]
    exact div_le_div_of_nonneg_right (hn.trans (le_max_left _ _)) (by positivity)

/-- **The path `√n` bound.** If `n⁻¹ ∑_{k < n} gₙ(Oₖ)²` is eventually bounded along the path,
then `√n (ḡ*ₙ - ḡₙ)` is bounded in conditional probability along the path. -/
theorem resampleBounded_pathData_sqrt_mul {g : ℕ → 𝒪 → ℝ} (hg : ∀ n, Measurable (g n)) {K : ℝ}
    (hK : ∀ᶠ n in atTop, sampleMean (fun z => g n z ^ 2) O n ω ≤ K) :
    ResampleBounded (Measure.dirac ()) (pathData O ω) fun n _ y =>
      √(n : ℝ) * (resampleMean (g n) n y - sampleMean (g n) O n ω) := fun κ hκ => by
  set R := √(2 * (max K 0 + 1) / κ) + 1 with hR
  have hR0 : 0 < R := by positivity
  have hR2 : 2 * (max K 0 + 1) / κ ≤ R ^ 2 := by
    have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (max K 0 + 1) / κ)
    nlinarith [Real.sqrt_nonneg (2 * (max K 0 + 1) / κ)]
  refine ⟨R, resampleLikely_pathData_of ?_⟩
  filter_upwards [hK, eventually_ge_atTop 1] with n hn h1
  have hn0 : 0 < n := h1
  refine lt_of_le_of_lt (measureReal_mono (fun y hy => ?_))
    ((measureReal_le_sqrt_mul_abs_resampleMean_sub (hg n) O hn0 ω hR0).trans_lt ?_)
  · simp only [Set.mem_ofPred_eq, not_le, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hy ⊢
    exact hy.le
  · rw [div_lt_iff₀ (by positivity)]
    have : 2 * (max K 0 + 1) ≤ κ * R ^ 2 := by
      rw [div_le_iff₀ hκ] at hR2; linarith
    linarith [hn.trans (le_max_left K 0), le_max_right K 0]

/-- **The path `√n` limit.** If `n⁻¹ ∑_{k < n} gₙ(Oₖ)² → 0` along the path, then
`√n (ḡ*ₙ - ḡₙ) → 0` in conditional probability along the path. -/
theorem resampleTendstoZero_pathData_sqrt_mul {g : ℕ → 𝒪 → ℝ} (hg : ∀ n, Measurable (g n))
    (hK : Tendsto (fun n => sampleMean (fun z => g n z ^ 2) O n ω) atTop (𝓝 0)) :
    ResampleTendstoZero (Measure.dirac ()) (pathData O ω) fun n _ y =>
      √(n : ℝ) * (resampleMean (g n) n y - sampleMean (g n) O n ω) := fun ε hε =>
  resampleEventually_pathData_of fun κ hκ => by
    have hlim : Tendsto (fun n => sampleMean (fun z => g n z ^ 2) O n ω / ε ^ 2) atTop (𝓝 0) := by
      simpa using hK.div_const (ε ^ 2)
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds hκ)] with n h1 h2
    refine lt_of_le_of_lt (measureReal_mono (fun y hy => ?_))
      ((measureReal_le_sqrt_mul_abs_resampleMean_sub (hg n) O h1 ω hε).trans_lt h2)
    simp only [Set.mem_ofPred_eq, not_lt, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hy ⊢
    exact hy

/-! ### Slutsky along a path -/

/-- Bootstrap linearity at the point mass is bootstrap linearity along the path. -/
theorem isBootstrapLinear_pathData_iff {T : (n : ℕ) → (Fin n → 𝒪) → ℝ} {ψ : 𝒪 → ℝ} :
    IsBootstrapLinear (Measure.dirac ()) (pathData O ω) T ψ ↔ ∀ ρ : ℝ, 0 < ρ →
      Tendsto (fun n => (resampleLaw O n ω).real
        {y | ρ ≤ |bootstrapRemainder T ψ O n ω y|}) atTop (𝓝 0) :=
  ⟨fun h ρ hρ => tendsto_of_tendstoInMeasure_dirac (h ρ hρ),
    fun h ρ hρ => tendstoInMeasure_dirac_of_tendsto (h ρ hρ)⟩

/-- A small remainder in conditional probability along the path, at the point mass, gives
bootstrap linearity along the path. -/
theorem isBootstrapLinear_pathData_of_resampleTendstoZero {T : (n : ℕ) → (Fin n → 𝒪) → ℝ}
    {ψ : 𝒪 → ℝ} (h : ResampleTendstoZero (Measure.dirac ()) (pathData O ω)
      fun n _ y => bootstrapRemainder T ψ O n ω y) :
    IsBootstrapLinear (Measure.dirac ()) (pathData O ω) T ψ := by
  refine isBootstrapLinear_pathData_iff.2 fun ρ hρ => ?_
  refine (tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le
    measureReal_nonneg, fun κ hκ => ?_⟩)
  filter_upwards [(h ρ hρ).pathData_lt hκ] with n hn
  refine lt_of_le_of_lt (measureReal_mono fun y hy => ?_) hn
  simp only [Set.mem_ofPred_eq, not_lt] at hy ⊢
  exact hy

/-- **Slutsky along a path.** If along the path `ω` the law of `√n (ψ̄*ₙ - ψ̄ₙ)` under resampling
converges weakly to `N` and `T` is bootstrap linear with influence function `ψ` along the path,
then the law of `√n (T*ₙ - T̂ₙ)` under resampling converges weakly to `N`. -/
theorem tendstoInDistribution_path_of_isBootstrapLinear {T : (n : ℕ) → (Fin n → 𝒪) → ℝ}
    (hT : ∀ n, Measurable (T n)) {ψ : 𝒪 → ℝ} (hψ : Measurable ψ) {N : Measure ℝ}
    [IsProbabilityMeasure N]
    (hclt : TendstoInDistribution (fun (n : ℕ) (y : Fin n → 𝒪) =>
      √(n : ℝ) * (resampleMean ψ n y - sampleMean ψ O n ω)) atTop (fun x => x)
      (fun n => resampleLaw O n ω) N)
    (hlin : IsBootstrapLinear (Measure.dirac ()) (pathData O ω) T ψ) :
    TendstoInDistribution (fun (n : ℕ) (y : Fin n → 𝒪) =>
      √(n : ℝ) * (T n y - T n (dataPrefix O n ω))) atTop (fun x => x)
      (fun n => resampleLaw O n ω) N := by
  have hint : ∀ (S : (n : ℕ) → (Fin n → 𝒪) → ℝ), (∀ n, Measurable (S n)) → ∀ (θ : ℕ → ℝ)
      (φ : ℝ → ℝ), Continuous φ → ∀ n : ℕ,
      ∫ x, φ (√(n : ℝ) • (x - θ n)) ∂bootstrapLaw S (pathData O ω) n () =
        ∫ y, φ (√(n : ℝ) * (S n y - θ n)) ∂resampleLaw O n ω := fun S hS θ φ hφ n => by
    rw [bootstrapLaw, integral_map (f := fun x => φ (√(n : ℝ) • (x - θ n))) (hS n).aemeasurable
      (hφ.comp (by fun_prop : Continuous fun x : ℝ => √(n : ℝ) • (x - θ n))).aestronglyMeasurable]
    simp only [smul_eq_mul]
    rfl
  have hS : IsBernsteinVonMisesWeak (Measure.dirac ())
      (bootstrapLaw (resampleMean ψ) (pathData O ω)) (sampleMean ψ (pathData O ω)) N := by
    refine ⟨fun _ _ => inferInstance, inferInstance, fun φ hφc hφb => ?_⟩
    · obtain ⟨C, hC⟩ := hφb
      refine tendstoInMeasure_dirac_of_tendsto ?_
      set b : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨φ, hφc⟩ (2 * C) fun x y => by
        rw [Real.dist_eq]
        simp only [ContinuousMap.coe_mk]
        rw [abs_le]
        constructor <;> linarith [abs_le.1 (hC x), abs_le.1 (hC y)]
      have h1 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
        hclt.forall_aemeasurable aemeasurable_id).1 hclt b
      simp only [b, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk] at h1
      refine h1.congr fun n => ?_
      exact (hint _ (measurable_resampleMean hψ) (fun n => sampleMean ψ O n ω) φ hφc n).symm
  have hTB := isBernsteinVonMisesWeak_bootstrapLaw_of_remainder (measurable_resampleMean hψ) hT
    hS hlin
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (((hT n).sub_const _).const_mul _).aemeasurable) aemeasurable_id).2 fun b => ?_
  have h2 := tendsto_of_tendstoInMeasure_dirac (hTB.tendsto b b.continuous
    ⟨‖b‖, fun x => by simpa [Real.norm_eq_abs] using b.norm_coe_le_norm x⟩)
  refine h2.congr fun n => ?_
  exact hint T hT (fun n => T n (dataPrefix O n ω)) b b.continuous n

variable [MeasurableSpace Ω]

/-- **Bootstrap linearity along almost every path**: for almost every data path `ω`, the
bootstrap remainder of `T` with influence function `ψ` tends to zero in conditional
probability along `ω`. -/
def IsPathBootstrapLinear (P : Measure Ω) (O : ℕ → Ω → 𝒪) (T : (n : ℕ) → (Fin n → 𝒪) → ℝ)
    (ψ : 𝒪 → ℝ) : Prop :=
  ∀ᵐ ω ∂P, IsBootstrapLinear (Measure.dirac ()) (pathData O ω) T ψ

/-- **The almost sure conditional limit law.** Let `O` be an i.i.d. sample, `T` measurable and
`ψ` measurable with `E[ψ(O_0)²] < ∞`. If `T` is bootstrap linear with influence function `ψ`
along almost every path, then for almost every path the law of `√n (T*ₙ - T̂ₙ)` under
resampling converges weakly to `N(0, Var ψ(O_0))`. -/
theorem IsPathBootstrapLinear.ae_tendstoInDistribution {P : Measure Ω} [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) {T : (n : ℕ) → (Fin n → 𝒪) → ℝ} (hT : ∀ n, Measurable (T n))
    {ψ : 𝒪 → ℝ} (hψ : Measurable ψ) (hψ2 : MemLp (fun ω => ψ (O 0 ω)) 2 P)
    (h : IsPathBootstrapLinear P O T ψ) :
    ∀ᵐ ω ∂P, TendstoInDistribution (fun (n : ℕ) (y : Fin n → 𝒪) =>
      √(n : ℝ) * (T n y - T n (dataPrefix O n ω))) atTop (fun x => x)
      (fun n => resampleLaw O n ω) (gaussianReal 0 (Var[fun ω => ψ (O 0 ω); P]).toNNReal) := by
  filter_upwards [h, ae_tendstoInDistribution_resampleMean hO hψ hψ2] with ω h1 h2
  exact tendstoInDistribution_path_of_isBootstrapLinear hT hψ h2 h1

/-- **Constants minus a path bootstrap linear statistic.** If `T` is bootstrap linear with
influence function `ψ` along almost every path, so is `c - T` with influence function `-ψ`. -/
theorem IsPathBootstrapLinear.const_sub {P : Measure Ω} {T : (n : ℕ) → (Fin n → 𝒪) → ℝ}
    {ψ : 𝒪 → ℝ} (h : IsPathBootstrapLinear P O T ψ) (c : ℝ) :
    IsPathBootstrapLinear P O (fun n y => c - T n y) (fun z => -ψ z) := by
  filter_upwards [h] with ω hω
  refine isBootstrapLinear_pathData_iff.2 fun ρ hρ => ?_
  refine (isBootstrapLinear_pathData_iff.1 hω ρ hρ).congr fun n => ?_
  have e : ∀ y, bootstrapRemainder (fun n y => c - T n y) (fun z => -ψ z) O n ω y =
      -bootstrapRemainder T ψ O n ω y := fun y => by
    simp only [bootstrapRemainder, resampleMean, sampleMean, Finset.sum_neg_distrib]
    ring
  simp only [e, abs_neg]

/-- **The almost sure conditional limit law of `c - T`**, for a constant `c` (a comparator mean
reported in aggregate): under the hypotheses of `IsPathBootstrapLinear.ae_tendstoInDistribution`,
for almost every path the law of `√n ((c - T*ₙ) - (c - T̂ₙ))` under resampling converges weakly
to `N(0, Var ψ(O_0))`. -/
theorem IsPathBootstrapLinear.ae_tendstoInDistribution_const_sub {P : Measure Ω}
    [IsProbabilityMeasure P] (hO : IsIIDSample O P) {T : (n : ℕ) → (Fin n → 𝒪) → ℝ}
    (hT : ∀ n, Measurable (T n)) {ψ : 𝒪 → ℝ} (hψ : Measurable ψ)
    (hψ2 : MemLp (fun ω => ψ (O 0 ω)) 2 P) (h : IsPathBootstrapLinear P O T ψ) (c : ℝ) :
    ∀ᵐ ω ∂P, TendstoInDistribution (fun (n : ℕ) (y : Fin n → 𝒪) =>
      √(n : ℝ) * ((c - T n y) - (c - T n (dataPrefix O n ω)))) atTop (fun x => x)
      (fun n => resampleLaw O n ω) (gaussianReal 0 (Var[fun ω => ψ (O 0 ω); P]).toNNReal) := by
  have h' := (h.const_sub c).ae_tendstoInDistribution hO (fun n => (hT n).const_sub c) hψ.neg
    hψ2.neg
  have hv : Var[fun ω => (-ψ) (O 0 ω); P] = Var[fun ω => ψ (O 0 ω); P] :=
    variance_neg (X := fun ω => ψ (O 0 ω)) (μ := P)
  rwa [hv] at h'

/-! ### Deterministic steps around a moving center -/

section Deterministic

variable {𝒳 : Type*} {p : ℕ}

/-- **Sphere separation from resample moments around a center `c`.** Let `M` satisfy the
quadratic lower bound `lam r² ≤ uᵀ M u` on the sphere `‖u‖ = r`, with `p r B ≤ 1`. If the
resample means of `w_c Δⱼ` are below `lam r / (16 (p + 1))` and those of `w_c Δⱼ Δₖ` are within
`lam / (2 (p² + 1))` of `M`, then the resample admits positive balancing weights and its dual
minimizer lies within `r` of `c`. -/
theorem bootstrapTilt_feasible_of_moments {φ : 𝒳 → Fin p → ℝ} {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) (c : Fin p → ℝ) (M : Matrix (Fin p) (Fin p) ℝ) {lam r : ℝ}
    (hlam : 0 < lam) (hr : 0 < r) (hrB : p * (r * B) ≤ 1)
    (hquad : ∀ u : Fin p → ℝ, ‖u‖ = r → lam * r ^ 2 ≤ ∑ j, ∑ k, u j * u k * M j k)
    {n : ℕ} (hn : 0 < n) (y : Fin n → 𝒳 × Bool × ℝ)
    (hs : ∀ j, |resampleMean (fun z => tiltWeight φ t 0 c z.1 * (φ z.1 j - t j)) n y| <
      lam * r / (16 * ((p : ℝ) + 1)))
    (hM : ∀ j k, |resampleMean (fun z => tiltWeight φ t 0 c z.1 * (φ z.1 j - t j) *
      (φ z.1 k - t k)) n y - M j k| < lam / (2 * ((p : ℝ) ^ 2 + 1))) :
    (∃ q ∈ balancingSet (fun i : Fin n => φ (y i).1 - t), ∀ i, 0 < q i) ∧
      ‖bootstrapTilt φ t n y - c‖ < r := by
  set w₀ : 𝒳 → ℝ := tiltWeight φ t 0 c with hw₀
  set ηs := lam * r / (16 * ((p : ℝ) + 1)) with hηs
  set ηM := lam / (2 * ((p : ℝ) ^ 2 + 1)) with hηM
  have hsep : ∀ b, ‖b - c‖ = r → resampleMean (fun z => tiltWeight φ t 0 c z.1) n y <
      resampleMean (fun z => tiltWeight φ t 0 b z.1) n y := by
    intro b hb
    set u := b - c with hu
    have hbu : b = c + u := by rw [hu]; abel
    have hpt : ∀ i, w₀ (y i).1 + (∑ j, u j * (w₀ (y i).1 * (φ (y i).1 j - t j)) +
        1 / 4 * ∑ j, ∑ k, u j * u k *
          (w₀ (y i).1 * (φ (y i).1 j - t j) * (φ (y i).1 k - t k))) ≤
        tiltWeight φ t 0 b (y i).1 := fun i => by
      set v := u ⬝ᵥ (φ (y i).1 - t) with hv
      have hv1 : |v| ≤ 1 := (abs_dotProduct_feature_le hB u (y i).1).trans (by rw [hb]; exact hrB)
      have hq := quarter_sq_le_exp_sub_one_sub hv1
      have hlin : ∑ j, u j * (w₀ (y i).1 * (φ (y i).1 j - t j)) = w₀ (y i).1 * v := by
        simp only [hv, dotProduct, Pi.sub_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hquad' : ∑ j, ∑ k, u j * u k *
          (w₀ (y i).1 * (φ (y i).1 j - t j) * (φ (y i).1 k - t k)) = w₀ (y i).1 * v ^ 2 := by
        simp only [hv, dotProduct, Pi.sub_apply]
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hlin, hquad', hbu, tiltWeight_add, ← hv]
      have hw0 : 0 < w₀ (y i).1 := tiltWeight_pos _ _ _ _ _
      nlinarith [mul_le_mul_of_nonneg_left hq hw0.le]
    have hmono := resampleMean_mono y (f := fun z => w₀ z.1 + (∑ j, u j * (w₀ z.1 *
      (φ z.1 j - t j)) + 1 / 4 * ∑ j, ∑ k, u j * u k *
        (w₀ z.1 * (φ z.1 j - t j) * (φ z.1 k - t k)))) (g := fun z => tiltWeight φ t 0 b z.1) hpt
    simp only [resampleMean_add, resampleMean_sum, resampleMean_const_mul] at hmono
    set sv : Fin p → ℝ := fun j => resampleMean (fun z => w₀ z.1 * (φ z.1 j - t j)) n y
    set My : Fin p → Fin p → ℝ := fun j k =>
      resampleMean (fun z => w₀ z.1 * (φ z.1 j - t j) * (φ z.1 k - t k)) n y
    have hu_j : ∀ j, |u j| ≤ r := fun j => by
      rw [← hb]; exact abs_apply_le_of_norm_le le_rfl j
    have hlinb : |∑ j, u j * sv j| ≤ p * r * ηs := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j, |u j * sv j| ≤ ∑ _j : Fin p, r * ηs := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]; exact mul_le_mul (hu_j j) (hs j).le (abs_nonneg _) hr.le
        _ = p * r * ηs := by simp [Finset.card_univ]; ring
    have hquadb : |∑ j, ∑ k, u j * u k * My j k - ∑ j, ∑ k, u j * u k * M j k| ≤
        p ^ 2 * r ^ 2 * ηM := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j, |∑ k, u j * u k * My j k - ∑ k, u j * u k * M j k|
          ≤ ∑ _j : Fin p, ∑ _k : Fin p, r * r * ηM := Finset.sum_le_sum fun j _ => by
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [← mul_sub, abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul (hu_j j) (hu_j k) (abs_nonneg _) hr.le)
              (hM j k).le (abs_nonneg _) (by positivity)
        _ = p ^ 2 * r ^ 2 * ηM := by simp [Finset.card_univ]; ring
    have key1 : p * r * ηs = lam * r ^ 2 * p / (16 * ((p : ℝ) + 1)) := by rw [hηs]; ring
    have key2 : p ^ 2 * r ^ 2 * ηM = lam * r ^ 2 * (p ^ 2 / (2 * ((p : ℝ) ^ 2 + 1))) := by
      rw [hηM]; ring
    have hp1 : (p : ℝ) / (16 * ((p : ℝ) + 1)) ≤ 1 / 16 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hp2 : (p : ℝ) ^ 2 / (2 * ((p : ℝ) ^ 2 + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hlr : 0 < lam * r ^ 2 := by positivity
    have e1 : p * r * ηs ≤ lam * r ^ 2 / 16 := by
      rw [key1, mul_div_assoc]; nlinarith
    have e2 : p ^ 2 * r ^ 2 * ηM ≤ lam * r ^ 2 / 2 := by
      rw [key2]; nlinarith
    have hq' := hquad u hb
    have hA := (abs_le.1 hlinb).1
    have hB2 := (abs_le.1 hquadb).1
    change resampleMean (fun z => w₀ z.1) n y < _
    linarith
  exact bootstrapTilt_feasible_and_norm_sub_lt φ t hn y hr hsep

end Deterministic

/-! ### The linear expansions around a moving center -/

section Abstract

variable {𝒳 : Type*} {p : ℕ} [MeasurableSpace 𝒳] {P : Measure Ω} {O : ℕ → Ω → 𝒳 × Bool × ℝ}

/-- **The linear expansion of the bootstrap dual minimizer around a moving center.** Let
`c n ω` be centers with `‖c‖ ≤ R` near which the resample dual minimizer localizes, let the
resample second moments at `c` approach an invertible `M`, and let `√n s` be bounded, with
`s_j` the resample mean of `w_c Δⱼ`. Then for `u = β*(y) - c`, `√n ‖u‖` is bounded and every
coordinate of `√n (u + M⁻¹ s)` is small, in conditional probability, in probability. -/
theorem bootstrapTilt_linear_of_center {φ : 𝒳 → Fin p → ℝ} {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) (c : ℕ → Ω → Fin p → ℝ) {R : ℝ}
    (M : Matrix (Fin p) (Fin p) ℝ) (hMu : IsUnit M.det)
    (hloc : ∀ ε : ℝ, 0 < ε → ResampleEventually P O fun n ω y => 0 < n ∧
      (∃ q ∈ balancingSet (fun i : Fin n => φ (y i).1 - t), ∀ i, 0 < q i) ∧
        ‖bootstrapTilt φ t n y - c n ω‖ < ε ∧ ‖c n ω‖ ≤ R)
    (hMT : ∀ j k, ResampleTendstoZero P O fun n ω y => resampleMean (fun z =>
      tiltWeight φ t 0 (c n ω) z.1 * (φ z.1 j - t j) * (φ z.1 k - t k)) n y - M j k)
    (hsB : ∀ j, ResampleBounded P O fun n ω y => √(n : ℝ) *
      resampleMean (fun z => tiltWeight φ t 0 (c n ω) z.1 * (φ z.1 j - t j)) n y) :
    ResampleBounded P O (fun n ω y => √(n : ℝ) * ‖bootstrapTilt φ t n y - c n ω‖) ∧
    ∀ l, ResampleTendstoZero P O fun n ω y =>
      √(n : ℝ) * ((bootstrapTilt φ t n y - c n ω) l + (M⁻¹ *ᵥ fun j => resampleMean (fun z =>
        tiltWeight φ t 0 (c n ω) z.1 * (φ z.1 j - t j)) n y) l) := by
  set Mi := M⁻¹ with hMi
  set Lc := ∑ l, ∑ j, |Mi l j| + 1 with hLc
  have hLc0 : 0 < Lc := by positivity
  have hcol : ∀ j, ∑ l, |Mi l j| ≤ Lc := fun j => by
    have : ∑ l, |Mi l j| ≤ ∑ l, ∑ j, |Mi l j| := Finset.sum_le_sum fun l _ =>
      Finset.single_le_sum (f := fun j => |Mi l j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    linarith
  have hrow : ∀ l, ∑ j, |Mi l j| ≤ Lc := fun l => by
    have : ∑ j, |Mi l j| ≤ ∑ l, ∑ j, |Mi l j| :=
      Finset.single_le_sum (f := fun l => ∑ j, |Mi l j|) (fun _ _ => by positivity)
        (Finset.mem_univ l)
    linarith
  set B' := |B| with hB'
  have hBB' : ∀ x, ‖φ x - t‖ ≤ B' := fun x => (hB x).trans (le_abs_self B)
  have hB'0 : 0 ≤ B' := abs_nonneg B
  set C := Real.exp (p * (R * B')) * (p * B') ^ 2 * B' with hC
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  set r₀ := 1 / (p * B' + 1) with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  have hΔ : ∀ x j, |φ x j - t j| ≤ B' := fun x j => abs_apply_le_of_norm_le (hBB' x) j
  set s : (n : ℕ) → Ω → (Fin n → 𝒳 × Bool × ℝ) → Fin p → ℝ :=
    fun n ω y j => resampleMean (fun z => tiltWeight φ t 0 (c n ω) z.1 * (φ z.1 j - t j)) n y
    with hs
  set My : (n : ℕ) → Ω → (Fin n → 𝒳 × Bool × ℝ) → Fin p → Fin p → ℝ :=
    fun n ω y j k => resampleMean (fun z => tiltWeight φ t 0 (c n ω) z.1 * (φ z.1 j - t j) *
      (φ z.1 k - t k)) n y with hMy
  set u : (n : ℕ) → Ω → (Fin n → 𝒳 × Bool × ℝ) → Fin p → ℝ :=
    fun n ω y => bootstrapTilt φ t n y - c n ω with hu
  have huT : ResampleTendstoZero P O fun n ω y => ‖u n ω y‖ := fun ε hε =>
    (hloc ε hε).mono fun _ _ _ h => by rw [abs_norm]; exact h.2.2.1
  set Z : (n : ℕ) → Ω → (Fin n → 𝒳 × Bool × ℝ) → ℝ :=
    fun n ω y => p * C * ‖u n ω y‖ + ∑ j, ∑ k, |My n ω y j k - M j k| with hZ
  have hZT : ResampleTendstoZero P O fun n ω y => Z n ω y :=
    (huT.const_mul _).add (ResampleTendstoZero.sum _ fun j _ =>
      ResampleTendstoZero.sum _ fun k _ => (hMT j k).abs)
  have hgood := (hloc r₀ hr₀0).and (hZT (1 / (2 * (p * Lc + 1))) (by positivity))
  have hdet : ∀ n ω (y : Fin n → 𝒳 × Bool × ℝ), 0 < n →
      (∃ q ∈ balancingSet (fun i : Fin n => φ (y i).1 - t), ∀ i, 0 < q i) →
      ‖u n ω y‖ < r₀ → ‖c n ω‖ ≤ R →
      (∀ l, |u n ω y l + (Mi *ᵥ s n ω y) l| ≤ Lc * (Z n ω y * ‖u n ω y‖)) := by
    intro n ω y hn hfeas hur hcR l
    have hpu : p * (‖u n ω y‖ * B') ≤ 1 := by
      have : p * (‖u n ω y‖ * B') ≤ p * (r₀ * B') := by gcongr
      refine this.trans ?_
      have h2 : p * (r₀ * B') = r₀ * (p * B') := by ring
      rw [h2, hr₀, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith
    have hW : Real.exp (p * (‖c n ω‖ * B')) ≤ Real.exp (p * (R * B')) :=
      Real.exp_le_exp.2 (by gcongr)
    have he : ∀ j, |s n ω y j + (M *ᵥ u n ω y) j| ≤ Z n ω y * ‖u n ω y‖ := fun j => by
      have hfoc := resampleMean_tiltWeight_bootstrapTilt_eq_zero φ t hfeas j
      have hexp := abs_resampleMean_tiltWeight_expansion_le hBB' (c n ω) (u n ω y) y
        (fun z => φ z.1 j - t j) hpu
      have hb : bootstrapTilt φ t n y = c n ω + u n ω y := by simp [hu]
      rw [← hb, hfoc] at hexp
      have hbar : resampleMean (fun z => |φ z.1 j - t j|) n y ≤ B' := by
        calc _ ≤ resampleMean (fun _ => B') n y := resampleMean_mono y fun i => hΔ _ j
          _ = B' := resampleMean_const y hn B'
      have hexp' : |s n ω y j + ∑ k, u n ω y k * My n ω y j k| ≤ C * ‖u n ω y‖ ^ 2 := by
        have h0 : s n ω y j + ∑ k, u n ω y k * My n ω y j k = -(0 - s n ω y j -
            ∑ k, u n ω y k * My n ω y j k) := by ring
        rw [h0, abs_neg]
        refine hexp.trans ?_
        calc _ ≤ Real.exp (p * (R * B')) * (p * (‖u n ω y‖ * B')) ^ 2 * B' :=
              mul_le_mul (mul_le_mul_of_nonneg_right hW (by positivity)) hbar
                (resampleMean_nonneg y fun i => abs_nonneg _) (by positivity)
          _ = C * ‖u n ω y‖ ^ 2 := by rw [hC]; ring
      have hsplit : s n ω y j + (M *ᵥ u n ω y) j = (s n ω y j + ∑ k, u n ω y k * My n ω y j k) -
          ∑ k, u n ω y k * (My n ω y j k - M j k) := by
        simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
        have : ∑ k, M j k * u n ω y k = ∑ k, u n ω y k * M j k :=
          Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [this]; ring
      have hrest : |∑ k, u n ω y k * (My n ω y j k - M j k)| ≤
          ‖u n ω y‖ * ∑ j, ∑ k, |My n ω y j k - M j k| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ k, |u n ω y k * (My n ω y j k - M j k)| ≤
              ∑ k, ‖u n ω y‖ * |My n ω y j k - M j k| :=
              Finset.sum_le_sum fun k _ => by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (abs_apply_le_of_norm_le le_rfl k)
                  (abs_nonneg _)
          _ = ‖u n ω y‖ * ∑ k, |My n ω y j k - M j k| := by rw [Finset.mul_sum]
          _ ≤ ‖u n ω y‖ * ∑ j, ∑ k, |My n ω y j k - M j k| :=
              mul_le_mul_of_nonneg_left (Finset.single_le_sum
                (f := fun j => ∑ k, |My n ω y j k - M j k|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))
                (norm_nonneg _)
      rw [hsplit]
      refine (abs_sub _ _).trans ?_
      have hpC : C * ‖u n ω y‖ ^ 2 ≤ p * C * ‖u n ω y‖ * ‖u n ω y‖ := by
        have hp1 : (1 : ℝ) ≤ p ∨ p = 0 := by
          rcases Nat.eq_zero_or_pos p with h | h
          · right; simp [h]
          · left; exact_mod_cast h
        rcases hp1 with h | h
        · nlinarith [norm_nonneg (u n ω y), mul_nonneg hC0 (sq_nonneg ‖u n ω y‖)]
        · have : C = 0 := by simp [hC, h]
          rw [this]; simp
      calc |s n ω y j + ∑ k, u n ω y k * My n ω y j k| +
            |∑ k, u n ω y k * (My n ω y j k - M j k)|
          ≤ p * C * ‖u n ω y‖ * ‖u n ω y‖ + ‖u n ω y‖ * ∑ j, ∑ k, |My n ω y j k - M j k| := by
            linarith
        _ = Z n ω y * ‖u n ω y‖ := by rw [hZ]; ring
    have hsol : u n ω y + Mi *ᵥ s n ω y = Mi *ᵥ (s n ω y + M *ᵥ u n ω y) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hMi, Matrix.nonsing_inv_mul M hMu,
        Matrix.one_mulVec, add_comm]
    have := congrFun hsol l
    simp only [Pi.add_apply] at this
    rw [this]
    refine (abs_mulVec_apply_le _ _ l).trans ?_
    calc ∑ j, |Mi l j| * |(s n ω y + M *ᵥ u n ω y) j| ≤ ∑ j, |Mi l j| * (Z n ω y * ‖u n ω y‖) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (he j) (abs_nonneg _)
      _ = (∑ j, |Mi l j|) * (Z n ω y * ‖u n ω y‖) := by rw [Finset.sum_mul]
      _ ≤ Lc * (Z n ω y * ‖u n ω y‖) := mul_le_mul_of_nonneg_right (hrow l)
          (mul_nonneg (by rw [hZ]; positivity) (norm_nonneg _))
  have hubound : ResampleEventually P O fun n ω y =>
      |√(n : ℝ) * ‖u n ω y‖| ≤ abs (2 * Lc * ∑ j, |√(n : ℝ) * s n ω y j|) := by
    refine hgood.mono fun n ω y ⟨⟨hn, hfeas, hur, hcR⟩, hZs⟩ => ?_
    have hl := hdet n ω y hn hfeas hur hcR
    have hZ0 : 0 ≤ Z n ω y := by rw [hZ]; positivity
    rw [abs_of_nonneg hZ0] at hZs
    have hsq := Real.sqrt_nonneg (n : ℝ)
    have hnorm : ‖u n ω y‖ ≤ p * (Lc * (Z n ω y * ‖u n ω y‖)) + Lc * ∑ j, |s n ω y j| := by
      refine (norm_le_sum_abs _).trans ?_
      calc ∑ l, |u n ω y l| ≤ ∑ l, (Lc * (Z n ω y * ‖u n ω y‖) + ∑ j, |Mi l j| * |s n ω y j|) :=
            Finset.sum_le_sum fun l _ => by
              have h1 : |u n ω y l| ≤ |u n ω y l + (Mi *ᵥ s n ω y) l| + |(Mi *ᵥ s n ω y) l| := by
                have := abs_sub (u n ω y l + (Mi *ᵥ s n ω y) l) ((Mi *ᵥ s n ω y) l)
                simpa using this
              linarith [hl l, abs_mulVec_apply_le Mi (s n ω y) l]
        _ = p * (Lc * (Z n ω y * ‖u n ω y‖)) + ∑ j, (∑ l, |Mi l j|) * |s n ω y j| := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Finset.sum_comm]
            simp only [Finset.sum_mul]
        _ ≤ p * (Lc * (Z n ω y * ‖u n ω y‖)) + Lc * ∑ j, |s n ω y j| := by
            rw [Finset.mul_sum]
            gcongr with j
            exact hcol j
    have hsmall : p * (Lc * Z n ω y) ≤ 1 / 2 := by
      have h1 : p * Lc * Z n ω y ≤ (p * Lc + 1) * Z n ω y :=
        mul_le_mul_of_nonneg_right (by linarith) hZ0
      have h2 : (p * Lc + 1) * Z n ω y < 1 / 2 := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (p * Lc + 1))] at hZs
        nlinarith
      nlinarith
    have hu2 : ‖u n ω y‖ ≤ 2 * Lc * ∑ j, |s n ω y j| := by
      have : p * (Lc * (Z n ω y * ‖u n ω y‖)) ≤ 1 / 2 * ‖u n ω y‖ := by
        have := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (u n ω y))
        nlinarith
      nlinarith
    rw [abs_of_nonneg (mul_nonneg hsq (norm_nonneg _)), abs_of_nonneg (by positivity)]
    calc √(n : ℝ) * ‖u n ω y‖ ≤ √(n : ℝ) * (2 * Lc * ∑ j, |s n ω y j|) :=
          mul_le_mul_of_nonneg_left hu2 hsq
      _ = 2 * Lc * ∑ j, |√(n : ℝ) * s n ω y j| := by
          simp only [abs_mul, abs_of_nonneg hsq, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hBdd : ResampleBounded P O fun n ω y => √(n : ℝ) * ‖u n ω y‖ :=
    ((ResampleBounded.sum _ fun j _ => (hsB j).abs).const_mul (2 * Lc)).of_le hubound
  refine ⟨hBdd, fun l => ?_⟩
  have hT := (hZT.mul_bounded hBdd).const_mul Lc
  refine hT.of_le (hgood.mono fun n ω y ⟨⟨hn, hfeas, hur, hcR⟩, _⟩ => ?_)
  have hl := hdet n ω y hn hfeas hur hcR l
  have hsq := Real.sqrt_nonneg (n : ℝ)
  have hZ0 : 0 ≤ Z n ω y := by rw [hZ]; positivity
  have hR : 0 ≤ Lc * (Z n ω y * (√(n : ℝ) * ‖u n ω y‖)) := by positivity
  change |√(n : ℝ) * (u n ω y l + (Mi *ᵥ s n ω y) l)| ≤
    |Lc * (Z n ω y * (√(n : ℝ) * ‖u n ω y‖))|
  rw [abs_mul, abs_of_nonneg hsq, abs_of_nonneg hR]
  calc √(n : ℝ) * |u n ω y l + (Mi *ᵥ s n ω y) l| ≤ √(n : ℝ) * (Lc * (Z n ω y * ‖u n ω y‖)) :=
        mul_le_mul_of_nonneg_left hl hsq
    _ = Lc * (Z n ω y * (√(n : ℝ) * ‖u n ω y‖)) := by ring

/-- **The linear expansion of the bootstrap weighted arm mean around a moving center.** Under the
hypotheses of `bootstrapTilt_linear_of_center`, let `m n ω` be centers of the outcome,
`g = 1{A = a} (Y - m)`, and let the resample means of `w_c g Δₖ` tend to `κₖ`, the resample
mean of `w_c 1{A = a}` tend to `q > 0`, the resample mean of `|g|` be bounded and `√n` times the
resample mean of `K = w_c g - κ ⬝ M⁻¹ (w_c Δ)` be bounded. Then
`√n (T*(y) - m) - √n K̄*/q → 0` in conditional probability, in probability. -/
theorem bootstrapArmMean_linear_of_center {φ : 𝒳 → Fin p → ℝ} {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) (a : Bool) (c : ℕ → Ω → Fin p → ℝ) (m : ℕ → Ω → ℝ) {R : ℝ}
    (M : Matrix (Fin p) (Fin p) ℝ) (hMu : IsUnit M.det)
    (hloc : ∀ ε : ℝ, 0 < ε → ResampleEventually P O fun n ω y => 0 < n ∧
      (∃ q ∈ balancingSet (fun i : Fin n => φ (y i).1 - t), ∀ i, 0 < q i) ∧
        ‖bootstrapTilt φ t n y - c n ω‖ < ε ∧ ‖c n ω‖ ≤ R)
    (hMT : ∀ j k, ResampleTendstoZero P O fun n ω y => resampleMean (fun z =>
      tiltWeight φ t 0 (c n ω) z.1 * (φ z.1 j - t j) * (φ z.1 k - t k)) n y - M j k)
    (hsB : ∀ j, ResampleBounded P O fun n ω y => √(n : ℝ) *
      resampleMean (fun z => tiltWeight φ t 0 (c n ω) z.1 * (φ z.1 j - t j)) n y)
    (κ : Fin p → ℝ) {qa : ℝ} (hqa0 : 0 < qa)
    (hR : ∀ k, ResampleTendstoZero P O fun n ω y => resampleMean (fun z =>
      tiltWeight φ t 0 (c n ω) z.1 * (armIndObs a z * (z.2.2 - m n ω)) * (φ z.1 k - t k)) n y -
        κ k)
    (hDT0 : ResampleTendstoZero P O fun n ω y =>
      resampleMean (fun z => tiltWeight φ t 0 (c n ω) z.1 * armIndObs a z) n y - qa)
    (hgB : ResampleBounded P O fun n ω y =>
      resampleMean (fun z => |armIndObs a z * (z.2.2 - m n ω)|) n y)
    (hV : ResampleBounded P O fun n ω y => √(n : ℝ) * resampleMean (fun z =>
      tiltWeight φ t 0 (c n ω) z.1 * (armIndObs a z * (z.2.2 - m n ω)) -
        κ ⬝ᵥ (M⁻¹ *ᵥ fun j => tiltWeight φ t 0 (c n ω) z.1 * (φ z.1 j - t j))) n y) :
    ResampleTendstoZero P O fun n ω y => √(n : ℝ) * (bootstrapArmMean φ t a n y - m n ω) -
      √(n : ℝ) * (resampleMean (fun z => tiltWeight φ t 0 (c n ω) z.1 *
        (armIndObs a z * (z.2.2 - m n ω)) -
          κ ⬝ᵥ (M⁻¹ *ᵥ fun j => tiltWeight φ t 0 (c n ω) z.1 * (φ z.1 j - t j))) n y / qa) := by
  obtain ⟨hBddu, hL⟩ := bootstrapTilt_linear_of_center hB c M hMu hloc hMT hsB
  set Mi := M⁻¹ with hMi
  set B' := |B| with hB'
  have hBB' : ∀ x, ‖φ x - t‖ ≤ B' := fun x => (hB x).trans (le_abs_self B)
  have hB'0 : 0 ≤ B' := abs_nonneg B
  set W := Real.exp (p * (R * B')) with hW
  have hW0 : 0 ≤ W := by positivity
  set r₀ := 1 / (p * B' + 1) with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  have hpu : ∀ v : Fin p → ℝ, ‖v‖ < r₀ → p * (‖v‖ * B') ≤ 1 := fun v hv => by
    have : p * (‖v‖ * B') ≤ p * (r₀ * B') := by gcongr
    refine this.trans ?_
    have h2 : p * (r₀ * B') = r₀ * (p * B') := by ring
    rw [h2, hr₀, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  have hWc : ∀ n ω, ‖c n ω‖ ≤ R → Real.exp (p * (‖c n ω‖ * B')) ≤ W := fun n ω h =>
    Real.exp_le_exp.2 (by gcongr)
  set u : (n : ℕ) → Ω → (Fin n → 𝒳 × Bool × ℝ) → Fin p → ℝ :=
    fun n ω y => bootstrapTilt φ t n y - c n ω with hu
  have huT : ResampleTendstoZero P O fun n ω y => ‖u n ω y‖ := fun ε hε =>
    (hloc ε hε).mono fun _ _ _ h => by rw [abs_norm]; exact h.2.2.1
  set g : ℕ → Ω → 𝒳 × Bool × ℝ → ℝ := fun n ω z => armIndObs a z * (z.2.2 - m n ω) with hg
  set w : ℕ → Ω → 𝒳 → ℝ := fun n ω => tiltWeight φ t 0 (c n ω) with hw
  set s : (n : ℕ) → Ω → (Fin n → 𝒳 × Bool × ℝ) → Fin p → ℝ :=
    fun n ω y j => resampleMean (fun z => w n ω z.1 * (φ z.1 j - t j)) n y with hs
  set ρ : (n : ℕ) → Ω → (Fin n → 𝒳 × Bool × ℝ) → Fin p → ℝ :=
    fun n ω y k => resampleMean (fun z => w n ω z.1 * g n ω z * (φ z.1 k - t k)) n y with hρ
  set G : (n : ℕ) → Ω → (Fin n → 𝒳 × Bool × ℝ) → ℝ := fun n ω y =>
    resampleMean (fun z => tiltWeight φ t 0 (bootstrapTilt φ t n y) z.1 * g n ω z) n y with hG
  set D : (n : ℕ) → Ω → (Fin n → 𝒳 × Bool × ℝ) → ℝ := fun n ω y =>
    resampleMean (fun z => tiltWeight φ t 0 (bootstrapTilt φ t n y) z.1 * armIndObs a z) n y
    with hD
  set A0 : (n : ℕ) → Ω → (Fin n → 𝒳 × Bool × ℝ) → ℝ :=
    fun n ω y => resampleMean (fun z => w n ω z.1 * g n ω z) n y with hA0
  have hbt : ∀ n ω y, bootstrapTilt φ t n y = c n ω + u n ω y := fun n ω y => by simp [hu]
  have hIaB : ResampleBounded P O fun n _ y => resampleMean (fun z => |armIndObs a z|) n y :=
    fun κ' hκ' => ⟨1, ((hloc 1 one_pos).mono fun n ω y h => by
      have h1 : |resampleMean (fun z => |armIndObs a z|) n y| ≤
          resampleMean (fun _ => (1 : ℝ)) n y :=
        abs_resampleMean_le y fun i => by
          rcases armIndObs_eq_zero_or_one a (y i) with h | h <;> rw [h] <;> simp
      rwa [resampleMean_const y h.1] at h1) κ' hκ'⟩
  have hE1 : ResampleTendstoZero P O fun n ω y =>
      √(n : ℝ) * (G n ω y - A0 n ω y - ∑ k, u n ω y k * ρ n ω y k) := by
    have hY := (((hBddu.mul_tendstoZero huT).mul_bounded hgB).const_mul (W * (p * B') ^ 2))
    refine hY.of_le (((hloc r₀ hr₀0)).mono fun n ω y h => ?_)
    obtain ⟨_, _, hur, hcR⟩ := h
    have hexp := abs_resampleMean_tiltWeight_expansion_le hBB' (c n ω) (u n ω y) y (g n ω)
      (hpu _ hur)
    rw [← hbt] at hexp
    have hsq := Real.sqrt_nonneg (n : ℝ)
    have hrm : 0 ≤ resampleMean (fun z => |g n ω z|) n y :=
      resampleMean_nonneg y fun i => abs_nonneg _
    have hRHS : 0 ≤ W * (p * B') ^ 2 * (√(n : ℝ) * ‖u n ω y‖ * ‖u n ω y‖ *
        resampleMean (fun z => |g n ω z|) n y) := by positivity
    change |√(n : ℝ) * (G n ω y - A0 n ω y - ∑ k, u n ω y k * ρ n ω y k)| ≤
      |W * (p * B') ^ 2 * (√(n : ℝ) * ‖u n ω y‖ * ‖u n ω y‖ *
        resampleMean (fun z => |g n ω z|) n y)|
    rw [abs_mul, abs_of_nonneg hsq, abs_of_nonneg hRHS]
    calc √(n : ℝ) * |G n ω y - A0 n ω y - ∑ k, u n ω y k * ρ n ω y k|
        ≤ √(n : ℝ) * (Real.exp (p * (‖c n ω‖ * B')) * (p * (‖u n ω y‖ * B')) ^ 2 *
            resampleMean (fun z => |g n ω z|) n y) :=
          mul_le_mul_of_nonneg_left hexp hsq
      _ ≤ √(n : ℝ) * (W * (p * (‖u n ω y‖ * B')) ^ 2 *
            resampleMean (fun z => |g n ω z|) n y) := by
          gcongr
          exact hWc n ω hcR
      _ = _ := by ring
  have hDT : ResampleTendstoZero P O fun n ω y => D n ω y - qa := by
    have hY := ((huT.mul_bounded hIaB).const_mul (W * (2 * (p * B'))))
    have h1 : ResampleTendstoZero P O fun n ω y =>
        D n ω y - resampleMean (fun z => w n ω z.1 * armIndObs a z) n y := by
      refine hY.of_le ((hloc r₀ hr₀0).mono fun n ω y h => ?_)
      obtain ⟨_, _, hur, hcR⟩ := h
      have hexp := abs_resampleMean_tiltWeight_sub_le hBB' (c n ω) (u n ω y) y (armIndObs a)
        (hpu _ hur)
      rw [← hbt] at hexp
      have hrm : 0 ≤ resampleMean (fun z => |armIndObs a z|) n y :=
        resampleMean_nonneg y fun i => abs_nonneg _
      change |D n ω y - resampleMean (fun z => w n ω z.1 * armIndObs a z) n y| ≤
        |W * (2 * (p * B')) * (‖u n ω y‖ * resampleMean (fun z => |armIndObs a z|) n y)|
      rw [abs_of_nonneg (by positivity : 0 ≤ W * (2 * (p * B')) *
        (‖u n ω y‖ * resampleMean (fun z => |armIndObs a z|) n y))]
      calc |D n ω y - resampleMean (fun z => w n ω z.1 * armIndObs a z) n y|
          ≤ Real.exp (p * (‖c n ω‖ * B')) * (2 * (p * (‖u n ω y‖ * B'))) *
              resampleMean (fun z => |armIndObs a z|) n y := hexp
        _ ≤ W * (2 * (p * (‖u n ω y‖ * B'))) * resampleMean (fun z => |armIndObs a z|) n y := by
          gcongr
          exact hWc n ω hcR
        _ = _ := by ring
    refine (h1.add hDT0).of_le (ResampleEventually.of_eventually
      (Eventually.of_forall fun n ω y => le_of_eq ?_))
    congr 1
    simp only [hw]
    ring
  have hBk : ∀ k, ResampleBounded P O fun n ω y => √(n : ℝ) * u n ω y k := fun k =>
    hBddu.of_le (ResampleEventually.of_eventually (Eventually.of_forall fun n ω y => by
      rw [abs_mul, abs_mul, abs_norm]
      exact mul_le_mul_of_nonneg_left (abs_apply_le_of_norm_le le_rfl k) (abs_nonneg _)))
  have hXi : ResampleTendstoZero P O fun n ω y =>
      √(n : ℝ) * (G n ω y - A0 n ω y - ∑ k, u n ω y k * ρ n ω y k) +
        ∑ k, κ k * (√(n : ℝ) * (u n ω y k + (Mi *ᵥ s n ω y) k)) +
        ∑ k, √(n : ℝ) * u n ω y k * (ρ n ω y k - κ k) :=
    (hE1.add (ResampleTendstoZero.sum _ fun k _ => (hL k).const_mul (κ k))).add
      (ResampleTendstoZero.sum _ fun k _ => (hBk k).mul_tendstoZero (by
        have := hR k
        simpa only [hρ, hw, hg, mul_assoc] using this))
  set Kf : ℕ → Ω → 𝒳 × Bool × ℝ → ℝ := fun n ω z => w n ω z.1 * g n ω z -
    κ ⬝ᵥ (Mi *ᵥ fun j => w n ω z.1 * (φ z.1 j - t j)) with hKf
  have hqV : ∀ n ω (y : Fin n → 𝒳 × Bool × ℝ),
      qa * (resampleMean (Kf n ω) n y / qa) = A0 n ω y - κ ⬝ᵥ (Mi *ᵥ s n ω y) := fun n ω y => by
    rw [mul_div_cancel₀ _ hqa0.ne', hKf, resampleMean_sub, resampleMean_dotProduct_mulVec]
  have hGid : ∀ n ω (y : Fin n → 𝒳 × Bool × ℝ), √(n : ℝ) * G n ω y =
      √(n : ℝ) * (qa * (resampleMean (Kf n ω) n y / qa)) +
        (√(n : ℝ) * (G n ω y - A0 n ω y - ∑ k, u n ω y k * ρ n ω y k) +
          ∑ k, κ k * (√(n : ℝ) * (u n ω y k + (Mi *ᵥ s n ω y) k)) +
          ∑ k, √(n : ℝ) * u n ω y k * (ρ n ω y k - κ k)) := fun n ω y => by
    rw [hqV]
    have hsum : ∑ k, κ k * (√(n : ℝ) * (u n ω y k + (Mi *ᵥ s n ω y) k)) +
        ∑ k, √(n : ℝ) * u n ω y k * (ρ n ω y k - κ k) =
        √(n : ℝ) * ∑ k, u n ω y k * ρ n ω y k + √(n : ℝ) * (κ ⬝ᵥ (Mi *ᵥ s n ω y)) := by
      rw [← Finset.sum_add_distrib, dotProduct, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    linear_combination -hsum
  have hTq : ∀ n ω (y : Fin n → 𝒳 × Bool × ℝ), D n ω y ≠ 0 →
      bootstrapArmMean φ t a n y - m n ω = G n ω y / D n ω y := fun n ω y hD0 => by
    rw [bootstrapArmMean_eq_div]
    have hDe : resampleMean (fun z => armIndObs a z *
        tiltWeight φ t 0 (bootstrapTilt φ t n y) z.1) n y = D n ω y := by
      simp only [hD, mul_comm]
    have hGe : G n ω y = resampleMean (fun z => armIndObs a z *
        tiltWeight φ t 0 (bootstrapTilt φ t n y) z.1 * z.2.2) n y - m n ω * D n ω y := by
      rw [← hDe, ← resampleMean_const_mul, ← resampleMean_sub]
      simp only [hG, hg]
      congr 1
      funext z
      ring
    rw [hDe, hGe]
    field_simp
  have hV' : ResampleBounded P O fun n ω y => √(n : ℝ) * (resampleMean (Kf n ω) n y / qa) :=
    (hV.const_mul (1 / qa)).of_le (ResampleEventually.of_eventually
      (Eventually.of_forall fun n ω y => le_of_eq (by congr 1; simp only [hKf, hw, hg]; ring)))
  have hY := (hXi.abs.add ((hV'.abs).mul_tendstoZero hDT.abs)).const_mul (2 / qa)
  refine hY.of_le ((hDT (qa / 2) (by positivity)).mono fun n ω y hDq => ?_)
  have hDpos : qa / 2 < D n ω y := by
    have := (abs_lt.1 hDq).1
    linarith
  have hD0 : D n ω y ≠ 0 := (lt_trans (by positivity) hDpos).ne'
  have hDp : 0 < D n ω y := lt_trans (by positivity) hDpos
  set Xi := √(n : ℝ) * (G n ω y - A0 n ω y - ∑ k, u n ω y k * ρ n ω y k) +
    ∑ k, κ k * (√(n : ℝ) * (u n ω y k + (Mi *ᵥ s n ω y) k)) +
    ∑ k, √(n : ℝ) * u n ω y k * (ρ n ω y k - κ k) with hXidef
  set V := √(n : ℝ) * (resampleMean (Kf n ω) n y / qa) with hVdef
  have hX : √(n : ℝ) * (bootstrapArmMean φ t a n y - m n ω) - V =
      Xi / D n ω y + V * (qa - D n ω y) / D n ω y := by
    rw [hXidef, hVdef, hTq n ω y hD0, mul_div_assoc', hGid n ω y]
    field_simp
    ring
  have hRHS : 0 ≤ 2 / qa * (|Xi| + |V| * |D n ω y - qa|) := by positivity
  change |√(n : ℝ) * (bootstrapArmMean φ t a n y - m n ω) - V| ≤
    |2 / qa * (|Xi| + |V| * |D n ω y - qa|)|
  rw [hX, abs_of_nonneg hRHS]
  have hinv : 1 / D n ω y ≤ 2 / qa := by
    rw [div_le_div_iff₀ hDp hqa0]; linarith
  calc |Xi / D n ω y + V * (qa - D n ω y) / D n ω y|
      ≤ |Xi| * (1 / D n ω y) + |V| * |D n ω y - qa| * (1 / D n ω y) := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_div, abs_div, abs_mul, abs_sub_comm qa, abs_of_pos hDp]
        ring
    _ ≤ |Xi| * (2 / qa) + |V| * |D n ω y - qa| * (2 / qa) := by gcongr
    _ = 2 / qa * (|Xi| + |V| * |D n ω y - qa|) := by ring

end Abstract

/-! ### Consistency of the dual minimizer from moments -/

section Consistency

variable {𝒳 : Type*} {p : ℕ} [MeasurableSpace 𝒳]

/-- A deterministic sequence tending to zero tends to zero in conditional probability. -/
theorem resampleTendstoZero_of_tendsto {𝒪' : Type*} [MeasurableSpace 𝒪'] {P : Measure Ω}
    {O : ℕ → Ω → 𝒪'} {x : ℕ → ℝ} (h : Tendsto x atTop (𝓝 0)) :
    ResampleTendstoZero P O fun n _ _ => x n := fun ε hε =>
  ResampleEventually.of_eventually ((h.eventually (Metric.ball_mem_nhds 0 hε)).mono
    fun n hn _ _ => by simpa [Real.dist_eq] using hn)

/-- A deterministic sequence that is eventually bounded is bounded in conditional
probability. -/
theorem resampleBounded_of_eventually_abs_le {𝒪' : Type*} [MeasurableSpace 𝒪'] {P : Measure Ω}
    {O : ℕ → Ω → 𝒪'} {x : ℕ → ℝ} {K : ℝ} (h : ∀ᶠ n in atTop, |x n| ≤ K) :
    ResampleBounded P O fun n _ _ => x n := fun κ hκ =>
  ⟨K, ResampleEventually.of_eventually (h.mono fun _ hn _ _ => hn) κ hκ⟩

/-- The radius used for localization: at most `ε`, with `p r B ≤ 1`. -/
theorem exists_radius (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ p * (r * B) ≤ 1 := by
  refine ⟨min ε (1 / (p * |B| + 1)), lt_min hε (by positivity), min_le_left _ _, ?_⟩
  set r := min ε (1 / (p * |B| + 1))
  have hr0 : 0 ≤ r := (lt_min hε (by positivity)).le
  have h1 : r ≤ 1 / (p * |B| + 1) := min_le_right _ _
  calc p * (r * B) ≤ p * (r * |B|) := by gcongr; exact le_abs_self B
    _ = r * (p * |B|) := by ring
    _ ≤ 1 / (p * |B| + 1) * (p * |B|) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith

/-- **Localization of the resample dual minimizer from moments.** Let `M` satisfy
`lam ‖u‖² ≤ uᵀ M u`. If the resample means of `w_c Δⱼ` tend to `0` and those of `w_c Δⱼ Δₖ` tend to
`M` in conditional probability, then with conditional probability tending to one the resample
admits positive balancing weights and its dual minimizer lies within `ε` of `c`. -/
theorem resampleEventually_bootstrapTilt_of_moments {P : Measure Ω}
    {O : ℕ → Ω → 𝒳 × Bool × ℝ} {φ : 𝒳 → Fin p → ℝ} {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) (c : Fin p → ℝ) (M : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hquad : ∀ u : Fin p → ℝ, lam * ‖u‖ ^ 2 ≤ ∑ j, ∑ k, u j * u k * M j k)
    (hs : ∀ j, ResampleTendstoZero P O fun n _ y =>
      resampleMean (fun z => tiltWeight φ t 0 c z.1 * (φ z.1 j - t j)) n y)
    (hM : ∀ j k, ResampleTendstoZero P O fun n _ y => resampleMean (fun z =>
      tiltWeight φ t 0 c z.1 * (φ z.1 j - t j) * (φ z.1 k - t k)) n y - M j k)
    {ε : ℝ} (hε : 0 < ε) :
    ResampleEventually P O fun n _ y => 0 < n ∧
      (∃ q ∈ balancingSet (fun i : Fin n => φ (y i).1 - t), ∀ i, 0 < q i) ∧
        ‖bootstrapTilt φ t n y - c‖ < ε := by
  obtain ⟨r, hr, hrε, hrB⟩ := exists_radius (p := p) B hε
  have hEn : ResampleEventually P O fun n (_ : Ω) (_ : Fin n → 𝒳 × Bool × ℝ) => 0 < n :=
    ResampleEventually.of_eventually ((eventually_ge_atTop 1).mono fun n hn _ _ => hn)
  have hEs := ResampleEventually.forall_finite fun j => hs j (lam * r / (16 * ((p : ℝ) + 1)))
    (by positivity)
  have hEM := ResampleEventually.forall_finite fun j => ResampleEventually.forall_finite fun k =>
    hM j k (lam / (2 * ((p : ℝ) ^ 2 + 1))) (by positivity)
  refine ((hEn.and hEs).and hEM).mono fun n ω y ⟨⟨hn, hsj⟩, hMjk⟩ => ?_
  obtain ⟨hf, hl⟩ := bootstrapTilt_feasible_of_moments hB c M hlam hr hrB
    (fun u hu => by simpa [hu] using hquad u) hn y hsj (fun j k => hMjk j k)
  exact ⟨hn, hf, hl.trans_le hrε⟩

omit [MeasurableSpace 𝒳] in
/-- **Localization of the sample dual minimizer from moments**: the deterministic counterpart of
`resampleEventually_bootstrapTilt_of_moments` along a sequence of samples. -/
theorem eventually_bootstrapTilt_of_moments {φ : 𝒳 → Fin p → ℝ} {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) (c : Fin p → ℝ) (M : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hquad : ∀ u : Fin p → ℝ, lam * ‖u‖ ^ 2 ≤ ∑ j, ∑ k, u j * u k * M j k)
    (yn : (n : ℕ) → Fin n → 𝒳 × Bool × ℝ)
    (hs : ∀ j, Tendsto (fun n =>
      resampleMean (fun z => tiltWeight φ t 0 c z.1 * (φ z.1 j - t j)) n (yn n)) atTop (𝓝 0))
    (hM : ∀ j k, Tendsto (fun n => resampleMean (fun z =>
      tiltWeight φ t 0 c z.1 * (φ z.1 j - t j) * (φ z.1 k - t k)) n (yn n)) atTop (𝓝 (M j k)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 0 < n ∧
      (∃ q ∈ balancingSet (fun i : Fin n => φ (yn n i).1 - t), ∀ i, 0 < q i) ∧
        ‖bootstrapTilt φ t n (yn n) - c‖ < ε := by
  obtain ⟨r, hr, hrε, hrB⟩ := exists_radius (p := p) B hε
  have hEs : ∀ᶠ n in atTop, ∀ j, |resampleMean (fun z => tiltWeight φ t 0 c z.1 *
      (φ z.1 j - t j)) n (yn n)| < lam * r / (16 * ((p : ℝ) + 1)) :=
    eventually_all.2 fun j => ((hs j).eventually (Metric.ball_mem_nhds 0
      (by positivity : (0 : ℝ) < lam * r / (16 * ((p : ℝ) + 1))))).mono
      fun n hn => by simpa [Real.dist_eq] using hn
  have hEM : ∀ᶠ n in atTop, ∀ j k, |resampleMean (fun z => tiltWeight φ t 0 c z.1 *
      (φ z.1 j - t j) * (φ z.1 k - t k)) n (yn n) - M j k| < lam / (2 * ((p : ℝ) ^ 2 + 1)) :=
    eventually_all.2 fun j => eventually_all.2 fun k =>
      ((hM j k).eventually (Metric.ball_mem_nhds _
        (by positivity : (0 : ℝ) < lam / (2 * ((p : ℝ) ^ 2 + 1))))).mono
        fun n hn => by simpa [Real.dist_eq] using hn
  filter_upwards [eventually_ge_atTop 1, hEs, hEM] with n hn hsj hMjk
  obtain ⟨hf, hl⟩ := bootstrapTilt_feasible_of_moments hB c M hlam hr hrB
    (fun u hu => by simpa [hu] using hquad u) hn (yn n) hsj hMjk
  exact ⟨hn, hf, hl.trans_le hrε⟩

end Consistency

/-! ### Laws of large numbers along a path and transfers of the tilt -/

/-- **The path law of large numbers.** For an i.i.d. sample and a measurable square integrable
`f`, almost every path has `n⁻¹ ∑ f(Oₖ) → E f` and, along it, the resample mean of `f` tends
to `E f` in conditional probability. -/
theorem ae_resampleTendstoZero_pathData_sub_integral {P : Measure Ω} [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) {f : 𝒪 → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 (P.map (O 0))) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sampleMean f O n ω) atTop (𝓝 (∫ z, f z ∂(P.map (O 0)))) ∧
      ResampleTendstoZero (Measure.dirac ()) (pathData O ω) fun n _ y =>
        resampleMean f n y - ∫ z, f z ∂(P.map (O 0)) := by
  have h2 := memLp_comp_of_map hO hf hf2
  have hs1 := hO.tendsto_ae_smul_sum hf (h2.integrable one_le_two)
  have hs2 := hO.tendsto_ae_smul_sum (hf.pow_const 2) h2.integrable_sq
  filter_upwards [hs1, hs2] with ω h1 h2'
  have e1 : Tendsto (fun n => sampleMean f O n ω) atTop (𝓝 (∫ z, f z ∂(P.map (O 0)))) := by
    rw [← integral_comp_of_map hO hf]
    simpa only [sampleMean, smul_eq_mul] using h1
  refine ⟨e1, ?_⟩
  have e2 : Tendsto (fun n => sampleMean (fun z => f z ^ 2) O n ω) atTop
      (𝓝 (P[fun ω => f (O 0 ω) ^ 2])) := by
    simpa only [sampleMean, smul_eq_mul] using h2'
  have hK := e2.eventually (eventually_le_nhds (lt_add_one (P[fun ω => f (O 0 ω) ^ 2])))
  have hA := resampleTendstoZero_pathData_resampleMean_sub (g := fun _ => f) (fun _ => hf) hK
  refine (hA.add (resampleTendstoZero_of_tendsto (tendsto_sub_nhds_zero_iff.2 e1))).of_le
    (ResampleEventually.of_eventually (Eventually.of_forall fun n _ y => le_of_eq ?_))
  rw [sub_add_sub_cancel]

/-- A resample mean of a function bounded by `C` is bounded in conditional probability. -/
theorem resampleBounded_resampleMean_of_abs_le {𝒪' : Type*} [MeasurableSpace 𝒪']
    {P : Measure Ω} {O : ℕ → Ω → 𝒪'} {f : ℕ → Ω → 𝒪' → ℝ} {C : ℝ}
    (h : ∀ n ω z, |f n ω z| ≤ C) :
    ResampleBounded P O fun n ω y => resampleMean (f n ω) n y :=
  (resampleBounded_const C).of_le (ResampleEventually.of_eventually
    ((eventually_ge_atTop 1).mono fun n hn ω y => by
      have h1 := abs_resampleMean_le y (f := f n ω) (g := fun _ => C) fun i => h n ω (y i)
      rw [resampleMean_const y hn] at h1
      exact h1.trans (le_abs_self C)))

section Transfer

variable {𝒳 : Type*} {p : ℕ}

/-- **Transfer of the tilt along a sequence of samples.** If `bₙ → β₀` and the means of `|gₙ|`
over the samples `yₙ` are eventually bounded, then the means of `w_{bₙ} gₙ` and `w_{β₀} gₙ`
over `yₙ` have the same limit behavior. -/
theorem tendsto_resampleMean_tiltWeight_sub {φ : 𝒳 → Fin p → ℝ} {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) (β₀ : Fin p → ℝ) {b : ℕ → Fin p → ℝ}
    (hb : Tendsto b atTop (𝓝 β₀)) (yn : (n : ℕ) → Fin n → 𝒳 × Bool × ℝ)
    {g : ℕ → 𝒳 × Bool × ℝ → ℝ} {K : ℝ}
    (hK : ∀ᶠ n in atTop, resampleMean (fun z => |g n z|) n (yn n) ≤ K) :
    Tendsto (fun n => resampleMean (fun z => tiltWeight φ t 0 (b n) z.1 * g n z) n (yn n) -
      resampleMean (fun z => tiltWeight φ t 0 β₀ z.1 * g n z) n (yn n)) atTop (𝓝 0) := by
  set B' := |B|
  have hBB' : ∀ x, ‖φ x - t‖ ≤ B' := fun x => (hB x).trans (le_abs_self B)
  set C := Real.exp (p * (‖β₀‖ * B')) * (2 * (p * B')) with hC
  have hu : Tendsto (fun n => ‖b n - β₀‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hb
  have hlim : Tendsto (fun n => C * ‖b n - β₀‖ * max K 0) atTop (𝓝 0) := by
    simpa using (hu.const_mul C).mul_const (max K 0)
  have hsmall : ∀ᶠ n in atTop, p * (‖b n - β₀‖ * B') ≤ 1 := by
    have : Tendsto (fun n => p * (‖b n - β₀‖ * B')) atTop (𝓝 0) := by
      simpa using (hu.mul_const B').const_mul (p : ℝ)
    exact this.eventually (eventually_le_nhds one_pos)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hK, hsmall] with n hn hs
  have h := abs_resampleMean_tiltWeight_sub_le hBB' β₀ (b n - β₀) (yn n) (g n) hs
  rw [add_sub_cancel] at h
  rw [Real.norm_eq_abs]
  refine h.trans ?_
  have hr : 0 ≤ resampleMean (fun z => |g n z|) n (yn n) :=
    resampleMean_nonneg _ fun i => abs_nonneg _
  calc Real.exp (p * (‖β₀‖ * B')) * (2 * (p * (‖b n - β₀‖ * B'))) *
        resampleMean (fun z => |g n z|) n (yn n)
      = C * ‖b n - β₀‖ * resampleMean (fun z => |g n z|) n (yn n) := by rw [hC]; ring
    _ ≤ C * ‖b n - β₀‖ * max K 0 := by
        gcongr
        exact hn.trans (le_max_left _ _)

/-- **Transfer of the tilt in conditional probability.** If `‖bₙ - β₀‖ → 0` and the resample
mean of `|gₙ|` is bounded, in conditional probability, then the resample means of `w_{bₙ} gₙ`
and `w_{β₀} gₙ` differ by a small term. -/
theorem resampleTendstoZero_resampleMean_tiltWeight_sub {P : Measure Ω}
    {O : ℕ → Ω → 𝒳 × Bool × ℝ} [MeasurableSpace 𝒳] {φ : 𝒳 → Fin p → ℝ} {t : Fin p → ℝ}
    {B : ℝ} (hB : ∀ x, ‖φ x - t‖ ≤ B) (β₀ : Fin p → ℝ) {b : ℕ → Ω → Fin p → ℝ}
    (hb : ResampleTendstoZero P O fun n ω _ => ‖b n ω - β₀‖)
    {g : ℕ → Ω → 𝒳 × Bool × ℝ → ℝ}
    (hg : ResampleBounded P O fun n ω y => resampleMean (fun z => |g n ω z|) n y) :
    ResampleTendstoZero P O fun n ω y =>
      resampleMean (fun z => tiltWeight φ t 0 (b n ω) z.1 * g n ω z) n y -
        resampleMean (fun z => tiltWeight φ t 0 β₀ z.1 * g n ω z) n y := by
  set B' := |B|
  have hBB' : ∀ x, ‖φ x - t‖ ≤ B' := fun x => (hB x).trans (le_abs_self B)
  set C := Real.exp (p * (‖β₀‖ * B')) * (2 * (p * B')) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ((hb.mul_bounded hg).const_mul C).of_le
    ((hb (1 / (p * B' + 1)) (by positivity)).mono fun n ω y h => ?_)
  rw [abs_norm] at h
  have hs : p * (‖b n ω - β₀‖ * B') ≤ 1 := by
    have h1 : p * (‖b n ω - β₀‖ * B') ≤ p * (1 / (p * B' + 1) * B') := by gcongr
    refine h1.trans ?_
    rw [show (p : ℝ) * (1 / (p * B' + 1) * B') = p * B' / (p * B' + 1) by ring,
      div_le_one (by positivity)]
    linarith
  have hd := abs_resampleMean_tiltWeight_sub_le hBB' β₀ (b n ω - β₀) y (g n ω) hs
  rw [add_sub_cancel] at hd
  have hr : 0 ≤ resampleMean (fun z => |g n ω z|) n y := resampleMean_nonneg _ fun i => abs_nonneg _
  have hR : 0 ≤ C * (‖b n ω - β₀‖ * resampleMean (fun z => |g n ω z|) n y) := by positivity
  rw [abs_of_nonneg hR]
  refine hd.trans (le_of_eq ?_)
  rw [hC]; ring

/-- `|c ⬝ᵥ (A *ᵥ v)| ≤ (∑ₗ ∑ⱼ |cₗ| |Aₗⱼ|) V` when every `|vⱼ| ≤ V`. -/
theorem abs_dotProduct_mulVec_le (c : Fin p → ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    {v : Fin p → ℝ} {V : ℝ} (hv : ∀ j, |v j| ≤ V) :
    |c ⬝ᵥ (A *ᵥ v)| ≤ (∑ l, ∑ j, |c l| * |A l j|) * V := by
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  calc |c l| * |∑ j, A l j * v j| ≤ |c l| * ∑ j, |A l j| * V := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = ∑ j, |c l| * |A l j| * V := by rw [Finset.mul_sum]; simp only [mul_assoc]

end Transfer

/-! ### Bootstrap linearity of the weighted arm mean along almost every path -/

section ArmMean

variable {𝒳 : Type*} {p : ℕ} [MeasurableSpace 𝒳]

/-- `|x| ≤ a |y| + b` gives `x² ≤ 2 a² y² + 2 b²`. -/
theorem sq_le_two_mul_sq_add_of_abs_le {x y a b : ℝ} (h : |x| ≤ a * |y| + b) :
    x ^ 2 ≤ 2 * a ^ 2 * y ^ 2 + 2 * b ^ 2 := by
  have h1 : x ^ 2 ≤ (a * |y| + b) ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h2 : (a * |y|) ^ 2 = a ^ 2 * y ^ 2 := by rw [mul_pow, sq_abs]
  nlinarith [sq_nonneg (a * |y| - b)]

/-- **Bootstrap linearity of the weighted arm mean along almost every path.** Under the model
primitives of the asymptotic normality theorem of the weighted arm mean (an i.i.d. sample, a
measurable feature with `‖φ(x) - t‖ ≤ B`, the margin condition, a positive probability of the
arm and a square integrable outcome), for almost every data path the bootstrap remainder of the
weighted arm mean with influence function `IF` tends to zero in conditional probability. -/
theorem isPathBootstrapLinear_bootstrapArmMean {P : Measure Ω} [IsProbabilityMeasure P]
    {O : ℕ → Ω → 𝒳 × Bool × ℝ} (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ}
    (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ} (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ}
    (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)}) (a : Bool)
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0))) :
    IsPathBootstrapLinear P O (bootstrapArmMean φ t a)
      (weightedArmInfluence (P.map (O 0)) φ t a) := by
  have hν1 : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  have hAL := sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin a hq hy
  set ν := P.map (O 0) with hν
  set β₀ := tiltMinimizer ν φ t with hβ₀
  set M := tiltedSecondMoment ν φ t β₀ with hM
  set m₀ := tiltArmMean ν φ t a β₀ with hm₀
  set qa := weightedArmMass ν φ t a with hqa
  set κ := weightedCoupling ν φ t a with hκ
  set ψ := weightedArmInfluence ν φ t a with hψ
  set B' := |B| with hB'
  have hBB' : ∀ x, ‖φ x - t‖ ≤ B' := fun x => (hB x).trans (le_abs_self B)
  have hB'0 : 0 ≤ B' := abs_nonneg B
  have hΔ : ∀ x j, |φ x j - t j| ≤ B' := fun x j => abs_apply_le_of_norm_le (hBB' x) j
  set W0 := Real.exp (p * (‖β₀‖ * B')) with hW0
  have hw0 : ∀ x, 0 < tiltWeight φ t 0 β₀ x ∧ tiltWeight φ t 0 β₀ x ≤ W0 := fun x =>
    ⟨tiltWeight_pos _ _ _ _ _, (tiltWeight_mem_Icc (hBB' x) le_rfl).2⟩
  have hW00 : 0 ≤ W0 := by positivity
  have hqa0 : 0 < qa := integral_armIndObs_mul_tiltWeight_pos hφ hB β₀ hq
  have hMu : IsUnit M.det :=
    isUnit_iff_ne_zero.2 (det_tiltedSecondMoment_ne_zero hφ hB hδ hmargin β₀)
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
  -- the functions of the laws of large numbers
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
  have hb5 : ∀ (z : 𝒳 × Bool × ℝ) k,
      |armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (φ z.1 k - t k)| ≤ W0 * B' := fun z k => by
    rw [abs_mul, abs_mul, abs_of_pos (hw0 z.1).1]
    have h1 : |armIndObs a z| * tiltWeight φ t 0 β₀ z.1 ≤ W0 := by
      have := hA1 z
      have := hw0 z.1
      nlinarith [abs_nonneg (armIndObs a z)]
    exact mul_le_mul h1 (hΔ _ k) (abs_nonneg _) hW00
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
  have L5 := ae_all_iff.2 fun k => ae_resampleTendstoZero_pathData_sub_integral hO
    (f := fun z => armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (φ z.1 k - t k))
    ((hmA.mul hmw).mul (hmΔ k)) (memLp_two_of_abs_le ((hmA.mul hmw).mul (hmΔ k)) fun z => hb5 z k)
  have L7 := ae_all_iff.2 fun k => ae_resampleTendstoZero_pathData_sub_integral hO
    (f := fun z => armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (z.2.2 - m₀) * (φ z.1 k - t k))
    (((hmA.mul hmw).mul (hmY.sub_const _)).mul (hmΔ k))
    (hlin _ (((hmA.mul hmw).mul (hmY.sub_const _)).mul (hmΔ k)) (W0 * B') (W0 * B' * |m₀|)
      fun z => by
        have h := hb5 z k
        have e : armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (z.2.2 - m₀) * (φ z.1 k - t k) =
            armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (φ z.1 k - t k) * (z.2.2 - m₀) := by ring
        rw [e, abs_mul]
        calc _ ≤ W0 * B' * |z.2.2 - m₀| := mul_le_mul_of_nonneg_right h (abs_nonneg _)
          _ ≤ W0 * B' * (|z.2.2| + |m₀|) := by gcongr; exact abs_sub _ _
          _ = _ := by ring)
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
  have hY2m := memLp_comp_of_map hO hmY hy
  have LY := hO.tendsto_ae_smul_sum (hmY.pow_const 2) hY2m.integrable_sq
  have Lψ := hO.tendsto_ae_smul_sum (hAL.measurable.pow_const 2) hAL.memLp.integrable_sq
  filter_upwards [L1, L2, L3, L5, L7, L8, L9, LY, Lψ] with ω h1 h2 h3 h5 h7 h8 h9 hY2 hψ2
  -- the data along the path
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
  set R := ‖β₀‖ + 1 with hR
  have hRn : ∀ᶠ n in atTop, ‖bh n‖ ≤ R := (hlocd 1 one_pos).mono fun n h => by
    have := norm_sub_norm_le (bh n) β₀
    have := h.2.2
    linarith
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
  -- conditional statements along the path
  have hThb : ∀ᶠ n in atTop, |Th n| ≤ |m₀| + 1 :=
    (hT.eventually (Metric.ball_mem_nhds m₀ one_pos)).mono fun n hn => by
      rw [Real.dist_eq] at hn
      have := abs_sub_abs_le_abs_sub (Th n) m₀
      linarith
  have hbpath : ResampleTendstoZero (Measure.dirac ()) (pathData O ω)
      fun n _ _ => ‖bh n - β₀‖ :=
    resampleTendstoZero_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.1 hbt)
  have hYb : ResampleBounded (Measure.dirac ()) (pathData O ω)
      fun n _ y => resampleMean (fun z => |z.2.2|) n y :=
    (h9.2.bounded.add (resampleBounded_const _)).of_le (ResampleEventually.of_eventually
      (Eventually.of_forall fun _ _ _ => by rw [sub_add_cancel]))
  set A0 := (B' + 1) * (|m₀| + 2) with hA0
  have hA0B : B' + 1 ≤ A0 := by
    rw [hA0]; nlinarith [abs_nonneg m₀]
  have hA0m : (B' + 1) * (|m₀| + 1) ≤ A0 := by
    rw [hA0]; nlinarith
  have hbnd : ∀ g : ℕ → 𝒳 × Bool × ℝ → ℝ,
      (∀ᶠ n in atTop, ∀ z, |g n z| ≤ A0 * |z.2.2| + A0) →
      ResampleBounded (Measure.dirac ()) (pathData O ω)
        fun n _ y => resampleMean (fun z => |g n z|) n y := fun g hg =>
    ((hYb.const_mul A0).add (resampleBounded_const A0)).of_le (ResampleEventually.of_eventually
      ((hg.and (eventually_ge_atTop 1)).mono fun n hgn _ y => by
        have h0 : 0 ≤ resampleMean (fun z => |g n z|) n y :=
          resampleMean_nonneg _ fun i => abs_nonneg _
        have h1 : resampleMean (fun z => |g n z|) n y ≤
            A0 * resampleMean (fun z => |z.2.2|) n y + A0 := by
          calc _ ≤ resampleMean (fun z => A0 * |z.2.2| + A0) n y :=
                resampleMean_mono _ fun i => hgn.1 _
            _ = _ := by rw [resampleMean_add, resampleMean_const_mul, resampleMean_const _ hgn.2]
        rw [abs_of_nonneg h0]
        exact h1.trans (le_abs_self _)))
  have hsp : ∀ j, ResampleTendstoZero (Measure.dirac ()) (pathData O ω) fun n _ y =>
      resampleMean (fun z => tiltWeight φ t 0 β₀ z.1 * (φ z.1 j - t j)) n y := fun j => by
    have := (h1 j).2
    rw [hint1 j] at this
    simpa only [sub_zero] using this
  have hMp : ∀ j k, ResampleTendstoZero (Measure.dirac ()) (pathData O ω) fun n _ y =>
      resampleMean (fun z => tiltWeight φ t 0 β₀ z.1 * (φ z.1 j - t j) * (φ z.1 k - t k)) n y -
        M j k := fun j k => by
    have := (h2 j k).2
    rwa [hint2 j k] at this
  have hloc : ∀ ε : ℝ, 0 < ε → ResampleEventually (Measure.dirac ()) (pathData O ω)
      fun n _ y => 0 < n ∧ (∃ q ∈ balancingSet (fun i : Fin n => φ (y i).1 - t), ∀ i, 0 < q i) ∧
        ‖bootstrapTilt φ t n y - bh n‖ < ε ∧ ‖bh n‖ ≤ R := fun ε hε => by
    have hA := resampleEventually_bootstrapTilt_of_moments (P := Measure.dirac ())
      (O := pathData O ω) hB β₀ M hlam0 hquad hsp hMp (half_pos hε)
    have hBd : ResampleEventually (Measure.dirac ()) (pathData O ω)
        fun n (_ : Unit) (_ : Fin n → 𝒳 × Bool × ℝ) => ‖bh n - β₀‖ < ε / 2 ∧ ‖bh n‖ ≤ R :=
      ResampleEventually.of_eventually (((hlocd (ε / 2) (half_pos hε)).and hRn).mono
        fun n h _ _ => ⟨h.1.2.2, h.2⟩)
    refine (hA.and hBd).mono fun n _ y h => ⟨h.1.1, h.1.2.1, ?_, h.2.2⟩
    calc ‖bootstrapTilt φ t n y - bh n‖ ≤ ‖bootstrapTilt φ t n y - β₀‖ + ‖β₀ - bh n‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε := by rw [norm_sub_rev β₀]; linarith [h.1.2.2, h.2.1]
  have hMT : ∀ j k, ResampleTendstoZero (Measure.dirac ()) (pathData O ω) fun n _ y =>
      resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 * (φ z.1 j - t j) *
        (φ z.1 k - t k)) n y - M j k := fun j k => by
    have tr := resampleTendstoZero_resampleMean_tiltWeight_sub (P := Measure.dirac ())
      (O := pathData O ω) hB β₀ (b := fun n _ => bh n) hbpath
      (g := fun _ _ z => (φ z.1 j - t j) * (φ z.1 k - t k))
      (resampleBounded_resampleMean_of_abs_le (C := B' * B') fun n ω z => by
        rw [abs_abs, abs_mul]
        exact mul_le_mul (hΔ _ j) (hΔ _ k) (abs_nonneg _) hB'0)
    refine (tr.add (hMp j k)).of_le (ResampleEventually.of_eventually
      (Eventually.of_forall fun n _ y => le_of_eq (congrArg abs ?_)))
    rw [hrfun y (f := fun z => tiltWeight φ t 0 (bh n) z.1 * (φ z.1 j - t j) * (φ z.1 k - t k))
      (g := fun z => tiltWeight φ t 0 (bh n) z.1 * ((φ z.1 j - t j) * (φ z.1 k - t k)))
      (fun z => mul_assoc _ _ _),
      hrfun y (f := fun z => tiltWeight φ t 0 β₀ z.1 * (φ z.1 j - t j) * (φ z.1 k - t k))
      (g := fun z => tiltWeight φ t 0 β₀ z.1 * ((φ z.1 j - t j) * (φ z.1 k - t k)))
      (fun z => mul_assoc _ _ _)]
    ring
  set WR := Real.exp (p * (R * B')) with hWR
  have hwR : ∀ n, ‖bh n‖ ≤ R → ∀ x,
      0 < tiltWeight φ t 0 (bh n) x ∧ tiltWeight φ t 0 (bh n) x ≤ WR := fun n hn x =>
    ⟨tiltWeight_pos _ _ _ _ _, (tiltWeight_mem_Icc (hBB' x) hn).2⟩
  have hsB : ∀ j, ResampleBounded (Measure.dirac ()) (pathData O ω) fun n _ y => √(n : ℝ) *
      resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 * (φ z.1 j - t j)) n y := fun j => by
    have hK : ∀ᶠ n in atTop, sampleMean (fun z => (tiltWeight φ t 0 (bh n) z.1 *
        (φ z.1 j - t j)) ^ 2) O n ω ≤ (WR * B') ^ 2 := by
      filter_upwards [hRn, eventually_ge_atTop 1] with n hn hn1
      rw [hsm]
      calc _ ≤ resampleMean (fun _ => (WR * B') ^ 2) n (yn n) := resampleMean_mono _ fun i => by
              rw [← sq_abs]
              refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
              rw [abs_mul, abs_of_pos (hwR n hn _).1]
              exact mul_le_mul (hwR n hn _).2 (hΔ _ j) (abs_nonneg _) (by positivity)
        _ = _ := resampleMean_const _ hn1 _
    have hb := resampleBounded_pathData_sqrt_mul (O := O) (ω := ω)
      (g := fun n z => tiltWeight φ t 0 (bh n) z.1 * (φ z.1 j - t j))
      (fun n => (measurable_tiltWeight_fst hφ t _).mul (hmΔ j)) hK
    refine hb.of_le (ResampleEventually.of_eventually ((hlocd 1 one_pos).mono
      fun n h _ y => le_of_eq (congrArg abs ?_)))
    have hf : resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 * (φ z.1 j - t j)) n (yn n) =
        0 := resampleMean_tiltWeight_bootstrapTilt_eq_zero φ t h.2.1 j
    rw [hsm, hf, sub_zero]
  have hgbound : ∀ k : Fin p, ∀ᶠ n in atTop, ∀ z : 𝒳 × Bool × ℝ,
      |armIndObs a z * (z.2.2 - Th n) * (φ z.1 k - t k)| ≤ A0 * |z.2.2| + A0 := fun k =>
    hThb.mono fun n hn z => by
      rw [abs_mul, abs_mul]
      have h1 : |z.2.2 - Th n| ≤ |z.2.2| + (|m₀| + 1) := (abs_sub _ _).trans (by linarith)
      have h2 : |armIndObs a z| * |z.2.2 - Th n| ≤ |z.2.2| + (|m₀| + 1) := by
        have := hA1 z
        nlinarith [abs_nonneg (armIndObs a z), abs_nonneg (z.2.2 - Th n)]
      calc |armIndObs a z| * |z.2.2 - Th n| * |φ z.1 k - t k|
          ≤ (|z.2.2| + (|m₀| + 1)) * B' :=
            mul_le_mul h2 (hΔ _ k) (abs_nonneg _) (by positivity)
        _ ≤ A0 * |z.2.2| + A0 := by
            have e1 : B' * |z.2.2| ≤ A0 * |z.2.2| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            have e2 : B' * (|m₀| + 1) ≤ A0 := by nlinarith [abs_nonneg m₀]
            linarith
  have hgbound2 : ∀ᶠ n in atTop, ∀ z : 𝒳 × Bool × ℝ,
      |armIndObs a z * (z.2.2 - Th n)| ≤ A0 * |z.2.2| + A0 :=
    hThb.mono fun n hn z => by
      rw [abs_mul]
      have h1 : |z.2.2 - Th n| ≤ |z.2.2| + (|m₀| + 1) := (abs_sub _ _).trans (by linarith)
      have h2 : |armIndObs a z| * |z.2.2 - Th n| ≤ |z.2.2| + (|m₀| + 1) := by
        have := hA1 z
        nlinarith [abs_nonneg (armIndObs a z), abs_nonneg (z.2.2 - Th n)]
      have e1 : |z.2.2| ≤ A0 * |z.2.2| := by
        have : (1 : ℝ) ≤ A0 := by linarith
        nlinarith [abs_nonneg z.2.2]
      have e2 : |m₀| + 1 ≤ A0 := by nlinarith [abs_nonneg m₀]
      linarith
  have hRk : ∀ k, ResampleTendstoZero (Measure.dirac ()) (pathData O ω) fun n _ y =>
      resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 * (armIndObs a z * (z.2.2 - Th n)) *
        (φ z.1 k - t k)) n y - κ k := fun k => by
    have tr := resampleTendstoZero_resampleMean_tiltWeight_sub (P := Measure.dirac ())
      (O := pathData O ω) hB β₀ (b := fun n _ => bh n) hbpath
      (g := fun n _ z => armIndObs a z * (z.2.2 - Th n) * (φ z.1 k - t k))
      (hbnd _ (hgbound k))
    have h7p : ResampleTendstoZero (Measure.dirac ()) (pathData O ω) fun n _ y =>
        resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (z.2.2 - m₀) *
          (φ z.1 k - t k)) n y - κ k := (h7 k).2
    have h5b : ResampleBounded (Measure.dirac ()) (pathData O ω) fun n _ y =>
        resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (φ z.1 k - t k)) n y :=
      ((h5 k).2.bounded.add (resampleBounded_const _)).of_le (ResampleEventually.of_eventually
        (Eventually.of_forall fun _ _ _ => by rw [sub_add_cancel]))
    have hdet : ResampleTendstoZero (Measure.dirac ()) (pathData O ω)
        fun n (_ : Unit) (_ : Fin n → 𝒳 × Bool × ℝ) => m₀ - Th n :=
      resampleTendstoZero_of_tendsto (by simpa using (tendsto_const_nhds (x := m₀)).sub hT)
    refine (tr.add (h7p.add (hdet.mul_bounded h5b))).of_le (ResampleEventually.of_eventually
      (Eventually.of_forall fun n _ y => le_of_eq (congrArg abs ?_)))
    have e1 := hrfun y (f := fun z => tiltWeight φ t 0 (bh n) z.1 *
      (armIndObs a z * (z.2.2 - Th n)) * (φ z.1 k - t k))
      (g := fun z => tiltWeight φ t 0 (bh n) z.1 *
        (armIndObs a z * (z.2.2 - Th n) * (φ z.1 k - t k))) (fun z => by ring)
    have e2 : resampleMean (fun z => tiltWeight φ t 0 β₀ z.1 *
        (armIndObs a z * (z.2.2 - Th n) * (φ z.1 k - t k))) n y =
        resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (z.2.2 - m₀) *
          (φ z.1 k - t k)) n y + (m₀ - Th n) *
        resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (φ z.1 k - t k)) n y := by
      rw [← resampleMean_const_mul, ← resampleMean_add]
      exact hrfun y fun z => by ring
    rw [e1, e2]
    ring
  have hDT0 : ResampleTendstoZero (Measure.dirac ()) (pathData O ω) fun n _ y =>
      resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 * armIndObs a z) n y - qa := by
    have tr := resampleTendstoZero_resampleMean_tiltWeight_sub (P := Measure.dirac ())
      (O := pathData O ω) hB β₀ (b := fun n _ => bh n) hbpath
      (g := fun _ _ z => armIndObs a z)
      (resampleBounded_resampleMean_of_abs_le (C := 1) fun _ _ z => by
        rw [abs_abs]; exact hA1 z)
    have h3p := h3.2
    rw [hint3] at h3p
    exact (tr.add h3p).of_le (ResampleEventually.of_eventually
      (Eventually.of_forall fun _ _ _ => by rw [sub_add_sub_cancel]))
  have hgB : ResampleBounded (Measure.dirac ()) (pathData O ω) fun n _ y =>
      resampleMean (fun z => |armIndObs a z * (z.2.2 - Th n)|) n y :=
    hbnd (fun n z => armIndObs a z * (z.2.2 - Th n)) hgbound2
  -- the linear term at the moving center and its distance to the influence function
  set Kf : ℕ → 𝒳 × Bool × ℝ → ℝ := fun n z => tiltWeight φ t 0 (bh n) z.1 *
    (armIndObs a z * (z.2.2 - Th n)) -
      κ ⬝ᵥ (M⁻¹ *ᵥ fun j => tiltWeight φ t 0 (bh n) z.1 * (φ z.1 j - t j)) with hKf
  set d : ℕ → 𝒳 × Bool × ℝ → ℝ := fun n z => qa⁻¹ * Kf n z - ψ z with hd
  have hKm : ∀ n, Measurable (Kf n) := fun n => by
    have hwn := measurable_tiltWeight_fst hφ t (bh n)
    have h2 : Measurable fun z : 𝒳 × Bool × ℝ =>
        κ ⬝ᵥ (M⁻¹ *ᵥ fun j => tiltWeight φ t 0 (bh n) z.1 * (φ z.1 j - t j)) := by
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.measurable_sum _ fun l _ => measurable_const.mul
        (Finset.measurable_sum _ fun j _ => measurable_const.mul (hwn.mul (hmΔ j)))
    exact (hwn.mul (hmA.mul (hmY.sub_const _))).sub h2
  have hdm : ∀ n, Measurable (d n) := fun n => (measurable_const.mul (hKm n)).sub hAL.measurable
  have hsK : ∀ᶠ n in atTop, sampleMean (Kf n) O n ω = 0 := by
    filter_upwards [hlocd 1 one_pos, hD.eventually (lt_mem_nhds (half_lt_self hqa0))]
      with n hl hDn
    have hfoc : (fun j => resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 *
        (φ z.1 j - t j)) n (yn n)) = 0 :=
      funext fun j => resampleMean_tiltWeight_bootstrapTilt_eq_zero φ t hl.2.1 j
    have hDne : resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 (bh n) z.1) n (yn n) ≠
        0 := by linarith
    have hThn : Th n = resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 (bh n) z.1 *
        z.2.2) n (yn n) / resampleMean (fun z => armIndObs a z *
          tiltWeight φ t 0 (bh n) z.1) n (yn n) := bootstrapArmMean_eq_div φ t a n (yn n)
    have hG0 : resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 *
        (armIndObs a z * (z.2.2 - Th n))) n (yn n) = 0 := by
      have e : resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 *
          (armIndObs a z * (z.2.2 - Th n))) n (yn n) =
          resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 (bh n) z.1 * z.2.2) n (yn n) -
            Th n * resampleMean (fun z => armIndObs a z *
              tiltWeight φ t 0 (bh n) z.1) n (yn n) := by
        rw [← resampleMean_const_mul, ← resampleMean_sub]
        exact hrfun _ fun z => by ring
      rw [e, hThn]
      field_simp
      ring
    rw [hsm, hKf]
    simp only
    rw [resampleMean_sub, resampleMean_dotProduct_mulVec, hG0, hfoc, Matrix.mulVec_zero,
      dotProduct_zero, sub_zero]
  set Cκ := ∑ l, ∑ j, |κ l| * |M⁻¹ l j| with hCκ
  set e : ℕ → ℝ := fun n => W0 * (2 * (p * (‖bh n - β₀‖ * B'))) with he
  set an : ℕ → ℝ := fun n => qa⁻¹ * e n with han
  set bn : ℕ → ℝ := fun n => qa⁻¹ * (e n * |Th n| + W0 * |m₀ - Th n| + Cκ * (e n * B'))
    with hbn
  have hnorm : Tendsto (fun n => ‖bh n - β₀‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hbt
  have hel : Tendsto e atTop (𝓝 0) := by
    simpa using (((hnorm.mul_const B').const_mul (p : ℝ)).const_mul 2).const_mul W0
  have hThabs : Tendsto (fun n => |Th n|) atTop (𝓝 |m₀|) := hT.abs
  have hdiff : Tendsto (fun n => |m₀ - Th n|) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := m₀)).sub hT).abs
  have hanl : Tendsto an atTop (𝓝 0) := by simpa using hel.const_mul qa⁻¹
  have hbnl : Tendsto bn atTop (𝓝 0) := by
    simpa using (((hel.mul hThabs).add (hdiff.const_mul W0)).add
      ((hel.mul_const B').const_mul Cκ)).const_mul qa⁻¹
  have hY2' : Tendsto (fun n => sampleMean (fun z => z.2.2 ^ 2) O n ω) atTop
      (𝓝 (P[fun ω => (O 0 ω).2.2 ^ 2])) := by
    simpa only [sampleMean, smul_eq_mul] using hY2
  have hlim : Tendsto (fun n => 2 * an n ^ 2 * sampleMean (fun z => z.2.2 ^ 2) O n ω +
      2 * bn n ^ 2) atTop (𝓝 0) := by
    simpa using (((hanl.pow 2).const_mul 2).mul hY2').add ((hbnl.pow 2).const_mul 2)
  have hsmall : ∀ᶠ n in atTop, p * (‖bh n - β₀‖ * B') ≤ 1 := by
    have : Tendsto (fun n => p * (‖bh n - β₀‖ * B')) atTop (𝓝 0) := by
      simpa using (hnorm.mul_const B').const_mul (p : ℝ)
    exact this.eventually (eventually_le_nhds one_pos)
  have hψq : ∀ z, qa * ψ z = armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (z.2.2 - m₀) -
      κ ⬝ᵥ (M⁻¹ *ᵥ fun j => tiltWeight φ t 0 β₀ z.1 * (φ z.1 j - t j)) := fun z => by
    simp only [hψ, weightedArmInfluence]
    exact mul_div_cancel₀ _ hqa0.ne'
  have hdpt : ∀ᶠ n in atTop, ∀ z, |d n z| ≤ an n * |z.2.2| + bn n := by
    filter_upwards [hsmall] with n hu z
    have hwd : ∀ x, |tiltWeight φ t 0 (bh n) x - tiltWeight φ t 0 β₀ x| ≤ e n := fun x => by
      have h := abs_tiltWeight_add_mul_sub_le' hBB' β₀ (bh n - β₀) x 1 hu
      simp only [add_sub_cancel, mul_one, abs_one] at h
      exact h
    have hsplit : Kf n z - qa * ψ z =
        (tiltWeight φ t 0 (bh n) z.1 - tiltWeight φ t 0 β₀ z.1) *
          (armIndObs a z * (z.2.2 - Th n)) +
        tiltWeight φ t 0 β₀ z.1 * armIndObs a z * (m₀ - Th n) -
        κ ⬝ᵥ (M⁻¹ *ᵥ fun j => (tiltWeight φ t 0 (bh n) z.1 - tiltWeight φ t 0 β₀ z.1) *
          (φ z.1 j - t j)) := by
      have hk : κ ⬝ᵥ (M⁻¹ *ᵥ fun j => (tiltWeight φ t 0 (bh n) z.1 -
          tiltWeight φ t 0 β₀ z.1) * (φ z.1 j - t j)) =
          κ ⬝ᵥ (M⁻¹ *ᵥ fun j => tiltWeight φ t 0 (bh n) z.1 * (φ z.1 j - t j)) -
            κ ⬝ᵥ (M⁻¹ *ᵥ fun j => tiltWeight φ t 0 β₀ z.1 * (φ z.1 j - t j)) := by
        rw [← dotProduct_sub, ← Matrix.mulVec_sub]
        congr 2
        funext j
        simp only [Pi.sub_apply]
        ring
      rw [hψq, hk]
      simp only [hKf]
      ring
    have h1 : |(tiltWeight φ t 0 (bh n) z.1 - tiltWeight φ t 0 β₀ z.1) *
        (armIndObs a z * (z.2.2 - Th n))| ≤ e n * (|z.2.2| + |Th n|) := by
      rw [abs_mul]
      refine mul_le_mul (hwd _) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hwd z.1))
      rw [abs_mul]
      calc |armIndObs a z| * |z.2.2 - Th n| ≤ 1 * |z.2.2 - Th n| :=
            mul_le_mul_of_nonneg_right (hA1 z) (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact abs_sub _ _
    have h2 : |tiltWeight φ t 0 β₀ z.1 * armIndObs a z * (m₀ - Th n)| ≤ W0 * |m₀ - Th n| := by
      rw [abs_mul, abs_mul, abs_of_pos (hw0 z.1).1]
      have h3 : tiltWeight φ t 0 β₀ z.1 * |armIndObs a z| ≤ W0 := by
        have := hA1 z
        have := hw0 z.1
        nlinarith [abs_nonneg (armIndObs a z)]
      exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    have h3 : |κ ⬝ᵥ (M⁻¹ *ᵥ fun j => (tiltWeight φ t 0 (bh n) z.1 - tiltWeight φ t 0 β₀ z.1) *
        (φ z.1 j - t j))| ≤ Cκ * (e n * B') :=
      abs_dotProduct_mulVec_le κ M⁻¹ fun j => by
        rw [abs_mul]
        exact mul_le_mul (hwd _) (hΔ _ j) (abs_nonneg _) ((abs_nonneg _).trans (hwd z.1))
    have hdz : d n z = qa⁻¹ * (Kf n z - qa * ψ z) := by
      simp only [hd]
      field_simp
    rw [hdz, hsplit, abs_mul, abs_of_pos (inv_pos.2 hqa0)]
    have hq0 : 0 ≤ qa⁻¹ := (inv_pos.2 hqa0).le
    calc qa⁻¹ * |_| ≤ qa⁻¹ * (e n * (|z.2.2| + |Th n|) + W0 * |m₀ - Th n| + Cκ * (e n * B')) :=
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
            linarith [abs_add_le ((tiltWeight φ t 0 (bh n) z.1 - tiltWeight φ t 0 β₀ z.1) *
              (armIndObs a z * (z.2.2 - Th n)))
              (tiltWeight φ t 0 β₀ z.1 * armIndObs a z * (m₀ - Th n))])) hq0
      _ = an n * |z.2.2| + bn n := by simp only [han, hbn]; ring
  have hdsq : Tendsto (fun n => sampleMean (fun z => d n z ^ 2) O n ω) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hlim
    · rw [hsm]
      exact resampleMean_nonneg _ fun i => sq_nonneg _
    · filter_upwards [hdpt, eventually_ge_atTop 1] with n hn hn1
      rw [hsm, hsm]
      calc resampleMean (fun z => d n z ^ 2) n (yn n)
          ≤ resampleMean (fun z => 2 * an n ^ 2 * z.2.2 ^ 2 + 2 * bn n ^ 2) n (yn n) :=
            resampleMean_mono _ fun i => sq_le_two_mul_sq_add_of_abs_le (hn (yn n i))
        _ = _ := by
            rw [resampleMean_add, resampleMean_const_mul, resampleMean_const _ hn1]
  -- the conclusion
  have hKψ : ∀ᶠ n in atTop, sampleMean (fun z => ψ z ^ 2) O n ω ≤
      P[fun ω => ψ (O 0 ω) ^ 2] + 1 :=
    (hψ2.eventually (eventually_le_nhds (lt_add_one _))).mono fun n hn => by
      simpa only [sampleMean, smul_eq_mul] using hn
  have S := resampleTendstoZero_pathData_sqrt_mul (O := O) (ω := ω) (g := d) hdm hdsq
  have Bψ := resampleBounded_pathData_sqrt_mul (O := O) (ω := ω) (g := fun _ => ψ)
    (fun _ => hAL.measurable) hKψ
  have e1 : ∀ n (y : Fin n → 𝒳 × Bool × ℝ),
      resampleMean (d n) n y = qa⁻¹ * resampleMean (Kf n) n y - resampleMean ψ n y :=
    fun n y => by rw [hd, resampleMean_sub, resampleMean_const_mul]
  have hV : ResampleBounded (Measure.dirac ()) (pathData O ω) fun n _ y =>
      √(n : ℝ) * resampleMean (Kf n) n y :=
    ((S.bounded.add Bψ).const_mul qa).of_le (ResampleEventually.of_eventually
      (hsK.mono fun n hn _ y => le_of_eq (congrArg abs (by
        rw [hsm] at hn
        rw [hsm, hsm, e1, e1, hn]
        field_simp
        ring))))
  have hmain := bootstrapArmMean_linear_of_center (P := Measure.dirac ()) (O := pathData O ω)
    hB a (fun n _ => bh n) (fun n _ => Th n) (R := R) M hMu hloc hMT hsB κ hqa0 hRk hDT0 hgB hV
  refine isBootstrapLinear_pathData_of_resampleTendstoZero ((hmain.add S).of_le
    (ResampleEventually.of_eventually (hsK.mono fun n hn _ y => le_of_eq (congrArg abs ?_))))
  have hThn : bootstrapArmMean φ t a n (dataPrefix O n ω) = Th n := rfl
  rw [hsm] at hn
  rw [bootstrapRemainder, hThn, hsm, hsm, e1, e1, hn]
  ring

/-- `Var IF(O_0) = σ²`: the influence function of the weighted arm mean has mean zero. -/
theorem variance_weightedArmInfluence {P : Measure Ω} [IsProbabilityMeasure P]
    {O : ℕ → Ω → 𝒳 × Bool × ℝ} (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ}
    (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ} (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ}
    (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)}) (a : Bool)
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0))) :
    Var[fun ω => weightedArmInfluence (P.map (O 0)) φ t a (O 0 ω); P] =
      weightedArmVariance (P.map (O 0)) φ t a := by
  have hAL := sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin a hq hy
  have hm : AEMeasurable (fun ω => weightedArmInfluence (P.map (O 0)) φ t a (O 0 ω)) P :=
    hAL.measurable.comp_aemeasurable (hO.aemeasurable 0)
  rw [variance_of_integral_eq_zero hm hAL.integral_eq_zero, weightedArmVariance,
    integral_map (hO.aemeasurable 0) (hAL.measurable.pow_const 2).aestronglyMeasurable]

/-- **The almost sure conditional limit law of the bootstrap weighted arm mean.** Under the
model primitives of the asymptotic normality theorem of the weighted arm mean, for almost every
data path the law of `√n (T*ₙ - m̂ₙ)` under resampling converges weakly to `N(0, σ²)`,
`σ² = weightedArmVariance`. -/
theorem ae_tendstoInDistribution_bootstrapArmMean {P : Measure Ω} [IsProbabilityMeasure P]
    {O : ℕ → Ω → 𝒳 × Bool × ℝ} (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ}
    (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ} (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ}
    (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)}) (a : Bool)
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0))) :
    ∀ᵐ ω ∂P, TendstoInDistribution (fun (n : ℕ) (y : Fin n → 𝒳 × Bool × ℝ) =>
      √(n : ℝ) * (bootstrapArmMean φ t a n y - sampleBalancedArmMean φ t O a n ω)) atTop
      (fun x => x) (fun n => resampleLaw O n ω)
      (gaussianReal 0 (weightedArmVariance (P.map (O 0)) φ t a).toNNReal) := by
  have hAL := sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin a hq hy
  have h := (isPathBootstrapLinear_bootstrapArmMean hO hφ hB hδ hmargin a hq hy
    ).ae_tendstoInDistribution hO (measurable_bootstrapArmMean hφ t a) hAL.measurable hAL.memLp
  rwa [variance_weightedArmInfluence hO hφ hB hδ hmargin a hq hy] at h

/-- **The almost sure conditional limit law of the unanchored comparison.** For a comparator
mean `c` reported in aggregate, under the model primitives of the asymptotic normality theorem
of the weighted arm mean, for almost every data path the law of
`√n ((c - T*ₙ) - (c - m̂ₙ))` under resampling converges weakly to `N(0, σ²)`. -/
theorem ae_tendstoInDistribution_bootstrapUnanchored {P : Measure Ω} [IsProbabilityMeasure P]
    {O : ℕ → Ω → 𝒳 × Bool × ℝ} (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ}
    (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ} (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ}
    (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)}) (a : Bool)
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0))) (c : ℝ) :
    ∀ᵐ ω ∂P, TendstoInDistribution (fun (n : ℕ) (y : Fin n → 𝒳 × Bool × ℝ) =>
      √(n : ℝ) * ((c - bootstrapArmMean φ t a n y) - (c - sampleBalancedArmMean φ t O a n ω)))
      atTop (fun x => x) (fun n => resampleLaw O n ω)
      (gaussianReal 0 (weightedArmVariance (P.map (O 0)) φ t a).toNNReal) := by
  have hAL := sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin a hq hy
  have h := (isPathBootstrapLinear_bootstrapArmMean hO hφ hB hδ hmargin a hq hy
    ).ae_tendstoInDistribution_const_sub hO (measurable_bootstrapArmMean hφ t a)
      hAL.measurable hAL.memLp c
  rwa [variance_weightedArmInfluence hO hφ hB hδ hmargin a hq hy] at h

end ArmMean

end PopulationAdjustment

end CausalInference
