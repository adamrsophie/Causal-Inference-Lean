/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.SimulationPerformanceNormality

/-!
# The mean of the empirical standard error

The empirical variance `EmpSE²` of `n ≥ 2` replications is unbiased for `σ² = Var θ̂`
(`integral_empiricalVariance`), but its square root is not unbiased for `σ`. Since
`(E EmpSE)² = E EmpSE² - Var EmpSE ≤ σ²`, the empirical standard error underestimates `σ` on
average: `E EmpSE ≤ σ` for every `n ≥ 2` (`integral_empiricalSE_le`). The inequality is strict as
soon as `σ² > 0` (`integral_empiricalSE_lt`): with positive probability all `n` estimates lie in an
interval so short that `EmpSE² ≤ σ²/2`, so `EmpSE` is not almost surely equal to `σ`.

As `n → ∞`, `E EmpSE → σ` (`tendsto_integral_empiricalSE`). The almost sure convergence
`EmpSE → σ` (`tendsto_ae_empiricalSE`) gives `E min(EmpSE, σ + 1) → σ` by dominated convergence,
and `E min(EmpSE, σ + 1) ≤ E EmpSE ≤ σ` squeezes the limit. Hence also
`Var EmpSE = σ² - (E EmpSE)² → 0` (`tendsto_variance_empiricalSE`).

## Main results

* `integrable_empiricalVariance`, `memLp_empiricalSE`, `integral_empiricalSE_sq`.
* `integral_empiricalSE_le`, `variance_empiricalSE`.
* `empiricalVariance_le_of_mem_Icc`, `exists_measure_Icc_ne_zero`, `measure_forall_mem_ne_zero`,
  `integral_empiricalSE_lt`.
* `tendsto_integral_empiricalSE`, `tendsto_variance_empiricalSE`.

## References

* T. P. Morris, I. R. White and M. J. Crowther (2019), *Using simulation studies to evaluate
  statistical methods*, Statistics in Medicine 38, 2074 to 2102.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal

namespace CausalInference

namespace SimulationPerformance

variable {Ω 𝒪 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒪] {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℕ → Ω → 𝒪}

/-! ### Moments of the empirical standard error -/

omit [IsProbabilityMeasure P] in
/-- The empirical variance of square integrable estimates is integrable. -/
lemma integrable_empiricalVariance (hT : IsIIDSample T P) {est : 𝒪 → ℝ} (hest : Measurable est)
    (h2 : MemLp (fun ω ↦ est (T 0 ω)) 2 P) (n : ℕ) : Integrable (empiricalVariance est T n) P := by
  have e : empiricalVariance est T n = fun ω ↦ (n : ℝ) / ((n : ℝ) - 1) *
      (sampleMean (fun x ↦ est x ^ 2) T n ω - sampleMean est T n ω ^ 2) := by
    funext ω
    rw [empiricalVariance_eq]
  rw [e]
  exact ((memLp_one_iff_integrable.1 (memLp_sampleMean hT (hest.pow_const 2)
    (memLp_one_iff_integrable.2 h2.integrable_sq) n)).sub
      (memLp_sampleMean hT hest h2 n).integrable_sq).const_mul _

omit [IsProbabilityMeasure P] [MeasurableSpace 𝒪] in
/-- The square of the empirical standard error is the empirical variance, for `n ≥ 1`. -/
lemma empiricalSE_sq (est : 𝒪 → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    empiricalSE est T n ω ^ 2 = empiricalVariance est T n ω :=
  Real.sq_sqrt (empiricalVariance_nonneg est T hn ω)

omit [IsProbabilityMeasure P] in
/-- The empirical standard error of square integrable estimates is square integrable. -/
lemma memLp_empiricalSE (hT : IsIIDSample T P) {est : 𝒪 → ℝ} (hest : Measurable est)
    (h2 : MemLp (fun ω ↦ est (T 0 ω)) 2 P) {n : ℕ} (hn : 1 ≤ n) :
    MemLp (empiricalSE est T n) 2 P := by
  have hm : AEStronglyMeasurable (empiricalSE est T n) P :=
    (aemeasurable_empiricalVariance hT hest n).sqrt.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  have e : (fun ω ↦ empiricalSE est T n ω ^ 2) = empiricalVariance est T n :=
    funext (empiricalSE_sq est hn)
  rw [e]
  exact integrable_empiricalVariance hT hest h2 n

/-- `E EmpSE² = σ²` for `n ≥ 2`. -/
lemma integral_empiricalSE_sq (hT : IsIIDSample T P) {est : 𝒪 → ℝ} (hest : Measurable est)
    (h2 : MemLp (fun ω ↦ est (T 0 ω)) 2 P) {n : ℕ} (hn : 2 ≤ n) :
    P[fun ω ↦ empiricalSE est T n ω ^ 2] = Var[fun ω ↦ est (T 0 ω); P] := by
  have e : (fun ω ↦ empiricalSE est T n ω ^ 2) = empiricalVariance est T n :=
    funext (empiricalSE_sq est (by omega))
  rw [e, integral_empiricalVariance hT hest h2 hn]

/-- **The variance of the empirical standard error**: `Var EmpSE = σ² - (E EmpSE)²` for
`n ≥ 2`. -/
theorem variance_empiricalSE (hT : IsIIDSample T P) {est : 𝒪 → ℝ} (hest : Measurable est)
    (h2 : MemLp (fun ω ↦ est (T 0 ω)) 2 P) {n : ℕ} (hn : 2 ≤ n) :
    Var[empiricalSE est T n; P] = Var[fun ω ↦ est (T 0 ω); P] - P[empiricalSE est T n] ^ 2 := by
  rw [variance_eq_sub (memLp_empiricalSE hT hest h2 (by omega))]
  have := integral_empiricalSE_sq hT hest h2 hn
  simp only [Pi.pow_apply] at this ⊢
  rw [this]

/-- **The empirical standard error underestimates `σ` on average**: `E EmpSE ≤ σ` for every
`n ≥ 2`, for square integrable estimates. -/
theorem integral_empiricalSE_le (hT : IsIIDSample T P) {est : 𝒪 → ℝ} (hest : Measurable est)
    (h2 : MemLp (fun ω ↦ est (T 0 ω)) 2 P) {n : ℕ} (hn : 2 ≤ n) :
    P[empiricalSE est T n] ≤ √(Var[fun ω ↦ est (T 0 ω); P]) := by
  have h := variance_empiricalSE hT hest h2 hn
  have h0 := variance_nonneg (empiricalSE est T n) P
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

/-! ### Strict inequality -/

omit [IsProbabilityMeasure P] [MeasurableSpace 𝒪] in
/-- If the first `n ≥ 2` estimates lie in an interval of length `ε`, their empirical variance is
at most `2 ε²`. -/
lemma empiricalVariance_le_of_mem_Icc (est : 𝒪 → ℝ) {n : ℕ} (hn : 2 ≤ n) {a ε : ℝ}
    {ω : Ω} (h : ∀ i ∈ range n, est (T i ω) ∈ Set.Icc a (a + ε)) :
    empiricalVariance est T n ω ≤ 2 * ε ^ 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set m := sampleMean est T n ω with hm
  have hsum := sum_eq_mul_sampleMean est T n ω
  rw [← hm] at hsum
  have hlo : (n : ℝ) * a ≤ ∑ i ∈ range n, est (T i ω) := by
    have := sum_le_sum fun i hi ↦ (h i hi).1
    simpa [sum_const, card_range, nsmul_eq_mul] using this
  have hhi : ∑ i ∈ range n, est (T i ω) ≤ (n : ℝ) * (a + ε) := by
    have := sum_le_sum fun i hi ↦ (h i hi).2
    simp only [sum_const, card_range, nsmul_eq_mul] at this
    exact this
  have hma : a ≤ m := by nlinarith
  have hmb : m ≤ a + ε := by nlinarith
  have hsq : ∀ i ∈ range n, (est (T i ω) - m) ^ 2 ≤ ε ^ 2 := by
    intro i hi
    have h1 := (h i hi).1
    have h2 := (h i hi).2
    exact sq_le_sq' (by linarith) (by linarith)
  have hS : ∑ i ∈ range n, (est (T i ω) - m) ^ 2 ≤ n * ε ^ 2 := by
    have := sum_le_sum hsq
    simpa [sum_const, card_range, nsmul_eq_mul] using this
  rw [empiricalVariance, ← hm, inv_mul_le_iff₀ hn1]
  nlinarith [sq_nonneg ε]

/-- Some interval of length `ε > 0` carries positive probability under the law of the
estimates. -/
lemma exists_measure_Icc_ne_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, μ (Set.Icc a (a + ε)) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hU : (⋃ k : ℤ, Set.Icc (k * ε) (k * ε + ε)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨⌊x / ε⌋, ?_, ?_⟩
    · have := Int.floor_le (x / ε)
      rw [le_div_iff₀ hε] at this
      exact this
    · have := Int.lt_floor_add_one (x / ε)
      rw [div_lt_iff₀ hε] at this
      linarith
  have h0 : μ (⋃ k : ℤ, Set.Icc (k * ε) (k * ε + ε)) = 0 :=
    measure_iUnion_null_iff.2 fun k ↦ hcon _
  rw [hU, measure_univ] at h0
  exact one_ne_zero h0

omit [IsProbabilityMeasure P] in
/-- **All `n` estimates fall in a set of positive probability with positive probability.** -/
lemma measure_forall_mem_ne_zero (hT : IsIIDSample T P) {est : 𝒪 → ℝ} (hest : Measurable est)
    {A : Set ℝ} (hA : MeasurableSet A) (hpos : P ((fun ω ↦ est (T 0 ω)) ⁻¹' A) ≠ 0) (n : ℕ) :
    P {ω | ∀ i ∈ range n, est (T i ω) ∈ A} ≠ 0 := by
  have hset : {ω | ∀ i ∈ range n, est (T i ω) ∈ A} = ⋂ i ∈ range n, T i ⁻¹' (est ⁻¹' A) := by
    ext ω; simp
  rw [hset, hT.indep.measure_inter_preimage_eq_mul (range n) (fun i _ ↦ hest hA)]
  refine prod_ne_zero_iff.2 fun i _ ↦ ?_
  rw [(hT.ident i).measure_mem_eq (hest hA)]
  exact hpos

/-- **The empirical standard error is strictly biased downward**: if `σ² = Var θ̂ > 0`, then
`E EmpSE < σ` for every `n ≥ 2`. -/
theorem integral_empiricalSE_lt (hT : IsIIDSample T P) {est : 𝒪 → ℝ} (hest : Measurable est)
    (h2 : MemLp (fun ω ↦ est (T 0 ω)) 2 P) (hσ : 0 < Var[fun ω ↦ est (T 0 ω); P]) {n : ℕ}
    (hn : 2 ≤ n) : P[empiricalSE est T n] < √(Var[fun ω ↦ est (T 0 ω); P]) := by
  set σ := √(Var[fun ω ↦ est (T 0 ω); P]) with hσdef
  have hσpos : 0 < σ := Real.sqrt_pos.2 hσ
  have hσsq : σ ^ 2 = Var[fun ω ↦ est (T 0 ω); P] := Real.sq_sqrt hσ.le
  refine lt_of_le_of_ne (integral_empiricalSE_le hT hest h2 hn) fun heq ↦ ?_
  -- the variance of `EmpSE` vanishes, so `EmpSE = σ` almost surely
  have hV : Var[empiricalSE est T n; P] = 0 := by
    rw [variance_empiricalSE hT hest h2 hn, heq, hσsq, sub_self]
  have hm := memLp_empiricalSE hT hest h2 (n := n) (by omega)
  have hae : empiricalSE est T n =ᵐ[P] fun _ ↦ P[empiricalSE est T n] := by
    rw [← evariance_eq_zero_iff hm.aestronglyMeasurable.aemeasurable, ← ofReal_variance hm, hV,
      ENNReal.ofReal_zero]
  -- but with positive probability all estimates are within `σ / 2` of each other
  obtain ⟨a, ha⟩ := exists_measure_Icc_ne_zero (μ := P.map fun ω ↦ est (T 0 ω))
    (half_pos hσpos)
  have hae0 : AEMeasurable (fun ω ↦ est (T 0 ω)) P := hest.comp_aemeasurable (hT.aemeasurable 0)
  rw [Measure.map_apply_of_aemeasurable hae0 measurableSet_Icc] at ha
  have hpos := measure_forall_mem_ne_zero hT hest measurableSet_Icc ha n
  refine hpos (measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae))
  intro hωe
  have hv := empiricalVariance_le_of_mem_Icc est hn hω
  rw [← empiricalSE_sq est (by omega), hωe, heq, hσsq] at hv
  rw [← hσsq] at hv
  nlinarith

/-! ### The limit -/

/-- **The mean of the empirical standard error converges to `σ`**: `E EmpSE → σ` as the number
of replications grows, for square integrable estimates. -/
theorem tendsto_integral_empiricalSE (hT : IsIIDSample T P) {est : 𝒪 → ℝ} (hest : Measurable est)
    (h2 : MemLp (fun ω ↦ est (T 0 ω)) 2 P) :
    Tendsto (fun n ↦ P[empiricalSE est T n]) atTop (𝓝 (√(Var[fun ω ↦ est (T 0 ω); P]))) := by
  set σ := √(Var[fun ω ↦ est (T 0 ω); P]) with hσdef
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  -- truncation at `σ + 1` and dominated convergence
  have hlow : Tendsto (fun n ↦ P[fun ω ↦ min (empiricalSE est T n ω) (σ + 1)]) atTop
      (𝓝 (∫ _ : Ω, min σ (σ + 1) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ σ + 1)
      (fun n ↦ ((aemeasurable_empiricalVariance hT hest n).sqrt.min
        aemeasurable_const).aestronglyMeasurable) (integrable_const _) (fun n ↦ ?_) ?_
    · refine Eventually.of_forall fun ω ↦ ?_
      have h0 : 0 ≤ empiricalSE est T n ω := Real.sqrt_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min h0 (by linarith))]
      exact min_le_right _ _
    · filter_upwards [tendsto_ae_empiricalSE hT hest h2] with ω hω
      exact hω.min tendsto_const_nhds
  rw [min_eq_left (by linarith), integral_const, probReal_univ, one_smul] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ show (0 : ℝ) ≤ _ from
      le_min (Real.sqrt_nonneg (empiricalVariance est T n ω)) (by linarith))
      ((memLp_empiricalSE hT hest h2 (by omega)).integrable one_le_two)
      (Eventually.of_forall fun ω ↦ min_le_left _ _)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact integral_empiricalSE_le hT hest h2 hn

/-- **The variance of the empirical standard error vanishes**: `Var EmpSE → 0`. -/
theorem tendsto_variance_empiricalSE (hT : IsIIDSample T P) {est : 𝒪 → ℝ} (hest : Measurable est)
    (h2 : MemLp (fun ω ↦ est (T 0 ω)) 2 P) :
    Tendsto (fun n ↦ Var[empiricalSE est T n; P]) atTop (𝓝 0) := by
  have h := ((tendsto_integral_empiricalSE hT hest h2).pow 2).const_sub
    (Var[fun ω ↦ est (T 0 ω); P])
  rw [Real.sq_sqrt (variance_nonneg _ _), sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (variance_empiricalSE hT hest h2 hn).symm

end SimulationPerformance

end CausalInference
