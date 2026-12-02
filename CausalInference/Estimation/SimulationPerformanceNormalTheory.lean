/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.SimulationPerformanceNormality
public import CausalInference.MetaAnalysis.CochranQLaw
public import CausalInference.PopulationAdjustment.SimulatedCovariatesMaximalCorrelationExamples

/-!
# The normal theory Monte Carlo standard error of the empirical standard error

The Monte Carlo standard error of the empirical standard error is often reported as
`EmpSE / √(2 (n - 1))`, a formula that assumes normally distributed estimates. This file states
what the formula is and when it is right.

* `variance_empiricalVariance_of_gaussian`: if the estimates are normal with variance `σ²`, the
  empirical variance of `n ≥ 2` replications has exact variance `2 σ⁴ / (n - 1)`, from the
  chi-square law of `(n - 1) EmpSE² / σ²` (`hasLaw_cochranQ_div`) and `Var χ²ₖ = 2k`
  (`variance_id_chiSquared`). The formula `σ / √(2 (n - 1))` is the delta method image of this
  exact variance under the map `x ↦ √x` at `σ²`: `Var(√S²) ≈ Var(S²) / (4 σ²)`.
* `limitVariance_empiricalSE_eq_half_iff`: the asymptotic variance `(μ₄ - σ⁴) / (4 σ²)` of
  `√n (EmpSE - σ)` (`tendstoInDistribution_empiricalSE`) equals `σ² / 2`, the value the formula
  assumes, if and only if `μ₄ = 3 σ⁴`; `integral_sub_pow_four_gaussianReal` gives `μ₄ = 3 σ⁴` for
  the normal law, so `tendstoInDistribution_empiricalSE_of_gaussian` has limit `N(0, σ² / 2)`.
* `tendsto_ae_sqrt_mul_normalTheorySE`: whatever the law of the estimates, `√n EmpSE / √(2 (n - 1))`
  converges almost surely to `σ / √2`. So the formula, scaled by `√n`, estimates the asymptotic
  standard deviation `√((μ₄ - σ⁴) / (4 σ²))` consistently exactly when `μ₄ = 3 σ⁴`.

## References

* T. P. Morris, I. R. White and M. J. Crowther (2019), *Using simulation studies to evaluate
  statistical methods*, Statistics in Medicine 38, 2074 to 2102.
* A. W. van der Vaart (1998), *Asymptotic Statistics*, chapter 3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal

namespace CausalInference

namespace SimulationPerformance

open MetaAnalysis PopulationAdjustment

/-! ### Moments of the normal and chi-square laws -/

/-- **`Var χ²ₖ = 2k`.** -/
theorem variance_id_chiSquared (k : ℕ) : Var[id; chiSquared k] = 2 * k := by
  rw [chiSquared_eq_map_pi, variance_map aemeasurable_id
    (Measurable.aemeasurable (by fun_prop)), Function.id_comp]
  have hind : iIndepFun (fun j (x : Fin k → ℝ) ↦ x j ^ 2)
      (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) :=
    iIndepFun_pi (X := fun _ (z : ℝ) ↦ z ^ 2) fun _ ↦ by fun_prop
  have hmp := fun j : Fin k ↦ measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) j
  have hmem : ∀ j, MemLp (fun x : Fin k → ℝ ↦ x j ^ 2) 2
      (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) := fun j ↦
    memLp_sq_stdNormal.comp_measurePreserving (hmp j)
  have hsum : (fun x : Fin k → ℝ ↦ ∑ j, x j ^ 2) = ∑ j, fun x : Fin k → ℝ ↦ x j ^ 2 := by
    funext x
    simp
  rw [hsum, IndepFun.variance_sum (fun j _ ↦ hmem j) fun i _ j _ hij ↦ hind.indepFun hij]
  have hj : ∀ j : Fin k, Var[fun x : Fin k → ℝ ↦ x j ^ 2;
      Measure.pi fun _ : Fin k ↦ gaussianReal 0 1] = 2 := by
    intro j
    have h := variance_map (μ := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)
      (X := fun z : ℝ ↦ z ^ 2) (by fun_prop) (hmp j).measurable.aemeasurable
    rw [(hmp j).map_eq] at h
    rw [← variance_sq_stdNormal]
    exact h.symm
  simp only [hj, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The fourth central moment of the normal law**: `E(X - m)⁴ = 3 v²` for `X ~ N(m, v)`. -/
theorem integral_sub_pow_four_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ x, (x - m) ^ 4 ∂gaussianReal m v = 3 * (v : ℝ) ^ 2 := by
  have h0 : ∫ x, (x - m) ^ 4 ∂gaussianReal m v = ∫ y, y ^ 4 ∂gaussianReal 0 v := by
    rw [← sub_self m, ← gaussianReal_map_sub_const m, integral_map (by fun_prop) (by fun_prop)]
  have hmap : (gaussianReal 0 1).map (fun z ↦ √(v : ℝ) * z) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt v.coe_nonneg]
  rw [h0, ← hmap, integral_map (by fun_prop) (by fun_prop)]
  have he : (fun z : ℝ ↦ (√(v : ℝ) * z) ^ 4) = fun z ↦ (v : ℝ) ^ 2 * z ^ 4 := by
    funext z
    rw [mul_pow, show (√(v : ℝ)) ^ 4 = (√(v : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt v.coe_nonneg]
  rw [he, integral_const_mul, gaussian_moments.2.2.2]
  ring

/-! ### The empirical variance of normal estimates -/

variable {Ω 𝒪 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒪] {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℕ → Ω → 𝒪}

omit [MeasurableSpace 𝒪] in
/-- With unit variances, Cochran's `Q` of `n` replications is `(n - 1)` times their empirical
variance. -/
lemma cochranQ_one_eq (est : 𝒪 → ℝ) {n : ℕ} (hn : 2 ≤ n) (ω : Ω) :
    cochranQ (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ est (T i ω)) =
      ((n : ℝ) - 1) * empiricalVariance est T n ω := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hm : ivwEstimate (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ est (T i ω)) =
      sampleMean est T n ω := by
    simp only [ivwEstimate, weightedMean, ivWeight, div_one, one_mul, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, sampleMean]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ est (T i ω)) n]
    field_simp
  rw [cochranQ, hm, empiricalVariance, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]
  simp only [ivWeight, div_one, one_mul]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ (est (T i ω) - sampleMean est T n ω) ^ 2) n

omit [IsProbabilityMeasure P] in
/-- **Exact variance of the empirical variance of normal estimates.** If the estimates of `n ≥ 2`
i.i.d. replications are `N(m, σ²)` with `σ² > 0`, then `Var EmpSE² = 2 σ⁴ / (n - 1)`. -/
theorem variance_empiricalVariance_of_gaussian (hT : IsIIDSample T P) {est : 𝒪 → ℝ}
    (hest : Measurable est) {m v : ℝ} (hv : 0 < v)
    (hlaw : HasLaw (fun ω ↦ est (T 0 ω)) (gaussianReal m v.toNNReal) P) {n : ℕ} (hn : 2 ≤ n) :
    Var[empiricalVariance est T n; P] = 2 * v ^ 2 / ((n : ℝ) - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : (k : ℝ) ≠ 0 := by
    have : 1 ≤ k := by omega
    positivity
  have hind : iIndepFun (fun (i : Fin (k + 1)) ω ↦ est (T i ω)) P :=
    (hT.comp hest).indep.precomp Fin.val_injective
  have hY : ∀ i : Fin (k + 1), HasLaw (fun ω ↦ est (T i ω))
      (gaussianReal m (v * (fun _ : Fin (k + 1) ↦ (1 : ℝ)) i).toNNReal) P := by
    intro i
    refine ⟨hest.comp_aemeasurable (hT.aemeasurable i), ?_⟩
    rw [mul_one, ← hlaw.map_eq]
    exact ((hT.ident i).comp hest).map_eq
  have hQ := hasLaw_cochranQ_div (m := k) (by simp) (fun _ ↦ one_pos) hv hind hY
  have hVQ : Var[fun ω ↦ cochranQ (fun _ : Fin (k + 1) ↦ (1 : ℝ))
      (fun i ↦ est (T i ω)) / v; P] = 2 * k := by
    rw [hQ.variance_eq, variance_id_chiSquared]
  have he : empiricalVariance est T (k + 1) = fun ω ↦ v / k *
      (cochranQ (fun _ : Fin (k + 1) ↦ (1 : ℝ)) (fun i ↦ est (T i ω)) / v) := by
    funext ω
    rw [cochranQ_one_eq est hn]
    push_cast
    field_simp
    ring
  have hk1 : ((k + 1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
  rw [he, variance_const_mul, hVQ, hk1]
  field_simp

omit [MeasurableSpace 𝒪] [IsProbabilityMeasure P] in
/-- Under normality, the plug in moments of the estimates: mean `m`, variance `σ²`, centered
fourth moment `3 σ⁴`, and a finite fourth moment. -/
theorem moments_of_gaussian {est : 𝒪 → ℝ} {m v : ℝ} (hv : 0 ≤ v)
    (hlaw : HasLaw (fun ω ↦ est (T 0 ω)) (gaussianReal m v.toNNReal) P) :
    P[fun ω ↦ est (T 0 ω)] = m ∧ Var[fun ω ↦ est (T 0 ω); P] = v ∧
      P[fun ω ↦ (est (T 0 ω) - P[fun ω ↦ est (T 0 ω)]) ^ 4] = 3 * v ^ 2 ∧
        MemLp (fun ω ↦ est (T 0 ω)) 4 P := by
  have hm : P[fun ω ↦ est (T 0 ω)] = m := by
    rw [hlaw.integral_eq, integral_id_gaussianReal]
  refine ⟨hm, ?_, ?_, hlaw.memLp (memLp_id_gaussianReal 4)⟩
  · rw [hlaw.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hv]
  · rw [hm]
    have h := hlaw.integral_comp (f := fun x : ℝ ↦ (x - m) ^ 4) (by fun_prop)
    simp only [Function.comp_def] at h
    rw [h, integral_sub_pow_four_gaussianReal, Real.coe_toNNReal _ hv]

/-! ### What the normal theory formula approximates -/

/-- **The asymptotic variance of the empirical standard error equals `σ² / 2` exactly when
`μ₄ = 3 σ⁴`.** For `σ² > 0`, `(μ₄ - σ⁴) / (4 σ²) = σ² / 2 ↔ μ₄ = 3 σ⁴`. -/
theorem limitVariance_empiricalSE_eq_half_iff {σ2 μ4 : ℝ} (hσ : 0 < σ2) :
    (μ4 - σ2 ^ 2) / (4 * σ2) = σ2 / 2 ↔ μ4 = 3 * σ2 ^ 2 := by
  rw [div_eq_div_iff (by positivity) two_ne_zero]
  constructor <;> intro h <;> nlinarith

/-- **Asymptotic normality of the empirical standard error of normal estimates.** If the
estimates are `N(m, σ²)` with `σ² > 0`, then `√n (EmpSE - σ)` converges in distribution to every
variable with law `N(0, σ² / 2)`. -/
theorem tendstoInDistribution_empiricalSE_of_gaussian (hT : IsIIDSample T P) {est : 𝒪 → ℝ}
    (hest : Measurable est) {m v : ℝ} (hv : 0 < v)
    (hlaw : HasLaw (fun ω ↦ est (T 0 ω)) (gaussianReal m v.toNNReal) P)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (v / 2).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √n * (empiricalSE est T n ω - √v)) atTop Y
      (fun _ ↦ P) P' := by
  obtain ⟨-, hV, h4c, h4⟩ := moments_of_gaussian hv.le hlaw
  have hv' : 0 < Var[fun ω ↦ est (T 0 ω); P] := hV ▸ hv
  have h := tendstoInDistribution_empiricalSE hT hest h4 hv' (Y := Y) (P' := P') (by
    rw [h4c, hV, (limitVariance_empiricalSE_eq_half_iff hv).2 rfl]
    exact hY)
  simpa only [hV] using h

/-- **The normal theory Monte Carlo standard error, scaled by `√n`, converges to `σ / √2`** almost
surely, for square integrable estimates of any law. By `limitVariance_empiricalSE_eq_half_iff`
the limit is the asymptotic standard deviation of `√n (EmpSE - σ)` exactly when `μ₄ = 3 σ⁴`. -/
theorem tendsto_ae_sqrt_mul_normalTheorySE (hT : IsIIDSample T P) {est : 𝒪 → ℝ}
    (hest : Measurable est) (h2 : MemLp (fun ω ↦ est (T 0 ω)) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ √(n : ℝ) * (empiricalSE est T n ω / √(2 * ((n : ℝ) - 1))))
      atTop (𝓝 (√(Var[fun ω ↦ est (T 0 ω); P]) / √2)) := by
  have hr : Tendsto (fun n : ℕ ↦ √((n : ℝ) / ((n : ℝ) - 1) / 2)) atTop (𝓝 (√(1 / 2))) :=
    (tendsto_natCast_div_sub_one.div_const 2).sqrt
  filter_upwards [tendsto_ae_empiricalSE hT hest h2] with ω hω
  have h := hω.mul hr
  rw [Real.sqrt_div' 1 (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_one, mul_one_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div' _ (by linarith),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : √((n : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have h2' : √(2 : ℝ) ≠ 0 := by positivity
  field_simp

end SimulationPerformance

end CausalInference
