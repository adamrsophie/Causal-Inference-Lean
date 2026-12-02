/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.SimulationPerformanceNormalTheory

/-!
# Examples: the performance measures of a simulation study with normal estimates

The model: the record of each replication is the estimate itself, `𝒪 = ℝ`, `est = id`, with law
`N(1, 4)`, so the true value `θ = 0` is estimated with bias `1`, variance `4`, mean squared error
`5` and centered fourth moment `48`. The model based standard error is the constant `2`, the
interval is `est ± 4`. The exact moments of `SimulationPerformance` and
`SimulationPerformanceNormalTheory` and the numbers of replications are instantiated with their
hypotheses discharged; the limits are in `SimulationPerformanceExamplesLimits`.
`exists_isIIDSample` provides such samples, so the model is not vacuous.

A second model, for the paired comparison: pairs `(X, Y)` of independent `N(0, 1)` variables; the
independent design reports `(X, Y)`, the paired design `(X, X)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace CausalInference

namespace SimulationPerformance

namespace Examples

/-- The model is not vacuous: an i.i.d. sample with law `N(1, 4)` exists. -/
example : ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω, ∃ T : ℕ → Ω → ℝ,
    IsProbabilityMeasure P ∧ IsIIDSample T P ∧ HasLaw (T 0) (gaussianReal 1 (4 : ℝ).toNNReal) P :=
  let ⟨Ω, m, P, T, hP, _, hT, hlaw⟩ := exists_isIIDSample (gaussianReal 1 (4 : ℝ).toNNReal)
  ⟨Ω, m, P, T, hP, hT, hlaw 0⟩

/-! ### The number of replications -/

/-- Coverage `0.95` with Monte Carlo standard error `0.005` needs `1900` replications. -/
example : IsLeast {n : ℕ | 0 < n ∧ √((0.95 * (1 - 0.95)) / n) ≤ 0.005} 1900 := by
  have h := isLeast_replications (v := 0.95 * (1 - 0.95)) (se := 0.005) (by norm_num) (by norm_num)
  have hc : ⌈(0.95 * (1 - 0.95) : ℝ) / 0.005 ^ 2⌉₊ = 1900 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  rwa [hc] at h

/-- The worst case `p = 1/2` with Monte Carlo standard error `0.005` needs `10000` replications. -/
example : ⌈1 / (4 * (0.005 : ℝ) ^ 2)⌉₊ = 10000 := by
  rw [Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-- For the bias with `Var θ̂ ≤ 4` and target Monte Carlo standard error `0.1`, `400`
replications suffice. -/
example : ⌈(4 : ℝ) / 0.1 ^ 2⌉₊ = 400 := by
  rw [Nat.ceil_eq_iff (by norm_num)]
  norm_num

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℕ → Ω → ℝ}

/-- The model based standard error and the interval endpoints. -/
noncomputable def se2 : ℝ → ℝ := fun _ ↦ 2

omit [IsProbabilityMeasure P] in
/-- The facts of the model. -/
lemma model_facts (hlaw : HasLaw (T 0) (gaussianReal 1 (4 : ℝ).toNNReal) P) :
    P[fun ω ↦ id (T 0 ω)] = 1 ∧ Var[fun ω ↦ id (T 0 ω); P] = 4 ∧
      P[fun ω ↦ (id (T 0 ω) - P[fun ω ↦ id (T 0 ω)]) ^ 4] = 48 ∧
        MemLp (fun ω ↦ id (T 0 ω)) 4 P := by
  obtain ⟨h1, h2, h3, h4⟩ := moments_of_gaussian (est := id) (by norm_num : (0 : ℝ) ≤ 4) hlaw
  exact ⟨h1, h2, by rw [h3]; norm_num, h4⟩

lemma memLp_se2 (p : ℝ≥0∞) : MemLp (fun ω ↦ se2 (T 0 ω)) p P := memLp_const 2

lemma integral_se2_sq : P[fun ω ↦ se2 (T 0 ω) ^ 2] = 4 := by
  simp [se2]
  norm_num

/-! ### Exact moments -/

section Exact

variable (hT : IsIIDSample T P) (hlaw : HasLaw (T 0) (gaussianReal 1 (4 : ℝ).toNNReal) P)
include hT hlaw

/-- `E Bias^ = 1` and `Var Bias^ = 4 / n`. -/
example {n : ℕ} (hn : n ≠ 0) :
    P[biasEstimate id 0 T n] = 1 ∧ Var[biasEstimate id 0 T n; P] = 4 / n := by
  obtain ⟨h1, h2, -, h4⟩ := model_facts hlaw
  have h2' : MemLp (fun ω ↦ id (T 0 ω)) 2 P := h4.mono_exponent (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [integral_biasEstimate hT measurable_id (h2'.integrable one_le_two) 0 hn, h1]
    norm_num
  · rw [variance_biasEstimate hT measurable_id h2' 0 hn, h2]

/-- `E MSE^ = 5`, and its variance is `Var((θ̂ - θ)²) / n`. -/
example {n : ℕ} (hn : n ≠ 0) :
    P[mseEstimate id 0 T n] = 5 ∧
      Var[mseEstimate id 0 T n; P] = Var[fun ω ↦ (id (T 0 ω) - 0) ^ 2; P] / n := by
  obtain ⟨h1, h2, -, h4⟩ := model_facts hlaw
  obtain ⟨e1, e2⟩ := mseEstimate_moments hT measurable_id h4 0 hn
  refine ⟨?_, e2⟩
  rw [e1, h1, h2]
  norm_num

/-- `E EmpSE² = 4` for `n ≥ 2`, and under normality `Var EmpSE² = 32 / (n - 1)`. -/
example {n : ℕ} (hn : 2 ≤ n) :
    P[empiricalVariance id T n] = 4 ∧ Var[empiricalVariance id T n; P] = 32 / ((n : ℝ) - 1) := by
  obtain ⟨-, h2, -, h4⟩ := model_facts hlaw
  refine ⟨?_, ?_⟩
  · rw [integral_empiricalVariance hT measurable_id (h4.mono_exponent (by norm_num)) hn, h2]
  · rw [variance_empiricalVariance_of_gaussian hT measurable_id (by norm_num : (0 : ℝ) < 4)
      hlaw hn]
    norm_num

/-- The squared average model based standard error is `4` on average, with variance `0`. -/
example {n : ℕ} (hn : n ≠ 0) :
    P[fun ω ↦ modelSEEstimate se2 T n ω ^ 2] = 4 ∧
      Var[fun ω ↦ modelSEEstimate se2 T n ω ^ 2; P] = 0 := by
  obtain ⟨e1, e2⟩ := modelSEEstimate_sq_moments (se := se2) hT measurable_const
    (memLp_se2 4) hn
  refine ⟨by rw [e1, integral_se2_sq], ?_⟩
  rw [e2, show (fun ω ↦ se2 (T 0 ω) ^ 2) = fun _ ↦ (4 : ℝ) by funext; simp [se2]; norm_num,
    variance_eq_integral aemeasurable_const]
  simp

/-- The rate of estimates below `1` and the coverage of `est ± 4`: unbiased, binomial variance. -/
example {n : ℕ} (hn : n ≠ 0) :
    P[rejectionRate (Iic 1) T n] = (P.map (T 0)).real (Iic 1) ∧
      Var[rejectionRate (Iic 1) T n; P] =
        (P.map (T 0)).real (Iic 1) * (1 - (P.map (T 0)).real (Iic 1)) / n ∧
      P[coverageEstimate (fun x ↦ x - 4) (fun x ↦ x + 4) 0 T n] =
        (P.map (T 0)).real (coverSet (fun x ↦ x - 4) (fun x ↦ x + 4) 0) :=
  ⟨integral_rejectionRate hT measurableSet_Iic hn, variance_rejectionRate hT measurableSet_Iic hn,
    (coverageEstimate_moments hT (measurable_id.sub_const 4) (measurable_id.add_const 4) 0 hn).1⟩

/-- The mean of the estimates is integrable and has mean `1`; their variance over `n`
replications is `4 / n`. -/
example {n : ℕ} (hn : n ≠ 0) :
    P[sampleMean id T n] = 1 ∧ Var[sampleMean id T n; P] = 4 / n := by
  obtain ⟨h1, h2, -, h4⟩ := model_facts hlaw
  have h2' : MemLp (fun ω ↦ id (T 0 ω)) 2 P := h4.mono_exponent (by norm_num)
  exact ⟨(integral_sampleMean hT measurable_id (h2'.integrable one_le_two) hn).trans h1,
    (variance_sampleMean hT measurable_id h2' hn).trans (by rw [h2])⟩

/-- Replications for the rate of estimates below `1` and for the bias. -/
example (hp : (P.map (T 0)).real (Iic 1) ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hn0 : 0 < n)
    (hn : ⌈(4 : ℝ) / 0.1 ^ 2⌉₊ ≤ n) :
    IsLeast {n : ℕ | 0 < n ∧ √(Var[rejectionRate (Iic 1) T n; P]) ≤ 0.005}
      ⌈(P.map (T 0)).real (Iic 1) * (1 - (P.map (T 0)).real (Iic 1)) / 0.005 ^ 2⌉₊ ∧
    (∀ m : ℕ, ⌈1 / (4 * (0.005 : ℝ) ^ 2)⌉₊ ≤ m → √(Var[rejectionRate (Iic 1) T m; P]) ≤ 0.005) ∧
    √(Var[biasEstimate id 0 T n; P]) ≤ 0.1 := by
  obtain ⟨-, h2, -, h4⟩ := model_facts hlaw
  exact ⟨isLeast_replications_rate hT measurableSet_Iic hp (by norm_num),
    (replications_rate_worst hT measurableSet_Iic (by norm_num)).2,
    replications_bias hT measurable_id (h4.mono_exponent (by norm_num)) 0 h2.le (by norm_num)
      hn0 hn⟩

end Exact

/-! ### Two methods on the same data sets -/

omit [IsProbabilityMeasure P] in
lemma pair_facts {W : ℕ → Ω → ℝ × ℝ}
    (hlaw : HasLaw (W 0) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P) :
    HasLaw (fun ω ↦ (W 0 ω).1) (gaussianReal 0 1) P ∧
      HasLaw (fun ω ↦ (W 0 ω).2) (gaussianReal 0 1) P := by
  refine ⟨HasLaw.comp ⟨measurable_fst.aemeasurable, ?_⟩ hlaw,
    HasLaw.comp ⟨measurable_snd.aemeasurable, ?_⟩ hlaw⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
  · rw [Measure.map_snd_prod, measure_univ, one_smul]

section Paired

variable {W : ℕ → Ω → ℝ × ℝ} (hW : IsIIDSample W P)
  (hlaw : HasLaw (W 0) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P)
include hW hlaw

/-- **Paired against independent.** With `n` replications, comparing two methods with unit
variances on the same data sets (covariance `1`) gives the variance `(1 + 1 - 2) / n = 0` for
the difference of the Monte Carlo means, against `2 / n` for independent data sets; the paired
design is no worse because the covariance is nonnegative. -/
example {n : ℕ} (hn : n ≠ 0) :
    Var[fun ω ↦ sampleMean Prod.fst (fun i ω ↦ ((W i ω).1, (W i ω).1)) n ω -
        sampleMean Prod.snd (fun i ω ↦ ((W i ω).1, (W i ω).1)) n ω; P] ≤
      Var[fun ω ↦ sampleMean Prod.fst W n ω - sampleMean Prod.snd W n ω; P] ∧
    Var[fun ω ↦ sampleMean Prod.fst W n ω - sampleMean Prod.snd W n ω; P] = 2 / n := by
  obtain ⟨h1, h2⟩ := pair_facts hlaw
  have hX : Var[fun ω ↦ (W 0 ω).1; P] = 1 := by
    rw [h1.variance_eq, variance_id_gaussianReal]; rfl
  have hY : Var[fun ω ↦ (W 0 ω).2; P] = 1 := by
    rw [h2.variance_eq, variance_id_gaussianReal]; rfl
  have m1 : MemLp (fun ω ↦ (W 0 ω).1) 2 P := h1.memLp (memLp_id_gaussianReal 2)
  have m2 : MemLp (fun ω ↦ (W 0 ω).2) 2 P := h2.memLp (memLp_id_gaussianReal 2)
  have hind : IndepFun (fun ω ↦ (W 0 ω).1) (fun ω ↦ (W 0 ω).2) P :=
    (indepFun_iff_hasLaw_prodMk_prod h1 h2).2 hlaw
  have hT : IsIIDSample (fun i ω ↦ ((W i ω).1, (W i ω).1)) P :=
    hW.comp (measurable_fst.prodMk measurable_fst)
  have hcov : 0 ≤ cov[fun ω ↦ (W 0 ω).1, fun ω ↦ (W 0 ω).1; P] := by
    rw [covariance_self m1.aemeasurable]; exact variance_nonneg _ _
  have h := variance_paired_le_independent_iff hT hW measurable_fst measurable_snd m1 m1 m1 m2
    hind rfl (by rw [hX, hY]) hn
  exact ⟨h.1.2 hcov, by rw [variance_sampleMean_sub_of_indepFun hW measurable_fst
    measurable_snd m1 m2 hind hn, hX, hY]; norm_num⟩

end Paired

end Examples

end SimulationPerformance

end CausalInference
