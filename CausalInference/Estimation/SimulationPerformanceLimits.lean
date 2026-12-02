/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.SimulationPerformance

/-!
# Consistency of the performance measures of a simulation study

As the number `n` of replications of a simulation study grows, every Monte Carlo performance
measure converges almost surely to the performance measure of the law of one record. The proofs
apply the strong law of large numbers (`IsIIDSample.tendsto_ae_smul_sum`) to the means of the
records and the continuity of the maps that build each measure from these means.

## Main results

* `tendsto_ae_biasEstimate`, `tendsto_ae_mseEstimate`, `tendsto_ae_rejectionRate`,
  `tendsto_ae_coverageEstimate`: the mean based measures.
* `tendsto_ae_empiricalVariance`, `tendsto_ae_empiricalSE`: `EmpSE² → Var θ̂` and
  `EmpSE → SD θ̂`.
* `tendsto_ae_modelSEEstimate`, `tendsto_ae_relErrorModelSE`: `ModSE → √(E se²)` and
  `ModSE / EmpSE - 1 → √(E se²) / SD θ̂ - 1` when `Var θ̂ > 0`.
* `tendsto_ae_relPrecision`: `EmpSE_A² / EmpSE_B² - 1 → Var θ̂_A / Var θ̂_B - 1` when
  `Var θ̂_B > 0`.
* `tendsto_ae_biasElimCoverageEstimate`: the proportion of intervals containing the mean `θ̄` of
  the estimates converges to `P(lo ≤ E θ̂ ≤ up)` when neither endpoint has an atom at `E θ̂`. The
  center `θ̄` is random and shared by all replications, so this is not a mean of i.i.d. terms; the
  proof controls the replications whose endpoints lie near `E θ̂`.

## References

* T. P. Morris, I. R. White and M. J. Crowther (2019), *Using simulation studies to evaluate
  statistical methods*, Statistics in Medicine 38, 2074 to 2102.
* A. W. van der Vaart (1998), *Asymptotic Statistics*, chapter 2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal

namespace CausalInference

namespace SimulationPerformance

variable {Ω 𝒪 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒪] {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℕ → Ω → 𝒪}

/-- **Strong law for the mean of the records.** -/
theorem tendsto_ae_sampleMean (hT : IsIIDSample T P) {f : 𝒪 → ℝ} (hf : Measurable f)
    (hi : Integrable (fun ω ↦ f (T 0 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ sampleMean f T n ω) atTop (𝓝 (P[fun ω ↦ f (T 0 ω)])) := by
  filter_upwards [hT.tendsto_ae_smul_sum hf hi] with ω hω
  simpa only [smul_eq_mul, sampleMean] using hω

/-- **Consistency of the bias estimate**: almost surely `Bias^ → E θ̂ - θ`. -/
theorem tendsto_ae_biasEstimate (hT : IsIIDSample T P) {est : 𝒪 → ℝ} (hest : Measurable est)
    (hi : Integrable (fun ω ↦ est (T 0 ω)) P) (θ : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ biasEstimate est θ T n ω) atTop
      (𝓝 (P[fun ω ↦ est (T 0 ω)] - θ)) := by
  filter_upwards [tendsto_ae_sampleMean hT hest hi] with ω hω
  exact hω.sub_const θ

/-- **Consistency of the mean squared error estimate**: almost surely
`MSE^ → E(θ̂ - θ)² = Var θ̂ + (E θ̂ - θ)²`. -/
theorem tendsto_ae_mseEstimate (hT : IsIIDSample T P) {est : 𝒪 → ℝ} (hest : Measurable est)
    (h2 : MemLp (fun ω ↦ est (T 0 ω)) 2 P) (θ : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ mseEstimate est θ T n ω) atTop
      (𝓝 (Var[fun ω ↦ est (T 0 ω); P] + (P[fun ω ↦ est (T 0 ω)] - θ) ^ 2)) := by
  rw [← integral_sub_sq h2 θ]
  exact tendsto_ae_sampleMean hT ((hest.sub_const θ).pow_const 2)
    (h2.sub (memLp_const θ)).integrable_sq

/-- **Consistency of a rate (power, type I error)**: almost surely the proportion of replications
in a measurable set `A` of records converges to `P(T₀ ∈ A)`. -/
theorem tendsto_ae_rejectionRate (hT : IsIIDSample T P) {A : Set 𝒪} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ rejectionRate A T n ω) atTop (𝓝 ((P.map (T 0)).real A)) := by
  rw [← integral_indicator_comp hT hA]
  exact tendsto_ae_sampleMean hT (measurable_one.indicator hA)
    ((memLp_indicator_comp hT hA 1).integrable le_rfl)

/-- **Consistency of the coverage estimate**: almost surely the proportion of intervals that
contain `θ` converges to the coverage `P(lo(T₀) ≤ θ ≤ up(T₀))`. -/
theorem tendsto_ae_coverageEstimate (hT : IsIIDSample T P) {lo up : 𝒪 → ℝ} (hlo : Measurable lo)
    (hup : Measurable up) (θ : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ coverageEstimate lo up θ T n ω) atTop
      (𝓝 ((P.map (T 0)).real (coverSet lo up θ))) :=
  tendsto_ae_rejectionRate hT (measurableSet_coverSet hlo hup θ)

/-- `n / (n - 1) → 1`. -/
lemma tendsto_natCast_div_sub_one : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
  simpa [sub_eq_add_neg] using tendsto_natCast_div_add_atTop (-1 : ℝ)

/-- **Consistency of the empirical variance**: almost surely `EmpSE² → Var θ̂`. -/
theorem tendsto_ae_empiricalVariance (hT : IsIIDSample T P) {est : 𝒪 → ℝ}
    (hest : Measurable est) (h2 : MemLp (fun ω ↦ est (T 0 ω)) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empiricalVariance est T n ω) atTop
      (𝓝 (Var[fun ω ↦ est (T 0 ω); P])) := by
  filter_upwards [tendsto_ae_sampleMean hT (hest.pow_const 2) h2.integrable_sq,
    tendsto_ae_sampleMean hT hest (h2.integrable one_le_two)] with ω h1 h2'
  have h := tendsto_natCast_div_sub_one.mul (h1.sub (h2'.pow 2))
  rw [one_mul] at h
  have hV := variance_eq_sub h2
  simp only [Pi.pow_apply] at hV
  rw [hV]
  refine h.congr fun n ↦ ?_
  rw [empiricalVariance_eq]

/-- **Consistency of the empirical standard error**: almost surely `EmpSE → SD θ̂`. -/
theorem tendsto_ae_empiricalSE (hT : IsIIDSample T P) {est : 𝒪 → ℝ} (hest : Measurable est)
    (h2 : MemLp (fun ω ↦ est (T 0 ω)) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empiricalSE est T n ω) atTop
      (𝓝 (√(Var[fun ω ↦ est (T 0 ω); P]))) := by
  filter_upwards [tendsto_ae_empiricalVariance hT hest h2] with ω hω
  exact hω.sqrt

/-- **Consistency of the average model based standard error**: almost surely
`ModSE → √(E se²)`. -/
theorem tendsto_ae_modelSEEstimate (hT : IsIIDSample T P) {se : 𝒪 → ℝ} (hse : Measurable se)
    (h2 : MemLp (fun ω ↦ se (T 0 ω)) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ modelSEEstimate se T n ω) atTop
      (𝓝 (√(P[fun ω ↦ se (T 0 ω) ^ 2]))) := by
  filter_upwards [tendsto_ae_sampleMean hT (hse.pow_const 2) h2.integrable_sq] with ω hω
  exact hω.sqrt

/-- **Consistency of the relative error of the model based standard error**: if `Var θ̂ > 0`,
then almost surely `ModSE / EmpSE - 1 → √(E se²) / SD θ̂ - 1`. -/
theorem tendsto_ae_relErrorModelSE (hT : IsIIDSample T P) {est se : 𝒪 → ℝ}
    (hest : Measurable est) (hse : Measurable se) (h2 : MemLp (fun ω ↦ est (T 0 ω)) 2 P)
    (hse2 : MemLp (fun ω ↦ se (T 0 ω)) 2 P) (hv : 0 < Var[fun ω ↦ est (T 0 ω); P]) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ relErrorModelSE est se T n ω) atTop
      (𝓝 (√(P[fun ω ↦ se (T 0 ω) ^ 2]) / √(Var[fun ω ↦ est (T 0 ω); P]) - 1)) := by
  filter_upwards [tendsto_ae_modelSEEstimate hT hse hse2, tendsto_ae_empiricalSE hT hest h2]
    with ω h1 h2'
  exact (h1.div h2' (Real.sqrt_pos.2 hv).ne').sub_const 1

/-- **Consistency of the relative increase in precision**: for two methods on the same simulated
data sets with `Var θ̂_B > 0`, almost surely
`EmpSE_A² / EmpSE_B² - 1 → Var θ̂_A / Var θ̂_B - 1`. -/
theorem tendsto_ae_relPrecision (hT : IsIIDSample T P) {estA estB : 𝒪 → ℝ}
    (hA : Measurable estA) (hB : Measurable estB) (hA2 : MemLp (fun ω ↦ estA (T 0 ω)) 2 P)
    (hB2 : MemLp (fun ω ↦ estB (T 0 ω)) 2 P) (hv : Var[fun ω ↦ estB (T 0 ω); P] ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ relPrecision estA estB T n ω) atTop
      (𝓝 (Var[fun ω ↦ estA (T 0 ω); P] / Var[fun ω ↦ estB (T 0 ω); P] - 1)) := by
  filter_upwards [tendsto_ae_empiricalVariance hT hA hA2,
    tendsto_ae_empiricalVariance hT hB hB2] with ω h1 h2'
  exact (h1.div h2' hv).sub_const 1

/-! ### Bias eliminated coverage -/

/-- The records whose value `g` lies within `δ` of `m`. -/
def nearSet (g : 𝒪 → ℝ) (m δ : ℝ) : Set 𝒪 := {x | |g x - m| ≤ δ}

omit [MeasurableSpace 𝒪] in
/-- If `|c - m| < δ`, the coverage indicators at `c` and at `m` differ only on records with an
endpoint within `δ` of `m`. -/
lemma abs_indicator_coverSet_sub_le (lo up : 𝒪 → ℝ) {c m δ : ℝ} (hc : |c - m| < δ) (x : 𝒪) :
    |(coverSet lo up c).indicator (1 : 𝒪 → ℝ) x - (coverSet lo up m).indicator 1 x| ≤
      (nearSet lo m δ).indicator 1 x + (nearSet up m δ).indicator 1 x := by
  have h0 : ∀ (S : Set 𝒪), 0 ≤ S.indicator (1 : 𝒪 → ℝ) x := fun S ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have h1 : ∀ (S : Set 𝒪), S.indicator (1 : 𝒪 → ℝ) x ≤ 1 := fun S ↦
    Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x
  by_cases hlo : x ∈ nearSet lo m δ
  · rw [Set.indicator_of_mem hlo, Pi.one_apply, abs_le]
    have := h0 (nearSet up m δ)
    constructor <;> linarith [h0 (coverSet lo up c), h0 (coverSet lo up m),
      h1 (coverSet lo up c), h1 (coverSet lo up m)]
  by_cases hup : x ∈ nearSet up m δ
  · rw [Set.indicator_of_mem hup, Pi.one_apply, abs_le]
    have := h0 (nearSet lo m δ)
    constructor <;> linarith [h0 (coverSet lo up c), h0 (coverSet lo up m),
      h1 (coverSet lo up c), h1 (coverSet lo up m)]
  have hl : δ < |lo x - m| := not_le.1 hlo
  have hu : δ < |up x - m| := not_le.1 hup
  have hiff : x ∈ coverSet lo up c ↔ x ∈ coverSet lo up m := by
    simp only [coverSet, Set.mem_ofPred_eq]
    rw [abs_lt] at hc
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor
    all_goals
      first
      | (by_contra hh; push Not at hh
         rcases lt_abs.1 hl with h' | h' <;> rcases lt_abs.1 hu with h'' | h'' <;> linarith)
  have heq : (coverSet lo up c).indicator (1 : 𝒪 → ℝ) x = (coverSet lo up m).indicator 1 x := by
    by_cases hx : x ∈ coverSet lo up m
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.2 hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h ↦ hx (hiff.1 h))]
  rw [heq, sub_self, abs_zero]
  exact add_nonneg (h0 _) (h0 _)

omit [MeasurableSpace 𝒪] in
/-- The Monte Carlo means preserve a pointwise bound on the absolute difference. -/
lemma abs_sampleMean_sub_le {f g h : 𝒪 → ℝ} (hle : ∀ x, |f x - g x| ≤ h x) (n : ℕ) (ω : Ω) :
    |sampleMean f T n ω - sampleMean g T n ω| ≤ sampleMean h T n ω := by
  simp only [sampleMean, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ ↦ hle _)) (inv_nonneg.2 (Nat.cast_nonneg n))

/-- The law of the records gives vanishing mass to the records with `g` within `1/(k + 1)` of
`m` when `g` has no atom at `m`. -/
lemma tendsto_measureReal_nearSet {ν : Measure 𝒪} [IsFiniteMeasure ν] {g : 𝒪 → ℝ}
    (hg : Measurable g) {m : ℝ} (hatom : ν (g ⁻¹' {m}) = 0) :
    Tendsto (fun k : ℕ ↦ ν.real (nearSet g m (1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
  have hmeas : ∀ k : ℕ, MeasurableSet (nearSet g m (1 / ((k : ℝ) + 1))) := fun k ↦
    measurableSet_le (continuous_abs.measurable.comp (hg.sub_const m)) measurable_const
  have hanti : Antitone fun k : ℕ ↦ nearSet g m (1 / ((k : ℝ) + 1)) := by
    intro i j hij x hx
    simp only [nearSet, Set.mem_ofPred_eq] at hx ⊢
    refine hx.trans (one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast Nat.add_le_add_right hij 1
  have hinter : (⋂ k : ℕ, nearSet g m (1 / ((k : ℝ) + 1))) = g ⁻¹' {m} := by
    ext x
    simp only [nearSet, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hne
      have hpos : 0 < |g x - m| := abs_pos.2 (sub_ne_zero.2 hne)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      linarith [h k]
    · intro h k
      rw [h, sub_self, abs_zero]
      positivity
  have h := tendsto_measure_iInter_atTop (μ := ν) (fun k ↦ (hmeas k).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hinter, hatom] at h
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simpa [Function.comp_def, measureReal_def] using h'

/-- **Consistency of the bias eliminated coverage.** Let the estimates be integrable with mean
`m = E θ̂`, and let neither endpoint of the interval have an atom at `m` under the law of a record.
Then almost surely the proportion of the first `n` intervals that contain the mean `θ̄` of the
first `n` estimates converges to `P(lo ≤ m ≤ up)`. -/
theorem tendsto_ae_biasElimCoverageEstimate (hT : IsIIDSample T P) {est lo up : 𝒪 → ℝ}
    (hest : Measurable est) (hlo : Measurable lo) (hup : Measurable up)
    (hi : Integrable (fun ω ↦ est (T 0 ω)) P)
    (hatlo : (P.map (T 0)) (lo ⁻¹' {P[fun ω ↦ est (T 0 ω)]}) = 0)
    (hatup : (P.map (T 0)) (up ⁻¹' {P[fun ω ↦ est (T 0 ω)]}) = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ biasElimCoverageEstimate lo up est T n ω) atTop
      (𝓝 ((P.map (T 0)).real (coverSet lo up (P[fun ω ↦ est (T 0 ω)])))) := by
  set m := P[fun ω ↦ est (T 0 ω)] with hm
  set ν := P.map (T 0) with hν
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hT.aemeasurable 0)).2 inferInstance
  set δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) with hδ
  have hδpos : ∀ k, 0 < δ k := fun k ↦ by simp only [hδ]; positivity
  have hL : ∀ k, MeasurableSet (nearSet lo m (δ k)) := fun k ↦
    measurableSet_le (continuous_abs.measurable.comp (hlo.sub_const m)) measurable_const
  have hU : ∀ k, MeasurableSet (nearSet up m (δ k)) := fun k ↦
    measurableSet_le (continuous_abs.measurable.comp (hup.sub_const m)) measurable_const
  have hall : ∀ᵐ ω ∂P, ∀ k, Tendsto (fun n ↦ rejectionRate (nearSet lo m (δ k)) T n ω) atTop
      (𝓝 (ν.real (nearSet lo m (δ k)))) ∧
      Tendsto (fun n ↦ rejectionRate (nearSet up m (δ k)) T n ω) atTop
        (𝓝 (ν.real (nearSet up m (δ k)))) :=
    ae_all_iff.2 fun k ↦ (tendsto_ae_rejectionRate hT (hL k)).and
      (tendsto_ae_rejectionRate hT (hU k))
  have hνL := tendsto_measureReal_nearSet hlo hatlo (ν := ν)
  have hνU := tendsto_measureReal_nearSet hup hatup (ν := ν)
  filter_upwards [hall, tendsto_ae_sampleMean hT hest hi,
    tendsto_ae_coverageEstimate hT hlo hup m] with ω hω hmean hcov
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := ((hνL.add hνU).eventually (gt_mem_nhds (show (0 : ℝ) + 0 < ε / 3 by
    linarith))).exists
  obtain ⟨hk1, hk2⟩ := hω k
  have ev1 := (hk1.add hk2).eventually (gt_mem_nhds (show ν.real (nearSet lo m (δ k)) +
    ν.real (nearSet up m (δ k)) < ν.real (nearSet lo m (δ k)) +
      ν.real (nearSet up m (δ k)) + ε / 3 by linarith))
  have ev2 := (Metric.tendsto_atTop.1 hcov) (ε / 3) (by positivity)
  have ev3 := (Metric.tendsto_atTop.1 hmean) (δ k) (hδpos k)
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 ev1
  obtain ⟨N2, hN2⟩ := ev2
  obtain ⟨N3, hN3⟩ := ev3
  refine ⟨max N1 (max N2 N3), fun n hn ↦ ?_⟩
  have a1 := hN1 n (le_of_max_le_left hn)
  have a2 := hN2 n (le_trans (le_max_left _ _) (le_of_max_le_right hn))
  have a3 := hN3 n (le_trans (le_max_right _ _) (le_of_max_le_right hn))
  rw [Real.dist_eq] at a2 a3
  have hbd := abs_sampleMean_sub_le (T := T)
    (abs_indicator_coverSet_sub_le lo up a3) n ω
  have hsplit : sampleMean (fun x ↦ (nearSet lo m (δ k)).indicator (1 : 𝒪 → ℝ) x +
      (nearSet up m (δ k)).indicator 1 x) T n ω =
      rejectionRate (nearSet lo m (δ k)) T n ω + rejectionRate (nearSet up m (δ k)) T n ω := by
    simp only [rejectionRate, sampleMean, sum_add_distrib, mul_add]
  rw [hsplit] at hbd
  change |rejectionRate (coverSet lo up (sampleMean est T n ω)) T n ω -
    rejectionRate (coverSet lo up m) T n ω| ≤ _ at hbd
  change dist (rejectionRate (coverSet lo up (sampleMean est T n ω)) T n ω) _ < ε
  rw [Real.dist_eq]
  change |rejectionRate (coverSet lo up m) T n ω - _| < ε / 3 at a2
  rw [abs_lt] at a2
  rw [abs_le] at hbd
  rw [abs_lt]
  constructor <;> linarith [hbd.1, hbd.2, a2.1, a2.2]

end SimulationPerformance

end CausalInference
