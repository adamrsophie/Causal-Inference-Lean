/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedBootstrapExamples

/-!
# The bootstrap of the weighted arm mean when the limit variance vanishes

Under the model primitives of the asymptotic normality theorem, the limit variance
`σ² = E[IF²]` of the weighted arm mean of arm `a` vanishes exactly when the outcome residual of
the arm is affine in the centered features: `1{A = a} (Y - m₀) = γᵀ (φ(X) - t)` almost surely
for some `γ` (`weightedArmVariance_eq_zero_iff_exists_affine`). In that case:

* the weighted arm mean of every sample that admits positive balancing weights, has a record in
  arm `a` and satisfies the affine identity at each record equals `m₀`
  (`bootstrapArmMean_eq_of_affine`);
* hence the bootstrap statistic equals `m₀` with conditional probability tending to one, in
  probability (`resampleEventually_bootstrapArmMean_eq_of_variance_zero`), and the data estimate
  equals `m₀` with probability tending to one
  (`withProbTendingToOne_sampleBalancedArmMean_eq_of_variance_zero`);
* both bootstrap intervals are the single point `{m₀}` with probability tending to one
  (`withProbTendingToOne_bootstrapArmMean_intervals_eq_of_variance_zero`): their coverage tends
  to `1`, not to `1 - α`, and `√n` times their length tends to `0` in probability.

So, within the model primitives, a vanishing variance always comes with exactness in the limit;
there is no case of a vanishing variance in which the intervals keep a positive length with
probability bounded away from zero. Exactness does not hold at every resample: a resample whose
features cannot be balanced has a weighted arm mean different from `m₀`, and such resamples have
positive conditional probability at every sample size. In the one arm model
(`oneArmRecordLaw`, `m₀ = 1/2`, `σ² = 0`) the resample made of copies of the record
`(true, true, 1)` has weighted arm mean `1` (`oneArm_bootstrapArmMean_const`); with
probability at least `1/2` the data contain that record, and then the conditional probability of
a resample with weighted arm mean different from `1/2` is positive
(`oneArm_prob_resampleLaw_bootstrapArmMean_ne_pos`).

## Main results

* `resampleEventually_forall_mem_of_ae`, `ResampleEventually.withProbTendingToOne_lt`,
  `resampleEventually_exists_arm`, `withProbTendingToOne_exists_arm`.
* `quantile_eq_of_measureReal_compl_lt`, `percentileInterval_eq_basicInterval_eq_singleton`.
* `resampleEventually_bootstrapArmMean_eq_of_variance_zero`,
  `withProbTendingToOne_sampleBalancedArmMean_eq_of_variance_zero`,
  `withProbTendingToOne_bootstrapArmMean_intervals_eq_of_variance_zero`,
  `tendsto_bootstrapArmMean_coverage_of_variance_zero`,
  `tendstoInMeasure_sqrt_mul_bootstrapArmMean_length_of_variance_zero`.
* `oneArm_bootstrapArmMean_const`, `oneArm_resampleLaw_bootstrapArmMean_ne_pos`,
  `oneArmRecordLaw_real_record`, `oneArm_prob_resampleLaw_bootstrapArmMean_ne_pos`,
  `oneArm_bootstrap_intervals_eq`, `oneArm_bootstrap_coverage`, `oneArm_bootstrap_length`,
  `exists_oneArm_bootstrap_intervals_eq`.

## References

* B. Efron (1979), *Bootstrap methods: another look at the jackknife*, Annals of Statistics 7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Matrix Set
open scoped Topology ENNReal

namespace CausalInference

namespace PopulationAdjustment

open PointTreatment Bootstrap IndirectComparison BiasAnalysis.Distributions

section General

variable {Ω 𝒪 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒪] {P : Measure Ω}
  {O : ℕ → Ω → 𝒪}

/-- **Almost sure properties of every observation hold at every record of the resample.** If
almost surely every observation lies in a measurable set `S`, then every record of the resample
lies in `S` with conditional probability tending to one, in probability. -/
theorem resampleEventually_forall_mem_of_ae {S : Set 𝒪} (hS : MeasurableSet S)
    (h : ∀ᵐ ω ∂P, ∀ k, O k ω ∈ S) :
    ResampleEventually P O fun _ _ y => ∀ i, y i ∈ S := fun κ hκ => by
  refine Eventually.of_forall fun n => ?_
  have hnull : P {ω | ¬ ∀ k, O k ω ∈ S} = 0 := by rwa [ae_iff] at h
  refine (measure_mono fun ω hω => ?_).trans (hnull.le.trans bot_le)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro hall
  have hT : MeasurableSet {y : Fin n → 𝒪 | ¬ ∀ i, y i ∈ S} := by
    have : {y : Fin n → 𝒪 | ¬ ∀ i, y i ∈ S} = (Set.univ.pi fun _ => S)ᶜ := by ext; simp
    rw [this]
    exact (MeasurableSet.univ_pi fun _ => hS).compl
  have h0 : resampleLaw O n ω {y | ¬ ∀ i, y i ∈ S} = 0 := by
    rw [resampleLaw, Measure.map_apply (measurable_resample O n ω) hT]
    have : resample O n ω ⁻¹' {y | ¬ ∀ i, y i ∈ S} = ∅ := by
      ext κ; simp [resample, hall]
    rw [this, measure_empty]
  rw [measureReal_def, h0, ENNReal.toReal_zero] at hω
  linarith

/-- **A fixed level.** If a resample property holds with conditional probability tending to
one, in probability, then for every `c > 0` the data at which its conditional failure
probability is below `c` have probability tending to one. -/
theorem ResampleEventually.withProbTendingToOne_lt {p : (n : ℕ) → Ω → (Fin n → 𝒪) → Prop}
    (h : ResampleEventually P O p) {c : ℝ} (hc : 0 < c) :
    WithProbTendingToOne P fun n => {ω | (resampleLaw O n ω).real {y | ¬ p n ω y} < c} := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  rcases eq_or_ne ε ⊤ with rfl | hε'
  · exact Eventually.of_forall fun _ => le_top
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε'
  filter_upwards [h (min c ε.toReal) (lt_min hc hεr)] with n hn
  refine (measure_mono fun ω hω => ?_).trans (hn.trans ?_)
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω ⊢
    exact (min_le_left _ _).trans hω
  · exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (ENNReal.ofReal_toReal hε').le

/-- Events of probability tending to one inside `B n` give `P(B n) → 1`. -/
theorem _root_.CausalInference.WithProbTendingToOne.tendsto_measureReal_one [IsProbabilityMeasure P]
    {A B : ℕ → Set Ω} (hA : WithProbTendingToOne P A) (hAB : ∀ n, A n ⊆ B n) :
    Tendsto (fun n => P.real (B n)) atTop (𝓝 1) := by
  have hB : Tendsto (fun n => P.real (B n)ᶜ) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hA.mono hAB)
    simpa [Function.comp_def, measureReal_def] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => 1 - P.real (B n)ᶜ)
    (h := fun _ => 1) (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hB)
    tendsto_const_nhds (fun n => ?_) (fun n => measureReal_le_one)
  have h1 : P.real (univ : Set Ω) ≤ P.real (B n) + P.real (B n)ᶜ := by
    rw [← union_compl_self (B n)]; exact measureReal_union_le _ _
  rw [probReal_univ] at h1
  linarith

end General

/-! ### Quantiles of a law concentrated near a point -/

/-- **Quantiles of a law with little mass off a point.** If `Q({m}ᶜ) < u` and
`Q({m}ᶜ) ≤ 1 - u`, then the `u` quantile of `Q` is `m`. -/
theorem quantile_eq_of_measureReal_compl_lt {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {m u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (h1 : Q.real {m}ᶜ < u) (h2 : Q.real {m}ᶜ ≤ 1 - u) :
    quantile Q u = m := by
  have hc : Q.real {m} + Q.real {m}ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl (measurableSet_singleton m), probReal_univ]
  refine le_antisymm ((quantile_le_iff hu m).2 ?_) (le_of_not_gt fun hlt => ?_)
  · rw [cdf_eq_real]
    have : Q.real {m} ≤ Q.real (Iic m) := measureReal_mono (by simp)
    linarith
  · have h := (quantile_le_iff (μ := Q) hu _).1 le_rfl
    rw [cdf_eq_real] at h
    have : Q.real (Iic (quantile Q u)) ≤ Q.real {m}ᶜ := measureReal_mono fun x hx => by
      simp only [Set.mem_Iic] at hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact (hx.trans_lt hlt).ne
    linarith

/-- **Both intervals collapse.** If `Q({m}ᶜ) < α/2` with `α ∈ (0, 1)`, then the percentile
interval of `Q` and its basic interval around `m` are both `{m}`. -/
theorem percentileInterval_eq_basicInterval_eq_singleton {Q : Measure ℝ}
    [IsProbabilityMeasure Q] {m α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (h : Q.real {m}ᶜ < α / 2) :
    percentileInterval Q α = {m} ∧ basicInterval Q m α = {m} := by
  obtain ⟨hα0, hα1⟩ := hα
  have hlo : quantile Q (α / 2) = m :=
    quantile_eq_of_measureReal_compl_lt ⟨by linarith, by linarith⟩ h (by linarith)
  have hhi : quantile Q (1 - α / 2) = m :=
    quantile_eq_of_measureReal_compl_lt ⟨by linarith, by linarith⟩ (by linarith) (by linarith)
  refine ⟨?_, ?_⟩
  · rw [percentileInterval, hlo, hhi, Set.Icc_self]
  · rw [basicInterval, hlo, hhi, show 2 * m - m = m by ring, Set.Icc_self]

/-! ### Records of the arm -/

variable {𝒳 : Type*} {p : ℕ} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {O : ℕ → Ω → 𝒳 × Bool × ℝ}

/-- The mean of the arm indicator is the probability of the arm. -/
theorem integral_armIndObs_eq_measureReal (ν : Measure (𝒳 × Bool × ℝ))
    (a : Bool) : ∫ z, armIndObs a z ∂ν = ν.real {z | z.2.1 = a} := by
  have hS : MeasurableSet {z : 𝒳 × Bool × ℝ | z.2.1 = a} :=
    measurableSet_eq_fun measurable_snd.fst measurable_const
  rw [← integral_indicator_one hS]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases h : z.2.1 = a <;> simp [armIndObs, h]

/-- The arm indicator is square integrable. -/
theorem memLp_armIndObs {ν' : Measure (𝒳 × Bool × ℝ)} [IsFiniteMeasure ν'] (a : Bool) :
    MemLp (armIndObs a) 2 ν' :=
  memLp_two_of_abs_le (PointTreatment.measurable_armIndObs a) (C := 1) fun z => by
    unfold armIndObs; split_ifs <;> norm_num

/-- **The resample has a record in arm `a`**, with conditional probability tending to one, in
probability, when `P(A = a) > 0`. -/
theorem resampleEventually_exists_arm [IsProbabilityMeasure P] (hO : IsIIDSample O P) (a : Bool)
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a}) :
    ResampleEventually P O fun _ _ y => ∃ i, (y i).2.1 = a := by
  have h := resampleTendstoZero_resampleMean_sub_integral hO
    (PointTreatment.measurable_armIndObs a) (memLp_armIndObs a) _ (half_pos hq)
  rw [integral_armIndObs_eq_measureReal] at h
  refine h.mono fun n ω y hy => ?_
  dsimp only at hy
  by_contra hne
  push Not at hne
  have h0 : resampleMean (armIndObs a) n y = 0 := by
    simp [resampleMean, armIndObs, hne]
  rw [h0, zero_sub, abs_neg, abs_of_pos hq] at hy
  linarith

/-- **The data have a record in arm `a`** with probability tending to one when `P(A = a) > 0`. -/
theorem withProbTendingToOne_exists_arm [IsProbabilityMeasure P] (hO : IsIIDSample O P)
    (a : Bool) (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a}) :
    WithProbTendingToOne P fun n => {ω | ∃ i : Fin n, (O i ω).2.1 = a} := by
  have hf := PointTreatment.measurable_armIndObs (𝒲 := 𝒳) a
  have hint : Integrable (fun ω => armIndObs a (O 0 ω)) P :=
    (memLp_comp_of_map hO hf (memLp_armIndObs a)).integrable one_le_two
  have h := (hO.tendstoInMeasure_smul_sum hf hint).withProbTendingToOne_dist_lt (half_pos hq)
  rw [integral_comp_of_map hO hf, integral_armIndObs_eq_measureReal] at h
  refine h.mono fun n ω hω => ?_
  simp only [Set.mem_ofPred_eq, smul_eq_mul, Real.dist_eq] at hω ⊢
  by_contra hne
  push Not at hne
  have h0 : ∑ i ∈ range n, armIndObs a (O i ω) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp [armIndObs, hne ⟨i, Finset.mem_range.1 hi⟩]
  rw [h0, mul_zero, zero_sub, abs_neg, abs_of_pos hq] at hω
  linarith

/-! ### Exactness under a vanishing variance -/

/-- Under a vanishing variance, almost surely every observation satisfies the affine identity
`1{A = a} (Y - m₀) = γᵀ (φ(X) - t)` for some fixed `γ`. -/
theorem exists_ae_forall_affine_of_variance_zero [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)}) {a : Bool}
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0)))
    (h0 : weightedArmVariance (P.map (O 0)) φ t a = 0) :
    ∃ γ : Fin p → ℝ, MeasurableSet {z : 𝒳 × Bool × ℝ | armIndObs a z *
        (z.2.2 - tiltArmMean (P.map (O 0)) φ t a (tiltMinimizer (P.map (O 0)) φ t)) =
          γ ⬝ᵥ (φ z.1 - t)} ∧
      ∀ᵐ ω ∂P, ∀ k, armIndObs a (O k ω) *
        ((O k ω).2.2 - tiltArmMean (P.map (O 0)) φ t a (tiltMinimizer (P.map (O 0)) φ t)) =
          γ ⬝ᵥ (φ (O k ω).1 - t) := by
  obtain ⟨γ, hγ⟩ := (weightedArmVariance_eq_zero_iff_exists_affine hφ hB hδ hmargin hq hy).1 h0
  have hS := measurableSet_eq_fun ((PointTreatment.measurable_armIndObs (𝒲 := 𝒳) a).mul
    (measurable_snd.snd.sub_const
      (tiltArmMean (P.map (O 0)) φ t a (tiltMinimizer (P.map (O 0)) φ t))))
    (measurable_dotProduct_feature hφ t γ)
  refine ⟨γ, hS, ae_all_iff.2 fun k => ?_⟩
  have hk : ∀ᵐ z ∂(P.map (O k)), armIndObs a z *
      (z.2.2 - tiltArmMean (P.map (O 0)) φ t a (tiltMinimizer (P.map (O 0)) φ t)) =
        γ ⬝ᵥ (φ z.1 - t) := by rw [(hO.ident k).map_eq]; exact hγ
  exact (ae_map_iff (hO.aemeasurable k) hS).1 hk

/-- **The bootstrap statistic is exact under a vanishing variance.** Under the model primitives
of the asymptotic normality theorem and `σ² = 0`, the weighted arm mean of the resample equals
`m₀` with conditional probability tending to one, in probability. -/
theorem resampleEventually_bootstrapArmMean_eq_of_variance_zero [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)}) (a : Bool)
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0)))
    (h0 : weightedArmVariance (P.map (O 0)) φ t a = 0) :
    ResampleEventually P O fun n _ y => bootstrapArmMean φ t a n y =
      tiltArmMean (P.map (O 0)) φ t a (tiltMinimizer (P.map (O 0)) φ t) := by
  obtain ⟨γ, hS, hae⟩ := exists_ae_forall_affine_of_variance_zero hO hφ hB hδ hmargin hq hy h0
  refine ((resampleEventually_bootstrapTilt hO hφ hB hδ hmargin one_pos).and
    ((resampleEventually_exists_arm hO a hq).and
      (resampleEventually_forall_mem_of_ae hS hae))).mono fun n ω y h => ?_
  obtain ⟨⟨_, hfeas, _⟩, harm, haff⟩ := h
  exact bootstrapArmMean_eq_of_affine hfeas harm haff

/-- **The data estimate is exact under a vanishing variance**: under the model primitives and
`σ² = 0`, `m̂ₙ = m₀` with probability tending to one. -/
theorem withProbTendingToOne_sampleBalancedArmMean_eq_of_variance_zero [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)}) (a : Bool)
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0)))
    (h0 : weightedArmVariance (P.map (O 0)) φ t a = 0) :
    WithProbTendingToOne P fun n => {ω | sampleBalancedArmMean φ t O a n ω =
      tiltArmMean (P.map (O 0)) φ t a (tiltMinimizer (P.map (O 0)) φ t)} := by
  obtain ⟨γ, -, hae⟩ := exists_ae_forall_affine_of_variance_zero hO hφ hB hδ hmargin hq hy h0
  refine ((withProbTendingToOne_balancingWeights_fst hO hφ hB hδ hmargin).inter
    ((withProbTendingToOne_exists_arm hO a hq).inter
      (WithProbTendingToOne.of_ae hae))).mono fun n ω h => ?_
  obtain ⟨⟨hn, hbal, _⟩, harm, haff⟩ := h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Set.mem_ofPred_eq, sampleBalancedArmMean_eq_bootstrapArmMean]
  exact bootstrapArmMean_eq_of_affine (y := dataPrefix O n ω)
    ⟨_, hbal, fun i => by unfold balancingWeights; exact entropyWeights_pos _ i⟩ harm
    fun i => haff i

/-- **Both bootstrap intervals are the single point `{m₀}`** with probability tending to one,
under the model primitives and `σ² = 0`, for every `α ∈ (0, 1)`. -/
theorem withProbTendingToOne_bootstrapArmMean_intervals_eq_of_variance_zero
    [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)}) (a : Bool)
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0)))
    (h0 : weightedArmVariance (P.map (O 0)) φ t a = 0) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    WithProbTendingToOne P fun n => {ω |
      percentileInterval (bootstrapLaw (bootstrapArmMean φ t a) O n ω) α =
          {tiltArmMean (P.map (O 0)) φ t a (tiltMinimizer (P.map (O 0)) φ t)} ∧
        basicInterval (bootstrapLaw (bootstrapArmMean φ t a) O n ω)
          (sampleBalancedArmMean φ t O a n ω) α =
          {tiltArmMean (P.map (O 0)) φ t a (tiltMinimizer (P.map (O 0)) φ t)}} := by
  refine (((resampleEventually_bootstrapArmMean_eq_of_variance_zero hO hφ hB hδ hmargin a hq hy
    h0).withProbTendingToOne_lt (half_pos hα.1)).inter
    (withProbTendingToOne_sampleBalancedArmMean_eq_of_variance_zero hO hφ hB hδ hmargin a hq hy
      h0)).mono fun n ω h => ?_
  obtain ⟨h1, h2⟩ := h
  simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
  rw [h2]
  refine percentileInterval_eq_basicInterval_eq_singleton hα ?_
  rw [bootstrapLaw, map_measureReal_apply (measurable_bootstrapArmMean hφ t a n)
    (measurableSet_singleton _).compl]
  exact h1

/-- **The coverage tends to one under a vanishing variance**, not to `1 - α`: under the model
primitives and `σ² = 0`, both bootstrap intervals contain `m₀` with probability tending to
`1`. -/
theorem tendsto_bootstrapArmMean_coverage_of_variance_zero [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)}) (a : Bool)
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0)))
    (h0 : weightedArmVariance (P.map (O 0)) φ t a = 0) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => P.real {ω | tiltArmMean (P.map (O 0)) φ t a
        (tiltMinimizer (P.map (O 0)) φ t) ∈
          percentileInterval (bootstrapLaw (bootstrapArmMean φ t a) O n ω) α}) atTop (𝓝 1) ∧
      Tendsto (fun n => P.real {ω | tiltArmMean (P.map (O 0)) φ t a
        (tiltMinimizer (P.map (O 0)) φ t) ∈
          basicInterval (bootstrapLaw (bootstrapArmMean φ t a) O n ω)
            (sampleBalancedArmMean φ t O a n ω) α}) atTop (𝓝 1) := by
  have h := withProbTendingToOne_bootstrapArmMean_intervals_eq_of_variance_zero hO hφ hB hδ
    hmargin a hq hy h0 hα
  refine ⟨h.tendsto_measureReal_one fun n ω hω => ?_, h.tendsto_measureReal_one fun n ω hω => ?_⟩
  · simp only [Set.mem_ofPred_eq] at hω ⊢; rw [hω.1]; rfl
  · simp only [Set.mem_ofPred_eq] at hω ⊢; rw [hω.2]; rfl

/-- **The intervals shrink faster than `1/√n` under a vanishing variance**: `√n` times the
common length `q*(1 - α/2) - q*(α/2)` of the percentile and basic intervals tends to `0` in
probability. -/
theorem tendstoInMeasure_sqrt_mul_bootstrapArmMean_length_of_variance_zero
    [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)}) (a : Bool)
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0)))
    (h0 : weightedArmVariance (P.map (O 0)) φ t a = 0) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n *
      (quantile (bootstrapLaw (bootstrapArmMean φ t a) O n ω) (1 - α / 2) -
        quantile (bootstrapLaw (bootstrapArmMean φ t a) O n ω) (α / 2))) atTop (fun _ => 0) := by
  have h := withProbTendingToOne_bootstrapArmMean_intervals_eq_of_variance_zero hO hφ hB hδ
    hmargin a hq hy h0 hα
  refine tendstoInMeasure_of_good_events fun ε hε κ hκ =>
    ⟨_, h.eventually_le hκ, Eventually.of_forall fun n ω hω => ?_⟩
  simp only [Set.mem_ofPred_eq] at hω
  obtain ⟨hlo, hhi⟩ := Set.Icc_eq_singleton_iff.1 hω.1
  rw [hlo, hhi, sub_self, mul_zero, dist_self]
  exact hε

/-! ### The one arm model -/

/-- **A resample that cannot be balanced.** In the one arm model, the resample made of `n ≥ 1`
copies of the record `(true, true, 1)` has weighted arm mean `1`, while `m₀ = 1/2`: all its
centered features equal `1/2`, so no weights balance them, and positive weights summing to one
average the constant outcome `1` to `1`. -/
theorem oneArm_bootstrapArmMean_const {n : ℕ} (hn : 0 < n) :
    bootstrapArmMean exampleFeature exampleTarget true n (fun _ => (true, true, 1)) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hs := sum_entropyWeights (Δ := fun _ : Fin n => exampleFeature true - exampleTarget)
    (dualMinimizer fun _ : Fin n => exampleFeature true - exampleTarget)
  simp only [bootstrapArmMean, weightedArmMean, weightedMean, armWeights, ite_true, mul_one]
  unfold balancingWeights
  rw [hs, div_one]

omit [MeasurableSpace Ω] in
/-- **Exactness fails at resamples of positive conditional probability.** In the one arm model,
whenever the data contain the record `(true, true, 1)` among the first `n`, the conditional
probability that the weighted arm mean of the resample differs from `m₀ = 1/2` is positive: the
constant resample of that record has positive probability. -/
theorem oneArm_resampleLaw_bootstrapArmMean_ne_pos {O : ℕ → Ω → Bool × Bool × ℝ} {n k : ℕ}
    {ω : Ω} (hk : k < n) (hrec : O k ω = (true, true, 1)) :
    0 < resampleLaw O n ω
      {y | bootstrapArmMean exampleFeature exampleTarget true n y ≠ 1 / 2} := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨hn.ne'⟩
  have hpt : 0 < resampleIndexLaw n {fun _ => k} := by
    rw [resampleIndexLaw, ← Set.univ_pi_singleton, Measure.pi_pi]
    refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    simp [indexLaw, hk]
  refine hpt.trans_le ((measure_mono ?_).trans
    (Measure.le_map_apply (measurable_resample O n ω).aemeasurable _))
  intro κ hκ
  rw [Set.mem_singleton_iff] at hκ
  subst hκ
  have : resample O n ω (fun _ => k) = fun _ => (true, true, 1) := by
    funext i; simp [resample, hrec]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, this, oneArm_bootstrapArmMean_const hn]
  norm_num

/-- In the one arm model a record equals `(true, true, 1)` with probability `1/2`. -/
theorem oneArmRecordLaw_real_record :
    oneArmRecordLaw.real {((true, true, 1) : Bool × Bool × ℝ)} = 1 / 2 := by
  rw [oneArmRecordLaw, map_measureReal_apply measurable_oneArmRecord (measurableSet_singleton _),
    exampleRecordLaw_real (measurable_oneArmRecord (measurableSet_singleton _))]
  simp [Set.indicator, oneArmRecord, exampleRecord, exampleInd]
  norm_num

/-- **Exactness fails at resamples of positive conditional probability, on half of the data.**
For an i.i.d. sample of the one arm record law and every `n ≥ 1`, with probability at least
`1/2` the conditional probability that the weighted arm mean of the resample differs from
`m₀ = 1/2` is positive. -/
theorem oneArm_prob_resampleLaw_bootstrapArmMean_ne_pos {O : ℕ → Ω → Bool × Bool × ℝ}
    [IsProbabilityMeasure P] (hO : IsIIDSample O P) (hlaw : P.map (O 0) = oneArmRecordLaw)
    {n : ℕ} (hn : 0 < n) :
    1 / 2 ≤ P.real {ω | 0 < resampleLaw O n ω
      {y | bootstrapArmMean exampleFeature exampleTarget true n y ≠ 1 / 2}} := by
  have h : P.real (O 0 ⁻¹' {((true, true, 1) : Bool × Bool × ℝ)}) = 1 / 2 := by
    rw [measureReal_def, ← Measure.map_apply_of_aemeasurable (hO.aemeasurable 0)
      (measurableSet_singleton _), hlaw, ← measureReal_def, oneArmRecordLaw_real_record]
  refine h.symm.le.trans (measureReal_mono fun ω hω => ?_)
  exact oneArm_resampleLaw_bootstrapArmMean_ne_pos hn (Set.mem_singleton_iff.1 hω)

/-- **The one arm instance of the collapse.** For an i.i.d. sample of the one arm record law
(`m₀ = 1/2`, `σ² = 0`), both bootstrap intervals of the weighted arm mean are `{1/2}` with
probability tending to one. -/
theorem oneArm_bootstrap_intervals_eq {O : ℕ → Ω → Bool × Bool × ℝ} [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) (hlaw : P.map (O 0) = oneArmRecordLaw) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    WithProbTendingToOne P fun n => {ω |
      percentileInterval (bootstrapLaw (bootstrapArmMean exampleFeature exampleTarget true) O n ω)
          α = {1 / 2} ∧
        basicInterval (bootstrapLaw (bootstrapArmMean exampleFeature exampleTarget true) O n ω)
          (sampleBalancedArmMean exampleFeature exampleTarget O true n ω) α = {1 / 2}} := by
  have h := withProbTendingToOne_bootstrapArmMean_intervals_eq_of_variance_zero hO
    measurable_exampleFeature example_bound (by norm_num : (0 : ℝ) < 1 / 2)
    (by rw [hlaw]; exact oneArm_margin) true (zeroFeature_prob_arm hlaw)
    (by rw [hlaw]; exact oneArm_memLp_outcome) (by rw [hlaw]; exact oneArm_weightedArmVariance.2)
    hα
  rwa [hlaw, oneArm_weightedArmVariance.1] at h

/-- **The one arm instance of the coverage.** Both intervals cover `1/2` with probability
tending to `1`. -/
theorem oneArm_bootstrap_coverage {O : ℕ → Ω → Bool × Bool × ℝ} [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) (hlaw : P.map (O 0) = oneArmRecordLaw) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => P.real {ω | (1 / 2 : ℝ) ∈ percentileInterval
        (bootstrapLaw (bootstrapArmMean exampleFeature exampleTarget true) O n ω) α}) atTop
        (𝓝 1) ∧
      Tendsto (fun n => P.real {ω | (1 / 2 : ℝ) ∈ basicInterval
        (bootstrapLaw (bootstrapArmMean exampleFeature exampleTarget true) O n ω)
          (sampleBalancedArmMean exampleFeature exampleTarget O true n ω) α}) atTop (𝓝 1) := by
  have h := tendsto_bootstrapArmMean_coverage_of_variance_zero hO
    measurable_exampleFeature example_bound (by norm_num : (0 : ℝ) < 1 / 2)
    (by rw [hlaw]; exact oneArm_margin) true (zeroFeature_prob_arm hlaw)
    (by rw [hlaw]; exact oneArm_memLp_outcome) (by rw [hlaw]; exact oneArm_weightedArmVariance.2)
    hα
  rwa [hlaw, oneArm_weightedArmVariance.1] at h

/-- **The one arm instance of the length**: `√n` times the length of the intervals tends to `0`
in probability. -/
theorem oneArm_bootstrap_length {O : ℕ → Ω → Bool × Bool × ℝ} [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) (hlaw : P.map (O 0) = oneArmRecordLaw) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n *
      (quantile (bootstrapLaw (bootstrapArmMean exampleFeature exampleTarget true) O n ω)
          (1 - α / 2) -
        quantile (bootstrapLaw (bootstrapArmMean exampleFeature exampleTarget true) O n ω)
          (α / 2))) atTop (fun _ => 0) :=
  tendstoInMeasure_sqrt_mul_bootstrapArmMean_length_of_variance_zero hO
    measurable_exampleFeature example_bound (by norm_num : (0 : ℝ) < 1 / 2)
    (by rw [hlaw]; exact oneArm_margin) true (zeroFeature_prob_arm hlaw)
    (by rw [hlaw]; exact oneArm_memLp_outcome) (by rw [hlaw]; exact oneArm_weightedArmVariance.2)
    hα

/-- **The one arm instance is not vacuous**: there is a probability space carrying an i.i.d.
sample of the one arm record law, and on it both bootstrap intervals are `{1/2}` with
probability tending to one. -/
theorem exists_oneArm_bootstrap_intervals_eq {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω, ∃ O : ℕ → Ω → Bool × Bool × ℝ,
      IsProbabilityMeasure P ∧ IsIIDSample O P ∧ P.map (O 0) = oneArmRecordLaw ∧
        WithProbTendingToOne P fun n => {ω |
          percentileInterval
              (bootstrapLaw (bootstrapArmMean exampleFeature exampleTarget true) O n ω) α =
            {1 / 2} ∧
          basicInterval (bootstrapLaw (bootstrapArmMean exampleFeature exampleTarget true) O n ω)
            (sampleBalancedArmMean exampleFeature exampleTarget O true n ω) α = {1 / 2}} := by
  obtain ⟨Ω, mΩ, P, O, hP, -, hO, hlaw⟩ := exists_isIIDSample oneArmRecordLaw
  exact ⟨Ω, mΩ, P, O, hP, hO, (hlaw 0).map_eq,
    oneArm_bootstrap_intervals_eq hO (hlaw 0).map_eq hα⟩

end PopulationAdjustment

end CausalInference
