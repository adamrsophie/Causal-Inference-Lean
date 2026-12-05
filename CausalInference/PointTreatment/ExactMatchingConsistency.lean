/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.ExactMatching
public import CausalInference.PointTreatment.TreatedIdentification

/-!
# Almost sure consistency of exact matching

For finitely many covariate cells, the strong law controls the arm counts and outcome sums
in every cell. Cells of zero treated probability are absent from the treated sample almost
surely. The other cells eventually have matching controls.

## Main results

* `subclassAtt_and_exactMatchAtt_tendsto_regression`: both estimators converge almost surely
  to the arm-specific regression contrast under treated support coverage.
* `exactMatchAtt_tendsto_att`: identification of the common limit as the ATT.

## References

* P. Ding (2024), *A First Course in Causal Inference*, Chapman and Hall/CRC.
-/

@[expose] public section

namespace CausalInference.PointTreatment

open MeasureTheory ProbabilityTheory MissingData Filter Finset
open scoped Topology

variable {Ω Ξ 𝒲 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace 𝒲]
  [MeasurableSingletonClass 𝒲] [DecidableEq 𝒲]
  {μ : Measure Ω} {P : Measure Ξ} {A : Ω → Bool} {W : Ω → 𝒲} {F : Ω → ℝ}
  {m : Bool → 𝒲 → ℝ} {O : ℕ → Ξ → 𝒲 × Bool × ℝ}

private def obsCell (a : Bool) (x : 𝒲) : Set (𝒲 × Bool × ℝ) :=
  {z | z.2.1 = a ∧ z.1 = x}

omit [DecidableEq 𝒲] in
private theorem measurableSet_obsCell (a : Bool) (x : 𝒲) :
    MeasurableSet (obsCell a x) :=
  (measurable_snd.fst (measurableSet_singleton a)).inter
    (measurable_fst (measurableSet_singleton x))

private def armCell (A : Ω → Bool) (W : Ω → 𝒲) (a : Bool) (x : 𝒲) : Set Ω :=
  {ω | A ω = a ∧ W ω = x}

omit [DecidableEq 𝒲] in
private theorem measurableSet_armCell (hA : Measurable A) (hW : Measurable W) (a : Bool)
    (x : 𝒲) : MeasurableSet (armCell A W a x) :=
  (hA (measurableSet_singleton a)).inter (hW (measurableSet_singleton x))

omit [DecidableEq 𝒲] [MeasurableSingletonClass 𝒲] in
private theorem matching_slln {D : Ω → 𝒲 × Bool × ℝ} (hD : Measurable D)
    (hO : IsIIDSample O P) (hl : HasLaw (O 0) (μ.map D) P)
    {f : 𝒲 × Bool × ℝ → ℝ} (hf : Measurable f) (hi : Integrable (fun ω => f (D ω)) μ) :
    ∀ᵐ ξ ∂P, Tendsto (fun n => sampleMean f O n ξ) atTop (𝓝 (∫ ω, f (D ω) ∂μ)) := by
  have hint := (integrable_map_measure hf.aestronglyMeasurable hD.aemeasurable).2 hi
  have hs := strong_law_ae_real (fun i ξ => f (O i ξ)) (hl.integrable_comp hint)
    (hO.pairwise_indepFun hf) (hO.comp hf).ident
  rw [show (fun ξ => f (O 0 ξ)) = f ∘ O 0 from rfl,
    hl.integral_comp hf.aestronglyMeasurable,
    integral_map hD.aemeasurable hf.aestronglyMeasurable] at hs
  simpa [sampleMean, div_eq_inv_mul, mul_comm] using hs

private theorem sampleMean_cell [IsFiniteMeasure μ] (hA : Measurable A)
    (hW : Measurable W) (hF : Measurable F) (hO : IsIIDSample O P)
    (hl : HasLaw (O 0) (μ.map fun ω => (W ω, A ω, F ω)) P)
    (a : Bool) (x : 𝒲) {f : ℝ → ℝ} (hf : Measurable f) (hi : Integrable (fun ω => f (F ω)) μ) :
    ∀ᵐ ξ ∂P, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ *
        ∑ i ∈ matchCell (range n) (fun i => O i ξ) a x, f (O i ξ).2.2)
      atTop (𝓝 (∫ ω in armCell A W a x, f (F ω) ∂μ)) := by
  let g := (obsCell a x).indicator (fun z => f z.2.2)
  have hg : Measurable g := (hf.comp measurable_snd.snd).indicator (measurableSet_obsCell a x)
  have he : (fun ω => g (W ω, A ω, F ω)) = (armCell A W a x).indicator (fun ω => f (F ω)) := by
    ext ω
    simp only [g, Set.indicator_apply, obsCell, armCell, Set.mem_ofPred_eq]
  have hh := matching_slln (hW.prodMk (hA.prodMk hF)) hO hl hg
    (he ▸ hi.indicator (measurableSet_armCell hA hW a x))
  simp only [he, integral_indicator (measurableSet_armCell hA hW a x)] at hh
  filter_upwards [hh] with ξ hξ
  convert hξ using 2
  simp [sampleMean, g, obsCell, matchCell, matchArm, filter_filter, sum_filter, Set.indicator_apply,
    and_comm]

omit [MeasurableSingletonClass 𝒲] [DecidableEq 𝒲] in
private theorem sampleMean_treated [IsFiniteMeasure μ] (hA : Measurable A)
    (hW : Measurable W) (hF : Measurable F) (hO : IsIIDSample O P)
    (hl : HasLaw (O 0) (μ.map fun ω => (W ω, A ω, F ω)) P) :
    ∀ᵐ ξ ∂P, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * ((matchArm (range n) (fun i => O i ξ) true).card : ℝ))
      atTop (𝓝 (μ.real (A ⁻¹' {true}))) := by
  let g := (armIndObs true : 𝒲 × Bool × ℝ → ℝ)
  have he : (fun ω => g (W ω, A ω, F ω)) = (A ⁻¹' {true}).indicator 1 := by
    ext ω
    by_cases h : A ω = true <;> simp [g, armIndObs, h]
  have hh := matching_slln (hW.prodMk (hA.prodMk hF)) hO hl (measurable_armIndObs true)
    (he ▸ (integrable_const 1).indicator (hA (measurableSet_singleton true)))
  change ∀ᵐ ξ ∂P, Tendsto (fun n => sampleMean g O n ξ) atTop
    (𝓝 (∫ ω, g (W ω, A ω, F ω) ∂μ)) at hh
  rw [integral_congr_ae (Filter.Eventually.of_forall (congrFun he)),
    integral_indicator_one (hA (measurableSet_singleton true))] at hh
  filter_upwards [hh] with ξ hξ
  convert hξ using 2
  rw [card_eq_sum_ones, Nat.cast_sum]
  simp [sampleMean, g, armIndObs, matchArm]

omit [DecidableEq 𝒲] in
private theorem integral_armCell_eq_regression [IsFiniteMeasure μ] (hA : Measurable A)
    (hW : Measurable W) (hi : Integrable F μ) (hr : IsOutcomeRegression μ A W F m)
    (a : Bool) (x : 𝒲) :
    (∫ ω in armCell A W a x, F ω ∂μ) = μ.real (armCell A W a x) * m a x := by
  have hs : MeasurableSet[MeasurableSpace.comap (fun ω => (W ω, A ω)) inferInstance]
      (armCell A W a x) :=
    ⟨{(x, a)}, measurableSet_singleton _, by ext ω; simp [armCell, and_comm]⟩
  have hs' := measurableSet_armCell hA hW a x
  rw [← setIntegral_condExp (hW.prodMk hA).comap_le hi hs,
    setIntegral_congr_ae hs' (hr.2.mono fun _ h _ => h),
    setIntegral_congr_fun hs' (fun ω (hω : A ω = a ∧ W ω = x) => by rw [hω.1, hω.2]),
    setIntegral_const, smul_eq_mul]

omit [DecidableEq 𝒲] in
private theorem armCell_measureReal [IsFiniteMeasure μ] (hA : Measurable A)
    (hW : Measurable W) {e : 𝒲 → ℝ} (hps : IsPropensityScore μ A W e) (a : Bool) (x : 𝒲) :
    μ.real (armCell A W a x) = armProb e a x * μ.real (W ⁻¹' {x}) := by
  have hs : MeasurableSet[MeasurableSpace.comap W inferInstance] (W ⁻¹' {x}) :=
    ⟨{x}, measurableSet_singleton _, rfl⟩
  have hs' := hW (measurableSet_singleton x)
  have h := setIntegral_condExp hW.comap_le (integrable_respInd (μ := μ) (measurable_arm hA a)) hs
  rw [setIntegral_congr_ae hs' ((hps.condExp_arm hW hA a).mono fun _ h _ => h),
    setIntegral_congr_fun hs' (fun ω (hω : W ω = x) => by rw [hω]), setIntegral_const,
    smul_eq_mul, mul_comm] at h
  have he : (W ⁻¹' {x}).indicator (respInd (arm A a)) = (armCell A W a x).indicator 1 := by
    ext ω
    by_cases hb : W ω = x <;> by_cases ha : A ω = a <;>
      simp [respInd_arm_apply, armCell, ha, hb]
  rwa [← integral_indicator hs', he, integral_indicator_one (measurableSet_armCell hA hW a x),
    eq_comm] at h

omit [DecidableEq 𝒲] in
private theorem integral_arm_eq_sum_cells [Fintype 𝒲] [IsFiniteMeasure μ]
    (hA : Measurable A) (hW : Measurable W) (a : Bool) {f : Ω → ℝ} (hi : Integrable f μ) :
    (∫ ω in A ⁻¹' {a}, f ω ∂μ) = ∑ x, ∫ ω in armCell A W a x, f ω ∂μ := by
  classical
  simp_rw [← integral_indicator (measurableSet_armCell hA hW _ _)]
  rw [← integral_finsetSum _ (fun x _ => hi.indicator (measurableSet_armCell hA hW a x)),
    ← integral_indicator (hA (measurableSet_singleton a))]
  congr 1
  ext ω
  by_cases h : A ω = a
  · simp [armCell, Set.indicator_apply, h, eq_comm]
  · simp [armCell, h]

/-- With a finite covariate space and controls in every population cell containing treated
units, both estimators converge almost surely to the observed treated mean minus the control
regression averaged over the treated covariate law. -/
theorem subclassAtt_and_exactMatchAtt_tendsto_regression [Fintype 𝒲] [IsFiniteMeasure μ]
    (hA : Measurable A) (hW : Measurable W) (hF : Measurable F) (hi : Integrable F μ)
    (hr : IsOutcomeRegression μ A W F m) (ht : μ (A ⁻¹' {true}) ≠ 0)
    (hc : ∀ x, μ {ω | A ω = true ∧ W ω = x} ≠ 0 → μ {ω | A ω = false ∧ W ω = x} ≠ 0)
    (hO : IsIIDSample O P) (hl : HasLaw (O 0) (μ.map fun ω => (W ω, A ω, F ω)) P) :
    ∀ᵐ ξ ∂P,
      Tendsto (fun n => subclassAtt (range n) (fun i => O i ξ)) atTop
        (𝓝 (condMeanArm μ A true F - condMeanArm μ A true (fun ω => m false (W ω)))) ∧
      Tendsto (fun n => exactMatchAtt (range n) (fun i => O i ξ)) atTop
        (𝓝 (condMeanArm μ A true F - condMeanArm μ A true (fun ω => m false (W ω)))) := by
  let D := fun ω => (W ω, A ω, F ω)
  have hD : Measurable D := hW.prodMk (hA.prodMk hF)
  let p := fun a x => μ.real (armCell A W a x)
  let q := μ.real (A ⁻¹' {true})
  have hq : 0 < q := lt_of_le_of_ne measureReal_nonneg
    ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 ht).symm
  have hpc : ∀ x, 0 < p true x → 0 < p false x := by
    intro x hx
    exact lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff (measure_ne_top _ _)).2
      (hc x ((measureReal_ne_zero_iff (measure_ne_top _ _)).1 hx.ne'))).symm
  have hcnt : ∀ᵐ ξ ∂P, ∀ a x, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * ((matchCell (range n) (fun i => O i ξ) a x).card : ℝ))
      atTop (𝓝 (p a x)) := by
    simp only [ae_all_iff]
    intro a x
    simpa only [sum_const, nsmul_eq_mul, mul_one,
      setIntegral_const, smul_eq_mul] using sampleMean_cell hA hW hF hO hl a x
        (f := fun _ => 1) measurable_const (integrable_const 1)
  have hsum : ∀ᵐ ξ ∂P, ∀ a x, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ matchCell (range n) (fun i => O i ξ) a x, (O i ξ).2.2)
      atTop (𝓝 (p a x * m a x)) := by
    simp only [ae_all_iff]
    intro a x
    simpa only [id_eq, integral_armCell_eq_regression hA hW hi hr] using
      sampleMean_cell hA hW hF hO hl a x measurable_id hi
  have hnull : ∀ᵐ ξ ∂P, ∀ i x, p true x = 0 → O i ξ ∉ obsCell true x := by
    simp only [ae_all_iff]
    intro i x
    by_cases hx : p true x = 0
    · have hl' : HasLaw (O i) (μ.map D) P :=
        ⟨hO.aemeasurable i, (hO.ident i).map_eq.trans hl.map_eq⟩
      have he := hl'.measure_eq (measurableSet_obsCell true x)
      change P {ξ | O i ξ ∈ obsCell true x} = (μ.map D) (obsCell true x) at he
      rw [Measure.map_apply hD (measurableSet_obsCell true x)] at he
      have hz : μ (armCell A W true x) = 0 := by
        by_contra! h
        exact ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 h) hx
      change P {ξ | O i ξ ∈ obsCell true x} = μ (armCell A W true x) at he
      simpa [hx, ae_iff] using he.trans hz
    · simp [hx]
  have hpop : (∑ x, p true x / q * (m true x - m false x)) =
      condMeanArm μ A true F - condMeanArm μ A true (fun ω => m false (W ω)) := by
    have h1 := integral_arm_eq_sum_cells hA hW true hi
    simp only [integral_armCell_eq_regression hA hW hi hr,
      setIntegral_eq_measureReal_mul_condMeanArm] at h1
    have hb : Integrable (fun ω => m false (W ω)) μ :=
      (Integrable.of_finite (μ := μ.map W) (f := m false)).comp_measurable hW
    have h2 := integral_arm_eq_sum_cells hA hW true hb
    have h3 (x : 𝒲) : (∫ ω in armCell A W true x, m false (W ω) ∂μ) =
        p true x * m false x := by
      rw [setIntegral_congr_fun (measurableSet_armCell hA hW true x)
        (fun ω (hω : A ω = true ∧ W ω = x) => by rw [hω.2]), setIntegral_const, smul_eq_mul]
    simp only [h3, setIntegral_eq_measureReal_mul_condMeanArm] at h2
    calc
      _ = ((∑ x, p true x * m true x) - ∑ x, p true x * m false x) / q := by
        rw [← sum_sub_distrib, sum_div]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [← h1, ← h2]
        change (_ * _ - _ * _) / μ.real (A ⁻¹' {true}) = _
        rw [← mul_sub, mul_comm, mul_div_cancel_right₀ _ hq.ne']
  filter_upwards [hcnt, hsum, hnull, sampleMean_treated hA hW hF hO hl] with ξ hcnt hsum hnull htend
  let s := fun n => range n
  let z := fun i => O i ξ
  have hn : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ ≠ 0 :=
    (eventually_gt_atTop 0).mono fun _ hn => inv_ne_zero (by exact_mod_cast hn.ne')
  have hzero (x : 𝒲) (hx : p true x = 0) (n : ℕ) : matchCell (s n) z true x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hnull i x hx ⟨(mem_filter.mp (mem_filter.mp hi).1).2, (mem_filter.mp hi).2⟩
  have hmean (a : Bool) (x : 𝒲) (hx : 0 < p a x) :
      Tendsto (fun n => matchCellMean (s n) z a x) atTop (𝓝 (m a x)) := by
    have hh := (hsum a x).div (hcnt a x) hx.ne'
    rw [mul_div_cancel_left₀ _ hx.ne'] at hh
    refine hh.congr' (hn.mono fun n hn' => ?_)
    exact mul_div_mul_left _ _ hn'
  have hratio (x : 𝒲) :
      Tendsto (fun n => ((matchCell (s n) z true x).card : ℝ) / (matchArm (s n) z true).card)
        atTop (𝓝 (p true x / q)) :=
    ((hcnt true x).div htend hq.ne').congr' (hn.mono fun _ hn' => mul_div_mul_left _ _ hn')
  have hterm (x : 𝒲) : Tendsto (fun n =>
      ((matchCell (s n) z true x).card : ℝ) / (matchArm (s n) z true).card *
        (matchCellMean (s n) z true x - matchCellMean (s n) z false x))
      atTop (𝓝 (p true x / q * (m true x - m false x))) := by
    by_cases hx : 0 < p true x
    · exact (hratio x).mul ((hmean true x hx).sub (hmean false x (hpc x hx)))
    · have hz : p true x = 0 := le_antisymm (le_of_not_gt hx) measureReal_nonneg
      simp [hzero x hz, hz]
  have hsub := tendsto_finsetSum univ (fun x _ => hterm x)
  rw [hpop] at hsub
  have hcovered : ∀ᶠ n in atTop, ∀ x, (matchCell (s n) z true x).Nonempty →
      (matchCell (s n) z false x).Nonempty := by
    rw [eventually_all]
    intro x
    by_cases hx : 0 < p true x
    · refine ((hcnt false x).eventually (eventually_gt_nhds (hpc x hx))).mono fun n hn _ => ?_
      apply card_pos.mp
      change 0 < (n : ℝ)⁻¹ * ((matchCell (s n) z false x).card : ℝ) at hn
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hn
    · have hz : p true x = 0 := le_antisymm (le_of_not_gt hx) measureReal_nonneg
      simp [hzero x hz]
  refine ⟨hsub, hsub.congr' ?_⟩
  filter_upwards [htend.eventually (eventually_gt_nhds hq), hcovered] with n hn hcov
  have hnt : (matchArm (s n) z true).Nonempty := by
    apply card_pos.mp
    change 0 < (n : ℝ)⁻¹ * ((matchArm (s n) z true).card : ℝ) at hn
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hn
  exact (exactMatchAtt_eq_subclassAtt (s n) z hnt fun i hi =>
    hcov (z i).1 ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩).symm

/-- Under control mean ignorability and one-sided overlap, exact matching and
subclassification converge almost surely to the ATT. -/
theorem exactMatchAtt_tendsto_att [Fintype 𝒲] [IsFiniteMeasure μ]
    {Y : Bool → Ω → ℝ} {e : 𝒲 → ℝ} (hA : Measurable A) (hW : Measurable W)
    (hY : ∀ a, Measurable (Y a)) (hYi : ∀ a, Integrable (Y a) μ)
    (hr : IsOutcomeRegression μ A W (obsOutcome A Y) m) (hps : IsPropensityScore μ A W e)
    (hmi : MeanIgnorable μ A W Y false)
    (hs : ∀ᵐ ω ∂μ, 0 < e (W ω) → 0 < 1 - e (W ω)) (ht : μ (A ⁻¹' {true}) ≠ 0)
    (hO : IsIIDSample O P)
    (hl : HasLaw (O 0) (μ.map fun ω => (W ω, A ω, obsOutcome A Y ω)) P) :
    ∀ᵐ ξ ∂P, Tendsto (fun n => subclassAtt (range n) (fun i => O i ξ)) atTop (𝓝 (att μ A Y)) ∧
      Tendsto (fun n => exactMatchAtt (range n) (fun i => O i ξ)) atTop (𝓝 (att μ A Y)) := by
  rw [att_eq_sub_regression hW hA hYi hr hps hmi hs ht]
  refine subclassAtt_and_exactMatchAtt_tendsto_regression hA hW (measurable_obsOutcome hA hY)
    (integrable_obsOutcome hA hYi) hr ht (fun x hx => ?_) hO hl
  have hp : 0 < μ.real (armCell A W true x) := lt_of_le_of_ne measureReal_nonneg
    ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 hx).symm
  rw [armCell_measureReal hA hW hps] at hp
  have hpos : 0 < e x := pos_of_mul_pos_left hp measureReal_nonneg
  have hmass : 0 < μ.real (W ⁻¹' {x}) := pos_of_mul_pos_right hp hpos.le
  have ha : ∀ᵐ ω ∂μ.restrict (W ⁻¹' {x}), 0 < 1 - e x := by
    rw [ae_restrict_iff' (hW (measurableSet_singleton x))]
    filter_upwards [hs] with ω h (hω : W ω = x)
    rw [← hω]
    exact h (hω ▸ hpos)
  have hne : NeZero (μ.restrict (W ⁻¹' {x})) :=
    ⟨fun h => ((measureReal_ne_zero_iff (measure_ne_top _ _)).1 hmass.ne')
      (Measure.restrict_eq_zero.mp h)⟩
  obtain ⟨_, hb⟩ := ha.exists
  apply (measureReal_ne_zero_iff (measure_ne_top _ _)).1
  change μ.real (armCell A W false x) ≠ 0
  rw [armCell_measureReal hA hW hps]
  exact (mul_pos hb hmass).ne'

end CausalInference.PointTreatment
