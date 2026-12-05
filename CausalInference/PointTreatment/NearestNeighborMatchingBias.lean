/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.NearestNeighborMatching
public import CausalInference.PointTreatment.NearestNeighborMatchingRates
public import CausalInference.PointTreatment.ExactMatchingConsistency

/-!
# Conditional bias of nearest neighbor matching

## Main definitions and results

* `nearestArmSampleLaw`: the product of the arm specific sampling laws.
* `nearestArmSampleLaw_eq_cond`: the same law from independent population draws conditioned
  on their treatment labels.
* `exists_measurable_nearestControl`: measurable selection of a distance minimizing control.
* `condExp_nearestArmSampleAttError`: the conditional mean error equals the control regression
  discrepancy under control mean ignorability.
* `integral_abs_condExp_nearestArmSampleAttError_le`: the mean absolute conditional bias
  is bounded by the interval discrepancy rate times the Lipschitz constant.

## References

* A. Abadie and G. W. Imbens (2006), *Large Sample Properties of Matching Estimators for
  Average Treatment Effects*, Econometrica 74, 235 to 267.
-/

@[expose] public section

namespace CausalInference.PointTreatment

open MeasureTheory ProbabilityTheory Set Finset
open scoped unitInterval NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {A : Ω → Bool} {W : Ω → I} {Y : Bool → Ω → ℝ} {n M : ℕ}

/-- The arm label of an index in the disjoint union of the sample arms. -/
def nearestArmLabel (i : Fin n ⊕ Fin M) : Bool :=
  i.elim (fun _ => true) (fun _ => false)

/-- Independent draws from the treated and control population laws with fixed arm counts. -/
noncomputable def nearestArmSampleLaw (μ : Measure Ω) (A : Ω → Bool) (n M : ℕ) :
    Measure ((Fin n ⊕ Fin M) → Ω) :=
  Measure.pi fun i => μ[| A ⁻¹' {nearestArmLabel i}]

/-- Conditioning independent population draws on a fixed assignment yields the product of
the corresponding arm specific laws. -/
theorem nearestArmSampleLaw_eq_cond [IsProbabilityMeasure μ] (hA : Measurable A)
    (ha : ∀ a : Bool, μ (A ⁻¹' {a}) ≠ 0) :
    nearestArmSampleLaw μ A n M =
      (Measure.pi (fun _ : Fin n ⊕ Fin M => μ))[|
        {z | (∀ i : Fin n, A (z (.inl i)) = true) ∧
          (∀ j : Fin M, A (z (.inr j)) = false)}] := by
  classical
  let s : (Fin n ⊕ Fin M) → Set Ω := fun i => A ⁻¹' {nearestArmLabel i}
  have he : {z | (∀ i : Fin n, A (z (.inl i)) = true) ∧
          (∀ j : Fin M, A (z (.inr j)) = false)} = Set.univ.pi s := by
    ext z
    simp [s, nearestArmLabel, Sum.forall]
  rw [he, nearestArmSampleLaw]
  let (i : Fin n ⊕ Fin M) : IsProbabilityMeasure μ[|s i] :=
    cond_isProbabilityMeasure (ha (nearestArmLabel i))
  refine Measure.pi_eq (μ := fun i => μ[|s i]) fun t ht => ?_
  rw [cond_apply (MeasurableSet.univ_pi fun i => hA (measurableSet_singleton (nearestArmLabel i))),
    ← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi,
    ENNReal.prod_inv_distrib (fun _ _ j _ _ => Or.inr (measure_ne_top μ (s j))),
    ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => (cond_apply (hA (measurableSet_singleton _)) μ _).symm

private theorem integrable_nearest_cond [IsFiniteMeasure μ] {s : Set Ω} {f : Ω → ℝ}
    (hs : μ s ≠ 0) (hf : Integrable f μ) : Integrable f μ[|s] :=
  hf.restrict.smul_measure (by simp [hs])

private theorem nearestArm_setIntegral_residual [IsProbabilityMeasure μ]
    (hA : Measurable A) (hW : Measurable W) (hYi : ∀ a, Integrable (Y a) μ)
    {m : Bool → I → ℝ} {e : I → ℝ} (hreg : IsOutcomeRegression μ A W (obsOutcome A Y) m)
    (hps : IsPropensityScore μ A W e) (hmi : MeanIgnorable μ A W Y false)
    (hpos : ∀ᵐ ω ∂μ, A ω = true → 0 < armProb e false (W ω))
    (a : Bool) (t : Set I) (ht : MeasurableSet t) :
    (∫ ω in W ⁻¹' t, (Y false ω - m false (W ω)) ∂μ[| A ⁻¹' {a}]) = 0 := by
  let s := W ⁻¹' t ∩ A ⁻¹' {a}
  have hs : MeasurableSet[MeasurableSpace.comap (fun ω => (W ω, A ω)) inferInstance] s :=
    ⟨t ×ˢ {a}, ht.prod (measurableSet_singleton a), rfl⟩
  have hs' : MeasurableSet s := (hW ht).inter (hA (measurableSet_singleton a))
  have hYa := hYi false
  have hYo := integrable_obsOutcome hA hYi
  have he : ∀ᵐ ω ∂μ.restrict s,
      μ[Y false | MeasurableSpace.comap (fun ω => (W ω, A ω)) inferInstance] ω =
        m false (W ω) := by
    rw [ae_restrict_iff' hs']
    cases a
    · filter_upwards [hreg.respInd_arm_mul_ae_eq hA hYo false hYa] with ω hω hωs
      have ha : A ω = false := hωs.2
      simpa [respInd_arm_apply, ha] using hω.symm
    · filter_upwards [hmi, hpos, hreg.ae_eq_condExp_of_pos hW hA hYo false hYa hps hmi]
        with ω hi hp hr hωs
      have ha : A ω = true := hωs.2
      exact hi.trans (hr (hp ha)).symm
  have hi : IntegrableOn (fun ω => m false (W ω)) s μ :=
    integrable_condExp.restrict.congr he
  change (∫ ω, (Y false ω - m false (W ω))
    ∂((μ (A ⁻¹' {a}))⁻¹ • μ.restrict (A ⁻¹' {a})).restrict (W ⁻¹' t)) = 0
  rw [Measure.restrict_smul, Measure.restrict_restrict (hW ht), integral_smul_measure]
  change _ • (∫ ω in s, (Y false ω - m false (W ω)) ∂μ) = 0
  rw [integral_sub hYa.restrict hi, ← integral_congr_ae he,
    setIntegral_condExp (hW.prodMk hA).comap_le hYa hs, sub_self, smul_zero]

private theorem condExp_nearest_pi_eval_eq_zero {ι : Type*} [Fintype ι]
    (q : ι → Measure Ω) [∀ i, IsProbabilityMeasure (q i)] (hW : Measurable W)
    {f : Ω → ℝ} (i : ι) (hf : Integrable f (q i))
    (hz : ∀ t : Set I, MeasurableSet t → (∫ ω in W ⁻¹' t, f ω ∂q i) = 0) :
    (Measure.pi q)[(fun z => f (z i)) |
      MeasurableSpace.comap (fun z : ι → Ω => fun j => W (z j)) inferInstance] =ᵐ[Measure.pi q]
      0 := by
  classical
  let P := Measure.pi q
  let X := fun z : ι → Ω => fun j => W (z j)
  have hX : Measurable X := Measurable.of_eval fun j => hW.comp (measurable_pi_apply j)
  let F := fun z : ι → Ω => f (z i)
  have hF : Integrable F P := (measurePreserving_eval q i).integrable_comp_of_integrable hf
  have hbox (t : ι → Set I) :
      (∀ j, MeasurableSet (t j)) → (∫ z in X ⁻¹' (Set.univ.pi t), F z ∂P) = 0 := by
    intro ht
    have he : X ⁻¹' (Set.univ.pi t) = Set.univ.pi (fun j => W ⁻¹' t j) := by
      ext z
      simp [X]
    rw [he, show P = Measure.pi q from rfl, Measure.restrict_pi_pi]
    let u := fun j => (q j).restrict (W ⁻¹' t j)
    change (∫ z, f (Function.eval i z) ∂Measure.pi u) = 0
    rw [← integral_map (measurable_pi_apply i).aemeasurable, Measure.pi_map_eval,
      integral_smul_measure]
    · change _ • (∫ ω in W ⁻¹' t i, f ω ∂q i) = 0
      rw [hz _ (ht i), smul_zero]
    · rw [Measure.pi_map_eval]
      exact hf.restrict.aestronglyMeasurable.mono_ac Measure.smul_absolutelyContinuous
  have hall : ∀ t : Set (ι → I), MeasurableSet t →
      (∫ z in X ⁻¹' t, F z ∂P) = 0 := by
    intro t ht
    induction t, ht using MeasurableSpace.induction_on_inter
      (generateFrom_pi (α := fun _ : ι => I)).symm isPiSystem_pi with
    | empty => simp
    | basic t ht =>
      obtain ⟨r, hr, rfl⟩ := ht
      exact hbox r (fun i => hr i (Set.mem_univ i))
    | compl t ht ih =>
      rw [Set.preimage_compl, setIntegral_compl (hX ht) hF, ih, sub_zero]
      simpa using hbox (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
    | iUnion t hd ht ih =>
      rw [Set.preimage_iUnion, integral_iUnion (fun j => hX (ht j))
        (hd.mono fun j k h => h.preimage X) hF.integrableOn]
      simp [ih]
  apply (ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hF
    (fun s _ _ => (integrable_zero _ _ _).integrableOn) ?_
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  rintro s ⟨t, ht, rfl⟩ _
  simp [hall t ht]

/-- A nearest control can be chosen measurably by taking the least index at the minimum distance. -/
theorem exists_measurable_nearestControl {M : ℕ} (hM : 0 < M) :
    ∃ j : I × (Fin M → I) → Fin M, Measurable j ∧
      ∀ p : I × (Fin M → I), dist p.1 (p.2 (j p)) = nearestSampleDistance hM p.1 p.2 := by
  classical
  let p (z : I × (Fin M → I)) (k : ℕ) : Prop :=
    ∃ i : Fin M, i.val = k ∧ dist z.1 (z.2 i) = nearestSampleDistance hM z.1 z.2
  have hp (z) : ∃ k, p z k := by
    obtain ⟨i, hi⟩ := exists_nearestSampleDistance_eq hM z.1 z.2
    exact ⟨i.val, i, rfl, hi.symm⟩
  have hp' (k) : MeasurableSet {z | p z k} := by
    have he : {z | p z k} =
        ⋃ i : Fin M, {z | i.val = k ∧ dist z.1 (z.2 i) = nearestSampleDistance hM z.1 z.2} := by
      ext z
      simp [p]
    rw [he]
    refine MeasurableSet.iUnion fun i => ?_
    by_cases hi : i.val = k
    · have hd : Measurable (fun z : I × (Fin M → I) => dist z.1 (z.2 i)) :=
        measurable_fst.dist ((measurable_pi_apply i).comp measurable_snd)
      simpa only [hi, true_and] using
        measurableSet_eq_fun hd (continuous_nearestSampleDistance (X := I) hM).measurable
    · simp [hi]
  have hb (z) : Nat.find (hp z) < M := by
    obtain ⟨i, hi, _⟩ := Nat.find_spec (hp z)
    exact hi ▸ i.isLt
  let j := fun z => (⟨Nat.find (hp z), hb z⟩ : Fin M)
  have hj : Measurable j := by
    refine measurable_to_countable' fun i => ?_
    have he : j ⁻¹' {i} = (fun z => Nat.find (hp z)) ⁻¹' {i.val} := by
      ext z
      simp [j, Fin.ext_iff]
    rw [he]
    exact measurable_find hp hp' (measurableSet_singleton _)
  refine ⟨j, hj, fun z => ?_⟩
  obtain ⟨i, hi, hdi⟩ := Nat.find_spec (hp z)
  have e : j z = i := Fin.ext hi.symm
  simpa only [e] using hdi

/-- The covariates and observed outcomes in a sample with fixed labels. -/
def nearestArmObservations (W : Ω → I) (Y : Bool → Ω → ℝ) (z : (Fin n ⊕ Fin M) → Ω)
    (i : Fin n ⊕ Fin M) : I × Bool × ℝ :=
  (W (z i), nearestArmLabel i, Y (nearestArmLabel i) (z i))

/-- The matched control for each treated index at the recorded covariates. -/
def nearestArmPartner (j : I × (Fin M → I) → Fin M) (w : (Fin n ⊕ Fin M) → I) :
    (Fin n ⊕ Fin M) → (Fin n ⊕ Fin M) :=
  Sum.elim (fun i => .inr (j (w (.inl i), fun l => w (.inr l)))) Sum.inr

/-- The contrast of the observed matching estimator and the average individual effect
among the sampled treated units. -/
noncomputable def nearestArmSampleAttError (W : Ω → I) (Y : Bool → Ω → ℝ)
    (j : I × (Fin M → I) → Fin M) (z : (Fin n ⊕ Fin M) → Ω) : ℝ :=
  let O := nearestArmObservations W Y z
  nearestMatchAtt univ O (nearestArmPartner j (W ∘ z)) -
    nearestTreatedMean univ O (fun i => indivEffect Y (z i))

omit [MeasurableSpace Ω] in
private theorem nearestTreatedMean_sum_inl (z : (Fin n ⊕ Fin M) → Ω)
    (f : (Fin n ⊕ Fin M) → ℝ) :
    nearestTreatedMean univ (nearestArmObservations W Y z) f =
      (∑ i : Fin n, f (.inl i)) / n := by
  classical
  have hs : matchArm univ (nearestArmObservations W Y z) true =
      (univ : Finset (Fin n)).map Function.Embedding.inl := by
    ext i
    simp only [matchArm, Finset.mem_filter]
    cases i <;> simp [nearestArmObservations, nearestArmLabel]
  rw [nearestTreatedMean, hs, sum_map, card_map, card_univ, Fintype.card_fin]
  rfl

omit [MeasurableSpace Ω] in
private theorem nearestArmSampleAttError_eq
    (j : I × (Fin M → I) → Fin M) (z : (Fin n ⊕ Fin M) → Ω) :
    nearestArmSampleAttError W Y j z =
      (∑ i : Fin n, (Y false (z (.inl i)) -
        Y false (z (.inr (j (W (z (.inl i)), fun l => W (z (.inr l)))))))) / n := by
  simp only [nearestArmSampleAttError, nearestMatchAtt]
  rw [nearestTreatedMean_sum_inl, nearestTreatedMean_sum_inl, ← sub_div, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by
    simp only [nearestArmObservations, nearestArmPartner, nearestArmLabel, indivEffect,
      Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
    ring

private theorem condExp_nearest_sum {Ξ ι : Type*} [mΞ : MeasurableSpace Ξ] [Fintype ι]
    {P : Measure Ξ} (G : MeasurableSpace Ξ) {f g : ι → Ξ → ℝ}
    (hi : ∀ i, Integrable (f i) P) (he : ∀ i, P[f i | G] =ᵐ[P] g i) :
    P[(fun ω => ∑ i, f i ω) | G] =ᵐ[P] fun ω => ∑ i, g i ω := by
  have hsum : (fun ω => ∑ i, f i ω) = ∑ i, f i := by ext ω; simp
  rw [hsum]
  refine (condExp_finsetSum (fun i _ => hi i) G).trans ?_
  filter_upwards [ae_all_iff.mpr he] with ω hω
  simp [hω]

private theorem condExp_nearest_select {Ξ ι : Type*} [mΞ : MeasurableSpace Ξ] [Finite ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ξ}
    {G : MeasurableSpace Ξ} (hG : G ≤ mΞ) {j : Ξ → ι}
    (hj : Measurable[G] j) {f g : ι → Ξ → ℝ} (hi : ∀ i, Integrable (f i) P)
    (he : ∀ i, P[f i | G] =ᵐ[P] g i) :
    Integrable (fun ω => f (j ω) ω) P ∧
      P[(fun ω => f (j ω) ω) | G] =ᵐ[P] fun ω => g (j ω) ω := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let s := fun i => j ⁻¹' {i}
  have hsm (i) : MeasurableSet[G] (s i) := hj (measurableSet_singleton i)
  have hint (i) := (hi i).indicator (hG _ (hsm i))
  have hsum (u : ι → Ξ → ℝ) :
      (fun ω => ∑ i, (s i).indicator (u i) ω) = fun ω => u (j ω) ω := by
    ext ω
    rw [Finset.sum_eq_single (j ω)]
    · simp [s]
    · intro i _ hi'
      simp [s, Ne.symm hi']
    · simp
  rw [← hsum f]
  refine ⟨integrable_finsetSum _ (fun i _ => hint i), ?_⟩
  rw [← hsum g]
  refine @condExp_nearest_sum Ξ ι mΞ _ P G (fun i => (s i).indicator (f i))
    (fun i => (s i).indicator (g i)) hint
    (fun i => (condExp_indicator (hi i) (hsm i)).trans ?_)
  filter_upwards [he i] with ω hω
  simp [Set.indicator_apply, hω]

/-- Under control mean ignorability and coverage of the treated covariates, the conditional
mean matching error is the control regression discrepancy. The selection can use all the
covariates, including the covariates of the unit whose outcome it selects. -/
theorem condExp_nearestArmSampleAttError [IsProbabilityMeasure μ]
    (hA : Measurable A) (hW : Measurable W) (hYi : ∀ a, Integrable (Y a) μ)
    (ha : ∀ a : Bool, μ (A ⁻¹' {a}) ≠ 0)
    {m : Bool → I → ℝ} {e : I → ℝ} (hreg : IsOutcomeRegression μ A W (obsOutcome A Y) m)
    (hps : IsPropensityScore μ A W e) (hmi : MeanIgnorable μ A W Y false)
    (hpos : ∀ᵐ ω ∂μ, A ω = true → 0 < armProb e false (W ω))
    {L : ℝ≥0} (hm : LipschitzWith L (m false))
    {j : I × (Fin M → I) → Fin M} (hj : Measurable j) :
    let P := nearestArmSampleLaw μ A n M
    P[nearestArmSampleAttError W Y j |
      MeasurableSpace.comap (fun z : (Fin n ⊕ Fin M) → Ω => W ∘ z) inferInstance] =ᵐ[P]
      fun z => nearestMatchBias univ (nearestArmObservations W Y z)
        (nearestArmPartner j (W ∘ z)) (m false) := by
  let q : (Fin n ⊕ Fin M) → Measure Ω := fun i => μ[|A ⁻¹' {nearestArmLabel i}]
  let (i : Fin n ⊕ Fin M) : IsProbabilityMeasure (q i) :=
    cond_isProbabilityMeasure (ha (nearestArmLabel i))
  let P := Measure.pi q
  let X := fun z : (Fin n ⊕ Fin M) → Ω => W ∘ z
  have hX : Measurable X := Measurable.of_eval fun i => hW.comp (measurable_pi_apply i)
  let G := MeasurableSpace.comap X inferInstance
  let U := fun (i : Fin n ⊕ Fin M) (z : (Fin n ⊕ Fin M) → Ω) => Y false (z i)
  let C := fun (i : Fin n ⊕ Fin M) (z : (Fin n ⊕ Fin M) → Ω) => m false (W (z i))
  have hYm (i : Fin n ⊕ Fin M) : Integrable (Y false) (q i) :=
    integrable_nearest_cond (ha _) (hYi false)
  have hmo : Integrable (m false ∘ W) μ :=
    (hm.continuous.integrable_of_hasCompactSupport (μ := μ.map W)
      (HasCompactSupport.of_compactSpace _)).comp_measurable hW
  have hCm (i : Fin n ⊕ Fin M) : Integrable (m false ∘ W) (q i) :=
    integrable_nearest_cond (ha _) hmo
  have hUi (i) : Integrable (U i) P :=
    (measurePreserving_eval q i).integrable_comp_of_integrable (hYm i)
  have hCi (i) : Integrable (C i) P :=
    (measurePreserving_eval q i).integrable_comp_of_integrable (hCm i)
  have hcond (i) : P[U i | G] =ᵐ[P] C i := by
    have hz := condExp_nearest_pi_eval_eq_zero q hW i ((hYm i).sub (hCm i))
      (nearestArm_setIntegral_residual hA hW hYi hreg hps hmi hpos (nearestArmLabel i))
    have hc : StronglyMeasurable[G] (C i) :=
      ((hreg.1 false).comp ((measurable_pi_apply i).comp (comap_measurable X))).stronglyMeasurable
    have hlin := condExp_sub (hUi i) (hCi i) G
    rw [condExp_of_stronglyMeasurable hX.comap_le hc (hCi i)] at hlin
    filter_upwards [hz, hlin] with z hz hl
    change P[U i - C i | G] z = 0 at hz
    exact sub_eq_zero.mp (hl.symm.trans hz)
  let J := fun (i : Fin n) (z : (Fin n ⊕ Fin M) → Ω) =>
    j (W (z (.inl i)), fun l => W (z (.inr l)))
  have hJ (i) : Measurable[G] (J i) := by
    refine (hj.comp ((measurable_pi_apply (.inl i)).prodMk
      (Measurable.of_eval fun l => measurable_pi_apply (.inr l)))).comp (comap_measurable X)
  have hsel (i) := condExp_nearest_select (mΞ := MeasurableSpace.pi) (P := P)
    hX.comap_le (hJ i)
    (fun l : Fin M => hUi (.inr l)) (fun l : Fin M => hcond (.inr l))
  let f := fun i z => U (.inl i) z - U (.inr (J i z)) z
  let g := fun i z => C (.inl i) z - C (.inr (J i z)) z
  have he (i) : P[f i | G] =ᵐ[P] g i :=
    (condExp_sub (hUi (.inl i)) (hsel i).1 G).trans
      ((hcond (.inl i)).sub (hsel i).2)
  have hsum := condExp_nearest_sum (mΞ := MeasurableSpace.pi) (P := P) G (f := f) (g := g)
    (fun i => (hUi (.inl i)).sub (hsel i).1) he
  have hf : nearestArmSampleAttError W Y j =
      (n : ℝ)⁻¹ • (fun z => ∑ i : Fin n, f i z) := by
    ext z
    rw [nearestArmSampleAttError_eq, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  change P[nearestArmSampleAttError W Y j | G] =ᵐ[P] _
  rw [hf]
  refine (condExp_smul _ _ _).trans ?_
  filter_upwards [hsum] with z hz
  rw [Pi.smul_apply, hz, smul_eq_mul, ← div_eq_inv_mul, nearestMatchBias,
    nearestTreatedMean_sum_inl]
  rfl

private theorem integral_nearest_control_product_le {q : Measure Ω} [IsProbabilityMeasure q]
    (hW : Measurable W) (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hmass : HasIntervalMassLowerBound (q.map W) c) (x : I) :
    (∫ v : Fin M → Ω, nearestSampleDistance hM x (fun l => W (v l))
      ∂Measure.pi (fun _ : Fin M => q)) ≤ 1 / (c * (M + 1)) := by
  let ν := q.map W
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  have hind : iIndepFun (fun l (v : Fin M → Ω) => W (v l)) (Measure.pi fun _ => q) :=
    iIndepFun_pi (X := fun _ => W) (fun _ => hW.aemeasurable)
  have hlaw (l : Fin M) : HasLaw (fun v : Fin M → Ω => W (v l)) ν (Measure.pi fun _ => q) :=
    (⟨hW.aemeasurable, rfl⟩ : HasLaw W ν q).comp
      (measurePreserving_eval (fun _ : Fin M => q) l).hasLaw
  exact integral_nearestSampleDistance_interval_le hM hind hlaw hc hmass x

private theorem norm_nearestSampleDistance_interval_le (hM : 0 < M) (x : I)
    (v : Fin M → I) : ‖nearestSampleDistance hM x v‖ ≤ 1 := by
  obtain ⟨l, hl⟩ := exists_nearestSampleDistance_eq hM x v
  rw [hl, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  change |(x : ℝ) - v l| ≤ 1
  exact abs_le.mpr ⟨by linarith [x.2.1, (v l).2.2],
    by linarith [x.2.2, (v l).2.1]⟩

private theorem integral_nearest_arm_discrepancy [IsProbabilityMeasure μ]
    (hW : Measurable W) (ha : ∀ a : Bool, μ (A ⁻¹' {a}) ≠ 0)
    (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hmass : HasIntervalMassLowerBound (μ[|A ⁻¹' {false}].map W) c) (i : Fin n) :
    let P := nearestArmSampleLaw μ A n M
    let D := fun z : (Fin n ⊕ Fin M) → Ω =>
      nearestSampleDistance hM (W (z (.inl i))) (fun l => W (z (.inr l)))
    Integrable D P ∧ (∫ z, D z ∂P) ≤ 1 / (c * (M + 1)) := by
  let armLaw := fun a : Bool => μ[|A ⁻¹' {a}]
  let (a : Bool) : IsProbabilityMeasure (armLaw a) := cond_isProbabilityMeasure (ha a)
  let q := fun i : Fin n ⊕ Fin M => armLaw (nearestArmLabel i)
  let (i : Fin n ⊕ Fin M) : IsProbabilityMeasure (q i) := inferInstanceAs
    (IsProbabilityMeasure (armLaw (nearestArmLabel i)))
  let T := Measure.pi (fun _ : Fin n => armLaw true)
  let C := Measure.pi (fun _ : Fin M => armLaw false)
  let D := fun z : (Fin n ⊕ Fin M) → Ω =>
    nearestSampleDistance hM (W (z (.inl i))) (fun l => W (z (.inr l)))
  let E := fun p : (Fin n → Ω) × (Fin M → Ω) =>
    nearestSampleDistance hM (W (p.1 i)) (fun l => W (p.2 l))
  have hE : Measurable E := (continuous_nearestSampleDistance (X := I) hM).measurable.comp
    ((hW.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
      (Measurable.of_eval fun l => hW.comp ((measurable_pi_apply l).comp measurable_snd)))
  have hi : Integrable E (T.prod C) := by
    refine (integrable_const (1 : ℝ)).mono' hE.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p =>
      norm_nearestSampleDistance_interval_le hM (W (p.1 i)) (fun l => W (p.2 l))
  have hD : Measurable D := hE.comp (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : Fin n ⊕ Fin M => Ω)).measurable
  have hsplit := measurePreserving_sumPiEquivProdPi_symm q
  change MeasurePreserving _ (T.prod C) (nearestArmSampleLaw μ A n M) at hsplit
  refine ⟨(hsplit.integrable_comp hD.aestronglyMeasurable).1 hi, ?_⟩
  change (∫ z, D z ∂nearestArmSampleLaw μ A n M) ≤ _
  rw [← hsplit.integral_comp' D]
  change (∫ p, E p ∂T.prod C) ≤ _
  rw [integral_prod E hi]
  calc
    _ ≤ ∫ _ : Fin n → Ω, (1 / (c * (M + 1)) : ℝ) ∂T := by
      apply integral_mono hi.integral_prod_left (integrable_const _)
      intro u
      exact integral_nearest_control_product_le hW hM hc hmass (W (u i))
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

/-- With positive treated and control counts, the mean absolute conditional ATT bias on the
unit interval is at most `L / (c * (M + 1))`. Conditioning is on all sample covariates under
the sampling law for the given treatment labels. -/
theorem integral_abs_condExp_nearestArmSampleAttError_le [IsProbabilityMeasure μ]
    (hA : Measurable A) (hW : Measurable W) (hYi : ∀ a, Integrable (Y a) μ)
    (ha : ∀ a : Bool, μ (A ⁻¹' {a}) ≠ 0)
    {m : Bool → I → ℝ} {e : I → ℝ} (hreg : IsOutcomeRegression μ A W (obsOutcome A Y) m)
    (hps : IsPropensityScore μ A W e) (hmi : MeanIgnorable μ A W Y false)
    (hpos : ∀ᵐ ω ∂μ, A ω = true → 0 < armProb e false (W ω))
    (hn : 0 < n) (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hmass : HasIntervalMassLowerBound (μ[|A ⁻¹' {false}].map W) c)
    {L : ℝ≥0} (hm : LipschitzWith L (m false))
    {j : I × (Fin M → I) → Fin M} (hj : Measurable j)
    (hnear : ∀ p : I × (Fin M → I), dist p.1 (p.2 (j p)) =
      nearestSampleDistance hM p.1 p.2) :
    let P := nearestArmSampleLaw μ A n M
    let G := MeasurableSpace.comap (fun z : (Fin n ⊕ Fin M) → Ω => W ∘ z) inferInstance
    (∫ z, |P[nearestArmSampleAttError W Y j | G] z| ∂P) ≤ (L : ℝ) / (c * (M + 1)) := by
  let P := nearestArmSampleLaw μ A n M
  let D := fun (i : Fin n) (z : (Fin n ⊕ Fin M) → Ω) =>
    nearestSampleDistance hM (W (z (.inl i))) (fun l => W (z (.inr l)))
  let B := fun z : (Fin n ⊕ Fin M) → Ω =>
    nearestMatchBias univ (nearestArmObservations W Y z) (nearestArmPartner j (W ∘ z))
      (m false)
  have hB := condExp_nearestArmSampleAttError (n := n) hA hW hYi ha hreg hps hmi hpos hm hj
  dsimp only
  rw [integral_congr_ae (hB.mono fun z h => congrArg abs h)]
  change (∫ z, |B z| ∂P) ≤ _
  have hD (i : Fin n) := integral_nearest_arm_discrepancy hW ha hM hc hmass i
  have hDi (i : Fin n) : Integrable (D i) P := (hD i).1
  have hbound (z) : |B z| ≤ ((L : ℝ) / n) * ∑ i : Fin n, D i z := by
    have ht : (matchArm univ (nearestArmObservations W Y z) true).Nonempty :=
      ⟨.inl ⟨0, hn⟩, by
        simp only [matchArm, Finset.mem_filter]
        simp [nearestArmObservations, nearestArmLabel]⟩
    have h := abs_nearestMatchBias_le univ (nearestArmObservations W Y z)
      (nearestArmPartner j (W ∘ z)) ht hm
    rw [nearestTreatedMean_sum_inl, ← mul_div_assoc, mul_div_right_comm] at h
    have hmatch (i : Fin n) :
        dist (W (z (.inl i))) (W (z (.inr (j (W (z (.inl i)), fun l => W (z (.inr l))))))) =
          D i z := hnear (W (z (.inl i)), fun l => W (z (.inr l)))
    simpa only [B, nearestArmPartner, nearestArmObservations, Sum.elim_inl,
      Function.comp_apply, hmatch] using h
  have hnorm : 0 ≤ (L : ℝ) / n := by positivity
  calc
    _ ≤ ∫ z, ((L : ℝ) / n) * ∑ i : Fin n, D i z ∂P :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        ((integrable_finsetSum _ fun i _ => hDi i).const_mul _)
        (Filter.Eventually.of_forall hbound)
    _ = ((L : ℝ) / n) * ∑ i : Fin n, ∫ z, D i z ∂P := by
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hDi i]
    _ ≤ ((L : ℝ) / n) * (∑ _ : Fin n, 1 / (c * (M + 1))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hD i).2) hnorm
    _ = _ := by
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        div_mul_cancel₀ _ hn', mul_one_div]

end CausalInference.PointTreatment
