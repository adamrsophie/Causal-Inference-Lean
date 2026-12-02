/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedBootstrapCoverage
public import CausalInference.PopulationAdjustment.WeightedNormalityWaldTwoSample

/-!
# The paired sample and transport along a coordinate map

The individual records `O i` of the index trial live on `Ω₁` (law `P₁`) and the comparator
records `Bc i` on `Ω₂` (law `P₂`). On the product `Ω₁ × Ω₂` with the product law `P₁ ⊗ P₂`, the
**paired sample** is `O'ᵢ(ω) = (O i ω.1, Bc i ω.2)`. Resampling `O'` draws each index trial
record together with a comparator record, so both samples are resampled at once.

If both samples are i.i.d. and measurable, the paired sample is i.i.d. under the product law
(`isIIDSample_pairedSample`): its finite dimensional laws are products of the products of the
marginal laws.

Statistics of one coordinate are transported along the coordinate map. Let `g : Ω' → Ω` carry
`P'` to `P` and `π` map the records of `O'` to those of `O` with `O i (g ω') = π (O' i ω')`.

* `IsBootstrapLinear.comp_coord`: if `T` is bootstrap linear for `O` with influence function
  `ψ`, then `y ↦ T(π ∘ y)` is bootstrap linear for `O'` with influence function `ψ ∘ π`. The
  bootstrap remainder at `y` is the remainder of `T` at `π ∘ y` and the data `g ω'`; the
  resampling law of `O'` pushed along `π` is the resampling law of `O` at `g ω'`.
* `IsAsymptoticallyLinear.comp_coord`: the same transport for asymptotic linearity.

No measurability of the remainder sets is used: the probabilities of sets along a map are
bounded by `Measure.le_map_apply`.

## Main definitions

* `pairedSample O Bc`: the paired sample `i ↦ (O i ω.1, Bc i ω.2)`.

## Main results

* `map_pairedSample`, `isIIDSample_pairedSample`.
* `TendstoInMeasure.comp_of_map_eq`: convergence in probability along a map carrying `P'` to `P`.
* `IsBootstrapLinear.comp_coord`, `IsAsymptoticallyLinear.comp_coord`.

## References

* B. Efron (1979), *Bootstrap methods: another look at the jackknife*, Annals of Statistics 7.
* P. J. Bickel and D. A. Freedman (1981), *Some asymptotic theory for the bootstrap*, Annals of
  Statistics 9.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

namespace CausalInference

namespace PopulationAdjustment

open Bootstrap

/-! ### The paired sample -/

section Paired

variable {Ω₁ Ω₂ 𝒪 𝒞 : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace 𝒪]
  [MeasurableSpace 𝒞] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}

/-- The **paired sample** on `Ω₁ × Ω₂`: the `i`-th index record `O i ω.1` together with the
`i`-th comparator record `Bc i ω.2`. -/
def pairedSample (O : ℕ → Ω₁ → 𝒪) (Bc : ℕ → Ω₂ → 𝒞) (i : ℕ) (ω : Ω₁ × Ω₂) : 𝒪 × 𝒞 :=
  (O i ω.1, Bc i ω.2)

theorem measurable_pairedSample {O : ℕ → Ω₁ → 𝒪} {Bc : ℕ → Ω₂ → 𝒞}
    (hOm : ∀ i, Measurable (O i)) (hBm : ∀ i, Measurable (Bc i)) (i : ℕ) :
    Measurable (pairedSample O Bc i) :=
  ((hOm i).comp measurable_fst).prodMk ((hBm i).comp measurable_snd)

/-- The law of a paired record is the product of the laws of its two records. -/
theorem map_pairedSample [SFinite P₂] {O : ℕ → Ω₁ → 𝒪} {Bc : ℕ → Ω₂ → 𝒞}
    (hOm : ∀ i, Measurable (O i)) (hBm : ∀ i, Measurable (Bc i)) (i : ℕ) :
    (P₁.prod P₂).map (pairedSample O Bc i) = (P₁.map (O i)).prod (P₂.map (Bc i)) := by
  rw [Measure.map_prod_map _ _ (hOm i) (hBm i)]
  rfl

/-- **The paired sample is i.i.d.**: for measurable i.i.d. samples `O` under `P₁` and `Bc` under
`P₂`, the pairs `(O i ω.1, Bc i ω.2)` are i.i.d. under `P₁ ⊗ P₂`. -/
theorem isIIDSample_pairedSample [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {O : ℕ → Ω₁ → 𝒪} {Bc : ℕ → Ω₂ → 𝒞} (hOm : ∀ i, Measurable (O i))
    (hBm : ∀ i, Measurable (Bc i)) (hO : IsIIDSample O P₁) (hB : IsIIDSample Bc P₂) :
    IsIIDSample (pairedSample O Bc) (P₁.prod P₂) where
  indep := by
    rw [iIndepFun_iff_finset]
    intro s
    refine (iIndepFun_iff_map_fun_eq_pi_map (ι := s)
      fun i => (measurable_pairedSample hOm hBm i).aemeasurable).2 ?_
    have hOs := (iIndepFun_iff_map_fun_eq_pi_map (ι := s) (f := fun i : s => O i)
      fun i => (hOm i).aemeasurable).1 (hO.indep.restrict s)
    have hBs := (iIndepFun_iff_map_fun_eq_pi_map (ι := s) (f := fun i : s => Bc i)
      fun i => (hBm i).aemeasurable).1 (hB.indep.restrict s)
    have hgO : Measurable fun (ω : Ω₁) (i : s) => O i ω := measurable_pi_iff.2 fun i => hOm i
    have hgB : Measurable fun (ω : Ω₂) (i : s) => Bc i ω := measurable_pi_iff.2 fun i => hBm i
    set e := MeasurableEquiv.arrowProdEquivProdArrow 𝒪 𝒞 s with he
    have hfun : (fun (ω : Ω₁ × Ω₂) (i : s) => pairedSample O Bc i ω) =
        e.symm ∘ Prod.map (fun (ω : Ω₁) (i : s) => O i ω) (fun (ω : Ω₂) (i : s) => Bc i ω) := by
      funext ω i
      rfl
    have hmp := (measurePreserving_arrowProdEquivProdArrow 𝒪 𝒞 s
      (fun i : s => P₁.map (O i)) (fun i : s => P₂.map (Bc i))).symm
    rw [hfun, ← Measure.map_map e.symm.measurable (hgO.prodMap hgB),
      ← Measure.map_prod_map _ _ hgO hgB]
    rw [hOs, hBs, hmp.map_eq]
    congr 1
    funext i
    exact (map_pairedSample hOm hBm i).symm
  ident i := ⟨(measurable_pairedSample hOm hBm i).aemeasurable,
    (measurable_pairedSample hOm hBm 0).aemeasurable, by
      rw [map_pairedSample hOm hBm, map_pairedSample hOm hBm, (hO.ident i).map_eq,
        (hB.ident i).map_eq]⟩

end Paired

/-! ### Transport along a coordinate map -/

section Transport

variable {Ω Ω' 𝒪 𝒪' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace 𝒪]
  [MeasurableSpace 𝒪'] {P : Measure Ω} {P' : Measure Ω'}

/-- **Convergence in probability along a map.** If `g` carries `P'` to `P` and `f n → 0` in
`P` probability, then `f n ∘ g → 0` in `P'` probability. -/
theorem _root_.MeasureTheory.TendstoInMeasure.comp_of_map_eq {g : Ω' → Ω} (hg : AEMeasurable g P')
    (hmap : P'.map g = P) {f : ℕ → Ω → ℝ} (h : TendstoInMeasure P f atTop (fun _ => 0)) :
    TendstoInMeasure P' (fun n ω' => f n (g ω')) atTop (fun _ => 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun _ => bot_le) fun n => ?_
  subst hmap
  exact Measure.le_map_apply hg {ω | ε ≤ edist (f n ω) 0}

omit [MeasurableSpace Ω] [MeasurableSpace Ω'] in
/-- The resampling law of `O'` pushed along `π` is the resampling law of `O` at `g ω'`, when
`O i (g ω') = π (O' i ω')`. -/
theorem map_resampleLaw_comp {O : ℕ → Ω → 𝒪} {O' : ℕ → Ω' → 𝒪'} {π : 𝒪' → 𝒪}
    (hπ : Measurable π) {g : Ω' → Ω} (hcomm : ∀ i ω', O i (g ω') = π (O' i ω')) (n : ℕ)
    (ω' : Ω') :
    (resampleLaw O' n ω').map (fun y i => π (y i)) = resampleLaw O n (g ω') := by
  rw [resampleLaw, resampleLaw, Measure.map_map (g := fun y i => π (y i))
    (by fun_prop) (measurable_resample O' n ω')]
  congr 1
  funext κ i
  exact (hcomm (κ i) ω').symm

/-- **Bootstrap linearity along a coordinate map.** Let `g` carry `P'` to `P`, let `π` be
measurable with `O i (g ω') = π (O' i ω')`, and let `T` be bootstrap linear for `O` with
influence function `ψ`. Then `y ↦ T(π ∘ y)` is bootstrap linear for `O'` with influence function
`ψ ∘ π`. -/
theorem IsBootstrapLinear.comp_coord {O : ℕ → Ω → 𝒪} {O' : ℕ → Ω' → 𝒪'} {π : 𝒪' → 𝒪}
    (hπ : Measurable π) {g : Ω' → Ω} (hg : AEMeasurable g P') (hmap : P'.map g = P)
    (hcomm : ∀ i ω', O i (g ω') = π (O' i ω')) {T : (n : ℕ) → (Fin n → 𝒪) → ℝ} {ψ : 𝒪 → ℝ}
    (h : IsBootstrapLinear P O T ψ) :
    IsBootstrapLinear P' O' (fun n y => T n fun i => π (y i)) (fun z => ψ (π z)) := by
  intro ρ hρ
  have hrem : ∀ n ω' (y : Fin n → 𝒪'), bootstrapRemainder (fun n y => T n fun i => π (y i))
      (fun z => ψ (π z)) O' n ω' y =
        bootstrapRemainder T ψ O n (g ω') (fun i => π (y i)) := by
    intro n ω' y
    have hd : (fun i => π (dataPrefix O' n ω' i)) = dataPrefix O n (g ω') := by
      funext i; exact (hcomm i ω').symm
    have hs : sampleMean (fun z => ψ (π z)) O' n ω' = sampleMean ψ O n (g ω') := by
      simp only [sampleMean, hcomm]
    simp only [bootstrapRemainder, hd, hs, resampleMean]
  have hle : ∀ n ω', (resampleLaw O' n ω').real {y | ρ ≤ |bootstrapRemainder
      (fun n y => T n fun i => π (y i)) (fun z => ψ (π z)) O' n ω' y|} ≤
        (resampleLaw O n (g ω')).real {y | ρ ≤ |bootstrapRemainder T ψ O n (g ω') y|} := by
    intro n ω'
    simp only [hrem]
    rw [measureReal_def, measureReal_def, ← map_resampleLaw_comp hπ hcomm]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply
      (by fun_prop : Measurable fun (y : Fin n → 𝒪') i => π (y i)).aemeasurable
      {y | ρ ≤ |bootstrapRemainder T ψ O n (g ω') y|})
  have hcomp := TendstoInMeasure.comp_of_map_eq hg hmap (h ρ hρ)
  refine tendstoInMeasure_zero_of_le_add (fun _ _ => measureReal_nonneg)
    (fun n ω' => (hle n ω').trans (le_of_eq (add_zero _).symm)) hcomp
    (tendstoInMeasure_const 0)

/-- **Asymptotic linearity along a coordinate map.** Let `g` carry `P'` to `P`, let `π` be
measurable with `O i (g ω') = π (O' i ω')`, and let `θ̂` be asymptotically linear at `θ` with
influence function `ψ` for `O` under `P`. Then `θ̂ ∘ g` is asymptotically linear at `θ` with
influence function `ψ ∘ π` for `O'` under `P'`. -/
theorem _root_.CausalInference.IsAsymptoticallyLinear.comp_coord [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {O : ℕ → Ω → 𝒪} {O' : ℕ → Ω' → 𝒪'} {π : 𝒪' → 𝒪}
    (hπ : Measurable π) {g : Ω' → Ω}
    (hg : AEMeasurable g P') (hmap : P'.map g = P) (hcomm : ∀ i ω', O i (g ω') = π (O' i ω'))
    {θhat : ℕ → Ω → ℝ} {θ : ℝ} {ψ : 𝒪 → ℝ} (h : IsAsymptoticallyLinear θhat θ ψ O P) :
    IsAsymptoticallyLinear (fun n ω' => θhat n (g ω')) θ (fun z => ψ (π z)) O' P' := by
  have he : (fun ω' => ψ (π (O' 0 ω'))) = (fun ω => ψ (O 0 ω)) ∘ g := by
    funext ω'; simp [hcomm]
  have hm : AEStronglyMeasurable (fun ω => ψ (O 0 ω)) (P'.map g) := by
    rw [hmap]; exact h.memLp.aestronglyMeasurable
  refine ⟨h.measurable.comp hπ, ?_, ?_, ?_⟩
  · rw [he]
    exact (memLp_map_measure_iff hm hg).1 (by rw [hmap]; exact h.memLp)
  · have hi := integral_map hg hm
    rw [hmap, h.integral_eq_zero] at hi
    simpa [hcomm] using hi.symm
  · have hr := TendstoInMeasure.comp_of_map_eq hg hmap
      (f := fun (n : ℕ) ω ↦ √n * (θhat n ω - θ) - (√n)⁻¹ * ∑ i ∈ range n, ψ (O i ω))
      h.remainder
    simp only [hcomm] at hr
    exact hr

end Transport

end PopulationAdjustment

end CausalInference
