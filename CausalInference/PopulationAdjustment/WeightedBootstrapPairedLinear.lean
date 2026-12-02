/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedBootstrapPaired

/-!
# Bootstrap linearity of the unanchored comparison with a resampled aggregate

The unanchored comparison of a comparator mean `c₀ = E f(B)` with the weighted arm mean `m₀` of
the index trial is estimated by `B̄ₙ - m̂ₙ`, where `B̄ₙ` is the sample mean of `f` over the first
`n` comparator records. Resampling the paired sample `O'ᵢ = (Oᵢ, Bcᵢ)` resamples both: the
bootstrap statistic at a paired resample `y` is
`T_n(y) = n⁻¹ ∑ᵢ f(yᵢ.2) - m*(y₁.1, …, yₙ.1)`.

* The resample mean is bootstrap linear with influence function `f - c` for every constant `c`;
  its bootstrap remainder vanishes (`isBootstrapLinear_resampleMean`).
* Under the model primitives of the asymptotic normality theorem of the weighted arm mean, `T`
  is bootstrap linear on the paired sample with influence function
  `ψ(z) = (f(z.2) - c₀) - IF(z.1)` (`isBootstrapLinear_pairedUnanchoredStat`), and its data
  estimate `B̄ₙ - m̂ₙ` is asymptotically linear at `c₀ - m₀` with the same `ψ`
  (`pairedUnanchored_isAsymptoticallyLinear`).
* The two coordinates are independent, so `E ψ(O'_0)² = σ² + τ²` with `σ² = weightedArmVariance`
  and `τ² = Var f(B)` (`integral_sq_pairedInfluence`).

## Main definitions

* `pairedUnanchoredStat φ t a f`: the statistic `T_n` of a paired sample.
* `pairedInfluence ν φ t a f c`: the influence function `(f(z.2) - c) - IF(z.1)`.

## Main results

* `isBootstrapLinear_resampleMean`.
* `integral_sq_sub_comp_prod`: `∫ ((f(z.2) - c₀) - G(z.1))² d(ν₁ ⊗ ν₂) = ∫ G² dν₁ + Var[f; ν₂]`
  for `∫ G dν₁ = 0`.
* `isBootstrapLinear_pairedUnanchoredStat`, `pairedUnanchored_isAsymptoticallyLinear`,
  `integral_sq_pairedInfluence`.

## References

* B. Efron (1979), *Bootstrap methods: another look at the jackknife*, Annals of Statistics 7.
* P. J. Bickel and D. A. Freedman (1981), *Some asymptotic theory for the bootstrap*, Annals of
  Statistics 9.
* J. E. Signorovitch and coauthors, PharmacoEconomics 28 (2010).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped Topology ENNReal

namespace CausalInference

namespace PopulationAdjustment

open PointTreatment Bootstrap

/-- **The resample mean is bootstrap linear** with influence function `f - c`, for every
constant `c`: its bootstrap remainder is zero. -/
theorem isBootstrapLinear_resampleMean {Ω 𝒪 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒪]
    (P : Measure Ω) (O : ℕ → Ω → 𝒪) (f : 𝒪 → ℝ) (c : ℝ) :
    IsBootstrapLinear P O (resampleMean f) (fun z => f z - c) := by
  intro ρ hρ
  have e : (fun (n : ℕ) (ω : Ω) => (resampleLaw O n ω).real
      {y | ρ ≤ |bootstrapRemainder (resampleMean f) (fun z => f z - c) O n ω y|}) =
        fun _ _ => 0 := by
    funext n ω
    have : {y : Fin n → 𝒪 |
        ρ ≤ |bootstrapRemainder (resampleMean f) (fun z => f z - c) O n ω y|} = ∅ := by
      ext y
      have h0 : bootstrapRemainder (resampleMean f) (fun z => f z - c) O n ω y = 0 := by
        rw [bootstrapRemainder, sampleMean_eq_resampleMean_dataPrefix, resampleMean_sub,
          resampleMean_sub]
        simp only [resampleMean]
        ring
      simp [h0, not_le.2 hρ]
    rw [this, measureReal_empty]
  rw [e]
  exact tendstoInMeasure_const 0

/-- **The second moment of a difference of independent coordinates.** For probability measures
`ν₁`, `ν₂`, `G` square integrable with `∫ G dν₁ = 0` and `f` square integrable with mean `c₀`,
`∫ ((f(z.2) - c₀) - G(z.1))² d(ν₁ ⊗ ν₂) = ∫ G² dν₁ + Var[f; ν₂]`. -/
theorem integral_sq_sub_comp_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν₁ : Measure α} {ν₂ : Measure β} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {G : α → ℝ} (hG : MemLp G 2 ν₁) (hG0 : ∫ x, G x ∂ν₁ = 0) {f : β → ℝ} (hf : MemLp f 2 ν₂) :
    ∫ z, ((f z.2 - ∫ y, f y ∂ν₂) - G z.1) ^ 2 ∂(ν₁.prod ν₂) =
      ∫ x, G x ^ 2 ∂ν₁ + Var[f; ν₂] := by
  set c₀ := ∫ y, f y ∂ν₂ with hc₀
  have hF : MemLp (fun y => f y - c₀) 2 ν₂ := hf.sub (memLp_const c₀)
  have hF0 : ∫ y, (f y - c₀) ∂ν₂ = 0 := by
    rw [integral_sub (hf.integrable one_le_two) (integrable_const _)]
    simp [hc₀]
  have h1 : Integrable (fun z : α × β => (f z.2 - c₀) ^ 2) (ν₁.prod ν₂) :=
    hF.integrable_sq.comp_snd ν₁
  have h2 : Integrable (fun z : α × β => G z.1 * (f z.2 - c₀)) (ν₁.prod ν₂) :=
    (hG.integrable one_le_two).mul_prod (hF.integrable one_le_two)
  have h3 : Integrable (fun z : α × β => G z.1 ^ 2) (ν₁.prod ν₂) :=
    hG.integrable_sq.comp_fst ν₂
  have hexp : (fun z : α × β => ((f z.2 - c₀) - G z.1) ^ 2) =
      fun z => (f z.2 - c₀) ^ 2 - 2 * (G z.1 * (f z.2 - c₀)) + G z.1 ^ 2 := by
    funext z; ring
  have e1 : ∫ z, ((f z.2 - c₀) ^ 2 - 2 * (G z.1 * (f z.2 - c₀)) + G z.1 ^ 2) ∂(ν₁.prod ν₂) =
      ∫ z, ((f z.2 - c₀) ^ 2 - 2 * (G z.1 * (f z.2 - c₀))) ∂(ν₁.prod ν₂) +
        ∫ z, G z.1 ^ 2 ∂(ν₁.prod ν₂) := integral_add (h1.sub (h2.const_mul 2)) h3
  have e2 : ∫ z, ((f z.2 - c₀) ^ 2 - 2 * (G z.1 * (f z.2 - c₀))) ∂(ν₁.prod ν₂) =
      ∫ z, (f z.2 - c₀) ^ 2 ∂(ν₁.prod ν₂) - ∫ z, 2 * (G z.1 * (f z.2 - c₀)) ∂(ν₁.prod ν₂) :=
    integral_sub h1 (h2.const_mul 2)
  rw [hexp, e1, e2, integral_const_mul, integral_prod_mul (f := G) (g := fun y => f y - c₀),
    hG0, zero_mul, mul_zero, sub_zero, integral_fun_snd (fun y => (f y - c₀) ^ 2),
    integral_fun_fst (fun x => G x ^ 2), probReal_univ, probReal_univ, one_smul, one_smul,
    variance_eq_integral hf.aestronglyMeasurable.aemeasurable, add_comm]

variable {𝒳 𝒞 : Type*} {p : ℕ} [MeasurableSpace 𝒳] [MeasurableSpace 𝒞]
  {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
  {O : ℕ → Ω₁ → 𝒳 × Bool × ℝ} {Bc : ℕ → Ω₂ → 𝒞}

/-- **The unanchored statistic of a paired sample** `y`: the mean of `f` over the comparator
records minus the weighted mean of the outcome in arm `a` over the index records,
`T_n(y) = n⁻¹ ∑ᵢ f(yᵢ.2) - m*(y₁.1, …, yₙ.1)`. -/
noncomputable def pairedUnanchoredStat (φ : 𝒳 → Fin p → ℝ) (t : Fin p → ℝ) (a : Bool)
    (f : 𝒞 → ℝ) (n : ℕ) (y : Fin n → (𝒳 × Bool × ℝ) × 𝒞) : ℝ :=
  resampleMean (fun z => f z.2) n y - bootstrapArmMean φ t a n fun i => (y i).1

/-- **The influence function of the unanchored comparison** with a resampled aggregate:
`ψ(z) = (f(z.2) - c) - IF(z.1)`, `IF = weightedArmInfluence`. -/
noncomputable def pairedInfluence (ν : Measure (𝒳 × Bool × ℝ)) (φ : 𝒳 → Fin p → ℝ)
    (t : Fin p → ℝ) (a : Bool) (f : 𝒞 → ℝ) (c : ℝ) (z : (𝒳 × Bool × ℝ) × 𝒞) : ℝ :=
  (f z.2 - c) - weightedArmInfluence ν φ t a z.1

theorem measurable_pairedUnanchoredStat {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ)
    (t : Fin p → ℝ) (a : Bool) {f : 𝒞 → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (pairedUnanchoredStat φ t a f n) :=
  (measurable_resampleMean (hf.comp measurable_snd) n).sub
    ((measurable_bootstrapArmMean hφ t a n).comp
      (measurable_pi_iff.2 fun i => (measurable_pi_apply i).fst))

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒞] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] in
/-- **The data estimate of the paired statistic** is `B̄ₙ - m̂ₙ`. -/
theorem pairedUnanchoredStat_dataPrefix (φ : 𝒳 → Fin p → ℝ) (t : Fin p → ℝ) (a : Bool)
    (f : 𝒞 → ℝ) (n : ℕ) (ω : Ω₁ × Ω₂) :
    pairedUnanchoredStat φ t a f n (dataPrefix (pairedSample O Bc) n ω) =
      sampleMean f Bc n ω.2 - sampleBalancedArmMean φ t O a n ω.1 := by
  rw [pairedUnanchoredStat, ← sampleMean_eq_resampleMean_dataPrefix]
  rfl

/-- **Bootstrap linearity of the unanchored comparison with a resampled aggregate.** Let `O` be
an i.i.d. sample of index records under `P₁` and `Bc` an i.i.d. sample of comparator records
under `P₂`. Under the hypotheses of the asymptotic normality theorem of the weighted arm mean in
arm `a`, the paired statistic `T_n(y) = n⁻¹ ∑ᵢ f(yᵢ.2) - m*(y₁.1, …, yₙ.1)` is bootstrap linear
on the paired sample with influence function `ψ(z) = (f(z.2) - c) - IF(z.1)`, for every
constant `c`. -/
theorem isBootstrapLinear_pairedUnanchoredStat (hO : IsIIDSample O P₁) {φ : 𝒳 → Fin p → ℝ}
    (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ} (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ)
    (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 → δ ≤ (P₁.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)})
    (a : Bool) (hq : 0 < (P₁.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P₁.map (O 0))) (f : 𝒞 → ℝ) (c : ℝ) :
    IsBootstrapLinear (P₁.prod P₂) (pairedSample O Bc) (pairedUnanchoredStat φ t a f)
      (pairedInfluence (P₁.map (O 0)) φ t a f c) := by
  have harm := (isBootstrapLinear_bootstrapArmMean hO hφ hB hδ hmargin a hq hy).comp_coord
    (P' := P₁.prod P₂) (O' := pairedSample O Bc) measurable_fst measurable_fst.aemeasurable
    (by rw [Measure.map_fst_prod, measure_univ, one_smul])
    (fun _ _ => rfl)
  exact (isBootstrapLinear_resampleMean (P₁.prod P₂) (pairedSample O Bc)
    (fun z => f z.2) c).sub harm

/-- **Asymptotic linearity of the unanchored comparison with an estimated aggregate.** Under the
hypotheses of the asymptotic normality theorem of the weighted arm mean in arm `a` and
`E f(B)² < ∞` for the comparator records, the estimate `B̄ₙ - m̂ₙ` on the paired sample is
asymptotically linear at `c₀ - m₀`, `c₀ = E f(B)`, with influence function
`ψ(z) = (f(z.2) - c₀) - IF(z.1)`. -/
theorem pairedUnanchored_isAsymptoticallyLinear (hO : IsIIDSample O P₁) {φ : 𝒳 → Fin p → ℝ}
    (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ} (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ)
    (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 → δ ≤ (P₁.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)})
    (a : Bool) (hq : 0 < (P₁.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P₁.map (O 0))) (hBm : Measurable (Bc 0))
    {f : 𝒞 → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 (P₂.map (Bc 0))) :
    IsAsymptoticallyLinear
      (fun n ω => pairedUnanchoredStat φ t a f n (dataPrefix (pairedSample O Bc) n ω))
      (∫ y, f y ∂(P₂.map (Bc 0)) -
        tiltArmMean (P₁.map (O 0)) φ t a (tiltMinimizer (P₁.map (O 0)) φ t))
      (pairedInfluence (P₁.map (O 0)) φ t a f (∫ y, f y ∂(P₂.map (Bc 0))))
      (pairedSample O Bc) (P₁.prod P₂) := by
  have harm := (sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin a hq
    hy).comp_coord (P' := P₁.prod P₂) (O' := pairedSample O Bc) measurable_fst
    measurable_fst.aemeasurable (by rw [Measure.map_fst_prod, measure_univ, one_smul])
    (fun _ _ => rfl)
  have hf2' : MemLp (fun ω => f (Bc 0 ω)) 2 P₂ :=
    (memLp_map_measure_iff hf.aestronglyMeasurable hBm.aemeasurable).1 hf2
  have hmean : P₂[fun ω => f (Bc 0 ω)] = ∫ y, f y ∂(P₂.map (Bc 0)) :=
    (integral_map hBm.aemeasurable hf.aestronglyMeasurable).symm
  have hcomp := (sampleMean_isAsymptoticallyLinear hf hf2').comp_coord
    (P' := P₁.prod P₂) (O' := pairedSample O Bc) measurable_snd measurable_snd.aemeasurable
    (by rw [Measure.map_snd_prod, measure_univ, one_smul])
    (fun _ _ => rfl)
  rw [hmean] at hcomp
  have h := hcomp.sub harm
  have e : (fun n ω => pairedUnanchoredStat φ t a f n (dataPrefix (pairedSample O Bc) n ω)) =
      fun n ω => sampleMean f Bc n ω.2 - sampleBalancedArmMean φ t O a n ω.1 := by
    funext n ω
    exact pairedUnanchoredStat_dataPrefix φ t a f n ω
  rw [e]
  exact h

/-- **The variance of the unanchored comparison with a resampled aggregate.** Under the
hypotheses of the asymptotic normality theorem of the weighted arm mean in arm `a` and
`E f(B)² < ∞`, the influence function `ψ` on the paired sample has
`E ψ(O'_0)² = σ² + τ²`, with `σ² = weightedArmVariance` and `τ² = Var f(B)`. -/
theorem integral_sq_pairedInfluence (hOm : ∀ i, Measurable (O i)) (hO : IsIIDSample O P₁)
    {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ} (hB : ∀ x, ‖φ x - t‖ ≤ B)
    {δ : ℝ} (hδ : 0 < δ)
    (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 → δ ≤ (P₁.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)})
    (a : Bool) (hq : 0 < (P₁.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P₁.map (O 0)))
    (hBm : ∀ i, Measurable (Bc i)) {f : 𝒞 → ℝ} (hf : Measurable f)
    (hf2 : MemLp f 2 (P₂.map (Bc 0))) :
    (P₁.prod P₂)[fun ω => pairedInfluence (P₁.map (O 0)) φ t a f (∫ y, f y ∂(P₂.map (Bc 0)))
        (pairedSample O Bc 0 ω) ^ 2] =
      weightedArmVariance (P₁.map (O 0)) φ t a + Var[f; P₂.map (Bc 0)] := by
  have hAL := sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin a hq hy
  have : IsProbabilityMeasure (P₁.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hOm 0).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P₂.map (Bc 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hBm 0).aemeasurable).2 inferInstance
  have hG : MemLp (weightedArmInfluence (P₁.map (O 0)) φ t a) 2 (P₁.map (O 0)) :=
    (memLp_map_measure_iff hAL.measurable.aestronglyMeasurable (hOm 0).aemeasurable).2
      hAL.memLp
  have hG0 : ∫ x, weightedArmInfluence (P₁.map (O 0)) φ t a x ∂(P₁.map (O 0)) = 0 := by
    rw [integral_map (hOm 0).aemeasurable hAL.measurable.aestronglyMeasurable]
    exact hAL.integral_eq_zero
  have hψm : Measurable fun z => pairedInfluence (P₁.map (O 0)) φ t a f
      (∫ y, f y ∂(P₂.map (Bc 0))) z ^ 2 :=
    (((hf.comp measurable_snd).sub_const _).sub (hAL.measurable.comp measurable_fst)).pow_const 2
  rw [← integral_map (measurable_pairedSample hOm hBm 0).aemeasurable hψm.aestronglyMeasurable,
    map_pairedSample hOm hBm]
  exact integral_sq_sub_comp_prod hG hG0 hf2

end PopulationAdjustment

end CausalInference
