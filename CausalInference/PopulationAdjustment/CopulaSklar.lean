/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.Copula
public import CausalInference.BiasAnalysis.IndirectComparisonCopula

/-!
# Sklar's theorem for continuous margins and its converse

Let `μ` be a probability measure on `ℝ × ℝ` with joint distribution function `H` and marginal
distribution functions `F` and `G`. The **copula law** of `μ` is the law of `(F(X), G(Y))` for
`(X, Y) ∼ μ`. Whatever the margins, `H(x, y)` is the joint distribution function of the copula
law at `(F(x), G(y))`: a flat stretch of a distribution function carries no mass, so
`F(X) ≤ F(x) ↔ X ≤ x` almost surely (`ae_cdf_le_iff`). When `F` and `G` are continuous, the copula
law has uniform margins (the probability integral transform), so `H(x, y) = C(F(x), G(y))` with a
copula `C`; any two such functions agree on `range F × range G`, and two copulas with this
property agree on `[0, 1]²` (Sklar 1959; Nelsen 2006). On `(0, 1)²` the copula is
`C(u, v) = H(F⁻¹(u), G⁻¹(v))` with the quantile functions.

Conversely, for every copula law `ν` and all probability measures `μ₁`, `μ₂` on `ℝ`, the image of
`ν` under `(u, v) ↦ (F₁⁻¹(u), F₂⁻¹(v))` has margins `μ₁`, `μ₂` and joint distribution function
`C(F₁(x), F₂(y))`, atoms allowed. In terms of random variables: if `(U, V)` has the copula law
then `(F₁⁻¹(U), F₂⁻¹(V))` has joint distribution function `C(F₁, F₂)` (Nelsen 2006).

## Main definitions

* `copulaLaw μ`: the law of `(F(X), G(Y))` for `(X, Y) ∼ μ`.
* `quantilePairLaw ν μ₁ μ₂`: the law of `(F₁⁻¹(U), F₂⁻¹(V))` for `(U, V) ∼ ν`.

## Main results

* `measure_flat`, `ae_cdf_le_iff`: a flat stretch of a distribution function is null.
* `jointCdf_eq_jointCdf_copulaLaw`: `H(x, y) = H_C(F(x), G(y))` for every law `μ`.
* `isCopulaLaw_copulaLaw`: for continuous margins the copula law has uniform margins.
* `sklar_continuous`: existence of the copula, its uniqueness on `[0, 1]²` among copulas, and the
  inversion formula on `(0, 1)²`, for continuous margins.
* `eqOn_range_of_factor`: uniqueness on `range F × range G`, for any margins.
* `jointCdf_quantilePairLaw`, `map_fst_quantilePairLaw`, `map_snd_quantilePairLaw`,
  `IsCopula.exists_law`: the converse of Sklar's theorem, for any margins.
* `measureReal_quantile_pair`: the random variable form of the converse.

## References

* A. Sklar (1959), *Fonctions de répartition à n dimensions et leurs marges*, Publications de
  l'Institut de Statistique de l'Université de Paris 8, 229-231.
* R. B. Nelsen (2006), *An Introduction to Copulas*, second edition, Springer.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Set Filter Topology BiasAnalysis.Distributions
  BiasAnalysis.IndirectComparisonBias
open scoped ENNReal

/-! ### Flat stretches of a distribution function -/

section Flat

variable (m : Measure ℝ) [IsProbabilityMeasure m]

/-- The mass of `(-∞, t)` is the left limit of the distribution function at `t`. -/
lemma measure_Iio_eq_leftLim (t : ℝ) :
    m (Iio t) = ENNReal.ofReal (Function.leftLim (cdf m) t) := by
  have h := (cdf m).measure_Iio (tendsto_cdf_atBot m) t
  rwa [measure_cdf, sub_zero] at h

/-- **A flat stretch of a distribution function carries no mass**: the set of `t > x` with
`F(t) ≤ F(x)` is `m`-null. The lower set `{F ≤ F(x)}` is `(-∞, c]` or `(-∞, c)` for its supremum
`c` (or `F(x) = 1`), so its mass is at most `F(x)`, the mass of `(-∞, x]`. -/
theorem measure_flat (x : ℝ) : m {t | x < t ∧ cdf m t ≤ cdf m x} = 0 := by
  set A := {t | cdf m t ≤ cdf m x} with hAdef
  have hA : m A ≤ ENNReal.ofReal (cdf m x) := by
    by_cases h1 : cdf m x = 1
    · rw [h1, ENNReal.ofReal_one]
      exact prob_le_one
    have hlt : cdf m x < 1 := lt_of_le_of_ne (cdf_le_one m x) h1
    obtain ⟨b, hb⟩ : ∃ b, cdf m x < cdf m b :=
      ((tendsto_cdf_atTop m).eventually (lt_mem_nhds hlt)).exists
    have hbdd : BddAbove A := ⟨b, fun t ht =>
      (lt_of_not_ge fun hbt => absurd ((ht : cdf m t ≤ cdf m x).trans_lt hb)
        (not_lt.2 ((cdf m).mono hbt))).le⟩
    have hne : x ∈ A := (le_rfl : cdf m x ≤ cdf m x)
    by_cases hc : sSup A ∈ A
    · calc m A ≤ m (Iic (sSup A)) := measure_mono fun t ht => le_csSup hbdd ht
        _ = ENNReal.ofReal (cdf m (sSup A)) := (ofReal_cdf m _).symm
        _ ≤ ENNReal.ofReal (cdf m x) := ENNReal.ofReal_le_ofReal hc
    · have hsub : A ⊆ Iio (sSup A) := fun t ht =>
        lt_of_le_of_ne (le_csSup hbdd ht) fun h => hc (h ▸ ht)
      have hleft : Function.leftLim (cdf m) (sSup A) ≤ cdf m x := by
        refine le_of_tendsto ((cdf m).mono.tendsto_leftLim (sSup A)) ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : t < sSup A)
        obtain ⟨a, ha, hta⟩ := exists_lt_of_lt_csSup ⟨x, hne⟩ ht
        exact ((cdf m).mono hta.le).trans ha
      calc m A ≤ m (Iio (sSup A)) := measure_mono hsub
        _ = ENNReal.ofReal (Function.leftLim (cdf m) (sSup A)) := measure_Iio_eq_leftLim m _
        _ ≤ ENNReal.ofReal (cdf m x) := ENNReal.ofReal_le_ofReal hleft
  have hsub : {t | x < t ∧ cdf m t ≤ cdf m x} ⊆ A \ Iic x := fun t ht => ⟨ht.2, not_le.2 ht.1⟩
  have hIic : Iic x ⊆ A := fun t ht => (cdf m).mono ht
  refine measure_mono_null hsub ?_
  rw [measure_sdiff hIic measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _),
    ← ofReal_cdf m x]
  exact tsub_eq_zero_of_le hA

/-- **`F(X) ≤ F(x)` if and only if `X ≤ x`, almost surely**, for any law on `ℝ` (atoms
allowed). -/
theorem ae_cdf_le_iff (x : ℝ) : ∀ᵐ t ∂m, (cdf m t ≤ cdf m x ↔ t ≤ x) := by
  refine measure_mono_null (fun t ht => ?_) (measure_flat m x)
  simp only [mem_ofPred_eq] at ht ⊢
  by_cases h : t ≤ x
  · exact absurd (iff_of_true ((cdf m).mono h) h) ht
  · exact ⟨not_le.1 h, by_contra fun h' => ht (iff_of_false h' h)⟩

end Flat

/-! ### The copula law of a bivariate law -/

/-- The **copula law** of `μ`: the law of `(F(X), G(Y))` for `(X, Y) ∼ μ`, with `F`, `G` the
marginal distribution functions. -/
noncomputable def copulaLaw (μ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  μ.map fun p => (cdf (μ.map Prod.fst) p.1, cdf (μ.map Prod.snd) p.2)

lemma measurable_cdf_pair (F G : StieltjesFunction ℝ) :
    Measurable fun p : ℝ × ℝ => (F p.1, G p.2) :=
  (F.mono.measurable.comp measurable_fst).prodMk (G.mono.measurable.comp measurable_snd)

variable {μ : Measure (ℝ × ℝ)}

/-- **The joint distribution function factors through the copula law, for any margins**:
`H(x, y) = H_C(F(x), G(y))` where `H_C` is the joint distribution function of `copulaLaw μ`. -/
theorem jointCdf_eq_jointCdf_copulaLaw [IsProbabilityMeasure μ] (x y : ℝ) :
    jointCdf μ x y = jointCdf (copulaLaw μ) (cdf (μ.map Prod.fst) x) (cdf (μ.map Prod.snd) y) := by
  rw [jointCdf, jointCdf, copulaLaw,
    map_measureReal_apply (measurable_cdf_pair _ _) (measurableSet_Iic_prod_Iic _ _)]
  refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (ae_cdf_le_iff (μ.map Prod.fst) x),
    ae_of_ae_map measurable_snd.aemeasurable (ae_cdf_le_iff (μ.map Prod.snd) y)] with p h1 h2
  simp only [mem_prod, mem_Iic, mem_preimage]
  rw [h1, h2]

/-- **For continuous margins the copula law is a copula law** (probability integral transform). -/
theorem isCopulaLaw_copulaLaw [IsProbabilityMeasure μ] (hF : Continuous (cdf (μ.map Prod.fst)))
    (hG : Continuous (cdf (μ.map Prod.snd))) : IsCopulaLaw (copulaLaw μ) where
  isProbabilityMeasure := by rw [copulaLaw]; infer_instance
  map_fst := by
    rw [copulaLaw, Measure.map_map measurable_fst (measurable_cdf_pair _ _)]
    have : (Prod.fst ∘ fun p : ℝ × ℝ => (cdf (μ.map Prod.fst) p.1, cdf (μ.map Prod.snd) p.2)) =
        cdf (μ.map Prod.fst) ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map (cdf _).mono.measurable measurable_fst]
    exact map_cdf_eq_uniform _ hF
  map_snd := by
    rw [copulaLaw, Measure.map_map measurable_snd (measurable_cdf_pair _ _)]
    have : (Prod.snd ∘ fun p : ℝ × ℝ => (cdf (μ.map Prod.fst) p.1, cdf (μ.map Prod.snd) p.2)) =
        cdf (μ.map Prod.snd) ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map (cdf _).mono.measurable measurable_snd]
    exact map_cdf_eq_uniform _ hG

/-- **Uniqueness on the product of the ranges, for any margins**: two functions `C₁`, `C₂` with
`H(x, y) = Cᵢ(F(x), G(y))` for all `x, y` agree on `range F × range G`. -/
theorem eqOn_range_of_factor {C₁ C₂ : ℝ → ℝ → ℝ}
    (h₁ : ∀ x y, jointCdf μ x y = C₁ (cdf (μ.map Prod.fst) x) (cdf (μ.map Prod.snd) y))
    (h₂ : ∀ x y, jointCdf μ x y = C₂ (cdf (μ.map Prod.fst) x) (cdf (μ.map Prod.snd) y)) :
    EqOn (Function.uncurry C₁) (Function.uncurry C₂)
      (range (cdf (μ.map Prod.fst)) ×ˢ range (cdf (μ.map Prod.snd))) := by
  rintro ⟨u, v⟩ ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
  simp only [Function.uncurry_apply_pair]
  rw [← h₁, ← h₂]

/-- **Uniqueness of the copula for continuous margins**: two copulas `C₁`, `C₂` with
`H(x, y) = Cᵢ(F(x), G(y))` for all `x, y` agree on `[0, 1]²`. The continuity of copulas
(`IsCopula.continuousOn`) supplies the extension from `(0, 1)²` to the closed square. -/
theorem IsCopula.eqOn_of_factor {C₁ C₂ : ℝ → ℝ → ℝ} [IsProbabilityMeasure μ] (hC₁ : IsCopula C₁)
    (hC₂ : IsCopula C₂) (hF : Continuous (cdf (μ.map Prod.fst)))
    (hG : Continuous (cdf (μ.map Prod.snd)))
    (h₁ : ∀ x y, jointCdf μ x y = C₁ (cdf (μ.map Prod.fst) x) (cdf (μ.map Prod.snd) y))
    (h₂ : ∀ x y, jointCdf μ x y = C₂ (cdf (μ.map Prod.fst) x) (cdf (μ.map Prod.snd) y)) :
    EqOn (Function.uncurry C₁) (Function.uncurry C₂) (Icc 0 1 ×ˢ Icc 0 1) :=
  eqOn_Icc_of_comp_eq hF (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) hG (tendsto_cdf_atBot _)
    (tendsto_cdf_atTop _) h₁ h₂ hC₁.continuousOn hC₂.continuousOn

/-- **Sklar's theorem for continuous margins** (Sklar 1959; Nelsen 2006). Let `μ`
be a probability measure on `ℝ × ℝ` with continuous marginal distribution functions `F`, `G` and
joint distribution function `H`. There is a copula `C` with `H(x, y) = C(F(x), G(y))` for all
`x, y`; every copula with this property agrees with `C` on `[0, 1]²`; and
`C(u, v) = H(F⁻¹(u), G⁻¹(v))` for `u, v ∈ (0, 1)`. -/
theorem sklar_continuous [IsProbabilityMeasure μ] (hF : Continuous (cdf (μ.map Prod.fst)))
    (hG : Continuous (cdf (μ.map Prod.snd))) :
    ∃ C : ℝ → ℝ → ℝ, IsCopula C ∧
      (∀ x y, jointCdf μ x y = C (cdf (μ.map Prod.fst) x) (cdf (μ.map Prod.snd) y)) ∧
      (∀ C', IsCopula C' →
        (∀ x y, jointCdf μ x y = C' (cdf (μ.map Prod.fst) x) (cdf (μ.map Prod.snd) y)) →
        EqOn (Function.uncurry C') (Function.uncurry C) (Icc 0 1 ×ˢ Icc 0 1)) ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
        C u v = jointCdf μ (quantile (μ.map Prod.fst) u) (quantile (μ.map Prod.snd) v) := by
  have hC : IsCopula (jointCdf (copulaLaw μ)) :=
    ⟨copulaLaw μ, isCopulaLaw_copulaLaw hF hG, fun _ _ _ _ => rfl⟩
  have hfac := jointCdf_eq_jointCdf_copulaLaw (μ := μ)
  refine ⟨jointCdf (copulaLaw μ), hC, hfac, fun C' hC' h' => hC'.eqOn_of_factor hC hF hG h' hfac,
    fun u hu v hv => ?_⟩
  rw [hfac, cdf_quantile hu hF, cdf_quantile hv hG]

/-! ### The converse: a copula and two margins give a joint law -/

/-- The law of `(F₁⁻¹(U), F₂⁻¹(V))` for `(U, V) ∼ ν`, with `F₁⁻¹`, `F₂⁻¹` the quantile functions
of `μ₁`, `μ₂`. -/
noncomputable def quantilePairLaw (ν : Measure (ℝ × ℝ)) (μ₁ μ₂ : Measure ℝ) : Measure (ℝ × ℝ) :=
  ν.map fun p => (quantile μ₁ p.1, quantile μ₂ p.2)

lemma measurable_quantile_pair (μ₁ μ₂ : Measure ℝ) :
    Measurable fun p : ℝ × ℝ => (quantile μ₁ p.1, quantile μ₂ p.2) :=
  ((measurable_quantile μ₁).comp measurable_fst).prodMk
    ((measurable_quantile μ₂).comp measurable_snd)

variable {ν : Measure (ℝ × ℝ)}

/-- **The joint distribution function of the quantile pair** is `C(F₁(x), F₂(y))`, with `C` the
joint distribution function of the copula law `ν`, for any margins (atoms allowed). -/
theorem jointCdf_quantilePairLaw (hν : IsCopulaLaw ν) (μ₁ μ₂ : Measure ℝ) (x y : ℝ) :
    jointCdf (quantilePairLaw ν μ₁ μ₂) x y = jointCdf ν (cdf μ₁ x) (cdf μ₂ y) := by
  rw [jointCdf, jointCdf, quantilePairLaw,
    map_measureReal_apply (measurable_quantile_pair μ₁ μ₂) (measurableSet_Iic_prod_Iic x y)]
  refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hν.ae_mem_Ioo] with p hp
  simp only [mem_preimage, mem_prod, mem_Iic]
  rw [quantile_le_iff hp.1, quantile_le_iff hp.2]

/-- The first margin of the quantile pair is `μ₁`. -/
theorem map_fst_quantilePairLaw (hν : IsCopulaLaw ν) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] : (quantilePairLaw ν μ₁ μ₂).map Prod.fst = μ₁ := by
  rw [quantilePairLaw, Measure.map_map measurable_fst (measurable_quantile_pair μ₁ μ₂)]
  have : (Prod.fst ∘ fun p : ℝ × ℝ => (quantile μ₁ p.1, quantile μ₂ p.2)) =
      quantile μ₁ ∘ Prod.fst := rfl
  rw [this, ← Measure.map_map (measurable_quantile μ₁) measurable_fst, hν.map_fst,
    map_quantile_uniform]

/-- The second margin of the quantile pair is `μ₂`. -/
theorem map_snd_quantilePairLaw (hν : IsCopulaLaw ν) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₂] : (quantilePairLaw ν μ₁ μ₂).map Prod.snd = μ₂ := by
  rw [quantilePairLaw, Measure.map_map measurable_snd (measurable_quantile_pair μ₁ μ₂)]
  have : (Prod.snd ∘ fun p : ℝ × ℝ => (quantile μ₁ p.1, quantile μ₂ p.2)) =
      quantile μ₂ ∘ Prod.snd := rfl
  rw [this, ← Measure.map_map (measurable_quantile μ₂) measurable_snd, hν.map_snd,
    map_quantile_uniform]

/-- **The converse of Sklar's theorem** (Sklar 1959; Nelsen 2006, the converse
part). For every copula `C` and all probability measures `μ₁`, `μ₂` on `ℝ` with distribution
functions `F₁`, `F₂` (atoms allowed) there is a probability measure on `ℝ × ℝ` with margins `μ₁`,
`μ₂` and joint distribution function `(x, y) ↦ C(F₁(x), F₂(y))`. -/
theorem IsCopula.exists_law {C : ℝ → ℝ → ℝ} (hC : IsCopula C) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧ μ.map Prod.fst = μ₁ ∧
      μ.map Prod.snd = μ₂ ∧ ∀ x y, jointCdf μ x y = C (cdf μ₁ x) (cdf μ₂ y) := by
  obtain ⟨ν, hν, e⟩ := hC
  have := hν.isProbabilityMeasure
  refine ⟨quantilePairLaw ν μ₁ μ₂, by rw [quantilePairLaw]; infer_instance,
    map_fst_quantilePairLaw hν μ₁ μ₂, map_snd_quantilePairLaw hν μ₁ μ₂, fun x y => ?_⟩
  rw [jointCdf_quantilePairLaw hν, e _ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩ _
    ⟨cdf_nonneg _ _, cdf_le_one _ _⟩]

/-- **Generation by the quantile transform, for random variables.** If the pair `(U, V)` has a
copula law `ν`, then for all probability measures `μ₁`, `μ₂` on `ℝ`,
`P(F₁⁻¹(U) ≤ x, F₂⁻¹(V) ≤ y) = C(F₁(x), F₂(y))` with `C` the joint distribution function of `ν`.
The step from the quantiles to the levels is `measure_quantile_pair_le`. -/
theorem measureReal_quantile_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} (hUV : HasLaw (fun ω => (U ω, V ω)) ν P) (hν : IsCopulaLaw ν)
    (μ₁ μ₂ : Measure ℝ) (x y : ℝ) :
    P.real {ω | quantile μ₁ (U ω) ≤ x ∧ quantile μ₂ (V ω) ≤ y} =
      jointCdf ν (cdf μ₁ x) (cdf μ₂ y) := by
  have hU : HasLaw U (volume.restrict (Ioo (0 : ℝ) 1)) P :=
    HasLaw.comp (X := fun ω => (U ω, V ω)) (Y := Prod.fst)
      ⟨measurable_fst.aemeasurable, hν.map_fst⟩ hUV
  have hV : HasLaw V (volume.restrict (Ioo (0 : ℝ) 1)) P :=
    HasLaw.comp (X := fun ω => (U ω, V ω)) (Y := Prod.snd)
      ⟨measurable_snd.aemeasurable, hν.map_snd⟩ hUV
  rw [measureReal_def, measure_quantile_pair_le hU hV μ₁ μ₂ x y, jointCdf, measureReal_def,
    ← hUV.map_eq, Measure.map_apply_of_aemeasurable hUV.aemeasurable
      (measurableSet_Iic_prod_Iic _ _)]
  rfl

/-- **Margins and a copula determine the law**, for arbitrary margins: two probability measures on
`ℝ × ℝ` with the same margins whose joint distribution functions factor through the same function
`C` of the marginal distribution functions are equal. -/
theorem eq_of_margins_of_factor {μ μ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] (h₁ : μ.map Prod.fst = μ'.map Prod.fst)
    (h₂ : μ.map Prod.snd = μ'.map Prod.snd) {C : ℝ → ℝ → ℝ}
    (hC : ∀ x y, jointCdf μ x y = C (cdf (μ.map Prod.fst) x) (cdf (μ.map Prod.snd) y))
    (hC' : ∀ x y, jointCdf μ' x y = C (cdf (μ'.map Prod.fst) x) (cdf (μ'.map Prod.snd) y)) :
    μ = μ' := by
  refine ext_of_jointCdf fun x y => ?_
  have h : jointCdf μ x y = jointCdf μ' x y := by rw [hC, hC', h₁, h₂]
  rw [jointCdf, jointCdf, measureReal_def, measureReal_def] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h

end PopulationAdjustment

end CausalInference
