/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.CopulaGaussian
public import CausalInference.PopulationAdjustment.CopulaSklarGeneral
public import CausalInference.NetworkMetaAnalysis.ProbitAggregation

/-!
# Kendall's tau and Spearman's rho of a copula

For copula laws `ν₁`, `ν₂` with joint distribution functions `C₁`, `C₂`, the concordance function
is `Q(ν₁, ν₂) = 4 ∫ C₂ dC₁ - 1` (Nelsen 2006). It is symmetric,
`∫ C₂ dC₁ = ∫ C₁ dC₂` (`integral_jointCdf_comm`): both equal the probability that an independent
draw from `ν₂` lies above and to the right of a draw from `ν₁`. Kendall's tau is `Q(C, C)` and
Spearman's rho is `12 ∫ u v dC(u, v) - 3 = 12 ∫∫ C(u, v) du dv - 3` (`spearmanRho_eq_integral`).
Both are monotone in the concordance order `C₁ ≤ C₂` on `[0, 1]²`
(`kendallTau_mono`, `spearmanRho_mono`).

For the Gaussian copula with correlation `ρ ∈ [-1, 1]`, Kendall's tau is `(2/π) arcsin ρ`
(`kendallTau_gaussianCopulaLaw`) and Spearman's rho is `(6/π) arcsin(ρ/2)`
(`spearmanRho_gaussianCopulaLaw`). The Kendall value comes from the law of the difference of two
independent copies of the bivariate normal pair (`map_kendallDifference`) and the orthant
probability `1/4 + arcsin(ρ)/(2π)`.

## Main definitions

* `concordanceFunction ν₁ ν₂ = 4 ∫ C₂ dν₁ - 1`.
* `kendallTau ν = 4 ∫ C dν - 1`, `spearmanRho ν = 12 ∫ u v dν - 3`.

## Main results

* `IsCopulaLaw.jointCdf_eq_Iio`, `IsCopulaLaw.real_Ici_prod_Ici`.
* `integral_jointCdf_eq_le`, `integral_jointCdf_comm`, `concordanceFunction_comm`.
* `kendallTau_mono`, `spearmanRho_eq_integral`, `spearmanRho_mono`.
* `kendallTau_gaussianCopulaLaw`, `spearmanRho_gaussianCopulaLaw`.

## References

* R. B. Nelsen (2006), *An Introduction to Copulas*, second edition, Springer.
* M. G. Kendall (1938), *A new measure of rank correlation*, Biometrika 30, 81-93.
* C. Spearman (1904), *The proof and measurement of association between two things*, American
  Journal of Psychology 15, 72-101.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Set Filter Complex BiasAnalysis.Distributions
  BiasAnalysis.IndirectComparisonBias
open scoped ENNReal Real

/-! ### Quadrant probabilities of a copula law -/

/-- The uniform law of `(0, 1)` gives `(-∞, u)` mass `u`. -/
lemma uniform_real_Iio {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (volume.restrict (Ioo (0 : ℝ) 1)).real (Iio u) = u := by
  rw [measureReal_congr Iio_ae_eq_Iic, uniform_real_Iic hu]

namespace IsCopulaLaw

variable {ν : Measure (ℝ × ℝ)}

/-- The lines `{x} × ℝ` and `ℝ × {y}` are null for a copula law. -/
lemma measure_singleton_prod_univ (hν : IsCopulaLaw ν) (x : ℝ) : ν ({x} ×ˢ univ) = 0 := by
  rw [hν.measure_prod_univ (measurableSet_singleton x), uniform_singleton]

lemma measure_univ_prod_singleton (hν : IsCopulaLaw ν) (y : ℝ) : ν (univ ×ˢ {y}) = 0 := by
  rw [hν.measure_univ_prod (measurableSet_singleton y), uniform_singleton]

/-- **Open and closed quadrants have the same mass under a copula law**:
`C(x, y) = ν((-∞, x) × (-∞, y))`. -/
theorem jointCdf_eq_Iio (hν : IsCopulaLaw ν) (x y : ℝ) :
    jointCdf ν x y = ν.real (Iio x ×ˢ Iio y) := by
  refine (measureReal_congr ?_).symm
  refine (ae_eq_set).2 ⟨?_, ?_⟩
  · rw [sdiff_eq_empty.2 (Set.prod_mono Iio_subset_Iic_self Iio_subset_Iic_self), measure_empty]
  · refine measure_mono_null (t := ({x} ×ˢ univ) ∪ (univ ×ˢ {y})) ?_
      (measure_union_null (hν.measure_singleton_prod_univ x) (hν.measure_univ_prod_singleton y))
    rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, hn⟩
    simp only [mem_prod, mem_Iio, not_and_or, not_lt] at hn
    simp only [mem_Iic] at ha hb
    rcases hn with h | h
    · exact Or.inl ⟨le_antisymm ha h, mem_univ _⟩
    · exact Or.inr ⟨mem_univ _, le_antisymm hb h⟩

/-- **The survival function of a copula law**: for `a, b ∈ [0, 1]`,
`ν([a, ∞) × [b, ∞)) = 1 - a - b + C(a, b)`. -/
theorem real_Ici_prod_Ici (hν : IsCopulaLaw ν) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    ν.real (Ici a ×ˢ Ici b) = 1 - a - b + jointCdf ν a b := by
  have := hν.isProbabilityMeasure
  have hcompl : Ici a ×ˢ Ici b = ((Iio a ×ˢ univ) ∪ (univ ×ˢ Iio b))ᶜ := by
    ext ⟨s, t⟩; simp [not_lt]
  have hinter : (Iio a ×ˢ univ) ∩ (univ ×ˢ Iio b) = Iio a ×ˢ Iio b := by
    ext ⟨s, t⟩; simp
  have hu := measureReal_union_add_inter₀ (μ := ν) (s := Iio a ×ˢ univ) (t := univ ×ˢ Iio b)
    (MeasurableSet.univ.prod measurableSet_Iio).nullMeasurableSet
  rw [hinter, hν.real_prod_univ measurableSet_Iio, hν.real_univ_prod measurableSet_Iio,
    uniform_real_Iio ha, uniform_real_Iio hb] at hu
  rw [hcompl, measureReal_compl ((measurableSet_Iio.prod MeasurableSet.univ).union
      (MeasurableSet.univ.prod measurableSet_Iio)), probReal_univ, hν.jointCdf_eq_Iio]
  linarith

end IsCopulaLaw

/-! ### Integrals against a copula law -/

lemma measurableSet_quadrant_le :
    MeasurableSet {r : (ℝ × ℝ) × (ℝ × ℝ) | r.1.1 ≤ r.2.1 ∧ r.1.2 ≤ r.2.2} :=
  (measurableSet_le (f := fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.1.1) (g := fun r => r.2.1) (by fun_prop)
    (by fun_prop)).inter
    (measurableSet_le (f := fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.1.2) (g := fun r => r.2.2) (by fun_prop)
      (by fun_prop))

lemma measurableSet_quadrant_ge :
    MeasurableSet {r : (ℝ × ℝ) × (ℝ × ℝ) | r.2.1 ≤ r.1.1 ∧ r.2.2 ≤ r.1.2} :=
  (measurableSet_le (f := fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.2.1) (g := fun r => r.1.1) (by fun_prop)
    (by fun_prop)).inter
    (measurableSet_le (f := fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.2.2) (g := fun r => r.1.2) (by fun_prop)
      (by fun_prop))

/-- The joint distribution function is measurable as a function on the plane. -/
lemma measurable_jointCdf (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] :
    Measurable fun p : ℝ × ℝ => jointCdf ν p.1 p.2 := by
  have h := (measurable_measure_prodMk_left (ν := ν) measurableSet_quadrant_ge).ennreal_toReal
  convert h using 2 with p
  rw [jointCdf, measureReal_def]
  congr 2

lemma integrable_jointCdf (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] [IsProbabilityMeasure ν] :
    Integrable (fun p : ℝ × ℝ => jointCdf ν p.1 p.2) μ :=
  Integrable.of_bound (measurable_jointCdf ν).aestronglyMeasurable 1 (ae_of_all _ fun p => by
    rw [jointCdf, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one)

/-- The uniform law of `(0, 1)` has mean `1/2`. -/
lemma integral_uniform_id : ∫ x, x ∂(volume.restrict (Ioo (0 : ℝ) 1)) = 1 / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

lemma integrable_uniform_id : Integrable (fun x : ℝ => x) (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (continuous_id.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self

namespace IsCopulaLaw

variable {ν : Measure (ℝ × ℝ)}

lemma integrable_fst (hν : IsCopulaLaw ν) : Integrable Prod.fst ν := by
  have h := integrable_uniform_id
  rw [← hν.map_fst, integrable_map_measure (g := fun x : ℝ => x) (by fun_prop)
    measurable_fst.aemeasurable] at h
  exact h

lemma integrable_snd (hν : IsCopulaLaw ν) : Integrable Prod.snd ν := by
  have h := integrable_uniform_id
  rw [← hν.map_snd, integrable_map_measure (g := fun x : ℝ => x) (by fun_prop)
    measurable_snd.aemeasurable] at h
  exact h

/-- The margins of a copula law have mean `1/2`. -/
lemma integral_fst (hν : IsCopulaLaw ν) : ∫ p, p.1 ∂ν = 1 / 2 := by
  rw [← integral_uniform_id, ← hν.map_fst,
    integral_map (f := fun x : ℝ => x) measurable_fst.aemeasurable (by fun_prop)]

lemma integral_snd (hν : IsCopulaLaw ν) : ∫ p, p.2 ∂ν = 1 / 2 := by
  rw [← integral_uniform_id, ← hν.map_snd,
    integral_map (f := fun x : ℝ => x) measurable_snd.aemeasurable (by fun_prop)]

end IsCopulaLaw

variable {ν ν₁ ν₂ : Measure (ℝ × ℝ)}

/-- `∫ C₂ dν₁` is the probability that `(X₂, Y₂) ∼ ν₂` lies below and to the left of an
independent `(X₁, Y₁) ∼ ν₁`. -/
theorem integral_jointCdf_eq_ge (hν₁ : IsCopulaLaw ν₁) (hν₂ : IsCopulaLaw ν₂) :
    ∫ p, jointCdf ν₂ p.1 p.2 ∂ν₁ =
      (ν₁.prod ν₂).real {r | r.2.1 ≤ r.1.1 ∧ r.2.2 ≤ r.1.2} := by
  have := hν₁.isProbabilityMeasure
  have := hν₂.isProbabilityMeasure
  rw [measureReal_def, Measure.prod_apply measurableSet_quadrant_ge,
    ← integral_toReal (measurable_measure_prodMk_left measurableSet_quadrant_ge).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only
  rw [jointCdf, measureReal_def]
  congr 2

/-- **`∫ C₂ dν₁` through the survival function of `ν₂`**: it is the probability that
`(X₂, Y₂) ∼ ν₂` lies above and to the right of an independent `(X₁, Y₁) ∼ ν₁`. -/
theorem integral_jointCdf_eq_le (hν₁ : IsCopulaLaw ν₁) (hν₂ : IsCopulaLaw ν₂) :
    ∫ p, jointCdf ν₂ p.1 p.2 ∂ν₁ =
      (ν₁.prod ν₂).real {r | r.1.1 ≤ r.2.1 ∧ r.1.2 ≤ r.2.2} := by
  have := hν₁.isProbabilityMeasure
  have := hν₂.isProbabilityMeasure
  rw [measureReal_def, Measure.prod_apply measurableSet_quadrant_le,
    ← integral_toReal (measurable_measure_prodMk_left measurableSet_quadrant_le).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
  have hslice : ∀ p : ℝ × ℝ, Prod.mk p ⁻¹'
      {r : (ℝ × ℝ) × (ℝ × ℝ) | r.1.1 ≤ r.2.1 ∧ r.1.2 ≤ r.2.2} = Ici p.1 ×ˢ Ici p.2 := by
    intro p; ext q; simp [Prod.le_def]
  have hae : (fun p : ℝ × ℝ => (ν₂ (Prod.mk p ⁻¹'
      {r : (ℝ × ℝ) × (ℝ × ℝ) | r.1.1 ≤ r.2.1 ∧ r.1.2 ≤ r.2.2})).toReal) =ᵐ[ν₁]
      fun p => 1 - p.1 - p.2 + jointCdf ν₂ p.1 p.2 := by
    filter_upwards [hν₁.ae_mem_Ioo] with p hp
    rw [hslice, ← measureReal_def,
      hν₂.real_Ici_prod_Ici ⟨hp.1.1.le, hp.1.2.le⟩ ⟨hp.2.1.le, hp.2.2.le⟩]
  have hi0 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) - p.1) ν₁ :=
    (integrable_const 1).sub hν₁.integrable_fst
  have hi1 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) - p.1 - p.2) ν₁ :=
    hi0.sub hν₁.integrable_snd
  rw [integral_congr_ae hae, integral_add hi1 (integrable_jointCdf _ _),
    integral_sub hi0 hν₁.integrable_snd,
    integral_sub (integrable_const 1) hν₁.integrable_fst, integral_const, hν₁.integral_fst,
    hν₁.integral_snd]
  simp only [probReal_univ, smul_eq_mul, mul_one]
  ring

/-- **Symmetry of the concordance integral** (Nelsen 2006):
`∫ C₂ dC₁ = ∫ C₁ dC₂` for copula laws. -/
theorem integral_jointCdf_comm (hν₁ : IsCopulaLaw ν₁) (hν₂ : IsCopulaLaw ν₂) :
    ∫ p, jointCdf ν₂ p.1 p.2 ∂ν₁ = ∫ p, jointCdf ν₁ p.1 p.2 ∂ν₂ := by
  have := hν₁.isProbabilityMeasure
  have := hν₂.isProbabilityMeasure
  rw [integral_jointCdf_eq_le hν₁ hν₂, integral_jointCdf_eq_ge hν₂ hν₁, ← Measure.prod_swap,
    map_measureReal_apply measurable_swap measurableSet_quadrant_le]
  rfl

/-! ### The concordance function, Kendall's tau and Spearman's rho -/

/-- The **concordance function** `Q(ν₁, ν₂) = 4 ∫ C₂ dν₁ - 1` of two copula laws. -/
noncomputable def concordanceFunction (ν₁ ν₂ : Measure (ℝ × ℝ)) : ℝ :=
  4 * ∫ p, jointCdf ν₂ p.1 p.2 ∂ν₁ - 1

/-- **Kendall's tau** of a copula law: `τ = 4 ∫ C dC - 1`. -/
noncomputable def kendallTau (ν : Measure (ℝ × ℝ)) : ℝ := concordanceFunction ν ν

/-- **Spearman's rho** of a copula law: `ρ_S = 12 ∫ u v dC(u, v) - 3`. -/
noncomputable def spearmanRho (ν : Measure (ℝ × ℝ)) : ℝ := 12 * ∫ p, p.1 * p.2 ∂ν - 3

/-- The concordance function is symmetric. -/
theorem concordanceFunction_comm (hν₁ : IsCopulaLaw ν₁) (hν₂ : IsCopulaLaw ν₂) :
    concordanceFunction ν₁ ν₂ = concordanceFunction ν₂ ν₁ := by
  rw [concordanceFunction, concordanceFunction, integral_jointCdf_comm hν₁ hν₂]

/-- The concordance function is monotone in its second argument for the concordance order. -/
theorem concordanceFunction_mono_right {ν₃ : Measure (ℝ × ℝ)} (hν₁ : IsCopulaLaw ν₁)
    (hν₂ : IsCopulaLaw ν₂) (hν₃ : IsCopulaLaw ν₃)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, jointCdf ν₂ u v ≤ jointCdf ν₃ u v) :
    concordanceFunction ν₁ ν₂ ≤ concordanceFunction ν₁ ν₃ := by
  have := hν₁.isProbabilityMeasure
  have := hν₂.isProbabilityMeasure
  have := hν₃.isProbabilityMeasure
  have hle : ∫ p, jointCdf ν₂ p.1 p.2 ∂ν₁ ≤ ∫ p, jointCdf ν₃ p.1 p.2 ∂ν₁ := by
    refine integral_mono_ae (integrable_jointCdf _ _) (integrable_jointCdf _ _) ?_
    filter_upwards [hν₁.ae_mem_Ioo] with p hp
    exact h _ ⟨hp.1.1.le, hp.1.2.le⟩ _ ⟨hp.2.1.le, hp.2.2.le⟩
  rw [concordanceFunction, concordanceFunction]
  linarith

/-- **Kendall's tau is monotone in the concordance order** (Nelsen 2006): if
`C₁ ≤ C₂` on `[0, 1]²` then `τ(C₁) ≤ τ(C₂)`. -/
theorem kendallTau_mono (hν₁ : IsCopulaLaw ν₁) (hν₂ : IsCopulaLaw ν₂)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, jointCdf ν₁ u v ≤ jointCdf ν₂ u v) :
    kendallTau ν₁ ≤ kendallTau ν₂ :=
  calc kendallTau ν₁ ≤ concordanceFunction ν₁ ν₂ :=
        concordanceFunction_mono_right hν₁ hν₁ hν₂ h
    _ = concordanceFunction ν₂ ν₁ := concordanceFunction_comm hν₁ hν₂
    _ ≤ kendallTau ν₂ := concordanceFunction_mono_right hν₂ hν₁ hν₂ h

/-- **Spearman's rho through the copula** (Nelsen 2006):
`ρ_S = 12 ∫∫_{[0,1]²} C(u, v) du dv - 3`. -/
theorem spearmanRho_eq_integral (hν : IsCopulaLaw ν) :
    spearmanRho ν = 12 * ∫ q, jointCdf ν q.1 q.2 ∂uniformPair - 3 := by
  have hPi : IsCopulaLaw uniformPair := isCopulaLaw_prod
  have h : ∫ p, p.1 * p.2 ∂ν = ∫ p, jointCdf uniformPair p.1 p.2 ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hν.ae_mem_Ioo] with p hp
    exact (jointCdf_prod ⟨hp.1.1.le, hp.1.2.le⟩ ⟨hp.2.1.le, hp.2.2.le⟩).symm
  rw [spearmanRho, h, integral_jointCdf_comm hν hPi]

/-- Spearman's rho is three times the concordance function with the independence copula
(Nelsen 2006). -/
theorem spearmanRho_eq_concordanceFunction (hν : IsCopulaLaw ν) :
    spearmanRho ν = 3 * concordanceFunction uniformPair ν := by
  rw [spearmanRho_eq_integral hν, concordanceFunction]
  ring

/-- **Spearman's rho is monotone in the concordance order**: if `C₁ ≤ C₂` on `[0, 1]²` then
`ρ_S(C₁) ≤ ρ_S(C₂)`. -/
theorem spearmanRho_mono (hν₁ : IsCopulaLaw ν₁) (hν₂ : IsCopulaLaw ν₂)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, jointCdf ν₁ u v ≤ jointCdf ν₂ u v) :
    spearmanRho ν₁ ≤ spearmanRho ν₂ := by
  rw [spearmanRho_eq_concordanceFunction hν₁, spearmanRho_eq_concordanceFunction hν₂]
  have := concordanceFunction_mono_right isCopulaLaw_prod hν₁ hν₂ h
  linarith

/-! ### The basic copulas and the range of the coefficients -/

/-- An integral against the uniform law of `(0, 1)` is an interval integral over `[0, 1]`. -/
lemma integral_uniform_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ x, f x ∂(volume.restrict (Ioo (0 : ℝ) 1)) = ∫ x in (0 : ℝ)..1, f x := by
  rw [← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le zero_le_one]

lemma integral_uniform_mul_self :
    ∫ x, x * x ∂(volume.restrict (Ioo (0 : ℝ) 1)) = 1 / 3 := by
  rw [integral_uniform_eq_intervalIntegral]
  simp_rw [← sq]
  norm_num [integral_pow]

lemma integral_uniform_mul_one_sub :
    ∫ x, x * (1 - x) ∂(volume.restrict (Ioo (0 : ℝ) 1)) = 1 / 6 := by
  rw [integral_uniform_eq_intervalIntegral]
  have : (fun x : ℝ => x * (1 - x)) = fun x => x - x ^ 2 := funext fun x => by ring
  rw [this, intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
    ((by fun_prop : Continuous fun x : ℝ => x ^ 2).intervalIntegrable _ _)]
  norm_num [integral_pow, integral_id]

/-- **Spearman's rho of the independence copula** is `0`. -/
theorem spearmanRho_prod : spearmanRho uniformPair = 0 := by
  rw [spearmanRho, integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y), integral_uniform_id]
  norm_num

/-- **Kendall's tau of the independence copula** is `0`. -/
theorem kendallTau_prod : kendallTau uniformPair = 0 := by
  have hPi : IsCopulaLaw uniformPair := isCopulaLaw_prod
  have h : ∫ p, jointCdf uniformPair p.1 p.2 ∂uniformPair = ∫ p, p.1 * p.2 ∂uniformPair := by
    refine integral_congr_ae ?_
    filter_upwards [hPi.ae_mem_Ioo] with p hp
    exact jointCdf_prod ⟨hp.1.1.le, hp.1.2.le⟩ ⟨hp.2.1.le, hp.2.2.le⟩
  rw [kendallTau, concordanceFunction, h,
    integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y), integral_uniform_id]
  norm_num

/-- **Spearman's rho of the upper Fréchet-Hoeffding bound** `M` is `1`. -/
theorem spearmanRho_diag :
    spearmanRho ((volume.restrict (Ioo (0 : ℝ) 1)).map fun t => (t, t)) = 1 := by
  rw [spearmanRho, integral_map (by fun_prop) (by fun_prop)]
  simp only
  rw [integral_uniform_mul_self]
  norm_num

/-- **Spearman's rho of the lower Fréchet-Hoeffding bound** `W` is `-1`. -/
theorem spearmanRho_antidiag :
    spearmanRho ((volume.restrict (Ioo (0 : ℝ) 1)).map fun t => (t, 1 - t)) = -1 := by
  rw [spearmanRho, integral_map (by fun_prop) (by fun_prop)]
  simp only
  rw [integral_uniform_mul_one_sub]
  norm_num

/-- **Kendall's tau of the upper Fréchet-Hoeffding bound** `M` is `1`. -/
theorem kendallTau_diag :
    kendallTau ((volume.restrict (Ioo (0 : ℝ) 1)).map fun t => (t, t)) = 1 := by
  have h := isCopulaLaw_diag
  have := h.isProbabilityMeasure
  rw [kendallTau, concordanceFunction, integral_map (by fun_prop)
    (measurable_jointCdf _).aestronglyMeasurable]
  have hc : ∫ t, jointCdf ((volume.restrict (Ioo (0 : ℝ) 1)).map fun t => (t, t)) t t
      ∂(volume.restrict (Ioo (0 : ℝ) 1)) = ∫ t, t ∂(volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [jointCdf_diag ⟨ht.1.le, ht.2.le⟩ ⟨ht.1.le, ht.2.le⟩, min_self]
  simp only
  rw [hc, integral_uniform_id]
  norm_num

/-- **Kendall's tau of the lower Fréchet-Hoeffding bound** `W` is `-1`. -/
theorem kendallTau_antidiag :
    kendallTau ((volume.restrict (Ioo (0 : ℝ) 1)).map fun t => (t, 1 - t)) = -1 := by
  have h := isCopulaLaw_antidiag
  have := h.isProbabilityMeasure
  rw [kendallTau, concordanceFunction, integral_map (by fun_prop)
    (measurable_jointCdf _).aestronglyMeasurable]
  have hc : ∫ t, jointCdf ((volume.restrict (Ioo (0 : ℝ) 1)).map fun t => (t, 1 - t)) t (1 - t)
      ∂(volume.restrict (Ioo (0 : ℝ) 1)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [jointCdf_antidiag ⟨ht.1.le, ht.2.le⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    simp
  simp only
  rw [hc]
  norm_num

/-- **Kendall's tau lies in `[-1, 1]`**, with the bounds attained by `W` and `M`: the
Fréchet-Hoeffding bounds and the monotonicity of tau in the concordance order. -/
theorem kendallTau_mem_Icc (hν : IsCopulaLaw ν) : kendallTau ν ∈ Icc (-1 : ℝ) 1 := by
  have hC : IsCopula (jointCdf ν) := ⟨ν, hν, fun _ _ _ _ => rfl⟩
  constructor
  · rw [← kendallTau_antidiag]
    exact kendallTau_mono isCopulaLaw_antidiag hν fun u hu v hv => by
      rw [jointCdf_antidiag hu hv]; exact hC.le_apply hu hv
  · rw [← kendallTau_diag]
    exact kendallTau_mono hν isCopulaLaw_diag fun u hu v hv => by
      rw [jointCdf_diag hu hv]; exact hC.le_min hu hv

/-- **Spearman's rho lies in `[-1, 1]`**, with the bounds attained by `W` and `M`. -/
theorem spearmanRho_mem_Icc (hν : IsCopulaLaw ν) : spearmanRho ν ∈ Icc (-1 : ℝ) 1 := by
  have hC : IsCopula (jointCdf ν) := ⟨ν, hν, fun _ _ _ _ => rfl⟩
  constructor
  · rw [← spearmanRho_antidiag]
    exact spearmanRho_mono isCopulaLaw_antidiag hν fun u hu v hv => by
      rw [jointCdf_antidiag hu hv]; exact hC.le_apply hu hv
  · rw [← spearmanRho_diag]
    exact spearmanRho_mono hν isCopulaLaw_diag fun u hu v hv => by
      rw [jointCdf_diag hu hv]; exact hC.le_min hu hv

/-! ### The Gaussian copula -/

lemma measurable_gaussianCopulaMap (ρ s : ℝ) :
    Measurable fun p : ℝ × ℝ =>
      (cdf (gaussianReal 0 1) p.1, cdf (gaussianReal 0 1) (ρ * p.1 + s * p.2)) :=
  ((cdf _).mono.measurable.comp measurable_fst).prodMk
    ((cdf _).mono.measurable.comp (by fun_prop))

/-- The Gaussian copula law is the law of `(Φ(V), Φ(ρV + √(1 - ρ²)W))` for independent standard
normals `V, W`. -/
theorem gaussianCopulaLaw_eq_map {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) :
    gaussianCopulaLaw ρ = stdNormalPair.map fun p =>
      (cdf (gaussianReal 0 1) p.1, cdf (gaussianReal 0 1) (ρ * p.1 + √(1 - ρ ^ 2) * p.2)) := by
  rw [gaussianCopulaLaw, bivariateNormal_eq_map hρ,
    Measure.map_map measurable_stdNormal_cdf_pair (gaussPairMap _ _).measurable]
  congr 1

/-- **Spearman's rho of the Gaussian copula** is `(6/π) arcsin(ρ/2)`. -/
theorem spearmanRho_gaussianCopulaLaw {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    spearmanRho (gaussianCopulaLaw ρ) = gaussianRankCorrelation ρ := by
  rw [spearmanRho, gaussianCopulaLaw_eq_map (mem_Icc_sq_le_one hρ),
    integral_map (measurable_gaussianCopulaMap _ _).aemeasurable (by fun_prop),
    integral_cdf_mul_cdf_pair hρ, gaussianRankCorrelation]
  field_simp
  ring

/-- The differences of two copies of `(x, ρ x + s y)`:
`((x, y), (a, b)) ↦ (x - a, (ρ x + s y) - (ρ a + s b))`. -/
noncomputable def kendallDifference (ρ s : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => (q.1.1 - q.2.1, ρ * q.1.1 + s * q.1.2 - (ρ * q.2.1 + s * q.2.2))
      map_add' := fun q q' => by ext <;> simp <;> ring
      map_smul' := fun c q => by ext <;> simp <;> ring }

lemma kendallDifference_apply (ρ s : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    kendallDifference ρ s q =
      (q.1.1 - q.2.1, ρ * q.1.1 + s * q.1.2 - (ρ * q.2.1 + s * q.2.2)) := rfl

/-- **The law of the differences of two independent copies**: for independent standard normals
`x, y, a, b`, the pair `(x - a, (ρ x + s y) - (ρ a + s b))` has the law of
`(√2 u, √2 (ρ u + s v))` for independent standard normals `u, v`. -/
lemma map_kendallDifference (ρ s : ℝ) :
    (stdNormalPair.prod stdNormalPair).map (kendallDifference ρ s) =
      stdNormalPair.map (scaledPair ρ s) := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_map, charFunDual_map, charFunDual_prod, charFunDual_stdNormalPair,
    charFunDual_stdNormalPair, charFunDual_stdNormalPair]
  have key : (⇑L : ℝ × ℝ → ℝ) = fun p => p.1 * L (1, 0) + p.2 * L (0, 1) :=
    funext (strongDual_prod_eq L)
  generalize L (1, 0) = α at key
  generalize L (0, 1) = β at key
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, kendallDifference_apply, scaledPair_apply, key, Prod.fst_zero,
    Prod.snd_zero]
  simp only [← Complex.exp_add]
  congr 1
  have H3 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  push_cast
  linear_combination (((α : ℂ) + ρ * β) ^ 2 / 2 + ((s : ℂ) * β) ^ 2 / 2) * H3

/-- **Kendall's tau of the Gaussian copula** is `(2/π) arcsin ρ`. -/
theorem kendallTau_gaussianCopulaLaw {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    kendallTau (gaussianCopulaLaw ρ) = 2 / π * Real.arcsin ρ := by
  have hρ2 := mem_Icc_sq_le_one hρ
  have hν := isCopulaLaw_gaussianCopulaLaw hρ2
  have := hν.isProbabilityMeasure
  set s := √(1 - ρ ^ 2) with hsdef
  set T : ℝ × ℝ → ℝ × ℝ := fun p =>
    (cdf (gaussianReal 0 1) p.1, cdf (gaussianReal 0 1) (ρ * p.1 + s * p.2)) with hTdef
  have hT : Measurable T := measurable_gaussianCopulaMap ρ s
  set E : Set ((ℝ × ℝ) × (ℝ × ℝ)) := kendallDifference ρ s ⁻¹' (Ioi 0 ×ˢ Ioi 0) with hEdef
  have hE : MeasurableSet E :=
    (measurableSet_Ioi.prod measurableSet_Ioi).preimage (kendallDifference ρ s).measurable
  have hmono := NetworkMetaAnalysis.strictMono_cdf_gaussianReal
  have hint : ∀ p : ℝ × ℝ, jointCdf (gaussianCopulaLaw ρ) (T p).1 (T p).2 =
      (stdNormalPair (Prod.mk p ⁻¹' E)).toReal := by
    intro p
    rw [hν.jointCdf_eq_Iio, ← measureReal_def, gaussianCopulaLaw_eq_map hρ2,
      map_measureReal_apply hT (measurableSet_Iio.prod measurableSet_Iio)]
    congr 1
    ext q
    simp [hTdef, hEdef, kendallDifference_apply, hmono.lt_iff_lt, sub_pos]
  rw [kendallTau, concordanceFunction]
  nth_rewrite 1 [gaussianCopulaLaw_eq_map hρ2]
  rw [integral_map hT.aemeasurable (measurable_jointCdf _).aestronglyMeasurable]
  simp_rw [hint]
  rw [integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _), ← Measure.prod_apply hE, ← measureReal_def,
    ← map_measureReal_apply (kendallDifference ρ s).measurable
      (measurableSet_Ioi.prod measurableSet_Ioi),
    map_kendallDifference,
    map_measureReal_apply (scaledPair _ _).measurable (measurableSet_Ioi.prod measurableSet_Ioi)]
  have horth := measureReal_orthant_pair hρ
  have hset : scaledPair ρ s ⁻¹' (Ioi 0 ×ˢ Ioi 0) =
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < ρ * p.1 + √(1 - ρ ^ 2) * p.2} := by
    ext p
    have h2 : (0 : ℝ) < √2 := by positivity
    simp only [mem_preimage, scaledPair_apply, mem_prod, mem_Ioi, mem_ofPred_eq]
    rw [mul_pos_iff_of_pos_left h2, mul_pos_iff_of_pos_left h2]
  rw [hset, horth]
  field_simp
  ring

end PopulationAdjustment

end CausalInference
