/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.CopulaCompletion
public import CausalInference.PopulationAdjustment.SimulatedCovariatesRankCorrelation

/-!
# Spearman's rho and Kendall's tau of a bivariate law through its copula

**Spearman's rho.** The rank correlation of `(X, Y) ∼ μ` (`rankCorrelation`, the Pearson
correlation of `F(X)` and `G(Y)`) is the Pearson correlation of the two coordinates under the
copula law of `μ`. Under a copula law the coordinates are uniform with mean `1/2` and variance
`1/12`, so this correlation is `12 ∫ u v dC - 3`, Spearman's rho of the copula law
(`correlation_fst_snd_eq_spearmanRho`). Hence for continuous margins the rank correlation of `μ`
is `spearmanRho (copulaLaw μ)` (`rankCorrelation_eq_spearmanRho_copulaLaw`).

**Kendall's tau.** The population Kendall's tau of a law `μ` on `ℝ²` is
`P(concordance) - P(discordance)` for two independent pairs `(X₁, Y₁)`, `(X₂, Y₂)` with law `μ`:
`P((X₁ - X₂)(Y₁ - Y₂) > 0) - P((X₁ - X₂)(Y₁ - Y₂) < 0)` (`populationKendallTau`). For a copula
law it is `4 ∫ C dC - 1` (`populationKendallTau_eq_kendallTau`). For every law, whatever its
margins, it is unchanged when each coordinate is replaced by its distribution function
(`populationKendallTau_copulaLaw`): a flat stretch of a distribution function carries no mass, so
almost surely `F(X₁) - F(X₂)` has the sign of `X₁ - X₂`. Hence for continuous margins
`populationKendallTau μ = kendallTau (copulaLaw μ)`, and both coefficients depend on `μ` only
through its copula (`populationKendallTau_eq_of_copula`, `rankCorrelation_eq_of_copula`).

**Monotone transformations.** Both coefficients are unchanged by strictly increasing
transformations of the margins, and change sign when one margin is transformed by a strictly
decreasing map (`populationKendallTau_map_of_strictMono`, `populationKendallTau_map_of_strictAnti`,
`rankCorrelation_map_of_strictMono`, `rankCorrelation_map_of_strictAnti`, and the forms for the
second margin and for both margins).

## Main definitions

* `concordantSet`, `discordantSet`: the concordant and discordant pairs of pairs.
* `populationKendallTau μ`: `P(concordance) - P(discordance)` under `μ ⊗ μ`.

## Main results

* `correlation_fst_snd_eq_spearmanRho`, `rankCorrelation_eq_spearmanRho_copulaLaw`.
* `spearmanRho_reflectFst`, `spearmanRho_reflectSnd`, `spearmanRho_reflectBoth`.
* `populationKendallTau_eq_kendallTau`, `populationKendallTau_copulaLaw`,
  `populationKendallTau_eq_kendallTau_copulaLaw`.
* `populationKendallTau_eq_of_copula`, `rankCorrelation_eq_of_copula`.
* `populationKendallTau_map_of_strictMono`, `populationKendallTau_map_of_strictAnti`,
  `populationKendallTau_map_snd_of_strictAnti`, `populationKendallTau_map_of_strictAnti_both`.
* `rankCorrelation_map_of_strictMono`, `rankCorrelation_map_of_strictAnti`,
  `rankCorrelation_map_snd_of_strictAnti`, `rankCorrelation_map_of_strictAnti_both`.
* `kendallTau_reflectFst`.
* `IsCopulaLaw.copulaLaw_eq`, `IsCopulaLaw.rankCorrelation_eq`: a copula law is its own copula
  law, and the rank correlation of its coordinates is its Spearman's rho.

## References

* M. G. Kendall (1938), *A new measure of rank correlation*, Biometrika 30, 81-93.
* R. B. Nelsen (2006), *An Introduction to Copulas*, second edition, Springer.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Set Filter BiasAnalysis.Distributions
  BiasAnalysis.IndirectComparisonBias
open scoped ENNReal

/-! ### Spearman's rho is the correlation under the copula law -/

namespace IsCopulaLaw

variable {ν : Measure (ℝ × ℝ)}

lemma memLp_fst (hν : IsCopulaLaw ν) : MemLp Prod.fst 2 ν :=
  have := hν.isProbabilityMeasure
  MemLp.of_bound measurable_fst.aestronglyMeasurable 1 (by
    filter_upwards [hν.ae_mem_Ioo] with p hp
    rw [Real.norm_eq_abs, abs_of_pos hp.1.1]
    exact hp.1.2.le)

lemma memLp_snd (hν : IsCopulaLaw ν) : MemLp Prod.snd 2 ν :=
  have := hν.isProbabilityMeasure
  MemLp.of_bound measurable_snd.aestronglyMeasurable 1 (by
    filter_upwards [hν.ae_mem_Ioo] with p hp
    rw [Real.norm_eq_abs, abs_of_pos hp.2.1]
    exact hp.2.2.le)

lemma integrable_fst_mul_snd (hν : IsCopulaLaw ν) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) ν :=
  have := hν.isProbabilityMeasure
  Integrable.of_bound (by fun_prop) 1 (by
    filter_upwards [hν.ae_mem_Ioo] with p hp
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hp.1.1 hp.2.1)]
    nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2])

/-- The first coordinate of a copula law has variance `1/12`. -/
lemma variance_fst (hν : IsCopulaLaw ν) : Var[Prod.fst; ν] = 1 / 12 := by
  have := hν.isProbabilityMeasure
  have h := variance_map (μ := ν) (X := id) (Y := Prod.fst) aemeasurable_id
    measurable_fst.aemeasurable
  rw [hν.map_fst, variance_id_uniform] at h
  exact h.symm

/-- The second coordinate of a copula law has variance `1/12`. -/
lemma variance_snd (hν : IsCopulaLaw ν) : Var[Prod.snd; ν] = 1 / 12 := by
  have := hν.isProbabilityMeasure
  have h := variance_map (μ := ν) (X := id) (Y := Prod.snd) aemeasurable_id
    measurable_snd.aemeasurable
  rw [hν.map_snd, variance_id_uniform] at h
  exact h.symm

end IsCopulaLaw

/-- **Spearman's rho is the Pearson correlation under the copula law**: for a copula law `ν`,
`Corr_ν(U, V) = 12 ∫ u v dν - 3`. -/
theorem correlation_fst_snd_eq_spearmanRho {ν : Measure (ℝ × ℝ)} (hν : IsCopulaLaw ν) :
    LinearIV.correlation Prod.fst Prod.snd ν = spearmanRho ν := by
  have := hν.isProbabilityMeasure
  rw [LinearIV.correlation, covariance_eq_sub hν.memLp_fst hν.memLp_snd, hν.variance_fst,
    hν.variance_snd, Real.mul_self_sqrt (by norm_num), spearmanRho]
  have h1 : ν[Prod.fst] = 1 / 2 := hν.integral_fst
  have h2 : ν[Prod.snd] = 1 / 2 := hν.integral_snd
  rw [h1, h2]
  simp only [Pi.mul_apply]
  ring

/-- The rank correlation of the coordinates of `μ` is the correlation of the coordinates under the
copula law of `μ`, for any margins. -/
theorem rankCorrelation_fst_snd_eq (μ : Measure (ℝ × ℝ)) :
    rankCorrelation Prod.fst Prod.snd μ =
      LinearIV.correlation Prod.fst Prod.snd (copulaLaw μ) := by
  rw [rankCorrelation_eq_correlation (P := μ) measurable_fst measurable_snd]
  congr 2
  exact Measure.map_id

/-- **The rank correlation of a law with continuous margins is Spearman's rho of its copula
law** (Nelsen 2006). -/
theorem rankCorrelation_eq_spearmanRho_copulaLaw {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hF : Continuous (cdf (μ.map Prod.fst))) (hG : Continuous (cdf (μ.map Prod.snd))) :
    rankCorrelation Prod.fst Prod.snd μ = spearmanRho (copulaLaw μ) := by
  rw [rankCorrelation_fst_snd_eq, correlation_fst_snd_eq_spearmanRho (isCopulaLaw_copulaLaw hF hG)]

/-- **The rank correlation of two random variables with continuous distribution functions** is
Spearman's rho of the copula law of the pair. -/
theorem rankCorrelation_eq_spearmanRho_copulaLaw_of_rv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (hF : Continuous (cdf (P.map X))) (hG : Continuous (cdf (P.map Y))) :
    rankCorrelation X Y P = spearmanRho (copulaLaw (P.map fun ω => (X ω, Y ω))) := by
  rw [rankCorrelation_eq_correlation hX hY, correlation_fst_snd_eq_spearmanRho]
  exact isCopulaLaw_copulaLaw (by rwa [map_fst_map_pair hX hY])
    (by rwa [map_snd_map_pair hX hY])

/-! ### Spearman's rho of the reflections -/

section Reflections

variable {ν : Measure (ℝ × ℝ)}

/-- **Spearman's rho changes sign under the first reflection.** -/
theorem spearmanRho_reflectFst (hν : IsCopulaLaw ν) :
    spearmanRho (reflectFst ν) = -spearmanRho ν := by
  have := hν.isProbabilityMeasure
  rw [spearmanRho, spearmanRho, reflectFst, integral_map measurable_reflect.aemeasurable
    (by fun_prop)]
  simp only
  have e : (fun p : ℝ × ℝ => (1 - p.1) * p.2) = fun p => p.2 - p.1 * p.2 :=
    funext fun p => by ring
  rw [e, integral_sub hν.integrable_snd hν.integrable_fst_mul_snd, hν.integral_snd]
  ring

/-- **Spearman's rho changes sign under the second reflection.** -/
theorem spearmanRho_reflectSnd (hν : IsCopulaLaw ν) :
    spearmanRho (reflectSnd ν) = -spearmanRho ν := by
  have := hν.isProbabilityMeasure
  rw [spearmanRho, spearmanRho, reflectSnd, integral_map measurable_reflectSnd_map.aemeasurable
    (by fun_prop)]
  simp only
  have e : (fun p : ℝ × ℝ => p.1 * (1 - p.2)) = fun p => p.1 - p.1 * p.2 :=
    funext fun p => by ring
  rw [e, integral_sub hν.integrable_fst hν.integrable_fst_mul_snd, hν.integral_fst]
  ring

/-- **Spearman's rho is unchanged by the reflection of both coordinates.** -/
theorem spearmanRho_reflectBoth (hν : IsCopulaLaw ν) :
    spearmanRho (reflectBoth ν) = spearmanRho ν := by
  rw [reflectBoth_eq, spearmanRho_reflectSnd hν.reflectFst, spearmanRho_reflectFst hν, neg_neg]

end Reflections

/-! ### The population Kendall's tau -/

/-- The concordant pairs of pairs: `(X₁ - X₂)(Y₁ - Y₂) > 0`. -/
def concordantSet : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {r | 0 < (r.1.1 - r.2.1) * (r.1.2 - r.2.2)}

/-- The discordant pairs of pairs: `(X₁ - X₂)(Y₁ - Y₂) < 0`. -/
def discordantSet : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {r | (r.1.1 - r.2.1) * (r.1.2 - r.2.2) < 0}

lemma measurableSet_concordantSet : MeasurableSet concordantSet :=
  measurableSet_lt measurable_const (by fun_prop)

lemma measurableSet_discordantSet : MeasurableSet discordantSet :=
  measurableSet_lt (by fun_prop) measurable_const

/-- The **population Kendall's tau** of a law `μ` on `ℝ²`: for two independent pairs with law
`μ`, the probability of concordance minus the probability of discordance. -/
noncomputable def populationKendallTau (μ : Measure (ℝ × ℝ)) : ℝ :=
  (μ.prod μ).real concordantSet - (μ.prod μ).real discordantSet

/-- Two pairs of numbers with the same signs have products with the same sign. -/
lemma mul_sign_iff {a b a' b' : ℝ} (ha : (0 < a ↔ 0 < a') ∧ (a < 0 ↔ a' < 0))
    (hb : (0 < b ↔ 0 < b') ∧ (b < 0 ↔ b' < 0)) :
    (0 < a * b ↔ 0 < a' * b') ∧ (a * b < 0 ↔ a' * b' < 0) := by
  rw [mul_pos_iff, mul_pos_iff, mul_neg_iff, mul_neg_iff, ha.1, ha.2, hb.1, hb.2]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Two pairs of numbers with opposite signs in the first factor have products with opposite
signs. -/
lemma mul_sign_iff_neg {a b a' b' : ℝ} (ha : (0 < a ↔ a' < 0) ∧ (a < 0 ↔ 0 < a'))
    (hb : (0 < b ↔ 0 < b') ∧ (b < 0 ↔ b' < 0)) :
    (0 < a * b ↔ a' * b' < 0) ∧ (a * b < 0 ↔ 0 < a' * b') := by
  rw [mul_pos_iff, mul_pos_iff, mul_neg_iff, mul_neg_iff, ha.1, ha.2, hb.1, hb.2]
  constructor <;> tauto

/-- The population Kendall's tau of the image of `μ` under `Prod.map g h`, written on `μ ⊗ μ`. -/
lemma populationKendallTau_map {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] {g h : ℝ → ℝ}
    (hg : Measurable g) (hh : Measurable h) :
    populationKendallTau (μ.map (Prod.map g h)) =
      (μ.prod μ).real {r | 0 < (g r.1.1 - g r.2.1) * (h r.1.2 - h r.2.2)} -
        (μ.prod μ).real {r | (g r.1.1 - g r.2.1) * (h r.1.2 - h r.2.2) < 0} := by
  have hm : Measurable (Prod.map g h) := hg.prodMap hh
  rw [populationKendallTau, Measure.map_prod_map _ _ hm hm,
    map_measureReal_apply (hm.prodMap hm) measurableSet_concordantSet,
    map_measureReal_apply (hm.prodMap hm) measurableSet_discordantSet]
  rfl

variable {μ : Measure (ℝ × ℝ)} {g h : ℝ → ℝ}

/-- **Kendall's tau is invariant under strictly increasing transformations of the margins**, for
any margins. -/
theorem populationKendallTau_map_of_strictMono [IsFiniteMeasure μ] (hg : StrictMono g)
    (hh : StrictMono h) : populationKendallTau (μ.map (Prod.map g h)) = populationKendallTau μ := by
  rw [populationKendallTau_map hg.monotone.measurable hh.monotone.measurable,
    populationKendallTau]
  have key : ∀ r : (ℝ × ℝ) × (ℝ × ℝ),
      (0 < (g r.1.1 - g r.2.1) * (h r.1.2 - h r.2.2) ↔ 0 < (r.1.1 - r.2.1) * (r.1.2 - r.2.2)) ∧
      ((g r.1.1 - g r.2.1) * (h r.1.2 - h r.2.2) < 0 ↔ (r.1.1 - r.2.1) * (r.1.2 - r.2.2) < 0) :=
    fun r => mul_sign_iff
      ⟨by rw [sub_pos, sub_pos, hg.lt_iff_lt], by rw [sub_neg, sub_neg, hg.lt_iff_lt]⟩
      ⟨by rw [sub_pos, sub_pos, hh.lt_iff_lt], by rw [sub_neg, sub_neg, hh.lt_iff_lt]⟩
  congr 2
  · ext r; exact (key r).1
  · ext r; exact (key r).2

/-- **Kendall's tau changes sign under a strictly decreasing transformation of the first
margin**, for any margins. -/
theorem populationKendallTau_map_of_strictAnti [IsFiniteMeasure μ] (hg : StrictAnti g) :
    populationKendallTau (μ.map (Prod.map g id)) = -populationKendallTau μ := by
  rw [populationKendallTau_map hg.antitone.measurable measurable_id, populationKendallTau]
  have key : ∀ r : (ℝ × ℝ) × (ℝ × ℝ),
      (0 < (g r.1.1 - g r.2.1) * (id r.1.2 - id r.2.2) ↔ (r.1.1 - r.2.1) * (r.1.2 - r.2.2) < 0) ∧
      ((g r.1.1 - g r.2.1) * (id r.1.2 - id r.2.2) < 0 ↔ 0 < (r.1.1 - r.2.1) * (r.1.2 - r.2.2)) :=
    fun r => mul_sign_iff_neg
      ⟨by rw [sub_pos, sub_neg, hg.lt_iff_gt], by rw [sub_neg, sub_pos, hg.lt_iff_gt]⟩
      ⟨Iff.rfl, Iff.rfl⟩
  have e1 : {r : (ℝ × ℝ) × (ℝ × ℝ) | 0 < (g r.1.1 - g r.2.1) * (id r.1.2 - id r.2.2)} =
      discordantSet := by ext r; exact (key r).1
  have e2 : {r : (ℝ × ℝ) × (ℝ × ℝ) | (g r.1.1 - g r.2.1) * (id r.1.2 - id r.2.2) < 0} =
      concordantSet := by ext r; exact (key r).2
  rw [e1, e2]
  ring

/-- **Kendall's tau changes sign under a strictly decreasing transformation of the second
margin**, for any margins. -/
theorem populationKendallTau_map_snd_of_strictAnti [IsFiniteMeasure μ] (hh : StrictAnti h) :
    populationKendallTau (μ.map (Prod.map id h)) = -populationKendallTau μ := by
  rw [populationKendallTau_map measurable_id hh.antitone.measurable, populationKendallTau]
  have key : ∀ r : (ℝ × ℝ) × (ℝ × ℝ),
      (0 < (h r.1.2 - h r.2.2) * (id r.1.1 - id r.2.1) ↔ (r.1.2 - r.2.2) * (r.1.1 - r.2.1) < 0) ∧
      ((h r.1.2 - h r.2.2) * (id r.1.1 - id r.2.1) < 0 ↔ 0 < (r.1.2 - r.2.2) * (r.1.1 - r.2.1)) :=
    fun r => mul_sign_iff_neg
      ⟨by rw [sub_pos, sub_neg, hh.lt_iff_gt], by rw [sub_neg, sub_pos, hh.lt_iff_gt]⟩
      ⟨Iff.rfl, Iff.rfl⟩
  have e1 : {r : (ℝ × ℝ) × (ℝ × ℝ) | 0 < (id r.1.1 - id r.2.1) * (h r.1.2 - h r.2.2)} =
      discordantSet := by
    ext r
    simp only [mem_ofPred_eq, discordantSet]
    rw [mul_comm, (key r).1, mul_comm]
  have e2 : {r : (ℝ × ℝ) × (ℝ × ℝ) | (id r.1.1 - id r.2.1) * (h r.1.2 - h r.2.2) < 0} =
      concordantSet := by
    ext r
    simp only [mem_ofPred_eq, concordantSet]
    rw [mul_comm, (key r).2, mul_comm]
  rw [e1, e2]
  ring

/-- **Kendall's tau is unchanged by strictly decreasing transformations of both margins.** -/
theorem populationKendallTau_map_of_strictAnti_both [IsFiniteMeasure μ] (hg : StrictAnti g)
    (hh : StrictAnti h) : populationKendallTau (μ.map (Prod.map g h)) = populationKendallTau μ := by
  have hm : Prod.map g h = Prod.map id h ∘ Prod.map g id := rfl
  have hgm : Measurable (Prod.map g (id : ℝ → ℝ)) := hg.antitone.measurable.prodMap measurable_id
  rw [hm, ← Measure.map_map (measurable_id.prodMap hh.antitone.measurable) hgm,
    populationKendallTau_map_snd_of_strictAnti hh, populationKendallTau_map_of_strictAnti hg,
    neg_neg]

/-! ### Kendall's tau of a copula law -/

namespace IsCopulaLaw

variable {ν : Measure (ℝ × ℝ)}

/-- Ties in the first coordinate have probability zero under a copula law. -/
lemma prod_tie_fst (hν : IsCopulaLaw ν) : (ν.prod ν) {r | r.1.1 = r.2.1} = 0 := by
  have := hν.isProbabilityMeasure
  have hs : MeasurableSet {r : (ℝ × ℝ) × (ℝ × ℝ) | r.1.1 = r.2.1} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  rw [Measure.measure_prod_null hs]
  refine ae_of_all _ fun p => ?_
  have : Prod.mk p ⁻¹' {r : (ℝ × ℝ) × (ℝ × ℝ) | r.1.1 = r.2.1} = {p.1} ×ˢ univ := by
    ext q; simp [eq_comm]
  simp only [Pi.zero_apply, this]
  exact hν.measure_singleton_prod_univ p.1

/-- Ties in the second coordinate have probability zero under a copula law. -/
lemma prod_tie_snd (hν : IsCopulaLaw ν) : (ν.prod ν) {r | r.1.2 = r.2.2} = 0 := by
  have := hν.isProbabilityMeasure
  have hs : MeasurableSet {r : (ℝ × ℝ) × (ℝ × ℝ) | r.1.2 = r.2.2} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  rw [Measure.measure_prod_null hs]
  refine ae_of_all _ fun p => ?_
  have : Prod.mk p ⁻¹' {r : (ℝ × ℝ) × (ℝ × ℝ) | r.1.2 = r.2.2} = univ ×ˢ {p.2} := by
    ext q; simp [eq_comm]
  simp only [Pi.zero_apply, this]
  exact hν.measure_univ_prod_singleton p.2

/-- Under a copula law the strict and the weak lower left quadrant events have the same
probability, `∫ C dν`. -/
lemma prod_real_lt_lt (hν : IsCopulaLaw ν) :
    (ν.prod ν).real {r | r.2.1 < r.1.1 ∧ r.2.2 < r.1.2} = ∫ p, jointCdf ν p.1 p.2 ∂ν := by
  rw [integral_jointCdf_eq_ge hν hν]
  refine measureReal_congr ((ae_eq_set).2 ⟨?_, ?_⟩)
  · refine measure_mono_null (fun r hr => ?_) measure_empty
    exact hr.2 ⟨hr.1.1.le, hr.1.2.le⟩
  · refine measure_mono_null (t := {r | r.1.1 = r.2.1} ∪ {r | r.1.2 = r.2.2}) (fun r hr => ?_)
      (measure_union_null hν.prod_tie_fst hν.prod_tie_snd)
    obtain ⟨⟨h1, h2⟩, hn⟩ := hr
    simp only [mem_ofPred_eq, not_and_or, not_lt] at hn
    rcases hn with h | h
    · exact Or.inl (le_antisymm h h1)
    · exact Or.inr (le_antisymm h h2)

/-- The concordant set is the union of the two strict quadrant events. -/
lemma concordantSet_eq :
    concordantSet = {r | r.2.1 < r.1.1 ∧ r.2.2 < r.1.2} ∪ {r | r.1.1 < r.2.1 ∧ r.1.2 < r.2.2} := by
  ext r
  simp only [concordantSet, mem_ofPred_eq, mem_union, mul_pos_iff, sub_pos, sub_neg]

/-- **The probability of concordance under a copula law** is `2 ∫ C dν`. -/
lemma prod_real_concordantSet (hν : IsCopulaLaw ν) :
    (ν.prod ν).real concordantSet = 2 * ∫ p, jointCdf ν p.1 p.2 ∂ν := by
  have := hν.isProbabilityMeasure
  have hB : MeasurableSet {r : (ℝ × ℝ) × (ℝ × ℝ) | r.1.1 < r.2.1 ∧ r.1.2 < r.2.2} :=
    (measurableSet_lt (f := fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.1.1) (g := fun r => r.2.1)
      (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (f := fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.1.2) (g := fun r => r.2.2)
        (by fun_prop) (by fun_prop))
  have hdisj : Disjoint {r : (ℝ × ℝ) × (ℝ × ℝ) | r.2.1 < r.1.1 ∧ r.2.2 < r.1.2}
      {r | r.1.1 < r.2.1 ∧ r.1.2 < r.2.2} :=
    Set.disjoint_left.2 fun r h1 h2 => absurd h1.1 (not_lt.2 h2.1.le)
  have hswap : (ν.prod ν).real {r | r.1.1 < r.2.1 ∧ r.1.2 < r.2.2} =
      (ν.prod ν).real {r | r.2.1 < r.1.1 ∧ r.2.2 < r.1.2} := by
    have h := map_measureReal_apply (μ := ν.prod ν) measurable_swap hB
    rw [Measure.prod_swap] at h
    rw [h]
    rfl
  rw [concordantSet_eq, measureReal_union hdisj hB, hswap, hν.prod_real_lt_lt]
  ring

end IsCopulaLaw

/-- For a probability measure on pairs of pairs, the discordant set has probability one minus the
concordant set when ties have probability zero. -/
lemma prod_real_discordantSet_of_ties {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
    (h1 : (ν.prod ν) {r | r.1.1 = r.2.1} = 0) (h2 : (ν.prod ν) {r | r.1.2 = r.2.2} = 0) :
    (ν.prod ν).real discordantSet = 1 - (ν.prod ν).real concordantSet := by
  rw [← probReal_univ (μ := ν.prod ν), ← measureReal_compl measurableSet_concordantSet]
  refine measureReal_congr ((ae_eq_set).2 ⟨?_, ?_⟩)
  · refine measure_mono_null (fun r hr => ?_) measure_empty
    have hd : (r.1.1 - r.2.1) * (r.1.2 - r.2.2) < 0 := hr.1
    exact hr.2 fun hc => lt_asymm (hc : 0 < (r.1.1 - r.2.1) * (r.1.2 - r.2.2)) hd
  · refine measure_mono_null (t := {r | r.1.1 = r.2.1} ∪ {r | r.1.2 = r.2.2}) (fun r hr => ?_)
      (measure_union_null h1 h2)
    obtain ⟨hc, hd⟩ := hr
    simp only [mem_compl_iff, concordantSet, discordantSet, mem_ofPred_eq, not_lt] at hc hd
    have h0 : (r.1.1 - r.2.1) * (r.1.2 - r.2.2) = 0 := le_antisymm hc hd
    rcases mul_eq_zero.1 h0 with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (sub_eq_zero.1 h)

/-- **For a copula law, the population Kendall's tau is `4 ∫ C dC - 1`.** -/
theorem populationKendallTau_eq_kendallTau {ν : Measure (ℝ × ℝ)} (hν : IsCopulaLaw ν) :
    populationKendallTau ν = kendallTau ν := by
  have := hν.isProbabilityMeasure
  rw [populationKendallTau, prod_real_discordantSet_of_ties hν.prod_tie_fst hν.prod_tie_snd,
    hν.prod_real_concordantSet, kendallTau, concordanceFunction]
  ring

/-- **Kendall's tau changes sign under the first reflection.** -/
theorem kendallTau_reflectFst {ν : Measure (ℝ × ℝ)} (hν : IsCopulaLaw ν) :
    kendallTau (reflectFst ν) = -kendallTau ν := by
  have := hν.isProbabilityMeasure
  rw [← populationKendallTau_eq_kendallTau hν.reflectFst, ← populationKendallTau_eq_kendallTau hν]
  exact populationKendallTau_map_of_strictAnti (μ := ν) (g := fun t => 1 - t)
    fun a b hab => by linarith

/-! ### Kendall's tau depends on the law only through its copula -/

/-- **Distribution functions preserve the order of two independent draws almost surely**: for a
law `m` on `ℝ`, under `m ⊗ m` the differences `F(a) - F(b)` and `a - b` have the same sign
almost surely, whatever the atoms of `m`. -/
theorem ae_sign_cdf_sub (m : Measure ℝ) [IsProbabilityMeasure m] :
    ∀ᵐ q ∂(m.prod m), (0 < cdf m q.1 - cdf m q.2 ↔ 0 < q.1 - q.2) ∧
      (cdf m q.1 - cdf m q.2 < 0 ↔ q.1 - q.2 < 0) := by
  have hF : Measurable (cdf m) := (cdf m).mono.measurable
  set N : Set (ℝ × ℝ) := {q | q.1 < q.2 ∧ cdf m q.2 ≤ cdf m q.1} with hN
  have hNm : MeasurableSet N :=
    (measurableSet_lt (f := fun q : ℝ × ℝ => q.1) (g := fun q => q.2) (by fun_prop)
      (by fun_prop)).inter (measurableSet_le (hF.comp measurable_snd) (hF.comp measurable_fst))
  have h0 : (m.prod m) N = 0 := by
    rw [Measure.measure_prod_null hNm]
    refine ae_of_all _ fun x => ?_
    exact measure_flat m x
  have h0' : (m.prod m) (Prod.swap ⁻¹' N) = 0 := by
    rw [← Measure.map_apply measurable_swap hNm, Measure.prod_swap, h0]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, measure_eq_zero_iff_ae_notMem.1 h0']
    with q hq hq'
  simp only [hN, mem_ofPred_eq, not_and, not_le, mem_preimage, Prod.fst_swap,
    Prod.snd_swap] at hq hq'
  rw [sub_pos, sub_pos, sub_neg, sub_neg]
  refine ⟨⟨fun h => lt_of_not_ge fun h' => ?_, hq'⟩, ⟨fun h => lt_of_not_ge fun h' => ?_, hq⟩⟩
  · exact absurd h (not_lt.2 ((cdf m).mono h'))
  · exact absurd h (not_lt.2 ((cdf m).mono h'))

/-- **Kendall's tau of a law equals that of its copula law, for any margins**: replacing each
coordinate by its distribution function does not change the probabilities of concordance and
discordance. -/
theorem populationKendallTau_copulaLaw [IsProbabilityMeasure μ] :
    populationKendallTau (copulaLaw μ) = populationKendallTau μ := by
  set F := cdf (μ.map Prod.fst)
  set G := cdf (μ.map Prod.snd)
  have hc : copulaLaw μ = μ.map (Prod.map F G) := rfl
  rw [hc, populationKendallTau_map F.mono.measurable G.mono.measurable, populationKendallTau]
  have h1 : ∀ᵐ r ∂(μ.prod μ), (0 < F r.1.1 - F r.2.1 ↔ 0 < r.1.1 - r.2.1) ∧
      (F r.1.1 - F r.2.1 < 0 ↔ r.1.1 - r.2.1 < 0) := by
    have h := ae_sign_cdf_sub (μ.map Prod.fst)
    rw [Measure.map_prod_map _ _ measurable_fst measurable_fst] at h
    exact ae_of_ae_map (by fun_prop) h
  have h2 : ∀ᵐ r ∂(μ.prod μ), (0 < G r.1.2 - G r.2.2 ↔ 0 < r.1.2 - r.2.2) ∧
      (G r.1.2 - G r.2.2 < 0 ↔ r.1.2 - r.2.2 < 0) := by
    have h := ae_sign_cdf_sub (μ.map Prod.snd)
    rw [Measure.map_prod_map _ _ measurable_snd measurable_snd] at h
    exact ae_of_ae_map (by fun_prop) h
  have hk : ∀ᵐ r ∂(μ.prod μ),
      (0 < (F r.1.1 - F r.2.1) * (G r.1.2 - G r.2.2) ↔ 0 < (r.1.1 - r.2.1) * (r.1.2 - r.2.2)) ∧
      ((F r.1.1 - F r.2.1) * (G r.1.2 - G r.2.2) < 0 ↔ (r.1.1 - r.2.1) * (r.1.2 - r.2.2) < 0) := by
    filter_upwards [h1, h2] with r hr1 hr2
    exact mul_sign_iff hr1 hr2
  congr 1
  · refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hk] with r hr
    exact hr.1
  · refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hk] with r hr
    exact hr.2

/-- **For continuous margins, the population Kendall's tau of `μ` is Kendall's tau of its copula
law** (Nelsen 2006). -/
theorem populationKendallTau_eq_kendallTau_copulaLaw [IsProbabilityMeasure μ]
    (hF : Continuous (cdf (μ.map Prod.fst))) (hG : Continuous (cdf (μ.map Prod.snd))) :
    populationKendallTau μ = kendallTau (copulaLaw μ) := by
  rw [← populationKendallTau_copulaLaw,
    populationKendallTau_eq_kendallTau (isCopulaLaw_copulaLaw hF hG)]

/-- **Kendall's tau depends on the law only through its copula**: two laws with continuous
margins whose joint distribution functions factor through the same copula `C` have the same
population Kendall's tau, `4 ∫ C dC - 1`. -/
theorem populationKendallTau_eq_of_copula {μ μ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] {C : ℝ → ℝ → ℝ} (hC : IsCopula C)
    (hF : Continuous (cdf (μ.map Prod.fst))) (hG : Continuous (cdf (μ.map Prod.snd)))
    (hF' : Continuous (cdf (μ'.map Prod.fst))) (hG' : Continuous (cdf (μ'.map Prod.snd)))
    (hfac : ∀ x y, jointCdf μ x y = C (cdf (μ.map Prod.fst) x) (cdf (μ.map Prod.snd) y))
    (hfac' : ∀ x y, jointCdf μ' x y = C (cdf (μ'.map Prod.fst) x) (cdf (μ'.map Prod.snd) y)) :
    populationKendallTau μ = populationKendallTau μ' := by
  obtain ⟨ν, hν, e⟩ := hC
  rw [populationKendallTau_eq_kendallTau_copulaLaw hF hG,
    populationKendallTau_eq_kendallTau_copulaLaw hF' hG', copulaLaw_eq_of_factor hν e hF hG hfac,
    copulaLaw_eq_of_factor hν e hF' hG' hfac']

/-- **Spearman's rho depends on the law only through its copula**: two laws with continuous
margins whose joint distribution functions factor through the same copula have the same rank
correlation. -/
theorem rankCorrelation_eq_of_copula {μ μ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] {C : ℝ → ℝ → ℝ} (hC : IsCopula C)
    (hF : Continuous (cdf (μ.map Prod.fst))) (hG : Continuous (cdf (μ.map Prod.snd)))
    (hF' : Continuous (cdf (μ'.map Prod.fst))) (hG' : Continuous (cdf (μ'.map Prod.snd)))
    (hfac : ∀ x y, jointCdf μ x y = C (cdf (μ.map Prod.fst) x) (cdf (μ.map Prod.snd) y))
    (hfac' : ∀ x y, jointCdf μ' x y = C (cdf (μ'.map Prod.fst) x) (cdf (μ'.map Prod.snd) y)) :
    rankCorrelation Prod.fst Prod.snd μ = rankCorrelation Prod.fst Prod.snd μ' := by
  obtain ⟨ν, hν, e⟩ := hC
  rw [rankCorrelation_eq_spearmanRho_copulaLaw hF hG,
    rankCorrelation_eq_spearmanRho_copulaLaw hF' hG',
    copulaLaw_eq_of_factor hν e hF hG hfac, copulaLaw_eq_of_factor hν e hF' hG' hfac']

/-! ### Spearman's rho under monotone transformations -/

/-- **Spearman's rho is invariant under strictly increasing transformations of the margins**, for
any margins. -/
theorem rankCorrelation_map_of_strictMono [IsProbabilityMeasure μ] (hg : StrictMono g)
    (hh : StrictMono h) :
    rankCorrelation Prod.fst Prod.snd (μ.map (Prod.map g h)) =
      rankCorrelation Prod.fst Prod.snd μ := by
  rw [rankCorrelation_map (hg.monotone.measurable.prodMap hh.monotone.measurable) measurable_fst
    measurable_snd]
  exact rankCorrelation_comp measurable_fst measurable_snd hg hh

/-- **Spearman's rho changes sign under a strictly decreasing transformation of the first
margin**, for continuous margins. -/
theorem rankCorrelation_map_of_strictAnti [IsProbabilityMeasure μ] (hg : StrictAnti g)
    (hF : Continuous (cdf (μ.map Prod.fst))) (hG : Continuous (cdf (μ.map Prod.snd))) :
    rankCorrelation Prod.fst Prod.snd (μ.map (Prod.map g id)) =
      -rankCorrelation Prod.fst Prod.snd μ := by
  have hL := isCopulaLaw_copulaLaw hF hG
  rw [rankCorrelation_fst_snd_eq, copulaLaw_map_prodMap_of_strictAnti hg hF,
    correlation_fst_snd_eq_spearmanRho hL.reflectFst, spearmanRho_reflectFst hL,
    rankCorrelation_eq_spearmanRho_copulaLaw hF hG]

/-- **Spearman's rho changes sign under a strictly decreasing transformation of the second
margin**, for continuous margins. -/
theorem rankCorrelation_map_snd_of_strictAnti [IsProbabilityMeasure μ] (hh : StrictAnti h)
    (hF : Continuous (cdf (μ.map Prod.fst))) (hG : Continuous (cdf (μ.map Prod.snd))) :
    rankCorrelation Prod.fst Prod.snd (μ.map (Prod.map id h)) =
      -rankCorrelation Prod.fst Prod.snd μ := by
  have hL := isCopulaLaw_copulaLaw hF hG
  rw [rankCorrelation_fst_snd_eq, copulaLaw_map_prodMap_id_of_strictAnti hh hG,
    correlation_fst_snd_eq_spearmanRho hL.reflectSnd, spearmanRho_reflectSnd hL,
    rankCorrelation_eq_spearmanRho_copulaLaw hF hG]

/-- **Spearman's rho is unchanged by strictly decreasing transformations of both margins**, for
continuous margins. -/
theorem rankCorrelation_map_of_strictAnti_both [IsProbabilityMeasure μ] (hg : StrictAnti g)
    (hh : StrictAnti h) (hF : Continuous (cdf (μ.map Prod.fst)))
    (hG : Continuous (cdf (μ.map Prod.snd))) :
    rankCorrelation Prod.fst Prod.snd (μ.map (Prod.map g h)) =
      rankCorrelation Prod.fst Prod.snd μ := by
  have hL := isCopulaLaw_copulaLaw hF hG
  rw [rankCorrelation_fst_snd_eq, copulaLaw_map_prodMap_of_strictAnti_both hg hh hF hG,
    correlation_fst_snd_eq_spearmanRho hL.reflectBoth, spearmanRho_reflectBoth hL,
    rankCorrelation_eq_spearmanRho_copulaLaw hF hG]

/-! ### Copula laws are their own copula laws -/

/-- The uniform law on `(0, 1)` has a continuous distribution function. -/
theorem continuous_cdf_uniform : Continuous (cdf (volume.restrict (Ioo (0 : ℝ) 1))) :=
  continuous_cdf_of_measure_singleton _ uniform_singleton

/-- The distribution function of the uniform law on `(0, 1)` is the identity on `[0, 1]`. -/
theorem cdf_uniform_apply {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cdf (volume.restrict (Ioo (0 : ℝ) 1)) t = t := by
  rw [cdf_eq_real, uniform_real_Iic ht]

/-- **A copula law is its own copula law**: for `(U, V)` uniform margins on `(0, 1)`,
`(F(U), G(V)) = (U, V)` almost surely. -/
theorem IsCopulaLaw.copulaLaw_eq {ν : Measure (ℝ × ℝ)} (hν : IsCopulaLaw ν) : copulaLaw ν = ν := by
  rw [copulaLaw, hν.map_fst, hν.map_snd]
  conv_rhs => rw [← Measure.map_id (μ := ν)]
  refine Measure.map_congr ?_
  filter_upwards [hν.ae_mem_Ioo] with p hp
  rw [cdf_uniform_apply ⟨hp.1.1.le, hp.1.2.le⟩, cdf_uniform_apply ⟨hp.2.1.le, hp.2.2.le⟩]
  rfl

/-- **The rank correlation of the coordinates of a copula law is its Spearman's rho.** -/
theorem IsCopulaLaw.rankCorrelation_eq {ν : Measure (ℝ × ℝ)} (hν : IsCopulaLaw ν) :
    rankCorrelation Prod.fst Prod.snd ν = spearmanRho ν := by
  rw [rankCorrelation_fst_snd_eq, hν.copulaLaw_eq, correlation_fst_snd_eq_spearmanRho hν]

end PopulationAdjustment

end CausalInference
