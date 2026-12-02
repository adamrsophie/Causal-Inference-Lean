/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.CopulaConcordance

/-!
# The Farlie-Gumbel-Morgenstern copulas

The Farlie-Gumbel-Morgenstern family is `C_θ(u, v) = u v (1 + θ (1 - u)(1 - v))`. For
`θ ∈ [-1, 1]` it is the joint distribution function of the law with density
`1 + θ (1 - 2u)(1 - 2v)` on the unit square (`fgmLaw`, `jointCdf_fgmLaw`). It is a copula exactly
for `θ ∈ [-1, 1]` (`isCopula_fgmCopula_iff`): for `|θ| > 1` a small
square at a corner of `[0, 1]²` gets negative mass. Its Spearman rho is `θ/3`
(`spearmanRho_fgmLaw`).

## Main definitions

* `fgmCopula θ u v = u v (1 + θ (1 - u)(1 - v))`.
* `fgmDensity θ p = 1 + θ ((1 - 2p₁)(1 - 2p₂))`, `fgmLaw θ`: the law with this density.

## Main results

* `fgmLaw_prod`: the mass of a rectangle `A × B`.
* `isCopulaLaw_fgmLaw`, `jointCdf_fgmLaw`, `isCopula_fgmCopula_iff`, `spearmanRho_fgmLaw`.

## References

* D. J. G. Farlie (1960), *The performance of some correlation coefficients for a general
  bivariate distribution*, Biometrika 47, 307-323.
* E. J. Gumbel (1960), *Bivariate exponential distributions*, Journal of the American Statistical
  Association 55, 698-707.
* R. B. Nelsen (2006), *An Introduction to Copulas*, second edition, Springer.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-- The **Farlie-Gumbel-Morgenstern copula** `C_θ(u, v) = u v (1 + θ (1 - u)(1 - v))`. -/
noncomputable def fgmCopula (θ u v : ℝ) : ℝ := u * v * (1 + θ * (1 - u) * (1 - v))

/-- The density `1 + θ (1 - 2u)(1 - 2v)` of the Farlie-Gumbel-Morgenstern copula. -/
noncomputable def fgmDensity (θ : ℝ) (p : ℝ × ℝ) : ℝ := 1 + θ * ((1 - 2 * p.1) * (1 - 2 * p.2))

/-- The law on the unit square with density `fgmDensity θ` against the uniform law. -/
noncomputable def fgmLaw (θ : ℝ) : Measure (ℝ × ℝ) :=
  uniformPair.withDensity fun p => ENNReal.ofReal (fgmDensity θ p)

/-- A continuous function is integrable against the uniform law of the unit square. -/
lemma integrable_uniformPair_of_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f uniformPair := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [(isCopulaLaw_prod).ae_mem_Ioo] with p hp
  exact hC p ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩

lemma fgmDensity_nonneg {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) {p : ℝ × ℝ}
    (hp : p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1) : 0 ≤ fgmDensity θ p := by
  have h1 : |1 - 2 * p.1| ≤ 1 := abs_le.2 ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
  have h2 : |1 - 2 * p.2| ≤ 1 := abs_le.2 ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
  have h3 : |θ * ((1 - 2 * p.1) * (1 - 2 * p.2))| ≤ 1 := by
    rw [abs_mul, abs_mul]
    have := abs_le.2 ⟨hθ.1, hθ.2⟩
    have h12 : |1 - 2 * p.1| * |1 - 2 * p.2| ≤ 1 := by
      nlinarith [abs_nonneg (1 - 2 * p.1), abs_nonneg (1 - 2 * p.2)]
    nlinarith [abs_nonneg θ, abs_nonneg (1 - 2 * p.1), abs_nonneg (1 - 2 * p.2)]
  rw [fgmDensity]
  linarith [neg_abs_le (θ * ((1 - 2 * p.1) * (1 - 2 * p.2)))]

/-- The function `s ↦ 1 - 2s` integrates to `u - u²` over `(-∞, u]` against the uniform law. -/
lemma integral_Iic_one_sub_two {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∫ s in Iic u, (1 - 2 * s) ∂(volume.restrict (Ioo (0 : ℝ) 1)) = u - u ^ 2 := by
  rw [Measure.restrict_restrict measurableSet_Iic]
  have hae : (Iic u ∩ Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioc 0 u := by
    refine (ae_eq_set).2 ⟨?_, ?_⟩
    · rw [sdiff_eq_empty.2 (show Iic u ∩ Ioo (0 : ℝ) 1 ⊆ Ioc 0 u from
        fun s hs => ⟨hs.2.1, hs.1⟩), measure_empty]
    · refine measure_mono_null (t := {1}) (fun s hs => ?_) Real.volume_singleton
      simp only [Set.mem_sdiff, mem_Ioc, mem_inter_iff, mem_Iic, mem_Ioo, not_and, not_lt] at hs
      exact le_antisymm (hs.1.2.trans hu.2) (hs.2 hs.1.2 hs.1.1)
  rw [setIntegral_congr_set hae, ← intervalIntegral.integral_of_le hu.1,
    intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_id.const_mul 2),
    intervalIntegral.integral_const_mul, integral_id]
  simp
  ring

lemma integral_one_sub_two :
    ∫ s, (1 - 2 * s) ∂(volume.restrict (Ioo (0 : ℝ) 1)) = 0 := by
  rw [integral_uniform_eq_intervalIntegral, intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_id.const_mul 2),
    intervalIntegral.integral_const_mul, integral_id]
  norm_num

/-- **The mass of a rectangle under the FGM law**: for `θ ∈ [-1, 1]` and measurable `A`, `B`,
`ν(A × B) = U(A) U(B) + θ (∫_A (1 - 2s) ds)(∫_B (1 - 2t) dt)` with `U` the uniform law. -/
theorem fgmLaw_prod {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    fgmLaw θ (A ×ˢ B) = ENNReal.ofReal
      ((volume.restrict (Ioo (0 : ℝ) 1)).real A * (volume.restrict (Ioo (0 : ℝ) 1)).real B +
        θ * ((∫ s in A, (1 - 2 * s) ∂(volume.restrict (Ioo (0 : ℝ) 1))) *
          ∫ t in B, (1 - 2 * t) ∂(volume.restrict (Ioo (0 : ℝ) 1)))) := by
  have hint : Integrable (fgmDensity θ) uniformPair :=
    integrable_uniformPair_of_continuous (by unfold fgmDensity; fun_prop)
  have hnn : 0 ≤ᵐ[uniformPair.restrict (A ×ˢ B)] fgmDensity θ := by
    refine ae_restrict_of_ae ?_
    filter_upwards [(isCopulaLaw_prod).ae_mem_Ioo] with p hp
    exact fgmDensity_nonneg hθ ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  rw [fgmLaw, withDensity_apply _ (hA.prod hB),
    ← ofReal_integral_eq_lintegral_ofReal hint.restrict hnn]
  congr 1
  have hprod : Integrable (fun p : ℝ × ℝ => (1 - 2 * p.1) * (1 - 2 * p.2))
      (uniformPair.restrict (A ×ˢ B)) :=
    (integrable_uniformPair_of_continuous (by fun_prop)).restrict
  simp only [fgmDensity]
  rw [integral_add (integrable_const _) (hprod.const_mul θ), integral_const_mul,
    setIntegral_prod_mul (fun s : ℝ => 1 - 2 * s) (fun t : ℝ => 1 - 2 * t), setIntegral_const,
    measureReal_prod_prod, smul_eq_mul, mul_one]

/-- **The FGM law is a copula law** for `θ ∈ [-1, 1]`. -/
theorem isCopulaLaw_fgmLaw {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) : IsCopulaLaw (fgmLaw θ) where
  isProbabilityMeasure := ⟨by
    rw [← univ_prod_univ, fgmLaw_prod hθ MeasurableSet.univ MeasurableSet.univ,
      Measure.restrict_univ, integral_one_sub_two, probReal_univ]
    simp⟩
  map_fst := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply measurable_fst hA, ← prod_univ, fgmLaw_prod hθ hA MeasurableSet.univ,
      Measure.restrict_univ, integral_one_sub_two, probReal_univ]
    simp only [mul_one, mul_zero, add_zero, measureReal_def]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  map_snd := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply measurable_snd hB, ← univ_prod, fgmLaw_prod hθ MeasurableSet.univ hB,
      Measure.restrict_univ, integral_one_sub_two, probReal_univ]
    simp only [one_mul, zero_mul, mul_zero, add_zero, measureReal_def]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- **The joint distribution function of the FGM law** is the FGM copula on `[0, 1]²`. -/
theorem jointCdf_fgmLaw {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : jointCdf (fgmLaw θ) u v = fgmCopula θ u v := by
  have hX0 : 0 ≤ (u - u ^ 2) * (v - v ^ 2) :=
    mul_nonneg (by nlinarith [hu.1, hu.2]) (by nlinarith [hv.1, hv.2])
  have hXuv : (u - u ^ 2) * (v - v ^ 2) ≤ u * v :=
    mul_le_mul (by nlinarith [hu.1]) (by nlinarith [hv.1]) (by nlinarith [hv.1, hv.2]) hu.1
  have hnn : 0 ≤ u * v + θ * ((u - u ^ 2) * (v - v ^ 2)) := by
    nlinarith [mul_nonneg (by linarith [hθ.1] : 0 ≤ θ + 1) hX0]
  rw [jointCdf, measureReal_def, fgmLaw_prod hθ measurableSet_Iic measurableSet_Iic,
    uniform_real_Iic hu, uniform_real_Iic hv, integral_Iic_one_sub_two hu,
    integral_Iic_one_sub_two hv, ENNReal.toReal_ofReal hnn, fgmCopula]
  ring

/-- For `t > 1` there is `h ∈ (0, 1)` with `1 - t (1 - h)² < 0`, namely `h = (t - 1)/(2t)`. -/
lemma exists_fgm_witness {t : ℝ} (ht : 1 < t) :
    ∃ h ∈ Ioo (0 : ℝ) 1, 1 - t * (1 - h) ^ 2 < 0 := by
  refine ⟨(t - 1) / (2 * t), ⟨div_pos (by linarith) (by linarith),
    (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
  have e : 1 - t * (1 - (t - 1) / (2 * t)) ^ 2 = -((t - 1) ^ 2 / (4 * t)) := by
    field_simp
    ring
  have : 0 < (t - 1) ^ 2 / (4 * t) := div_pos (pow_pos (by linarith) 2) (by linarith)
  linarith

/-- **The FGM function is a copula exactly for `θ ∈ [-1, 1]`**. For
`θ < -1` the square `[0, h]²`, and for `θ > 1` the square `[0, h] × [1 - h, 1]`, has mass
`h² (1 - |θ| (1 - h)²) < 0` for `h = (|θ| - 1)/(2|θ|)`. -/
theorem isCopula_fgmCopula_iff {θ : ℝ} : IsCopula (fgmCopula θ) ↔ θ ∈ Icc (-1 : ℝ) 1 := by
  refine ⟨fun hC => ?_, fun hθ =>
    ⟨fgmLaw θ, isCopulaLaw_fgmLaw hθ, fun u hu v hv => (jointCdf_fgmLaw hθ hu hv).symm⟩⟩
  by_contra hθ
  rcases not_and_or.1 hθ with h | h
  · obtain ⟨h, hh, hneg⟩ := exists_fgm_witness (t := -θ) (by linarith [not_le.1 h])
    have hI : h ∈ Icc (0 : ℝ) 1 := ⟨hh.1.le, hh.2.le⟩
    have hV := hC.volume_nonneg ⟨le_rfl, zero_le_one⟩ hI ⟨le_rfl, zero_le_one⟩ hI hh.1.le hh.1.le
    have e : fgmCopula θ h h - fgmCopula θ 0 h - fgmCopula θ h 0 + fgmCopula θ 0 0 =
        h ^ 2 * (1 - -θ * (1 - h) ^ 2) := by
      simp only [fgmCopula]; ring
    have : h ^ 2 * (1 - -θ * (1 - h) ^ 2) < 0 := mul_neg_of_pos_of_neg (by nlinarith [hh.1]) hneg
    linarith
  · obtain ⟨h, hh, hneg⟩ := exists_fgm_witness (t := θ) (not_le.1 h)
    have hI : h ∈ Icc (0 : ℝ) 1 := ⟨hh.1.le, hh.2.le⟩
    have hI' : 1 - h ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hh.2], by linarith [hh.1]⟩
    have hV := hC.volume_nonneg ⟨le_rfl, zero_le_one⟩ hI hI' ⟨zero_le_one, le_rfl⟩ hh.1.le
      (by linarith [hh.1])
    have e : fgmCopula θ h 1 - fgmCopula θ 0 1 - fgmCopula θ h (1 - h) +
        fgmCopula θ 0 (1 - h) = h ^ 2 * (1 - θ * (1 - h) ^ 2) := by
      simp only [fgmCopula]; ring
    have : h ^ 2 * (1 - θ * (1 - h) ^ 2) < 0 := mul_neg_of_pos_of_neg (by nlinarith [hh.1]) hneg
    linarith

/-- **Spearman's rho of the FGM copula** is `θ/3`. -/
theorem spearmanRho_fgmLaw {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) : spearmanRho (fgmLaw θ) = θ / 3 := by
  have h : ∫ q, jointCdf (fgmLaw θ) q.1 q.2 ∂uniformPair =
      ∫ q, (q.1 * q.2 + θ * ((q.1 * (1 - q.1)) * (q.2 * (1 - q.2)))) ∂uniformPair := by
    refine integral_congr_ae ?_
    filter_upwards [(isCopulaLaw_prod).ae_mem_Ioo] with q hq
    rw [jointCdf_fgmLaw hθ ⟨hq.1.1.le, hq.1.2.le⟩ ⟨hq.2.1.le, hq.2.2.le⟩, fgmCopula]
    ring
  rw [spearmanRho_eq_integral (isCopulaLaw_fgmLaw hθ), h,
    integral_add (integrable_uniformPair_of_continuous (by fun_prop))
      ((integrable_uniformPair_of_continuous (by fun_prop)).const_mul θ),
    integral_const_mul, integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y),
    integral_prod_mul (fun x : ℝ => x * (1 - x)) (fun y : ℝ => y * (1 - y)), integral_uniform_id,
    integral_uniform_mul_one_sub]
  ring

end PopulationAdjustment

end CausalInference
