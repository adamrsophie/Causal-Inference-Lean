/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.SubclassificationBiasBoundaryLimit
public import CausalInference.PointTreatment.SubclassificationBiasBoundary

/-!
# Limits of the proportion of bias removed: instances

## Main definitions

* `equalSubclass n`: the `n + 1` subclasses `{x | j ≤ (n + 1) Φ(x) < j + 1}` of equal probability.

## Main results

* `twoSubclass_tendsto_biasReduction`, `twoSubclass_tendsto_biasReduction_median`: with two
  subclasses split at `z` and the population 1 proportions as weights, the exact proportion of bias
  removed tends to `φ(z)² / Φ(z) + φ(z)² / (1 - Φ(z))` as `θ → 0`; at the median this is `2 / π`.
* `measureReal_cdf_lt`: `∫_{Φ(x) < t} φ = t` for `t ∈ [0, 1]`.
* `equalSubclass_ordConnected`, `setIntegral_equalSubclass`: the subclasses `equalSubclass n` are
  order connected with probability `1 / (n + 1)`.
* `tendsto_betweenMoment_equalSubclass`: their proportion `∑ Aᵢ² / Pᵢ` tends to `1`.
-/

@[expose] public section

namespace CausalInference

namespace Subclassification

open MeasureTheory ProbabilityTheory Filter Set Real Topology

theorem twoSubclass_pos (z : ℝ) (i : Bool) :
    0 < ∫ x in twoSubclass z ⁻¹' {i}, stdNormalPDF x := by
  obtain ⟨h0, h1⟩ := twoSubclass_preimage z
  obtain ⟨hΦ0, hΦ1⟩ := NetworkMetaAnalysis.cdf_gaussianReal_mem_Ioo z
  cases i
  · rw [h0, setIntegral_Iic_stdNormalPDF]
    exact hΦ0
  · rw [h1, setIntegral_Ioi_stdNormalPDF]
    linarith

/-- **Two subclasses.** With the population 1 proportions as weights, the exact proportion of
bias removed by the split at `z` tends to `φ(z)² / Φ(z) + φ(z)² / (1 - Φ(z))` as `θ → 0`. -/
theorem twoSubclass_tendsto_biasReduction (z : ℝ) :
    Tendsto (fun θ => biasReduction (fun i => ∫ x in twoSubclass z ⁻¹' {i}, stdNormalPDF x)
        (fun i => shiftedClassMean (twoSubclass z ⁻¹' {i}) 0)
        (fun i => shiftedClassMean (twoSubclass z ⁻¹' {i}) θ) 0 θ) (𝓝[≠] 0)
      (𝓝 (stdNormalPDF z ^ 2 / cdf (gaussianReal 0 1) z +
        stdNormalPDF z ^ 2 / (1 - cdf (gaussianReal 0 1) z))) := by
  have h := tendsto_biasReduction_shift (measurable_twoSubclass z) (twoSubclass_pos z)
    (w := fun _ i => ∫ x in twoSubclass z ⁻¹' {i}, stdNormalPDF x) fun _ => tendsto_const_nhds
  rwa [← one_sub_within_stdNormal (measurable_twoSubclass z) (twoSubclass_pos z),
    twoSubclass_one_sub_within] at h

/-- At the median split the small shift limit is `2 / π`. -/
theorem twoSubclass_tendsto_biasReduction_median :
    Tendsto (fun θ => biasReduction (fun i => ∫ x in twoSubclass 0 ⁻¹' {i}, stdNormalPDF x)
        (fun i => shiftedClassMean (twoSubclass 0 ⁻¹' {i}) 0)
        (fun i => shiftedClassMean (twoSubclass 0 ⁻¹' {i}) θ) 0 θ) (𝓝[≠] 0) (𝓝 (2 / π)) := by
  have h := twoSubclass_tendsto_biasReduction 0
  rwa [twoSubclass_reduction_median] at h

/-! ### Subclasses of equal probability -/

theorem measurableSet_cdf_lt (t : ℝ) : MeasurableSet {x | cdf (gaussianReal 0 1) x < t} :=
  measurableSet_lt continuous_cdf_stdNormal.measurable measurable_const

/-- `∫_{Φ(x) < t} φ = t` for `t ∈ [0, 1]`. -/
theorem measureReal_cdf_lt {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∫ x in {x | cdf (gaussianReal 0 1) x < t}, stdNormalPDF x = t := by
  rcases h0.eq_or_lt with rfl | h0
  · have : {x | cdf (gaussianReal 0 1) x < 0} = ∅ := by
      ext x
      simp [(NetworkMetaAnalysis.cdf_gaussianReal_mem_Ioo x).1.le]
    simp [this]
  rcases h1.eq_or_lt with rfl | h1
  · have : {x | cdf (gaussianReal 0 1) x < 1} = univ := by
      ext x
      simp [(NetworkMetaAnalysis.cdf_gaussianReal_mem_Ioo x).2]
    rw [this, setIntegral_univ, integral_stdNormalPDF]
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot (μ := gaussianReal 0 1)).eventually (gt_mem_nhds h0)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop (μ := gaussianReal 0 1)).eventually (lt_mem_nhds h1)).exists
  obtain ⟨q, hq⟩ := mem_range_of_exists_le_of_exists_ge continuous_cdf_stdNormal ⟨a, ha.le⟩
    ⟨b, hb.le⟩
  have : {x | cdf (gaussianReal 0 1) x < t} = Iio q := by
    ext x
    simp [← hq, NetworkMetaAnalysis.strictMono_cdf_gaussianReal.lt_iff_lt]
  rw [this, ← integral_Iic_eq_integral_Iio, setIntegral_Iic_stdNormalPDF, hq]

/-- The `n + 1` subclasses `{x | j ≤ (n + 1) Φ(x) < j + 1}`, `j ≤ n`. -/
noncomputable def equalSubclass (n : ℕ) (x : ℝ) : Fin (n + 1) :=
  ⟨min ⌊(n + 1 : ℝ) * cdf (gaussianReal 0 1) x⌋₊ n, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem equalSubclass_val (n : ℕ) (x : ℝ) :
    (equalSubclass n x : ℕ) = ⌊(n + 1 : ℝ) * cdf (gaussianReal 0 1) x⌋₊ := by
  refine min_eq_left (Nat.lt_succ_iff.1 ((Nat.floor_lt (by
    have := (NetworkMetaAnalysis.cdf_gaussianReal_mem_Ioo x).1
    positivity)).2 ?_))
  have := (NetworkMetaAnalysis.cdf_gaussianReal_mem_Ioo x).2
  push_cast
  nlinarith

theorem equalSubclass_preimage (n : ℕ) (j : Fin (n + 1)) :
    equalSubclass n ⁻¹' {j} = {x | cdf (gaussianReal 0 1) x < ((j : ℝ) + 1) / (n + 1)} \
      {x | cdf (gaussianReal 0 1) x < (j : ℝ) / (n + 1)} := by
  ext x
  have hΦ := (NetworkMetaAnalysis.cdf_gaussianReal_mem_Ioo x).1
  have hn : (0 : ℝ) < n + 1 := by positivity
  simp only [mem_preimage, mem_singleton_iff, Fin.ext_iff, equalSubclass_val, Set.mem_sdiff,
    mem_ofPred_eq, not_lt]
  rw [Nat.floor_eq_iff (by positivity), lt_div_iff₀ hn, div_le_iff₀ hn]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem measurable_equalSubclass (n : ℕ) : Measurable (equalSubclass n) :=
  measurable_to_countable' fun j => by
    rw [equalSubclass_preimage]
    exact (measurableSet_cdf_lt _).diff (measurableSet_cdf_lt _)

theorem monotone_equalSubclass (n : ℕ) : Monotone (equalSubclass n) := by
  intro x y hxy
  rw [Fin.le_iff_val_le_val, equalSubclass_val, equalSubclass_val]
  exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left
    (NetworkMetaAnalysis.strictMono_cdf_gaussianReal.monotone hxy) (by positivity))

theorem equalSubclass_ordConnected (n : ℕ) (j : Fin (n + 1)) :
    (equalSubclass n ⁻¹' {j}).OrdConnected :=
  ⟨fun _ ha _ hb _ hx => le_antisymm (hb ▸ monotone_equalSubclass n hx.2)
    (ha ▸ monotone_equalSubclass n hx.1)⟩

/-- Each subclass of `equalSubclass n` has probability `1 / (n + 1)`. -/
theorem setIntegral_equalSubclass (n : ℕ) (j : Fin (n + 1)) :
    ∫ x in equalSubclass n ⁻¹' {j}, stdNormalPDF x = 1 / ((n + 1 : ℕ) : ℝ) := by
  have hj : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 j.2
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [equalSubclass_preimage, setIntegral_sdiff (measurableSet_cdf_lt _)
      integrable_stdNormalPDF.integrableOn fun x hx => by
        simp only [mem_ofPred_eq] at hx ⊢
        exact hx.trans_le (by gcongr; linarith),
    measureReal_cdf_lt (by positivity) ((div_le_one hn).2 (by linarith)),
    measureReal_cdf_lt (by positivity) ((div_le_one hn).2 (by linarith))]
  push_cast
  field_simp
  ring

/-- **Equal subclasses.** The proportion `∑ Aᵢ² / Pᵢ` of the `n + 1` subclasses of equal
probability tends to `1` as `n → ∞`. -/
theorem tendsto_betweenMoment_equalSubclass :
    Tendsto (fun n : ℕ => betweenMoment (fun i => ∫ x in equalSubclass n ⁻¹' {i}, stdNormalPDF x)
      (fun i => ∫ x in equalSubclass n ⁻¹' {i}, x * stdNormalPDF x)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_lt_betweenMoment_equal hε
  refine ⟨K, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hK (n + 1) (by omega) (equalSubclass n) (measurable_equalSubclass n)
    (equalSubclass_ordConnected n) (setIntegral_equalSubclass n)
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

end Subclassification

end CausalInference
