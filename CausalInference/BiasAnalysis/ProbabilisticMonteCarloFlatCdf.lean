/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.ProbabilisticMonteCarlo

/-!
# A flat cdf at the quantile level: the empirical quantile does not converge

The continuity condition of `tendsto_ae_quantile_of_continuousAt` cannot be dropped. For the law
`μ = (δ₀ + δ₁) / 2` the cdf equals `1/2` on `[0, 1)`, so it is flat at the level `p = 1/2`: the
quantile function jumps from `0` to `1` at `1/2`. For an i.i.d. sample with law `μ` and an odd
number `n` of draws, the empirical median is `0` or `1`, each with probability `1/2`, by the
symmetry `x ↦ 1 - x` of `μ`. Hence the empirical `1/2` quantile converges neither in probability
nor almost surely to any constant.

## Main results

* `quantile_twoPoint_half`, `quantile_twoPoint_of_half_lt`, `not_continuousAt_quantile_twoPoint`:
  the quantile function is `0` at `1/2` and `1` on `(1/2, 1)`.
* `not_lt_cdf_twoPoint`: the upper strict crossing fails, `F(q + 1/2) = 1/2`.
* `measure_badSet_twoPoint`: for odd `n` and every `c`, a set of probability `1/2` on which, almost
  surely, the empirical median is at distance at least `1/2` from `c`.
* `not_tendstoInMeasure_quantile_twoPoint` and `not_tendsto_ae_quantile_twoPoint`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace CausalInference

namespace BiasAnalysis

namespace ProbabilisticMonteCarlo

open Distributions EmpiricalLaw

/-- The law `(δ₀ + δ₁) / 2` on `ℝ`. -/
noncomputable def twoPoint : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

instance : IsProbabilityMeasure twoPoint := by
  constructor
  simp only [twoPoint, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

lemma twoPoint_real_apply (s : Set ℝ) (hs : MeasurableSet s) :
    twoPoint.real s = (s.indicator 1 0 + s.indicator 1 1) / 2 := by
  simp only [measureReal_def, twoPoint, smul_apply, add_apply,
    Measure.dirac_apply' _ hs, smul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by by_cases h : (0 : ℝ) ∈ s <;> simp [h])
    (by by_cases h : (1 : ℝ) ∈ s <;> simp [h])]
  by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s <;> simp [h0, h1]
  ring

/-- The cdf of `(δ₀ + δ₁) / 2`. -/
lemma cdf_twoPoint (x : ℝ) :
    cdf twoPoint x = ((Iic x).indicator 1 0 + (Iic x).indicator 1 1) / 2 := by
  rw [cdf_eq_real, twoPoint_real_apply _ measurableSet_Iic]

lemma cdf_twoPoint_of_lt_zero {x : ℝ} (hx : x < 0) : cdf twoPoint x = 0 := by
  rw [cdf_twoPoint, Set.indicator_of_notMem (by simpa using hx),
    Set.indicator_of_notMem (by simp; linarith)]
  simp

lemma cdf_twoPoint_of_lt_one {x : ℝ} (hx : x < 1) : cdf twoPoint x ≤ 1 / 2 := by
  rw [cdf_twoPoint, Set.indicator_of_notMem (show (1 : ℝ) ∉ Iic x by simpa using hx)]
  have : (Iic x).indicator (1 : ℝ → ℝ) 0 ≤ 1 := Set.indicator_le_self' (fun _ _ ↦ zero_le_one) 0
  linarith

lemma cdf_twoPoint_zero : cdf twoPoint 0 = 1 / 2 := by
  rw [cdf_twoPoint, Set.indicator_of_mem (by simp), Set.indicator_of_notMem (by simp)]
  simp

lemma cdf_twoPoint_one : cdf twoPoint 1 = 1 := by
  rw [cdf_twoPoint, Set.indicator_of_mem (by simp), Set.indicator_of_mem (by simp)]
  norm_num

/-- The median of `(δ₀ + δ₁) / 2` is `0`. -/
theorem quantile_twoPoint_half : quantile twoPoint (1 / 2) = 0 := by
  have hu : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine le_antisymm ((quantile_le_iff hu 0).2 cdf_twoPoint_zero.ge) ?_
  refine le_of_forall_lt fun x hx ↦ ?_
  by_contra h
  have := (quantile_le_iff hu x).1 (not_lt.1 h)
  rw [cdf_twoPoint_of_lt_zero hx] at this
  norm_num at this

/-- Above the level `1/2` the quantile of `(δ₀ + δ₁) / 2` is `1`. -/
theorem quantile_twoPoint_of_half_lt {u : ℝ} (hu : u ∈ Ioo (1 / 2 : ℝ) 1) :
    quantile twoPoint u = 1 := by
  have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
  refine le_antisymm ((quantile_le_iff hu' 1).2 (by rw [cdf_twoPoint_one]; exact hu.2.le)) ?_
  refine le_of_forall_lt fun x hx ↦ ?_
  by_contra h
  have := (quantile_le_iff hu' x).1 (not_lt.1 h)
  linarith [cdf_twoPoint_of_lt_one hx, hu.1]

/-- **The quantile function of `(δ₀ + δ₁) / 2` is discontinuous at `1/2`.** -/
theorem not_continuousAt_quantile_twoPoint : ¬ ContinuousAt (quantile twoPoint) (1 / 2) := by
  intro hc
  have hev : ∀ᶠ u in 𝓝[>] (1 / 2 : ℝ), quantile twoPoint u < 1 / 2 ∧ u ∈ Ioo (1 / 2 : ℝ) 1 := by
    have h0 : ∀ᶠ y in 𝓝 (quantile twoPoint (1 / 2)), y < 1 / 2 := by
      rw [quantile_twoPoint_half]
      exact gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
    exact ((hc.mono_left nhdsWithin_le_nhds).eventually h0).and
      (Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num))
  obtain ⟨u, h1, h2⟩ := hev.exists
  rw [quantile_twoPoint_of_half_lt h2] at h1
  norm_num at h1

/-- **The upper strict crossing fails**: at the median `q = 0`, `F(q + 1/2) = 1/2`. -/
theorem not_lt_cdf_twoPoint :
    ¬ (1 / 2 : ℝ) < cdf twoPoint (quantile twoPoint (1 / 2) + 1 / 2) := by
  rw [quantile_twoPoint_half, zero_add]
  exact not_lt.2 (cdf_twoPoint_of_lt_one (by norm_num))

/-- `(δ₀ + δ₁) / 2` is symmetric under `x ↦ 1 - x`. -/
lemma map_one_sub_twoPoint : twoPoint.map (fun x ↦ 1 - x) = twoPoint := by
  have hm : Measurable fun x : ℝ ↦ 1 - x := measurable_const_sub 1
  rw [twoPoint, Measure.map_smul, Measure.map_add _ _ hm, Measure.map_dirac' hm,
    Measure.map_dirac' hm, sub_zero, sub_self, add_comm]
  exact hm.aemeasurable

/-! ### The empirical median of the two point law -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : ℕ → Ω → ℝ}

/-- The empirical cdf at `0` as a function of the first `n` draws. -/
noncomputable def cdfZero (n : ℕ) (v : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, (Iic (0 : ℝ)).indicator 1 (v i)

lemma measurable_cdfZero (n : ℕ) : Measurable (cdfZero n) :=
  (Finset.measurable_sum _ fun i _ ↦
    ((measurable_one.indicator measurableSet_Iic).comp (measurable_pi_apply i))).const_mul _

lemma cdfZero_ne_half {n : ℕ} (hn : Odd n) (v : Fin n → ℝ) : cdfZero n v ≠ 1 / 2 := by
  have hsum : ∑ i, (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (v i) =
      ((Finset.univ.filter fun i ↦ v i ≤ 0).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : v i ≤ 0 <;> simp [h]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.pos.ne'
  intro h
  rw [cdfZero, hsum, inv_mul_eq_div, div_eq_iff hn0] at h
  obtain ⟨m, hm⟩ := hn
  have hn' : (n : ℝ) = 2 * m + 1 := by rw [hm]; push_cast; ring
  rw [hn'] at h
  have : 2 * (Finset.univ.filter fun i ↦ v i ≤ 0).card = 2 * m + 1 := by
    exact_mod_cast (by linarith : (2 * (Finset.univ.filter fun i ↦ v i ≤ 0).card : ℝ) =
      2 * m + 1)
  omega

/-- The empirical cdf at `0` of the sample is `cdfZero` of its first `n` draws. -/
lemma cdf_empiricalMeasure_zero (n : ℕ) [NeZero n] (ω : Ω) :
    cdf (empiricalMeasure D n ω) 0 = cdfZero n fun i ↦ D i ω := by
  rw [cdf_eq_real, empiricalMeasure_real_apply D measurableSet_Iic, sampleMean, cdfZero,
    Fin.sum_univ_eq_sum_range (fun i ↦ (Iic (0 : ℝ)).indicator 1 (D i ω)) n]

/-- On the draws with values in `{0, 1}`, flipping each draw replaces the empirical cdf at `0`
by its complement. -/
lemma cdfZero_one_sub {n : ℕ} (hn : n ≠ 0) {v : Fin n → ℝ} (hv : ∀ i, v i = 0 ∨ v i = 1) :
    cdfZero n (fun i ↦ 1 - v i) = 1 - cdfZero n v := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have key : ∀ i, (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (1 - v i) =
      1 - (Iic (0 : ℝ)).indicator 1 (v i) := by
    intro i
    rcases hv i with h | h <;> simp [h]
  simp only [cdfZero, key, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

omit [IsProbabilityMeasure P] in
/-- Draws of the two point law lie in `{0, 1}` almost surely. -/
lemma ae_mem_zero_one (hD : IsIIDSample D P) (hlaw : HasLaw (D 0) twoPoint P) :
    ∀ᵐ ω ∂P, ∀ i, D i ω = 0 ∨ D i ω = 1 := by
  rw [ae_all_iff]
  intro i
  have hi : HasLaw (D i) twoPoint P :=
    ⟨hD.aemeasurable i, by rw [(hD.ident i).map_eq, hlaw.map_eq]⟩
  have hS : MeasurableSet ({0, 1} : Set ℝ) := (measurableSet_singleton (1 : ℝ)).insert 0
  have h1 : twoPoint ({0, 1} : Set ℝ)ᶜ = 0 := by
    simp [twoPoint, Measure.dirac_apply' _ hS.compl]
  have h2 := hi.ae_iff (p := fun x ↦ x ∈ ({0, 1} : Set ℝ)) (measurableSet_setOfPred.1 hS)
  simp only [mem_insert_iff, mem_singleton_iff] at h2
  exact h2.2 (by rw [ae_iff]; simpa [Set.compl_def] using h1)

/-- The joint law of the first `n` draws of an i.i.d. sample. -/
lemma map_vector_eq_pi {D : ℕ → Ω → ℝ} (hD : IsIIDSample D P) {ν : Measure ℝ}
    (hlaw : HasLaw (D 0) ν P) (n : ℕ) :
    P.map (fun ω (i : Fin n) ↦ D i ω) = Measure.pi fun _ : Fin n ↦ ν := by
  have hind : iIndepFun (fun (i : Fin n) ω ↦ D i ω) P := hD.indep.precomp Fin.val_injective
  rw [(iIndepFun_iff_map_fun_eq_pi_map (f := fun (i : Fin n) ω ↦ D i ω)
    fun i ↦ hD.aemeasurable i).1 hind]
  congr 1
  funext i
  rw [(hD.ident i).map_eq, hlaw.map_eq]

/-- For an odd number of draws the empirical cdf at `0` exceeds `1/2` with probability `1/2`. -/
lemma measure_cdfZero_gt (hD : IsIIDSample D P) (hlaw : HasLaw (D 0) twoPoint P) {n : ℕ}
    (hn : Odd n) :
    P {ω | 1 / 2 < cdfZero n fun i ↦ D i ω} = 2⁻¹ ∧
      P {ω | cdfZero n (fun i ↦ D i ω) < 1 / 2} = 2⁻¹ := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  set V : Ω → Fin n → ℝ := fun ω i ↦ D i ω
  have hV : AEMeasurable V P := AEMeasurable.of_eval fun i ↦ hD.aemeasurable i
  have hflip : IsIIDSample (fun i ω ↦ 1 - D i ω) P := hD.comp (measurable_const_sub 1)
  have hlaw' : HasLaw (fun ω ↦ 1 - D 0 ω) twoPoint P := by
    rw [← map_one_sub_twoPoint]
    exact HasLaw.comp ⟨(measurable_const_sub 1).aemeasurable, rfl⟩ hlaw
  have hV' : AEMeasurable (fun ω (i : Fin n) ↦ 1 - D i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hD.aemeasurable i).const_sub 1
  have hS : MeasurableSet {v : Fin n → ℝ | 1 / 2 < cdfZero n v} :=
    measurableSet_lt measurable_const (measurable_cdfZero n)
  have hT : MeasurableSet {v : Fin n → ℝ | cdfZero n v < 1 / 2} :=
    measurableSet_lt (measurable_cdfZero n) measurable_const
  -- equal joint laws of the sample and the flipped sample
  have heq : P {ω | 1 / 2 < cdfZero n fun i ↦ 1 - D i ω} = P {ω | 1 / 2 < cdfZero n (V ω)} := by
    have h1 := map_vector_eq_pi hD hlaw n
    have h2 := map_vector_eq_pi hflip hlaw' n
    rw [← h2] at h1
    have e1 := Measure.map_apply_of_aemeasurable hV hS
    have e2 := Measure.map_apply_of_aemeasurable hV' hS
    rw [← h1] at e2
    exact e2.symm.trans e1
  -- on `{0, 1}` valued draws, flipping complements the cdf
  have hae : {ω | 1 / 2 < cdfZero n fun i ↦ 1 - D i ω} =ᵐ[P]
      {ω | cdfZero n (V ω) < 1 / 2} := by
    filter_upwards [ae_mem_zero_one hD hlaw] with ω hω
    rw [cdfZero_one_sub hn0 fun i ↦ hω i]
    constructor <;> intro h <;> linarith
  have hsame : P {ω | cdfZero n (V ω) < 1 / 2} = P {ω | 1 / 2 < cdfZero n (V ω)} := by
    rw [← measure_congr hae, heq]
  -- the two events partition the sample space
  have hmS : NullMeasurableSet {ω | 1 / 2 < cdfZero n (V ω)} P :=
    nullMeasurableSet_lt aemeasurable_const ((measurable_cdfZero n).comp_aemeasurable hV)
  have hcompl : {ω | cdfZero n (V ω) < 1 / 2} = {ω | 1 / 2 < cdfZero n (V ω)}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, not_lt]
    exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (cdfZero_ne_half hn _)⟩
  have hsum := measure_add_measure_compl₀ hmS (μ := P)
  rw [measure_univ, ← hcompl, hsame] at hsum
  have hhalf : P {ω | 1 / 2 < cdfZero n (V ω)} = 2⁻¹ :=
    ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm, two_mul]; exact hsum)
  exact ⟨hhalf, hsame.trans hhalf⟩

/-- If at least half of the draws are `0`, the empirical median is at most `0`. -/
lemma quantile_empiricalMeasure_le_zero {n : ℕ} (hn : n ≠ 0) {ω : Ω}
    (h : 1 / 2 ≤ cdfZero n fun i ↦ D i ω) : quantile (empiricalMeasure D n ω) (1 / 2) ≤ 0 := by
  have : NeZero n := ⟨hn⟩
  rw [quantile_le_iff ⟨by norm_num, by norm_num⟩, cdf_empiricalMeasure_zero]
  exact h

/-- If fewer than half of the draws are `0` and all draws lie in `{0, 1}`, the empirical median
is at least `1`. -/
lemma one_le_quantile_empiricalMeasure {n : ℕ} (hn : n ≠ 0) {ω : Ω}
    (hω : ∀ i, D i ω = 0 ∨ D i ω = 1) (h : cdfZero n (fun i ↦ D i ω) < 1 / 2) :
    1 ≤ quantile (empiricalMeasure D n ω) (1 / 2) := by
  have : NeZero n := ⟨hn⟩
  refine le_of_forall_lt fun x hx ↦ ?_
  by_contra hq
  have hc := (quantile_le_iff ⟨by norm_num, by norm_num⟩ x).1 (not_lt.1 hq)
  have hle : cdf (empiricalMeasure D n ω) x ≤ cdf (empiricalMeasure D n ω) 0 := by
    rcases le_total x 0 with hx0 | hx0
    · exact (cdf _).mono hx0
    · refine le_of_eq ?_
      rw [cdf_eq_real, cdf_eq_real, empiricalMeasure_real_apply D measurableSet_Iic,
        empiricalMeasure_real_apply D measurableSet_Iic, sampleMean, sampleMean]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hω i with h' | h' <;> rw [h'] <;> simp [hx0, not_le.2 hx]
  rw [cdf_empiricalMeasure_zero] at hle
  linarith

/-- **A set of probability `1/2` where the empirical median is far from `c`.** For an i.i.d.
sample with law `(δ₀ + δ₁) / 2`, an odd number `n` of draws and every `c ∈ ℝ`, there is a null
measurable set of probability `1/2` on which, almost surely, the empirical median of the first `n`
draws is at distance at least `1/2` from `c`. -/
theorem measure_badSet_twoPoint (hD : IsIIDSample D P) (hlaw : HasLaw (D 0) twoPoint P)
    {n : ℕ} (hn : Odd n) (c : ℝ) :
    ∃ E : Set Ω, NullMeasurableSet E P ∧ P E = 2⁻¹ ∧
      ∀ᵐ ω ∂P, ω ∈ E → 1 / 2 ≤ |quantile (empiricalMeasure D n ω) (1 / 2) - c| := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hV : AEMeasurable (fun ω (i : Fin n) ↦ D i ω) P :=
    AEMeasurable.of_eval fun i ↦ hD.aemeasurable i
  have hf := (measurable_cdfZero n).comp_aemeasurable hV
  obtain ⟨hgt, hlt⟩ := measure_cdfZero_gt hD hlaw hn
  rcases le_or_gt (1 / 2) c with hc | hc
  · refine ⟨{ω | 1 / 2 < cdfZero n fun i ↦ D i ω},
      nullMeasurableSet_lt aemeasurable_const hf, hgt, ae_of_all _ fun ω hω ↦ ?_⟩
    have := quantile_empiricalMeasure_le_zero hn0 (le_of_lt hω)
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · refine ⟨{ω | cdfZero n (fun i ↦ D i ω) < 1 / 2},
      nullMeasurableSet_lt hf aemeasurable_const, hlt, ?_⟩
    filter_upwards [ae_mem_zero_one hD hlaw] with ω hω hE
    have := one_le_quantile_empiricalMeasure hn0 hω hE
    exact le_trans (by linarith) (le_abs_self _)

/-- **No convergence in probability.** For an i.i.d. sample with law `(δ₀ + δ₁) / 2`, the empirical
`1/2` quantile does not converge in probability to any constant `c`. -/
theorem not_tendstoInMeasure_quantile_twoPoint (hD : IsIIDSample D P)
    (hlaw : HasLaw (D 0) twoPoint P) (c : ℝ) :
    ¬ TendstoInMeasure P (fun n ω ↦ quantile (empiricalMeasure D n ω) (1 / 2)) atTop
      (fun _ ↦ c) := by
  intro h
  rw [tendstoInMeasure_iff_norm] at h
  have h1 := (h (1 / 2) (by norm_num)).comp (show Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop
    from tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
  have hge : ∀ m : ℕ, (2⁻¹ : ℝ≥0∞) ≤ P {ω | 1 / 2 ≤
      ‖quantile (empiricalMeasure D (2 * m + 1) ω) (1 / 2) - c‖} := by
    intro m
    obtain ⟨E, -, hE, hbad⟩ := measure_badSet_twoPoint hD hlaw (odd_two_mul_add_one m) c
    rw [← hE]
    refine measure_mono_ae ?_
    filter_upwards [hbad] with ω hω hmem
    simpa [Real.norm_eq_abs] using hω hmem
  have := ge_of_tendsto h1 (Eventually.of_forall hge)
  simp at this

/-- **No almost sure convergence.** For an i.i.d. sample with law `(δ₀ + δ₁) / 2`, the empirical
`1/2` quantile does not converge almost surely to any constant `c`. -/
theorem not_tendsto_ae_quantile_twoPoint (hD : IsIIDSample D P)
    (hlaw : HasLaw (D 0) twoPoint P) (c : ℝ) :
    ¬ ∀ᵐ ω ∂P, Tendsto (fun n ↦ quantile (empiricalMeasure D n ω) (1 / 2)) atTop (𝓝 c) := by
  intro h
  set A : ℕ → Set Ω := fun N ↦
    {ω | ∀ n ≥ N, |quantile (empiricalMeasure D n ω) (1 / 2) - c| < 1 / 2}
  have hmono : Monotone A := fun N M hNM ω hω n hn ↦ hω n (hNM.trans hn)
  have hnull : P (⋃ N, A N)ᶜ = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h)
    intro ω hω
    simp only [mem_compl_iff, mem_iUnion, not_exists] at hω
    simp only [mem_ofPred_eq]
    intro ht
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 ht) (1 / 2) (by norm_num)
    exact hω N fun n hn ↦ by simpa [Real.dist_eq] using hN n hn
  have hone : 1 ≤ P (⋃ N, A N) := by
    calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
      _ ≤ P (⋃ N, A N) + P (⋃ N, A N)ᶜ := by
          rw [← union_compl_self (⋃ N, A N)]; exact measure_union_le _ _
      _ = P (⋃ N, A N) := by rw [hnull, add_zero]
  have hle : ∀ N, P (A N) ≤ 2⁻¹ := by
    intro N
    obtain ⟨E, hEm, hE, hbad⟩ := measure_badSet_twoPoint hD hlaw (odd_two_mul_add_one N) c
    have h0 : P (E ∩ A N) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hbad)
      rintro ω ⟨hωE, hωA⟩
      simp only [mem_ofPred_eq, not_imp, not_le]
      exact ⟨hωE, hωA (2 * N + 1) (by omega)⟩
    calc P (A N) ≤ P Eᶜ + P (E ∩ A N) := by
          refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
          by_cases hωE : ω ∈ E
          · exact Or.inr ⟨hωE, hω⟩
          · exact Or.inl hωE
      _ = 2⁻¹ := by
          rw [h0, add_zero, prob_compl_eq_one_sub₀ hEm, hE, ENNReal.one_sub_inv_two]
  rw [hmono.measure_iUnion] at hone
  have := hone.trans (iSup_le hle)
  norm_num at this

end ProbabilisticMonteCarlo

end BiasAnalysis

end CausalInference
