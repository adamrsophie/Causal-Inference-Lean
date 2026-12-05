/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.SimulationPerformanceCoverageNormal
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fixed width coverage examples

## Main definitions and results

* `fixedWidthSkewLaw` mixes a uniform draw on the unit interval and a point mass at three halves.
* `hasDerivAt_fixedWidthPopulationCoverage_skew` computes a negative coverage derivative.
* `tendstoInMeasure_fixedWidthCoverage_increment_skew` gives a negligible centered increment
  at the sample mean for this mixture.
* `fixedWidthCoverage_pointMass_limit` gives the linear representation and a point mass limit
  for constant estimates.
* `fixedWidthCoverage_gaussian_unit_limit` gives the limit for standard Gaussian estimates
  with half width one and the exact variance limit at half width zero.
* `fixedWidthCoverage_skew_limit` computes the three variance terms for the mixture and shows
  that the limiting variance exceeds the binomial term.

## References

* T. P. Morris, I. R. White and M. J. Crowther (2019), *Using simulation studies to evaluate
  statistical methods*, Statistics in Medicine 38, 2074 to 2102, Table 6 (coverage estimand).
-/

@[expose] public section

namespace CausalInference.SimulationPerformance

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

/-- An equal mixture of the uniform law on `[0, 1]` and a point mass at `3 / 2`. -/
noncomputable def fixedWidthSkewLaw : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (volume.restrict (Icc 0 1) + Measure.dirac (3 / 2))

instance : IsProbabilityMeasure fixedWidthSkewLaw := by
  constructor
  have h : ((volume.restrict (Icc 0 1) + Measure.dirac (3 / 2)) : Measure ℝ) univ = 2 := by
    norm_num [add_apply, Measure.restrict_apply, Real.volume_Icc]
  rw [fixedWidthSkewLaw, smul_apply, h, smul_eq_mul, ENNReal.inv_mul_cancel]
  · norm_num
  · exact ENNReal.ofNat_ne_top

private theorem skew_cdf_left {x : ℝ} (hx : x ∈ Ioo 0 1) :
    cdf fixedWidthSkewLaw x = x / 2 := by
  have hset : Iic x ∩ Icc 0 1 = Icc 0 x := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨hy, hy0, _⟩
      exact ⟨hy0, hy⟩
    · exact fun hy ↦ ⟨hy.2, hy.1, hy.2.trans hx.2.le⟩
  rw [cdf_eq_real, fixedWidthSkewLaw, measureReal_ennreal_smul_apply, measureReal_def,
    add_apply, Measure.restrict_apply measurableSet_Iic,
    hset, Real.volume_Icc, Measure.dirac_apply' _ measurableSet_Iic,
    indicator_of_notMem (show (3 / 2 : ℝ) ∉ Iic x from not_le.2 (by linarith [hx.2]))]
  simp [ENNReal.toReal_ofReal hx.1.le, div_eq_mul_inv, mul_comm]

private theorem skew_cdf_right {x : ℝ} (hx : x ∈ Ioo 1 (3 / 2)) :
    cdf fixedWidthSkewLaw x = 1 / 2 := by
  have hset : Iic x ∩ Icc 0 1 = Icc 0 1 :=
    inter_eq_right.2 fun _ hy ↦ hy.2.trans hx.1.le
  rw [cdf_eq_real, fixedWidthSkewLaw, measureReal_ennreal_smul_apply, measureReal_def,
    add_apply, Measure.restrict_apply measurableSet_Iic,
    hset, Real.volume_Icc, Measure.dirac_apply' _ measurableSet_Iic,
    indicator_of_notMem (show (3 / 2 : ℝ) ∉ Iic x from not_le.2 hx.2)]
  norm_num [div_eq_mul_inv]

private theorem skew_mean : fixedWidthSkewLaw[fun x ↦ x] = 1 := by
  have hv : IntegrableOn (fun x : ℝ ↦ x) (Icc 0 1) volume :=
    continuous_id.continuousOn.integrableOn_compact isCompact_Icc
  have hd : Integrable (fun x : ℝ ↦ x) (Measure.dirac (3 / 2)) := integrable_dirac (by simp)
  rw [fixedWidthSkewLaw, integral_smul_measure, integral_add_measure hv hd, integral_dirac,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

private theorem skew_slopes :
    HasDerivAt (cdf fixedWidthSkewLaw) (1 / 2) (1 - 1 / 4) ∧
    HasDerivAt (cdf fixedWidthSkewLaw) 0 (1 + 1 / 4) := by
  constructor
  · refine (by simpa using (hasDerivAt_id (1 - 1 / 4 : ℝ)).div_const 2 :
      HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) (1 - 1 / 4)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 - 1 / 4 by norm_num)
      (show (1 : ℝ) - 1 / 4 < 1 by norm_num)] with x hx
    exact skew_cdf_left hx
  · refine (hasDerivAt_const (1 + 1 / 4 : ℝ) (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (1 : ℝ) < 1 + 1 / 4 by norm_num)
      (show (1 : ℝ) + 1 / 4 < 3 / 2 by norm_num)] with x hx
    exact skew_cdf_right hx

/-- At the mean of the mixture and half width one quarter, shifting right decreases coverage
to first order. -/
theorem hasDerivAt_fixedWidthPopulationCoverage_skew :
    HasDerivAt (fixedWidthPopulationCoverage fixedWidthSkewLaw
      (fixedWidthSkewLaw[fun x ↦ x]) (1 / 4)) (-1 / 2) 0 := by
  rw [skew_mean]
  convert hasDerivAt_fixedWidthPopulationCoverage fixedWidthSkewLaw (by norm_num)
    skew_slopes.1 skew_slopes.2 using 1
  ring

/-- The mixture has a finite second moment. -/
private theorem skew_memLp : MemLp (fun x : ℝ ↦ x) 2 fixedWidthSkewLaw := by
  rw [fixedWidthSkewLaw]
  refine (memLp_add_measure.2 ⟨?_, memLp_dirac (by simp)⟩).smul_measure (by finiteness)
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Icc (a := 0) (b := 1))] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private theorem skew_sample_mean (hlaw : HasLaw (T 0) fixedWidthSkewLaw P) : P[T 0] = 1 := by
  rw [hlaw.integral_eq]
  exact skew_mean

/-- The empirical coverage increment centered by the two mixture probabilities vanishes at the
root sample size scale for i.i.d. estimates with the mixture law. -/
theorem tendstoInMeasure_fixedWidthCoverage_increment_skew :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (T : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsIIDSample T P ∧ (∀ i, HasLaw (T i) fixedWidthSkewLaw P) ∧
      TendstoInMeasure P (fun (n : ℕ) ω ↦ √(n : ℝ) *
        ((fixedWidthBiasElimCoverage (1 / 4) T n ω -
          fixedWidthPopulationCoverage fixedWidthSkewLaw 1 (1 / 4) (sampleMean id T n ω - 1)) -
          (rejectionRate (Icc (1 - 1 / 4) (1 + 1 / 4)) T n ω -
            fixedWidthPopulationCoverage fixedWidthSkewLaw 1 (1 / 4) 0))) atTop 0 := by
  obtain ⟨Ω, _, P, T, hP, -, hT, hlaws⟩ := exists_isIIDSample fixedWidthSkewLaw
  let := hP
  refine ⟨Ω, inferInstance, P, T, hP, hT, hlaws, ?_⟩
  have hlaw := hlaws 0
  have hm := skew_sample_mean hlaw
  have hlo : HasDerivAt (cdf (P.map (T 0))) (1 / 2) (P[T 0] - 1 / 4) := by
    rw [hlaw.map_eq, hm]
    exact skew_slopes.1
  have hhi : HasDerivAt (cdf (P.map (T 0))) 0 (P[T 0] + 1 / 4) := by
    rw [hlaw.map_eq, hm]
    exact skew_slopes.2
  simpa only [hlaw.map_eq, hm] using tendstoInMeasure_fixedWidthCoverage_increment hT
    (hlaw.memLp skew_memLp) (by norm_num) hlo hhi

/-- For constant estimates equal to three and half width one, the coverage is one at the
population mean and the centered limit distribution is a point mass at zero. -/
theorem fixedWidthCoverage_pointMass_limit :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (T : ℕ → Ω → ℝ),
      ∃ _ : IsProbabilityMeasure P, IsIIDSample T P ∧
        (∀ i, HasLaw (T i) (Measure.dirac 3) P) ∧
        IsAsymptoticallyLinear (fixedWidthBiasElimCoverage 1 T) 1
          (fun x ↦ (Icc 2 4).indicator (1 : ℝ → ℝ) x - 1) T P ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) *
          (fixedWidthBiasElimCoverage 1 T n ω - 1)) atTop id (fun _ ↦ P) (Measure.dirac 0) := by
  obtain ⟨Ω, _, P, T, hP, -, hT, hlaw⟩ := exists_isIIDSample (Measure.dirac (3 : ℝ))
  let := hP
  have hm : P[T 0] = 3 := by rw [(hlaw 0).integral_eq, integral_dirac]
  have hlo : HasDerivAt (cdf (P.map (T 0))) 0 (P[T 0] - 1) := by
    rw [(hlaw 0).map_eq, hm, show (3 : ℝ) - 1 = 2 by norm_num]
    refine (hasDerivAt_const (2 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show (2 : ℝ) < 3 by norm_num)] with x hx
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    simp [not_le.2 (mem_Iio.1 hx)]
  have hhi : HasDerivAt (cdf (P.map (T 0))) 0 (P[T 0] + 1) := by
    rw [(hlaw 0).map_eq, hm, show (3 : ℝ) + 1 = 4 by norm_num]
    refine (hasDerivAt_const (4 : ℝ) (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (3 : ℝ) < 4 by norm_num)] with x hx
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    simp [(mem_Ioi.1 hx).le]
  have hq : fixedWidthPopulationCoverage (P.map (T 0)) (P[T 0]) 1 0 = 1 := by
    rw [(hlaw 0).map_eq, hm, fixedWidthPopulationCoverage, add_zero, add_zero,
      measureReal_def, Measure.dirac_apply' _ measurableSet_Icc]
    norm_num
  have h2 : MemLp (T 0) 2 P := (hlaw 0).memLp (memLp_dirac (by simp))
  have hlin := isAsymptoticallyLinear_fixedWidthBiasElimCoverage hT h2 (by norm_num) hlo hhi
  have hclt := tendstoInDistribution_fixedWidthBiasElimCoverage hT h2 (by norm_num) hlo hhi
  have hv : fixedWidthCoverageAsymptoticVariance P T 1 (0 - 0) = 0 := by
    simp [fixedWidthCoverageAsymptoticVariance, hq]
  refine ⟨Ω, inferInstance, P, T, hP, hT, hlaw, ?_, ?_⟩
  · dsimp only at hlin
    rw [hq] at hlin
    norm_num [hm] at hlin ⊢
    exact hlin
  · rw [hv] at hclt
    have h := hclt.2.1
    simpa only [hq, Real.toNNReal_zero, gaussianReal_zero_var] using h

/-- Standard Gaussian estimates and half width one give population coverage
`Φ(1) - Φ(-1)` and the binomial limiting variance. The scaled exact variance tends to zero
at half width zero. -/
theorem fixedWidthCoverage_gaussian_unit_limit :
    let q := cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (-1)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (T : ℕ → Ω → ℝ),
      ∃ _ : IsProbabilityMeasure P, IsIIDSample T P ∧
        (∀ i, HasLaw (T i) (gaussianReal 0 1) P) ∧
        fixedWidthPopulationCoverage (P.map (T 0)) 0 1 0 = q ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) *
          (fixedWidthBiasElimCoverage 1 T n ω - q)) atTop id (fun _ ↦ P)
          (gaussianReal 0 (q * (1 - q)).toNNReal) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) * Var[fixedWidthBiasElimCoverage 0 T n; P]) atTop (𝓝 0) := by
  intro q
  obtain ⟨Ω, _, P, T, hP, -, hT, hlaw⟩ := exists_isIIDSample (gaussianReal 0 1)
  let := hP
  have hm : P[T 0] = 0 := by rw [(hlaw 0).integral_eq, integral_id_gaussianReal]
  have h := fixedWidthBiasElimCoverage_gaussian_limit hT (by norm_num) (hlaw 0)
    (w := 1) (by norm_num)
  refine ⟨Ω, inferInstance, P, T, hP, hT, hlaw, ?_, ?_, ?_⟩
  · simpa [hm, q] using h.1
  · simpa [q] using h.2
  · exact tendsto_scaled_variance_fixedWidthBiasElimCoverage_gaussian_zero hT
      (by norm_num) (hlaw 0)

private theorem skew_restrict_coverage :
    fixedWidthSkewLaw.restrict (Icc (1 - 1 / 4) (1 + 1 / 4)) =
      (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (3 / 4) 1 : Set ℝ) := by
  let A := Icc (1 - 1 / 4 : ℝ) (1 + 1 / 4)
  have hA : MeasurableSet A := measurableSet_Icc
  have hI : A ∩ Icc 0 1 = Icc (3 / 4) 1 := by
    ext x
    simp only [A, mem_inter_iff, mem_Icc]
    constructor
    · rintro ⟨⟨h₁, _⟩, ⟨_, h₂⟩⟩
      exact ⟨by linarith, h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, h₂⟩⟩
  have hD : (Measure.dirac (3 / 2 : ℝ)).restrict A = 0 := by
    rw [Measure.restrict_eq_zero, Measure.dirac_apply' _ hA]
    norm_num [A]
  change fixedWidthSkewLaw.restrict A = _
  rw [fixedWidthSkewLaw, Measure.restrict_smul, Measure.restrict_add,
    Measure.restrict_restrict hA, hI, hD, add_zero]

private theorem skew_population_coverage :
    fixedWidthPopulationCoverage fixedWidthSkewLaw 1 (1 / 4) 0 = 1 / 8 := by
  rw [fixedWidthPopulationCoverage, add_zero, add_zero, ← measureReal_restrict_apply_univ,
    skew_restrict_coverage, measureReal_ennreal_smul_apply, measureReal_restrict_apply_univ,
    measureReal_def, Real.volume_Icc]
  norm_num

private theorem skew_variance : Var[id; fixedWidthSkewLaw] = 7 / 24 := by
  have hm : fixedWidthSkewLaw[id] = 1 := skew_mean
  have hV : Integrable (fun x : ℝ ↦ x ^ 2) (volume.restrict (Icc 0 1)) :=
    (continuous_id.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hD : Integrable (fun x : ℝ ↦ x ^ 2) (Measure.dirac (3 / 2)) :=
    integrable_dirac (by simp)
  rw [variance_eq_sub (X := id) skew_memLp, hm]
  simp only [Pi.pow_apply, id_eq]
  rw [fixedWidthSkewLaw, integral_smul_measure, integral_add_measure hV hD, integral_dirac,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  norm_num

private theorem skew_covariance :
    cov[(Icc (1 - 1 / 4) (1 + 1 / 4)).indicator (1 : ℝ → ℝ), id; fixedWidthSkewLaw] =
      -1 / 64 := by
  let A := Icc (1 - 1 / 4 : ℝ) (1 + 1 / 4)
  let I := A.indicator (1 : ℝ → ℝ)
  have hA : MeasurableSet A := measurableSet_Icc
  have hI : MemLp I 2 fixedWidthSkewLaw := by
    refine MemLp.of_bound (measurable_one.indicator hA).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ A <;> simp [I, hx]
  have he : I * id = A.indicator id := by
    funext x
    by_cases hx : x ∈ A <;> simp [I, hx]
  have hId : fixedWidthSkewLaw[id] = 1 := skew_mean
  have hq : fixedWidthSkewLaw.real A = 1 / 8 := by
    simpa only [fixedWidthPopulationCoverage, add_zero, A] using skew_population_coverage
  change cov[I, id; fixedWidthSkewLaw] = _
  rw [covariance_eq_sub hI (show MemLp id 2 fixedWidthSkewLaw from skew_memLp), he,
    integral_indicator hA, hId, integral_indicator_one hA, hq]
  rw [show fixedWidthSkewLaw.restrict A =
    (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (3 / 4) 1 : Set ℝ) from skew_restrict_coverage]
  rw [integral_smul_measure]
  simp only [id_eq, smul_eq_mul]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (3 / 4 : ℝ) ≤ 1 by norm_num), integral_id]
  norm_num

/-- For half width one quarter, the mixture has population coverage one eighth and the rightward
shift slope is negative one half. The binomial, mean shift and covariance contributions are
`7 / 64`, `7 / 96` and `1 / 64`. The limiting variance is `19 / 96`. -/
theorem fixedWidthCoverage_skew_limit :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (T : ℕ → Ω → ℝ),
      ∃ _ : IsProbabilityMeasure P, IsIIDSample T P ∧
        (∀ i, HasLaw (T i) fixedWidthSkewLaw P) ∧
        let μ := P[T 0]
        let G := fixedWidthPopulationCoverage (P.map (T 0)) μ (1 / 4)
        let q := G 0
        let I := (Icc (μ - 1 / 4) (μ + 1 / 4)).indicator (1 : ℝ → ℝ)
        let g : ℝ := -1 / 2
        let v := fixedWidthCoverageAsymptoticVariance P T (1 / 4) g
        μ = 1 ∧ q = 1 / 8 ∧ HasDerivAt G g 0 ∧
          Var[T 0; P] = 7 / 24 ∧ cov[I ∘ T 0, T 0; P] = -1 / 64 ∧
          q * (1 - q) = 7 / 64 ∧ g ^ 2 * Var[T 0; P] = 7 / 96 ∧
          2 * g * cov[I ∘ T 0, T 0; P] = 1 / 64 ∧ v = 19 / 96 ∧ q * (1 - q) < v ∧
          TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) *
            (fixedWidthBiasElimCoverage (1 / 4) T n ω - q)) atTop id (fun _ ↦ P)
            (gaussianReal 0 (19 / 96 : ℝ).toNNReal) := by
  obtain ⟨Ω, _, P, T, hP, -, hT, hlaws⟩ := exists_isIIDSample fixedWidthSkewLaw
  let := hP
  let μ := P[T 0]
  let G := fixedWidthPopulationCoverage (P.map (T 0)) μ (1 / 4)
  let I := (Icc (μ - 1 / 4) (μ + 1 / 4)).indicator (1 : ℝ → ℝ)
  let g : ℝ := -1 / 2
  let v := fixedWidthCoverageAsymptoticVariance P T (1 / 4) g
  have hlaw := hlaws 0
  have hm : μ = 1 := skew_sample_mean hlaw
  have hq : G 0 = 1 / 8 := by
    dsimp only [G]
    rw [hlaw.map_eq, hm, skew_population_coverage]
  have hd : HasDerivAt G g 0 := by
    dsimp only [G, g]
    rw [hlaw.map_eq, hm]
    have h := hasDerivAt_fixedWidthPopulationCoverage_skew
    rwa [skew_mean] at h
  have hvar : Var[T 0; P] = 7 / 24 := hlaw.variance_eq.trans skew_variance
  have hcov : cov[I ∘ T 0, T 0; P] = -1 / 64 := by
    have hI : Measurable I := measurable_one.indicator measurableSet_Icc
    change cov[I ∘ T 0, id ∘ T 0; P] = _
    rw [hlaw.covariance_comp hI.aemeasurable aemeasurable_id]
    simpa only [I, hm] using skew_covariance
  have hv : v = 19 / 96 := by
    change G 0 * (1 - G 0) + g ^ 2 * Var[T 0; P] + 2 * g * cov[I ∘ T 0, T 0; P] = _
    rw [hq, hvar, hcov]
    norm_num [g]
  have hlo : HasDerivAt (cdf (P.map (T 0))) (1 / 2) (μ - 1 / 4) := by
    rw [hlaw.map_eq, hm]
    exact skew_slopes.1
  have hhi : HasDerivAt (cdf (P.map (T 0))) 0 (μ + 1 / 4) := by
    rw [hlaw.map_eq, hm]
    exact skew_slopes.2
  refine ⟨Ω, inferInstance, P, T, hP, hT, hlaws, hm, hq, hd, hvar, hcov, ?_, ?_, ?_,
    hv, ?_, ?_⟩
  · change G 0 * (1 - G 0) = _
    norm_num [hq]
  · norm_num [hvar]
  · change 2 * g * cov[I ∘ T 0, T 0; P] = _
    norm_num [g, hcov]
  · change G 0 * (1 - G 0) < v
    norm_num [hq, hv]
  · have h := (tendstoInDistribution_fixedWidthBiasElimCoverage hT (hlaw.memLp skew_memLp)
      (by norm_num) hlo hhi).2.1
    have hg : (0 : ℝ) - 1 / 2 = g := by norm_num [g]
    rw [hg] at h
    change TendstoInDistribution _ atTop id (fun _ ↦ P) (gaussianReal 0 v.toNNReal) at h
    rwa [hv] at h

end CausalInference.SimulationPerformance
