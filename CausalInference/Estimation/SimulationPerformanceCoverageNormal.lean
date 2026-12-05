/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.SimulationPerformanceCoverageLimit
public import CausalInference.Estimation.DeltaMethod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local behavior of fixed width bias eliminated coverage

## Main definitions and results

* `fixedWidthPopulationCoverage` is the probability of coverage at a shifted center.
* `hasDerivAt_fixedWidthPopulationCoverage` gives the derivative as the upper endpoint slope
  minus the lower endpoint slope.
* `tendstoInMeasure_fixedWidthCoverage_increment` controls the centered empirical increment
  caused by replacing the population mean with the sample mean.
* `fixedWidthCoverageAsymptoticVariance` is the variance incorporating the estimated center.
* `isAsymptoticallyLinear_fixedWidthBiasElimCoverage` identifies the influence function.
* `tendstoInDistribution_fixedWidthBiasElimCoverage` gives the Gaussian limit, including
  the point mass when the variance is zero.
* `fixedWidthBiasElimCoverage_symmetric_limit` gives zero shift slope and the binomial variance
  for a symmetric law.
* `fixedWidthBiasElimCoverage_gaussian_limit` identifies the population coverage in standard
  Gaussian units and gives the corresponding limit law.
* `tendsto_scaled_variance_fixedWidthBiasElimCoverage_gaussian_zero` gives the exact variance
  limit at zero half width.

## References

* T. P. Morris, I. R. White and M. J. Crowther (2019), *Using simulation studies to evaluate
  statistical methods*, Statistics in Medicine 38, 2074 to 2102, Table 6 (coverage estimand).
-/

@[expose] public section

namespace CausalInference.SimulationPerformance

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped Topology ENNReal NNReal

/-- Population coverage by intervals of half width `w` at a center shifted by `t` from `μ`. -/
noncomputable def fixedWidthPopulationCoverage (F : Measure ℝ) (μ w t : ℝ) : ℝ :=
  F.real (Icc (μ - w + t) (μ + w + t))

private theorem hasDerivAt_leftLim_of_monotone {f : ℝ → ℝ} (hf : Monotone f)
    {c g : ℝ} (hd : HasDerivAt f g c) : HasDerivAt (leftLim f) g c := by
  have he : leftLim f c = f c := hd.continuousAt.continuousWithinAt.leftLim_eq
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
  rw [he]
  obtain ⟨r, hr, hbound⟩ := Metric.eventually_nhds_iff.1 (hd.isLittleO.def hε)
  refine Metric.eventually_nhds_iff.2 ⟨r, hr, fun {x} hx ↦ ?_⟩
  have ht : ∀ᶠ y in 𝓝[<] x, dist y c < r :=
    nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hx)
  have hid : Tendsto (fun y : ℝ ↦ y) (𝓝[<] x) (𝓝 x) :=
    continuousWithinAt_id
  exact le_of_tendsto_of_tendsto
    (((hf.tendsto_leftLim x).sub_const (f c)).sub ((hid.sub_const c).smul_const g)).norm
    ((hid.sub_const c).norm.const_mul ε) (ht.mono fun _ hy ↦ hbound hy)

private theorem fixedWidthPopulationCoverage_eq_cdf (F : Measure ℝ) [IsProbabilityMeasure F]
    (μ w t : ℝ) (hw : 0 ≤ w) :
    fixedWidthPopulationCoverage F μ w t =
      cdf F (μ + w + t) - leftLim (cdf F) (μ - w + t) := by
  have he : F (Icc (μ - w + t) (μ + w + t)) =
      ENNReal.ofReal (cdf F (μ + w + t) - leftLim (cdf F) (μ - w + t)) :=
    (congrArg (fun G : Measure ℝ ↦ G (Icc (μ - w + t) (μ + w + t)))
      (measure_cdf F).symm).trans (StieltjesFunction.measure_Icc _ _ _)
  rw [fixedWidthPopulationCoverage, measureReal_def, he, ENNReal.toReal_ofReal]
  exact sub_nonneg.mpr ((monotone_cdf F).leftLim_le (by linarith))

/-- The derivative of population coverage at zero shift is the upper CDF slope minus the lower
CDF slope. Differentiability is required only at the two unshifted endpoints. -/
theorem hasDerivAt_fixedWidthPopulationCoverage (F : Measure ℝ) [IsProbabilityMeasure F]
    {μ w lo hi : ℝ} (hw : 0 ≤ w)
    (hlo : HasDerivAt (cdf F) lo (μ - w)) (hhi : HasDerivAt (cdf F) hi (μ + w)) :
    HasDerivAt (fixedWidthPopulationCoverage F μ w) (hi - lo) 0 := by
  have hL := HasDerivAt.comp_of_eq 0 (hasDerivAt_leftLim_of_monotone (monotone_cdf F) hlo)
    ((hasDerivAt_id (0 : ℝ)).const_add (μ - w)) (by simp)
  have hU := HasDerivAt.comp_of_eq 0 hhi ((hasDerivAt_id (0 : ℝ)).const_add (μ + w)) (by simp)
  have h : HasDerivAt (fun t ↦ cdf F (μ + w + t) - leftLim (cdf F) (μ - w + t))
      (hi - lo) 0 := by
    simp only [id_eq, mul_one, Function.comp_def] at hL hU
    exact hU.sub hL
  exact h.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ fixedWidthPopulationCoverage_eq_cdf F μ w t hw)

section Increment

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℕ → Ω → ℝ}

private theorem rejectionRate_diff_of_subset {A B : Set ℝ} (h : B ⊆ A)
    (n : ℕ) (ω : Ω) :
    rejectionRate (A \ B) T n ω = rejectionRate A T n ω - rejectionRate B T n ω := by
  have he (x : ℝ) : (A \ B).indicator (1 : ℝ → ℝ) x =
      A.indicator 1 x - B.indicator 1 x := by
    by_cases hx : x ∈ B
    · simp [hx, h hx]
    · by_cases hy : x ∈ A <;> simp [hx, hy]
  simp only [rejectionRate, sampleMean, he, Finset.sum_sub_distrib, mul_sub]

private theorem rejectionRate_mono_set {A B : Set ℝ} (h : A ⊆ B) (n : ℕ) (ω : Ω) :
    rejectionRate A T n ω ≤ rejectionRate B T n ω := by
  simp only [rejectionRate, sampleMean]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  by_cases ha : T i ω ∈ A
  · simp [ha, h ha]
  · by_cases hb : T i ω ∈ B <;> simp [ha, hb]

private theorem tendstoInMeasure_scaled_rate (hT : IsIIDSample T P)
    {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    (hsmall : Tendsto (fun n ↦ (P.map (T 0)).real (A n)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ √(n : ℝ) *
      (rejectionRate (A n) T n ω - (P.map (T 0)).real (A n))) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let p (n : ℕ) := (P.map (T 0)).real (A n)
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal (p n * (1 - p n) / ε ^ 2))
      atTop (𝓝 0) := by
    have hp : Tendsto p atTop (𝓝 0) := hsmall
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hp.mul (tendsto_const_nhds.sub hp)).div_const (ε ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  let R := rejectionRate (A n) T n
  have hR : MemLp R 2 P :=
    memLp_sampleMean hT (measurable_one.indicator (hA n)) (memLp_indicator_comp hT (hA n) 2) n
  have hX : MemLp (fun ω ↦ √(n : ℝ) * R ω) 2 P := hR.const_mul _
  have hE : P[fun ω ↦ √(n : ℝ) * R ω] = √(n : ℝ) * p n := by
    rw [integral_const_mul, integral_rejectionRate hT (hA n) hn]
  have hV : Var[fun ω ↦ √(n : ℝ) * R ω; P] = p n * (1 - p n) := by
    rw [variance_const_mul, variance_rejectionRate hT (hA n) hn, Real.sq_sqrt (by positivity)]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    change (n : ℝ) * (p n * (1 - p n) / n) = _
    field_simp
  have hb := meas_ge_le_variance_div_sq hX hε
  rw [hV, hE] at hb
  simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, mul_sub] using hb

private theorem tendsto_shift_at_endpoint (c a : ℝ) :
    Tendsto (fun n : ℕ ↦ c + a / √(n : ℝ)) atTop (𝓝 c) := by
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) (a := a))

private noncomputable def centeredRate (P : Measure Ω) (T : ℕ → Ω → ℝ)
    (A : Set ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  rejectionRate A T n ω - (P.map (T 0)).real A

private theorem tendstoInMeasure_scaled_centeredRate_between (hT : IsIIDSample T P)
    {H : ℝ → Set ℝ} (hm : Monotone H) (hH : ∀ x, MeasurableSet (H x)) {c : ℝ}
    (hc : ContinuousAt (fun x ↦ (P.map (T 0)).real (H x)) c) {a b : ℝ} (hab : a ≤ b) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ √(n : ℝ) *
      (centeredRate P T (H (c + b / √(n : ℝ))) n ω -
        centeredRate P T (H (c + a / √(n : ℝ))) n ω)) atTop 0 := by
  let U (n : ℕ) := H (c + b / √(n : ℝ))
  let L (n : ℕ) := H (c + a / √(n : ℝ))
  have hsub (n : ℕ) : L n ⊆ U n :=
    hm (add_le_add_right (div_le_div_of_nonneg_right hab (Real.sqrt_nonneg _)) _)
  have hdiff (n : ℕ) : (P.map (T 0)).real (U n \ L n) =
      (P.map (T 0)).real (U n) - (P.map (T 0)).real (L n) :=
    measureReal_sdiff (hsub n) (hH _)
  have ht : Tendsto (fun n ↦ (P.map (T 0)).real (U n \ L n)) atTop (𝓝 0) := by
    simp_rw [hdiff]
    simpa only [sub_self, Function.comp_def, U, L] using
      (hc.tendsto.comp (tendsto_shift_at_endpoint c b)).sub
        (hc.tendsto.comp (tendsto_shift_at_endpoint c a))
  refine (tendstoInMeasure_scaled_rate hT (fun n ↦ (hH _).diff (hH _)) ht).congr ?_ ae_eq_rfl
  intro n
  exact ae_of_all _ fun ω ↦ by
    change √(n : ℝ) * (rejectionRate (U n \ L n) T n ω - _) = _
    rw [rejectionRate_diff_of_subset (hsub n), hdiff]
    change √(n : ℝ) * _ = √(n : ℝ) * _
    dsimp [centeredRate, U, L]
    ring

private theorem tendstoInMeasure_scaled_centeredRate_grid (hT : IsIIDSample T P)
    {H : ℝ → Set ℝ} (hm : Monotone H) (hH : ∀ x, MeasurableSet (H x)) {c : ℝ}
    (hc : ContinuousAt (fun x ↦ (P.map (T 0)).real (H x)) c) (a : ℝ) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ √(n : ℝ) *
      (centeredRate P T (H (c + a / √(n : ℝ))) n ω -
        centeredRate P T (H c) n ω)) atTop 0 := by
  rcases le_total 0 a with ha | ha
  · simpa only [zero_div, add_zero] using
      tendstoInMeasure_scaled_centeredRate_between hT hm hH hc ha
  · have h := tendstoInMeasure_scaled_centeredRate_between hT hm hH hc ha
    rw [tendstoInMeasure_iff_norm] at h ⊢
    simpa only [zero_div, add_zero, Pi.zero_apply, sub_zero, ← neg_sub
      (centeredRate P T (H c) _ _), mul_neg, norm_neg] using h

private theorem tendsto_scaled_derivative {p : ℝ → ℝ} {c d : ℝ}
    (hd : HasDerivAt p d c) (a : ℝ) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * (p (c + a / √(n : ℝ)) - p c))
      atTop (𝓝 (d * a)) := by
  by_cases ha : a = 0
  · simp [ha]
  have hz : Tendsto (fun n : ℕ ↦ a / √(n : ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa only [zero_add] using tendsto_shift_at_endpoint 0 a
    · filter_upwards [eventually_ne_atTop 0] with n hn
      have hs : √(n : ℝ) ≠ 0 :=
        (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)).ne'
      exact div_ne_zero ha hs
  refine ((hd.tendsto_slope_zero.comp hz).mul_const a).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)).ne'
  simp only [Function.comp_apply, smul_eq_mul]
  field_simp

omit [IsProbabilityMeasure P] in
private theorem withProbTendingToOne_finset {ι : Type*} (S : Finset ι)
    (E : ι → ℕ → Set Ω) (h : ∀ a, WithProbTendingToOne P (E a)) :
    WithProbTendingToOne P (fun n ↦ {ω | ∀ a ∈ S, ω ∈ E a n}) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (withProbTendingToOne_univ (μ := P))
  | insert i S hi ih =>
    convert (h i).inter ih using 2
    ext ω
    simp

private theorem tendstoInMeasure_scaled_centeredRate_random (hT : IsIIDSample T P)
    {H : ℝ → Set ℝ} (hm : Monotone H) (hH : ∀ x, MeasurableSet (H x)) {c d : ℝ}
    (hd : HasDerivAt (fun x ↦ (P.map (T 0)).real (H x)) d c)
    {t : ℕ → Ω → ℝ}
    (ht : ∀ κ : ℝ≥0∞, 0 < κ → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n : ℕ in atTop, P {ω | K ≤ |√(n : ℝ) * t n ω|} ≤ κ) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ √(n : ℝ) *
      (centeredRate P T (H (c + t n ω)) n ω - centeredRate P T (H c) n ω)) atTop 0 := by
  classical
  let p (x : ℝ) := (P.map (T 0)).real (H x)
  let D (n : ℕ) (ω : Ω) (x : ℝ) :=
    √(n : ℝ) * (centeredRate P T (H x) n ω - centeredRate P T (H c) n ω)
  change TendstoInMeasure P (fun n ω ↦ D n ω (c + t n ω)) atTop (fun _ ↦ 0)
  refine tendstoInMeasure_of_good_events fun ε hε κ hκ ↦ ?_
  obtain ⟨K, hK, htK⟩ := ht (κ / 2) (ENNReal.half_pos hκ.ne')
  let r := ε / (8 * (|d| + 1))
  have hr : 0 < r := by positivity
  have hsmall : d * (2 * r) < ε / 2 := by
    have h₁ : d ≤ |d| := le_abs_self d
    have h₂ : r * (8 * (|d| + 1)) = ε := by
      dsimp [r]
      field_simp
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr h₁)]
  obtain ⟨S, hS⟩ := (isCompact_Icc (a := -K) (b := K)).elim_finite_subcover
    (fun x : ℝ ↦ Ioo (x - r) (x + r)) (fun _ ↦ isOpen_Ioo)
    (fun x _ ↦ mem_iUnion.2 ⟨x, by simp [hr]⟩)
  let lo (n : ℕ) (a : ℝ) := c + (a - r) / √(n : ℝ)
  let hi (n : ℕ) (a : ℝ) := c + (a + r) / √(n : ℝ)
  let E (a : ℝ) (n : ℕ) :=
    {ω | |D n ω (lo n a)| < ε / 2 ∧ |D n ω (hi n a)| < ε / 2}
  have he : ∀ a, WithProbTendingToOne P (E a) := by
    intro a
    have h₁ := tendstoInMeasure_scaled_centeredRate_grid hT hm hH hd.continuousAt (a - r)
    have h₂ := tendstoInMeasure_scaled_centeredRate_grid hT hm hH hd.continuousAt (a + r)
    refine ((h₁.withProbTendingToOne_dist_lt (half_pos hε)).inter
      (h₂.withProbTendingToOne_dist_lt (half_pos hε))).mono ?_
    intro n ω hω
    have h₁' : dist (D n ω (lo n a)) (0 : ℝ) < ε / 2 := hω.1
    have h₂' : dist (D n ω (hi n a)) (0 : ℝ) < ε / 2 := hω.2
    exact ⟨by rwa [dist_zero_right, Real.norm_eq_abs] at h₁',
      by rwa [dist_zero_right, Real.norm_eq_abs] at h₂'⟩
  have hp : ∀ᶠ n : ℕ in atTop, ∀ a ∈ S,
      √(n : ℝ) * (p (hi n a) - p (lo n a)) < ε / 2 := by
    rw [eventually_all_finset]
    intro a _
    have hh := (tendsto_scaled_derivative hd (a + r)).sub
      (tendsto_scaled_derivative hd (a - r))
    have hz : d * (a + r) - d * (a - r) = d * (2 * r) := by ring
    rw [hz] at hh
    simpa only [lo, hi, ← mul_sub, sub_sub_sub_cancel_right] using
      hh.eventually (gt_mem_nhds hsmall)
  let C (n : ℕ) := {ω | |√(n : ℝ) * t n ω| < K}
  let B (n : ℕ) := {ω | ∀ a ∈ S, ω ∈ E a n}
  refine ⟨fun n ↦ C n ∩ B n, ?_, ?_⟩
  · have hB := (withProbTendingToOne_finset S E he).eventually_le (ENNReal.half_pos hκ.ne')
    filter_upwards [htK, hB] with n hCn hBn
    rw [Set.compl_inter]
    have hCe : (C n)ᶜ = {ω | K ≤ |√(n : ℝ) * t n ω|} := by
      ext ω
      simp [C]
    rw [hCe]
    exact (measure_union_le _ _).trans ((add_le_add hCn hBn).trans_eq (ENNReal.add_halves κ))
  · filter_upwards [hp, eventually_ne_atTop 0] with n hpn hn ω hω
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
    have hI : √(n : ℝ) * t n ω ∈ Icc (-K) K := abs_le.1 (le_of_lt hω.1)
    obtain ⟨a, haS, ha⟩ := mem_iUnion₂.1 (hS hI)
    have hlow : lo n a ≤ c + t n ω := by
      have hl : (a - r) / √(n : ℝ) ≤ t n ω :=
        (div_le_iff₀ hs).2 (by simpa only [mul_comm] using le_of_lt ha.1)
      exact add_le_add_right hl c
    have hhigh : c + t n ω ≤ hi n a := by
      have hh : t n ω ≤ (a + r) / √(n : ℝ) :=
        (le_div_iff₀ hs).2 (by simpa only [mul_comm] using le_of_lt ha.2)
      exact add_le_add_right hh c
    have hpl : p (lo n a) ≤ p (c + t n ω) := measureReal_mono (hm hlow)
    have hph : p (c + t n ω) ≤ p (hi n a) := measureReal_mono (hm hhigh)
    have hrl := rejectionRate_mono_set (T := T) (hm hlow) n ω
    have hrh := rejectionRate_mono_set (T := T) (hm hhigh) n ω
    have he' := hω.2 a haS
    have hl := (abs_lt.1 he'.1).1
    have hh := (abs_lt.1 he'.2).2
    rw [Real.dist_eq, sub_zero, abs_lt]
    have hp' := hpn a haS
    simp only [D, centeredRate, mul_sub] at hl hh ⊢
    simp only [p, mul_sub] at hp'
    dsimp only [p] at hpl hph
    constructor <;> linarith [mul_le_mul_of_nonneg_left hrl hs.le,
      mul_le_mul_of_nonneg_left hrh hs.le, mul_le_mul_of_nonneg_left hpl hs.le,
      mul_le_mul_of_nonneg_left hph hs.le]

private theorem measureReal_Iio_eq_leftLim_cdf (F : Measure ℝ) [IsProbabilityMeasure F]
    (x : ℝ) :
    F.real (Iio x) = leftLim (cdf F) x := by
  have he : F (Iio x) = ENNReal.ofReal (leftLim (cdf F) x) := by
    calc F (Iio x) = (cdf F).measure (Iio x) :=
          congrArg (fun G : Measure ℝ ↦ G (Iio x)) (measure_cdf F).symm
      _ = _ := by rw [StieltjesFunction.measure_Iio _ (tendsto_cdf_atBot F), sub_zero]
  rw [measureReal_def, he, ENNReal.toReal_ofReal]
  exact ge_of_tendsto ((monotone_cdf F).tendsto_leftLim x)
    (Eventually.of_forall fun y ↦ cdf_nonneg F y)

private theorem Iic_sdiff_Iio_interval {a b : ℝ} : Iic b \ Iio a = Icc a b := by
  ext x
  simp only [Set.mem_sdiff, mem_Iic, mem_Iio, mem_Icc, not_lt, and_comm]

omit [IsProbabilityMeasure P] in
private theorem fixedWidthBiasElimCoverage_eq_rejectionRate (w : ℝ) (n : ℕ) (ω : Ω) :
    let m := sampleMean id T n ω
    fixedWidthBiasElimCoverage w T n ω = rejectionRate (Icc (m - w) (m + w)) T n ω := by
  intro m
  change rejectionRate (coverSet (fun x ↦ x - w) (fun x ↦ x + w) m) T n ω = _
  have he : coverSet (fun x ↦ x - w) (fun x ↦ x + w) m = Icc (m - w) (m + w) := by
    ext x
    simp only [coverSet, mem_ofPred_eq, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [he]

/-- At the sample mean, the difference of the two centered empirical coverage averages is
negligible on the root sample size scale. -/
theorem tendstoInMeasure_fixedWidthCoverage_increment (hT : IsIIDSample T P)
    (h2 : MemLp (T 0) 2 P) {w lo hi : ℝ} (hw : 0 ≤ w)
    (hlo : HasDerivAt (cdf (P.map (T 0))) lo (P[T 0] - w))
    (hhi : HasDerivAt (cdf (P.map (T 0))) hi (P[T 0] + w)) :
    let F := P.map (T 0)
    let μ := P[T 0]
    TendstoInMeasure P (fun (n : ℕ) ω ↦ √(n : ℝ) *
      ((fixedWidthBiasElimCoverage w T n ω -
        fixedWidthPopulationCoverage F μ w (sampleMean id T n ω - μ)) -
        (rejectionRate (Icc (μ - w) (μ + w)) T n ω - fixedWidthPopulationCoverage F μ w 0)))
      atTop 0 := by
  intro F μ
  have : IsProbabilityMeasure F :=
    (Measure.isProbabilityMeasure_map_iff (hT.aemeasurable 0)).2 inferInstance
  let t (n : ℕ) (ω : Ω) := sampleMean id T n ω - μ
  have ht := (sampleMean_isAsymptoticallyLinear measurable_id h2).sqrt_mul_sub_boundedInProbability
    hT
  have hu : HasDerivAt (fun x ↦ F.real (Iic x)) hi (μ + w) := by
    simpa only [← cdf_eq_real] using hhi
  have hl : HasDerivAt (fun x ↦ F.real (Iio x)) lo (μ - w) := by
    simpa only [measureReal_Iio_eq_leftLim_cdf] using
      hasDerivAt_leftLim_of_monotone (monotone_cdf F) hlo
  have hU := tendstoInMeasure_scaled_centeredRate_random hT (fun _ _ h ↦ Iic_subset_Iic.2 h)
    (fun _ ↦ measurableSet_Iic) hu (t := t) ht
  have hL := tendstoInMeasure_scaled_centeredRate_random hT (fun _ _ h ↦ Iio_subset_Iio h)
    (fun _ ↦ measurableSet_Iio) hl (t := t) ht
  have hsum := hU.sub hL
  rw [sub_zero] at hsum
  refine hsum.congr (fun n ↦ ae_of_all _ fun ω ↦ ?_) ae_eq_rfl
  have he (z : ℝ) : centeredRate P T (Icc (μ - w + z) (μ + w + z)) n ω =
      centeredRate P T (Iic (μ + w + z)) n ω -
      centeredRate P T (Iio (μ - w + z)) n ω := by
    have hsub : Iio (μ - w + z) ⊆ Iic (μ + w + z) :=
      fun _ hx ↦ (mem_Iio.1 hx).le.trans (by linarith)
    rw [← Iic_sdiff_Iio_interval, centeredRate, rejectionRate_diff_of_subset hsub,
      measureReal_sdiff hsub measurableSet_Iio]
    simp only [centeredRate]
    ring
  have hLo : μ - w + t n ω = sampleMean id T n ω - w := by dsimp [t]; ring
  have hHi : μ + w + t n ω = sampleMean id T n ω + w := by dsimp [t]; ring
  have hA : fixedWidthBiasElimCoverage w T n ω - fixedWidthPopulationCoverage F μ w (t n ω) =
      centeredRate P T (Icc (μ - w + t n ω) (μ + w + t n ω)) n ω := by
    rw [fixedWidthBiasElimCoverage_eq_rejectionRate, centeredRate, fixedWidthPopulationCoverage]
    rw [hLo, hHi]
  have hB := he 0
  simp only [add_zero] at hB
  change _ = √(n : ℝ) * ((fixedWidthBiasElimCoverage w T n ω - _ ) - _)
  rw [hA, he, fixedWidthPopulationCoverage, add_zero, add_zero]
  change _ = √(n : ℝ) * (_ - centeredRate P T (Icc (μ - w) (μ + w)) n ω)
  rw [hB]
  simp only [Pi.sub_apply]
  ring

end Increment

section NormalLimit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℕ → Ω → ℝ}

/-- The variance of the limiting coverage statistic with population shift slope `g`. -/
noncomputable def fixedWidthCoverageAsymptoticVariance (P : Measure Ω) (T : ℕ → Ω → ℝ)
    (w g : ℝ) : ℝ :=
  let μ := P[T 0]
  let q := fixedWidthPopulationCoverage (P.map (T 0)) μ w 0
  let I := (Icc (μ - w) (μ + w)).indicator (1 : ℝ → ℝ)
  q * (1 - q) + g ^ 2 * Var[T 0; P] + 2 * g * cov[I ∘ T 0, T 0; P]

/-- Replacing the population mean by the sample mean adds the shift slope times the centered
estimate to the influence function of coverage at the population mean. -/
theorem isAsymptoticallyLinear_fixedWidthBiasElimCoverage (hT : IsIIDSample T P)
    (h2 : MemLp (T 0) 2 P) {w lo hi : ℝ} (hw : 0 ≤ w)
    (hlo : HasDerivAt (cdf (P.map (T 0))) lo (P[T 0] - w))
    (hhi : HasDerivAt (cdf (P.map (T 0))) hi (P[T 0] + w)) :
    let μ := P[T 0]
    let q := fixedWidthPopulationCoverage (P.map (T 0)) μ w 0
    IsAsymptoticallyLinear (fixedWidthBiasElimCoverage w T) q
      (fun x ↦ (Icc (μ - w) (μ + w)).indicator (1 : ℝ → ℝ) x -
        q + (hi - lo) * (x - μ)) T P := by
  intro μ q
  let F := P.map (T 0)
  have : IsProbabilityMeasure F :=
    (Measure.isProbabilityMeasure_map_iff (hT.aemeasurable 0)).2 inferInstance
  let A := Icc (μ - w) (μ + w)
  let G := fixedWidthPopulationCoverage F μ w
  have hq : F.real A = q := by simp [q, F, A, fixedWidthPopulationCoverage]
  have hI := sampleMean_isAsymptoticallyLinear (measurable_one.indicator
    (measurableSet_Icc : MeasurableSet A)) (memLp_indicator_comp hT (A := A) measurableSet_Icc 2)
  rw [integral_indicator_comp hT (A := A) measurableSet_Icc, hq] at hI
  have hd : HasDerivAt (fun x ↦ G (x - μ)) (hi - lo) μ := by
    have h := HasDerivAt.comp_of_eq μ (hasDerivAt_fixedWidthPopulationCoverage F hw hlo hhi)
      ((hasDerivAt_id μ).sub_const μ) (by simp)
    simpa only [G, id_eq, mul_one, Function.comp_def] using h
  have hG := (sampleMean_isAsymptoticallyLinear measurable_id h2).comp_hasDerivAt hT
    (hd.sub_const q)
  have h₀ : G (μ - μ) - q = 0 := by rw [sub_self]; exact sub_self q
  change IsAsymptoticallyLinear _ (G (μ - μ) - q) _ T P at hG
  rw [h₀] at hG
  have hsum := hI.add hG
  simp only [add_zero, id_eq] at hsum
  refine hsum.of_tendstoInMeasure_sqrt_mul_sub ?_
  refine (tendstoInMeasure_fixedWidthCoverage_increment hT h2 hw hlo hhi).congr
    (fun n ↦ ae_of_all _ fun ω ↦ ?_) ae_eq_rfl
  change √(n : ℝ) * ((_ - G (sampleMean id T n ω - μ)) - (rejectionRate A T n ω - q)) =
    √(n : ℝ) * (_ - (rejectionRate A T n ω + (G (sampleMean id T n ω - μ) - q)))
  ring

omit [IsProbabilityMeasure P] in
private theorem aemeasurable_fixedWidthBiasElimCoverage (hT : IsIIDSample T P)
    (w : ℝ) (n : ℕ) : AEMeasurable (fixedWidthBiasElimCoverage w T n) P := by
  let J := (Icc (-w) w).indicator (1 : ℝ → ℝ)
  have hJ : Measurable J := measurable_one.indicator measurableSet_Icc
  have hm := aemeasurable_sampleMean hT measurable_id n
  refine ((Finset.aemeasurable_fun_sum (Finset.range n) fun i _ ↦
    hJ.comp_aemeasurable ((hT.aemeasurable i).sub hm)).const_mul (n : ℝ)⁻¹).congr ?_
  refine ae_of_all _ fun ω ↦ ?_
  rw [fixedWidthBiasElimCoverage_eq_rejectionRate]
  simp only [rejectionRate, sampleMean]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he : T i ω - sampleMean id T n ω ∈ Icc (-w) w ↔
      T i ω ∈ Icc (sampleMean id T n ω - w) (sampleMean id T n ω + w) := by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
  change J (T i ω - sampleMean id T n ω) =
    (Icc (sampleMean id T n ω - w) (sampleMean id T n ω + w)).indicator (1 : ℝ → ℝ) (T i ω)
  simp only [J, Set.indicator, he, Pi.one_apply]

private theorem variance_fixedWidth_influence (hT : IsIIDSample T P) (h2 : MemLp (T 0) 2 P)
    (w g : ℝ) :
    let μ := P[T 0]
    let q := fixedWidthPopulationCoverage (P.map (T 0)) μ w 0
    let I := (Icc (μ - w) (μ + w)).indicator (1 : ℝ → ℝ)
    Var[fun ω ↦ I (T 0 ω) - q + g * (T 0 ω - μ); P] =
      fixedWidthCoverageAsymptoticVariance P T w g := by
  intro μ q I
  have hI : MemLp (fun ω ↦ I (T 0 ω)) 2 P :=
    memLp_indicator_comp hT (A := Icc (μ - w) (μ + w)) measurableSet_Icc 2
  have hIc : MemLp (fun ω ↦ I (T 0 ω) - q) 2 P := hI.sub (memLp_const q)
  have hX : MemLp (fun ω ↦ g * (T 0 ω - μ)) 2 P := (h2.sub (memLp_const μ)).const_mul g
  rw [variance_fun_add hIc hX, variance_const_mul,
    variance_sub_const hI.aestronglyMeasurable, variance_sub_const h2.aestronglyMeasurable,
    covariance_const_mul_right, covariance_sub_const_left (hI.integrable one_le_two),
    covariance_sub_const_right (h2.integrable one_le_two),
    variance_indicator_comp hT (A := Icc (μ - w) (μ + w)) measurableSet_Icc]
  simp only [fixedWidthCoverageAsymptoticVariance, μ, fixedWidthPopulationCoverage,
    add_zero, Function.comp_def]
  ring

/-- Centered coverage scaled by the root sample size has a Gaussian limit with the influence
variance. When the variance vanishes, the limit law is the point mass at zero. -/
theorem tendstoInDistribution_fixedWidthBiasElimCoverage (hT : IsIIDSample T P)
    (h2 : MemLp (T 0) 2 P) {w lo hi : ℝ} (hw : 0 ≤ w)
    (hlo : HasDerivAt (cdf (P.map (T 0))) lo (P[T 0] - w))
    (hhi : HasDerivAt (cdf (P.map (T 0))) hi (P[T 0] + w)) :
    let q := fixedWidthPopulationCoverage (P.map (T 0)) (P[T 0]) w 0
    let v := fixedWidthCoverageAsymptoticVariance P T w (hi - lo)
    0 ≤ v ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (fixedWidthBiasElimCoverage w T n ω - q)) atTop id (fun _ ↦ P)
        (gaussianReal 0 v.toNNReal) ∧
      (v = 0 → gaussianReal 0 v.toNNReal = Measure.dirac 0) := by
  intro q v
  have h := isAsymptoticallyLinear_fixedWidthBiasElimCoverage hT h2 hw hlo hhi
  have hv := variance_fixedWidth_influence hT h2 w (hi - lo)
  have hv' := variance_of_integral_eq_zero h.memLp.aemeasurable h.integral_eq_zero
  rw [hv] at hv'
  refine ⟨?_, ?_, ?_⟩
  · change 0 ≤ fixedWidthCoverageAsymptoticVariance P T w (hi - lo)
    rw [hv']
    exact integral_nonneg fun _ ↦ sq_nonneg _
  · apply h.tendstoInDistribution hT (aemeasurable_fixedWidthBiasElimCoverage hT w)
    rw [← hv']
    exact HasLaw.id
  · intro hzero
    rw [hzero, Real.toNNReal_zero, gaussianReal_zero_var]

/-- Symmetry about the mean makes the shift derivative zero and leaves the binomial variance. -/
theorem fixedWidthBiasElimCoverage_symmetric_limit (hT : IsIIDSample T P) (h2 : MemLp (T 0) 2 P)
    {w lo hi : ℝ} (hw : 0 ≤ w)
    (hlo : HasDerivAt (cdf (P.map (T 0))) lo (P[T 0] - w))
    (hhi : HasDerivAt (cdf (P.map (T 0))) hi (P[T 0] + w))
    (hsym : (P.map (T 0)).map (fun x ↦ 2 * P[T 0] - x) = P.map (T 0)) :
    let q := fixedWidthPopulationCoverage (P.map (T 0)) (P[T 0]) w 0
    hi - lo = 0 ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (fixedWidthBiasElimCoverage w T n ω - q)) atTop id (fun _ ↦ P)
        (gaussianReal 0 (q * (1 - q)).toNNReal) := by
  intro q
  let F := P.map (T 0)
  let μ := P[T 0]
  let G := fixedWidthPopulationCoverage F μ w
  have : IsProbabilityMeasure F :=
    (Measure.isProbabilityMeasure_map_iff (hT.aemeasurable 0)).2 inferInstance
  have he (t : ℝ) : G (-t) = G t := by
    change F.real (Icc (μ - w + -t) (μ + w + -t)) = F.real (Icc _ _)
    have hm : Measurable (fun x ↦ 2 * μ - x) := by fun_prop
    have hsym' : F.map (fun x ↦ 2 * μ - x) = F := hsym
    rw [← hsym', map_measureReal_apply hm measurableSet_Icc, hsym']
    congr 1
    ext x
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
  have hd : HasDerivAt G (hi - lo) 0 := hasDerivAt_fixedWidthPopulationCoverage F hw hlo hhi
  have hneg := HasDerivAt.comp_of_eq 0 hd (hasDerivAt_neg' 0) (by simp)
  simp only [mul_neg, mul_one, Function.comp_def, he] at hneg
  have hz : hi - lo = 0 := by linarith [hd.unique hneg]
  refine ⟨hz, ?_⟩
  have h := (tendstoInDistribution_fixedWidthBiasElimCoverage hT h2 hw hlo hhi).2.1
  simpa only [hz, fixedWidthCoverageAsymptoticVariance, zero_pow (by decide : 2 ≠ 0),
    zero_mul, mul_zero, add_zero] using h

private theorem hasDerivAt_cdf_fixedWidthGaussian (m : ℝ) {s : ℝ≥0} (hs : s ≠ 0) (c : ℝ) :
    HasDerivAt (cdf (gaussianReal m s)) (gaussianPDFReal m s c) c := by
  let F := gaussianReal m s
  let p := gaussianPDFReal m s
  have hpiece (a b : ℝ) (hab : a ≤ b) :
      (∫ x in a..b, p x) = cdf F b - cdf F a := by
    have he : Iic b \ Iic a = Ioc a b := by
      ext x
      simp [and_comm]
    rw [intervalIntegral.integral_of_le hab, cdf_eq_real, cdf_eq_real, ← measureReal_sdiff
      (Set.Iic_subset_Iic.2 hab) measurableSet_Iic, he, measureReal_def,
      gaussianReal_apply_eq_integral m hs (Ioc a b)]
    exact (ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
      fun x _ ↦ gaussianPDFReal_nonneg m s x)).symm
  have he (x : ℝ) : cdf F x = cdf F c + ∫ y in c..x, p y := by
    rcases le_total c x with h | h
    · rw [hpiece c x h]
      ring
    · rw [intervalIntegral.integral_symm x c, hpiece x c h]
      ring
  have hp : Continuous p := by
    change Continuous (gaussianPDFReal m s)
    rw [gaussianPDFReal_def]
    fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((integrable_gaussianPDFReal m s).intervalIntegrable (a := c) (b := c))
    (hp.stronglyMeasurableAtFilter volume (𝓝 c)) hp.continuousAt
  exact (hd.const_add (cdf F c)).congr_of_eventuallyEq (Eventually.of_forall he)

private theorem fixedWidthPopulationCoverage_gaussian_eq (m : ℝ) {s : ℝ≥0} (hs : s ≠ 0)
    {w : ℝ} (hw : 0 ≤ w) :
    fixedWidthPopulationCoverage (gaussianReal m s) m w 0 =
      cdf (gaussianReal 0 1) (w / √(s : ℝ)) - cdf (gaussianReal 0 1) (-(w / √(s : ℝ))) := by
  let F := gaussianReal m s
  let d := √(s : ℝ)
  have hd : 0 < d := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hs)
  have hstandard : F.map (fun x ↦ (x - m) / d) = gaussianReal 0 1 := by
    have hmap : (fun x ↦ (x - m) / d) = (· / d) ∘ (· - m) := rfl
    rw [hmap, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const, sub_self,
      gaussianReal_map_div_const, zero_div]
    have he : NNReal.mk (d ^ 2) (sq_nonneg d) = s := by
      ext
      exact Real.sq_sqrt s.coe_nonneg
    rw [he, div_self hs]
  have hC (t : ℝ) : cdf F (m + t) = cdf (gaussianReal 0 1) (t / d) := by
    rw [cdf_eq_real, cdf_eq_real, ← hstandard,
      map_measureReal_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext x
    simp only [mem_preimage, mem_Iic, div_le_div_iff_of_pos_right hd]
    constructor <;> intro h <;> linarith
  have hL : leftLim (cdf F) (m - w) = cdf F (m - w) :=
    (hasDerivAt_cdf_fixedWidthGaussian m hs (m - w)).continuousAt.continuousWithinAt.leftLim_eq
  change fixedWidthPopulationCoverage F m w 0 = _
  rw [fixedWidthPopulationCoverage_eq_cdf F m w 0 hw, add_zero, add_zero, hL, hC,
    sub_eq_add_neg m w, hC, neg_div]

/-- Gaussian estimates with positive variance give population coverage equal to the difference
of the two standard Gaussian CDF values. The limiting variance is binomial. -/
theorem fixedWidthBiasElimCoverage_gaussian_limit (hT : IsIIDSample T P) {m : ℝ} {s : ℝ≥0}
    (hs : s ≠ 0) (hlaw : HasLaw (T 0) (gaussianReal m s) P) {w : ℝ} (hw : 0 ≤ w) :
    let p := cdf (gaussianReal 0 1) (w / √(s : ℝ)) -
      cdf (gaussianReal 0 1) (-(w / √(s : ℝ)))
    fixedWidthPopulationCoverage (P.map (T 0)) (P[T 0]) w 0 = p ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (fixedWidthBiasElimCoverage w T n ω - p)) atTop id (fun _ ↦ P)
        (gaussianReal 0 (p * (1 - p)).toNNReal) := by
  intro p
  have hm : P[T 0] = m := by rw [hlaw.integral_eq, integral_id_gaussianReal]
  have h2 : MemLp (T 0) 2 P := hlaw.memLp (memLp_id_gaussianReal 2)
  have hs' : (P.map (T 0)).map (fun x ↦ 2 * P[T 0] - x) = P.map (T 0) := by
    rw [hm, hlaw.map_eq, gaussianReal_map_const_sub]
    congr 1
    ring
  have hlo : HasDerivAt (cdf (P.map (T 0))) (gaussianPDFReal m s (m - w)) (P[T 0] - w) := by
    rw [hlaw.map_eq, hm]
    exact hasDerivAt_cdf_fixedWidthGaussian m hs (m - w)
  have hhi : HasDerivAt (cdf (P.map (T 0))) (gaussianPDFReal m s (m + w)) (P[T 0] + w) := by
    rw [hlaw.map_eq, hm]
    exact hasDerivAt_cdf_fixedWidthGaussian m hs (m + w)
  have hq : fixedWidthPopulationCoverage (P.map (T 0)) (P[T 0]) w 0 = p := by
    rw [hlaw.map_eq, hm, fixedWidthPopulationCoverage_gaussian_eq m hs hw]
  exact ⟨hq, by simpa only [hq] using
    (fixedWidthBiasElimCoverage_symmetric_limit hT h2 hw hlo hhi hs').2⟩

/-- At zero half width the exact Gaussian variance formula gives a scaled variance limit of
zero, in agreement with the zero population coverage. -/
theorem tendsto_scaled_variance_fixedWidthBiasElimCoverage_gaussian_zero
    (hT : IsIIDSample T P) {m : ℝ} {s : ℝ≥0} (hs : s ≠ 0)
    (hlaw : HasLaw (T 0) (gaussianReal m s) P) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Var[fixedWidthBiasElimCoverage 0 T n; P]) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hs' : 0 < (s : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 hs
  have hlaw' : HasLaw (T 0) (gaussianReal m (s : ℝ).toNNReal) P := by simpa using hlaw
  have hv := (fixedWidthBiasElimCoverage_normal_moments hn hT hs' hlaw' (w := 0) le_rfl).2
  simp at hv
  simp [hv]

end NormalLimit

end CausalInference.SimulationPerformance
