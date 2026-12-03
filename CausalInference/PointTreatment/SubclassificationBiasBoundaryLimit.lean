/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.SubclassificationBiasNormal
public import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Limits of the proportion of bias removed by subclassification

A covariate `x` is standard normal in population 1 and normal with mean `θ` and variance `1` in
population 2. The line is split into finitely many measurable subclasses `Sᵢ` with proportions
`Pᵢ`, first moments `Aᵢ = ∫_{Sᵢ} x φ` and second moments `∫_{Sᵢ} x² φ` in population 1.

**The small shift limit.** The mean of `x` in subclass `Sᵢ` of population 2 is
`M₂ᵢ(θ) = ∫_{Sᵢ} x φ(x - θ) / ∫_{Sᵢ} φ(x - θ)` (`shiftedClassMean`). Its derivative at `θ = 0`
is the within subclass variance `σᵢ²` of population 1 (`hasDerivAt_shiftedClassMean`). Hence for
any subclass weights `wᵢ(θ) → Pᵢ` the exact proportion of the initial bias `θ` removed,
`1 - ∑ wᵢ(θ) (M₂ᵢ(θ) - M₁ᵢ) / θ`, tends to `1 - ∑ Pᵢ σᵢ² = ∑ Aᵢ² / Pᵢ` as `θ → 0`
(`tendsto_biasReduction_shift`).

**Fine subclasses.** When every subclass is an interval (an order connected set) of probability
at most `δ`, the within subclass variance is at most `(δ / φ(M))² + 4 ∫_{|x| > M} x² φ` for every
`M > 0` (`one_sub_betweenMoment_le`). Hence the proportion `∑ Aᵢ² / Pᵢ` tends to `1` as the
largest subclass probability tends to `0` (`exists_lt_betweenMoment`), in particular for `k`
subclasses of equal probability `1 / k` as `k → ∞` (`exists_lt_betweenMoment_equal`).

## Main definitions

* `shiftedClassMass S θ`: `∫_S φ(x - θ)`.
* `shiftedClassMean S θ`: `∫_S x φ(x - θ) / ∫_S φ(x - θ)`.

## Main results

* `hasDerivAt_shiftedClassMean`, `tendsto_shiftedClassMean_slope`: the derivative at `0` of the
  shifted subclass mean is the within subclass variance.
* `tendsto_biasReduction_shift`: the small shift limit of the exact proportion of bias removed.
* `within_le_setIntegral_sub_sq`: the subclass mean minimizes the second moment about a point.
* `one_sub_betweenMoment_le`, `exists_lt_betweenMoment`, `exists_lt_betweenMoment_equal`,
  `betweenMoment_le_one`: fine subclasses remove almost all of the variance.

## References

* W. G. Cochran, The effectiveness of adjustment by subclassification in removing bias in
  observational studies, *Biometrics* 24 (1968) 295 to 313.
-/

@[expose] public section

namespace CausalInference

namespace Subclassification

open MeasureTheory ProbabilityTheory Filter Set Real Topology

/-! ### The small shift limit -/

/-- The proportion `∫_S φ(x - θ)` of the shifted population in the subclass `S`. -/
noncomputable def shiftedClassMass (S : Set ℝ) (θ : ℝ) : ℝ := ∫ x in S, stdNormalPDF (x - θ)

/-- The mean `∫_S x φ(x - θ) / ∫_S φ(x - θ)` of the shifted population in the subclass `S`. -/
noncomputable def shiftedClassMean (S : Set ℝ) (θ : ℝ) : ℝ :=
  (∫ x in S, x * stdNormalPDF (x - θ)) / shiftedClassMass S θ

theorem stdNormalPDF_sub (x θ : ℝ) :
    stdNormalPDF (x - θ) = exp (-(θ ^ 2 / 2)) * (stdNormalPDF x * exp (θ * x)) := by
  simp only [stdNormalPDF]
  rw [show -((x - θ) ^ 2 / 2) = -(θ ^ 2 / 2) + (-(x ^ 2 / 2) + θ * x) by ring, exp_add, exp_add]
  ring

theorem setIntegral_stdGaussian (S : Set ℝ) (f : ℝ → ℝ) :
    ∫ x in S, f x ∂gaussianReal 0 1 = ∫ x in S, stdNormalPDF x * f x := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    setIntegral_withDensity_eq_setIntegral_toReal_smul' S (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp [toReal_gaussianPDF, stdNormalPDF_eq_gaussianPDFReal]

theorem interior_integrableExpSet_restrict (S : Set ℝ) (t : ℝ) :
    t ∈ interior (integrableExpSet id ((gaussianReal 0 1).restrict S)) := by
  have : integrableExpSet id ((gaussianReal 0 1).restrict S) = univ := by
    ext u
    simpa [integrableExpSet] using (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) u).restrict
  simp [this]

theorem mgf_restrict_eq (S : Set ℝ) (θ : ℝ) :
    mgf id ((gaussianReal 0 1).restrict S) θ = ∫ x in S, stdNormalPDF x * exp (θ * x) := by
  rw [mgf, setIntegral_stdGaussian]
  rfl

theorem deriv_mgf_restrict_eq (S : Set ℝ) (θ : ℝ) :
    deriv (mgf id ((gaussianReal 0 1).restrict S)) θ =
      ∫ x in S, stdNormalPDF x * (x * exp (θ * x)) := by
  rw [deriv_mgf (interior_integrableExpSet_restrict S θ), setIntegral_stdGaussian]
  rfl

theorem shiftedClassMass_eq (S : Set ℝ) (θ : ℝ) :
    shiftedClassMass S θ = exp (-(θ ^ 2 / 2)) * mgf id ((gaussianReal 0 1).restrict S) θ := by
  rw [mgf_restrict_eq, shiftedClassMass, ← integral_const_mul]
  simp_rw [stdNormalPDF_sub]

theorem shiftedClassMean_eq (S : Set ℝ) (θ : ℝ) :
    shiftedClassMean S θ = deriv (mgf id ((gaussianReal 0 1).restrict S)) θ /
      mgf id ((gaussianReal 0 1).restrict S) θ := by
  rw [shiftedClassMean, shiftedClassMass_eq, deriv_mgf_restrict_eq,
    show (∫ x in S, x * stdNormalPDF (x - θ)) =
      exp (-(θ ^ 2 / 2)) * ∫ x in S, stdNormalPDF x * (x * exp (θ * x)) by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [stdNormalPDF_sub]
      ring,
    mul_div_mul_left _ _ (exp_pos _).ne']

theorem shiftedClassMean_zero (S : Set ℝ) :
    shiftedClassMean S 0 = (∫ x in S, x * stdNormalPDF x) / ∫ x in S, stdNormalPDF x := by
  simp [shiftedClassMean, shiftedClassMass]

/-- **The derivative of the shifted subclass mean** at `θ = 0` is the within subclass variance
`∫_S x² φ / P - (∫_S x φ / P)²` of population 1, `P = ∫_S φ > 0`. -/
theorem hasDerivAt_shiftedClassMean {S : Set ℝ} (hP : 0 < ∫ x in S, stdNormalPDF x) :
    HasDerivAt (shiftedClassMean S)
      ((∫ x in S, x ^ 2 * stdNormalPDF x) / (∫ x in S, stdNormalPDF x) -
        ((∫ x in S, x * stdNormalPDF x) / ∫ x in S, stdNormalPDF x) ^ 2) 0 := by
  set m := mgf id ((gaussianReal 0 1).restrict S)
  have h0 := interior_integrableExpSet_restrict S 0
  have hm := hasDerivAt_mgf h0
  have hdm := hasDerivAt_iteratedDeriv_mgf h0 1
  rw [iteratedDeriv_one] at hdm
  have hm0 : m 0 = ∫ x in S, stdNormalPDF x := by
    simp only [m]
    rw [mgf_restrict_eq]
    simp
  have hm' : HasDerivAt m (∫ x in S, x * stdNormalPDF x) 0 := by
    convert hm using 1
    rw [setIntegral_stdGaussian]
    simp [mul_comm]
  have hdm' : HasDerivAt (deriv m) (∫ x in S, x ^ 2 * stdNormalPDF x) 0 := by
    convert hdm using 1
    rw [setIntegral_stdGaussian]
    simp [mul_comm]
  have hd := hdm'.div hm' (by rw [hm0]; exact hP.ne')
  have he : shiftedClassMean S = fun θ => deriv m θ / m θ := funext (shiftedClassMean_eq S)
  rw [he]
  convert hd using 1
  rw [hm0, show deriv m 0 = ∫ x in S, x * stdNormalPDF x by
    rw [deriv_mgf_restrict_eq]
    simp [mul_comm]]
  field_simp

/-- The difference quotient of the shifted subclass mean tends to the within subclass
variance. -/
theorem tendsto_shiftedClassMean_slope {S : Set ℝ} (hP : 0 < ∫ x in S, stdNormalPDF x) :
    Tendsto (fun θ => (shiftedClassMean S θ - shiftedClassMean S 0) / θ) (𝓝[≠] 0)
      (𝓝 ((∫ x in S, x ^ 2 * stdNormalPDF x) / (∫ x in S, stdNormalPDF x) -
        ((∫ x in S, x * stdNormalPDF x) / ∫ x in S, stdNormalPDF x) ^ 2)) := by
  refine (hasDerivAt_shiftedClassMean hP).tendsto_slope_zero.congr fun θ => ?_
  simp [div_eq_inv_mul]

/-- **The small shift limit of the proportion of bias removed.** For finitely many measurable
subclasses of positive probability and weights `wᵢ(θ) → Pᵢ`, the exact proportion
`1 - ∑ wᵢ(θ) (M₂ᵢ(θ) - M₁ᵢ) / θ` of the initial bias `θ` removed tends to `∑ Aᵢ² / Pᵢ` as
`θ → 0`. -/
theorem tendsto_biasReduction_shift {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] {s : ℝ → I} (hs : Measurable s)
    (hP : ∀ i, 0 < ∫ x in s ⁻¹' {i}, stdNormalPDF x) {w : ℝ → I → ℝ}
    (hw : ∀ i, Tendsto (fun θ => w θ i) (𝓝[≠] 0) (𝓝 (∫ x in s ⁻¹' {i}, stdNormalPDF x))) :
    Tendsto (fun θ => biasReduction (w θ) (fun i => shiftedClassMean (s ⁻¹' {i}) 0)
        (fun i => shiftedClassMean (s ⁻¹' {i}) θ) 0 θ) (𝓝[≠] 0)
      (𝓝 (betweenMoment (fun i => ∫ x in s ⁻¹' {i}, stdNormalPDF x)
        (fun i => ∫ x in s ⁻¹' {i}, x * stdNormalPDF x))) := by
  rw [← one_sub_within_stdNormal hs hP]
  have hlim := tendsto_finsetSum (Finset.univ : Finset I) fun i _ =>
    (hw i).mul (tendsto_shiftedClassMean_slope (hP i))
  refine (tendsto_const_nhds.sub hlim).congr fun θ => ?_
  simp only [biasReduction, remainingBias, sub_zero, Finset.sum_div, mul_div_assoc]

/-! ### Fine subclasses -/

/-- The second moment of a subclass about a point `g` is `S - 2 g A + g² P`. -/
theorem setIntegral_sub_sq (S : Set ℝ) (g : ℝ) :
    ∫ x in S, (x - g) ^ 2 * stdNormalPDF x =
      (∫ x in S, x ^ 2 * stdNormalPDF x) - 2 * g * (∫ x in S, x * stdNormalPDF x) +
        g ^ 2 * ∫ x in S, stdNormalPDF x := by
  have h2 := integrable_sq_mul_stdNormalPDF.integrableOn (s := S)
  have h1 := integrable_mul_stdNormalPDF.integrableOn (s := S)
  have h0 := integrable_stdNormalPDF.integrableOn (s := S)
  have e : ∀ x, (x - g) ^ 2 * stdNormalPDF x =
      (x ^ 2 * stdNormalPDF x - 2 * g * (x * stdNormalPDF x)) + g ^ 2 * stdNormalPDF x := by
    intro x
    ring
  simp_rw [e]
  rw [integral_add, integral_sub, integral_const_mul, integral_const_mul]
  exacts [h2, h1.const_mul _, h2.sub (h1.const_mul _), h0.const_mul _]

/-- **The subclass mean minimizes the second moment about a point**: `P σ² ≤ ∫_S (x - g)² φ`. -/
theorem within_le_setIntegral_sub_sq {S : Set ℝ} (hP : 0 < ∫ x in S, stdNormalPDF x) (g : ℝ) :
    (∫ x in S, stdNormalPDF x) *
        ((∫ x in S, x ^ 2 * stdNormalPDF x) / (∫ x in S, stdNormalPDF x) -
          ((∫ x in S, x * stdNormalPDF x) / (∫ x in S, stdNormalPDF x)) ^ 2) ≤
      ∫ x in S, (x - g) ^ 2 * stdNormalPDF x := by
  rw [setIntegral_sub_sq]
  set P := ∫ x in S, stdNormalPDF x
  set A := ∫ x in S, x * stdNormalPDF x
  have key : P * ((∫ x in S, x ^ 2 * stdNormalPDF x) / P - (A / P) ^ 2) =
      (∫ x in S, x ^ 2 * stdNormalPDF x) - 2 * g * A + g ^ 2 * P - (g * P - A) ^ 2 / P := by
    field_simp
    ring
  rw [key]
  have : 0 ≤ (g * P - A) ^ 2 / P := div_nonneg (sq_nonneg _) hP.le
  linarith

/-- The within subclass variance is nonnegative. -/
theorem within_nonneg {S : Set ℝ} (hP : 0 < ∫ x in S, stdNormalPDF x) :
    0 ≤ (∫ x in S, stdNormalPDF x) *
        ((∫ x in S, x ^ 2 * stdNormalPDF x) / (∫ x in S, stdNormalPDF x) -
          ((∫ x in S, x * stdNormalPDF x) / (∫ x in S, stdNormalPDF x)) ^ 2) := by
  set P := ∫ x in S, stdNormalPDF x
  set A := ∫ x in S, x * stdNormalPDF x
  have key : P * ((∫ x in S, x ^ 2 * stdNormalPDF x) / P - (A / P) ^ 2) =
      ∫ x in S, (x - A / P) ^ 2 * stdNormalPDF x := by
    rw [setIntegral_sub_sq]
    field_simp
    ring
  rw [key]
  exact setIntegral_nonneg_of_ae (ae_of_all _ fun x =>
    mul_nonneg (sq_nonneg _) (stdNormalPDF_pos x).le)

/-- The proportion `∑ Aᵢ² / Pᵢ` is at most `1`. -/
theorem betweenMoment_le_one {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] {s : ℝ → I} (hs : Measurable s)
    (hP : ∀ i, 0 < ∫ x in s ⁻¹' {i}, stdNormalPDF x) :
    betweenMoment (fun i => ∫ x in s ⁻¹' {i}, stdNormalPDF x)
      (fun i => ∫ x in s ⁻¹' {i}, x * stdNormalPDF x) ≤ 1 := by
  rw [← one_sub_within_stdNormal hs hP]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => within_nonneg (hP i)]

theorem stdNormalPDF_le_of_abs_le {x M : ℝ} (h : |x| ≤ M) : stdNormalPDF M ≤ stdNormalPDF x := by
  simp only [stdNormalPDF]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
  nlinarith [sq_abs x, abs_nonneg x]

/-- In an order connected subclass of probability at most `δ`, two points of `[-M, M]` are at
distance at most `δ / φ(M)`. -/
theorem abs_sub_le_of_ordConnected {S : Set ℝ} (hS : S.OrdConnected) {δ M x y : ℝ}
    (hPδ : ∫ x in S, stdNormalPDF x ≤ δ) (hx : x ∈ S) (hy : y ∈ S) (hxM : |x| ≤ M)
    (hyM : |y| ≤ M) : |x - y| ≤ δ / stdNormalPDF M := by
  rw [le_div_iff₀ (stdNormalPDF_pos M)]
  have hsub : Icc (min x y) (max x y) ⊆ S := hS.uIcc_subset hx hy
  have hle : ∫ z in Icc (min x y) (max x y), stdNormalPDF M ≤
      ∫ z in Icc (min x y) (max x y), stdNormalPDF z := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) integrable_stdNormalPDF.integrableOn
      measurableSet_Icc fun z hz => stdNormalPDF_le_of_abs_le ?_
    rw [abs_le]
    constructor
    · linarith [hz.1, le_min (abs_le.1 hxM).1 (abs_le.1 hyM).1]
    · linarith [hz.2, max_le (abs_le.1 hxM).2 (abs_le.1 hyM).2]
  rw [setIntegral_const, smul_eq_mul, volume_real_Icc_of_le min_le_max, max_sub_min_eq_abs] at hle
  have hmono : ∫ z in Icc (min x y) (max x y), stdNormalPDF z ≤ ∫ z in S, stdNormalPDF z :=
    setIntegral_mono_set integrable_stdNormalPDF.integrableOn
      (ae_of_all _ fun z => (stdNormalPDF_pos z).le) (Eventually.of_forall hsub)
  rw [abs_sub_comm]
  linarith

/-- **The within subclass variance of fine subclasses.** If every subclass is order connected
with probability at most `δ`, then for every `M ≥ 0` the average within subclass variance
`1 - ∑ Aᵢ² / Pᵢ` is at most `(δ / φ(M))² + 4 ∫_{x ∉ (-M, M]} x² φ`. -/
theorem one_sub_betweenMoment_le {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] {s : ℝ → I} (hs : Measurable s)
    (hconn : ∀ i, (s ⁻¹' {i}).OrdConnected) (hP : ∀ i, 0 < ∫ x in s ⁻¹' {i}, stdNormalPDF x)
    {δ : ℝ} (hδ : ∀ i, ∫ x in s ⁻¹' {i}, stdNormalPDF x ≤ δ) {M : ℝ} (hM : 0 ≤ M) :
    1 - betweenMoment (fun i => ∫ x in s ⁻¹' {i}, stdNormalPDF x)
        (fun i => ∫ x in s ⁻¹' {i}, x * stdNormalPDF x) ≤
      (δ / stdNormalPDF M) ^ 2 + 4 * ∫ x in (Ioc (-M) M)ᶜ, x ^ 2 * stdNormalPDF x := by
  classical
  let g : I → ℝ := fun i => if h : ∃ y ∈ s ⁻¹' {i}, |y| ≤ M then h.choose else 0
  have hg : ∀ i, |g i| ≤ M := by
    intro i
    by_cases h : ∃ y ∈ s ⁻¹' {i}, |y| ≤ M
    · simp only [g, h, ↓reduceDIte]
      exact h.choose_spec.2
    · simp only [g, h, ↓reduceDIte, abs_zero]
      exact hM
  have hgs : Measurable fun x => g (s x) := (measurable_of_finite g).comp hs
  have hφ : Measurable stdNormalPDF := continuous_stdNormalPDF.measurable
  have hint : Integrable fun x => (x - g (s x)) ^ 2 * stdNormalPDF x := by
    refine Integrable.mono' ((integrable_sq_mul_stdNormalPDF.const_mul 2).add
      (integrable_stdNormalPDF.const_mul (2 * M ^ 2)))
      (((measurable_id.sub hgs).pow_const 2).mul hφ).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have hpos := (stdNormalPDF_pos x).le
    have hg2 : g (s x) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg _) 2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hpos)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (x + g (s x))]
  have hbound : ∀ x, (x - g (s x)) ^ 2 * stdNormalPDF x ≤
      (δ / stdNormalPDF M) ^ 2 * stdNormalPDF x +
        (Ioc (-M) M)ᶜ.indicator (fun x => 4 * (x ^ 2 * stdNormalPDF x)) x := by
    intro x
    have hpos := (stdNormalPDF_pos x).le
    by_cases hx : x ∈ Ioc (-M) M
    · rw [indicator_of_notMem (by simpa using hx), add_zero]
      have hxM : |x| ≤ M := abs_le.2 ⟨hx.1.le, hx.2⟩
      have hex : ∃ y ∈ s ⁻¹' {s x}, |y| ≤ M := ⟨x, rfl, hxM⟩
      have hgx : g (s x) = hex.choose := by simp only [g, hex, ↓reduceDIte]
      have hd := abs_sub_le_of_ordConnected (hconn (s x)) (hδ (s x)) rfl hex.choose_spec.1 hxM
        hex.choose_spec.2
      rw [← hgx] at hd
      refine mul_le_mul_of_nonneg_right ?_ hpos
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    · rw [indicator_of_mem (by simpa using hx)]
      have hMx : M ≤ |x| := by
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
        rcases hx with h | h
        · rw [abs_of_nonpos (by linarith)]
          linarith
        · rw [abs_of_pos (by linarith)]
          linarith
      have hg2 : g (s x) ^ 2 ≤ x ^ 2 := by
        rw [← sq_abs, ← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hg _).trans hMx) 2
      have h4 : (x - g (s x)) ^ 2 ≤ 4 * x ^ 2 := by nlinarith [sq_nonneg (x + g (s x))]
      have : 0 ≤ (δ / stdNormalPDF M) ^ 2 * stdNormalPDF x := mul_nonneg (sq_nonneg _) hpos
      nlinarith
  have hint2 : Integrable fun x => (δ / stdNormalPDF M) ^ 2 * stdNormalPDF x +
      (Ioc (-M) M)ᶜ.indicator (fun x => 4 * (x ^ 2 * stdNormalPDF x)) x :=
    (integrable_stdNormalPDF.const_mul _).add
      ((integrable_sq_mul_stdNormalPDF.const_mul 4).indicator measurableSet_Ioc.compl)
  rw [← one_sub_within_stdNormal hs hP, sub_sub_cancel]
  calc ∑ i, (∫ x in s ⁻¹' {i}, stdNormalPDF x) *
          ((∫ x in s ⁻¹' {i}, x ^ 2 * stdNormalPDF x) / (∫ x in s ⁻¹' {i}, stdNormalPDF x) -
            ((∫ x in s ⁻¹' {i}, x * stdNormalPDF x) / (∫ x in s ⁻¹' {i}, stdNormalPDF x)) ^ 2)
      ≤ ∑ i, ∫ x in s ⁻¹' {i}, (x - g i) ^ 2 * stdNormalPDF x :=
        Finset.sum_le_sum fun i _ => within_le_setIntegral_sub_sq (hP i) (g i)
    _ = ∑ i, ∫ x in s ⁻¹' {i}, (x - g (s x)) ^ 2 * stdNormalPDF x := by
        refine Finset.sum_congr rfl fun i _ =>
          setIntegral_congr_fun (hs (measurableSet_singleton i)) fun x hx => ?_
        simp only [mem_preimage, mem_singleton_iff] at hx
        simp only [hx]
    _ = ∫ x, (x - g (s x)) ^ 2 * stdNormalPDF x := sum_setIntegral_preimage hs hint
    _ ≤ ∫ x, ((δ / stdNormalPDF M) ^ 2 * stdNormalPDF x +
          (Ioc (-M) M)ᶜ.indicator (fun x => 4 * (x ^ 2 * stdNormalPDF x)) x) :=
        integral_mono hint hint2 hbound
    _ = (δ / stdNormalPDF M) ^ 2 + 4 * ∫ x in (Ioc (-M) M)ᶜ, x ^ 2 * stdNormalPDF x := by
        rw [integral_add (integrable_stdNormalPDF.const_mul _)
          ((integrable_sq_mul_stdNormalPDF.const_mul 4).indicator measurableSet_Ioc.compl),
          integral_const_mul, integral_stdNormalPDF, integral_indicator measurableSet_Ioc.compl,
          integral_const_mul, mul_one]

/-- The tail second moment `∫_{x ∉ (-M, M]} x² φ` tends to `0` as `M → ∞`. -/
theorem tendsto_tail_sq_stdNormal :
    Tendsto (fun M : ℝ => ∫ x in (Ioc (-M) M)ᶜ, x ^ 2 * stdNormalPDF x) atTop (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral integrable_sq_mul_stdNormalPDF
    tendsto_neg_atTop_atBot tendsto_id
  rw [← sub_self (∫ x, x ^ 2 * stdNormalPDF x)]
  refine (tendsto_const_nhds.sub h).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with M hM
  rw [id, intervalIntegral.integral_of_le (by linarith),
    ← integral_add_compl measurableSet_Ioc integrable_sq_mul_stdNormalPDF]
  ring

/-- **Fine subclasses remove almost all of the variance.** For every `ε > 0` there is `δ > 0`
such that every finite measurable partition of the line into order connected subclasses of
positive probability at most `δ` has `1 - ε < ∑ Aᵢ² / Pᵢ ≤ 1`. -/
theorem exists_lt_betweenMoment {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (I : Type*) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
      (s : ℝ → I), Measurable s → (∀ i, (s ⁻¹' {i}).OrdConnected) →
      (∀ i, 0 < ∫ x in s ⁻¹' {i}, stdNormalPDF x) →
      (∀ i, ∫ x in s ⁻¹' {i}, stdNormalPDF x ≤ δ) →
      1 - ε < betweenMoment (fun i => ∫ x in s ⁻¹' {i}, stdNormalPDF x)
          (fun i => ∫ x in s ⁻¹' {i}, x * stdNormalPDF x) ∧
        betweenMoment (fun i => ∫ x in s ⁻¹' {i}, stdNormalPDF x)
          (fun i => ∫ x in s ⁻¹' {i}, x * stdNormalPDF x) ≤ 1 := by
  obtain ⟨M, hMt, hM⟩ := ((tendsto_tail_sq_stdNormal.eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / 8 by positivity))).and (eventually_ge_atTop 0)).exists
  have hφ := stdNormalPDF_pos M
  refine ⟨stdNormalPDF M * √(ε / 4), by positivity, fun I _ _ _ s hs hconn hP hδ =>
    ⟨?_, betweenMoment_le_one hs hP⟩⟩
  have h := one_sub_betweenMoment_le hs hconn hP hδ hM
  rw [mul_div_cancel_left₀ _ hφ.ne', sq_sqrt (by positivity)] at h
  linarith

/-- **`k` subclasses of equal probability.** For every `ε > 0` there is `K` such that for every
`k ≥ K`, every measurable partition of the line into `k` order connected subclasses of
probability `1 / k` has `1 - ε < ∑ Aᵢ² / Pᵢ ≤ 1`. -/
theorem exists_lt_betweenMoment_equal {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ s : ℝ → Fin k, Measurable s → (∀ i, (s ⁻¹' {i}).OrdConnected) →
      (∀ i, ∫ x in s ⁻¹' {i}, stdNormalPDF x = 1 / k) →
      1 - ε < betweenMoment (fun i => ∫ x in s ⁻¹' {i}, stdNormalPDF x)
          (fun i => ∫ x in s ⁻¹' {i}, x * stdNormalPDF x) ∧
        betweenMoment (fun i => ∫ x in s ⁻¹' {i}, stdNormalPDF x)
          (fun i => ∫ x in s ⁻¹' {i}, x * stdNormalPDF x) ≤ 1 := by
  obtain ⟨δ, hδ, h⟩ := exists_lt_betweenMoment hε
  refine ⟨⌈δ⁻¹⌉₊ + 1, fun k hk s hs hconn hP => h (Fin k) s hs hconn (fun i => ?_) fun i => ?_⟩
  · rw [hP i]
    have : (0 : ℝ) < k := by exact_mod_cast (Nat.succ_pos _).trans_le hk
    positivity
  · rw [hP i]
    have hk' : δ⁻¹ < k := by
      calc δ⁻¹ ≤ ⌈δ⁻¹⌉₊ := Nat.le_ceil _
        _ < ⌈δ⁻¹⌉₊ + 1 := by linarith
        _ ≤ k := by exact_mod_cast hk
    rw [one_div]
    exact (inv_lt_of_inv_lt₀ hδ hk').le

end Subclassification

end CausalInference
