/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Stein's lemma

For `X ~ N(θ, σ²)` with `σ² > 0` and `g` absolutely continuous with derivative `g'` and
`E|g'(X)| < ∞`, **Stein's lemma** states `E[(X - θ) g(X)] = σ² E[g'(X)]`. The proof is the
Gaussian integration by parts: with the nonnegative kernel
`k(t, z) = (z - θ) 1{θ < t ≤ z} + (θ - z) 1{z < t ≤ θ}`, one has
`∫ g'(t) k(t, z) dt = (z - θ)(g(z) - g(θ))` and `∫ k(t, z) φ(z) dz = σ² φ(t)` for the density
`φ`, and Fubini exchanges the two integrations.

For a vector `X` of independent coordinates `Xᵢ ~ N(θᵢ, σ²)` and `g : ℝᵏ → ℝᵏ` whose coordinate
`gᵢ` is absolutely continuous in the `i`th variable for almost every value of the others, the
**multivariate form** is `E[(X - θ) ⬝ᵥ g(X)] = σ² E[div g(X)]`. With it the squared error of the
estimator `X + g(X)` of `θ` has the unbiased estimate `k σ² + ‖g(X)‖² + 2 σ² div g(X)` (Stein's
unbiased risk estimate).

## Main definitions

* `CausalInference.MetaAnalysis.sphericalNormal θ σ2`: the law `⊗ᵢ N(θᵢ, σ²)` on `ℝᵏ`.

## Main results

* `integrable_gaussianReal_iff_integrable_pdf_mul`: integrability under `N(θ, σ²)` is the
  Lebesgue integrability of `φ f`.
* `gaussian_upper_tail_first_moment`, `gaussian_lower_tail_first_moment`:
  `∫_t^∞ (z - θ) φ(z) dz = σ² φ(t)` for `t ≥ θ`, and the reflected identity.
* `stein_lemma_gaussianReal`: Stein's lemma in one dimension.
* `integral_sphericalNormal_insertNth`: Fubini along one coordinate of `sphericalNormal θ σ2`.
* `stein_lemma_sphericalNormal_coord`, `stein_lemma_sphericalNormal`: the multivariate form.
* `integral_sum_sq_sub_sphericalNormal`: `E‖X - θ‖² = k σ²`.
* `stein_unbiased_risk`: Stein's unbiased risk identity for `X + g(X)`.

## References

* C. M. Stein, *Estimation of the mean of a multivariate normal distribution*, Annals of
  Statistics 9 (1981).
-/

@[expose] public section

namespace CausalInference

namespace MetaAnalysis

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

/-! ### Gaussian integration by parts in one dimension -/

/-- Integrability under `N(θ, σ²)` with `σ² ≠ 0` is the Lebesgue integrability of `φ f` for the
density `φ`. -/
theorem integrable_gaussianReal_iff_integrable_pdf_mul {θ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {f : ℝ → ℝ} :
    Integrable f (gaussianReal θ v) ↔ Integrable (fun z ↦ gaussianPDFReal θ v z * f z) := by
  rw [gaussianReal_of_var_ne_zero θ hv, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF θ v) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul]

/-- **The upper tail of the first moment.** For `σ² > 0` and `t ≥ θ`,
`∫_t^∞ (z - θ) φ(z) dz = σ² φ(t)`, the integrand being integrable. Proof: `(z - θ) φ(z)` is the
nonnegative derivative of `-σ² φ`, which tends to `0` at `+∞`. -/
theorem gaussian_upper_tail_first_moment {θ c t : ℝ} (hc : 0 < c) (ht : θ ≤ t) :
    IntegrableOn (fun z ↦ (z - θ) * gaussianPDFReal θ c.toNNReal z) (Ioi t) ∧
    ∫ z in Ioi t, (z - θ) * gaussianPDFReal θ c.toNNReal z =
      c * gaussianPDFReal θ c.toNNReal t := by
  have hv : ((c.toNNReal : ℝ≥0) : ℝ) = c := Real.coe_toNNReal _ hc.le
  set K := (√(2 * Real.pi * c))⁻¹
  have hφ : gaussianPDFReal θ c.toNNReal = fun z ↦ K * Real.exp (-(z - θ) ^ 2 / (2 * c)) := by
    funext z
    simp only [gaussianPDFReal, hv, K]
  have hderiv : ∀ z, HasDerivAt (fun z ↦ -c * gaussianPDFReal θ c.toNNReal z)
      ((z - θ) * gaussianPDFReal θ c.toNNReal z) z := fun z ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ -(z - θ) ^ 2 / (2 * c))
        (-(2 * (z - θ)) / (2 * c)) z := by
      have := (((hasDerivAt_id z).sub_const θ).pow 2).neg.div_const (2 * c)
      convert this using 1
      · simp
      · simp
    have h2 := h1.exp.const_mul (-c * K)
    rw [hφ]
    convert h2 using 1
    · funext w
      ring
    · field_simp
  have htend : Tendsto (fun z ↦ -c * gaussianPDFReal θ c.toNNReal z) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ ↦ z - θ) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-θ) tendsto_id
    have h2 : Tendsto (fun z : ℝ ↦ -(z - θ) ^ 2 / (2 * c)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).comp h1)).atBot_div_const
        (by positivity)
    have := (Real.tendsto_exp_atBot.comp h2).const_mul (-c * K)
    rw [mul_zero] at this
    rw [hφ]
    convert this using 2 with z
    simp only [Function.comp_apply]
    ring
  have hnn : ∀ z ∈ Ioi t, 0 ≤ (z - θ) * gaussianPDFReal θ c.toNNReal z := fun z hz ↦
    mul_nonneg (by linarith [hz.out]) (gaussianPDFReal_nonneg _ _ _)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun z _ ↦ hderiv z) hnn htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun z _ ↦ hderiv z) hnn htend]
  ring

/-- **The lower tail of the first moment.** For `σ² > 0` and `t ≤ θ`,
`∫_{-∞}^t (θ - z) φ(z) dz = σ² φ(t)`. Proof: the reflection `z ↦ -z` maps `N(θ, σ²)` to
`N(-θ, σ²)`; apply `gaussian_upper_tail_first_moment`. -/
theorem gaussian_lower_tail_first_moment {θ c t : ℝ} (hc : 0 < c) (ht : t ≤ θ) :
    IntegrableOn (fun z ↦ (θ - z) * gaussianPDFReal θ c.toNNReal z) (Iio t) ∧
    ∫ z in Iio t, (θ - z) * gaussianPDFReal θ c.toNNReal z =
      c * gaussianPDFReal θ c.toNNReal t := by
  have hrefl : ∀ u, gaussianPDFReal θ c.toNNReal (-u) = gaussianPDFReal (-θ) c.toNNReal u :=
    fun u ↦ by simp only [gaussianPDFReal]; ring_nf
  obtain ⟨hI, hE⟩ := gaussian_upper_tail_first_moment (θ := -θ) (t := -t) hc (by linarith)
  set f := fun z ↦ (θ - z) * gaussianPDFReal θ c.toNNReal z
  have hfu' : (fun u ↦ f (-u)) = fun u ↦ (u - -θ) * gaussianPDFReal (-θ) c.toNNReal u := by
    funext u
    simp only [f, hrefl]
    ring
  constructor
  · have hI' : IntegrableOn (fun u ↦ f (-u)) (Ioi (-t)) := hfu' ▸ hI
    have h := ((integrable_indicator_iff measurableSet_Ioi).2 hI').comp_neg
    rw [← integrable_indicator_iff measurableSet_Iio]
    convert h using 1
    funext z
    by_cases hz : z < t <;> simp [indicator, hz]
  · rw [← integral_Iic_eq_integral_Iio, ← neg_neg t, ← integral_comp_neg_Ioi, hfu', hE,
      ← hrefl, neg_neg]

/-- **Stein's lemma.** Let `X ~ N(θ, σ²)` with `σ² > 0`, and let `g` be absolutely continuous
with derivative `g'`, in the form `g(z) = g(θ) + ∫_θ^z g'` with `g'` measurable, and
`E|g'(X)| < ∞`. Then `(X - θ) g(X)` is integrable and `E[(X - θ) g(X)] = σ² E[g'(X)]`. -/
theorem stein_lemma_gaussianReal {θ σ2 : ℝ} (hσ : 0 < σ2) {g g' : ℝ → ℝ} (hm : Measurable g')
    (hAC : ∀ z, g z = g θ + ∫ t in θ..z, g' t)
    (hint : Integrable g' (gaussianReal θ σ2.toNNReal)) :
    Integrable (fun z ↦ (z - θ) * g z) (gaussianReal θ σ2.toNNReal) ∧
    ∫ z, (z - θ) * g z ∂gaussianReal θ σ2.toNNReal =
      σ2 * ∫ z, g' z ∂gaussianReal θ σ2.toNNReal := by
  have hv : σ2.toNNReal ≠ 0 := by simp [hσ]
  set φ := gaussianPDFReal θ σ2.toNNReal with hφdef
  have hφ0 : ∀ z, 0 ≤ φ z := gaussianPDFReal_nonneg _ _
  set k : ℝ → ℝ → ℝ := fun t z ↦
    if θ < t then (if t ≤ z then z - θ else 0) else (if z < t then θ - z else 0) with hkdef
  have hk0 : ∀ t z, 0 ≤ k t z := fun t z ↦ by
    simp only [hkdef]
    split_ifs <;> linarith
  have hk1 : ∀ t, Integrable (fun z ↦ k t z * φ z) ∧ ∫ z, k t z * φ z = σ2 * φ t := fun t ↦ by
    by_cases ht : θ < t
    · obtain ⟨hI, hE⟩ := gaussian_upper_tail_first_moment (θ := θ) (t := t) hσ ht.le
      have heq : (fun z ↦ k t z * φ z) = (Ici t).indicator (fun z ↦ (z - θ) * φ z) := by
        funext z
        by_cases hz : t ≤ z <;> simp [hkdef, indicator, ht, hz]
      rw [heq, integrable_indicator_iff measurableSet_Ici, integral_indicator measurableSet_Ici,
        integral_Ici_eq_integral_Ioi, integrableOn_Ici_iff_integrableOn_Ioi]
      exact ⟨hI, hE⟩
    · obtain ⟨hI, hE⟩ := gaussian_lower_tail_first_moment (θ := θ) (t := t) hσ (not_lt.1 ht)
      have heq : (fun z ↦ k t z * φ z) = (Iio t).indicator (fun z ↦ (θ - z) * φ z) := by
        funext z
        by_cases hz : z < t <;> simp [hkdef, indicator, ht, hz]
      rw [heq, integrable_indicator_iff measurableSet_Iio, integral_indicator measurableSet_Iio]
      exact ⟨hI, hE⟩
  have hk3 : ∀ z, ∫ t, g' t * k t z = (z - θ) * (g z - g θ) := fun z ↦ by
    rw [hAC z, add_sub_cancel_left]
    by_cases hz : θ ≤ z
    · have heq : (fun t ↦ g' t * k t z) = (Ioc θ z).indicator (fun t ↦ (z - θ) * g' t) := by
        funext t
        simp only [hkdef, indicator, mem_Ioc]
        rcases lt_or_ge θ t with h1 | h1
        · by_cases h2 : t ≤ z
          · simp [h1, h2, mul_comm]
          · simp [h1, h2]
        · have h3 : ¬ z < t := by linarith
          simp [not_lt.2 h1, h3]
      rw [heq, integral_indicator measurableSet_Ioc, integral_const_mul,
        intervalIntegral.integral_of_le hz]
    · have hz' : z < θ := not_le.1 hz
      have heq : (fun t ↦ g' t * k t z) = (Ioc z θ).indicator (fun t ↦ (θ - z) * g' t) := by
        funext t
        simp only [hkdef, indicator, mem_Ioc]
        rcases lt_or_ge θ t with h1 | h1
        · have h2 : ¬ t ≤ z := by linarith
          have h3 : ¬ t ≤ θ := not_le.2 h1
          simp [h1, h2, h3]
        · by_cases h2 : z < t
          · simp [not_lt.2 h1, h1, h2, mul_comm]
          · simp [not_lt.2 h1, h2]
      rw [heq, integral_indicator measurableSet_Ioc, integral_const_mul,
        intervalIntegral.integral_symm, intervalIntegral.integral_of_le hz'.le]
      ring
  set F : ℝ × ℝ → ℝ := fun p ↦ g' p.1 * (k p.1 p.2 * φ p.2) with hFdef
  have hkm : Measurable (fun p : ℝ × ℝ ↦ k p.1 p.2) :=
    Measurable.ite (measurableSet_lt _root_.measurable_const measurable_fst)
      (Measurable.ite (measurableSet_le measurable_fst measurable_snd) (by fun_prop)
        _root_.measurable_const)
      (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by fun_prop)
        _root_.measurable_const)
  have hφm : Measurable φ := measurable_gaussianPDFReal _ _
  have hFm : Measurable F := (hm.comp measurable_fst).mul (hkm.mul (hφm.comp measurable_snd))
  have hφg : Integrable (fun t ↦ φ t * g' t) :=
    (integrable_gaussianReal_iff_integrable_pdf_mul hv).1 hint
  have hnorm : ∀ t z, ‖F (t, z)‖ = ‖g' t‖ * (k t z * φ z) := fun t z ↦ by
    simp only [hFdef, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hk0 t z), abs_of_nonneg (hφ0 z)]
  have hFint : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun t ↦ (hk1 t).1.const_mul (g' t), ?_⟩
    have : (fun t ↦ ∫ z, ‖F (t, z)‖) = fun t ↦ σ2 * ‖φ t * g' t‖ := by
      funext t
      simp only [hnorm]
      rw [integral_const_mul, (hk1 t).2, norm_mul, Real.norm_eq_abs (φ t),
        abs_of_nonneg (hφ0 t)]
      ring
    rw [this]
    exact hφg.norm.const_mul σ2
  have hswap : ∫ t, ∫ z, F (t, z) = ∫ z, ∫ t, F (t, z) := integral_integral_swap hFint
  have hL : ∫ t, ∫ z, F (t, z) = σ2 * ∫ t, φ t * g' t := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    change ∫ z, g' t * (k t z * φ z) = σ2 * (φ t * g' t)
    rw [integral_const_mul, (hk1 t).2]
    ring
  have hinner : ∀ z, ∫ t, F (t, z) = (z - θ) * (g z - g θ) * φ z := fun z ↦ by
    change ∫ t, g' t * (k t z * φ z) = _
    simp only [← mul_assoc]
    rw [integral_mul_const, hk3 z]
  have hR : Integrable (fun z ↦ ∫ t, F (t, z)) := hFint.integral_prod_right
  have hZ : Integrable (fun z : ℝ ↦ z - θ) (gaussianReal θ σ2.toNNReal) :=
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).sub (integrable_const θ)
  have hlin : Integrable (fun z ↦ φ z * (z - θ)) :=
    (integrable_gaussianReal_iff_integrable_pdf_mul hv).1 hZ
  have hmean0 : ∫ z, φ z * (z - θ) = 0 := by
    have h1 := integral_gaussianReal_eq_integral_smul (f := fun z : ℝ ↦ z - θ) (μ := θ) hv
    simp only [smul_eq_mul] at h1
    have hI : Integrable (fun x : ℝ ↦ x) (gaussianReal θ σ2.toNNReal) :=
      (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
    rw [← h1, integral_sub hI (integrable_const θ), integral_id_gaussianReal]
    simp
  have hpt : ∀ z, φ z * ((z - θ) * g z) = (∫ t, F (t, z)) + g θ * (φ z * (z - θ)) :=
    fun z ↦ by
      rw [hinner]
      ring
  constructor
  · rw [integrable_gaussianReal_iff_integrable_pdf_mul hv]
    exact (hR.add (hlin.const_mul (g θ))).congr (Eventually.of_forall fun z ↦ (hpt z).symm)
  · rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
    simp only [smul_eq_mul, ← hφdef, hpt]
    rw [integral_add hR (hlin.const_mul _), integral_const_mul, hmean0, mul_zero, add_zero,
      ← hswap, hL]

/-! ### Independent normal coordinates with a common variance -/

/-- The law `⊗ᵢ N(θᵢ, σ²)` of a vector of `k` independent normal coordinates with means `θᵢ`
and common variance `σ²`. -/
noncomputable def sphericalNormal {k : ℕ} (θ : Fin k → ℝ) (σ2 : ℝ) : Measure (Fin k → ℝ) :=
  Measure.pi fun i ↦ gaussianReal (θ i) σ2.toNNReal

instance {k : ℕ} (θ : Fin k → ℝ) (σ2 : ℝ) : IsProbabilityMeasure (sphericalNormal θ σ2) := by
  unfold sphericalNormal
  infer_instance

/-- **Fubini along one coordinate.** For `Fn` integrable under `⊗ⱼ N(θⱼ, σ²)` on `ℝⁿ⁺¹`, the
integral is the iterated integral over the other coordinates `w` and the `i`th coordinate `x`
of `Fn (insertNth i x w)`. -/
theorem integral_sphericalNormal_insertNth {n : ℕ} (θ : Fin (n + 1) → ℝ) (σ2 : ℝ)
    (i : Fin (n + 1)) {Fn : (Fin (n + 1) → ℝ) → ℝ} (hF : Integrable Fn (sphericalNormal θ σ2)) :
    ∫ y, Fn y ∂sphericalNormal θ σ2 =
      ∫ w, ∫ x, Fn (Fin.insertNth i x w) ∂gaussianReal (θ i) σ2.toNNReal
        ∂sphericalNormal (fun j ↦ θ (i.succAbove j)) σ2 := by
  have hmp := measurePreserving_piFinSuccAbove (fun j ↦ gaussianReal (θ j) σ2.toNNReal) i
  have h1 := (hmp.symm _).integral_comp' Fn
  have h2 : Integrable (fun z ↦ Fn ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i).symm z))
      ((gaussianReal (θ i) σ2.toNNReal).prod
        (Measure.pi fun j ↦ gaussianReal (θ (i.succAbove j)) σ2.toNNReal)) :=
    ((hmp.symm _).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  rw [sphericalNormal, ← h1, integral_prod_symm _ h2]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
  rfl

/-- **Stein's lemma for one coordinate.** Let `X ~ ⊗ⱼ N(θⱼ, σ²)` on `ℝᵏ` with `σ² > 0`, `i` a
coordinate, and `f, D : ℝᵏ → ℝ` with `D` measurable, `D(X)` and `(Xᵢ - θᵢ) f(X)` integrable, and
for almost every `y` the section `x ↦ f(y with yᵢ := x)` absolutely continuous with derivative
`x ↦ D(y with yᵢ := x)`. Then `E[(Xᵢ - θᵢ) f(X)] = σ² E[D(X)]`. -/
theorem stein_lemma_sphericalNormal_coord {k : ℕ} (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2)
    (i : Fin k) {f D : (Fin k → ℝ) → ℝ} (hDm : Measurable D)
    (hD : Integrable D (sphericalNormal θ σ2))
    (hf : Integrable (fun y ↦ (y i - θ i) * f y) (sphericalNormal θ σ2))
    (hAC : ∀ᵐ y ∂sphericalNormal θ σ2, ∀ x, f (Function.update y i x) =
      f (Function.update y i (θ i)) + ∫ t in θ i..x, D (Function.update y i t)) :
    ∫ y, (y i - θ i) * f y ∂sphericalNormal θ σ2 = σ2 * ∫ y, D y ∂sphericalNormal θ σ2 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := i.pos; omega⟩
  set N := gaussianReal (θ i) σ2.toNNReal
  set Pr := sphericalNormal (fun j ↦ θ (i.succAbove j)) σ2
  have hmp := measurePreserving_piFinSuccAbove (fun j ↦ gaussianReal (θ j) σ2.toNNReal) i
  -- the slices of `D` are integrable for almost every `w`
  have hDprod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ D (Fin.insertNth i p.1 p.2))
      (N.prod Pr) := by
    exact ((hmp.symm _).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hD
  have hDslice := hDprod.prod_left_ae
  -- the absolute continuity holds on almost every slice
  have hACp : ∀ᵐ p ∂N.prod Pr, ∀ x, f (Function.update (Fin.insertNth i p.1 p.2) i x) =
      f (Function.update (Fin.insertNth i p.1 p.2) i (θ i)) +
        ∫ t in θ i..x, D (Function.update (Fin.insertNth i p.1 p.2) i t) := by
    exact (hmp.symm _).quasiMeasurePreserving.ae hAC
  have hACw : ∀ᵐ w ∂Pr, ∀ x, f (Fin.insertNth i x w) =
      f (Fin.insertNth i (θ i) w) + ∫ t in θ i..x, D (Fin.insertNth i t w) := by
    obtain ⟨x₀, hx₀⟩ := (Measure.ae_ae_of_ae_prod hACp).exists
    filter_upwards [hx₀] with w hw
    simpa only [Fin.update_insertNth] using hw
  rw [integral_sphericalNormal_insertNth θ σ2 i hf, integral_sphericalNormal_insertNth θ σ2 i hD,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hACw, hDslice] with w hw hDw
  have hm : Measurable fun x ↦ D (Fin.insertNth i x w) :=
    hDm.comp ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i).symm.measurable.comp
      (measurable_id.prodMk measurable_const))
  have := (stein_lemma_gaussianReal hσ hm hw hDw).2
  simpa only [Fin.insertNth_apply_same] using this

/-- **Stein's lemma, multivariate form.** Let `X ~ ⊗ᵢ N(θᵢ, σ²)` on `ℝᵏ` with `σ² > 0` and
`g : ℝᵏ → ℝᵏ` such that, for every `i`, `∂ᵢgᵢ = Dᵢ` in the sense that for almost every `y` the
section `x ↦ gᵢ(y with yᵢ := x)` is absolutely continuous with derivative
`x ↦ Dᵢ(y with yᵢ := x)`, with `Dᵢ` measurable and `Dᵢ(X)`, `(Xᵢ - θᵢ) gᵢ(X)` integrable. Then
`E[(X - θ) ⬝ᵥ g(X)] = σ² E[div g(X)]`, where `div g = ∑ᵢ Dᵢ`. -/
theorem stein_lemma_sphericalNormal {k : ℕ} (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2)
    {g : (Fin k → ℝ) → Fin k → ℝ} {D : Fin k → (Fin k → ℝ) → ℝ} (hDm : ∀ i, Measurable (D i))
    (hD : ∀ i, Integrable (D i) (sphericalNormal θ σ2))
    (hg : ∀ i, Integrable (fun y ↦ (y i - θ i) * g y i) (sphericalNormal θ σ2))
    (hAC : ∀ i, ∀ᵐ y ∂sphericalNormal θ σ2, ∀ x, g (Function.update y i x) i =
      g (Function.update y i (θ i)) i + ∫ t in θ i..x, D i (Function.update y i t)) :
    ∫ y, (y - θ) ⬝ᵥ g y ∂sphericalNormal θ σ2 =
      σ2 * ∫ y, ∑ i, D i y ∂sphericalNormal θ σ2 := by
  simp only [dotProduct, Pi.sub_apply]
  rw [integral_finsetSum _ fun i _ ↦ hg i, integral_finsetSum _ fun i _ ↦ hD i,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    stein_lemma_sphericalNormal_coord θ hσ i (hDm i) (hD i) (hg i) (hAC i)

/-- Each coordinate of `⊗ⱼ N(θⱼ, σ²)` has a square integrable deviation from its mean. -/
theorem integrable_sq_sub_sphericalNormal {k : ℕ} (θ : Fin k → ℝ) (σ2 : ℝ) (i : Fin k) :
    Integrable (fun y : Fin k → ℝ ↦ (y i - θ i) ^ 2) (sphericalNormal θ σ2) := by
  have h : MemLp (fun x : ℝ ↦ x - θ i) 2 (gaussianReal (θ i) σ2.toNNReal) :=
    (memLp_id_gaussianReal' 2 (by simp)).sub (memLp_const (θ i))
  exact integrable_comp_eval (μ := fun j ↦ gaussianReal (θ j) σ2.toNNReal) h.integrable_sq

/-- Each coordinate of `⊗ⱼ N(θⱼ, σ²)` with `σ² ≥ 0` has variance `σ²`. -/
theorem integral_sq_sub_sphericalNormal {k : ℕ} (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 ≤ σ2)
    (i : Fin k) : ∫ y, (y i - θ i) ^ 2 ∂sphericalNormal θ σ2 = σ2 := by
  have h := integral_comp_eval (μ := fun j ↦ gaussianReal (θ j) σ2.toNNReal) (i := i)
    (f := fun x ↦ (x - θ i) ^ 2) (by fun_prop)
  rw [sphericalNormal, h]
  have := variance_eq_integral (X := id) (μ := gaussianReal (θ i) σ2.toNNReal)
    measurable_id.aemeasurable
  rw [variance_id_gaussianReal, Real.coe_toNNReal _ hσ] at this
  simpa [integral_id_gaussianReal] using this.symm

/-- **The risk of the unbiased estimate.** Under `⊗ᵢ N(θᵢ, σ²)` on `ℝᵏ` with `σ² ≥ 0`,
`E‖X - θ‖² = k σ²`. -/
theorem integral_sum_sq_sub_sphericalNormal {k : ℕ} (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 ≤ σ2) :
    ∫ y, ∑ i, (y i - θ i) ^ 2 ∂sphericalNormal θ σ2 = k * σ2 := by
  rw [integral_finsetSum _ fun i _ ↦ integrable_sq_sub_sphericalNormal θ σ2 i]
  simp [integral_sq_sub_sphericalNormal θ hσ]

/-- **Stein's unbiased risk identity.** Under the hypotheses of `stein_lemma_sphericalNormal`
and `E[gᵢ(X)²] < ∞` for every `i`, the estimator `X + g(X)` of `θ` has integrable squared error
and `E‖X + g(X) - θ‖² = E[k σ² + ‖g(X)‖² + 2 σ² div g(X)]`: the expression inside the
expectation is an unbiased estimate of the risk that does not involve `θ`. -/
theorem stein_unbiased_risk {k : ℕ} (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2)
    {g : (Fin k → ℝ) → Fin k → ℝ} {D : Fin k → (Fin k → ℝ) → ℝ} (hDm : ∀ i, Measurable (D i))
    (hD : ∀ i, Integrable (D i) (sphericalNormal θ σ2))
    (hg : ∀ i, Integrable (fun y ↦ (y i - θ i) * g y i) (sphericalNormal θ σ2))
    (hg2 : ∀ i, Integrable (fun y ↦ g y i ^ 2) (sphericalNormal θ σ2))
    (hAC : ∀ i, ∀ᵐ y ∂sphericalNormal θ σ2, ∀ x, g (Function.update y i x) i =
      g (Function.update y i (θ i)) i + ∫ t in θ i..x, D i (Function.update y i t)) :
    Integrable (fun y ↦ ∑ i, (y i + g y i - θ i) ^ 2) (sphericalNormal θ σ2) ∧
    ∫ y, ∑ i, (y i + g y i - θ i) ^ 2 ∂sphericalNormal θ σ2 =
      ∫ y, (k * σ2 + ∑ i, g y i ^ 2 + 2 * σ2 * ∑ i, D i y) ∂sphericalNormal θ σ2 := by
  set P := sphericalNormal θ σ2
  have hpt : ∀ y : Fin k → ℝ, ∑ i, (y i + g y i - θ i) ^ 2 =
      ∑ i, (y i - θ i) ^ 2 + 2 * ∑ i, (y i - θ i) * g y i + ∑ i, g y i ^ 2 := fun y ↦ by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h1 : Integrable (fun y ↦ ∑ i, (y i - θ i) ^ 2) P :=
    integrable_finsetSum _ fun i _ ↦ integrable_sq_sub_sphericalNormal θ σ2 i
  have h2 : Integrable (fun y ↦ ∑ i, (y i - θ i) * g y i) P := integrable_finsetSum _ fun i _ ↦ hg i
  have h3 : Integrable (fun y ↦ ∑ i, g y i ^ 2) P := integrable_finsetSum _ fun i _ ↦ hg2 i
  have h4 : Integrable (fun y ↦ ∑ i, D i y) P := integrable_finsetSum _ fun i _ ↦ hD i
  have hst := stein_lemma_sphericalNormal θ hσ hDm hD hg hAC
  simp only [dotProduct, Pi.sub_apply] at hst
  refine ⟨?_, ?_⟩
  · simp only [hpt]
    exact (h1.add (h2.const_mul 2)).add h3
  · simp only [hpt]
    rw [integral_add (f := fun y ↦ ∑ i, (y i - θ i) ^ 2 + 2 * ∑ i, (y i - θ i) * g y i)
        (h1.add (h2.const_mul 2)) h3,
      integral_add (f := fun y ↦ ∑ i, (y i - θ i) ^ 2) h1 (h2.const_mul 2),
      integral_const_mul, hst, integral_sum_sq_sub_sphericalNormal θ hσ.le,
      integral_add (f := fun y ↦ (k : ℝ) * σ2 + ∑ i, g y i ^ 2)
        ((integrable_const _).add h3) (h4.const_mul _),
      integral_add (f := fun _ ↦ (k : ℝ) * σ2) (integrable_const _) h3, integral_const_mul,
      integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    rw [integral_const_mul (2 * σ2)]
    ring

end MetaAnalysis

end CausalInference
