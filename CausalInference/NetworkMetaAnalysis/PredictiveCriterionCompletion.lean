/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.PredictiveCriterionNormalMeanLoo
public import CausalInference.NetworkMetaAnalysis.LinearModelMetaAnalysis

/-!
# Expected leave one out and plug in criteria in the normal mean model

Data `y₁, …, yₙ` i.i.d. `N(θ, s)`, `n ≥ 2`, `s > 0` known, flat prior, so the posterior is
`N(ȳ, s/n)` (`flatMeanPosterior`) and the posterior without `yᵢ` is `N(ȳ₋ᵢ, s/(n - 1))`
(`looMeanPosterior`). New data are `ỹᵢ ~ N(θ, s)` independent. Expectations are over the data.

* **Data moments**: `E S = (n - 1) s` and `E (ȳ - c)² = (θ - c)² + s/n`
  (`iidNormal_withinSS_moments`, `iidNormal_regMean_moments`).
* **Leave one out**: `E lppd_loo = -n log(2π s)/2 + (n/2) log(1 - 1/n) - n/2`
  (`integral_lppdLoo_flat`) and
  `E p_loo = -(n/2) (log(1 + 1/n) + log(1 - 1/n)) + n/(n + 1)` (`integral_pLoo_flat`).
* **Out of sample**: `E elppd = -n log(2π s)/2 - (n/2) log(1 + 1/n) - n/2`
  (`integral_elppd_flat`). The gap `E elppd - E lppd_loo = -(n/2) log(1 - 1/n²)` is positive:
  leave one out underestimates the expected out of sample predictive density on average, and
  `1/(2n) ≤ E elppd - E lppd_loo ≤ n/(2(n² - 1))`, that is, per observation the gap is between
  `1/(2n²)` and `1/(2(n² - 1))` (`integral_elppd_sub_lppdLoo_flat`).
* **The plug in criterion**: `E (log p(y | ȳ) - 1) = E elpd_ȳ = -n log(2π s)/2 - (n + 1)/2`, so
  `AIC = -2 log p(y | ȳ) + 2` is exactly unbiased for `-2 elpd_ȳ`, the expected out of sample
  deviance of the plug in predictive density (`integral_aic_flat`). Against the Bayesian target,
  `E elppd - E (log p(y | ȳ) - 1) = 1/2 - (n/2) log(1 + 1/n)`, which lies in `(0, 1/(2(n + 1))]`
  (`integral_elppd_sub_logLik_flat`).

## References

* A. Gelman, J. Hwang and A. Vehtari, *Understanding predictive information criteria for
  Bayesian models*, Statistics and Computing 24 (2014), 997 to 1016.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

variable {ι : Type*} [Fintype ι]

/-! ### Data moments -/

section Moments

variable {s : ℝ} (hs : 0 < s) (θ : ℝ)
include hs

/-- Second moments of i.i.d. normal data: square integrable coordinates with mean `θ` and
`E (yᵢ - θ)(yⱼ - θ) = s 1{i = j}`. -/
theorem iidNormal_second_moments [DecidableEq ι] :
    (∀ i, MemLp (fun y : ι → ℝ => y i) 2 (Measure.pi fun _ : ι => gaussianReal θ s.toNNReal)) ∧
      (∀ i, ∫ y, y i ∂(Measure.pi fun _ : ι => gaussianReal θ s.toNNReal) = θ) ∧
      ∀ i j, ∫ y, (y i - θ) * (y j - θ) ∂(Measure.pi fun _ : ι => gaussianReal θ s.toNNReal) =
        if i = j then s else 0 := by
  have h := isLinearModel_pi_gaussian (onesDesign ι) (v := fun _ => s) fun _ => hs
  have hX : (onesDesign ι *ᵥ fun _ : Unit => θ) = fun _ => θ := by
    rw [onesDesign_mulVec]
  have hmem := h.memLp (fun _ => θ)
  have hint := h.integral_eq (fun _ => θ)
  have hcov := h.covMatrix_eq (fun _ => θ)
  simp only [hX] at hmem hint hcov
  refine ⟨hmem, hint, fun i j => ?_⟩
  have hc := congrFun (congrFun hcov i) j
  simp only [BiasAnalysis.MeasurementError.covMatrix, Matrix.of_apply, covariance, hint,
    diagonal_apply] at hc
  exact hc

omit hs in
/-- `ȳ - θ = ∑ᵢ (yᵢ - θ)/n`. -/
lemma regMean_sub_eq [Nonempty ι] (y : ι → ℝ) :
    MetaAnalysis.regMean y - θ = (∑ i, (y i - θ)) / Fintype.card ι := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [MetaAnalysis.regMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

/-- **Moments of the sample mean**: `E (ȳ - c)² = (θ - c)² + s/n`, with `(ȳ - c)²` integrable. -/
theorem iidNormal_regMean_moments [Nonempty ι] (c : ℝ) :
    Integrable (fun y : ι → ℝ => (MetaAnalysis.regMean y - c) ^ 2)
        (Measure.pi fun _ : ι => gaussianReal θ s.toNNReal) ∧
      ∫ y, (MetaAnalysis.regMean y - c) ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal θ s.toNNReal) =
        (θ - c) ^ 2 + s / Fintype.card ι := by
  classical
  obtain ⟨hmem, hint, hcov⟩ := iidNormal_second_moments (ι := ι) hs θ
  set P := Measure.pi fun _ : ι => gaussianReal θ s.toNNReal
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have he : ∀ i, MemLp (fun y : ι → ℝ => y i - θ) 2 P := fun i => (hmem i).sub (memLp_const θ)
  have hee : ∀ i j, Integrable (fun y : ι → ℝ => (y i - θ) * (y j - θ)) P := fun i j =>
    (he i).integrable_mul (he j)
  have he1 : ∀ i, Integrable (fun y : ι → ℝ => y i - θ) P := fun i => (he i).integrable one_le_two
  have hE1 : ∀ i, ∫ y, (y i - θ) ∂P = 0 := fun i => by
    rw [integral_sub ((hmem i).integrable one_le_two) (integrable_const θ), hint, integral_const,
      probReal_univ, one_smul, sub_self]
  -- the decomposition
  have e : (fun y : ι → ℝ => (MetaAnalysis.regMean y - c) ^ 2) = fun y =>
      (1 / (Fintype.card ι : ℝ) ^ 2) * (∑ i, ∑ j, (y i - θ) * (y j - θ)) +
        (2 * (θ - c) / Fintype.card ι) * (∑ i, (y i - θ)) + (θ - c) ^ 2 := by
    funext y
    have h1 := regMean_sub_eq θ y
    rw [← Finset.sum_mul_sum, show MetaAnalysis.regMean y - c =
      (MetaAnalysis.regMean y - θ) + (θ - c) by ring, h1]
    field_simp
    ring
  have hI2 : Integrable (fun y : ι → ℝ => ∑ i, ∑ j, (y i - θ) * (y j - θ)) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hee i j
  have hI1 : Integrable (fun y : ι → ℝ => ∑ i, (y i - θ)) P :=
    integrable_finsetSum _ fun i _ => he1 i
  have hA : Integrable (fun y : ι → ℝ => (1 / (Fintype.card ι : ℝ) ^ 2) *
      (∑ i, ∑ j, (y i - θ) * (y j - θ))) P := hI2.const_mul _
  have hB : Integrable (fun y : ι → ℝ => (2 * (θ - c) / Fintype.card ι) * (∑ i, (y i - θ))) P :=
    hI1.const_mul _
  have hAB : Integrable (fun y : ι → ℝ => (1 / (Fintype.card ι : ℝ) ^ 2) *
      (∑ i, ∑ j, (y i - θ) * (y j - θ)) +
        (2 * (θ - c) / Fintype.card ι) * (∑ i, (y i - θ))) P := hA.add hB
  refine ⟨?_, ?_⟩
  · rw [e]
    exact hAB.add (integrable_const _)
  · rw [e, integral_add hAB (integrable_const _), integral_add hA hB, integral_const_mul,
      integral_const_mul,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hee i j,
      integral_finsetSum _ fun i _ => he1 i, integral_const, probReal_univ, one_smul]
    simp_rw [integral_finsetSum _ fun j _ => hee _ j, hcov, hE1]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_zero, add_zero]
    field_simp
    ring

/-- **The within sum of squares**: `E S = (n - 1) s`, with `S` integrable. -/
theorem iidNormal_withinSS_moments [Nonempty ι] :
    Integrable (fun y : ι → ℝ => withinSS y) (Measure.pi fun _ : ι => gaussianReal θ s.toNNReal) ∧
      ∫ y, withinSS y ∂(Measure.pi fun _ : ι => gaussianReal θ s.toNNReal) =
        (Fintype.card ι - 1) * s := by
  classical
  obtain ⟨hmem, hint, hcov⟩ := iidNormal_second_moments (ι := ι) hs θ
  obtain ⟨hm1, hm2⟩ := iidNormal_regMean_moments (ι := ι) hs θ θ
  set P := Measure.pi fun _ : ι => gaussianReal θ s.toNNReal
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have he : ∀ i, MemLp (fun y : ι → ℝ => y i - θ) 2 P := fun i => (hmem i).sub (memLp_const θ)
  have hsq : ∀ i, Integrable (fun y : ι → ℝ => (y i - θ) * (y i - θ)) P := fun i =>
    (he i).integrable_mul (he i)
  have e : (fun y : ι → ℝ => withinSS y) = fun y =>
      ∑ i, (y i - θ) * (y i - θ) - Fintype.card ι * (MetaAnalysis.regMean y - θ) ^ 2 := by
    funext y
    have := sum_sq_sub_eq y θ
    simp only [sq] at this ⊢
    linarith
  have hI : Integrable (fun y : ι → ℝ => ∑ i, (y i - θ) * (y i - θ)) P :=
    integrable_finsetSum _ fun i _ => hsq i
  refine ⟨?_, ?_⟩
  · rw [e]; exact hI.sub (hm1.const_mul _)
  · rw [e, integral_sub hI (hm1.const_mul _), integral_const_mul, hm2,
      integral_finsetSum _ fun i _ => hsq i]
    simp_rw [hcov]
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_self]
    field_simp
    ring

end Moments

/-! ### Out of sample predictive densities for a fixed data set -/

section OutOfSample

variable {s : ℝ} (hs : 0 < s) (θ : ℝ)
include hs

/-- **The out of sample predictive density of a normal posterior**: for the posterior `N(c, v)`
and new data `ỹᵢ ~ N(θ, s)`, `elppd = n (-log(2π (s + v))/2 - ((θ - c)² + s)/(2 (s + v)))`. -/
theorem elppd_normalMean_gaussianReal {c v : ℝ} (hv : 0 ≤ v) :
    elppd (gaussianReal c v.toNNReal) (normalMeanDensity s)
        (fun _ : ι => gaussianReal θ s.toNNReal) =
      Fintype.card ι * (-Real.log (2 * Real.pi * (s + v)) / 2 -
        ((θ - c) ^ 2 + s) / (2 * (s + v))) := by
  have hw : 0 < s + v := by linarith
  have hpt : ∀ z, Real.log (predictiveDensity (gaussianReal c v.toNNReal) (normalMeanDensity s) z)
      = -Real.log (2 * Real.pi * (s + v)) / 2 + (-(1 / (2 * (s + v)))) * (c - z) ^ 2 := by
    intro z
    rw [normalMeanDensity, predictiveDensity_normalDensity hs measurable_id hv Measure.map_id',
      log_gaussianPDFReal hw]
    simp only [id]
    ring
  have hint := (memLp_sq_sub_gaussianReal θ c s.toNNReal).integrable one_le_two
  have hval : ∫ z, Real.log (predictiveDensity (gaussianReal c v.toNNReal)
      (normalMeanDensity s) z) ∂gaussianReal θ s.toNNReal =
      -Real.log (2 * Real.pi * (s + v)) / 2 - ((θ - c) ^ 2 + s) / (2 * (s + v)) := by
    simp_rw [hpt]
    rw [integral_add (integrable_const _) (hint.const_mul _), integral_const, integral_const_mul,
      integral_sq_sub_gaussianReal θ c hs.le, probReal_univ, one_smul]
    ring
  rw [elppd]
  simp only [hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The out of sample log density of the plug in estimate** `c`, for new data `ỹᵢ ~ N(θ, s)`:
`elpd_c = n (-log(2π s)/2 - ((θ - c)² + s)/(2s))`. -/
theorem elpdPlugIn_normalMean_gaussianReal (c : ℝ) :
    elpdPlugIn (normalMeanDensity s) c (fun _ : ι => gaussianReal θ s.toNNReal) =
      Fintype.card ι * (-Real.log (2 * Real.pi * s) / 2 - ((θ - c) ^ 2 + s) / (2 * s)) := by
  have h := elppd_normalMean_gaussianReal (ι := ι) hs θ (c := c) (v := 0) le_rfl
  rw [add_zero] at h
  rw [← h, elpdPlugIn, elppd]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [normalMeanDensity, predictiveDensity_normalDensity hs measurable_id le_rfl (m := c)
    (by rw [Real.toNNReal_zero, gaussianReal_zero_var]; exact Measure.map_id'), add_zero]
  rfl

end OutOfSample

/-! ### Expected criteria under the flat prior -/

section Expected

variable {s : ℝ} (hs : 0 < s) (hn : 2 ≤ Fintype.card ι) (θ : ℝ)
include hs hn

/-- **The expected leave one out log predictive density**:
`E lppd_loo = -n log(2π s)/2 + (n/2) log(1 - 1/n) - n/2`. -/
theorem integral_lppdLoo_flat :
    Integrable (fun y : ι → ℝ => lppdLoo (looMeanPosterior s y) (normalMeanDensity s) y)
        (Measure.pi fun _ : ι => gaussianReal θ s.toNNReal) ∧
      ∫ y, lppdLoo (looMeanPosterior s y) (normalMeanDensity s) y
          ∂(Measure.pi fun _ : ι => gaussianReal θ s.toNNReal) =
        -(Fintype.card ι * Real.log (2 * Real.pi * s)) / 2 +
          Fintype.card ι * Real.log (1 - 1 / Fintype.card ι) / 2 - Fintype.card ι / 2 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have h1 := card_sub_one_pos hn
  obtain ⟨hS, hES⟩ := iidNormal_withinSS_moments (ι := ι) hs θ
  have e : (fun y : ι → ℝ => lppdLoo (looMeanPosterior s y) (normalMeanDensity s) y) =
      fun y => (-(Fintype.card ι * Real.log (2 * Real.pi * s)) / 2 +
        Fintype.card ι * Real.log (1 - 1 / Fintype.card ι) / 2) +
        (-(Fintype.card ι / (2 * s * (Fintype.card ι - 1)))) * withinSS y := by
    funext y
    rw [lppdLoo_looMeanPosterior hs hn y]
    ring
  rw [e]
  refine ⟨(integrable_const _).add (hS.const_mul _), ?_⟩
  rw [integral_add (integrable_const _) (hS.const_mul _), integral_const, integral_const_mul,
    hES, probReal_univ, one_smul]
  field_simp
  ring

/-- **The expected `lppd`** under the flat prior:
`E lppd = -n log(2π s)/2 - (n/2) log(1 + 1/n) - n (n - 1)/(2 (n + 1))`. -/
theorem integral_lppd_flat :
    Integrable (fun y : ι → ℝ => lppd (flatMeanPosterior s y) (normalMeanDensity s) y)
        (Measure.pi fun _ : ι => gaussianReal θ s.toNNReal) ∧
      ∫ y, lppd (flatMeanPosterior s y) (normalMeanDensity s) y
          ∂(Measure.pi fun _ : ι => gaussianReal θ s.toNNReal) =
        -(Fintype.card ι * Real.log (2 * Real.pi * s)) / 2 -
          Fintype.card ι * Real.log (1 + 1 / Fintype.card ι) / 2 -
          Fintype.card ι * (Fintype.card ι - 1) / (2 * (Fintype.card ι + 1)) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hN := card_pos_real (ι := ι)
  obtain ⟨hS, hES⟩ := iidNormal_withinSS_moments (ι := ι) hs θ
  have e : (fun y : ι → ℝ => lppd (flatMeanPosterior s y) (normalMeanDensity s) y) =
      fun y => (-(Fintype.card ι * Real.log (2 * Real.pi * s)) / 2 -
        Fintype.card ι * Real.log (1 + 1 / Fintype.card ι) / 2) +
        (-(Fintype.card ι / (2 * s * (Fintype.card ι + 1)))) * withinSS y := by
    funext y
    rw [lppd_flatMeanPosterior hs y]
    ring
  rw [e]
  refine ⟨(integrable_const _).add (hS.const_mul _), ?_⟩
  rw [integral_add (integrable_const _) (hS.const_mul _), integral_const, integral_const_mul,
    hES, probReal_univ, one_smul]
  field_simp
  ring

/-- **The expected leave one out effective number of parameters**:
`E p_loo = -(n/2) (log(1 + 1/n) + log(1 - 1/n)) + n/(n + 1)`. -/
theorem integral_pLoo_flat :
    ∫ y, pLoo (flatMeanPosterior s y) (looMeanPosterior s y) (normalMeanDensity s) y
        ∂(Measure.pi fun _ : ι => gaussianReal θ s.toNNReal) =
      -(Fintype.card ι * (Real.log (1 + 1 / Fintype.card ι) +
        Real.log (1 - 1 / Fintype.card ι))) / 2 + Fintype.card ι / (Fintype.card ι + 1) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hN := card_pos_real (ι := ι)
  obtain ⟨hL, hEL⟩ := integral_lppd_flat hs hn θ
  obtain ⟨hO, hEO⟩ := integral_lppdLoo_flat hs hn θ
  simp only [pLoo]
  rw [integral_sub hL hO, hEL, hEO]
  field_simp
  ring

/-- **The expected out of sample log predictive density** under the flat prior, for new data
`ỹᵢ ~ N(θ, s)`: `E elppd = -n log(2π s)/2 - (n/2) log(1 + 1/n) - n/2`. -/
theorem integral_elppd_flat :
    Integrable (fun y : ι → ℝ => elppd (flatMeanPosterior s y) (normalMeanDensity s)
        (fun _ : ι => gaussianReal θ s.toNNReal))
        (Measure.pi fun _ : ι => gaussianReal θ s.toNNReal) ∧
      ∫ y, elppd (flatMeanPosterior s y) (normalMeanDensity s)
          (fun _ : ι => gaussianReal θ s.toNNReal)
          ∂(Measure.pi fun _ : ι => gaussianReal θ s.toNNReal) =
        -(Fintype.card ι * Real.log (2 * Real.pi * s)) / 2 -
          Fintype.card ι * Real.log (1 + 1 / Fintype.card ι) / 2 - Fintype.card ι / 2 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hN := card_pos_real (ι := ι)
  obtain ⟨hM, hEM⟩ := iidNormal_regMean_moments (ι := ι) hs θ θ
  have hv : 0 ≤ s / Fintype.card ι := by positivity
  have hlog : Real.log (2 * Real.pi * (s + s / Fintype.card ι)) =
      Real.log (2 * Real.pi * s) + Real.log (1 + 1 / Fintype.card ι) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have e : (fun y : ι → ℝ => elppd (flatMeanPosterior s y) (normalMeanDensity s)
      (fun _ : ι => gaussianReal θ s.toNNReal)) =
      fun y => (-(Fintype.card ι * Real.log (2 * Real.pi * s)) / 2 -
        Fintype.card ι * Real.log (1 + 1 / Fintype.card ι) / 2 -
        Fintype.card ι * s / (2 * (s + s / Fintype.card ι))) +
        (-(Fintype.card ι / (2 * (s + s / Fintype.card ι)))) *
          (MetaAnalysis.regMean y - θ) ^ 2 := by
    funext y
    rw [flatMeanPosterior, elppd_normalMean_gaussianReal hs θ hv, hlog]
    ring
  rw [e]
  refine ⟨(integrable_const _).add (hM.const_mul _), ?_⟩
  rw [integral_add (integrable_const _) (hM.const_mul _), integral_const, integral_const_mul,
    hEM, probReal_univ, one_smul, sub_self]
  field_simp
  ring

/-- **Leave one out underestimates the expected out of sample predictive density**:
`E elppd - E lppd_loo = -(n/2) log(1 - 1/n²)`, and `1/(2n) ≤ E elppd - E lppd_loo ≤
n/(2(n² - 1))`; per observation the gap is of order `1/n²`. -/
theorem integral_elppd_sub_lppdLoo_flat :
    let G := (∫ y, elppd (flatMeanPosterior s y) (normalMeanDensity s)
          (fun _ : ι => gaussianReal θ s.toNNReal)
          ∂(Measure.pi fun _ : ι => gaussianReal θ s.toNNReal)) -
        ∫ y, lppdLoo (looMeanPosterior s y) (normalMeanDensity s) y
          ∂(Measure.pi fun _ : ι => gaussianReal θ s.toNNReal)
    G = -(Fintype.card ι * Real.log (1 - 1 / (Fintype.card ι : ℝ) ^ 2)) / 2 ∧
      1 / (2 * Fintype.card ι) ≤ G ∧ G ≤ Fintype.card ι / (2 * ((Fintype.card ι : ℝ) ^ 2 - 1)) ∧
      0 < G := by
  intro G
  have hn' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hu : 0 < 1 - 1 / N ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have hG : G = -(N * Real.log (1 - 1 / N ^ 2)) / 2 := by
    simp only [G]
    rw [(integral_elppd_flat hs hn θ).2, (integral_lppdLoo_flat hs hn θ).2]
    have : Real.log (1 - 1 / N ^ 2) = Real.log (1 + 1 / N) + Real.log (1 - 1 / N) := by
      rw [← Real.log_mul (by positivity) (by
        rw [sub_ne_zero, ne_eq, eq_comm, div_eq_one_iff_eq (by positivity)]; linarith)]
      congr 1
      field_simp
      ring
    rw [this]
    ring
  -- `u ≤ -log(1 - u) ≤ u/(1 - u)` for `u = 1/n²`
  have hup := Real.log_le_sub_one_of_pos hu
  have hlo := Real.one_sub_inv_le_log_of_pos hu
  have hinv : 1 - (1 - 1 / N ^ 2)⁻¹ = -(1 / (N ^ 2 - 1)) := by
    have : N ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring
  rw [hinv] at hlo
  have hN0 : 0 < N := by linarith
  have hne : N ^ 2 - 1 ≠ 0 := by nlinarith
  have m1 := mul_le_mul_of_nonneg_left hup hN0.le
  have m2 := mul_le_mul_of_nonneg_left hlo hN0.le
  have e1 : N * (1 - 1 / N ^ 2 - 1) = -(1 / N) := by field_simp; ring
  have e2 : N / (2 * (N ^ 2 - 1)) = N * (1 / (N ^ 2 - 1)) / 2 := by field_simp
  have e3 : 1 / (2 * N) = (1 / N) / 2 := by rw [div_div, mul_comm]
  refine ⟨hG, ?_, ?_, ?_⟩
  · rw [hG, e3]
    linarith
  · rw [hG, e2]
    have : N * -(1 / (N ^ 2 - 1)) = -(N * (1 / (N ^ 2 - 1))) := by ring
    linarith
  · rw [hG]
    have : 0 < 1 / N := by positivity
    linarith

/-- **AIC is exactly unbiased for the plug in out of sample deviance**: `E AIC = E (-2 elpd_ȳ)`
with `AIC = -2 log p(y | ȳ) + 2`, both equal to `n log(2π s) + n + 1`. -/
theorem integral_aic_flat :
    ∫ y, aic (normalMeanDensity s) y (MetaAnalysis.regMean y) 1
        ∂(Measure.pi fun _ : ι => gaussianReal θ s.toNNReal) =
      -2 * ∫ y, elpdPlugIn (normalMeanDensity s) (MetaAnalysis.regMean y)
        (fun _ : ι => gaussianReal θ s.toNNReal)
        ∂(Measure.pi fun _ : ι => gaussianReal θ s.toNNReal) ∧
    ∫ y, aic (normalMeanDensity s) y (MetaAnalysis.regMean y) 1
        ∂(Measure.pi fun _ : ι => gaussianReal θ s.toNNReal) =
      Fintype.card ι * Real.log (2 * Real.pi * s) + Fintype.card ι + 1 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hN := card_pos_real (ι := ι)
  obtain ⟨hS, hES⟩ := iidNormal_withinSS_moments (ι := ι) hs θ
  obtain ⟨hM, hEM⟩ := iidNormal_regMean_moments (ι := ι) hs θ θ
  have ea : (fun y : ι → ℝ => aic (normalMeanDensity s) y (MetaAnalysis.regMean y) 1) =
      fun y => (Fintype.card ι * Real.log (2 * Real.pi * s) + 2) + (1 / s) * withinSS y := by
    funext y
    rw [aic, logLik_normalMeanDensity hs, sub_self]
    field_simp
    ring
  have ep : (fun y : ι → ℝ => elpdPlugIn (normalMeanDensity s) (MetaAnalysis.regMean y)
      (fun _ : ι => gaussianReal θ s.toNNReal)) =
      fun y => (-(Fintype.card ι * Real.log (2 * Real.pi * s)) / 2 - Fintype.card ι / 2) +
        (-(Fintype.card ι / (2 * s))) * (MetaAnalysis.regMean y - θ) ^ 2 := by
    funext y
    rw [elpdPlugIn_normalMean_gaussianReal hs θ]
    field_simp
    ring
  have hA : ∫ y, aic (normalMeanDensity s) y (MetaAnalysis.regMean y) 1
      ∂(Measure.pi fun _ : ι => gaussianReal θ s.toNNReal) =
      Fintype.card ι * Real.log (2 * Real.pi * s) + Fintype.card ι + 1 := by
    rw [ea, integral_add (integrable_const _) (hS.const_mul _), integral_const,
      integral_const_mul, hES, probReal_univ, one_smul]
    field_simp
    ring
  refine ⟨?_, hA⟩
  rw [hA, ep, integral_add (integrable_const _) (hM.const_mul _), integral_const,
    integral_const_mul, hEM, probReal_univ, one_smul, sub_self]
  field_simp
  ring

/-- **The plug in estimate against the Bayesian target**:
`E elppd - E (log p(y | ȳ) - 1) = 1/2 - (n/2) log(1 + 1/n)`, which lies in `(0, 1/(2(n + 1))]`. -/
theorem integral_elppd_sub_logLik_flat :
    let G := (∫ y, elppd (flatMeanPosterior s y) (normalMeanDensity s)
          (fun _ : ι => gaussianReal θ s.toNNReal)
          ∂(Measure.pi fun _ : ι => gaussianReal θ s.toNNReal)) -
        ((∫ y, logLik (normalMeanDensity s) y (MetaAnalysis.regMean y)
          ∂(Measure.pi fun _ : ι => gaussianReal θ s.toNNReal)) - 1)
    G = 1 / 2 - Fintype.card ι * Real.log (1 + 1 / Fintype.card ι) / 2 ∧ 0 < G ∧
      G ≤ 1 / (2 * (Fintype.card ι + 1)) := by
  intro G
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hN := card_pos_real (ι := ι)
  obtain ⟨hS, hES⟩ := iidNormal_withinSS_moments (ι := ι) hs θ
  have el : (fun y : ι → ℝ => logLik (normalMeanDensity s) y (MetaAnalysis.regMean y)) =
      fun y => (-(Fintype.card ι * Real.log (2 * Real.pi * s)) / 2) +
        (-(1 / (2 * s))) * withinSS y := by
    funext y
    rw [logLik_normalMeanDensity hs, sub_self]
    field_simp
    ring
  have hL : ∫ y, logLik (normalMeanDensity s) y (MetaAnalysis.regMean y)
      ∂(Measure.pi fun _ : ι => gaussianReal θ s.toNNReal) =
      -(Fintype.card ι * Real.log (2 * Real.pi * s)) / 2 - (Fintype.card ι - 1) / 2 := by
    rw [el, integral_add (integrable_const _) (hS.const_mul _), integral_const,
      integral_const_mul, hES, probReal_univ, one_smul]
    field_simp
    ring
  set N : ℝ := (Fintype.card ι : ℝ)
  have hG : G = 1 / 2 - N * Real.log (1 + 1 / N) / 2 := by
    simp only [G]
    rw [(integral_elppd_flat hs hn θ).2, hL]
    ring
  have hpos : 0 < 1 + 1 / N := by positivity
  have hup := Real.log_lt_sub_one_of_pos hpos (by
    rw [ne_eq, add_eq_left]; positivity)
  have hlo := Real.one_sub_inv_le_log_of_pos hpos
  have hinv : 1 - (1 + 1 / N)⁻¹ = 1 / (N + 1) := by
    field_simp; ring
  rw [hinv] at hlo
  refine ⟨hG, ?_, ?_⟩
  · rw [hG]
    have : N * (1 + 1 / N - 1) = 1 := by field_simp; ring
    nlinarith
  · rw [hG]
    have : N * (1 / (N + 1)) = 1 - 1 / (N + 1) := by field_simp; ring
    have h2 : 1 / (2 * (N + 1)) = (1 / (N + 1)) / 2 := by rw [div_div, mul_comm]
    rw [h2]
    nlinarith

end Expected

end NetworkMetaAnalysis

end CausalInference
