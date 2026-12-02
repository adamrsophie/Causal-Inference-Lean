/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.PredictiveCriterionNormalMeanLoo
public import CausalInference.NetworkMetaAnalysis.PredictiveCriterionLinearModel
public import CausalInference.NetworkMetaAnalysis.LinearModelExamples
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Examples of predictive criteria

* **A negative `p_DIC`**: one observation `y = 1` with density `φ(y; θ², 1)` and the posterior
  `(δ₋₁ + δ₁)/2`, whose mean is `0`: `p_DIC = -1` while `p_WAIC1 = 0` (`pDic_twoPoint`,
  `pWaic1_twoPoint`).
* **`lppd` above the maximized log likelihood**: the flat normal mean model with `s = 1` and
  `y = (-2, 2)` has `lppd - log p(y | ȳ) = 4/3 - log(3/2) > 0` (`lppd_gt_logLik_example`).
* **`p_WAIC1 - p_DIC` of either sign**: `8/3 - 2 log(3/2) > 0` for `y = (-2, 2)` and
  `-2 log(3/2) < 0` for `y = (0, 0)` (`pWaic1_sub_pDic_examples`).
* **Expectations in the normal mean model**, as the linear model with one column of ones and
  leverages `1/n`: `E p_WAIC2 = 1 - 1/(2n)`,
  `E p_WAIC1 = 1 - n log(1 + 1/n) + (n - 1)/(n + 1)`, `E lppd - E elppd = n/(n + 1)`,
  `E elppd - (E lppd - E p_WAIC2) = (n - 1)/(2n (n + 1))` (`1/12` for `n = 2`) and
  `E elppd - (E lppd - E p_WAIC1) = n/(n + 1) - n log(1 + 1/n) < 0`
  (`normalMean_expectations`, `normalMean_expected_gaps`).
* **A linear model with three observations** (`X3`): leverages `(5/6, 1/3, 5/6)`, `p_DIC = 2`,
  `E p_WAIC2 = 5/4` (`linearModel_X3_criteria`).
* **Separate estimation of `J` groups with one observation each** (flat priors, known
  standard deviations `σⱼ`), in standardized units: `p_WAIC1 = J (1 - log 2)`,
  `p_WAIC2 = J/2`, `p_DIC = J`, and `lppd - log p(y | θ̂) = -(J/2) log 2`
  (`noPooling_criteria`); for `J = 8`, `2.45 < 8 (1 - log 2) < 2.46`
  (`eightSchools_pWaic1_bounds`).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

/-! ### A negative `p_DIC` -/

section NegativePDic

/-- The posterior `(δ₋₁ + δ₁)/2`. -/
noncomputable def twoPointPosterior : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (-1) + Measure.dirac 1)

/-- The density `φ(y; θ², 1)`. -/
noncomputable def squareMeanDensity : ℝ → ℝ → ℝ := normalDensity (fun θ _ => θ ^ 2) id 1

theorem integral_twoPointPosterior (f : ℝ → ℝ) :
    ∫ θ, f θ ∂twoPointPosterior = (f (-1) + f 1) / 2 := by
  have hi : ∀ a : ℝ, Integrable f (Measure.dirac a) := fun a =>
    (integrable_const (f a)).congr (ae_eq_dirac f).symm
  rw [twoPointPosterior, integral_smul_measure, integral_add_measure (hi _) (hi _),
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

theorem integral_id_twoPointPosterior : ∫ θ, θ ∂twoPointPosterior = 0 := by
  rw [integral_twoPointPosterior]
  norm_num

theorem log_squareMeanDensity (θ : ℝ) :
    Real.log (squareMeanDensity θ 1) = -Real.log (2 * Real.pi * 1) / 2 - (1 - θ ^ 2) ^ 2 / 2 := by
  rw [squareMeanDensity, normalDensity, id, log_gaussianPDFReal one_pos]
  ring

/-- **`p_DIC = -1`** at the posterior mean `0`. -/
theorem pDic_twoPoint :
    pDic twoPointPosterior squareMeanDensity (fun _ : Unit => (1 : ℝ)) 0 = -1 := by
  simp only [pDic, logLik, Finset.univ_unique, Finset.sum_singleton]
  rw [integral_twoPointPosterior]
  simp only [log_squareMeanDensity]
  ring

/-- **`p_WAIC1 = 0`**: the likelihood takes the same value at `θ = ±1`. -/
theorem pWaic1_twoPoint :
    pWaic1 twoPointPosterior squareMeanDensity (fun _ : Unit => (1 : ℝ)) = 0 := by
  simp only [pWaic1, lppd, meanLogLik, predictiveDensity, Finset.univ_unique,
    Finset.sum_singleton]
  rw [integral_twoPointPosterior, integral_twoPointPosterior]
  have e : squareMeanDensity (-1) 1 = squareMeanDensity 1 1 := by
    simp [squareMeanDensity, normalDensity]
  rw [e]
  ring_nf

instance : IsProbabilityMeasure twoPointPosterior := by
  constructor
  rw [twoPointPosterior, smul_apply, add_apply, measure_univ, measure_univ,
    smul_eq_mul, one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

theorem integrable_twoPointPosterior (f : ℝ → ℝ) : Integrable f twoPointPosterior := by
  have hi : ∀ a : ℝ, Integrable f (Measure.dirac a) := fun a =>
    (integrable_const (f a)).congr (ae_eq_dirac f).symm
  exact ((hi (-1)).add_measure (hi 1)).smul_measure (by simp)

theorem logLik_squareMeanDensity (θ : ℝ) :
    logLik squareMeanDensity (fun _ : Unit => (1 : ℝ)) θ =
      -Real.log (2 * Real.pi * 1) / 2 - (1 - θ ^ 2) ^ 2 / 2 := by
  simp [logLik, log_squareMeanDensity]

theorem isMaxOn_logLik_squareMeanDensity :
    IsMaxOn (logLik squareMeanDensity (fun _ : Unit => (1 : ℝ))) Set.univ 1 := by
  refine isMaxOn_iff.2 fun θ _ => ?_
  rw [logLik_squareMeanDensity, logLik_squareMeanDensity]
  nlinarith [sq_nonneg (1 - θ ^ 2)]

/-- **The general facts for the posterior `(δ₋₁ + δ₁)/2` and the density `φ(1; θ², 1)`**:
`E_π log p(y | θ) ≤ lppd`, `p_WAIC1 ≥ 0`, the likelihood is almost surely constant (the equality
case of `p_WAIC1 = 0`), `p_DIC ≥ 0` at the maximum likelihood estimate `θ̂ = 1` (while it is `-1`
at the posterior mean), `log E_π p(y | θ) ≤ log p(y | θ̂)` and `lppd ≤ log p(y | θ̂)`. -/
theorem twoPoint_general_facts :
    meanLogLik twoPointPosterior squareMeanDensity (fun _ : Unit => (1 : ℝ)) ≤
        lppd twoPointPosterior squareMeanDensity (fun _ : Unit => (1 : ℝ)) ∧
      0 ≤ pWaic1 twoPointPosterior squareMeanDensity (fun _ : Unit => (1 : ℝ)) ∧
      (∀ i : Unit, ∃ c, ∀ᵐ θ ∂twoPointPosterior,
        squareMeanDensity θ ((fun _ : Unit => (1 : ℝ)) i) = c) ∧
      0 ≤ pDic twoPointPosterior squareMeanDensity (fun _ : Unit => (1 : ℝ)) 1 ∧
      Real.log (∫ θ, Real.exp (logLik squareMeanDensity (fun _ : Unit => (1 : ℝ)) θ)
          ∂twoPointPosterior) ≤ logLik squareMeanDensity (fun _ : Unit => (1 : ℝ)) 1 ∧
      lppd twoPointPosterior squareMeanDensity (fun _ : Unit => (1 : ℝ)) ≤
        ∑ _ : Unit, Real.log (squareMeanDensity 1 1) := by
  have hpos : ∀ θ (i : Unit), 0 < squareMeanDensity θ ((fun _ : Unit => (1 : ℝ)) i) :=
    fun θ _ => normalDensity_pos one_pos θ _
  have hint : ∀ i : Unit, Integrable
      (fun θ => squareMeanDensity θ ((fun _ : Unit => (1 : ℝ)) i)) twoPointPosterior :=
    fun _ => integrable_twoPointPosterior _
  have hlog : ∀ i : Unit, Integrable
      (fun θ => Real.log (squareMeanDensity θ ((fun _ : Unit => (1 : ℝ)) i)))
        twoPointPosterior := fun _ => integrable_twoPointPosterior _
  have hM : ∀ θ (i : Unit), squareMeanDensity θ ((fun _ : Unit => (1 : ℝ)) i) ≤
      (fun _ : Unit => squareMeanDensity 1 1) i := by
    intro θ _
    refine (Real.log_le_log_iff (hpos θ ()) (hpos 1 ())).1 ?_
    simp only [log_squareMeanDensity]
    nlinarith [sq_nonneg (1 - θ ^ 2)]
  exact ⟨meanLogLik_le_lppd hpos hint hlog, pWaic1_nonneg hpos hint hlog,
    (pWaic1_eq_zero_iff hpos hint hlog).1 pWaic1_twoPoint,
    pDic_nonneg_of_isMaxOn isMaxOn_logLik_squareMeanDensity (integrable_twoPointPosterior _),
    log_integral_exp_logLik_le isMaxOn_logLik_squareMeanDensity (integrable_twoPointPosterior _),
    lppd_le_sum_log_of_le hpos hint hM⟩

end NegativePDic

/-! ### The flat normal mean model -/

section FlatNormalMean

theorem regMean_pair (a b : ℝ) : MetaAnalysis.regMean ![a, b] = (a + b) / 2 := by
  simp [MetaAnalysis.regMean, Fin.sum_univ_succ]

theorem withinSS_pair (a b : ℝ) : withinSS ![a, b] = (a - b) ^ 2 / 2 := by
  simp only [withinSS, regMean_pair, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

theorem log_three_halves_le : Real.log (1 + 1 / 2) ≤ 1 / 2 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 2)
  linarith

theorem log_three_halves_pos : 0 < Real.log (1 + 1 / 2) := Real.log_pos (by norm_num)

/-- **`lppd` exceeds the maximized log likelihood**: `s = 1`, `y = (-2, 2)`,
`lppd - log p(y | ȳ) = 4/3 - log(3/2) > 0`. -/
theorem lppd_gt_logLik_example :
    lppd (flatMeanPosterior 1 ![-2, 2]) (normalMeanDensity 1) ![-2, 2] -
        logLik (normalMeanDensity 1) ![-2, 2] (MetaAnalysis.regMean ![(-2 : ℝ), 2]) =
      4 / 3 - Real.log (1 + 1 / 2) ∧
    logLik (normalMeanDensity 1) ![-2, 2] (MetaAnalysis.regMean ![(-2 : ℝ), 2]) <
      lppd (flatMeanPosterior 1 ![-2, 2]) (normalMeanDensity 1) ![-2, 2] := by
  have e : lppd (flatMeanPosterior 1 ![-2, 2]) (normalMeanDensity 1) ![-2, 2] -
      logLik (normalMeanDensity 1) ![-2, 2] (MetaAnalysis.regMean ![(-2 : ℝ), 2]) =
      4 / 3 - Real.log (1 + 1 / 2) := by
    rw [lppd_sub_logLik_flatMeanPosterior one_pos, withinSS_pair]
    simp only [Fintype.card_fin]
    ring_nf
  refine ⟨e, ?_⟩
  linarith [log_three_halves_le]

/-- **`p_WAIC1 - p_DIC` takes both signs** in the flat normal mean model with `s = 1`, `n = 2`:
`8/3 - 2 log(3/2) > 0` for `y = (-2, 2)` and `-2 log(3/2) < 0` for `y = (0, 0)`. -/
theorem pWaic1_sub_pDic_examples :
    0 < pWaic1 (flatMeanPosterior 1 ![-2, 2]) (normalMeanDensity 1) ![-2, 2] -
        pDic (flatMeanPosterior 1 ![-2, 2]) (normalMeanDensity 1) ![-2, 2]
          (MetaAnalysis.regMean ![(-2 : ℝ), 2]) ∧
      pWaic1 (flatMeanPosterior 1 ![0, 0]) (normalMeanDensity 1) ![0, 0] -
        pDic (flatMeanPosterior 1 ![0, 0]) (normalMeanDensity 1) ![0, 0]
          (MetaAnalysis.regMean ![(0 : ℝ), 0]) < 0 := by
  rw [pWaic1_sub_pDic_flatMeanPosterior one_pos, pWaic1_sub_pDic_flatMeanPosterior one_pos,
    withinSS_pair, withinSS_pair]
  simp only [Fintype.card_fin]
  constructor <;> nlinarith [log_three_halves_le, log_three_halves_pos]

/-- The flat posterior for `y = (-2, 2)`, `s = 1`: `p_DIC = 1`, `p_WAIC2 = 1/4 + 4`,
`p_WAIC1 = 1 - 2 log(3/2) + 8/3`. -/
theorem flatMean_pair_values :
    pDic (flatMeanPosterior 1 ![-2, 2]) (normalMeanDensity 1) ![-2, 2]
        (MetaAnalysis.regMean ![(-2 : ℝ), 2]) = 1 ∧
      pWaic2 (flatMeanPosterior 1 ![-2, 2]) (normalMeanDensity 1) ![-2, 2] = 1 / 4 + 4 ∧
      pWaic1 (flatMeanPosterior 1 ![-2, 2]) (normalMeanDensity 1) ![-2, 2] =
        1 - 2 * Real.log (1 + 1 / 2) + 8 / 3 := by
  refine ⟨pDic_flatMeanPosterior one_pos _, ?_, ?_⟩
  · rw [pWaic2_flatMeanPosterior one_pos, withinSS_pair]
    simp only [Fintype.card_fin]
    norm_num
  · rw [pWaic1_flatMeanPosterior one_pos, withinSS_pair]
    simp only [Fintype.card_fin]
    norm_num

/-- Leave one out for `y = (-2, 2)`, `s = 1`: the two gaps to `lppd_loo` satisfy the bounds of
`waic2_sub_lppdLoo_bounds` and `waic1_sub_lppdLoo_bounds`, here
`8/6 ≤ gap₂ ≤ (8 + 1/2)/6` and `8/3 ≤ gap₁ ≤ 8/3 + 1/9`. -/
theorem loo_pair_bounds :
    (8 / 6 ≤ lppd (flatMeanPosterior 1 ![-2, 2]) (normalMeanDensity 1) ![-2, 2] -
        pWaic2 (flatMeanPosterior 1 ![-2, 2]) (normalMeanDensity 1) ![-2, 2] -
        lppdLoo (looMeanPosterior 1 ![-2, 2]) (normalMeanDensity 1) ![-2, 2] ∧
      lppd (flatMeanPosterior 1 ![-2, 2]) (normalMeanDensity 1) ![-2, 2] -
        pWaic2 (flatMeanPosterior 1 ![-2, 2]) (normalMeanDensity 1) ![-2, 2] -
        lppdLoo (looMeanPosterior 1 ![-2, 2]) (normalMeanDensity 1) ![-2, 2] ≤
          (8 + 1 / 2) / 6) ∧
    (8 / 3 ≤ lppd (flatMeanPosterior 1 ![-2, 2]) (normalMeanDensity 1) ![-2, 2] -
        pWaic1 (flatMeanPosterior 1 ![-2, 2]) (normalMeanDensity 1) ![-2, 2] -
        lppdLoo (looMeanPosterior 1 ![-2, 2]) (normalMeanDensity 1) ![-2, 2] ∧
      lppd (flatMeanPosterior 1 ![-2, 2]) (normalMeanDensity 1) ![-2, 2] -
        pWaic1 (flatMeanPosterior 1 ![-2, 2]) (normalMeanDensity 1) ![-2, 2] -
        lppdLoo (looMeanPosterior 1 ![-2, 2]) (normalMeanDensity 1) ![-2, 2] ≤
          8 / 3 + 1 / 9) := by
  have hn : 2 ≤ Fintype.card (Fin 2) := by simp
  have h2 := waic2_sub_lppdLoo_bounds one_pos hn ![-2, 2]
  have h1 := waic1_sub_lppdLoo_bounds one_pos hn ![-2, 2]
  rw [withinSS_pair] at h1 h2
  simp only [Fintype.card_fin] at h1 h2
  norm_num at h1 h2 ⊢
  exact ⟨h2, h1⟩

/-- **The conjugate prior** with `s = 1`, `m = 2`, `μ₀ = 0` and `y = (-2, 2)`: `p_DIC = 1/2`,
`p_WAIC2 = 1/16 + 2`, and `p_DIC`, `p_WAIC1`, `p_WAIC2` tend to `0` as `m → ∞`. -/
theorem conjugate_pair_values :
    pDic (conjugateMeanPosterior 1 2 0 ![-2, 2]) (normalMeanDensity 1) ![-2, 2]
        ((2 * 0 + Fintype.card (Fin 2) * MetaAnalysis.regMean ![(-2 : ℝ), 2]) /
          (2 + Fintype.card (Fin 2))) = 1 / 2 ∧
      pWaic2 (conjugateMeanPosterior 1 2 0 ![-2, 2]) (normalMeanDensity 1) ![-2, 2] =
        1 / 16 + 2 ∧
      Filter.Tendsto (fun m => pWaic1 (conjugateMeanPosterior 1 m 0 ![-2, 2])
        (normalMeanDensity 1) ![-2, 2]) Filter.atTop (nhds 0) := by
  refine ⟨?_, ?_, (tendsto_conjugateMeanPosterior one_pos 0 ![-2, 2]).2.1⟩
  · rw [pDic_conjugateMeanPosterior one_pos (by norm_num)]
    simp only [Fintype.card_fin]
    norm_num
  · rw [pWaic2_conjugateMeanPosterior one_pos (by norm_num), withinSS_pair, regMean_pair]
    simp only [Fintype.card_fin]
    norm_num

end FlatNormalMean

/-! ### Expectations in the normal mean model -/

section NormalMeanExpectation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {s : ℝ}

omit [DecidableEq ι] in
theorem inv_gram_onesDesign_one :
    ((onesDesign ι)ᵀ * onesDesign ι)⁻¹ = of fun _ _ => 1 / (Fintype.card ι : ℝ) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine inv_eq_left_inv ?_
  ext
  simp [onesDesign, Matrix.mul_apply, hn]

/-- **The leverages of the intercept only design are `1/n`.** -/
theorem leverage_onesDesign (i : ι) : leverage (onesDesign ι) i = 1 / Fintype.card ι := by
  rw [leverage_eq_dotProduct, inv_gram_onesDesign_one]
  simp [onesDesign, dotProduct, mulVec]

omit [Nonempty ι] in
theorem isLinearModel_onesDesign (hs : 0 < s) :
    IsLinearModel ι (fun β => Measure.pi fun i => gaussianReal ((onesDesign ι *ᵥ β) i) s.toNNReal)
      (fun i x => x i) (onesDesign ι) (s • 1) := by
  have h := isLinearModel_pi_gaussian (onesDesign ι) (v := fun _ => s) fun _ => hs
  rwa [← smul_one_eq_diagonal] at h

/-- **The expected criteria of the normal mean model with a flat prior**, for i.i.d. data
`N(β, s)`: `E p_WAIC2 = 1 - 1/(2n)`, `E p_WAIC1 = 1 - n log(1 + 1/n) + (n - 1)/(n + 1)` and the
bias `E lppd - E elppd = n/(n + 1)`. -/
theorem normalMean_expectations (hs : 0 < s) (β : Unit → ℝ) :
    ∫ ω, pWaic2 (flatPosterior (onesDesign ι) s fun i => ω i) (linearDensity s)
        (linearData (onesDesign ι) fun i => ω i)
        ∂(Measure.pi fun i => gaussianReal ((onesDesign ι *ᵥ β) i) s.toNNReal) =
      1 - 1 / (2 * Fintype.card ι) ∧
    ∫ ω, pWaic1 (flatPosterior (onesDesign ι) s fun i => ω i) (linearDensity s)
        (linearData (onesDesign ι) fun i => ω i)
        ∂(Measure.pi fun i => gaussianReal ((onesDesign ι *ᵥ β) i) s.toNNReal) =
      1 - Fintype.card ι * Real.log (1 + 1 / Fintype.card ι) +
        (Fintype.card ι - 1) / (Fintype.card ι + 1) ∧
    (∫ ω, lppd (flatPosterior (onesDesign ι) s fun i => ω i) (linearDensity s)
        (linearData (onesDesign ι) fun i => ω i)
        ∂(Measure.pi fun i => gaussianReal ((onesDesign ι *ᵥ β) i) s.toNNReal)) -
      ∫ ω, elppd (flatPosterior (onesDesign ι) s fun i => ω i) (linearDensity s)
        (newDataLaw (onesDesign ι) β s)
        ∂(Measure.pi fun i => gaussianReal ((onesDesign ι *ᵥ β) i) s.toNNReal) =
      Fintype.card ι / (Fintype.card ι + 1) := by
  have h := isLinearModel_onesDesign (ι := ι) hs
  have hX := injective_onesDesign (ι := ι)
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_pWaic2_flatPosterior h hX hs β]
    simp only [leverage_onesDesign, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_unit, Nat.cast_one]
    field_simp
  · rw [integral_pWaic1_flatPosterior h hX hs β]
    simp only [leverage_onesDesign, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · rw [integral_lppd_sub_elppd_flatPosterior h hX hs β]
    simp only [leverage_onesDesign, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

/-- **The expected gaps between `elppd` and the `WAIC` estimates in the normal mean model**:
`E elppd - (E lppd - E p_WAIC2) = (n - 1)/(2n (n + 1))` and
`E elppd - (E lppd - E p_WAIC1) = n/(n + 1) - n log(1 + 1/n)`, which is negative. -/
theorem normalMean_expected_gaps (hs : 0 < s) (β : Unit → ℝ) :
    let P := Measure.pi fun i => gaussianReal ((onesDesign ι *ᵥ β) i) s.toNNReal
    let L := ∫ ω, lppd (flatPosterior (onesDesign ι) s fun i => ω i) (linearDensity s)
      (linearData (onesDesign ι) fun i => ω i) ∂P
    let E := ∫ ω, elppd (flatPosterior (onesDesign ι) s fun i => ω i) (linearDensity s)
      (newDataLaw (onesDesign ι) β s) ∂P
    let W1 := ∫ ω, pWaic1 (flatPosterior (onesDesign ι) s fun i => ω i) (linearDensity s)
      (linearData (onesDesign ι) fun i => ω i) ∂P
    let W2 := ∫ ω, pWaic2 (flatPosterior (onesDesign ι) s fun i => ω i) (linearDensity s)
      (linearData (onesDesign ι) fun i => ω i) ∂P
    E - (L - W2) = (Fintype.card ι - 1) / (2 * Fintype.card ι * (Fintype.card ι + 1)) ∧
      E - (L - W1) = Fintype.card ι / (Fintype.card ι + 1) -
        Fintype.card ι * Real.log (1 + 1 / Fintype.card ι) ∧
      E - (L - W1) < 0 := by
  intro P L E W1 W2
  obtain ⟨h2, h1, hb⟩ := normalMean_expectations (ι := ι) hs β
  have h1 : W1 = _ := h1
  have h2 : W2 = _ := h2
  have hb : L - E = _ := hb
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have e1 : E - (L - W1) = Fintype.card ι / (Fintype.card ι + 1) -
      Fintype.card ι * Real.log (1 + 1 / Fintype.card ι) := by
    have : E - (L - W1) = W1 - (L - E) := by ring
    rw [this, h1, hb]
    field_simp
    ring
  refine ⟨?_, e1, ?_⟩
  · have : E - (L - W2) = W2 - (L - E) := by ring
    rw [this, h2, hb]
    field_simp
    ring
  · rw [e1]
    have ht : (0 : ℝ) < Fintype.card ι / (Fintype.card ι + 1) := by positivity
    have hne : (Fintype.card ι : ℝ) / (Fintype.card ι + 1) ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq (by positivity)]
      linarith
    have hlt := Real.log_lt_sub_one_of_pos ht hne
    have hinv : Real.log (Fintype.card ι / (Fintype.card ι + 1)) =
        -Real.log (1 + 1 / Fintype.card ι) := by
      rw [← Real.log_inv]
      congr 1
      field_simp
    rw [hinv] at hlt
    have : (Fintype.card ι : ℝ) / (Fintype.card ι + 1) - 1 = -(1 / (Fintype.card ι + 1)) := by
      field_simp
      ring
    rw [this] at hlt
    have hm := mul_lt_mul_of_pos_left (show 1 / ((Fintype.card ι : ℝ) + 1) <
      Real.log (1 + 1 / Fintype.card ι) by linarith) hn
    have : (Fintype.card ι : ℝ) * (1 / (Fintype.card ι + 1)) =
        Fintype.card ι / (Fintype.card ι + 1) := by ring
    linarith

/-- **The limits `n → ∞` in the normal mean model**: along `n = j + 1` observations,
`E p_WAIC2`, `E p_WAIC1` and the bias `∑ᵢ hᵢ/(1 + hᵢ) = n/(n + 1)` tend to `1`, by
`tendsto_integral_pWaic_flatPosterior` with the leverages `1/n`. -/
theorem normalMean_limits :
    Filter.Tendsto (fun j : ℕ => (Fintype.card Unit : ℝ) -
        ∑ i, leverage (onesDesign (Fin (j + 1))) i ^ 2 / 2) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun j : ℕ => ∑ i, (leverage (onesDesign (Fin (j + 1))) i -
        Real.log (1 + leverage (onesDesign (Fin (j + 1))) i) +
        leverage (onesDesign (Fin (j + 1))) i * (1 - leverage (onesDesign (Fin (j + 1))) i) /
          (1 + leverage (onesDesign (Fin (j + 1))) i))) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun j : ℕ => ∑ i, leverage (onesDesign (Fin (j + 1))) i /
        (1 + leverage (onesDesign (Fin (j + 1))) i)) Filter.atTop (nhds 1) := by
  have h := tendsto_integral_pWaic_flatPosterior (p := Unit)
    (fun j : ℕ => onesDesign (Fin (j + 1))) (fun j => injective_onesDesign)
    (δ := fun j : ℕ => 1 / ((j : ℝ) + 1))
    (fun j i => by rw [leverage_onesDesign]; simp)
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using h

/-- **The expected gap for two observations** is `E elppd - (E lppd - E p_WAIC2) = 1/12 > 0`. -/
theorem normalMean_gap_two (hs : 0 < s) (β : Unit → ℝ) :
    (∫ ω, elppd (flatPosterior (onesDesign (Fin 2)) s fun i => ω i) (linearDensity s)
        (newDataLaw (onesDesign (Fin 2)) β s)
        ∂(Measure.pi fun i => gaussianReal ((onesDesign (Fin 2) *ᵥ β) i) s.toNNReal)) -
      ((∫ ω, lppd (flatPosterior (onesDesign (Fin 2)) s fun i => ω i) (linearDensity s)
        (linearData (onesDesign (Fin 2)) fun i => ω i)
        ∂(Measure.pi fun i => gaussianReal ((onesDesign (Fin 2) *ᵥ β) i) s.toNNReal)) -
      ∫ ω, pWaic2 (flatPosterior (onesDesign (Fin 2)) s fun i => ω i) (linearDensity s)
        (linearData (onesDesign (Fin 2)) fun i => ω i)
        ∂(Measure.pi fun i => gaussianReal ((onesDesign (Fin 2) *ᵥ β) i) s.toNNReal)) =
      1 / 12 := by
  have := (normalMean_expected_gaps (ι := Fin 2) hs β).1
  simp only [Fintype.card_fin] at this
  rw [this]
  norm_num

end NormalMeanExpectation

/-! ### A linear model with three observations -/

section LinearModelX3

open LinearModelExamples

theorem leverage_X3 : leverage X3 0 = 5 / 6 ∧ leverage X3 1 = 1 / 3 ∧ leverage X3 2 = 5 / 6 := by
  simp only [leverage, hatMatrix_X3]
  norm_num

/-- **The design `X3`**: the leverages are `(5/6, 1/3, 5/6)`; under a flat prior with `s = 1`,
`p_DIC = 2` and `E p_WAIC2 = 2 - (25/36 + 1/9 + 25/36)/2 = 5/4` for i.i.d. normal errors with
variance `1`, and the bounds of `pWaic_expectation_bounds` hold with `δ = 5/6`. -/
theorem linearModel_X3_criteria (β : Fin 2 → ℝ) :
    pDic (flatPosterior X3 1 y3) (linearDensity 1) (linearData X3 y3)
        (WithLp.toLp 2 (glsEstimate X3 1 y3)) = 2 ∧
      ∫ ω, pWaic2 (flatPosterior X3 1 fun i => ω i) (linearDensity 1)
          (linearData X3 fun i => ω i)
          ∂(Measure.pi fun i => gaussianReal ((X3 *ᵥ β) i) (1 : ℝ).toNNReal) = 5 / 4 ∧
      ∑ i, leverage X3 i ^ 2 / 2 ≤ 5 / 6 * 2 / 2 := by
  have h := isLinearModel_pi_gaussian X3 (v := fun _ => (1 : ℝ)) fun _ => one_pos
  rw [← smul_one_eq_diagonal] at h
  have hl := leverage_X3
  refine ⟨?_, ?_, ?_⟩
  · simpa using pDic_flatPosterior injective_X3 one_pos y3
  · rw [integral_pWaic2_flatPosterior h injective_X3 one_pos β]
    simp only [Fin.sum_univ_three, hl.1, hl.2.1, hl.2.2, Fintype.card_fin]
    norm_num
  · have hδ : ∀ i, leverage X3 i ≤ 5 / 6 := by
      intro i
      fin_cases i <;> norm_num [hl.1, hl.2.1, hl.2.2]
    simpa using (pWaic_expectation_bounds injective_X3 hδ).1.2

/-- **The expectations for the design `X3`** with `s = 1`: `E lppd` in closed form,
`E lppd - E elppd = 5/11 + 1/4 + 5/11`, the plug in bias `2`, and the three bounds of
`pWaic_expectation_bounds` with `δ = 5/6`. -/
theorem linearModel_X3_expectations (β : Fin 2 → ℝ) :
    ∫ ω, lppd (flatPosterior X3 1 fun i => ω i) (linearDensity 1) (linearData X3 fun i => ω i)
        ∂(Measure.pi fun i => gaussianReal ((X3 *ᵥ β) i) (1 : ℝ).toNNReal) =
      ∑ i, (-Real.log (2 * Real.pi * (1 * (1 + leverage X3 i))) / 2 -
        (1 - leverage X3 i) / (2 * (1 + leverage X3 i))) ∧
    (∫ ω, lppd (flatPosterior X3 1 fun i => ω i) (linearDensity 1)
        (linearData X3 fun i => ω i)
        ∂(Measure.pi fun i => gaussianReal ((X3 *ᵥ β) i) (1 : ℝ).toNNReal)) -
      ∫ ω, elppd (flatPosterior X3 1 fun i => ω i) (linearDensity 1) (newDataLaw X3 β 1)
        ∂(Measure.pi fun i => gaussianReal ((X3 *ᵥ β) i) (1 : ℝ).toNNReal) =
      5 / 11 + 1 / 4 + 5 / 11 ∧
    (∫ ω, logLik (linearDensity 1) (linearData X3 fun i => ω i)
          (WithLp.toLp 2 (glsEstimate X3 1 fun i => ω i))
        ∂(Measure.pi fun i => gaussianReal ((X3 *ᵥ β) i) (1 : ℝ).toNNReal)) -
      ∫ ω, elpdPlugIn (linearDensity 1) (WithLp.toLp 2 (glsEstimate X3 1 fun i => ω i))
          (newDataLaw X3 β 1)
        ∂(Measure.pi fun i => gaussianReal ((X3 *ᵥ β) i) (1 : ℝ).toNNReal) = 2 ∧
    (0 ≤ (2 : ℝ) - ∑ i, (leverage X3 i - Real.log (1 + leverage X3 i) +
        leverage X3 i * (1 - leverage X3 i) / (1 + leverage X3 i)) ∧
      (2 : ℝ) - ∑ i, (leverage X3 i - Real.log (1 + leverage X3 i) +
        leverage X3 i * (1 - leverage X3 i) / (1 + leverage X3 i)) ≤ 2 * (5 / 6) * 2) ∧
    (0 ≤ (2 : ℝ) - ∑ i, leverage X3 i / (1 + leverage X3 i) ∧
      (2 : ℝ) - ∑ i, leverage X3 i / (1 + leverage X3 i) ≤ 5 / 6 * 2) := by
  have h := isLinearModel_pi_gaussian X3 (v := fun _ => (1 : ℝ)) fun _ => one_pos
  rw [← smul_one_eq_diagonal] at h
  have hl := leverage_X3
  have hδ : ∀ i, leverage X3 i ≤ 5 / 6 := by
    intro i
    fin_cases i <;> norm_num [hl.1, hl.2.1, hl.2.2]
  have hb := pWaic_expectation_bounds injective_X3 hδ
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hb
  refine ⟨integral_lppd_flatPosterior h injective_X3 one_pos β, ?_, ?_, hb.2.1, hb.2.2⟩
  · rw [integral_lppd_sub_elppd_flatPosterior h injective_X3 one_pos β]
    simp only [Fin.sum_univ_three, hl.1, hl.2.1, hl.2.2]
    norm_num
  · simpa using integral_logLik_sub_elpdPlugIn h injective_X3 one_pos β

end LinearModelX3

/-! ### Separate estimation of groups -/

section NoPooling

variable {J : Type*} [Fintype J]

/-- The **posterior of separate group means under flat priors**: `θⱼ ~ N(yⱼ, σⱼ²)`
independently. -/
noncomputable def noPoolingPosterior (y σ : J → ℝ) : Measure (J → ℝ) :=
  Measure.pi fun j => gaussianReal (y j) (σ j ^ 2).toNNReal

/-- The **density in standardized units**: a data point `(j, t)` has density
`φ(t/σⱼ; θⱼ/σⱼ, 1)`. -/
noncomputable def standardizedDensity (σ : J → ℝ) : (J → ℝ) → J × ℝ → ℝ :=
  normalDensity (fun θ z => θ z.1 / σ z.1) (fun z => z.2 / σ z.1) 1

theorem map_noPoolingPosterior {y σ : J → ℝ} (hσ : ∀ j, σ j ≠ 0) (j : J) :
    (noPoolingPosterior y σ).map (fun θ => θ j / σ j) =
      gaussianReal (y j / σ j) (1 : ℝ).toNNReal := by
  have hm : Measurable fun θ : J → ℝ => θ j := measurable_pi_apply j
  have e : (fun θ : J → ℝ => θ j / σ j) = (fun t => (σ j)⁻¹ * t) ∘ fun θ => θ j := by
    funext θ
    simp [div_eq_inv_mul]
  rw [e, ← Measure.map_map (measurable_const_mul _) hm, noPoolingPosterior,
    (measurePreserving_eval (fun j => gaussianReal (y j) (σ j ^ 2).toNNReal) j).map_eq,
    gaussianReal_map_const_mul]
  congr 1
  · rw [div_eq_inv_mul]
  · ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal', Real.toNNReal_one,
      NNReal.coe_one]
    rw [max_eq_left (sq_nonneg _), inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (hσ j))]

/-- **Criteria for separate estimation of `J` groups with one observation each**, in standardized
units: `p_WAIC1 = J (1 - log 2)`, `p_WAIC2 = J/2`, `p_DIC = J` at the posterior mean `y`, and
`lppd - log p(y | y) = -(J/2) log 2`. -/
theorem noPooling_criteria {y σ : J → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    pWaic1 (noPoolingPosterior y σ) (standardizedDensity σ) (fun j => (j, y j)) =
        Fintype.card J * (1 - Real.log 2) ∧
      pWaic2 (noPoolingPosterior y σ) (standardizedDensity σ) (fun j => (j, y j)) =
        Fintype.card J / 2 ∧
      pDic (noPoolingPosterior y σ) (standardizedDensity σ) (fun j => (j, y j)) y =
        Fintype.card J ∧
      lppd (noPoolingPosterior y σ) (standardizedDensity σ) (fun j => (j, y j)) -
          logLik (standardizedDensity σ) (fun j => (j, y j)) y =
        -(Fintype.card J * Real.log 2) / 2 := by
  have hμ : ∀ j : J, Measurable fun θ : J → ℝ => θ (j, y j).1 / σ (j, y j).1 :=
    fun j => (measurable_pi_apply j).div_const _
  have hv : ∀ _ : J, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hlaw : ∀ j : J, (noPoolingPosterior y σ).map (fun θ => θ (j, y j).1 / σ (j, y j).1) =
      gaussianReal ((fun j => y j / σ j) j) ((fun _ => (1 : ℝ)) j).toNNReal :=
    fun j => map_noPoolingPosterior hσ j
  have : IsProbabilityMeasure (noPoolingPosterior y σ) := by
    unfold noPoolingPosterior; infer_instance
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [standardizedDensity, pWaic1_normalDensity one_pos hμ hv hlaw]
    simp only [sub_self, div_one]
    simp
    norm_num
    ring
  · rw [standardizedDensity, pWaic2_normalDensity one_pos hμ hv hlaw]
    simp
    ring
  · rw [standardizedDensity, pDic_normalDensity one_pos hμ hv hlaw (fun _ => rfl)]
    simp
  · rw [standardizedDensity, lppd_normalDensity one_pos hμ hv hlaw, logLik]
    simp only [normalDensity, sub_self]
    simp_rw [log_gaussianPDFReal one_pos]
    rw [← Finset.sum_sub_distrib]
    have e : ∀ j : J, -Real.log (2 * Real.pi * (1 + 1)) / 2 - 0 ^ 2 / (2 * (1 + 1)) -
        (-Real.log (2 * Real.pi * 1) / 2 - (y j / σ j - y j / σ j) ^ 2 / (2 * 1)) =
        -Real.log 2 / 2 := fun j => by
      rw [sub_self, show (2 : ℝ) * Real.pi * (1 + 1) = 2 * (2 * Real.pi * 1) by ring,
        Real.log_mul (by norm_num) (by positivity)]
      ring
    simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

/-- **`-2 lpd` at the posterior mode in the original units**:
`-2 ∑ⱼ log φ(yⱼ; yⱼ, σⱼ²) = ∑ⱼ log(2π σⱼ²)`. -/
theorem neg_two_lpd_noPooling (y σ : J → ℝ) (hσ : ∀ j, σ j ≠ 0) :
    -2 * ∑ j, Real.log (gaussianPDFReal (y j) (σ j ^ 2).toNNReal (y j)) =
      ∑ j, Real.log (2 * Real.pi * σ j ^ 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := hσ j
  rw [log_gaussianPDFReal (by positivity)]
  ring

/-- **Eight groups**: `2.45 < 8 (1 - log 2) < 2.46`. -/
theorem eightSchools_pWaic1_bounds :
    2.45 < (8 : ℝ) * (1 - Real.log 2) ∧ (8 : ℝ) * (1 - Real.log 2) < 2.46 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-- **Eight groups with standard deviations `(15, 10, 16, 11, 9, 11, 10, 18)`** and estimates
`(28, 8, -3, 7, -1, 1, 18, 12)`: `p_WAIC1 = 8 (1 - log 2)`, `p_WAIC2 = 4`, `p_DIC = 8` and
`-2 (lppd - log p(y | θ̂)) = 8 log 2`. -/
theorem eightSchools_criteria :
    let σ : Fin 8 → ℝ := ![15, 10, 16, 11, 9, 11, 10, 18]
    let y : Fin 8 → ℝ := ![28, 8, -3, 7, -1, 1, 18, 12]
    pWaic1 (noPoolingPosterior y σ) (standardizedDensity σ) (fun j => (j, y j)) =
        8 * (1 - Real.log 2) ∧
      pWaic2 (noPoolingPosterior y σ) (standardizedDensity σ) (fun j => (j, y j)) = 4 ∧
      pDic (noPoolingPosterior y σ) (standardizedDensity σ) (fun j => (j, y j)) y = 8 ∧
      -2 * (lppd (noPoolingPosterior y σ) (standardizedDensity σ) (fun j => (j, y j)) -
          logLik (standardizedDensity σ) (fun j => (j, y j)) y) = 8 * Real.log 2 := by
  intro σ y
  have hσ : ∀ j, σ j ≠ 0 := by
    intro j
    fin_cases j <;> norm_num [σ]
  obtain ⟨h1, h2, h3, h4⟩ := noPooling_criteria (y := y) hσ
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h1 h2 h3 h4
  refine ⟨h1, by rw [h2]; norm_num, h3, by rw [h4]; ring⟩

end NoPooling

end NetworkMetaAnalysis

end CausalInference
