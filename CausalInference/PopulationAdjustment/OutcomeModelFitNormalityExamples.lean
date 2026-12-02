/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.OutcomeModelFitNormalityVariance
public import CausalInference.PopulationAdjustment.StandardizationConsistencyExamples
public import CausalInference.PopulationAdjustment.SimulatedCovariatesExamples

/-!
# Asymptotic normality of the least squares fit in finite models

* **The arm design on the trial `lsExampleTrial`.** The outcome is `Y = 1[X] + 1[A](1 + 1[X])`
  with independent fair coins `A` and `X`, and the fitted design is `z(t, x) = (1, 1[t])`, which
  omits the covariate. The design second moment is `A = [[1, 1/2], [1/2, 1/2]]`
  (`lsArm_designGram`), the population least squares coefficient is `β* = (1/2, 3/2)`
  (`lsArm_projectionCoef`), the meat is `B = [[5/8, 1/2], [1/2, 1/2]]` (`lsArm_residualMeat`),
  which is not a multiple of `A` (`lsArm_residualMeat_ne_smul`), and the sandwich is
  `A⁻¹ B A⁻¹ = [[1/2, -1/2], [-1/2, 5/2]]` (`lsArm_leastSquaresSandwich`). Every hypothesis of
  `tendstoInDistribution_leastSquaresFit` is verified (`lsArm_tendstoInDistribution`); the
  coefficient of the arm satisfies `√n (β̂_{n,1} - 3/2) ⇒ N(0, 5/2)`, both through the delta
  method (`lsArm_tendstoInDistribution_coef`) and as the standardized mean difference over the
  target covariate law (`lsArm_tendstoInDistribution_standardized`).
* **The correct design on the same trial.** For `z(t, x) = (1, 1[x], 1[t], 1[t] 1[x])` the design
  second moment is computed in `lsExample_designGram` and the meat at the true coefficient is
  zero (`lsExample_residualMeat`): the outcome has no noise.
* **A correct homoscedastic model** (`coinFit_tendstoInDistribution`). Three independent fair
  coins `(c₀, c₁, c₂)`, response `1[c₀] + 1[c₁] + 1[c₂]` and design `(1, 1[c₀])`: the regression
  `E[r | c₀] = 1 + 1[c₀]` is linear, the conditional residual second moment is `1/2`, and
  `√n (β̂_n - (1, 1)) ⇒ N(0, (1/2) A⁻¹)` with `(1/2) A⁻¹ = [[1, -1], [-1, 2]]`.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Filter Topology Matrix EffectMeasure IndirectComparison
  PointTreatment Transport BiasAnalysis.Distributions
open scoped NNReal

/-! ### The record law of `lsExampleTrial` -/

/-- Integrals under the law of a record of `lsExampleTrial`: the average over the four points
`(x, t, Y(t, x))`. -/
theorem integral_lsExample_record (f : Bool × Bool × ℝ → ℝ) (hf : Measurable f) :
    ∫ o, f o ∂(lsExampleSampleLaw.map (lsExampleSample 0)) =
      (f (true, true, 3) + f (false, true, 1) + f (true, false, 1) + f (false, false, 0)) / 4 := by
  rw [map_lsExampleSample, Trial.ipdLaw, integral_map (measurable_of_finite _).aemeasurable
    hf.aestronglyMeasurable]
  change ∫ ω, f (ω.2, ω.1, lsExampleOutcome ω.1 ω.2) ∂(halfLaw.prod halfLaw) = _
  rw [integral_prod _ Integrable.of_finite, integral_halfLaw, integral_halfLaw, integral_halfLaw]
  norm_num [lsExampleOutcome]
  ring

/-- Every measurable function of a record of `lsExampleTrial` has finite second moments. -/
theorem memLp_lsExample_record {f : Bool × Bool × ℝ → ℝ} (hf : Measurable f) :
    MemLp f 2 (lsExampleSampleLaw.map (lsExampleSample 0)) := by
  rw [map_lsExampleSample, Trial.ipdLaw, memLp_map_measure_iff hf.aestronglyMeasurable
    (measurable_of_finite _).aemeasurable]
  exact MemLp.of_discrete

/-- Almost sure statements under the law of a record of `lsExampleTrial` hold at the four
points `(x, t, Y(t, x))`. -/
theorem lsExample_record_of_ae {p : Bool × Bool × ℝ → Prop}
    (h : ∀ᵐ o ∂(lsExampleSampleLaw.map (lsExampleSample 0)), p o) (t x : Bool) :
    p (x, t, lsExampleOutcome t x) := by
  rw [map_lsExampleSample, Trial.ipdLaw] at h
  exact ae_lsExampleTrial_iff.1 (ae_of_ae_map (measurable_of_finite _).aemeasurable h) (t, x)

/-! ### The arm design -/

/-- The arm design `z(t, x) = (1, 1[t])`, which omits the covariate. -/
noncomputable def lsArmDesign (t _ : Bool) : Fin 2 → ℝ := ![1, if t then 1 else 0]

theorem measurable_lsArmDesign (j : Fin 2) :
    Measurable fun o : Bool × Bool × ℝ => recordDesign lsArmDesign o j :=
  measurable_recordDesign (fun _ _ => measurable_of_finite _) j

/-- **The design second moment of the arm design** is `A = [[1, 1/2], [1/2, 1/2]]`. -/
theorem lsArm_designGram :
    designGram (lsExampleSampleLaw.map (lsExampleSample 0)) (recordDesign lsArmDesign) =
      !![1, 1 / 2; 1 / 2, 1 / 2] := by
  ext j k
  rw [designGram, Matrix.of_apply,
    integral_lsExample_record (fun o => recordDesign lsArmDesign o j *
      recordDesign lsArmDesign o k) ((measurable_lsArmDesign j).mul (measurable_lsArmDesign k))]
  fin_cases j <;> fin_cases k <;> norm_num [recordDesign, lsArmDesign]

/-- The inverse of `[[1, 1/2], [1/2, 1/2]]` is `[[2, -2], [-2, 4]]`. -/
theorem inv_lsArm_designGram :
    (!![1, 1 / 2; 1 / 2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![2, -2; -2, 4] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- **The population least squares coefficient of the arm design** is `β* = (1/2, 3/2)`. -/
theorem lsArm_projectionCoef :
    projectionCoef (lsExampleSampleLaw.map (lsExampleSample 0)) (recordDesign lsArmDesign)
      recordResponse = ![1 / 2, 3 / 2] := by
  have hc : (fun j => ∫ o, recordDesign lsArmDesign o j * recordResponse o
      ∂(lsExampleSampleLaw.map (lsExampleSample 0))) = ![5 / 4, 1] := by
    funext j
    rw [integral_lsExample_record (fun o => recordDesign lsArmDesign o j * recordResponse o)
      ((measurable_lsArmDesign j).mul (measurable_snd.comp measurable_snd))]
    fin_cases j <;> norm_num [recordDesign, recordResponse, lsArmDesign]
  rw [projectionCoef, lsArm_designGram, hc, inv_lsArm_designGram]
  funext i
  fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-- **The meat of the arm design** is `B = E[e² d dᵀ] = [[5/8, 1/2], [1/2, 1/2]]`. -/
theorem lsArm_residualMeat :
    residualMeat (lsExampleSampleLaw.map (lsExampleSample 0)) (recordDesign lsArmDesign)
      recordResponse ![1 / 2, 3 / 2] = !![5 / 8, 1 / 2; 1 / 2, 1 / 2] := by
  ext j k
  have hm : Measurable fun o : Bool × Bool × ℝ =>
      (recordResponse o - recordDesign lsArmDesign o ⬝ᵥ ![1 / 2, 3 / 2]) ^ 2 *
        (recordDesign lsArmDesign o j * recordDesign lsArmDesign o k) := by
    refine ((((measurable_snd.comp measurable_snd).sub ?_).pow_const 2).mul
      ((measurable_lsArmDesign j).mul (measurable_lsArmDesign k)))
    simp only [dotProduct]
    exact Finset.measurable_sum _ fun i _ => (measurable_lsArmDesign i).mul_const _
  rw [residualMeat, Matrix.of_apply, integral_lsExample_record _ hm]
  fin_cases j <;> fin_cases k <;>
    norm_num [recordDesign, recordResponse, lsArmDesign, dotProduct, Fin.sum_univ_two]

/-- **The arm design is heteroscedastic**: the meat is not a multiple of the design second
moment, so the sandwich is not of the form `σ² A⁻¹`. -/
theorem lsArm_residualMeat_ne_smul (c : ℝ) :
    residualMeat (lsExampleSampleLaw.map (lsExampleSample 0)) (recordDesign lsArmDesign)
      recordResponse ![1 / 2, 3 / 2] ≠
        c • designGram (lsExampleSampleLaw.map (lsExampleSample 0)) (recordDesign lsArmDesign) := by
  rw [lsArm_residualMeat, lsArm_designGram]
  intro h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 1
  norm_num at h0 h1
  linarith

/-- **The sandwich of the arm design** is `A⁻¹ B A⁻¹ = [[1/2, -1/2], [-1/2, 5/2]]`. -/
theorem lsArm_leastSquaresSandwich :
    leastSquaresSandwich (lsExampleSampleLaw.map (lsExampleSample 0)) (recordDesign lsArmDesign)
      recordResponse = !![1 / 2, -1 / 2; -1 / 2, 5 / 2] := by
  rw [leastSquaresSandwich, lsArm_projectionCoef, lsArm_residualMeat, lsArm_designGram,
    inv_lsArm_designGram]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- The design second moment of the arm design is positive definite. -/
theorem lsArm_posDef :
    (designGram (lsExampleSampleLaw.map (lsExampleSample 0)) (recordDesign lsArmDesign)).PosDef :=
  posDef_gram_of_ae (fun j => memLp_lsExample_record (measurable_lsArmDesign j)) fun v hv => by
    have h0 := lsExample_record_of_ae hv false false
    have h1 := lsExample_record_of_ae hv true false
    simp [recordDesign, lsArmDesign, dotProduct, Fin.sum_univ_two] at h0 h1
    funext j
    fin_cases j <;> simp <;> linarith

theorem lsArm_memLp_residual (j : Fin 2) :
    MemLp (fun o => recordDesign lsArmDesign o j * (recordResponse o -
      recordDesign lsArmDesign o ⬝ᵥ projectionCoef (lsExampleSampleLaw.map (lsExampleSample 0))
        (recordDesign lsArmDesign) recordResponse)) 2
      (lsExampleSampleLaw.map (lsExampleSample 0)) := by
  refine memLp_lsExample_record ((measurable_lsArmDesign j).mul
    ((measurable_snd.comp measurable_snd).sub ?_))
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun i _ => (measurable_lsArmDesign i).mul_const _

/-- **Asymptotic normality of the arm design fit.** On the trial `lsExampleTrial` the least
squares fit of the arm design satisfies
`√n (β̂_n - (1/2, 3/2)) ⇒ N(0, [[1/2, -1/2], [-1/2, 5/2]])`; every hypothesis of
`tendstoInDistribution_leastSquaresFit` is verified. -/
theorem lsArm_tendstoInDistribution :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      (WithLp.toLp 2 (leastSquaresFit (recordDesign lsArmDesign) recordResponse lsExampleSample
        n ω) - WithLp.toLp 2 ![1 / 2, 3 / 2] : EuclideanSpace ℝ (Fin 2))) atTop id
      (fun _ => lsExampleSampleLaw) (multivariateGaussian 0 !![1 / 2, -1 / 2; -1 / 2, 5 / 2]) := by
  have h := tendstoInDistribution_leastSquaresFit (r := recordResponse) isIIDSample_lsExampleSample
    measurable_lsArmDesign (measurable_snd.comp measurable_snd)
    (fun j => memLp_lsExample_record (measurable_lsArmDesign j)) lsArm_posDef
    lsArm_memLp_residual (HasLaw.id (μ := multivariateGaussian 0 (leastSquaresSandwich
      (lsExampleSampleLaw.map (lsExampleSample 0)) (recordDesign lsArmDesign) recordResponse)))
  rwa [lsArm_leastSquaresSandwich, lsArm_projectionCoef] at h

/-- **The coefficient of the arm by the delta method.** The image of the fit under the linear map
`β ↦ β₁` satisfies `√n (β̂_{n,1} - 3/2) ⇒ N(0, [[5/2]])`; every hypothesis of
`tendstoInDistribution_comp_leastSquaresFit` is verified. -/
theorem lsArm_tendstoInDistribution_coef :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      (matrixCLM !![(0 : ℝ), 1] (WithLp.toLp 2 (leastSquaresFit (recordDesign lsArmDesign)
        recordResponse lsExampleSample n ω)) -
        matrixCLM !![(0 : ℝ), 1] (WithLp.toLp 2 ![1 / 2, 3 / 2]))) atTop id
      (fun _ => lsExampleSampleLaw) (multivariateGaussian 0 !![5 / 2]) := by
  have hV : !![(0 : ℝ), 1] * leastSquaresSandwich (lsExampleSampleLaw.map (lsExampleSample 0))
      (recordDesign lsArmDesign) recordResponse * !![(0 : ℝ), 1]ᵀ = !![5 / 2] := by
    rw [lsArm_leastSquaresSandwich]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have h := tendstoInDistribution_comp_leastSquaresFit (r := recordResponse)
    isIIDSample_lsExampleSample measurable_lsArmDesign (measurable_snd.comp measurable_snd)
    (fun j => memLp_lsExample_record (measurable_lsArmDesign j)) lsArm_posDef
    lsArm_memLp_residual (matrixCLM !![(0 : ℝ), 1]).continuous.measurable
    (matrixCLM !![(0 : ℝ), 1]).hasFDerivAt (Y := id) (P' := multivariateGaussian 0 !![5 / 2])
    (by rw [hV]; exact HasLaw.id)
  rwa [lsArm_projectionCoef] at h

/-- **The standardized mean difference of the arm design.** Over the target covariate law of
`lsExampleTarget`, the standardized difference of the fitted surfaces of the two arms,
`∫ (z(true, x) - z(false, x)) ⬝ β̂_n dQ_X`, satisfies `√n (· - 3/2) ⇒ N(0, 5/2)`; every
hypothesis of `tendstoInDistribution_standardizedMean_leastSquaresFit` is verified. -/
theorem lsArm_tendstoInDistribution_standardized :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      (∫ x, (lsArmDesign true x - lsArmDesign false x) ⬝ᵥ leastSquaresFit
        (recordDesign lsArmDesign) recordResponse lsExampleSample n ω ∂lsExampleTarget.covLaw -
          3 / 2)) atTop id (fun _ => lsExampleSampleLaw) (gaussianReal 0 (5 / 2)) := by
  have hF : ∀ c : ℝ, ∫ _x, c ∂lsExampleTarget.covLaw = c := fun c => by
    rw [integral_const, probReal_univ, one_smul]
  have hζ : (fun j => ∫ x, (lsArmDesign true x - lsArmDesign false x) j
      ∂lsExampleTarget.covLaw) = ![0, 1] := by
    funext j
    fin_cases j <;> simp [lsArmDesign, hF, -integral_const]
  have hv : ((![0, 1] : Fin 2 → ℝ) ⬝ᵥ !![1 / 2, -1 / 2; -1 / 2, 5 / 2] *ᵥ ![0, 1]).toNNReal =
      5 / 2 := by
    norm_num [mulVec, dotProduct, Fin.sum_univ_two]
    rw [Real.toNNReal_div (by norm_num)]
    norm_num
  have hc : ∫ x, (lsArmDesign true x - lsArmDesign false x) ⬝ᵥ ![1 / 2, 3 / 2]
      ∂lsExampleTarget.covLaw = 3 / 2 := by
    simp [lsArmDesign, dotProduct, Fin.sum_univ_two, hF, -integral_const]
  have h := tendstoInDistribution_standardizedMean_leastSquaresFit (r := recordResponse)
    isIIDSample_lsExampleSample measurable_lsArmDesign (measurable_snd.comp measurable_snd)
    (fun j => memLp_lsExample_record (measurable_lsArmDesign j)) lsArm_posDef
    lsArm_memLp_residual (F := lsExampleTarget.covLaw)
    (u := fun x => lsArmDesign true x - lsArmDesign false x) (fun _ => Integrable.of_finite)
    (Y := id) (P' := gaussianReal 0 (5 / 2))
    (by rw [hζ, lsArm_leastSquaresSandwich, hv]; exact HasLaw.id)
  rwa [lsArm_projectionCoef, hc] at h

/-! ### The correct design -/

theorem measurable_lsExampleDesign_record (j : Fin 4) :
    Measurable fun o : Bool × Bool × ℝ => recordDesign lsExampleDesign o j :=
  measurable_recordDesign (fun _ _ => measurable_of_finite _) j

/-- **The design second moment of the correct design** `(1, 1[x], 1[t], 1[t] 1[x])`. -/
theorem lsExample_designGram :
    designGram (lsExampleSampleLaw.map (lsExampleSample 0)) (recordDesign lsExampleDesign) =
      !![1, 1 / 2, 1 / 2, 1 / 4; 1 / 2, 1 / 2, 1 / 4, 1 / 4; 1 / 2, 1 / 4, 1 / 2, 1 / 4;
        1 / 4, 1 / 4, 1 / 4, 1 / 4] := by
  ext j k
  rw [designGram, Matrix.of_apply, integral_lsExample_record (fun o =>
    recordDesign lsExampleDesign o j * recordDesign lsExampleDesign o k)
    ((measurable_lsExampleDesign_record j).mul (measurable_lsExampleDesign_record k))]
  fin_cases j <;> fin_cases k <;> norm_num [recordDesign, lsExampleDesign]

theorem lsExample_designGram_posDef :
    (designGram (lsExampleSampleLaw.map (lsExampleSample 0))
      (recordDesign lsExampleDesign)).PosDef :=
  posDef_gram_of_ae (fun j => memLp_lsExample_record (measurable_lsExampleDesign_record j))
    fun v hv => by
      have h00 := lsExample_record_of_ae hv false false
      have h01 := lsExample_record_of_ae hv false true
      have h10 := lsExample_record_of_ae hv true false
      have h11 := lsExample_record_of_ae hv true true
      simp [recordDesign, lsExampleDesign, dotProduct, Fin.sum_univ_four] at h00 h01 h10 h11
      funext j
      fin_cases j <;> simp <;> linarith

/-- **The population least squares coefficient of the correct design** is the true coefficient
`ξ₀ = (0, 1, 1, 1)`. -/
theorem lsExample_projectionCoef :
    projectionCoef (lsExampleSampleLaw.map (lsExampleSample 0)) (recordDesign lsExampleDesign)
      recordResponse = lsExampleCoef := by
  have hc : (fun j => ∫ o, recordDesign lsExampleDesign o j * recordResponse o
      ∂(lsExampleSampleLaw.map (lsExampleSample 0))) =
      designGram (lsExampleSampleLaw.map (lsExampleSample 0)) (recordDesign lsExampleDesign) *ᵥ
        lsExampleCoef := by
    funext j
    rw [integral_lsExample_record (fun o => recordDesign lsExampleDesign o j * recordResponse o)
      ((measurable_lsExampleDesign_record j).mul (measurable_snd.comp measurable_snd)),
      lsExample_designGram]
    fin_cases j <;> norm_num [recordDesign, recordResponse, lsExampleDesign, lsExampleCoef,
      mulVec, dotProduct, Fin.sum_univ_four]
  rw [projectionCoef, hc, mulVec_mulVec, nonsing_inv_mul _
    (isUnit_iff_ne_zero.2 lsExample_designGram_posDef.det_pos.ne'), one_mulVec]

/-- **The meat of the correct design is zero**: the outcome of `lsExampleTrial` has no noise, so
the residual at the true coefficient vanishes on the support. -/
theorem lsExample_residualMeat :
    residualMeat (lsExampleSampleLaw.map (lsExampleSample 0)) (recordDesign lsExampleDesign)
      recordResponse lsExampleCoef = 0 := by
  ext j k
  have hm : Measurable fun o : Bool × Bool × ℝ =>
      (recordResponse o - recordDesign lsExampleDesign o ⬝ᵥ lsExampleCoef) ^ 2 *
        (recordDesign lsExampleDesign o j * recordDesign lsExampleDesign o k) := by
    refine ((((measurable_snd.comp measurable_snd).sub ?_).pow_const 2).mul
      ((measurable_lsExampleDesign_record j).mul (measurable_lsExampleDesign_record k)))
    simp only [dotProduct]
    exact Finset.measurable_sum _ fun i _ => (measurable_lsExampleDesign_record i).mul_const _
  rw [residualMeat, Matrix.of_apply, integral_lsExample_record _ hm]
  have e : ∀ t x : Bool, recordResponse (x, t, lsExampleOutcome t x) -
      recordDesign lsExampleDesign (x, t, lsExampleOutcome t x) ⬝ᵥ lsExampleCoef = 0 :=
    fun t x => by
      simp only [recordResponse, recordDesign]
      rw [lsExampleDesign_dotProduct, sub_self]
  have e11 := e true true
  have e01 := e true false
  have e10 := e false true
  have e00 := e false false
  simp only [lsExampleOutcome] at e11 e01 e10 e00
  norm_num at e11 e01 e10 e00
  rw [e11, e01, e10, e00]
  simp

/-- **The sandwich of the correct design is zero.** -/
theorem lsExample_leastSquaresSandwich :
    leastSquaresSandwich (lsExampleSampleLaw.map (lsExampleSample 0))
      (recordDesign lsExampleDesign) recordResponse = 0 := by
  rw [leastSquaresSandwich, lsExample_projectionCoef, lsExample_residualMeat, Matrix.mul_zero,
    Matrix.zero_mul]

/-! ### A correct homoscedastic model -/

/-- The response `1[c₀] + 1[c₁] + 1[c₂]` of three coins `(c₀, c₁, c₂)`. -/
noncomputable def coinFitResponse (ω : Bool × Bool × Bool) : ℝ :=
  (if ω.1 then 1 else 0) + ((if ω.2.1 then 1 else 0) + if ω.2.2 then 1 else 0)

/-- The design `(1, 1[c₀])` of the first coin. -/
noncomputable def coinFitDesign (c : Bool) : Fin 2 → ℝ := ![1, if c then 1 else 0]

/-- The trial sample of the coins: the first of the two independent samples of `simSampleLaw`. -/
def coinFitSample (i : ℕ) (ω : (ℕ → Bool × Bool × Bool) × (ℕ → EuclideanSpace ℝ (Fin 2))) :
    Bool × Bool × Bool :=
  ω.1 i

theorem isIIDSample_coinFitSample : IsIIDSample coinFitSample simSampleLaw :=
  isIIDSample_independentSamplesLaw_fst _ _ (f := id) measurable_id

theorem map_coinFitSample : simSampleLaw.map (coinFitSample 0) = coinTrialLaw := by
  have := map_independentSamplesLaw_fst (coinTrial simOutcome).μ (bivariateNormal (1 / 2))
    (f := id) measurable_id 0
  rw [Measure.map_id] at this
  exact this

/-- **The design second moment of the coins** is `A = [[1, 1/2], [1/2, 1/2]]`. -/
theorem coinFit_designGram :
    designGram coinTrialLaw (fun o => coinFitDesign o.1) = !![1, 1 / 2; 1 / 2, 1 / 2] := by
  ext j k
  rw [designGram, Matrix.of_apply, integral_coinTrialLaw]
  fin_cases j <;> fin_cases k <;> norm_num [coinFitDesign]

theorem coinFit_posDef : (designGram coinTrialLaw fun o => coinFitDesign o.1).PosDef :=
  posDef_gram_of_ae (fun _ => MemLp.of_discrete) fun v hv => by
    rw [ae_coinTrialLaw_iff] at hv
    have h0 := hv (false, false, false)
    have h1 := hv (true, false, false)
    simp [coinFitDesign, dotProduct, Fin.sum_univ_two] at h0 h1
    funext j
    fin_cases j <;> simp <;> linarith

/-- The noise `1[c₁] + 1[c₂]` of the coins: a function of the last two coins. -/
noncomputable def coinFitNoise (p : Bool × Bool) : ℝ :=
  (if p.1 then 1 else 0) + if p.2 then 1 else 0

/-- A function of the last two coins has, given the first coin, the conditional expectation
equal to its mean. -/
theorem condExp_coinTrialLaw_snd (g : Bool × Bool → ℝ) :
    coinTrialLaw[fun o => g o.2 | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[coinTrialLaw]
      fun _ => ∫ o, g o.2 ∂coinTrialLaw := by
  have hind : IndepFun (fun o : Bool × Bool × Bool => id o.1) (fun o => id o.2) coinTrialLaw :=
    indepFun_prod (X := (id : Bool → Bool)) (Y := (id : Bool × Bool → Bool × Bool))
      measurable_id measurable_id
  exact condExp_indep_eq measurable_snd.comap_le measurable_fst.comap_le
    ((measurable_of_finite g).comp (comap_measurable Prod.snd)).stronglyMeasurable
    ((IndepFun_iff_Indep _ _ _).1 hind.symm)

/-- **The regression of the coins is linear**: `E[r | c₀] = 1 + 1[c₀] = (1, 1[c₀]) ⬝ (1, 1)`. -/
theorem coinFit_condExp :
    coinTrialLaw[coinFitResponse | MeasurableSpace.comap Prod.fst inferInstance]
      =ᵐ[coinTrialLaw] fun o => coinFitDesign o.1 ⬝ᵥ ![1, 1] := by
  have e : coinFitResponse = (fun o => if o.1 then (1 : ℝ) else 0) + fun o => coinFitNoise o.2 :=
    rfl
  have h2 : coinTrialLaw[fun o : Bool × Bool × Bool => if o.1 then (1 : ℝ) else 0 |
      MeasurableSpace.comap Prod.fst inferInstance] = fun o => if o.1 then (1 : ℝ) else 0 :=
    condExp_of_stronglyMeasurable measurable_fst.comap_le
      ((measurable_of_finite fun c : Bool => if c then (1 : ℝ) else 0).comp
        (comap_measurable Prod.fst)).stronglyMeasurable Integrable.of_finite
  filter_upwards [condExp_add (m := MeasurableSpace.comap Prod.fst inferInstance)
    (Integrable.of_finite (μ := coinTrialLaw) (f := fun o => if o.1 then (1 : ℝ) else 0))
    (Integrable.of_finite (f := fun o => coinFitNoise o.2)),
    condExp_coinTrialLaw_snd coinFitNoise] with o h1o h3o
  rw [e, h1o, Pi.add_apply, h2, h3o, integral_coinTrialLaw]
  rcases o with ⟨c, _⟩
  cases c <;> norm_num [coinFitNoise, coinFitDesign, dotProduct, Fin.sum_univ_two]

/-- **The conditional residual second moment of the coins is `1/2`.** -/
theorem coinFit_condExp_sq :
    coinTrialLaw[fun o => (coinFitResponse o - coinFitDesign o.1 ⬝ᵥ ![1, 1]) ^ 2 |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[coinTrialLaw] fun _ => 1 / 2 := by
  have e : (fun o : Bool × Bool × Bool => (coinFitResponse o - coinFitDesign o.1 ⬝ᵥ ![1, 1]) ^ 2) =
      fun o => (coinFitNoise o.2 - 1) ^ 2 := by
    funext o
    rcases o with ⟨c, _⟩
    cases c
    · norm_num [coinFitResponse, coinFitNoise, coinFitDesign, dotProduct, Fin.sum_univ_two]
    · norm_num [coinFitResponse, coinFitNoise, coinFitDesign, dotProduct, Fin.sum_univ_two]
      ring
  rw [e]
  filter_upwards [condExp_coinTrialLaw_snd fun p => (coinFitNoise p - 1) ^ 2] with o ho
  rw [ho, integral_coinTrialLaw]
  norm_num [coinFitNoise]

/-- The population least squares coefficient of the coins is `(1, 1)`. -/
theorem coinFit_projectionCoef :
    projectionCoef coinTrialLaw (fun o => coinFitDesign o.1) coinFitResponse = ![1, 1] :=
  projectionCoef_eq_of_condExp (C := Prod.fst) (w := coinFitDesign) measurable_fst
    (fun _ => measurable_of_finite _) (fun _ => MemLp.of_discrete) MemLp.of_discrete
    coinFit_posDef.det_pos.ne' coinFit_condExp

/-- **The sandwich of the coins** is `(1/2) A⁻¹ = [[1, -1], [-1, 2]]`. -/
theorem coinFit_leastSquaresSandwich :
    leastSquaresSandwich coinTrialLaw (fun o => coinFitDesign o.1) coinFitResponse =
      !![1, -1; -1, 2] := by
  rw [leastSquaresSandwich_eq_smul_inv (C := Prod.fst) (w := coinFitDesign) measurable_fst
    (fun _ => measurable_of_finite _) (fun _ => MemLp.of_discrete) MemLp.of_discrete
    coinFit_posDef.det_pos.ne' coinFit_condExp (fun _ => MemLp.of_discrete) coinFit_condExp_sq,
    coinFit_designGram, inv_lsArm_designGram]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- **Asymptotic normality under a correct homoscedastic model.** The least squares fit of the
coins satisfies `√n (β̂_n - (1, 1)) ⇒ N(0, (1/2) A⁻¹) = N(0, [[1, -1], [-1, 2]])`; every
hypothesis of `tendstoInDistribution_leastSquaresFit_homoscedastic` is verified, with
`σ² = 1/2`. -/
theorem coinFit_tendstoInDistribution :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      (WithLp.toLp 2 (leastSquaresFit (fun o => coinFitDesign o.1) coinFitResponse coinFitSample
        n ω) - WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))) atTop id
      (fun _ => simSampleLaw) (multivariateGaussian 0 !![1, -1; -1, 2]) := by
  have hV : (1 / 2 : ℝ) • (designGram coinTrialLaw fun o => coinFitDesign o.1)⁻¹ =
      !![1, -1; -1, 2] := by
    rw [coinFit_designGram, inv_lsArm_designGram]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  exact tendstoInDistribution_leastSquaresFit_homoscedastic (C := Prod.fst) (w := coinFitDesign)
    isIIDSample_coinFitSample map_coinFitSample measurable_fst (fun _ => measurable_of_finite _)
    (measurable_of_finite _) (fun _ => MemLp.of_discrete) MemLp.of_discrete coinFit_posDef
    coinFit_condExp (fun _ => MemLp.of_discrete) coinFit_condExp_sq (Y := id)
    (by rw [hV]; exact HasLaw.id)

end PopulationAdjustment

end CausalInference
