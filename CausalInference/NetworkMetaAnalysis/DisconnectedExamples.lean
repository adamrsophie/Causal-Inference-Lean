/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.DisconnectedIdentification
public import CausalInference.NetworkMetaAnalysis.DisconnectedRandomBaseline
public import CausalInference.NetworkMetaAnalysis.DisconnectedRandomBaselineBias
public import CausalInference.NetworkMetaAnalysis.DisconnectedArmBased
public import CausalInference.NetworkMetaAnalysis.DisconnectedReferencePrediction
public import CausalInference.NetworkMetaAnalysis.DisconnectedSingleArm
public import CausalInference.NetworkMetaRegression.IdentifiabilityFailures

/-!
# Worked examples for disconnected networks

* **Fixed baselines** (`disconnected_fixed_examples`): in the network `disconnectedArms` of the
  library (studies `{0, 2}` and `{1}`, treatment `1` joined to nothing) the arm level likelihood
  and Gaussian law do not identify the contrast of `1` against `2`, no statistic is unbiased for
  it, and its maximum likelihood estimate is not unique.
* **Random baselines on the same network** (`disconnected_randomBaseline_injective`,
  `disconnected_randomBaseline_shift`): the random baseline design has full column rank; the
  difference of the arm of `1` and the arm of `2` estimates `d̃_1 - d̃_2`, and a shift `δ` of the
  baseline of study `1` moves its expectation by exactly `δ`. Moment estimator limits with numbers:
  `randomBaseline_tendsto_example`.
* **A single arm study with random baselines** (`singleArm_random_glsEstimate`,
  `singleArm_fixed_glsEstimate`, `singleArm_shift_bias`): a two arm study `(A, B)` and a single
  arm study of `A`, arm variance `1`, baseline variance `1`, data `(0, 1, 3)`. Fixed baselines
  estimate `d_B = 1`; random baselines estimate `d_B = 1/4` and `m = 3/2`. A shift `δ` of the
  baseline of the single arm study changes the expected random baseline estimate of `d_B` by
  `-δ/4` and leaves the fixed baseline estimate unchanged.
* **A complete block** (`block_example`): two studies with arms `(0, 1)` and data
  `(0, 1; 2, 5)`; fixed and random baselines both give `d̃_1 = 2`.
* **Arm based pooling** (`armBased_example`): trials `(A, B)` with baseline `0` and `(A, C)` with
  baseline `10`, relative effects `d_B = 1`, `d_C = 2` in every trial; the arm based contrast of
  `B` against `A` is `-4`, the contrast based one is `1`. The trial counts of Goring et al. (2016)
  (`goring_counts_example`): each trial has odds ratio `2/7` or `1149/4000`, both in
  `(0.28, 0.29)`, while pooling the counts arm by arm gives `1179/6070 < 0.2`.
* **Reference prediction** (`refPred_weights_example`, `refPred_bias_example`): covariates
  `(0, 1, 2)` and target `3` give weights `(-2/3, 1/3, 4/3)` with squared sum `7/3`; a shift
  `g = 1/2` of the disconnected study gives the bias `1/2`.
* **Matching and down weighting** (`matching_example`, `omegaPooled_example`).

## Main results

* `disconnected_fixed_examples`, `disconnected_randomBaseline_injective`,
  `disconnected_randomBaseline_shift`, `randomBaseline_tendsto_example`.
* `singleArm_random_glsEstimate`, `singleArm_fixed_glsEstimate`, `singleArm_shift_glsEstimate`,
  `singleArm_shift_bias`, `block_example`.
* `armBased_example`, `goring_counts_example`.
* `refPred_weights_example`, `refPred_bias_example`, `refPred_variance_example`.
* `matching_example`, `omegaPooled_example`.
* Further instances (`disconnected_randomBaseline_unbiased`, `singleArm_common_shift`,
  `singleArm_random_ne_fixed`, `armBased_biased_example`, `refPred_prediction_example`,
  `refPredMean_bias_example`, `refPred_gaussian_variance_example`, `matching_matched_example`,
  `omegaPooled_weight_example`): one numeric instance for each general theorem not used above.

## References

* S. Dias and A. E. Ades, *Absolute or relative effects? Arm-based synthesis of trial data*,
  Research Synthesis Methods 7 (2016).
* S. M. Goring, P. Gustafson, Y. Liu, S. Saab, S. K. Cline and R. W. Platt, *Disconnected by
  design: analytic approach in treatment networks having no common comparator*, Research
  Synthesis Methods 7 (2016).
* H. Thom, J. Leahy and J. P. Jansen, *Network Meta-analysis on Disconnected Evidence Networks
  When Only Aggregate Data Are Available: Modified Methods to Include Disconnected Trials and
  Single-Arm Studies while Minimizing Bias*, Medical Decision Making 42 (2022).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory Filter NetworkMetaRegression IndirectComparison
open scoped Topology

/-! ### Fixed and random baselines on a disconnected network -/

/-- **Fixed baselines on the library network `disconnectedArms`**: at the parameter `(0, 0)`
there is a second parameter with the same likelihood and Gaussian law and a different contrast of
`1` against `2`; no statistic is unbiased for that contrast under the Gaussian family. -/
theorem disconnected_fixed_examples :
    (∃ d' : {k : Fin 3 // k ≠ 2} → ℝ,
      (∀ (f L : ℝ → ℝ → ℝ) (ginv : ℝ → ℝ) (ipd agd : List (ArmIndex disconnectedArms × ℝ)),
        armLikelihood f L ginv disconnectedBase 2 (Sum.elim 0 d') ipd agd =
          armLikelihood f L ginv disconnectedBase 2 (Sum.elim 0 0) ipd agd) ∧
      (∀ v : ArmIndex disconnectedArms → NNReal,
        Measure.pi (fun x => gaussianReal
          ((armDesign disconnectedArms disconnectedBase 2 *ᵥ Sum.elim 0 d') x) (v x)) =
        Measure.pi (fun x => gaussianReal
          ((armDesign disconnectedArms disconnectedBase 2 *ᵥ Sum.elim 0 0) x) (v x))) ∧
      padReference 2 d' 2 - padReference 2 d' 1 ≠ padReference 2 0 2 - padReference 2 0 1) ∧
    ¬∃ T : (ArmIndex disconnectedArms → ℝ) → ℝ, ∀ β,
      ∫ y, T y ∂Measure.pi (fun x => gaussianReal
        ((armDesign disconnectedArms disconnectedBase 2 *ᵥ β) x) 1) =
        padReference 2 (β ∘ Sum.inr) 2 - padReference 2 (β ∘ Sum.inr) 1 :=
  ⟨exists_armLaw_eq_of_not_reachable 2 not_reachable_disconnected 0 0,
    not_exists_unbiased_of_not_reachable_arm 2 not_reachable_disconnected fun m =>
      Measure.pi fun x => gaussianReal (m x) 1⟩

/-- **The maximum likelihood estimate on the disconnected network is not unique**: any maximizer
of the likelihood with intercepts `0` has a second one with another contrast of `1` against
`2`. -/
theorem disconnected_maximizer_example (f L : ℝ → ℝ → ℝ) (ginv : ℝ → ℝ)
    (ipd agd : List (ArmIndex disconnectedArms × ℝ)) (d : {k : Fin 3 // k ≠ 2} → ℝ)
    (hmax : ∀ β, armLikelihood f L ginv disconnectedBase 2 β ipd agd ≤
      armLikelihood f L ginv disconnectedBase 2 (Sum.elim 0 d) ipd agd) :
    ∃ d' : {k : Fin 3 // k ≠ 2} → ℝ,
      (∀ β, armLikelihood f L ginv disconnectedBase 2 β ipd agd ≤
        armLikelihood f L ginv disconnectedBase 2 (Sum.elim 0 d') ipd agd) ∧
      padReference 2 d' 2 - padReference 2 d' 1 ≠ padReference 2 d 2 - padReference 2 d 1 :=
  armLikelihood_maximizer_not_unique 2 not_reachable_disconnected f L ginv ipd agd 0 d hmax

/-- **Random baselines identify the disconnected network**: every treatment appears in an arm, so
the random baseline design has full column rank. -/
theorem disconnected_randomBaseline_injective :
    Function.Injective (randomBaselineDesign disconnectedArms 2).mulVec :=
  randomBaselineDesign_injective 2 (by decide)

/-- The arm of treatment `1` (study `1`) minus the arm of treatment `2` (study `0`). -/
def disconnectedArmContrast (y : ArmIndex disconnectedArms → ℝ) : ℝ :=
  y ⟨(1, 1), by decide⟩ - y ⟨(0, 2), by decide⟩

/-- **A shifted baseline passes in full on the disconnected network.** Under point masses at the
arm means, the statistic `y_{(1,1)} - y_{(0,2)}` has expectation `d̃_1 - d̃_2` under random
baselines, and `d̃_1 - d̃_2 + δ` when the baseline mean of study `1` is shifted by `δ`. -/
theorem disconnected_randomBaseline_shift (β : Unit ⊕ {k : Fin 3 // k ≠ 2} → ℝ) (δ : ℝ) :
    ∫ y, disconnectedArmContrast y ∂Measure.dirac (fun x : ArmIndex disconnectedArms =>
        (randomBaselineDesign disconnectedArms 2 *ᵥ β) x + if x.1.1 = 1 then δ else 0) =
      (padReference 2 (β ∘ Sum.inr) 1 - padReference 2 (β ∘ Sum.inr) 2) + δ := by
  have hmeas : StronglyMeasurable disconnectedArmContrast :=
    Measurable.stronglyMeasurable (by unfold disconnectedArmContrast; fun_prop)
  have h := randomBaseline_shift_bias 2 (fun m => Measure.dirac m) disconnectedArmContrast
    (s := 2) (t := 1)
    (fun β => by
      rw [integral_dirac' _ _ hmeas]
      simp only [disconnectedArmContrast, randomBaselineDesign_mulVec]
      ring)
    (fun j : Fin 2 => j = 1) (fun k : Fin 3 => k = 1) (by decide) (by decide) δ β
  rw [h]
  simp

/-- **The moment estimator with numbers**: if the reference arms of the first subnetwork have mean
`2` (`m = 2`, `d̃_s = 0`) and those of the second mean `5` (`d̃_t = 3`), the average difference
converges almost surely to `3`. -/
theorem randomBaseline_tendsto_example {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {O : ℕ → Ω → ℝ × ℝ} (hO : IsIIDSample O μ)
    (hU : Integrable (fun ω => (O 0 ω).1) μ) (hW : Integrable (fun ω => (O 0 ω).2) μ)
    (EU : ∫ ω, (O 0 ω).1 ∂μ = 2) (EW : ∫ ω, (O 0 ω).2 ∂μ = 5) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ((O i ω).2 - (O i ω).1))
      atTop (𝓝 3) := by
  have h := randomBaseline_tendsto hO hU hW (ms := 2) (ds := 0) (mt := 2) (dt := 3)
    (by rw [EU]; norm_num) (by rw [EW]; norm_num)
  filter_upwards [h] with ω hω
  convert hω using 2
  norm_num

/-! ### A single arm study with random baselines -/

/-- Random baseline design: arms `(1, A)`, `(1, B)`, `(2, A)`; parameters `(m, d_B)`. -/
noncomputable def singleArmRandomDesign : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 1, 1; 1, 0]

/-- Fixed baseline design: parameters `(μ₁, μ₂, d_B)`. -/
noncomputable def singleArmFixedDesign : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 1, 0, 1; 0, 1, 0]

/-- Study incidence of the arms. -/
noncomputable def singleArmStudy : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 1, 0; 0, 1]

/-- Covariance with arm variance `1` and baseline variance `1`. -/
noncomputable def singleArmCov : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 1, 2, 0; 0, 0, 2]

theorem singleArmCov_eq :
    singleArmCov = (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      (1 : ℝ) • (singleArmStudy * singleArmStudyᵀ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [singleArmCov, singleArmStudy, Matrix.vecHead, Matrix.vecTail, Function.swap] <;>
      norm_num

theorem singleArmCov_posDef : singleArmCov.PosDef := by
  rw [singleArmCov_eq]
  exact posDef_smul_one_add_smul_mul_transpose one_pos zero_le_one _

theorem singleArmRandomDesign_injective : Function.Injective singleArmRandomDesign.mulVec := by
  intro v w h
  have e : ∀ i, (singleArmRandomDesign *ᵥ v) i = (singleArmRandomDesign *ᵥ w) i := fun i => by
    rw [h]
  have e0 : v 0 = w 0 := by simpa [singleArmRandomDesign, mulVec, dotProduct] using e 0
  have e1 : v 0 + v 1 = w 0 + w 1 := by
    simpa [singleArmRandomDesign, mulVec, dotProduct, Fin.sum_univ_two] using e 1
  funext i
  fin_cases i
  · exact e0
  · change v 1 = w 1
    linarith

theorem singleArmFixedDesign_injective : Function.Injective singleArmFixedDesign.mulVec := by
  intro v w h
  have e : ∀ i, (singleArmFixedDesign *ᵥ v) i = (singleArmFixedDesign *ᵥ w) i := fun i => by
    rw [h]
  have e0 : v 0 = w 0 := by
    simpa [singleArmFixedDesign, mulVec, dotProduct, Fin.sum_univ_succ] using e 0
  have e1 : v 0 + v 2 = w 0 + w 2 := by
    simpa [singleArmFixedDesign, mulVec, dotProduct, Fin.sum_univ_succ] using e 1
  have e2 : v 1 = w 1 := by
    simpa [singleArmFixedDesign, mulVec, dotProduct, Fin.sum_univ_succ] using e 2
  funext i
  fin_cases i
  · exact e0
  · exact e2
  · change v 2 = w 2
    linarith

/-- **Random baselines with a single arm study**: for data `(0, 1, 3)` the random baseline
estimate is `(m, d_B) = (3/2, 1/4)`. -/
theorem singleArm_random_glsEstimate :
    glsEstimate singleArmRandomDesign singleArmCov ![0, 1, 3] = ![3 / 2, 1 / 4] := by
  refine glsEstimate_eq_of_residual (w := ![-3 / 4, 0, 3 / 4]) singleArmCov_posDef
    singleArmRandomDesign_injective ?_ ?_
  · ext i
    fin_cases i <;>
      norm_num [singleArmCov, singleArmRandomDesign, mulVec, dotProduct, Fin.sum_univ_succ]
  · ext i
    fin_cases i <;>
      norm_num [singleArmRandomDesign, mulVec, dotProduct, Fin.sum_univ_succ, transpose_apply]

/-- **Fixed baselines with a single arm study**: for data `(0, 1, 3)` the fixed baseline estimate
is `(μ₁, μ₂, d_B) = (0, 3, 1)`; the single arm study does not inform `d_B`. -/
theorem singleArm_fixed_glsEstimate :
    glsEstimate singleArmFixedDesign (1 : Matrix (Fin 3) (Fin 3) ℝ) ![0, 1, 3] = ![0, 3, 1] := by
  refine glsEstimate_eq_of_residual (w := 0) Matrix.PosDef.one singleArmFixedDesign_injective
    ?_ (by simp)
  ext i
  fin_cases i <;> simp [singleArmFixedDesign, mulVec, dotProduct]

/-- **The response of the random baseline estimate to a shift of the single arm study**: the
estimate of the unit shift `(0, 0, 1)` is `(1/2, -1/4)`; the fixed baseline estimate of the same
shift is `(0, 1, 0)`, with no change in `d_B`. -/
theorem singleArm_shift_glsEstimate :
    glsEstimate singleArmRandomDesign singleArmCov ![0, 0, 1] = ![1 / 2, -1 / 4] ∧
      glsEstimate singleArmFixedDesign (1 : Matrix (Fin 3) (Fin 3) ℝ) ![0, 0, 1] = ![0, 1, 0] := by
  constructor
  · refine glsEstimate_eq_of_residual (w := ![-1 / 4, 0, 1 / 4]) singleArmCov_posDef
      singleArmRandomDesign_injective ?_ ?_
    · ext i
      fin_cases i <;>
        norm_num [singleArmCov, singleArmRandomDesign, mulVec, dotProduct, Fin.sum_univ_succ]
    · ext i
      fin_cases i <;>
        norm_num [singleArmRandomDesign, mulVec, dotProduct, Fin.sum_univ_succ, transpose_apply]
  · refine glsEstimate_eq_of_residual (w := 0) Matrix.PosDef.one singleArmFixedDesign_injective
      ?_ (by simp)
    ext i
    fin_cases i <;> simp [singleArmFixedDesign, mulVec, dotProduct]

/-- **A shift of the single arm baseline biases the random baseline estimate by `-δ/4`.** Under a
point mass at the means `X (m, d_B) + δ (0, 0, 1)`, the expected random baseline estimate of `d_B`
is `d_B - δ/4`. -/
theorem singleArm_shift_bias (β : Fin 2 → ℝ) (δ : ℝ) :
    ∫ ω, glsEstimate singleArmRandomDesign singleArmCov
        (fun i => (fun (i : Fin 3) (_ : Unit) => (singleArmRandomDesign *ᵥ β) i +
          δ * ![0, 0, 1] i) i ω) 1 ∂Measure.dirac () = β 1 - δ / 4 := by
  rw [integral_glsEstimate_shift (fun i => integrable_const _) singleArmCov_posDef
    singleArmRandomDesign_injective (β := β) (s := δ • ![0, 0, 1]) (fun i => by simp)]
  have h := singleArm_shift_glsEstimate.1
  rw [glsEstimate] at h
  rw [mulVec_smul, h]
  simp
  ring

/-! ### A complete block -/

/-- **A complete block**: two studies with arms `0, 1` and data `y = (0, 1; 2, 5)`. Random
baselines (`v = σ² = 1`) and fixed baselines both estimate `d̃_1 = ȳ_{·1} - ȳ_{·0} = 2`. -/
theorem block_example :
    let y : Fin 2 × Fin 2 → ℝ := fun x => ![![0, 1], ![2, 5]] x.1 x.2
    glsEstimate (blockRandomDesign (J := Fin 2) (0 : Fin 2)) (blockRandomCov 1 1) y
        (Sum.inr ⟨1, by decide⟩) = 2 ∧
      glsEstimate (blockFixedDesign (J := Fin 2) (0 : Fin 2))
        ((1 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)) y
        (Sum.inr ⟨1, by decide⟩) = 2 := by
  intro y
  have hc : blockColumnMean y 1 - blockColumnMean y 0 = 2 := by
    simp [blockColumnMean, y, Fin.sum_univ_two]
    norm_num
  exact ⟨(blockRandom_glsEstimate_inr 0 one_pos zero_le_one y _).trans hc,
    (blockFixed_glsEstimate_inr 0 one_pos y _).trans hc⟩

/-- **Balance in the complete block**: the two estimates coincide for every data. -/
theorem block_balance_example (y : Fin 2 × Fin 2 → ℝ) :
    glsEstimate (blockRandomDesign (J := Fin 2) (0 : Fin 2)) (blockRandomCov 1 1) y
        (Sum.inr ⟨1, by decide⟩) =
      glsEstimate (blockFixedDesign (J := Fin 2) (0 : Fin 2))
        ((1 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)) y (Sum.inr ⟨1, by decide⟩) :=
  blockRandom_glsEstimate_eq_blockFixed 0 one_pos zero_le_one y _

/-! ### Arm based pooling -/

/-- Trials `(A, B)` and `(A, C)`: treatments `0 = A, 1 = B, 2 = C`. -/
def abArms : Fin 2 → Finset (Fin 3) := ![{0, 1}, {0, 2}]

/-- **Arm based pooling breaks randomization.** With baselines `0` and `10` and relative effects
`d = (0, 1, 2)` in every trial, the arm based contrast of `B` against `A` is `-4`, while the
contrast based estimate is the true `1`. -/
theorem armBased_example :
    let y : Fin 2 → Fin 3 → ℝ := fun j k => ![0, 10] j + ![0, 1, 2] k
    armBasedMean abArms y 1 - armBasedMean abArms y 0 = -4 ∧
      withinStudyContrast abArms y 0 1 = 1 := by
  intro y
  have hy : ∀ j k, k ∈ abArms j → y j k = ![0, 10] j + ![0, 1, 2] k := fun _ _ _ => rfl
  have h1 : Finset.univ.filter (fun j => (1 : Fin 3) ∈ abArms j) = {0} := by decide
  have h0 : Finset.univ.filter (fun j => (0 : Fin 3) ∈ abArms j) = {0, 1} := by decide
  have h01 : Finset.univ.filter (fun j => (0 : Fin 3) ∈ abArms j ∧ (1 : Fin 3) ∈ abArms j) =
      {0} := by decide
  refine ⟨?_, ?_⟩
  · rw [armBasedMean_sub hy (by rw [h0]; simp) (by rw [h1]; simp)]
    simp only [armBasedMean, h0, h1]
    norm_num
  · rw [withinStudyContrast_eq hy (by rw [h01]; simp)]
    norm_num

/-- **The trial counts of Goring et al. (2016).** Trials `1, 3` have `6000/10000` responders on
treatment `1` and `30/100` on treatment `2`; trials `2, 4` have `70/140` and `1149/5149`. The odds
ratios of `2` against `1` are `2/7` and `1149/4000`, both in `(0.28, 0.29)`; pooling the counts arm
by arm over the four trials gives the odds ratio `1179/6070 < 0.2`. -/
theorem goring_counts_example :
    ((30 : ℝ) / 70) / (6000 / 4000) = 2 / 7 ∧ ((1149 : ℝ) / 4000) / (70 / 70) = 1149 / 4000 ∧
      (0.28 : ℝ) < 2 / 7 ∧ (2 / 7 : ℝ) < 0.29 ∧ (0.28 : ℝ) < 1149 / 4000 ∧
      (1149 / 4000 : ℝ) < 0.29 ∧
      ((2 * 30 + 2 * 1149 : ℝ) / (2 * 70 + 2 * 4000)) /
        ((2 * 6000 + 2 * 70) / (2 * 4000 + 2 * 70)) = 1179 / 6070 ∧
      (1179 / 6070 : ℝ) < 0.2 := by
  norm_num

/-! ### Reference prediction -/

/-- **The prediction weights for covariates `(0, 1, 2)` at `3`** are `(-2/3, 1/3, 4/3)`; they sum
to `1`, reproduce the covariate `3`, and their squares sum to `7/3 = 1/3 + (3 - 1)²/2`. -/
theorem refPred_weights_example :
    let x : Fin 3 → ℝ := ![0, 1, 2]
    (refPredWeight x 3 0 = -2 / 3 ∧ refPredWeight x 3 1 = 1 / 3 ∧ refPredWeight x 3 2 = 4 / 3) ∧
      ∑ i, refPredWeight x 3 i = 1 ∧ ∑ i, refPredWeight x 3 i * x i = 3 ∧
      ∑ i, refPredWeight x 3 i ^ 2 = 7 / 3 := by
  intro x
  have hm : refPredMean x = 1 := by simp [refPredMean, x, Fin.sum_univ_succ]; norm_num
  have hS : refPredSxx x = 2 := by
    simp [refPredSxx, hm, x, Fin.sum_univ_succ]; norm_num
  refine ⟨⟨?_, ?_, ?_⟩, sum_refPredWeight x 3, sum_refPredWeight_mul (by rw [hS]; norm_num) 3,
    ?_⟩
  · norm_num [refPredWeight, hm, hS, x]
  · norm_num [refPredWeight, hm, hS, x]
  · norm_num [refPredWeight, hm, hS, x]
  · rw [sum_refPredWeight_sq (by rw [hS]; norm_num), hm, hS]
    norm_num

/-- **Reference prediction with a shifted disconnected study.** Reference arms with means
`1 + x_i` at `x = (0, 1, 2)` and a disconnected arm with mean `(1 + 3 + 1/2) + 2 = 13/2` at
`x_s = 3`: the expected estimate exceeds `d_k = 2` by the shift `1/2`. Without the shift (mean
`6`) the estimate is unbiased. -/
theorem refPred_bias_example :
    (∫ _ω, refPredEstimate ![0, 1, 2] 3 (13 / 2) (fun i => 1 + ![0, 1, 2] i)
        ∂Measure.dirac () - 2 = 1 / 2) ∧
      ∫ _ω, refPredEstimate ![0, 1, 2] 3 6 (fun i => 1 + ![0, 1, 2] i) ∂Measure.dirac () = 2 := by
  have hm : refPredMean (![0, 1, 2] : Fin 3 → ℝ) = 1 := by
    simp [refPredMean, Fin.sum_univ_succ]; norm_num
  have hS : refPredSxx (![0, 1, 2] : Fin 3 → ℝ) ≠ 0 := by
    simp [refPredSxx, hm, Fin.sum_univ_succ]; norm_num
  refine ⟨integral_refPredEstimate_shift (μ := Measure.dirac ()) (Y := fun _ : Unit => 13 / 2)
      (R := fun i _ => 1 + ![0, 1, 2] i) (m := 1) (b := 1) (g := 1 / 2) (dk := 2) hS 3
      (integrable_const _) (fun _ => integrable_const _) (by simp; norm_num) (fun i => by simp),
    (integral_refPredEstimate_eq_iff (μ := Measure.dirac ()) (Y := fun _ : Unit => 6)
      (R := fun i _ => 1 + ![0, 1, 2] i) (m := 1) (b := 1) (μs := 4) (dk := 2) hS 3
      (integrable_const _) (fun _ => integrable_const _) (by simp; norm_num)
      (fun i => by simp)).2 (by norm_num)⟩

/-- **The variance formula under a point mass**: every variance is zero and the formula gives
`0`; with unit variances the same weights give `1 + 7/3 = 10/3`. -/
theorem refPred_variance_example :
    Var[fun _ : Unit => refPredEstimate ![0, 1, 2] 3 5 (fun i => 1 + ![0, 1, 2] i);
        Measure.dirac ()] = 0 ∧
      (1 : ℝ) + ∑ i, refPredWeight ![0, 1, 2] 3 i ^ 2 * 1 = 10 / 3 := by
  constructor
  · rw [variance_refPredEstimate (μ := Measure.dirac ()) (Y := fun _ : Unit => 5)
      (R := fun i _ => 1 + ![0, 1, 2] i) _ _ (memLp_const _) (fun _ => memLp_const _) 0]
    · simp
    · ext o o'
      simp [BiasAnalysis.MeasurementError.covMatrix, covariance]
  · simp only [mul_one]
    rw [refPred_weights_example.2.2.2]
    norm_num

/-! ### Matching and down weighting -/

/-- **Aggregate level matching with an affine baseline.** Two point populations with baselines
`1 + 2 x̄ + ρ`, covariates `x̄ = (1/2, 3/10)`, residuals `ρ = (1/10, 0)` and shifts `α = (0, 1)`:
the plug in estimate of treatment `1` has bias `2 (1/2 - 3/10) + 1/10 = 1/2`, and the matching
bound `2 |1/2 - 3/10| = 2/5` holds. -/
theorem matching_example :
    let base : Fin 2 → ℝ := fun j => 1 + 2 * ![1 / 2, 3 / 10] j + ![1 / 10, 0] j
    let P : Fin 2 → Population Unit Unit (Fin 2) := fun j => pointPopulation fun t =>
      base j + ![0, 1] t
    id ((P 0).armMean 1) - id ((P 1).armMean 0) - (P 0).marginalEffect id 0 1 = 1 / 2 ∧
      |id ((P 0).armMean 1) - id ((P 1).armMean 0) - (P 0).marginalEffect id 0 1 -
        (![1 / 10, 0] 0 - ![1 / 10, 0] 1)| ≤ 2 * ∑ _i : Fin 1, |![1 / 2, 3 / 10] 0 -
          ![1 / 2, 3 / 10] 1| := by
  intro base P
  have hA : AdditiveArmModel id P base ![0, 1] 0 :=
    ⟨fun j t => by simp [P, pointPopulation_armMean], by simp⟩
  have hb : ∀ j, base j = 1 + ∑ i : Fin 1, (fun _ => (2 : ℝ)) i *
      (fun j _ => ![1 / 2, 3 / 10] j) j i + ![1 / 10, 0] j := fun j => by simp [base]
  refine ⟨?_, ?_⟩
  · rw [matching_bias_eq hA hb 0 1 0 1]
    simp
    norm_num
  · exact matching_bias_le hA hb (fun _ => by norm_num) 0 1 0 1

/-- **Down weighting with numbers**: `v_R = v_M = 1`, `ω = 1/2` and a matched bias `b = 1` give
the pooled bias `1/3`. -/
theorem omegaPooled_example (d : ℝ) :
    ∫ ω', omegaPooled 1 1 (1 / 2) ((fun _ : Unit => d) ω') ((fun _ : Unit => d + 1) ω')
        ∂Measure.dirac () - d = 1 / 3 ∧ |(1 / 2 : ℝ) * 1 * 1 / (1 + 1 / 2 * 1)| ≤ |(1 : ℝ)| ∧
      Tendsto (fun ω : ℝ => ω * 1 * 1 / (1 + ω * 1)) (𝓝 0) (𝓝 0) := by
  refine ⟨?_, omegaPooled_bias_abs_le one_pos one_pos (by norm_num) 1,
    tendsto_omegaPooled_bias one_pos 1⟩
  rw [integral_omegaPooled_sub (d := d) (b := 1) one_pos one_pos (by norm_num)
    (integrable_const _) (integrable_const _) (by simp) (by simp)]
  norm_num

/-- The down weighted estimate is the precision weighted average: with `v_R = 1`, `v_M = 2`,
`ω = 1`, estimates `0` and `3` give `1`. -/
theorem omegaPooled_precision_example : omegaPooled 1 2 1 0 3 = 1 := by
  rw [omegaPooled_eq_precision one_pos two_pos zero_le_one]
  norm_num

/-! ### Further instances -/

/-- **The random baseline estimate is unbiased on the disconnected network**: under independent
Gaussian arms of variance `1` and means from the random baseline design, the generalized least
squares contrast of any two treatments has expectation the true contrast. -/
theorem disconnected_randomBaseline_unbiased (β : Unit ⊕ {k : Fin 3 // k ≠ 2} → ℝ)
    (s t : Fin 3) :
    ∫ y, (padReference 2 (glsEstimate (randomBaselineDesign disconnectedArms 2) 1
        (fun i => y i) ∘ Sum.inr) t - padReference 2 (glsEstimate
        (randomBaselineDesign disconnectedArms 2) 1 (fun i => y i) ∘ Sum.inr) s)
        ∂Measure.pi (fun i => gaussianReal ((randomBaselineDesign disconnectedArms 2 *ᵥ β) i)
          (1 : ℝ).toNNReal) =
      padReference 2 (β ∘ Sum.inr) t - padReference 2 (β ∘ Sum.inr) s := by
  have h := isLinearModel_pi_gaussian (randomBaselineDesign disconnectedArms 2)
    (v := fun _ => 1) (fun _ => one_pos)
  rw [diagonal_one] at h
  exact randomBaseline_integral_glsEstimate 2 (by decide) h Matrix.PosDef.one β s t

/-- **A common shift of all baselines passes to the mean only**: adding `c` to every arm of the
single arm example moves the expected random baseline estimate of `m` by `c` and leaves that of
`d_B` unchanged. -/
theorem singleArm_common_shift (β : Fin 2 → ℝ) (c : ℝ) :
    ∫ ω, glsEstimate singleArmRandomDesign singleArmCov
        (fun i => (fun (i : Fin 3) (_ : Unit) => (singleArmRandomDesign *ᵥ β) i + c) i ω) 1
        ∂Measure.dirac () = β 1 := by
  have h := integral_glsEstimate_shift_of_mem (μ := Measure.dirac ())
    (Y := fun (i : Fin 3) (_ : Unit) => (singleArmRandomDesign *ᵥ β) i + c)
    (fun i => integrable_const _) singleArmCov_posDef singleArmRandomDesign_injective (β := β)
    (γ := ![c, 0])
    (fun i => by fin_cases i <;> simp [singleArmRandomDesign, mulVec, dotProduct]) 1
  rw [h]
  simp

/-- **Joint estimation differs with random baselines**: for data `(0, 1, 3)` the random baseline
estimate `1/4` of `d_B` differs from the fixed baseline estimate `1`. -/
theorem singleArm_random_ne_fixed :
    glsEstimate singleArmRandomDesign singleArmCov ![0, 1, 3] 1 ≠
      glsEstimate singleArmFixedDesign (1 : Matrix (Fin 3) (Fin 3) ℝ) ![0, 1, 3] 2 := by
  rw [singleArm_random_glsEstimate, singleArm_fixed_glsEstimate]
  norm_num

/-- **The criterion for arm based pooling fails in the example**: the average baselines of the
studies including `B` (`0`) and `A` (`5`) differ, so the arm based contrast is not `d_B - d_A`. -/
theorem armBased_biased_example :
    armBasedMean abArms (fun j k => ![0, 10] j + ![0, 1, 2] k) 1 -
        armBasedMean abArms (fun j k => ![0, 10] j + ![0, 1, 2] k) 0 ≠
      ![0, 1, 2] 1 - ![0, 1, 2] 0 := by
  have h1 : Finset.univ.filter (fun j => (1 : Fin 3) ∈ abArms j) = {0} := by decide
  have h0 : Finset.univ.filter (fun j => (0 : Fin 3) ∈ abArms j) = {0, 1} := by decide
  rw [Ne, armBasedMean_sub_eq_iff (μ := ![0, 10]) (fun _ _ _ => rfl) (by rw [h0]; simp)
    (by rw [h1]; simp)]
  simp only [armBasedMean, h0, h1]
  norm_num

/-- **The least squares form of the prediction**: reference arms `(1, 2, 4)` at covariates
`(0, 1, 2)` predict `16/3` at `x = 3`, the mean `7/3` plus the slope `3/2` times `3 - 1`. -/
theorem refPred_prediction_example :
    ∑ i, refPredWeight ![0, 1, 2] 3 i * ![1, 2, 4] i = 16 / 3 := by
  have hm : refPredMean (![0, 1, 2] : Fin 3 → ℝ) = 1 := by
    simp [refPredMean, Fin.sum_univ_succ]; norm_num
  have hS : refPredSxx (![0, 1, 2] : Fin 3 → ℝ) = 2 := by
    simp [refPredSxx, hm, Fin.sum_univ_succ]; norm_num
  rw [sum_refPredWeight_mul_eq, hm, hS]
  simp [Fin.sum_univ_succ]
  norm_num

/-- **Reference prediction without covariates under point masses**: reference arms of mean `2`
and a disconnected arm of mean `5 = 3 + 2` give the expectation `2 + (3 - 2) = 3`. The general
bias theorem gives the same value. -/
theorem refPredMean_bias_example :
    ∫ _ω, refPredMeanEstimate 5 (fun _ : Fin 3 => 2) ∂Measure.dirac () = 3 := by
  rw [integral_refPredMeanEstimate (μ := Measure.dirac ()) (Y := fun _ : Unit => 5)
    (R := fun _ _ => 2) (m := 2) (μs := 3) (dk := 2) (integrable_const _)
    (fun _ => integrable_const _) (by simp; norm_num) (fun _ => by simp)]
  norm_num

/-- **The variances under independent standard Gaussian arms**: with covariates `(0, 1, 2)` and
target `3` the reference prediction estimate has variance `1 + 7/3 = 10/3`; without covariates
it has variance `1 + 3/9 = 4/3`. -/
theorem refPred_gaussian_variance_example :
    Var[fun x : Option (Fin 3) → ℝ => refPredEstimate ![0, 1, 2] 3 (x none) (fun i => x (some i));
        Measure.pi fun _ => gaussianReal 0 1] = 10 / 3 ∧
      Var[fun x : Option (Fin 3) → ℝ => refPredMeanEstimate (x none) (fun i => x (some i));
        Measure.pi fun _ => gaussianReal 0 1] = 4 / 3 := by
  have h := isLinearModel_pi_gaussian (1 : Matrix (Option (Fin 3)) (Option (Fin 3)) ℝ)
    (v := fun _ => 1) (fun _ => one_pos)
  have hP : (Measure.pi fun i : Option (Fin 3) =>
      gaussianReal (((1 : Matrix (Option (Fin 3)) (Option (Fin 3)) ℝ) *ᵥ 0) i)
        (1 : ℝ).toNNReal) = Measure.pi fun _ => gaussianReal 0 1 := by simp
  have hm := h.memLp 0
  have hc := h.covMatrix_eq 0
  simp only [hP] at hm hc
  have hZ : (fun o : Option (Fin 3) => Option.elim o (fun x : Option (Fin 3) → ℝ => x none)
      fun i x => x (some i)) = fun o x => x o := by
    funext o
    cases o <;> rfl
  have hcov : BiasAnalysis.MeasurementError.covMatrix (Measure.pi fun _ => gaussianReal 0 1)
      (fun o : Option (Fin 3) => Option.elim o (fun x : Option (Fin 3) → ℝ => x none)
        fun i x => x (some i)) = diagonal fun _ => 1 := by
    rw [hZ]
    exact hc
  constructor
  · rw [variance_refPredEstimate (Y := fun x : Option (Fin 3) → ℝ => x none)
      (R := fun i x => x (some i)) _ _ (hm none) (fun i => hm (some i)) _ hcov]
    simp only [mul_one]
    rw [refPred_weights_example.2.2.2]
    norm_num
  · rw [variance_refPredMeanEstimate (Y := fun x : Option (Fin 3) → ℝ => x none)
      (R := fun i x => x (some i)) (hm none) (fun i => hm (some i)) _ hcov]
    simp
    norm_num

/-- **Matched covariates leave only the residual difference**: two point populations with the
same covariate `1/2`, baselines `1 + 2 · 1/2 + ρ_j`, residuals `ρ = (1/10, 0)` and shifts
`α = (0, 1)`: the bias of aggregate level matching is `ρ_s - ρ_m = 1/10`. -/
theorem matching_matched_example :
    let base : Fin 2 → ℝ := fun j => 1 + 2 * (1 / 2) + ![1 / 10, 0] j
    let P : Fin 2 → Population Unit Unit (Fin 2) := fun j => pointPopulation fun t =>
      base j + ![0, 1] t
    id ((P 0).armMean 1) - id ((P 1).armMean 0) - (P 0).marginalEffect id 0 1 = 1 / 10 := by
  intro base P
  have hA : AdditiveArmModel id P base ![0, 1] 0 :=
    ⟨fun j t => by simp [P, pointPopulation_armMean], by simp⟩
  have hb : ∀ j, base j = 1 + ∑ i : Fin 1, (fun _ => (2 : ℝ)) i *
      (fun (_ : Fin 2) (_ : Fin 1) => (1 / 2 : ℝ)) j i + ![1 / 10, 0] j := fun j => by
    simp [base]
  rw [matching_bias_eq_of_matched hA hb rfl 0 1]
  norm_num

/-- **The weight of the matched bias with numbers**: `v_R = v_M = 1` and `ω = 1/2` give the
weight `1/3 ∈ [0, 1)`. -/
theorem omegaPooled_weight_example :
    (1 / 2 : ℝ) * 1 / (1 + 1 / 2 * 1) = 1 / 3 ∧
      0 ≤ (1 / 2 : ℝ) * 1 / (1 + 1 / 2 * 1) ∧ (1 / 2 : ℝ) * 1 / (1 + 1 / 2 * 1) < 1 :=
  ⟨by norm_num, omegaPooled_weight_mem one_pos one_pos (by norm_num)⟩

end NetworkMetaAnalysis

end CausalInference
