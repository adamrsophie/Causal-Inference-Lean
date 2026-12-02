/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.BayesStandardizationCoverageSelectionContinuous

/-!
# The limiting variance of the standardized target with a uniform covariate

For the randomized trial `unifInstTrial` (fair coin assignment, covariate uniform on `[0, 1]`,
interaction design `z(x, t) = (1, x, 1[t], 1[t] x)`, logistic outcome model at
`ξ₀ = (0, 0, log 2, 0)`) and the target `Ψ(ξ) = logit(∫ σ(z(x, true) ⬝ ξ) dν) -
logit(∫ σ(z(x, false) ⬝ ξ) dν)` with `ν` uniform, the limiting variance of the standardized
target in the coverage theorems is `Var[D Ψ(ξ₀); N(0, I(ξ₀)⁻¹)] = D Ψ(ξ₀) I(ξ₀)⁻¹ D Ψ(ξ₀)ᵀ`. Here
it is the number `17`:

* the gradient of the target is `d = (0, 0, 1, 1/2)`: the link derivative `1 / (m (1 - m))`
  cancels the weight `σ (1 - σ)` at the constant risks `m = 1/2, 2/3`, leaving the mean of
  `z(x, true) - z(x, false) = (0, 0, 1, x)` (`unifInst_logisticTargetDeriv_eq`);
* the information solves `I(ξ₀) v = d` with `v = (-8, 0, 17, 0)`: the weighted predictor
  `w (z ⬝ v)` is `-2` in arm `false` (`w = 1/4`, `z ⬝ v = -8`) and `2` in arm `true`
  (`w = 2/9`, `z ⬝ v = 9`) (`unifInst_logisticInfo_mulVec`);
* hence `dᵀ I(ξ₀)⁻¹ d = dᵀ v = 17` (`variance_unifInst_logisticTargetDeriv`).

With the number in place of the formula:

* `√n (Ψ(θ̂_n) - log 2) ⇒ N(0, 17)` for the measurable fit
  (`unifInst_tendstoInDistribution_logisticTarget`);
* the posteriors of the target satisfy the weak Bernstein and von Mises conclusion with limit
  `N(0, 17)` (`unifInst_isBernsteinVonMisesWeak_logisticTarget`);
* the rescaled endpoints of the credible interval converge to `± √17 c` with `Φ(c) = 1 - α/2`
  (`unifInst_tendstoInMeasure_credibleInterval_endpoints`), and the interval contains `log 2`
  with probability tending to `1 - α` (`unifInst_tendsto_coverage_logisticTarget_of_variance`).

## Main definitions

* `unifInstRegLaw`, `unifInstGrad`, `unifInstInfoSol`, `unifInstTargetFun`.

## Main results

* `integral_unifInstRegLaw`, `variance_designCLM_map_multivariateGaussian`,
  `unifInst_logisticInfo_mulVec`, `unifInst_logisticTargetDeriv_eq`.
* `variance_unifInst_logisticTargetDeriv`, `unifInst_map_logisticTargetDeriv`.
* `unifInst_tendstoInDistribution_logisticTarget`,
  `unifInst_isBernsteinVonMisesWeak_logisticTarget`,
  `unifInst_tendstoInMeasure_credibleInterval_endpoints`,
  `unifInst_tendsto_coverage_logisticTarget_of_variance`.
-/

@[expose] public section

open scoped unitInterval

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix PosteriorLimit IndirectComparison
  EffectMeasure BayesStandardization BiasAnalysis.Distributions

/-! ### Integrals over the uniform covariate -/

/-- The mean of the uniform law on `[0, 1]` is `1/2`. -/
theorem integral_unitInterval_coe : ∫ x : I, (x : ℝ) = 1 / 2 := by
  rw [unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
    (fun x : ℝ ↦ x), integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_id]
  norm_num

/-- The law of the regressor `(X, A)` of the trial. -/
noncomputable abbrev unifInstRegLaw : Measure ((Fin 1 → ℝ) × Bool) :=
  unifInstTrial.μ.map fun ω ↦ (unifInstTrial.X ω, unifInstTrial.A ω)

/-- **Integrals under the regressor law**: half the integral over the uniform covariate in arm
`true` plus half the integral in arm `false`. -/
theorem integral_unifInstRegLaw {F : (Fin 1 → ℝ) × Bool → ℝ} (hF : Measurable F)
    (hG : Integrable (fun w : Bool × I ↦ F (unifInstCov w.2, w.1)) (halfLaw.prod volume)) :
    ∫ c, F c ∂unifInstRegLaw =
      ((∫ x : I, F (unifInstCov x, true)) + ∫ x : I, F (unifInstCov x, false)) / 2 := by
  have hm : Measurable fun ω : (Bool × I) × I ↦ (unifInstTrial.X ω, unifInstTrial.A ω) :=
    unifInstTrial_isRandomizedTwoArm.measurable_X.prodMk
      unifInstTrial_isRandomizedTwoArm.measurable_A
  rw [integral_map hm.aemeasurable hF.aestronglyMeasurable]
  refine (integral_fun_fst (μ := halfLaw.prod (volume : Measure I)) (ν := (volume : Measure I))
    (fun w : Bool × I ↦ F (unifInstCov w.2, w.1))).trans ?_
  rw [probReal_univ, one_smul, integral_prod _ hG, integral_halfLaw]

/-! ### The variance of a linear functional under the limit law -/

/-- **The variance of a linear functional under `N(0, S)` on `κ → ℝ`**: `Var(v ⬝ Z) = vᵀ S v`
for `S` positive semidefinite. -/
theorem variance_designCLM_map_multivariateGaussian {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : Matrix κ κ ℝ} (hS : S.PosSemidef) (v : κ → ℝ) :
    Var[designCLM v; (multivariateGaussian 0 S).map
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ ↦ ℝ)] = v ⬝ᵥ S *ᵥ v := by
  rw [variance_map (designCLM v).continuous.aemeasurable
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ ↦ ℝ).continuous.aemeasurable]
  have e : (designCLM v ∘ ⇑(PiLp.continuousLinearEquiv 2 ℝ fun _ : κ ↦ ℝ)) =
      fun x ↦ inner ℝ (WithLp.toLp 2 v : EuclideanSpace ℝ κ) x := by
    funext x
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [e, ← covarianceBilin_self IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hS]

/-! ### The information and the gradient -/

/-- The gradient of the target at `ξ₀`: the coordinates `(0, 0, 1, 1/2)`, the mean of
`z(x, true) - z(x, false) = (0, 0, 1, x)` under the uniform covariate law. -/
noncomputable def unifInstGrad : Option (Fin 1) ⊕ Option (Fin 1) → ℝ
  | .inl _ => 0
  | .inr none => 1
  | .inr (some _) => 1 / 2

/-- The solution `v = I(ξ₀)⁻¹ d = (-8, 0, 17, 0)` of the information equation `I(ξ₀) v = d`
for the gradient `d` of the target. -/
noncomputable def unifInstInfoSol : Option (Fin 1) ⊕ Option (Fin 1) → ℝ
  | .inl none => -8
  | .inl (some _) => 0
  | .inr none => 17
  | .inr (some _) => 0

lemma measurable_unifInstDesign : Measurable unifInstDesign :=
  measurable_pi_iff.2 measurable_unifInst_design

/-- The design is bounded by `1` almost surely under the regressor law. -/
lemma ae_unifInstRegLaw_abs_design_le :
    ∀ᵐ c ∂unifInstRegLaw, ∀ k, |unifInstDesign c k| ≤ 1 := by
  have hXA : Measurable fun ω : (Bool × I) × I ↦ (unifInstTrial.X ω, unifInstTrial.A ω) :=
    unifInstTrial_isRandomizedTwoArm.measurable_X.prodMk
      unifInstTrial_isRandomizedTwoArm.measurable_A
  have hset : MeasurableSet {c : (Fin 1 → ℝ) × Bool | ∀ k, |unifInstDesign c k| ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_le (continuous_abs.measurable.comp (measurable_unifInst_design k))
        measurable_const
  exact (ae_map_iff hXA.aemeasurable hset).2 (ae_of_all _ fun ω k ↦ abs_unifInst_design_le ω k)

lemma abs_interactionDesign_unifInstCov_le (t : Bool) (x : I)
    (k : Option (Fin 1) ⊕ Option (Fin 1)) :
    |interactionDesign t (unifInstCov x) k| ≤ 1 :=
  abs_unifInst_design_le ((t, x), x) k

/-- The weighted design at `ξ₀` against `v = (-8, 0, 17, 0)`: in arm `true` the weight is
`2/9` and `z ⬝ v = 9`; in arm `false` the weight is `1/4` and `z ⬝ v = -8`. -/
lemma unifInst_weighted_design (t : Bool) (x : I) (j : Option (Fin 1) ⊕ Option (Fin 1)) :
    sigmoidWeight (unifInstDesign (unifInstCov x, t) ⬝ᵥ unifInstCoef) *
        unifInstDesign (unifInstCov x, t) j *
        (unifInstDesign (unifInstCov x, t) ⬝ᵥ unifInstInfoSol) =
      (if t then 2 else -2) * interactionDesign t (unifInstCov x) j := by
  simp only [unifInstDesign, sigmoidWeight]
  rw [unifInst_risk, interactionDesign_unifInstCov_dotProduct]
  cases t <;> simp [unifInstRisk, unifInstInfoSol] <;> ring

/-- **The information equation**: `I(ξ₀) v = d` with `v = (-8, 0, 17, 0)` and the gradient
`d = (0, 0, 1, 1/2)`. -/
theorem unifInst_logisticInfo_mulVec :
    logisticInfo unifInstRegLaw unifInstDesign unifInstCoef *ᵥ unifInstInfoSol =
      unifInstGrad := by
  have hi := integrable_logisticInfo_entry measurable_unifInstDesign
    ae_unifInstRegLaw_abs_design_le unifInstCoef
  funext j
  set F : (Fin 1 → ℝ) × Bool → ℝ := fun c ↦ sigmoidWeight (unifInstDesign c ⬝ᵥ unifInstCoef) *
    unifInstDesign c j * (unifInstDesign c ⬝ᵥ unifInstInfoSol) with hFdef
  have e : (logisticInfo unifInstRegLaw unifInstDesign unifInstCoef *ᵥ unifInstInfoSol) j =
      ∫ c, F c ∂unifInstRegLaw := by
    have hpt : ∀ c, F c = ∑ k, sigmoidWeight (unifInstDesign c ⬝ᵥ unifInstCoef) *
        unifInstDesign c j * unifInstDesign c k * unifInstInfoSol k := fun c ↦ by
      simp only [hFdef, dotProduct, Finset.mul_sum, mul_assoc]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun k _ ↦ (hi j k).mul_const _]
    simp only [mulVec, dotProduct, logisticInfo, Matrix.of_apply, integral_mul_const]
  have hF : Measurable F :=
    ((measurable_sigmoidWeight_dotProduct measurable_unifInstDesign _).mul
      (measurable_unifInst_design j)).mul
      (measurable_dotProduct_design measurable_unifInst_design _)
  have hG : Integrable (fun w : Bool × I ↦ F (unifInstCov w.2, w.1)) (halfLaw.prod volume) := by
    refine Integrable.of_bound (hF.comp ((measurable_unifInstCov.comp measurable_snd).prodMk
      measurable_fst)).aestronglyMeasurable 2 (ae_of_all _ fun ⟨t, x⟩ ↦ ?_)
    simp only [hFdef, unifInst_weighted_design, Real.norm_eq_abs, abs_mul]
    have := abs_interactionDesign_unifInstCov_le t x j
    cases t <;> norm_num <;> linarith
  rw [e, integral_unifInstRegLaw hF hG]
  simp only [hFdef, unifInst_weighted_design, ite_true, Bool.false_eq_true, ite_false,
    integral_const_mul]
  rcases j with (_ | j) | (_ | j) <;>
    simp [interactionDesign, unifInstCov, unifInstGrad, integral_unitInterval_coe]

/-! ### The derivative of the target -/

lemma integrable_unitInterval_coe : Integrable (fun x : I ↦ (x : ℝ)) :=
  Integrable.of_bound measurable_subtype_coe.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg x.2.1]; exact x.2.2)

/-- The mean of an affine function of the uniform covariate: `∫ (a + x b) dx = a + b/2`. -/
lemma integral_unitInterval_affine (a b : ℝ) : ∫ x : I, (a + (x : ℝ) * b) = a + b / 2 := by
  rw [integral_add (integrable_const a) (integrable_unitInterval_coe.mul_const b),
    integral_const, integral_mul_const, integral_unitInterval_coe, probReal_univ, one_smul]
  ring

/-- The mean of the linear predictor `z(x, t) ⬝ u` under the uniform covariate law. -/
theorem integral_unifInst_design_dotProduct (t : Bool) (u : Option (Fin 1) ⊕ Option (Fin 1) → ℝ) :
    ∫ x, interactionDesign t x ⬝ᵥ u ∂unifInstCovLaw = u (.inl none) + u (.inl (some 0)) / 2 +
      (if t then u (.inr none) + u (.inr (some 0)) / 2 else 0) := by
  have hm : Measurable fun x : Fin 1 → ℝ ↦ interactionDesign t x ⬝ᵥ u :=
    (measurable_dotProduct_design measurable_unifInst_design u).comp
      (measurable_id.prodMk measurable_const)
  rw [unifInstCovLaw, integral_map measurable_unifInstCov.aemeasurable hm.aestronglyMeasurable]
  simp_rw [interactionDesign_unifInstCov_dotProduct]
  cases t
  · simp only [Bool.false_eq_true, ite_false, add_zero]
    exact integral_unitInterval_affine _ _
  · simp only [ite_true]
    have e : ∀ x : I, u (.inl none) + (x : ℝ) * u (.inl (some 0)) +
        (u (.inr none) + (x : ℝ) * u (.inr (some 0))) =
        (u (.inl none) + u (.inr none)) + (x : ℝ) * (u (.inl (some 0)) + u (.inr (some 0))) :=
      fun x ↦ by ring
    simp_rw [e]
    rw [integral_unitInterval_affine]
    ring

/-- The standardized means at `ξ₀` are the risks `1/2` and `2/3`. -/
lemma unifInst_logisticMean (t : Bool) :
    logisticMean unifInstTarget.covLaw unifInstDesign t unifInstCoef = unifInstRisk t := by
  simp [logisticMean, unifInstDesign, unifInst_risk]

lemma integrable_unifInst_logisticMeanDerivIntegrand (t : Bool) :
    Integrable (logisticMeanDerivIntegrand unifInstDesign t unifInstCoef) unifInstTarget.covLaw :=
  Integrable.mono' (integrable_sum_abs_design (integrable_unifInst_design t))
    (aestronglyMeasurable_logisticMeanDerivIntegrand measurable_unifInst_design _)
    (ae_of_all _ fun x ↦ norm_logisticMeanDerivIntegrand_le _ x)

/-- The link derivative cancels the weight: `g'(m_t) D m_t(u) = ∫ z(x, t) ⬝ u dν`. -/
lemma unifInstLinkDeriv_mul_logisticMeanDeriv (t : Bool) (u : Option (Fin 1) ⊕ Option (Fin 1) → ℝ) :
    unifInstLinkDeriv t * logisticMeanDeriv unifInstTarget.covLaw unifInstDesign t unifInstCoef u =
      ∫ x, interactionDesign t x ⬝ᵥ u ∂unifInstCovLaw := by
  rw [logisticMeanDeriv,
    ContinuousLinearMap.integral_apply (integrable_unifInst_logisticMeanDerivIntegrand t)]
  simp only [logisticMeanDerivIntegrand, smul_apply, designCLM_apply,
    smul_eq_mul, unifInstDesign, unifInst_risk]
  rw [integral_const_mul, unifInstLinkDeriv, unifInst_logisticMean, unifInstTarget_covLaw]
  have : unifInstRisk t * (1 - unifInstRisk t) ≠ 0 := by cases t <;> norm_num [unifInstRisk]
  rw [one_div, ← mul_assoc, inv_mul_cancel₀ this, one_mul]

/-- **The derivative of the target** at `ξ₀` is `u ↦ u₃ + u₄ / 2`, the linear form of the
gradient `d = (0, 0, 1, 1/2)`. -/
theorem unifInst_logisticTargetDeriv_eq :
    logisticTargetDeriv unifInstTarget.covLaw unifInstDesign false true
      (unifInstLinkDeriv false) (unifInstLinkDeriv true) unifInstCoef = designCLM unifInstGrad := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  simp only [logisticTargetDeriv, sub_apply, smul_apply,
    smul_eq_mul, unifInstLinkDeriv_mul_logisticMeanDeriv, integral_unifInst_design_dotProduct,
    designCLM_apply]
  simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_option, unifInstGrad]
  ring

/-! ### The limiting variance -/

/-- **The limiting variance of the standardized target is `17`.** For the uniform covariate
trial at `ξ₀ = (0, 0, log 2, 0)` with the logit link and the uniform target covariate law, the
variance `D Ψ(ξ₀) I(ξ₀)⁻¹ D Ψ(ξ₀)ᵀ` of the derivative of the target under the limit law
`N(0, I(ξ₀)⁻¹)` equals `17`: the gradient is `d = (0, 0, 1, 1/2)`, `I(ξ₀) v = d` for
`v = (-8, 0, 17, 0)`, and `dᵀ v = 17`. -/
theorem variance_unifInst_logisticTargetDeriv :
    Var[logisticTargetDeriv unifInstTarget.covLaw unifInstDesign false true
      (unifInstLinkDeriv false) (unifInstLinkDeriv true) unifInstCoef;
      logisticLimit unifInstRegLaw unifInstDesign unifInstCoef] = 17 := by
  have hI := unifInst_logisticOutcomeModel.posDef_logisticInfo unifInstTrial_isRandomizedTwoArm
    (B := 1) (ae_of_all _ fun ω j ↦ abs_unifInst_design_le ω j)
  rw [unifInst_logisticTargetDeriv_eq, logisticLimit,
    variance_designCLM_map_multivariateGaussian hI.inv.posSemidef]
  conv_lhs => rw [← unifInst_logisticInfo_mulVec]
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hI.det_pos.ne'), one_mulVec,
    unifInst_logisticInfo_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_option, unifInstGrad, unifInstInfoSol]

/-- **The limit law of the derivative of the target is `N(0, 17)`.** -/
theorem unifInst_map_logisticTargetDeriv :
    (logisticLimit unifInstRegLaw unifInstDesign unifInstCoef).map
      (logisticTargetDeriv unifInstTarget.covLaw unifInstDesign false true
        (unifInstLinkDeriv false) (unifInstLinkDeriv true) unifInstCoef) = gaussianReal 0 17 := by
  set D := logisticTargetDeriv unifInstTarget.covLaw unifInstDesign false true
    (unifInstLinkDeriv false) (unifInstLinkDeriv true) unifInstCoef
  have h0 : ∫ u, D u ∂logisticLimit unifInstRegLaw unifInstDesign unifInstCoef = 0 := by
    have := D.integral_comp_comm
      (IsGaussian.integrable_fun_id (μ := logisticLimit unifInstRegLaw unifInstDesign unifInstCoef))
    simpa [integral_id_logisticLimit] using this
  rw [IsGaussian.map_eq_gaussianReal D, h0, variance_unifInst_logisticTargetDeriv]
  simp

/-! ### The limit law and the coverage with the variance `17` -/

/-- The target `Ψ` of the trial: the marginal log odds ratio of arm `true` against arm `false`
under the uniform covariate law, as a function of the coefficient. -/
noncomputable abbrev unifInstTargetFun : (Option (Fin 1) ⊕ Option (Fin 1) → ℝ) → ℝ :=
  logisticTarget logit unifInstTarget.covLaw unifInstDesign false true

lemma hasStrictFDerivAt_unifInstTargetFun :
    HasStrictFDerivAt unifInstTargetFun (logisticTargetDeriv unifInstTarget.covLaw unifInstDesign
      false true (unifInstLinkDeriv false) (unifInstLinkDeriv true) unifInstCoef) unifInstCoef :=
  hasStrictFDerivAt_logisticTarget measurable_unifInst_design (integrable_unifInst_design false)
    (integrable_unifInst_design true) (hasStrictDerivAt_unifInst_logit false)
    (hasStrictDerivAt_unifInst_logit true)

/-- **The limit law of the plug in target with the variance computed**:
`√n (Ψ(θ̂_n) - log 2) ⇒ N(0, 17)` for the measurable fit `θ̂_n` over the closed ball of
radius `1`. -/
theorem unifInst_tendstoInDistribution_logisticTarget :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (unifInstTargetFun
        (measurableLogisticFit unifInstDesign unifInstBall unifInstSample n ω) - Real.log 2))
      atTop id (fun _ ↦ unifInstSampleLaw) (gaussianReal 0 17) := by
  have hT := unifInst_tendstoInDistribution_measurableLogisticFit
  have hΨm : Measurable unifInstTargetFun :=
    measurable_logisticTarget measurable_unifInst_design measurable_logit
  have hgm : ∀ n : ℕ, AEMeasurable (fun ω ↦ √(n : ℝ) • (unifInstTargetFun
      (measurableLogisticFit unifInstDesign unifInstBall unifInstSample n ω) -
        unifInstTargetFun unifInstCoef)) unifInstSampleLaw := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, Real.sqrt_zero, zero_smul]
      exact aemeasurable_const
    · have hsq : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
      have hθ : AEMeasurable (measurableLogisticFit unifInstDesign unifInstBall unifInstSample n)
          unifInstSampleLaw := by
        have h1 := ((hT.forall_aemeasurable n).const_smul (√(n : ℝ))⁻¹).add_const unifInstCoef
        refine h1.congr (ae_of_all _ fun ω ↦ ?_)
        simp [smul_smul, inv_mul_cancel₀ hsq]
      exact ((hΨm.comp_aemeasurable hθ).sub_const _).const_smul (√(n : ℝ))
  have hTf := hT.delta_method hasStrictFDerivAt_unifInstTargetFun.hasFDerivAt hgm
  have e : unifInstTargetFun unifInstCoef = Real.log 2 := unifInst_logisticTarget _
  rw [e] at hTf
  refine ⟨fun n ↦ by simpa only [smul_eq_mul] using hTf.forall_aemeasurable n, aemeasurable_id,
    ?_⟩
  have hl := hTf.tendsto
  simp only [smul_eq_mul, id_eq] at hl
  have key : Measure.map id (gaussianReal 0 17) = Measure.map (fun ω ↦
      logisticTargetDeriv unifInstTarget.covLaw unifInstDesign false true
        (unifInstLinkDeriv false) (unifInstLinkDeriv true) unifInstCoef ω)
      (logisticLimit unifInstRegLaw unifInstDesign unifInstCoef) := by
    rw [Measure.map_id, ← unifInst_map_logisticTargetDeriv]
  simp only [key]
  exact hl

/-- **The posterior of the target with the variance computed.** For the standard normal prior
density, the posteriors `Ψ_# Π_n` of the target satisfy the weak Bernstein and von Mises
conclusion with centering `Ψ(θ̂_n)` and limit `N(0, 17)`. -/
theorem unifInst_isBernsteinVonMisesWeak_logisticTarget :
    IsBernsteinVonMisesWeak unifInstSampleLaw
      (fun n ω ↦ (logisticPosterior stdNormalPriorDensity unifInstDesign
        fun i : Fin n ↦ unifInstSample i ω).map unifInstTargetFun)
      (fun n ω ↦ unifInstTargetFun
        (measurableLogisticFit unifInstDesign unifInstBall unifInstSample n ω))
      (gaussianReal 0 17) := by
  have h := (isBernsteinVonMises_logisticOutcomeModel_measurableLogisticFit
    unifInstTrial_isRandomizedTwoArm unifInst_logisticOutcomeModel (B := 1)
    (ae_of_all _ fun ω j ↦ abs_unifInst_design_le ω j) (isCompact_closedBall _ _)
    unifInstBall_mem_nhds isIIDSample_unifInstSample (map_unifInstSample 0)
    continuous_stdNormalPriorDensity.measurable (fun ξ ↦ (stdNormalPriorDensity_pos ξ).le)
    integrable_stdNormalPriorDensity continuous_stdNormalPriorDensity.continuousAt
    (stdNormalPriorDensity_pos _)).isBernsteinVonMisesWeak
  have hcons := tendstoInMeasure_of_tendstoInDistribution_sqrt_smul
    unifInst_tendstoInDistribution_measurableLogisticFit
  rw [← unifInst_map_logisticTargetDeriv]
  exact isBernsteinVonMisesWeak_logisticTarget h hcons measurable_unifInst_design
    (integrable_unifInst_design false) (integrable_unifInst_design true) measurable_logit
    (hasStrictDerivAt_unifInst_logit false) (hasStrictDerivAt_unifInst_logit true)

lemma gaussianReal_seventeen : gaussianReal 0 (17 : ℝ).toNNReal = gaussianReal 0 17 := by
  congr 1
  simp

/-- **The endpoints of the credible interval with the variance computed.** For `α ∈ (0, 1)`
and `Φ(c) = 1 - α/2`, `√n (q_n(1 - α/2) - Ψ(θ̂_n)) → √17 c` and
`√n (q_n(α/2) - Ψ(θ̂_n)) → -√17 c` in probability, for the quantiles `q_n` of the posterior of
the target. -/
theorem unifInst_tendstoInMeasure_credibleInterval_endpoints {α c : ℝ}
    (hc : cdf (gaussianReal 0 1) c = 1 - α / 2) :
    TendstoInMeasure unifInstSampleLaw (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (quantile ((logisticPosterior stdNormalPriorDensity unifInstDesign
          fun i : Fin n ↦ unifInstSample i ω).map unifInstTargetFun) (1 - α / 2) -
          unifInstTargetFun
            (measurableLogisticFit unifInstDesign unifInstBall unifInstSample n ω)))
        atTop (fun _ ↦ √17 * c) ∧
      TendstoInMeasure unifInstSampleLaw (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (quantile ((logisticPosterior stdNormalPriorDensity unifInstDesign
          fun i : Fin n ↦ unifInstSample i ω).map unifInstTargetFun) (α / 2) -
          unifInstTargetFun
            (measurableLogisticFit unifInstDesign unifInstBall unifInstSample n ω)))
        atTop (fun _ ↦ -(√17 * c)) := by
  have h := unifInst_isBernsteinVonMisesWeak_logisticTarget
  simp only [← gaussianReal_seventeen] at h
  exact h.tendstoInMeasure_credibleInterval_endpoints (by norm_num) hc

/-- **Coverage with the variance computed.** For `α ∈ (0, 1)`, the equal tailed credible
interval of level `1 - α` for the target under the logistic posterior contains `log 2` with
probability tending to `1 - α`; the proof uses the posterior limit `N(0, 17)` and the sampling
limit `N(0, 17)` of the plug in target. -/
theorem unifInst_tendsto_coverage_logisticTarget_of_variance {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ unifInstSampleLaw.real {ω | Real.log 2 ∈
      credibleInterval ((logisticPosterior stdNormalPriorDensity unifInstDesign
        fun i : Fin n ↦ unifInstSample i ω).map unifInstTargetFun) α}) atTop
      (𝓝 (1 - α)) := by
  have h := unifInst_isBernsteinVonMisesWeak_logisticTarget
  have hT := unifInst_tendstoInDistribution_logisticTarget
  simp only [← gaussianReal_seventeen] at h hT
  exact h.tendsto_credibleInterval_coverage (by norm_num) HasLaw.id hT hα
    (cdf_gaussianReal_quantile_one_sub_half hα)

end PopulationAdjustment

end CausalInference
