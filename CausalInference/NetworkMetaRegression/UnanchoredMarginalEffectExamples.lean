/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.UnanchoredMarginalEffect
public import CausalInference.Measures.LinkScaleExamples

/-!
# Instances of consistency on the link scale

Two concrete models with one standard normal covariate (`stdNormalCovLaw`) as the aggregate law
`F_B` and the target law `Q`, the exact estimators, and every hypothesis discharged.

* **The logit scale** (`tendstoInMeasure_unanchored_linkScale_logit_instance`): the inverse link
  `σ` is `1`-Lipschitz (`lipschitzWith_one_sigmoid`), its left inverse is `logit`; with study
  intercepts `μ_{j_A} = 0`, `μ_{j_B} = 1` and all other parameters `0`, the marginal log odds
  ratio on the link scale converges to `logit(σ(1)) - logit(σ(0)) = 1`.
* **The log scale** (`tendstoInMeasure_unanchored_linkScale_exp_instance`): `g⁻¹ = exp`, the
  covariate has every exponential moment (`integrable_exp_dotProduct_stdNormalCovLaw`); with study
  intercepts `μ_{j_A} = 0`, `μ_{j_B} = log 2`, prognostic effect `β₁ = 1` and no treatment
  parameters, the aggregate mean of `b` is `2 exp(1/2)` and the marginal log ratio converges to
  `log(2 exp(1/2)) - log(exp(1/2)) = log 2`.

## Main results

* `lipschitzWith_one_sigmoid`, `integrable_exp_dotProduct_stdNormalCovLaw`,
  `integral_exp_const_add_stdNormalCovLaw`.
* `tendstoInMeasure_unanchored_linkScale_logit_instance`,
  `tendstoInMeasure_unanchored_linkScale_exp_instance`.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaRegression

open MeasureTheory ProbabilityTheory Filter Topology EffectMeasure

/-! ### The logit scale -/

/-- The logistic function is `1`-Lipschitz: its derivative `σ (1 - σ)` lies in `(0, 1]`. -/
theorem lipschitzWith_one_sigmoid : LipschitzWith 1 Real.sigmoid := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun t => (Real.hasDerivAt_sigmoid t).differentiableAt)
    fun t => ?_
  rw [(Real.hasDerivAt_sigmoid t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    NNReal.coe_one]
  have h0 := Real.sigmoid_pos t
  have h1 := Real.sigmoid_lt_one t
  rw [abs_of_pos (mul_pos h0 (by linarith))]
  nlinarith

/-- **Consistency on the logit scale, an instance.** The inverse link `σ` with the link `logit`,
`F_B = Q = N(0, 1)` for one covariate, the model with study intercepts `μ_{j_A} = 0`,
`μ_{j_B} = 1` and all other parameters `0`, and the exact estimators. The marginal log odds ratio
of the standardized comparison converges to `1`. -/
theorem tendstoInMeasure_unanchored_linkScale_logit_instance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) :
    let M : MultilevelModel Bool Bool 1 := ⟨fun j => if j then 0 else 1, 0, 0, 0⟩
    TendstoInMeasure P
      (fun (_ : ℕ) (_ : Ω) => logit (shiftMean stdNormalCovLaw Real.sigmoid
          (fun x => x ⬝ᵥ M.cellSlope true)
          (calibratedShift stdNormalCovLaw Real.sigmoid (M.cellSlope true)
            (M.armMean Real.sigmoid (M.μ false) stdNormalCovLaw false))) -
        logit (shiftMean stdNormalCovLaw Real.sigmoid (fun x => x ⬝ᵥ M.cellSlope true)
          (M.cellIntercept true true))) atTop
      (fun _ => 1) := by
  intro M
  have hsurf : ∀ (α : ℝ) (k : Bool) (x : Fin 1 → ℝ),
      M.surface Real.sigmoid α k x = Real.sigmoid α := by
    intro α k x
    simp [M, MultilevelModel.surface, MultilevelModel.eta,
      NetworkMetaAnalysis.metaRegressionPredictor]
  have h := tendstoInMeasure_unanchored_linkScale_of_lipschitzWith (P := P) (g := logit)
    (M := M) (jA := true) (jB := false) (a := true) (b := false) Real.sigmoid_strictMono
    lipschitzWith_one_sigmoid logit_sigmoid integrable_stdNormalCovLaw integrable_stdNormalCovLaw
    (by rw [MultilevelModel.sharedEffectModifiers_iff]; intro _ _ _ _; rfl)
    (tendstoInMeasure_const _) (tendstoInMeasure_const _) (tendstoInMeasure_const _)
  have hv : linkMarginal logit stdNormalCovLaw (M.surface Real.sigmoid (M.μ true) true)
      (M.surface Real.sigmoid (M.μ false) false) = 1 := by
    rw [linkMarginal]
    simp only [hsurf, integral_const, probReal_univ, one_smul, logit_sigmoid]
    simp [M]
  rw [hv] at h
  exact h

/-! ### The log scale -/

/-- The standard normal covariate has every exponential moment: `∫ exp(xᵀβ) dN(0, 1) < ∞`. -/
theorem integrable_exp_dotProduct_stdNormalCovLaw (β : Fin 1 → ℝ) :
    Integrable (fun x => Real.exp (x ⬝ᵥ β)) stdNormalCovLaw := by
  unfold stdNormalCovLaw
  rw [integrable_map_measure (by fun_prop) measurable_const_vec.aemeasurable]
  have e : ((fun x : Fin 1 → ℝ => Real.exp (x ⬝ᵥ β)) ∘ fun t : ℝ => fun _ : Fin 1 => t) =
      fun t => Real.exp (β 0 * t) := by
    funext t
    simp [dotProduct, mul_comm]
  rw [e]
  exact integrable_exp_mul_gaussianReal _

/-- `∫ exp(c + x) dN(0, 1)(x) = exp(c) exp(1/2)`. -/
theorem integral_exp_const_add_stdNormalCovLaw (c : ℝ) :
    ∫ x : Fin 1 → ℝ, Real.exp (c + x 0) ∂stdNormalCovLaw = Real.exp c * Real.exp (1 / 2) := by
  rw [integral_stdNormalCovLaw (by fun_prop)]
  have e : (fun t : ℝ => Real.exp (c + t)) = fun t => Real.exp c * Real.exp (1 * id t) := by
    funext t
    simp [Real.exp_add]
  simp only [e]
  rw [integral_const_mul]
  change Real.exp c * mgf id (gaussianReal 0 1) 1 = _
  rw [mgf_id_gaussianReal]
  norm_num

/-- **Consistency on the log scale, an instance.** The log link (`g⁻¹ = exp`, `g = log`),
`F_B = Q = N(0, 1)` for one covariate, the model with study intercepts `μ_{j_A} = 0`,
`μ_{j_B} = log 2`, prognostic effect `β₁ = 1` and no treatment parameters, and the exact
estimators. The aggregate mean of `b` is `2 exp(1/2)`, and the marginal log ratio of the
standardized comparison converges to `log 2`. -/
theorem tendstoInMeasure_unanchored_linkScale_exp_instance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) :
    let M : MultilevelModel Bool Bool 1 :=
      ⟨fun j => if j then 0 else Real.log 2, fun _ => 1, 0, 0⟩
    M.armMean Real.exp (M.μ false) stdNormalCovLaw false = 2 * Real.exp (1 / 2) ∧
      TendstoInMeasure P
        (fun (_ : ℕ) (_ : Ω) => Real.log (shiftMean stdNormalCovLaw Real.exp
            (fun x => x ⬝ᵥ M.cellSlope true)
            (calibratedShift stdNormalCovLaw Real.exp (M.cellSlope true)
              (M.armMean Real.exp (M.μ false) stdNormalCovLaw false))) -
          Real.log (shiftMean stdNormalCovLaw Real.exp (fun x => x ⬝ᵥ M.cellSlope true)
            (M.cellIntercept true true))) atTop
        (fun _ => Real.log 2) := by
  intro M
  have hsurf : ∀ (α : ℝ) (k : Bool) (x : Fin 1 → ℝ),
      M.surface Real.exp α k x = Real.exp (α + x 0) := by
    intro α k x
    simp [M, MultilevelModel.surface, MultilevelModel.eta,
      NetworkMetaAnalysis.metaRegressionPredictor, dotProduct]
  have hmean : M.armMean Real.exp (M.μ false) stdNormalCovLaw false = 2 * Real.exp (1 / 2) := by
    rw [MultilevelModel.armMean]
    simp only [hsurf, integral_exp_const_add_stdNormalCovLaw]
    simp [M, Real.exp_log]
  have h := tendstoInMeasure_unanchored_linkScale_exp (P := P) (M := M) (jA := true)
    (jB := false) (a := true) (b := false) integrable_exp_dotProduct_stdNormalCovLaw
    integrable_exp_dotProduct_stdNormalCovLaw
    (by rw [MultilevelModel.sharedEffectModifiers_iff]; intro _ _ _ _; rfl)
    (tendstoInMeasure_const _) (tendstoInMeasure_const _) (tendstoInMeasure_const _)
  have hv : linkMarginal Real.log stdNormalCovLaw (M.surface Real.exp (M.μ true) true)
      (M.surface Real.exp (M.μ false) false) = Real.log 2 := by
    rw [linkMarginal]
    simp only [hsurf, integral_exp_const_add_stdNormalCovLaw]
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne']
    simp [M, Real.exp_log]
  rw [hv] at h
  exact ⟨hmean, h⟩

end NetworkMetaRegression

end CausalInference
