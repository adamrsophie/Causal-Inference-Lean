/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.CalibrationLogLink
public import CausalInference.NetworkMetaRegression.LogitCounterexample

/-!
# Covariate correlations and pooled populations

**Correlations matter for marginal effects.** The conditional effect on the linear predictor
scale in a target population depends on the covariate law only through its mean
(`MultilevelModel.linkConditional_surface`), so it does not depend on the correlations between
covariates. The marginal effect on a nonlinear scale does, even when every interaction is a
single treatment by covariate term (no products of covariates in the predictor).

The model `corrModel` has two binary covariates, a reference arm `0` with constant rate `1` and
an arm `1` whose log rate is `x₁ + x₂` (two effect modifiers, no prognostic effects). The laws
`comonotoneLaw` (atoms `(0, 0)` and `(1, 1)`) and `countermonotoneLaw` (atoms `(0, 1)` and
`(1, 0)`), each with masses `1/2`, have the same coordinate laws
(`map_eval_comonotoneLaw_eq`) and the same covariate mean, but `E[X₁ X₂]` is `1/2` against `0`.
The conditional log rate ratio is `1` under both; the marginal log rate ratio is
`log ((1 + e²) / 2)` under the first and `1` under the second (`corrModel_counterexample`). With
no interactions at all the absolute rate of an arm with prognostic slopes `(1, 1)` is
`(1 + e²) / 2` against `e` (`corrPrognostic_armMean_ne`): a prediction of an absolute outcome
also depends on the correlation.

**Pooling populations.** The conditional effect of a mixture of two covariate laws is the same
mixture of the conditional effects (`linkConditional_mixture`). The marginal effect is not: on
the logit link the half mixture `binaryLaw (1/2)` of the point masses at `x = 0` and `x = 1` has
marginal log odds ratio `log (39/22)` in the model `logitTriangle`, while each point mass has
marginal log odds ratio `log 2`, so the mixture of the marginal effects is `log 2`
(`logitTriangle_pooled_ne`). Adjusting into each population and then averaging the effects
targets the mixture of the effects, which is the effect in the pooled population only for the
conditional estimand.

## Main definitions

* `corrModel`, `corrPrognostic`, `comonotoneLaw`, `countermonotoneLaw`, `mixtureLaw`.

## Main results

* `map_eval_comonotoneLaw_eq`, `covMean_comonotoneLaw`, `covMean_countermonotoneLaw`,
  `integral_mul_comonotoneLaw`, `integral_mul_countermonotoneLaw`.
* `corrModel_linkConditional`, `corrModel_linkMarginal_comonotone`,
  `corrModel_linkMarginal_countermonotone`, `corrModel_counterexample`.
* `corrPrognostic_armMean_ne`.
* `linkConditional_mixture`, `logitTriangle_pooled_ne`.

## References

* D. M. Phillippo, A. E. Ades, S. Dias, S. Palmer, K. R. Abrams and N. J. Welton, *Methods for
  population-adjusted indirect comparisons in health technology appraisal*, Medical Decision
  Making 38 (2018).
* D. M. Phillippo, S. Dias, A. E. Ades, M. Belger, A. Brnabic, A. Schacht, D. Saure, Z. Kadziola
  and N. J. Welton, *Multilevel network meta-regression for population-adjusted treatment
  comparisons*, Journal of the Royal Statistical Society Series A 183 (2020).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaRegression

open MeasureTheory ProbabilityTheory EffectMeasure IndirectComparison NetworkMetaAnalysis
  MultilevelModel

/-! ### Two laws with the same coordinate laws -/

/-- Two binary covariates equal to each other, each `0` or `1` with probability `1/2`. -/
noncomputable def comonotoneLaw : Measure (Fin 2 → ℝ) := twoAtomLaw ![0, 0] ![1, 1] (1 / 2)

/-- Two binary covariates with sum one, each `0` or `1` with probability `1/2`. -/
noncomputable def countermonotoneLaw : Measure (Fin 2 → ℝ) := twoAtomLaw ![0, 1] ![1, 0] (1 / 2)

instance : IsProbabilityMeasure comonotoneLaw :=
  isProbabilityMeasure_twoAtomLaw (by norm_num) (by norm_num)

instance : IsProbabilityMeasure countermonotoneLaw :=
  isProbabilityMeasure_twoAtomLaw (by norm_num) (by norm_num)

theorem integral_comonotoneLaw (g : (Fin 2 → ℝ) → ℝ) :
    ∫ x, g x ∂comonotoneLaw = g ![0, 0] / 2 + g ![1, 1] / 2 := by
  rw [comonotoneLaw, integral_twoAtomLaw (by norm_num) (by norm_num)]
  ring

theorem integral_countermonotoneLaw (g : (Fin 2 → ℝ) → ℝ) :
    ∫ x, g x ∂countermonotoneLaw = g ![0, 1] / 2 + g ![1, 0] / 2 := by
  rw [countermonotoneLaw, integral_twoAtomLaw (by norm_num) (by norm_num)]
  ring

/-- The coordinate law of a two atom law. -/
theorem map_eval_twoAtomLaw {p : ℕ} (x₁ x₂ : Fin p → ℝ) (t : ℝ) (i : Fin p) :
    (twoAtomLaw x₁ x₂ t).map (fun x => x i) =
      ENNReal.ofReal (1 - t) • Measure.dirac (x₁ i) + ENNReal.ofReal t • Measure.dirac (x₂ i) := by
  have hm : Measurable fun x : Fin p → ℝ => x i := measurable_pi_apply i
  rw [twoAtomLaw, Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' hm, Measure.map_dirac' hm]
  all_goals exact hm.aemeasurable

/-- **The two laws have the same coordinate laws**: each coordinate is `0` or `1` with
probability `1/2` under both. -/
theorem map_eval_comonotoneLaw_eq (i : Fin 2) :
    comonotoneLaw.map (fun x => x i) = countermonotoneLaw.map (fun x => x i) := by
  rw [comonotoneLaw, countermonotoneLaw, map_eval_twoAtomLaw, map_eval_twoAtomLaw]
  fin_cases i
  · simp
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
    exact add_comm _ _

theorem covMean_comonotoneLaw : covMean comonotoneLaw = fun _ => 1 / 2 := by
  funext i
  simp only [covMean]
  rw [integral_comonotoneLaw]
  fin_cases i <;> simp

theorem covMean_countermonotoneLaw : covMean countermonotoneLaw = fun _ => 1 / 2 := by
  funext i
  simp only [covMean]
  rw [integral_countermonotoneLaw]
  fin_cases i <;> simp

/-- Under `comonotoneLaw`, `E[X₁ X₂] = 1/2`. -/
theorem integral_mul_comonotoneLaw : ∫ x, x 0 * x 1 ∂comonotoneLaw = 1 / 2 := by
  rw [integral_comonotoneLaw]
  simp

/-- Under `countermonotoneLaw`, `E[X₁ X₂] = 0`. -/
theorem integral_mul_countermonotoneLaw : ∫ x, x 0 * x 1 ∂countermonotoneLaw = 0 := by
  rw [integral_countermonotoneLaw]
  simp

/-! ### The anchored marginal effect -/

/-- The model with two covariates, reference arm `0` with predictor `0` and arm `1` with
predictor `x₁ + x₂`: no prognostic effects, two effect modifiers, no covariate products. -/
def corrModel : MultilevelModel Unit (Fin 2) 2 where
  μ := fun _ => 0
  β₁ := 0
  γ := 0
  β₂ := ![0, fun _ => 1]

theorem corrModel_surface_exp (k : Fin 2) (x : Fin 2 → ℝ) :
    corrModel.surface Real.exp 0 k x = Real.exp (k.val * (x 0 + x 1)) := by
  simp only [surface, eta_eq_affine]
  fin_cases k <;> simp [corrModel, dotProduct, Fin.sum_univ_two]

/-- The conditional log rate ratio of `1` against `0` is `1` under both laws. -/
theorem corrModel_linkConditional :
    linkConditional Real.log comonotoneLaw (corrModel.surface Real.exp 0 0)
        (corrModel.surface Real.exp 0 1) = 1 ∧
      linkConditional Real.log countermonotoneLaw (corrModel.surface Real.exp 0 0)
        (corrModel.surface Real.exp 0 1) = 1 := by
  constructor
  · rw [linkConditional_surface Real.log_exp corrModel 0 (F := comonotoneLaw)
      (fun _ => integrable_twoAtomLaw _), covMean_comonotoneLaw]
    simp [corrModel, dotProduct]
  · rw [linkConditional_surface Real.log_exp corrModel 0 (F := countermonotoneLaw)
      (fun _ => integrable_twoAtomLaw _), covMean_countermonotoneLaw]
    simp [corrModel, dotProduct]

/-- Under `comonotoneLaw` the marginal log rate ratio is `log ((1 + e²) / 2)`. -/
theorem corrModel_linkMarginal_comonotone :
    linkMarginal Real.log comonotoneLaw (corrModel.surface Real.exp 0 0)
        (corrModel.surface Real.exp 0 1) = Real.log ((1 + Real.exp 2) / 2) := by
  simp only [linkMarginal, corrModel_surface_exp, integral_comonotoneLaw]
  norm_num
  ring_nf

/-- Under `countermonotoneLaw` the marginal log rate ratio is `1`. -/
theorem corrModel_linkMarginal_countermonotone :
    linkMarginal Real.log countermonotoneLaw (corrModel.surface Real.exp 0 0)
        (corrModel.surface Real.exp 0 1) = 1 := by
  simp only [linkMarginal, corrModel_surface_exp, integral_countermonotoneLaw]
  norm_num

/-- `log ((1 + e²) / 2) > 1`, since `(1 + e²) / 2 - e = (e - 1)² / 2 > 0`. -/
theorem one_lt_log_one_add_exp_two_div_two : 1 < Real.log ((1 + Real.exp 2) / 2) := by
  have he : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h1 : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  rw [Real.lt_log_iff_exp_lt (by positivity), he]
  nlinarith

/-- **The anchored marginal effect depends on the covariate correlation.** The two laws have the
same coordinate laws, the conditional log rate ratio is `1` under both, and the marginal log
rate ratio is `log ((1 + e²) / 2) > 1` under one law and `1` under the other. The predictor has
no covariate products. -/
theorem corrModel_counterexample :
    (∀ i, comonotoneLaw.map (fun x => x i) = countermonotoneLaw.map (fun x => x i)) ∧
      linkConditional Real.log comonotoneLaw (corrModel.surface Real.exp 0 0)
          (corrModel.surface Real.exp 0 1) =
        linkConditional Real.log countermonotoneLaw (corrModel.surface Real.exp 0 0)
          (corrModel.surface Real.exp 0 1) ∧
      linkMarginal Real.log comonotoneLaw (corrModel.surface Real.exp 0 0)
          (corrModel.surface Real.exp 0 1) ≠
        linkMarginal Real.log countermonotoneLaw (corrModel.surface Real.exp 0 0)
          (corrModel.surface Real.exp 0 1) := by
  refine ⟨map_eval_comonotoneLaw_eq, ?_, ?_⟩
  · rw [corrModel_linkConditional.1, corrModel_linkConditional.2]
  · rw [corrModel_linkMarginal_comonotone, corrModel_linkMarginal_countermonotone]
    exact one_lt_log_one_add_exp_two_div_two.ne'

/-- The moment generating function form of the marginal effect, under `comonotoneLaw`. -/
theorem corrModel_linkMarginal_eq_mgf :
    linkMarginal Real.log comonotoneLaw (corrModel.surface Real.exp 0 0)
        (corrModel.surface Real.exp 0 1) =
      Real.log (mgf (fun x => x ⬝ᵥ (corrModel.β₁ + corrModel.β₂ 1)) comonotoneLaw 1) := by
  rw [linkMarginal_log_eq_mgf corrModel 0 comonotoneLaw 0 1 (integrable_twoAtomLaw _)
    (integrable_twoAtomLaw _)]
  have h0 : mgf (fun x => x ⬝ᵥ (corrModel.β₁ + corrModel.β₂ 0)) comonotoneLaw 1 = 1 := by
    simp [mgf, corrModel]
  rw [h0, Real.log_one]
  simp [corrModel]

/-! ### Absolute outcomes without interactions -/

/-- The model with prognostic slopes `(1, 1)` and no interactions. -/
def corrPrognostic : MultilevelModel Unit (Fin 2) 2 where
  μ := fun _ => 0
  β₁ := fun _ => 1
  γ := 0
  β₂ := 0

/-- **The absolute rate depends on the covariate correlation without any interaction**: the
aggregate rate of arm `0` is `(1 + e²) / 2` under `comonotoneLaw` and `e` under
`countermonotoneLaw`, and these differ. -/
theorem corrPrognostic_armMean_ne :
    corrPrognostic.armMean Real.exp 0 comonotoneLaw 0 = (1 + Real.exp 2) / 2 ∧
      corrPrognostic.armMean Real.exp 0 countermonotoneLaw 0 = Real.exp 1 ∧
      corrPrognostic.armMean Real.exp 0 comonotoneLaw 0 ≠
        corrPrognostic.armMean Real.exp 0 countermonotoneLaw 0 := by
  have h1 : corrPrognostic.armMean Real.exp 0 comonotoneLaw 0 = (1 + Real.exp 2) / 2 := by
    simp only [armMean, surface, eta_eq_affine, integral_comonotoneLaw]
    simp [corrPrognostic, dotProduct, Fin.sum_univ_two]
    norm_num
    ring
  have h2 : corrPrognostic.armMean Real.exp 0 countermonotoneLaw 0 = Real.exp 1 := by
    simp only [armMean, surface, eta_eq_affine, integral_countermonotoneLaw]
    simp [corrPrognostic, dotProduct, Fin.sum_univ_two]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro h
  have := one_lt_log_one_add_exp_two_div_two
  rw [h, Real.log_exp] at this
  exact lt_irrefl _ this

/-! ### Pooling populations -/

/-- The mixture of two covariate laws with weights `1 - t` and `t`. -/
noncomputable def mixtureLaw {X : Type*} [MeasurableSpace X] (F₁ F₂ : Measure X) (t : ℝ) :
    Measure X :=
  ENNReal.ofReal (1 - t) • F₁ + ENNReal.ofReal t • F₂

/-- **The conditional effect of a mixture is the mixture of the conditional effects**: for
`t ∈ [0, 1]` and conditional effects integrable under both laws,
`linkConditional g ((1 - t) F₁ + t F₂) = (1 - t) linkConditional g F₁ + t linkConditional g F₂`.
-/
theorem linkConditional_mixture {X : Type*} [MeasurableSpace X] {g : ℝ → ℝ} {F₁ F₂ : Measure X}
    {a b : X → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h₁ : Integrable (linkContrast g a b) F₁) (h₂ : Integrable (linkContrast g a b) F₂) :
    linkConditional g (mixtureLaw F₁ F₂ t) a b =
      (1 - t) * linkConditional g F₁ a b + t * linkConditional g F₂ a b := by
  simp only [linkConditional, mixtureLaw]
  rw [integral_add_measure (h₁.smul_measure (by simp)) (h₂.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 - t), ENNReal.toReal_ofReal ht0]
  simp [smul_eq_mul]

/-- `binaryLaw (1/2)` is the half mixture of the point masses at `0` and `1`. -/
theorem binaryLaw_half_eq_mixtureLaw :
    binaryLaw (1 / 2) =
      mixtureLaw (Measure.dirac fun _ : Fin 1 => (0 : ℝ)) (Measure.dirac fun _ => 1) (1 / 2) :=
  rfl

/-- **Pooling does not commute with the marginal effect.** In `logitTriangle` at the baseline
`log (1/4)`, the marginal log odds ratio of `b` against `a` is `log 2` under each of the point
masses at `x = 0` and `x = 1`, so the half mixture of these two marginal effects is `log 2`;
under the half mixture of the two laws it is `log (39/22) ≠ log 2`. The conditional effect is
`log 2` under all three laws, consistent with `linkConditional_mixture`. -/
theorem logitTriangle_pooled_ne :
    let α := Real.log (1 / 4)
    let m := fun F : Measure (Fin 1 → ℝ) =>
      linkMarginal logit F (logitTriangle.surface Real.sigmoid α 0)
        (logitTriangle.surface Real.sigmoid α 1)
    m (Measure.dirac fun _ => 0) = Real.log 2 ∧ m (Measure.dirac fun _ => 1) = Real.log 2 ∧
      m (mixtureLaw (Measure.dirac fun _ => 0) (Measure.dirac fun _ => 1) (1 / 2)) ≠
        (1 - 1 / 2) * m (Measure.dirac fun _ => 0) + 1 / 2 * m (Measure.dirac fun _ => 1) := by
  intro α m
  have hd : ∀ x : ℝ, m (Measure.dirac fun _ => x) = Real.log 2 := fun x => by
    have h := (logitTriangle_linkConditional α).1 fun _ => x
    simpa [m, linkMarginal, linkContrast, integral_dirac] using h
  refine ⟨hd 0, hd 1, ?_⟩
  rw [hd 0, hd 1, ← binaryLaw_half_eq_mixtureLaw]
  change linkMarginal logit (binaryLaw (1 / 2)) _ _ ≠ _
  rw [logitTriangle_marginal]
  intro h
  have h2 : Real.log (39 / 22) = Real.log 2 := by linarith
  have := Real.log_injOn_pos (Set.mem_Ioi.2 (by norm_num)) (Set.mem_Ioi.2 (by norm_num)) h2
  norm_num at this

end NetworkMetaRegression

end CausalInference
