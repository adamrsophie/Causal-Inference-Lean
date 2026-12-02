/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.UnanchoredMarginalEffectLink
public import CausalInference.NetworkMetaRegression.UnanchoredMarginalEffectExamples

/-!
# Instances of the causal marginal effect on the link scale

An unanchored setting in which the two sources and the target are one population
(`selfUnanchoredSetting`) satisfies the assumptions of the unanchored identification theorem as
soon as the potential outcomes are integrable functions of a measurable covariate
(`identificationAssumptions_selfUnanchoredSetting`). With one standard normal covariate
(`stdNormalCovLaw`) as the law of the population and of the aggregate study, and the potential
outcomes equal to the model surfaces, every hypothesis of the two consistency theorems for the
causal marginal effect is discharged:

* **the logit scale** (`tendstoInMeasure_marginalEffect_linkScale_logit_instance`): the model
  with study intercepts `μ_{j_A} = 0`, `μ_{j_B} = 1` and all other parameters `0`, outcomes
  `Y(a) = σ(0)`, `Y(b) = σ(1)`; the target marginal log odds ratio is `1`;
* **the log scale** (`tendstoInMeasure_marginalEffect_linkScale_exp_instance`): the model with
  study intercepts `μ_{j_A} = 0`, `μ_{j_B} = log 2` and prognostic effect `1`, outcomes
  `Y(a) = exp(X)`, `Y(b) = 2 exp(X)`; the target marginal log ratio is `log 2`.

## Main definitions

* `selfUnanchoredSetting`, `normalPopulation`.

## Main results

* `identificationAssumptions_selfUnanchoredSetting`.
* `tendstoInMeasure_marginalEffect_linkScale_logit_instance`,
  `tendstoInMeasure_marginalEffect_linkScale_exp_instance`.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaRegression

open MeasureTheory ProbabilityTheory Filter Topology EffectMeasure IndirectComparison Transport

/-! ### One population in the three roles -/

/-- The unanchored setting in which both sources and the target are the population `R`. -/
def selfUnanchoredSetting {Ω 𝒳 ι : Type*} [MeasurableSpace Ω] (R : Population Ω 𝒳 ι)
    (a b : ι) : UnanchoredSetting Ω Ω Ω 𝒳 ι :=
  ⟨R, R, R, a, b⟩

/-- **The assumptions of the unanchored identification theorem for one population.** If the
covariate of a probability population `R` is measurable and the potential outcomes of `a` and `b`
are integrable measurable functions `m_a(X)`, `m_b(X)` of it, then `m_a`, `m_b` satisfy the
assumptions of the unanchored identification theorem in `selfUnanchoredSetting R a b`, with the
domain `ℝ`. -/
theorem identificationAssumptions_selfUnanchoredSetting {Ω 𝒳 ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] (R : Population Ω 𝒳 ι) [IsProbabilityMeasure R.μ] (a b : ι)
    (hX : Measurable R.X) {ma mb : 𝒳 → ℝ} (hma : Measurable ma) (hmb : Measurable mb)
    (hYa : R.Y a = fun ω => ma (R.X ω)) (hYb : R.Y b = fun ω => mb (R.X ω))
    (hia : Integrable (R.Y a) R.μ) (hib : Integrable (R.Y b) R.μ) :
    (selfUnanchoredSetting R a b).IdentificationAssumptions Set.univ ma mb := by
  have hca : R.IsCondMean a ma := Population.isCondMean_of_eq_comp hX hma hYa hia
  have hcb : R.IsCondMean b mb := Population.isCondMean_of_eq_comp hX hmb hYb hib
  have : IsProbabilityMeasure (R.μ.map R.X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hw : ∀ᵐ ω ∂R.μ, densityRatio R.μ R.X R.μ R.X (R.X ω) = 1 := by
    have h1 : ∀ᵐ x ∂(R.μ.map R.X), densityRatio R.μ R.X R.μ R.X x = 1 := by
      filter_upwards [Measure.rnDeriv_self (R.μ.map R.X)] with x hx
      simp [densityRatio, hx]
    exact ae_of_ae_map hX.aemeasurable h1
  have hwi : ∀ t, Integrable (R.Y t) R.μ → Integrable (fun ω =>
      densityRatio R.μ R.X R.μ R.X (R.X ω) * R.Y t ω) R.μ := fun t ht =>
    ht.congr (hw.mono fun ω h => by simp only [h, one_mul])
  exact
    { measurable_sourceA := hX
      measurable_sourceB := hX
      measurable_target := hX
      integrable_sourceA := hia
      integrable_sourceB := hib
      integrable_target_a := hia
      integrable_target_b := hib
      mem_a := trivial
      mem_b := trivial
      isCondMean_a := hca
      isCondMean_b := hcb
      structurallyInvariant_a := ⟨ma, hca.1, hca.2, hca.2⟩
      structurallyInvariant_b := ⟨mb, hcb.1, hcb.2, hcb.2⟩
      overlap_a := Measure.AbsolutelyContinuous.refl _
      overlap_b := Measure.AbsolutelyContinuous.refl _
      integrable_weighted_a := hwi a hia
      integrable_weighted_b := hwi b hib }

/-- The population with one standard normal covariate `X` (the identity on `ℝ¹`) and potential
outcomes `Y`. -/
noncomputable def normalPopulation (Y : Bool → (Fin 1 → ℝ) → ℝ) :
    Population (Fin 1 → ℝ) (Fin 1 → ℝ) Bool :=
  ⟨stdNormalCovLaw, id, Y⟩

instance (Y : Bool → (Fin 1 → ℝ) → ℝ) : IsProbabilityMeasure (normalPopulation Y).μ := by
  unfold normalPopulation; infer_instance

theorem normalPopulation_covLaw (Y : Bool → (Fin 1 → ℝ) → ℝ) :
    (normalPopulation Y).covLaw = stdNormalCovLaw := Measure.map_id

/-! ### The logit scale -/

/-- **The causal marginal effect on the logit scale, an instance.** The inverse link `σ` with
the link `logit`, one standard normal covariate in the population and in the aggregate study, the
model with study intercepts `μ_{j_A} = 0`, `μ_{j_B} = 1` and all other parameters `0`, the
potential outcomes `Y(a) = σ(0)`, `Y(b) = σ(1)`, and the exact estimators. Every hypothesis of
`tendstoInMeasure_unanchored_marginalEffect_linkScale_of_lipschitzWith` holds, and the estimate
converges to the target marginal log odds ratio, which is `1`. -/
theorem tendstoInMeasure_marginalEffect_linkScale_logit_instance {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) :
    let M : MultilevelModel Bool Bool 1 := ⟨fun j => if j then 0 else 1, 0, 0, 0⟩
    let S := selfUnanchoredSetting
      (normalPopulation fun k => M.surface Real.sigmoid (M.μ k) k) true false
    S.IdentificationAssumptions Set.univ (M.surface Real.sigmoid (M.μ true) true)
        (M.surface Real.sigmoid (M.μ false) false) ∧
      S.target.marginalEffect logit S.a S.b = 1 ∧
      TendstoInMeasure P
        (fun (_ : ℕ) (_ : Ω) => logit (shiftMean S.target.covLaw Real.sigmoid
            (fun x => x ⬝ᵥ M.cellSlope true)
            (calibratedShift stdNormalCovLaw Real.sigmoid (M.cellSlope true)
              (M.armMean Real.sigmoid (M.μ false) stdNormalCovLaw false))) -
          logit (shiftMean S.target.covLaw Real.sigmoid (fun x => x ⬝ᵥ M.cellSlope true)
            (M.cellIntercept true true))) atTop (fun _ => 1) := by
  intro M S
  have : IsProbabilityMeasure S.sourceA.μ :=
    (inferInstance : IsProbabilityMeasure (normalPopulation _).μ)
  have : IsProbabilityMeasure S.sourceB.μ :=
    (inferInstance : IsProbabilityMeasure (normalPopulation _).μ)
  have : IsProbabilityMeasure S.target.μ :=
    (inferInstance : IsProbabilityMeasure (normalPopulation _).μ)
  have hsurf : ∀ (α : ℝ) (k : Bool) (x : Fin 1 → ℝ),
      M.surface Real.sigmoid α k x = Real.sigmoid α := by
    intro α k x
    simp [M, MultilevelModel.surface, MultilevelModel.eta,
      NetworkMetaAnalysis.metaRegressionPredictor]
  have hfun : ∀ k : Bool, M.surface Real.sigmoid (M.μ k) k = fun _ => Real.sigmoid (M.μ k) :=
    fun k => funext fun x => hsurf _ k x
  have hA : S.IdentificationAssumptions Set.univ (M.surface Real.sigmoid (M.μ true) true)
      (M.surface Real.sigmoid (M.μ false) false) :=
    identificationAssumptions_selfUnanchoredSetting _ true false measurable_id
      (by rw [hfun]; exact measurable_const) (by rw [hfun]; exact measurable_const) rfl rfl
      (by simp only [normalPopulation, hfun]; exact integrable_const _)
      (by simp only [normalPopulation, hfun]; exact integrable_const _)
  have hcov : S.target.covLaw = stdNormalCovLaw := normalPopulation_covLaw _
  have hme : S.target.marginalEffect logit S.a S.b = 1 := by
    simp only [Population.marginalEffect, Population.armMean, S, selfUnanchoredSetting,
      normalPopulation, hfun, integral_const, probReal_univ, one_smul, logit_sigmoid]
    simp [M]
  have h := tendstoInMeasure_unanchored_marginalEffect_linkScale_of_lipschitzWith (P := P)
    (S := S) (M := M) (jA := true) (jB := false) (g := logit) Real.sigmoid_strictMono
    lipschitzWith_one_sigmoid logit_sigmoid integrable_stdNormalCovLaw
    (by rw [hcov]; exact integrable_stdNormalCovLaw) hA
    (by rw [MultilevelModel.sharedEffectModifiers_iff]; intro _ _ _ _; rfl)
    (tendstoInMeasure_const _) (tendstoInMeasure_const _) (tendstoInMeasure_const _)
  rw [hme] at h
  exact ⟨hA, hme, h⟩

/-! ### The log scale -/

/-- **The causal marginal effect on the log scale, an instance.** The log link, one standard
normal covariate in the population and in the aggregate study, the model with study intercepts
`μ_{j_A} = 0`, `μ_{j_B} = log 2`, prognostic effect `1` and no treatment parameters, the
potential outcomes `Y(a) = exp(X)`, `Y(b) = 2 exp(X)`, and the exact estimators. Every
hypothesis of `tendstoInMeasure_unanchored_marginalEffect_linkScale_exp` holds, and the estimate
converges to the target marginal log ratio, which is `log 2`. -/
theorem tendstoInMeasure_marginalEffect_linkScale_exp_instance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) :
    let M : MultilevelModel Bool Bool 1 :=
      ⟨fun j => if j then 0 else Real.log 2, fun _ => 1, 0, 0⟩
    let S := selfUnanchoredSetting
      (normalPopulation fun k => M.surface Real.exp (M.μ k) k) true false
    S.IdentificationAssumptions Set.univ (M.surface Real.exp (M.μ true) true)
        (M.surface Real.exp (M.μ false) false) ∧
      S.target.marginalEffect Real.log S.a S.b = Real.log 2 ∧
      TendstoInMeasure P
        (fun (_ : ℕ) (_ : Ω) => Real.log (shiftMean S.target.covLaw Real.exp
            (fun x => x ⬝ᵥ M.cellSlope true)
            (calibratedShift stdNormalCovLaw Real.exp (M.cellSlope true)
              (M.armMean Real.exp (M.μ false) stdNormalCovLaw false))) -
          Real.log (shiftMean S.target.covLaw Real.exp (fun x => x ⬝ᵥ M.cellSlope true)
            (M.cellIntercept true true))) atTop (fun _ => Real.log 2) := by
  intro M S
  have : IsProbabilityMeasure S.sourceA.μ :=
    (inferInstance : IsProbabilityMeasure (normalPopulation _).μ)
  have : IsProbabilityMeasure S.sourceB.μ :=
    (inferInstance : IsProbabilityMeasure (normalPopulation _).μ)
  have : IsProbabilityMeasure S.target.μ :=
    (inferInstance : IsProbabilityMeasure (normalPopulation _).μ)
  have hfun : ∀ k : Bool, M.surface Real.exp (M.μ k) k = fun x => Real.exp (M.μ k + x 0) :=
    fun k => funext fun x => by
      simp [M, MultilevelModel.surface, MultilevelModel.eta,
        NetworkMetaAnalysis.metaRegressionPredictor, dotProduct]
  have hint : ∀ c : ℝ, Integrable (fun x : Fin 1 → ℝ => Real.exp (c + x 0)) stdNormalCovLaw :=
    fun c => by
      have h := (integrable_exp_dotProduct_stdNormalCovLaw (fun _ => 1)).const_mul
        (Real.exp c)
      refine h.congr (ae_of_all _ fun x => ?_)
      simp [dotProduct, Real.exp_add]
  have hA : S.IdentificationAssumptions Set.univ (M.surface Real.exp (M.μ true) true)
      (M.surface Real.exp (M.μ false) false) :=
    identificationAssumptions_selfUnanchoredSetting _ true false measurable_id
      (by rw [hfun]; fun_prop) (by rw [hfun]; fun_prop) rfl rfl
      (by simp only [normalPopulation, hfun]; exact hint _)
      (by simp only [normalPopulation, hfun]; exact hint _)
  have hcov : S.target.covLaw = stdNormalCovLaw := normalPopulation_covLaw _
  have hme : S.target.marginalEffect Real.log S.a S.b = Real.log 2 := by
    simp only [Population.marginalEffect, Population.armMean, S, selfUnanchoredSetting,
      normalPopulation, hfun, integral_exp_const_add_stdNormalCovLaw]
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne']
    simp [M]
  have h := tendstoInMeasure_unanchored_marginalEffect_linkScale_exp (P := P) (S := S) (M := M)
    (jA := true) (jB := false) integrable_exp_dotProduct_stdNormalCovLaw
    (by rw [hcov]; exact integrable_exp_dotProduct_stdNormalCovLaw) hA
    (by rw [MultilevelModel.sharedEffectModifiers_iff]; intro _ _ _ _; rfl)
    (tendstoInMeasure_const _) (tendstoInMeasure_const _) (tendstoInMeasure_const _)
  rw [hme] at h
  exact ⟨hA, hme, h⟩

end NetworkMetaRegression

end CausalInference
