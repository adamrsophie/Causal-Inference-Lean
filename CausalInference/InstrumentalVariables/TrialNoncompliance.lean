/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.InstrumentalVariables.LATE
public import CausalInference.InstrumentalVariables.Heterogeneity
public import CausalInference.BiasAnalysis.Distributions
public import CausalInference.Estimation.PosteriorLimitCoverage

/-!
# Complier effects on costs, health outcomes and net benefit in a trial with noncompliance

In a randomized trial with noncompliance, randomization is an instrument for the treatment
received. Under the assumptions of the LATE theorem the Wald ratio of each outcome is its
complier average causal effect (`IVModel.wald_eq_complierEffect`). A cost effectiveness analysis
has two outcomes, a cost `Y₁` and a health outcome `Y₂`, and summarizes them by the incremental
net benefit `λ Y₂ - Y₁` at a willingness to pay `λ`.

## Main definitions

* `inbModel M₁ M₂ λ`: the instrumental variable model with the same instrument and treatments as
  `M₁` and the net benefit outcome `λ Y₂ - Y₁`.

## Main results

* `wald_inbModel`: the Wald ratio is linear in the outcome: the Wald ratio of the net benefit is
  `λ` times that of the health outcome minus that of the cost.
* `wald_inbModel_eq_complierEffect`: under the LATE assumptions for both outcomes, the Wald ratio
  of the net benefit is `λ CACE₂ - CACE₁`, the incremental net benefit among compliers.
* `wald_inbModel_example`: an instance in a model with complier effect `1` on both outcomes.
* `wald_div_wald`: the ratio of the complier effects on cost and on the health outcome (the
  complier incremental cost effectiveness ratio) equals the ratio of the intention to treat
  effects.
* `wald_eq_of_effect_ae_eq`, `confoundedIV_wald`: a constant unit effect is recovered by the
  Wald ratio; in a model where the unit type drives both the treatment taken and the baseline
  outcome, the Wald ratio is `0.4`.
* `variance_netBenefit`, `variance_netBenefit_le_iff`: `Var(λ Y₂ - Y₁) = λ² Var Y₂ -
  2 λ Cov(Y₂, Y₁) + Var Y₁`, so the variance that ignores the correlation is too large exactly
  when `λ Cov(Y₂, Y₁) ≥ 0`.
* `simulation_constants_example`: the net benefit `200` and the gamma and inverse Gaussian cost
  variances of the simulation design.
* `integral_ite_gaussian_gt`: if `U ∼ N(m, v)`, `v ≠ 0`, a compliance probability `p + δ` when
  `U > m` and `p - δ` otherwise has mean `p`.
* `firstStage_rsq`, `firstStage_fstat`: with allocation probability `1/2`, one sided
  noncompliance and compliance probability `c`, the population first stage `R²` is `c / (2 - c)`
  and `(n - 2) R² / (1 - R²) = (n - 2) c / (2 (1 - c))`; `firstStage_fstat_example`: with
  `c = 0.15` and `n = 200` this exceeds `10`.

## References

* K. DiazOrdaz, A. J. Franchini and R. Grieve, *Methods for estimating complier average causal
  effects for cost-effectiveness analysis*, Journal of the Royal Statistical Society, Series A
  181 (2018), 277 to 297.
* G. W. Imbens and J. D. Angrist, *Identification and estimation of local average treatment
  effects*, Econometrica 62 (1994), 467 to 475.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace CausalInference

namespace TrialNoncompliance

open IVModel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The instrumental variable model with the instrument and treatments of `M₁` and the net
benefit outcome `λ Y₂ - Y₁`, where `Y₁` is the cost outcome of `M₁` and `Y₂` the health outcome
of `M₂`. -/
def inbModel (M₁ M₂ : IVModel Ω) (lam : ℝ) : IVModel Ω where
  Z := M₁.Z
  D := M₁.D
  Y z d ω := lam * M₂.Y z d ω - M₁.Y z d ω
  measurable_Z := M₁.measurable_Z
  measurable_D := M₁.measurable_D
  measurable_Y z d := (measurable_const.mul (M₂.measurable_Y z d)).sub (M₁.measurable_Y z d)

lemma condMean_sub_mul (M : IVModel Ω) (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (lam : ℝ) (z : Bool) :
    M.condMean μ (fun ω => lam * f ω - g ω) z = lam * M.condMean μ f z - M.condMean μ g z := by
  simp only [condMean, integral_cond_eq_inv_mul]
  rw [integral_sub (hf.integrableOn.const_mul lam) hg.integrableOn, integral_const_mul]
  ring

/-- **The Wald ratio is linear in the outcome.** If `M₂` has the instrument and treatments of
`M₁` and both observed outcomes are integrable, the Wald ratio of the net benefit `λ Y₂ - Y₁` is
`λ` times the Wald ratio of `Y₂` minus the Wald ratio of `Y₁`. -/
theorem wald_inbModel {M₁ M₂ : IVModel Ω} (hZ : M₂.Z = M₁.Z) (hD : M₂.D = M₁.D) (lam : ℝ)
    (h₁ : Integrable M₁.Yobs μ) (h₂ : Integrable M₂.Yobs μ) :
    (inbModel M₁ M₂ lam).wald μ = lam * M₂.wald μ - M₁.wald μ := by
  have hY : (inbModel M₁ M₂ lam).Yobs = fun ω => lam * M₂.Yobs ω - M₁.Yobs ω := by
    ext ω; simp [Yobs, Dobs, inbModel, hZ, hD]
  have hDobs : (inbModel M₁ M₂ lam).DobsReal = M₁.DobsReal := rfl
  have hDobs₂ : M₂.DobsReal = M₁.DobsReal := by
    ext ω; simp [DobsReal, Dobs, hZ, hD]
  have hcm : ∀ (M M' : IVModel Ω), M.Z = M'.Z → ∀ f z, M.condMean μ f z = M'.condMean μ f z :=
    fun M M' h f z => by simp [condMean, instrumentEq, h]
  have hz₂ : ∀ f z, M₂.condMean μ f z = M₁.condMean μ f z := hcm M₂ M₁ hZ
  have hzi : ∀ f z, (inbModel M₁ M₂ lam).condMean μ f z = M₁.condMean μ f z :=
    hcm _ M₁ rfl
  simp only [wald, reducedForm, firstStage, hY, hDobs, hDobs₂, hzi, hz₂,
    condMean_sub_mul M₁ _ _ h₂ h₁]
  ring

/-- **The complier effect on net benefit.** Under the LATE assumptions for the cost model `M₁`
and the health outcome model `M₂` (same instrument and treatments), the Wald ratio of the net
benefit `λ Y₂ - Y₁` equals `λ CACE₂ - CACE₁`. -/
theorem wald_inbModel_eq_complierEffect [IsProbabilityMeasure μ] {M₁ M₂ : IVModel Ω}
    (hZ : M₂.Z = M₁.Z) (hD : M₂.D = M₁.D) (lam : ℝ) (h₁ : M₁.LATEAssumptions μ)
    (h₂ : M₂.LATEAssumptions μ) (hi₁ : Integrable M₁.Yobs μ) (hi₂ : Integrable M₂.Yobs μ)
    (z : Bool) :
    (inbModel M₁ M₂ lam).wald μ = lam * M₂.complierEffect μ z - M₁.complierEffect μ z := by
  rw [wald_inbModel hZ hD lam hi₁ hi₂, h₁.wald_eq z, h₂.wald_eq z]

/-- **Instance.** In the model `IVHeterogeneity.firstIV`, whose complier effect is `1`, taking the
same outcome as cost and as health outcome with `λ = 3` gives a net benefit Wald ratio `2`. -/
theorem wald_inbModel_example :
    (inbModel IVHeterogeneity.firstIV IVHeterogeneity.firstIV 3).wald IVHeterogeneity.P2 = 2 := by
  rw [wald_inbModel rfl rfl 3 Integrable.of_finite Integrable.of_finite,
    IVHeterogeneity.firstIV_wald]
  norm_num

/-- **The complier incremental cost effectiveness ratio is the intention to treat ratio.** If
`M₂` has the instrument and treatments of `M₁` and the first stage is nonzero, the ratio of the
two Wald ratios equals the ratio of the two reduced forms (intention to treat effects): the
first stage cancels. -/
theorem wald_div_wald {M₁ M₂ : IVModel Ω} (hZ : M₂.Z = M₁.Z) (hD : M₂.D = M₁.D)
    (hfs : M₁.firstStage μ ≠ 0) :
    M₁.wald μ / M₂.wald μ = M₁.reducedForm μ / M₂.reducedForm μ := by
  have hfs₂ : M₂.firstStage μ = M₁.firstStage μ := by
    have hD' : M₂.DobsReal = M₁.DobsReal := by ext ω; simp [DobsReal, Dobs, hZ, hD]
    simp [firstStage, condMean, instrumentEq, hZ, hD']
  rw [wald, wald, hfs₂, div_div_div_cancel_right₀ hfs]

/-- **Instance.** In `IVHeterogeneity.firstIV`, whose first stage is nonzero, taking the same
outcome as cost and as health outcome. -/
theorem wald_div_wald_example :
    IVHeterogeneity.firstIV.wald IVHeterogeneity.P2 / IVHeterogeneity.firstIV.wald
      IVHeterogeneity.P2 = IVHeterogeneity.firstIV.reducedForm IVHeterogeneity.P2 /
      IVHeterogeneity.firstIV.reducedForm IVHeterogeneity.P2 :=
  wald_div_wald rfl rfl IVHeterogeneity.firstIV_assumptions.relevance.firstStage_ne_zero

/-! ### A constant effect is recovered -/

/-- **A constant effect is recovered by the Wald ratio.** Under the LATE assumptions, if the
compliers have positive mass and the unit effect `Y z true - Y z false` equals `c` almost surely,
the Wald ratio equals `c`, whatever confounding links the treatment taken and the outcome
levels. -/
theorem wald_eq_of_effect_ae_eq [IsProbabilityMeasure μ] {M : IVModel Ω}
    (h : M.LATEAssumptions μ) (hC : μ M.compliers ≠ 0) (z : Bool) {c : ℝ}
    (hc : ∀ᵐ ω ∂μ, M.effect z ω = c) : M.wald μ = c := by
  rw [h.wald_eq z, complierEffect]
  have := cond_isProbabilityMeasure (μ := μ) hC
  rw [integral_congr_ae (cond_absolutelyContinuous.ae_le hc)]
  simp

open IVHeterogeneity in
/-- A trial on `IVHeterogeneity.Space2` with a baseline that depends on the unit type: the
treatment rule is that of
`IVHeterogeneity.firstIV`, and the outcome is `0.4` times the treatment taken plus a baseline
level `twoGain u` that depends on the unit type `u`, which also decides how the unit responds
to the instrument. -/
def confoundedIV : IVModel Space2 where
  Z := Prod.fst
  D z ω := treatmentRule z ω.2.1 ω.2.2
  Y _ d ω := (if d then 0.4 else 0) + twoGain ω.2.2
  measurable_Z := measurable_fst
  measurable_D _ := measurable_of_countable _
  measurable_Y _ _ := measurable_of_countable _

open IVHeterogeneity in
/-- **Instance.** In `confoundedIV` the Wald ratio recovers the treatment effect `0.4`. -/
theorem confoundedIV_wald : confoundedIV.wald P2 = 0.4 := by
  have hI : confoundedIV.InstrumentIndependence P2 :=
    indepFun_first fun v ↦ confoundedIV.potentials (true, v)
  have hM : confoundedIV.Monotonicity P2 :=
    Filter.Eventually.of_forall fun ⟨a, b, u⟩ ↦ by
      fin_cases u <;> cases b <;> simp [confoundedIV, treatmentRule]
  have h₁ : P2 (confoundedIV.instrumentEq true) ≠ 0 :=
    P2_ne_zero_of_mem (ω := ((true, true, 0) : Space2)) rfl
  have h₀ : P2 (confoundedIV.instrumentEq false) ≠ 0 :=
    P2_ne_zero_of_mem (ω := ((false, true, 0) : Space2)) rfl
  have hC : P2 confoundedIV.compliers ≠ 0 :=
    P2_ne_zero_of_mem (ω := ((true, true, 0) : Space2))
      (by simp [mem_compliers, confoundedIV, treatmentRule])
  have hA : confoundedIV.LATEAssumptions P2 := by
    refine ⟨fun _ ↦ Filter.EventuallyEq.rfl, hI, hM, ?_, fun _ ↦ .of_finite⟩
    refine (relevance_iff confoundedIV hI hM h₁ h₀).2 ?_
    rw [measureReal_def]
    exact ENNReal.toReal_pos hC (measure_ne_top _ _)
  exact wald_eq_of_effect_ae_eq hA hC true
    (Filter.Eventually.of_forall fun ω ↦ by simp [effect, confoundedIV])

/-! ### Variance of the net benefit and the correlation of the outcomes -/

/-- **Variance of the net benefit.** For square integrable outcomes,
`Var(λ Y₂ - Y₁) = λ² Var Y₂ - 2 λ Cov(Y₂, Y₁) + Var Y₁`. -/
theorem variance_netBenefit {P : Measure Ω} [IsProbabilityMeasure P] {Y₁ Y₂ : Ω → ℝ}
    (h₁ : MemLp Y₁ 2 P) (h₂ : MemLp Y₂ 2 P) (lam : ℝ) :
    Var[fun ω => lam * Y₂ ω - Y₁ ω; P] =
      lam ^ 2 * Var[Y₂; P] - 2 * lam * cov[Y₂, Y₁; P] + Var[Y₁; P] := by
  have h₂' : MemLp (fun ω => lam * Y₂ ω) 2 P := h₂.const_mul lam
  rw [variance_fun_sub h₂' h₁, variance_const_mul, covariance_const_mul_left]
  ring

/-- **Ignoring the correlation.** The variance `λ² Var Y₂ + Var Y₁` computed as if the outcomes
were uncorrelated is at least the true variance of the net benefit if and only if
`0 ≤ λ Cov(Y₂, Y₁)`; for `λ > 0`, a positive covariance makes it too large and a negative one too
small. -/
theorem variance_netBenefit_le_iff {P : Measure Ω} [IsProbabilityMeasure P] {Y₁ Y₂ : Ω → ℝ}
    (h₁ : MemLp Y₁ 2 P) (h₂ : MemLp Y₂ 2 P) (lam : ℝ) :
    Var[fun ω => lam * Y₂ ω - Y₁ ω; P] ≤ lam ^ 2 * Var[Y₂; P] + Var[Y₁; P] ↔
      0 ≤ lam * cov[Y₂, Y₁; P] := by
  rw [variance_netBenefit h₁ h₂]
  constructor <;> intro h <;> linarith

/-- **Instance.** With `Y₁ = Y₂ = X`, `X ∼ N(0, 1)`, and `λ = 1`, the covariance is `1`, so the
uncorrelated variance `2` exceeds the true variance `0`. -/
theorem variance_netBenefit_example :
    Var[fun x : ℝ => 1 * x - x; gaussianReal 0 1] ≤
      1 ^ 2 * Var[id; gaussianReal 0 1] + Var[id; gaussianReal 0 1] := by
  have h : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  refine (variance_netBenefit_le_iff h h 1).2 ?_
  rw [covariance_self h.aemeasurable, variance_id_gaussianReal]
  norm_num

/-- **The constants of the simulation design.** The true net benefit at `λ = 30000` is
`30000 · 0.02 - 400 = 200`. A gamma law with shape `4` and mean `m` has variance `m² / 4`, and an
inverse Gaussian law with shape `4` and mean `m` has variance `m³ / 4`; with the control and
intervention cost means `1.2` and `1.6` these are `0.36`, `0.64`, `0.432` and `1.024`. -/
theorem simulation_constants_example :
    (30000 : ℝ) * 0.02 - 400 = 200 ∧ (1.2 : ℝ) ^ 2 / 4 = 0.36 ∧ (1.6 : ℝ) ^ 2 / 4 = 0.64 ∧
      (1.2 : ℝ) ^ 3 / 4 = 0.432 ∧ (1.6 : ℝ) ^ 3 / 4 = 1.024 := by
  norm_num

/-! ### Compliance in a simulation design -/

/-- **Mean compliance.** If `U ∼ N(m, v)` with `v ≠ 0`, a compliance probability equal to
`p + δ` when `U > m` and to `p - δ` otherwise has mean `p`, because `P(U > m) = 1/2`. -/
theorem integral_ite_gaussian_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} (hUm : Measurable U) {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hU : HasLaw U (gaussianReal m v) P) (p δ : ℝ) :
    ∫ ω, (if m < U ω then p + δ else p - δ) ∂P = p := by
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hcdf := BiasAnalysis.Distributions.cdf_gaussianReal_affine m hs
    (Real.sq_sqrt v.2).symm 0
  rw [mul_zero, add_zero] at hcdf
  have hhalf : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
    have := PosteriorLimit.cdf_gaussianReal_zero_one_neg 0
    rw [neg_zero] at this
    linarith
  have hgt : P.real {ω | m < U ω} = 1 / 2 := by
    have hpre : P.real {ω | m < U ω} = (gaussianReal m v).real (Ioi m) := by
      rw [← hU.map_eq, map_measureReal_apply_of_aemeasurable hU.aemeasurable measurableSet_Ioi]
      rfl
    rw [hpre, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, hcdf,
      hhalf]
    norm_num
  have hfun : (fun ω => if m < U ω then p + δ else p - δ) =
      fun ω => (p - δ) + 2 * δ * ({ω | m < U ω}.indicator 1 ω) := by
    ext ω
    by_cases h : m < U ω
    · simp [h, Set.indicator]; ring
    · simp [h, Set.indicator]
  have hmeas : MeasurableSet {ω | m < U ω} := measurableSet_lt measurable_const hUm
  have hind : Integrable ({ω | m < U ω}.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hmeas
  rw [hfun, integral_add (integrable_const _) (hind.const_mul (2 * δ)), integral_const_mul,
    integral_indicator_one hmeas, hgt]
  simp
  ring

/-! ### Strength of randomization as an instrument -/

/-- **First stage `R²`.** With `Z ∼ Bernoulli(1/2)` and `D = Z C`, `C ∼ Bernoulli(c)` independent
of `Z` (one sided noncompliance), `Cov(D, Z) = c/4`, `Var Z = 1/4` and
`Var D = (c/2)(1 - c/2)`; so the squared correlation is `c / (2 - c)`. -/
theorem firstStage_rsq {c : ℝ} (hc : 0 < c) (hc2 : c < 2) :
    (c / 4) ^ 2 / ((1 / 4) * ((c / 2) * (1 - c / 2))) = c / (2 - c) := by
  have : 2 - c ≠ 0 := by linarith
  field_simp
  ring

/-- **Instance.** With compliance `c = 0.15` the first stage `R²` is `0.15 / 1.85`. -/
theorem firstStage_rsq_example :
    ((0.15 : ℝ) / 4) ^ 2 / ((1 / 4) * ((0.15 / 2) * (1 - 0.15 / 2))) = 0.15 / (2 - 0.15) :=
  firstStage_rsq (by norm_num) (by norm_num)

/-- **The first stage `F` statistic in the population.** With `R² = c / (2 - c)` and `n`
patients, `(n - 2) R² / (1 - R²) = (n - 2) c / (2 (1 - c))`: it grows linearly in `n` for any
fixed compliance `c ∈ (0, 1)`. -/
theorem firstStage_fstat {c n : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    (n - 2) * (c / (2 - c)) / (1 - c / (2 - c)) = (n - 2) * c / (2 * (1 - c)) := by
  have h1 : 2 - c ≠ 0 := by linarith
  have h2 : 1 - c ≠ 0 := by linarith
  rw [show 1 - c / (2 - c) = 2 * (1 - c) / (2 - c) by field_simp; ring]
  field_simp

/-- **Instance.** With `85%` noncompliance (`c = 0.15`) and `n = 200` patients the population
first stage statistic `(n - 2) c / (2 (1 - c))` is about `17.5`, above `10`. -/
theorem firstStage_fstat_example :
    (10 : ℝ) < (200 - 2) * (0.15 / (2 - 0.15)) / (1 - 0.15 / (2 - 0.15)) := by
  rw [firstStage_fstat (by norm_num) (by norm_num)]
  norm_num

end TrialNoncompliance

end CausalInference
