/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.ExponentialDispersionMoments
public import CausalInference.Measures.OddsRatioLink
public import CausalInference.PopulationAdjustment.OutcomeModelFitLikelihood
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The normal, Bernoulli and gamma exponential dispersion families

Three members of the class of exponential dispersion families (`ExpDispersion.law`), each built
from its base measure, with the cumulant function, the mean, the variance function and the
canonical link computed from the general theory, and the family tied to the law it describes.

* **Normal.** Base measure `N(0, v)`, dispersion `v > 0`. The cumulant function is
  `b(θ) = θ² / 2` on all of `ℝ`, the member with natural parameter `θ` is Mathlib's
  `gaussianReal θ v`, the mean is `θ`, the variance function is `V(μ) = 1` and the canonical
  link is the identity.
* **Bernoulli.** Base measure `δ₀ + δ₁` (the dominating measure of the library's
  `logisticKernel`), dispersion `1`. The cumulant function is `b(θ) = log (1 + e^θ)` on all of
  `ℝ`, the mean is the logistic function `σ(θ)`, the mean space is `(0, 1)`, the variance
  function is `V(μ) = μ (1 - μ)` and the canonical link is the logit. The member with natural
  parameter `η` is the law of `logisticKernel` at the predictor `η`, so the generalized linear
  model of records with this family and the canonical link has the same laws as the library's
  logistic model `glmFamily logisticKernel` (`glmFamily_bernoulliGLMKernel_law`).
* **Gamma.** For shape `κ > 0`, base measure `κ^κ / Γ(κ) y^(κ - 1) dy` on `(0, ∞)`,
  dispersion `1 / κ`. The cumulant function is `b(θ) = -log (-θ)` on `θ < 0`, the
  mean is `-1 / θ`, the mean space is `(0, ∞)`, the variance function is `V(μ) = μ²` and the
  canonical link is `θ(μ) = -1 / μ`. The member with natural parameter `θ` is Mathlib's gamma law
  with shape `κ` and rate `κ (-θ)` (`law_gammaBase`).

## Main definitions

* `ExpDispersion.bernoulliBase`, `ExpDispersion.bernoulliCumulant`,
  `ExpDispersion.bernoulliGLMKernel`, `ExpDispersion.gammaBase`, `ExpDispersion.gammaCumulant`.

## Main results

* `cumulant_gaussianReal`, `law_gaussianReal`, `isCumulantFunction_normal`,
  `canonicalLink_normal`, `varianceFunction_normal`.
* `cumulant_bernoulliBase`, `deriv_bernoulliCumulant`, `isCumulantFunction_bernoulli`,
  `meanSpace_bernoulli`, `canonicalLink_bernoulli`, `varianceFunction_bernoulli`,
  `law_bernoulliBase`, `glmFamily_bernoulliGLMKernel_law`.
* `cumulant_gammaBase`, `isCumulantFunction_gamma`, `integral_law_gammaBase`, `meanSpace_gamma`,
  `canonicalLink_gamma`, `varianceFunction_gamma`, `law_gammaBase`.

## References

* J. A. Nelder and R. W. M. Wedderburn (1972), *Generalized linear models*, Journal of the Royal
  Statistical Society A 135.
* P. McCullagh and J. A. Nelder (1989), *Generalized Linear Models*, 2nd edition.
-/

@[expose] public section

namespace CausalInference

namespace ExpDispersion

open MeasureTheory ProbabilityTheory Real Set Filter Topology EffectMeasure
open scoped NNReal ENNReal

/-! ### The normal family -/

section Normal

variable {v : ℝ≥0}

theorem integrable_exp_gaussianReal (v : ℝ≥0) (t : ℝ) :
    Integrable (fun y => exp (t * id y)) (gaussianReal 0 v) := by
  have h : 0 < mgf id (gaussianReal 0 v) t := by
    rw [ProbabilityTheory.mgf_id_gaussianReal]
    exact exp_pos _
  exact (mgf_pos_iff (μ := gaussianReal 0 v)).1 h

/-- The natural parameter set of the normal family is `ℝ`. -/
theorem natParamSet_gaussianReal (v : ℝ≥0) : natParamSet (gaussianReal 0 v) v = univ := by
  have h : integrableExpSet id (gaussianReal 0 v) = univ :=
    eq_univ_of_forall fun t => integrable_exp_gaussianReal v t
  simp [natParamSet, h]

/-- **The normal cumulant function** is `b(θ) = θ² / 2`. -/
theorem cumulant_gaussianReal (hv : v ≠ 0) (θ : ℝ) :
    cumulant (gaussianReal 0 v) v θ = θ ^ 2 / 2 := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  rw [cumulant, cgf, ProbabilityTheory.mgf_id_gaussianReal]
  beta_reduce
  rw [log_exp]
  field_simp
  ring

theorem cumulant_gaussianReal_eq (hv : v ≠ 0) :
    cumulant (gaussianReal 0 v) v = fun θ => θ ^ 2 / 2 :=
  funext (cumulant_gaussianReal hv)

/-- **The member of the normal family is `N(θ, v)`.** -/
theorem law_gaussianReal (hv : v ≠ 0) (θ : ℝ) : law (gaussianReal 0 v) v θ = gaussianReal θ v := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  have hmem : θ ∈ natParamSet (gaussianReal 0 v) v := by
    rw [natParamSet_gaussianReal]; trivial
  have hne : gaussianReal 0 v ≠ 0 := (IsProbabilityMeasure.ne_zero _)
  have hd : density (gaussianReal 0 v) v θ = fun y => exp ((y * θ - θ ^ 2 / 2) / v) := by
    funext y
    rw [density, cumulant_gaussianReal hv]
  rw [law_eq_withDensity hne hv' hmem, hd, gaussianReal_of_var_ne_zero _ hv,
    gaussianReal_of_var_ne_zero _ hv, ← withDensity_mul _ (measurable_gaussianPDF _ _)
      (by fun_prop)]
  congr 1
  funext y
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal, gaussianPDFReal,
    mul_assoc, ← exp_add]
  congr 3
  field_simp
  ring

/-- **The normal family has cumulant function `θ² / 2` on `ℝ`**, in the sense of
`IsCumulantFunction`. -/
theorem isCumulantFunction_normal : IsCumulantFunction univ fun θ : ℝ => θ ^ 2 / 2 where
  isOpen := isOpen_univ
  convex := convex_univ
  analyticOnNhd _ _ := by fun_prop
  deriv_deriv_pos θ _ := by
    have h1 : deriv (fun θ : ℝ => θ ^ 2 / 2) = id := by
      funext x
      have := ((hasDerivAt_pow 2 x).div_const 2)
      rw [this.deriv]
      simp
    rw [h1, deriv_id]
    exact one_pos

theorem deriv_normalCumulant : deriv (fun θ : ℝ => θ ^ 2 / 2) = id := by
  funext x
  rw [((hasDerivAt_pow 2 x).div_const 2).deriv]
  simp

/-- The mean of the normal member is `θ`. -/
theorem integral_law_gaussianReal (hv : v ≠ 0) (θ : ℝ) :
    ∫ y, y ∂law (gaussianReal 0 v) v θ = θ := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  rw [integral_law_id hv' (by rw [natParamSet_gaussianReal]; trivial),
    cumulant_gaussianReal_eq hv, deriv_normalCumulant, id]

/-- The normal mean space is `ℝ`. -/
theorem meanSpace_normal : meanSpace (fun θ : ℝ => θ ^ 2 / 2) univ = univ := by
  rw [meanSpace, deriv_normalCumulant, image_univ, range_id]

/-- **The normal canonical link is the identity.** -/
theorem canonicalLink_normal (μ : ℝ) : canonicalLink (fun θ : ℝ => θ ^ 2 / 2) univ μ = μ := by
  have := isCumulantFunction_normal.canonicalLink_deriv (mem_univ μ)
  rwa [deriv_normalCumulant, id] at this

/-- **The normal variance function is `V(μ) = 1`.** -/
theorem varianceFunction_normal (μ : ℝ) : varianceFunction (fun θ : ℝ => θ ^ 2 / 2) univ μ = 1 := by
  rw [varianceFunction, deriv_normalCumulant, deriv_id]

end Normal

/-! ### The Bernoulli family -/

section Bernoulli

/-- The **Bernoulli base measure** `δ₀ + δ₁`. -/
noncomputable def bernoulliBase : Measure ℝ := Measure.dirac 0 + Measure.dirac 1

instance : IsFiniteMeasure bernoulliBase := by unfold bernoulliBase; infer_instance

/-- The **Bernoulli cumulant function** `b(θ) = log (1 + e^θ)`. -/
noncomputable def bernoulliCumulant (θ : ℝ) : ℝ := log (1 + exp θ)

/-- The Bernoulli base measure is the dominating measure of the logistic kernel. -/
theorem bernoulliBase_eq_lam : bernoulliBase = PopulationAdjustment.logisticKernel.lam := rfl

theorem integrable_bernoulliBase (f : ℝ → ℝ) : Integrable f bernoulliBase :=
  (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))

theorem integral_bernoulliBase (f : ℝ → ℝ) : ∫ y, f y ∂bernoulliBase = f 0 + f 1 := by
  rw [bernoulliBase, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]

theorem natParamSet_bernoulliBase : natParamSet bernoulliBase 1 = univ := by
  have h : integrableExpSet id bernoulliBase = univ :=
    eq_univ_of_forall fun t => integrable_bernoulliBase _
  simp [natParamSet, h]

theorem mgf_id_bernoulliBase (t : ℝ) : mgf id bernoulliBase t = 1 + exp t := by
  rw [mgf, integral_bernoulliBase]
  simp

/-- **The Bernoulli cumulant function** is `b(θ) = log (1 + e^θ)`. -/
theorem cumulant_bernoulliBase : cumulant bernoulliBase 1 = bernoulliCumulant := by
  funext θ
  rw [cumulant, cgf, div_one, one_mul, mgf_id_bernoulliBase, bernoulliCumulant]

theorem one_add_exp_pos (θ : ℝ) : 0 < 1 + exp θ := by positivity

theorem exp_div_one_add_exp (θ : ℝ) : exp θ / (1 + exp θ) = sigmoid θ := by
  rw [sigmoid_def, exp_neg]
  field_simp
  ring

theorem hasDerivAt_bernoulliCumulant (θ : ℝ) :
    HasDerivAt bernoulliCumulant (sigmoid θ) θ := by
  have := ((hasDerivAt_exp θ).const_add 1).log (one_add_exp_pos θ).ne'
  rw [exp_div_one_add_exp] at this
  exact this

/-- **The Bernoulli mean map is the logistic function**: `b'(θ) = σ(θ)`. -/
theorem deriv_bernoulliCumulant : deriv bernoulliCumulant = sigmoid :=
  funext fun θ => (hasDerivAt_bernoulliCumulant θ).deriv

theorem deriv_deriv_bernoulliCumulant :
    deriv (deriv bernoulliCumulant) = fun θ => sigmoid θ * (1 - sigmoid θ) := by
  rw [deriv_bernoulliCumulant, deriv_sigmoid]

/-- The Bernoulli base measure is not a point mass. -/
theorem not_pointMass_bernoulliBase : ¬ ∃ c, ∀ᵐ y ∂bernoulliBase, y = c := by
  rintro ⟨c, hc⟩
  rw [bernoulliBase, ae_add_measure_iff, ae_dirac_eq, ae_dirac_eq, Filter.eventually_pure,
    Filter.eventually_pure] at hc
  obtain ⟨h0, h1⟩ := hc
  have : (0 : ℝ) = 1 := h0.trans h1.symm
  norm_num at this

theorem bernoulliBase_ne_zero : bernoulliBase ≠ 0 := by
  intro h
  exact not_pointMass_bernoulliBase ⟨0, by rw [h]; simp⟩

/-- **The Bernoulli cumulant function** satisfies `IsCumulantFunction` on `ℝ`; derived from the
general theorem for the base measure `δ₀ + δ₁`. -/
theorem isCumulantFunction_bernoulli : IsCumulantFunction univ bernoulliCumulant := by
  have := isCumulantFunction_cumulant (ν := bernoulliBase) one_pos not_pointMass_bernoulliBase
  rwa [natParamSet_bernoulliBase, cumulant_bernoulliBase] at this

/-- The mean of the Bernoulli member is `σ(θ)`. -/
theorem integral_law_bernoulliBase (θ : ℝ) : ∫ y, y ∂law bernoulliBase 1 θ = sigmoid θ := by
  rw [integral_law_id one_ne_zero (by rw [natParamSet_bernoulliBase]; trivial),
    cumulant_bernoulliBase, deriv_bernoulliCumulant]

/-- The logistic function inverts the logit on `(0, 1)`. -/
theorem sigmoid_logit {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) : sigmoid (logit μ) = μ := by
  have h1' : 0 < 1 - μ := sub_pos.2 h1
  rw [sigmoid_def, logit_eq_log_div, exp_neg, exp_log (div_pos h0 h1')]
  field_simp
  ring

/-- **The Bernoulli mean space is `(0, 1)`.** -/
theorem meanSpace_bernoulli : meanSpace bernoulliCumulant univ = Ioo 0 1 := by
  rw [meanSpace, deriv_bernoulliCumulant, image_univ, range_sigmoid]

/-- **The Bernoulli canonical link is the logit.** -/
theorem canonicalLink_bernoulli {μ : ℝ} (hμ : μ ∈ Ioo 0 1) :
    canonicalLink bernoulliCumulant univ μ = logit μ := by
  have := isCumulantFunction_bernoulli.canonicalLink_deriv (mem_univ (logit μ))
  rwa [deriv_bernoulliCumulant, sigmoid_logit hμ.1 hμ.2] at this

/-- **The Bernoulli variance function is `V(μ) = μ (1 - μ)`.** -/
theorem varianceFunction_bernoulli {μ : ℝ} (hμ : μ ∈ Ioo 0 1) :
    varianceFunction bernoulliCumulant univ μ = μ * (1 - μ) := by
  rw [varianceFunction, canonicalLink_bernoulli hμ, deriv_deriv_bernoulliCumulant]
  beta_reduce
  rw [sigmoid_logit hμ.1 hμ.2]

theorem density_bernoulliBase_zero (θ : ℝ) : density bernoulliBase 1 θ 0 = 1 - sigmoid θ := by
  rw [density, cumulant_bernoulliBase, bernoulliCumulant, zero_mul, zero_sub, div_one,
    exp_neg, exp_log (one_add_exp_pos θ), ← exp_div_one_add_exp]
  field_simp
  ring

theorem density_bernoulliBase_one (θ : ℝ) : density bernoulliBase 1 θ 1 = sigmoid θ := by
  rw [density, cumulant_bernoulliBase, bernoulliCumulant, one_mul, div_one, exp_sub,
    exp_log (one_add_exp_pos θ), exp_div_one_add_exp]

/-- On the support `{0, 1}` the Bernoulli density is the logistic density. -/
theorem density_bernoulliBase_ae_eq (θ : ℝ) :
    density bernoulliBase 1 θ =ᵐ[bernoulliBase] PopulationAdjustment.logisticDens θ := by
  change ∀ᵐ y ∂(Measure.dirac 0 + Measure.dirac 1), density bernoulliBase 1 θ y = _
  rw [ae_add_measure_iff, ae_dirac_eq, ae_dirac_eq, Filter.eventually_pure,
    Filter.eventually_pure]
  refine ⟨?_, ?_⟩
  · rw [density_bernoulliBase_zero]
    simp [PopulationAdjustment.logisticDens]
  · rw [density_bernoulliBase_one]
    simp [PopulationAdjustment.logisticDens]

/-- **The Bernoulli member is the law of the logistic kernel** at the predictor `θ`. -/
theorem law_bernoulliBase (θ : ℝ) :
    law bernoulliBase 1 θ = PopulationAdjustment.logisticKernel.lam.withDensity
      fun y => ENNReal.ofReal (PopulationAdjustment.logisticKernel.dens θ y) := by
  rw [law_eq_withDensity bernoulliBase_ne_zero one_ne_zero
    (by rw [natParamSet_bernoulliBase]; trivial)]
  refine withDensity_congr_ae ?_
  filter_upwards [density_bernoulliBase_ae_eq θ] with y hy
  rw [hy]
  rfl

/-- Under the Bernoulli base measure, almost every outcome is `0` or `1`. -/
theorem ae_bernoulliBase : ∀ᵐ y ∂bernoulliBase, y = 0 ∨ y = 1 := by
  change ∀ᵐ y ∂(Measure.dirac 0 + Measure.dirac 1), y = 0 ∨ y = 1
  rw [ae_add_measure_iff, ae_dirac_eq, ae_dirac_eq, Filter.eventually_pure,
    Filter.eventually_pure]
  exact ⟨Or.inl rfl, Or.inr rfl⟩

/-- The **Bernoulli kernel** of a generalized linear model with the canonical link: the outcome
has the density of the Bernoulli exponential dispersion family at the natural parameter `η`, the
linear predictor. -/
noncomputable def bernoulliGLMKernel : PopulationAdjustment.GLMKernel where
  lam := bernoulliBase
  sFinite_lam := inferInstance
  dens := density bernoulliBase 1
  measurable_dens := by
    simp only [density, cumulant_bernoulliBase, bernoulliCumulant]
    fun_prop
  dens_nonneg _ _ := (density_pos _ _).le
  integrable_dens _ := integrable_density bernoulliBase_ne_zero one_ne_zero
    (by rw [natParamSet_bernoulliBase]; trivial)
  integral_dens _ := integral_density bernoulliBase_ne_zero one_ne_zero
    (by rw [natParamSet_bernoulliBase]; trivial)

/-- **The Bernoulli family with the canonical link is the library's logistic model**: for every
regressor law, design and coefficient, the family of records built from `bernoulliGLMKernel` and
the one built from `logisticKernel` have the same law. -/
theorem glmFamily_bernoulliGLMKernel_law {C κ : Type*} [MeasurableSpace C] [Fintype κ]
    (R : Measure C) [IsProbabilityMeasure R] (z : C → κ → ℝ)
    (hz : ∀ j, Measurable fun c => z c j) (ξ : κ → ℝ) :
    (PopulationAdjustment.glmFamily bernoulliGLMKernel R z hz).law ξ =
      (PopulationAdjustment.glmFamily PopulationAdjustment.logisticKernel R z hz).law ξ := by
  simp only [ParametricFamily.law, PopulationAdjustment.glmFamily]
  have hS : ∀ᵐ q ∂(R.prod bernoulliBase), q.2 = 0 ∨ q.2 = 1 := by
    rw [ae_iff]
    have e : {q : C × ℝ | ¬(q.2 = 0 ∨ q.2 = 1)} = univ ×ˢ {y : ℝ | ¬(y = 0 ∨ y = 1)} := by
      ext q; simp
    rw [e, Measure.prod_prod, ae_iff.1 ae_bernoulliBase, mul_zero]
  refine withDensity_congr_ae ?_
  filter_upwards [hS] with q hq
  change ENNReal.ofReal (density bernoulliBase 1 _ q.2) =
    ENNReal.ofReal (PopulationAdjustment.logisticDens _ q.2)
  rcases hq with h | h
  · rw [h, density_bernoulliBase_zero]
    simp [PopulationAdjustment.logisticDens]
  · rw [h, density_bernoulliBase_one]
    simp [PopulationAdjustment.logisticDens]

/-- The mean of the Bernoulli kernel is the logistic function, the mean of `logisticKernel`. -/
theorem bernoulliGLMKernel_mean (η : ℝ) :
    bernoulliGLMKernel.mean η = PopulationAdjustment.logisticKernel.mean η := by
  rw [PopulationAdjustment.logisticKernel_mean, ← integral_law_bernoulliBase η,
    law_eq_withDensity bernoulliBase_ne_zero one_ne_zero
      (by rw [natParamSet_bernoulliBase]; trivial),
    integral_withDensity_eq_integral_toReal_smul (measurable_density η).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos _ _).le, smul_eq_mul]
  change ∫ y, y * density bernoulliBase 1 η y ∂bernoulliBase = _
  simp_rw [mul_comm]

end Bernoulli

/-! ### The gamma family -/

section Gamma

variable {κ θ : ℝ}

/-- The density `κ^κ y^(κ - 1) / Γ(κ)` on `(0, ∞)` of the gamma base measure of shape `κ`. -/
noncomputable def gammaBaseDensity (κ y : ℝ) : ℝ := κ ^ κ / Gamma κ * y ^ (κ - 1)

/-- The **gamma base measure** of shape `κ > 0`: Lebesgue measure on `(0, ∞)` with density
`κ^κ y^(κ - 1) / Γ(κ)`. It is an infinite measure; with dispersion `1 / κ` it generates the
gamma family of shape `κ`. -/
noncomputable def gammaBase (κ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun y => ENNReal.ofReal (gammaBaseDensity κ y)

/-- The **gamma cumulant function** `b(θ) = -log (-θ)` on `θ < 0`. -/
noncomputable def gammaCumulant (θ : ℝ) : ℝ := -log (-θ)

theorem measurable_gammaBaseDensity (κ : ℝ) : Measurable (gammaBaseDensity κ) := by
  unfold gammaBaseDensity
  fun_prop

/-- **The gamma moment generating function**: for `t < 0`, `y ↦ e^{t y}` is integrable under the
gamma base measure and its integral is `(κ / (-t))^κ`. -/
theorem integral_exp_gammaBase (hκ : 0 < κ) {t : ℝ} (ht : t < 0) :
    Integrable (fun y => exp (t * y)) (gammaBase κ) ∧
      ∫ y, exp (t * y) ∂gammaBase κ = (κ / -t) ^ κ := by
  have hr : 0 < -t := neg_pos.2 ht
  have hΓ := Gamma_pos_of_pos hκ
  have hm : Measurable fun y => ENNReal.ofReal (gammaBaseDensity κ y) :=
    (measurable_gammaBaseDensity κ).ennreal_ofReal
  have hlt : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), ENNReal.ofReal (gammaBaseDensity κ y) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hpt : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      (ENNReal.ofReal (gammaBaseDensity κ y)).toReal • exp (t * y) =
        κ ^ κ / Gamma κ * (y ^ (κ - 1) * exp (-(-t * y))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : 0 < y := hy
    rw [ENNReal.toReal_ofReal (by unfold gammaBaseDensity; positivity), smul_eq_mul,
      gammaBaseDensity, neg_mul, neg_neg]
    ring
  have hI := integral_rpow_mul_exp_neg_mul_Ioi hκ hr
  have hne : ∫ y in Ioi (0 : ℝ), y ^ (κ - 1) * exp (-(-t * y)) ≠ 0 := by
    rw [hI]; positivity
  have hfi := Integrable.of_integral_ne_zero hne
  refine ⟨?_, ?_⟩
  · rw [gammaBase, integrable_withDensity_iff_integrable_smul' hm hlt]
    exact (hfi.const_mul _).congr (hpt.mono fun _ h => h.symm)
  · rw [gammaBase, integral_withDensity_eq_integral_toReal_smul hm hlt, integral_congr_ae hpt,
      integral_const_mul, hI]
    have e : (κ / -t) ^ κ = κ ^ κ * (1 / -t) ^ κ := by
      rw [← mul_rpow hκ.le (by positivity), mul_one_div]
    rw [e]
    field_simp

theorem Iio_subset_natParamSet_gammaBase (hκ : 0 < κ) : Iio 0 ⊆ natParamSet (gammaBase κ) κ⁻¹ := by
  intro θ hθ
  have hsub : Iio (0 : ℝ) ⊆ integrableExpSet id (gammaBase κ) := fun t ht =>
    (integral_exp_gammaBase hκ ht).1
  have h0 : θ / κ⁻¹ < 0 := by
    rw [div_inv_eq_mul]
    exact mul_neg_of_neg_of_pos hθ hκ
  exact interior_maximal hsub isOpen_Iio h0

theorem gammaBase_ne_zero (hκ : 0 < κ) : gammaBase κ ≠ 0 := by
  intro h
  have := (integral_exp_gammaBase hκ (neg_one_lt_zero)).2
  rw [h, integral_zero_measure] at this
  have hp : 0 < (κ / -(-1 : ℝ)) ^ κ := by positivity
  linarith

/-- **The gamma cumulant function** is `b(θ) = -log (-θ)` on `θ < 0`. -/
theorem cumulant_gammaBase (hκ : 0 < κ) (hθ : θ < 0) :
    cumulant (gammaBase κ) κ⁻¹ θ = gammaCumulant θ := by
  have ht : θ / κ⁻¹ < 0 := by
    rw [div_inv_eq_mul]
    exact mul_neg_of_neg_of_pos hθ hκ
  have hmgf : mgf id (gammaBase κ) (θ / κ⁻¹) = (κ / -(θ / κ⁻¹)) ^ κ :=
    (integral_exp_gammaBase hκ ht).2
  have e : κ / -(θ / κ⁻¹) = (-θ)⁻¹ := by
    rw [div_inv_eq_mul]
    field_simp
  rw [cumulant, cgf, hmgf, e, log_rpow (by simpa using hθ), log_inv, gammaCumulant]
  field_simp

theorem cumulant_gammaBase_eventuallyEq (hκ : 0 < κ) (hθ : θ < 0) :
    cumulant (gammaBase κ) κ⁻¹ =ᶠ[𝓝 θ] gammaCumulant :=
  eventually_of_mem (isOpen_Iio.mem_nhds hθ) fun _ h => cumulant_gammaBase hκ h

theorem hasDerivAt_gammaCumulant (hθ : θ < 0) : HasDerivAt gammaCumulant (-θ⁻¹) θ := by
  have h := ((hasDerivAt_id θ).neg.log (neg_ne_zero.2 hθ.ne)).neg
  have e : gammaCumulant = fun x => -log (-id x) := rfl
  rw [e]
  convert h using 1
  change -θ⁻¹ = -(-1 / -θ)
  rw [neg_div_neg_eq, one_div]

theorem deriv_gammaCumulant_eventuallyEq (hθ : θ < 0) :
    deriv gammaCumulant =ᶠ[𝓝 θ] fun θ => -θ⁻¹ :=
  eventually_of_mem (isOpen_Iio.mem_nhds hθ) fun _ h => (hasDerivAt_gammaCumulant h).deriv

theorem deriv_deriv_gammaCumulant (hθ : θ < 0) : deriv (deriv gammaCumulant) θ = (θ ^ 2)⁻¹ := by
  rw [(deriv_gammaCumulant_eventuallyEq hθ).deriv_eq]
  have := (hasDerivAt_inv hθ.ne).neg
  rw [neg_neg] at this
  exact this.deriv

/-- **The gamma cumulant function** satisfies `IsCumulantFunction` on `θ < 0`. -/
theorem isCumulantFunction_gamma : IsCumulantFunction (Iio 0) gammaCumulant where
  isOpen := isOpen_Iio
  convex := convex_Iio 0
  analyticOnNhd θ hθ := by
    have hθ' : (θ : ℝ) < 0 := hθ
    exact (analyticAt_id.neg.log (by simpa using hθ')).neg
  deriv_deriv_pos θ hθ := by
    have hθ' : (θ : ℝ) < 0 := hθ
    rw [deriv_deriv_gammaCumulant hθ']
    exact inv_pos.2 (by nlinarith)

/-- The mean of the gamma member is `-1 / θ`. -/
theorem integral_law_gammaBase (hκ : 0 < κ) (hθ : θ < 0) :
    ∫ y, y ∂law (gammaBase κ) κ⁻¹ θ = -θ⁻¹ := by
  rw [integral_law_id (inv_ne_zero hκ.ne') (Iio_subset_natParamSet_gammaBase hκ hθ),
    (cumulant_gammaBase_eventuallyEq hκ hθ).deriv_eq, (hasDerivAt_gammaCumulant hθ).deriv]

/-- **The gamma mean space is `(0, ∞)`.** -/
theorem meanSpace_gamma : meanSpace gammaCumulant (Iio 0) = Ioi 0 := by
  ext μ
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have hθ' : θ < 0 := hθ
    rw [(hasDerivAt_gammaCumulant hθ').deriv]
    exact neg_pos.2 (inv_lt_zero.2 hθ')
  · intro hμ
    have hμ' : 0 < μ := hμ
    refine ⟨-μ⁻¹, neg_lt_zero.2 (inv_pos.2 hμ'), ?_⟩
    rw [(hasDerivAt_gammaCumulant (neg_lt_zero.2 (inv_pos.2 hμ'))).deriv, inv_neg, inv_inv,
      neg_neg]

/-- **The gamma canonical link** is `θ(μ) = -1 / μ`. -/
theorem canonicalLink_gamma {μ : ℝ} (hμ : 0 < μ) :
    canonicalLink gammaCumulant (Iio 0) μ = -μ⁻¹ := by
  have hθ : -μ⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 hμ)
  have := isCumulantFunction_gamma.canonicalLink_deriv hθ
  rwa [(hasDerivAt_gammaCumulant hθ).deriv, inv_neg, inv_inv, neg_neg] at this

/-- **The gamma variance function** is `V(μ) = μ²`. -/
theorem varianceFunction_gamma {μ : ℝ} (hμ : 0 < μ) :
    varianceFunction gammaCumulant (Iio 0) μ = μ ^ 2 := by
  rw [varianceFunction, canonicalLink_gamma hμ,
    deriv_deriv_gammaCumulant (neg_lt_zero.2 (inv_pos.2 hμ))]
  rw [neg_sq, inv_pow, inv_inv]

/-- **The member of the gamma family is Mathlib's gamma law** of shape `κ` and rate `κ (-θ)`,
whose mean is `-1 / θ`. -/
theorem law_gammaBase (hκ : 0 < κ) (hθ : θ < 0) :
    law (gammaBase κ) κ⁻¹ θ = gammaMeasure κ (κ * -θ) := by
  have hmem := Iio_subset_natParamSet_gammaBase hκ hθ
  have hd : density (gammaBase κ) κ⁻¹ θ = fun y => exp ((y * θ - gammaCumulant θ) / κ⁻¹) := by
    funext y
    rw [density, cumulant_gammaBase hκ hθ]
  rw [law_eq_withDensity (gammaBase_ne_zero hκ) (inv_ne_zero hκ.ne') hmem, hd, gammaBase,
    ← withDensity_mul _ (measurable_gammaBaseDensity κ).ennreal_ofReal
      (by fun_prop),
    ← withDensity_indicator measurableSet_Ioi, gammaMeasure]
  refine withDensity_congr_ae ?_
  have h0 : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [h0] with y hy
  rcases hy.lt_or_gt with hy | hy
  · rw [indicator_of_notMem (fun h : y ∈ Ioi 0 => absurd (h.trans hy) (lt_irrefl 0)), gammaPDF,
      gammaPDFReal]
    simp [not_le.2 hy]
  · have hyi : y ∈ Ioi (0 : ℝ) := hy
    rw [indicator_of_mem hyi, Pi.mul_apply,
      ← ENNReal.ofReal_mul (by unfold gammaBaseDensity; positivity), gammaPDF, gammaPDFReal]
    simp only [hy.le, ↓reduceIte]
    congr 1
    have hexp : exp ((y * θ - gammaCumulant θ) / κ⁻¹) =
        exp (log (-θ) * κ) * exp (-(κ * -θ * y)) := by
      rw [← exp_add, gammaCumulant]
      congr 1
      field_simp
      ring
    rw [hexp, gammaBaseDensity,
      mul_rpow hκ.le (by linarith), rpow_def_of_pos (neg_pos.2 hθ) κ]
    ring

end Gamma

end ExpDispersion

end CausalInference
