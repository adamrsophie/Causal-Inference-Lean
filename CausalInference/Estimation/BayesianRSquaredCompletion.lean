/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.BayesianRSquaredExamples
public import CausalInference.MetaAnalysis.Conjugacy
public import CausalInference.NetworkMetaAnalysis.AggregationLimits

/-!
# The Bayesian R²: binary outcomes and the posterior of a regression through the origin

* **Binary outcomes**: for independent outcomes `yᵢ ∈ {0, 1}` with `E yᵢ = πᵢ`, the errors
  `yᵢ - πᵢ` are uncorrelated with variances `πᵢ (1 - πᵢ)`, so the expected sample variance of
  `y - π` is `∑ᵢ πᵢ (1 - πᵢ)/N` (`integral_sampleVar_sub_of_bernoulli`) and the logistic R² is
  the model based R² with that residual variance (`logisticRSquared_eq_integral_of_bernoulli`).
  For the product of Bernoulli laws on `{0, 1}ᴺ` the hypotheses hold
  (`integral_sampleVar_bernoulliLaw_pi`).
* **The posterior of a regression through the origin**: for `yᵢ ~ N(b xᵢ, σ²)` independent with
  `σ² > 0` known and the prior `b ~ N(b₀, τ²)`, the posterior, the prior reweighted by the
  likelihood and normalized, is normal with precision `σ⁻² ∑ xᵢ² + τ⁻²` and mean
  `(σ⁻² ∑ xᵢ yᵢ + τ⁻² b₀)/(σ⁻² ∑ xᵢ² + τ⁻²)` (`posterior_originRegression`). The general step,
  that a normal prior times a likelihood proportional to a normal density gives that normal
  posterior, is `posterior_eq_gaussianReal_of_mul_eq`.
* For `x = (-2, -1, 0, 1, 2)`, `y = (-1.3, -0.4, -0.5, 1.4, 0.8)`, `b₀ = 1`, `σ² = 1` and
  `τ² = 1/25`, the posterior is `N(31/35, 1/35)`; its mean is the coefficient of
  `classical_gt_one_example`, so the classical ratio of the fit at the posterior mean is
  `3844/2303 > 1` (`posterior_originRegression_example`).

## References

* A. Gelman, B. Goodrich, J. Gabry and A. Vehtari, *R-squared for Bayesian regression models*,
  The American Statistician 73 (2019), 307 to 309.
-/

@[expose] public section

namespace CausalInference

namespace BayesianRSquared

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

/-! ### Binary outcomes -/

section Binary

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The expected sample variance of binary errors**: for independent outcomes `Yᵢ ∈ {0, 1}`
almost surely with means `πᵢ`, the errors `Yᵢ - πᵢ` are uncorrelated with variances
`πᵢ (1 - πᵢ)`, and `E V(Y - π) = ∑ᵢ πᵢ (1 - πᵢ)/N` for `N ≥ 2`. -/
theorem integral_sampleVar_sub_of_bernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : n → Ω → ℝ} {π : n → ℝ} (hN : 2 ≤ Fintype.card n)
    (hmeas : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, Y i ω = 0 ∨ Y i ω = 1) (hmean : ∀ i, ∫ ω, Y i ω ∂P = π i) :
    (∀ i j, Integrable (fun ω => (Y i ω - π i) * (Y j ω - π j)) P) ∧
      (∀ i j, ∫ ω, (Y i ω - π i) * (Y j ω - π j) ∂P =
        if i = j then π i * (1 - π i) else 0) ∧
      ∫ ω, sampleVar (fun i => Y i ω - π i) ∂P = (∑ i, π i * (1 - π i)) / Fintype.card n := by
  have hbd : ∀ i, ∀ᵐ ω ∂P, ‖Y i ω - π i‖ ≤ 1 + |π i| := by
    intro i
    filter_upwards [h01 i] with ω hω
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rcases hω with h | h <;> rw [h] <;> simp
  have hmem : ∀ i, MemLp (fun ω => Y i ω - π i) ⊤ P := fun i =>
    memLp_top_of_bound ((hmeas i).sub_const _).aestronglyMeasurable _ (hbd i)
  have hint : ∀ i j, Integrable (fun ω => (Y i ω - π i) * (Y j ω - π j)) P := fun i j =>
    (hmem i).integrable_mul (q := 1) (memLp_one_iff_integrable.2 ((hmem j).integrable le_top))
  have hint1 : ∀ i, Integrable (Y i) P := fun i =>
    (((hmem i).integrable le_top).add (integrable_const (π i))).congr
      (Filter.Eventually.of_forall fun ω => by simp)
  have hcov : ∀ i j, ∫ ω, (Y i ω - π i) * (Y j ω - π j) ∂P =
      if i = j then π i * (1 - π i) else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      have e : (fun ω => (Y i ω - π i) * (Y i ω - π i)) =ᵐ[P]
          fun ω => (1 - 2 * π i) * Y i ω + π i ^ 2 := by
        filter_upwards [h01 i] with ω hω
        rcases hω with h | h <;> rw [h] <;> ring
      rw [integral_congr_ae e, integral_add ((hint1 i).const_mul _) (integrable_const _),
        integral_const_mul, hmean, integral_const, probReal_univ, one_smul]
      ring
    · have hind2 : IndepFun (fun ω => Y i ω - π i) (fun ω => Y j ω - π j) P :=
        (hind.indepFun hij).comp (measurable_id.sub_const _) (measurable_id.sub_const _)
      rw [hind2.integral_fun_mul_eq_mul_integral ((hmeas i).sub_const _).aestronglyMeasurable
        ((hmeas j).sub_const _).aestronglyMeasurable, integral_sub (hint1 i) (integrable_const _),
        hmean, integral_const, probReal_univ, one_smul, sub_self, zero_mul]
  exact ⟨hint, hcov, integral_sampleVar_of_uncorrelated hN hint hcov⟩

omit [DecidableEq n] in
/-- **The logistic R² as the model based R² of a binary model**: under the hypotheses of
`integral_sampleVar_sub_of_bernoulli`, `logisticRSquared π = bayesRSquared π (E V(Y - π))`. -/
theorem logisticRSquared_eq_integral_of_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : n → Ω → ℝ} {π : n → ℝ}
    (hN : 2 ≤ Fintype.card n) (hmeas : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, Y i ω = 0 ∨ Y i ω = 1) (hmean : ∀ i, ∫ ω, Y i ω ∂P = π i) :
    logisticRSquared π = bayesRSquared π (∫ ω, sampleVar (fun i => Y i ω - π i) ∂P) := by
  classical
  obtain ⟨hint, hcov, -⟩ := integral_sampleVar_sub_of_bernoulli hN hmeas hind h01 hmean
  exact logisticRSquared_eq_integral hN hint hcov

/-- The indicator `1{b}` of a Boolean. -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0

omit [DecidableEq n] in
/-- **Products of Bernoulli laws**: under `∏ᵢ Bernoulli(πᵢ)` on `{0, 1}ᴺ` with `πᵢ ∈ [0, 1]`, the
coordinates satisfy the hypotheses of `integral_sampleVar_sub_of_bernoulli`, so
`E V(Y - π) = ∑ᵢ πᵢ (1 - πᵢ)/N` and the logistic R² is the model based R². -/
theorem integral_sampleVar_bernoulliLaw_pi {π : n → ℝ} (hπ : ∀ i, π i ∈ Set.Icc (0 : ℝ) 1)
    (hN : 2 ≤ Fintype.card n) :
    ∫ ω, sampleVar (fun i => boolToReal (ω i) - π i)
        ∂(Measure.pi fun i => NetworkMetaAnalysis.bernoulliLaw (π i)) =
        (∑ i, π i * (1 - π i)) / Fintype.card n ∧
      logisticRSquared π = bayesRSquared π (∫ ω, sampleVar (fun i => boolToReal (ω i) - π i)
        ∂(Measure.pi fun i => NetworkMetaAnalysis.bernoulliLaw (π i))) := by
  classical
  have : ∀ i, IsProbabilityMeasure (NetworkMetaAnalysis.bernoulliLaw (π i)) := fun i =>
    NetworkMetaAnalysis.isProbabilityMeasure_bernoulliLaw (hπ i).1 (hπ i).2
  have hmeas : ∀ i, Measurable fun ω : n → Bool => boolToReal (ω i) := fun i =>
    (measurable_of_countable boolToReal).comp (measurable_pi_apply i)
  have hind : iIndepFun (fun i (ω : n → Bool) => boolToReal (ω i))
      (Measure.pi fun i => NetworkMetaAnalysis.bernoulliLaw (π i)) :=
    iIndepFun_pi (X := fun _ => boolToReal) fun _ => (measurable_of_countable _).aemeasurable
  have h01 : ∀ i, ∀ᵐ ω ∂(Measure.pi fun i => NetworkMetaAnalysis.bernoulliLaw (π i)),
      boolToReal (ω i) = 0 ∨ boolToReal (ω i) = 1 := fun i =>
    Filter.Eventually.of_forall fun ω => by cases ω i <;> simp [boolToReal]
  have hmean : ∀ i, ∫ ω, boolToReal (ω i)
      ∂(Measure.pi fun i => NetworkMetaAnalysis.bernoulliLaw (π i)) = π i := by
    intro i
    rw [MeasureTheory.integral_comp_eval (μ := fun i => NetworkMetaAnalysis.bernoulliLaw (π i))
      (i := i) (f := boolToReal) (measurable_of_countable _).aestronglyMeasurable,
      NetworkMetaAnalysis.integral_bernoulliLaw (hπ i).1 (hπ i).2]
    simp [boolToReal]
  exact ⟨(integral_sampleVar_sub_of_bernoulli hN hmeas hind h01 hmean).2.2,
    logisticRSquared_eq_integral_of_bernoulli hN hmeas hind h01 hmean⟩

/-- **Three binary outcomes** with `π = (1/4, 1/2, 3/4)`: `E V(Y - π) = 5/24` and the logistic
R² is `(1/16)/(1/16 + 5/24) = 3/13`. -/
theorem bernoulli_three_example :
    ∫ ω, sampleVar (fun i => boolToReal (ω i) - (![1 / 4, 1 / 2, 3 / 4] : Fin 3 → ℝ) i)
        ∂(Measure.pi fun i => NetworkMetaAnalysis.bernoulliLaw
          ((![1 / 4, 1 / 2, 3 / 4] : Fin 3 → ℝ) i)) = 5 / 24 ∧
      logisticRSquared (![1 / 4, 1 / 2, 3 / 4] : Fin 3 → ℝ) = 3 / 13 := by
  have hπ : ∀ i, (![1 / 4, 1 / 2, 3 / 4] : Fin 3 → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i; fin_cases i <;> norm_num
  obtain ⟨h1, -⟩ := integral_sampleVar_bernoulliLaw_pi hπ (by simp)
  refine ⟨?_, ?_⟩
  · rw [h1]
    simp only [Fin.sum_univ_three, Fintype.card_fin]
    norm_num
  · simp only [logisticRSquared, sampleVar, MetaAnalysis.regMean, Fin.sum_univ_three,
      Fintype.card_fin]
    norm_num

end Binary

/-! ### The posterior of a regression through the origin -/

section Posterior

/-- **A normal prior times a likelihood proportional to a normal density**: if `σ₀² > 0`,
`V > 0`, `L ≥ 0` is measurable and `φ(b; b₀, σ₀²) L(b) = K φ(b; M, V)` for all `b` with `K > 0`,
then the marginal likelihood `Z = ∫ L dΠ` satisfies `0 < Z < ∞` and the posterior
`Z⁻¹ • Π.withDensity L` is `N(M, V)`. -/
theorem posterior_eq_gaussianReal_of_mul_eq {b0 σ02 M V K : ℝ} (hσ0 : 0 < σ02) (hV : 0 < V)
    (hK : 0 < K) {L : ℝ → ℝ} (hLm : Measurable L)
    (hf : ∀ b, gaussianPDFReal b0 σ02.toNNReal b * L b = K * gaussianPDFReal M V.toNNReal b) :
    0 < ∫⁻ b, ENNReal.ofReal (L b) ∂gaussianReal b0 σ02.toNNReal ∧
      ∫⁻ b, ENNReal.ofReal (L b) ∂gaussianReal b0 σ02.toNNReal ≠ ∞ ∧
      (∫⁻ b, ENNReal.ofReal (L b) ∂gaussianReal b0 σ02.toNNReal)⁻¹ •
          (gaussianReal b0 σ02.toNNReal).withDensity (fun b => ENNReal.ofReal (L b)) =
        gaussianReal M V.toNNReal := by
  have hσne : σ02.toNNReal ≠ 0 := by simpa using hσ0
  have hVne : V.toNNReal ≠ 0 := by simpa using hV
  have hLm' : Measurable fun b => ENNReal.ofReal (L b) := hLm.ennreal_ofReal
  have hpl : ∀ b, gaussianPDF b0 σ02.toNNReal b * ENNReal.ofReal (L b) =
      ENNReal.ofReal K * gaussianPDF M V.toNNReal b := by
    intro b
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), hf b,
      ENNReal.ofReal_mul hK.le]
  have hZ : ∫⁻ b, ENNReal.ofReal (L b) ∂gaussianReal b0 σ02.toNNReal = ENNReal.ofReal K := by
    rw [gaussianReal_of_var_ne_zero b0 hσne,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hLm']
    simp only [Pi.mul_apply, hpl]
    rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), lintegral_gaussianPDF_eq_one _ hVne,
      mul_one]
  rw [hZ]
  refine ⟨ENNReal.ofReal_pos.2 hK, ENNReal.ofReal_ne_top, ?_⟩
  rw [gaussianReal_of_var_ne_zero b0 hσne, ← withDensity_mul _ (measurable_gaussianPDF _ _) hLm',
    ← withDensity_smul _ ((measurable_gaussianPDF _ _).mul hLm'),
    gaussianReal_of_var_ne_zero M hVne]
  congr 1
  funext b
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hpl]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hK).ne' ENNReal.ofReal_ne_top,
    one_mul]

variable {n : Type*} [Fintype n]

/-- The likelihood `b ↦ ∏ᵢ φ(yᵢ; b xᵢ, σ²)` of a normal regression through the origin. -/
noncomputable def originRegressionLikelihood (σ2 : ℝ) (x y : n → ℝ) (b : ℝ) : ℝ :=
  ∏ i, gaussianPDFReal (b * x i) σ2.toNNReal (y i)

/-- The posterior precision `σ⁻² ∑ xᵢ² + τ⁻²`. -/
noncomputable def originRegressionPrecision (σ2 τ2 : ℝ) (x : n → ℝ) : ℝ :=
  (∑ i, x i ^ 2) / σ2 + 1 / τ2

/-- The posterior mean `(σ⁻² ∑ xᵢ yᵢ + τ⁻² b₀)/(σ⁻² ∑ xᵢ² + τ⁻²)`. -/
noncomputable def originRegressionMean (σ2 τ2 b0 : ℝ) (x y : n → ℝ) : ℝ :=
  ((∑ i, x i * y i) / σ2 + b0 / τ2) / originRegressionPrecision σ2 τ2 x

lemma originRegressionLikelihood_eq {σ2 : ℝ} (hσ : 0 < σ2) (x y : n → ℝ) (b : ℝ) :
    originRegressionLikelihood σ2 x y b = (√(2 * Real.pi * σ2))⁻¹ ^ Fintype.card n *
      Real.exp (-((∑ i, y i ^ 2) - 2 * b * ∑ i, x i * y i + b ^ 2 * ∑ i, x i ^ 2) /
        (2 * σ2)) := by
  simp only [originRegressionLikelihood, gaussianPDFReal, Real.coe_toNNReal _ hσ.le]
  rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum]
  congr 2
  rw [← sum_div]
  congr 1
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- **The posterior of a normal regression through the origin**: for `yᵢ ~ N(b xᵢ, σ²)`
independent, `σ² > 0`, and the prior `b ~ N(b₀, τ²)`, `τ² > 0`, the marginal likelihood
`Z = ∫ L dΠ` is positive and finite and the posterior `Z⁻¹ • Π.withDensity L` is normal with mean
`(σ⁻² ∑ xᵢ yᵢ + τ⁻² b₀)/(σ⁻² ∑ xᵢ² + τ⁻²)` and variance `1/(σ⁻² ∑ xᵢ² + τ⁻²)`. -/
theorem posterior_originRegression {σ2 τ2 b0 : ℝ} (hσ : 0 < σ2) (hτ : 0 < τ2) (x y : n → ℝ) :
    0 < ∫⁻ b, ENNReal.ofReal (originRegressionLikelihood σ2 x y b) ∂gaussianReal b0 τ2.toNNReal ∧
      ∫⁻ b, ENNReal.ofReal (originRegressionLikelihood σ2 x y b)
        ∂gaussianReal b0 τ2.toNNReal ≠ ∞ ∧
      (∫⁻ b, ENNReal.ofReal (originRegressionLikelihood σ2 x y b)
          ∂gaussianReal b0 τ2.toNNReal)⁻¹ •
          (gaussianReal b0 τ2.toNNReal).withDensity
            (fun b => ENNReal.ofReal (originRegressionLikelihood σ2 x y b)) =
        gaussianReal (originRegressionMean σ2 τ2 b0 x y)
          (1 / originRegressionPrecision σ2 τ2 x).toNNReal := by
  set Sxx := ∑ i, x i ^ 2
  set Sxy := ∑ i, x i * y i
  set Syy := ∑ i, y i ^ 2
  set A := originRegressionPrecision σ2 τ2 x with hAdef
  have hSxx : 0 ≤ Sxx := sum_nonneg fun i _ => sq_nonneg _
  have hA : 0 < A := by
    rw [hAdef, originRegressionPrecision]; positivity
  set B := Sxy / σ2 + b0 / τ2 with hBdef
  set M := originRegressionMean σ2 τ2 b0 x y with hMdef
  have hMA : M = B / A := rfl
  set V := 1 / A with hVdef
  have hV : 0 < V := by positivity
  set CL := (√(2 * Real.pi * σ2))⁻¹ ^ Fintype.card n
  have hCL : 0 < CL := pow_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) _
  set C := Syy / σ2 + b0 ^ 2 / τ2
  set K : ℝ := (√(2 * Real.pi * τ2))⁻¹ * CL * √(2 * Real.pi * V) *
    Real.exp (-(1 / 2) * (C - B ^ 2 / A))
  have hsV : 0 < √(2 * Real.pi * V) := Real.sqrt_pos.2 (by positivity)
  have hLm : Measurable (originRegressionLikelihood σ2 x y) := by
    unfold originRegressionLikelihood gaussianPDFReal
    fun_prop
  refine posterior_eq_gaussianReal_of_mul_eq (K := K) hτ hV (by positivity) hLm fun b => ?_
  rw [originRegressionLikelihood_eq hσ]
  simp only [gaussianPDFReal, Real.coe_toNNReal _ hτ.le, Real.coe_toNNReal _ hV.le]
  have hexp : -(b - b0) ^ 2 / (2 * τ2) + -(Syy - 2 * b * Sxy + b ^ 2 * Sxx) / (2 * σ2) =
      -(1 / 2) * (C - B ^ 2 / A) + -(b - M) ^ 2 / (2 * V) := by
    have hAeq : A = Sxx / σ2 + 1 / τ2 := rfl
    have hD : Sxx * τ2 + σ2 ≠ 0 := by positivity
    have hD' : σ2 * τ2 ≠ 0 := by positivity
    have hCeq : C = Syy / σ2 + b0 ^ 2 / τ2 := rfl
    rw [hMA, hVdef, hBdef, hAeq, hCeq]
    rw [show Sxx / σ2 + 1 / τ2 = (Sxx * τ2 + σ2) / (σ2 * τ2) by field_simp]
    field_simp
    ring
  have h1 : √(2 * Real.pi * V) * (√(2 * Real.pi * V))⁻¹ = 1 := mul_inv_cancel₀ hsV.ne'
  calc (√(2 * Real.pi * τ2))⁻¹ * Real.exp (-(b - b0) ^ 2 / (2 * τ2)) *
        (CL * Real.exp (-(Syy - 2 * b * Sxy + b ^ 2 * Sxx) / (2 * σ2)))
      = (√(2 * Real.pi * τ2))⁻¹ * CL * Real.exp (-(b - b0) ^ 2 / (2 * τ2) +
          -(Syy - 2 * b * Sxy + b ^ 2 * Sxx) / (2 * σ2)) := by rw [Real.exp_add]; ring
    _ = K * ((√(2 * Real.pi * V))⁻¹ * Real.exp (-(b - M) ^ 2 / (2 * V))) := by
      rw [hexp, Real.exp_add]
      simp only [K]
      linear_combination (-((√(2 * Real.pi * τ2))⁻¹ * CL *
        Real.exp (-(1 / 2) * (C - B ^ 2 / A)) * Real.exp (-(b - M) ^ 2 / (2 * V)))) * h1

/-- **The posterior for the data of `classical_gt_one_example`**: for `x = (-2, -1, 0, 1, 2)`,
`y = (-1.3, -0.4, -0.5, 1.4, 0.8)`, `b₀ = 1`, `σ² = 1` and `τ² = 1/25` (so `σ²/τ² = 25`), the
posterior of `b` is `N(31/35, 1/35)`. Its mean is the coefficient of `classical_gt_one_example`,
and the fitted values at the posterior mean have classical ratio `3844/2303 > 1`. -/
theorem posterior_originRegression_example :
    (∫⁻ b, ENNReal.ofReal (originRegressionLikelihood 1 x5 y5 b)
          ∂gaussianReal 1 (1 / 25 : ℝ).toNNReal)⁻¹ •
        (gaussianReal 1 (1 / 25 : ℝ).toNNReal).withDensity
          (fun b => ENNReal.ofReal (originRegressionLikelihood 1 x5 y5 b)) =
        gaussianReal (31 / 35) (1 / 35 : ℝ).toNNReal ∧
      originRegressionMean 1 (1 / 25) 1 x5 y5 =
        (1 / 0.04 * 1 + ∑ i, x5 i * y5 i) / (1 / 0.04 + ∑ i, x5 i ^ 2) ∧
      1 < classicalRSquared y5 (fun i => originRegressionMean 1 (1 / 25) 1 x5 y5 * x5 i) := by
  have hM : originRegressionMean 1 (1 / 25) 1 x5 y5 = 31 / 35 := by
    simp only [originRegressionMean, originRegressionPrecision, Fin.sum_univ_five, x5, y5]
    norm_num
  have hP : 1 / originRegressionPrecision 1 (1 / 25) x5 = 1 / 35 := by
    simp only [originRegressionPrecision, Fin.sum_univ_five, x5]
    norm_num
  have h := (posterior_originRegression (b0 := 1) one_pos (by norm_num : (0 : ℝ) < 1 / 25)
    x5 y5).2.2
  rw [hM, hP] at h
  refine ⟨h, ?_, ?_⟩
  · rw [hM, classical_gt_one_example.1]
  · rw [hM]
    exact classical_gt_one_example.2.2.1

end Posterior

end BayesianRSquared

end CausalInference
