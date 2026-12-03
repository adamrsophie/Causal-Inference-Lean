/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelNestedDispersion
public import CausalInference.Estimation.GeneralizedLinearModelNestedScore
public import CausalInference.Estimation.GeneralizedLinearModelFitExamples

/-!
# Examples: the deviance difference of a nested Poisson pair

The full model is Poisson regression on the covariate `(1, z)` with a binary `z` of masses `w₀`
and `w₁`; the restricted model drops `z` (`dropCovariate`, one degree of freedom). When both
groups have Poisson responses of the same natural parameter `log μ`, the restricted model holds with
coefficient `log μ` and every hypothesis of Wilks's theorem
`GLM.tendstoInDistribution_nestedDeviance_preimage` holds on the compact
`K = closedBall (log μ, 0) 1` (`GLM.poissonNested_hypotheses`). So the deviance difference
converges to `χ²₁` (`GLM.tendstoInDistribution_nestedDeviance_poissonNested`), with unit
dispersion; for equal groups and mean `2` see
`GLM.tendstoInDistribution_nestedDeviance_poissonNested_half`. With the Pearson estimate of
the dispersion in place of `1` the limit is the same
(`GLM.tendstoInDistribution_nestedDeviance_pearson_poissonNested`). The Wald and score
statistics of the same pair converge to `χ²₁` as well
(`GLM.tendstoInDistribution_nestedWald_poissonNested`,
`GLM.tendstoInDistribution_nestedScore_poissonNested`), the three statistics differ by `o_p(1)`
(`GLM.tendstoInMeasure_nestedTests_poissonNested`), and the Pearson estimate converges to the
dispersion `1` (`GLM.tendstoInMeasure_pearsonDispersion_poissonNested`).

## Main results

* `GLM.poissonNested_hypotheses`.
* `GLM.tendstoInDistribution_nestedDeviance_poissonNested`.
* `GLM.tendstoInDistribution_nestedDeviance_poissonNested_half`.
* `GLM.tendstoInDistribution_nestedDeviance_pearson_poissonNested`.
* `GLM.tendstoInDistribution_nestedWald_poissonNested`,
  `GLM.tendstoInDistribution_nestedScore_poissonNested`.
* `GLM.tendstoInMeasure_nestedTests_poissonNested`,
  `GLM.tendstoInMeasure_pearsonDispersion_poissonNested`.

## References

* S. S. Wilks (1938), *The large sample distribution of the likelihood ratio for testing
  composite hypotheses*, Annals of Mathematical Statistics 9.
* A. Wald (1943), *Tests of statistical hypotheses concerning several parameters when the
  number of observations is large*, Transactions of the American Mathematical Society 54.
* C. R. Rao (1948), *Large sample tests of statistical hypotheses concerning several parameters
  with applications to problems of estimation*, Proceedings of the Cambridge Philosophical
  Society 44.
* P. McCullagh and J. A. Nelder (1989), *Generalized Linear Models*, 2nd ed., Chapman and Hall.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix ExpDispersion
open scoped NNReal

/-- Dropping the binary covariate maps the restricted coefficient `log μ` to `(log μ, 0)`. -/
theorem dropCovariate_mulVec_log (μ : ℝ) : dropCovariate *ᵥ ![log μ] = logMeanCoef μ μ := by
  funext i
  fin_cases i <;> simp [dropCovariate, mulVec, dotProduct, logMeanCoef]

variable {w₀ w₁ : ℝ≥0}

/-- **Every hypothesis of Wilks's theorem for the nested Poisson pair.** With both weights
positive and Poisson responses of natural parameter `log μ` in both groups, the law is regular
on `closedBall (log μ, 0) 1`, the response is square integrable, and the conditional mean and
variance (dispersion `1`) are those of the model at `(log μ, 0)`. -/
theorem poissonNested_hypotheses (μ : ℝ) (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0) :
    (∃ L, FitRegular (binaryDesignLaw w₀ w₁ ⊗ₘ
        binaryKernel (law poissonBase 1 (log μ)) (law poissonBase 1 (log μ))) exp univ
        (Metric.closedBall (logMeanCoef μ μ) 1) L) ∧
      MemLp (fun q : (Fin 2 → ℝ) × ℝ => q.2) 2 (binaryDesignLaw w₀ w₁ ⊗ₘ
        binaryKernel (law poissonBase 1 (log μ)) (law poissonBase 1 (log μ))) ∧
      (∀ᵐ x ∂binaryDesignLaw w₀ w₁, ∫ y, y ∂(binaryKernel (law poissonBase 1 (log μ))
        (law poissonBase 1 (log μ)) x) = deriv exp (x ⬝ᵥ logMeanCoef μ μ)) ∧
      (∀ᵐ x ∂binaryDesignLaw w₀ w₁, ∫ y, (y - deriv exp (x ⬝ᵥ logMeanCoef μ μ)) ^ 2
        ∂(binaryKernel (law poissonBase 1 (log μ)) (law poissonBase 1 (log μ)) x) =
        1 * deriv (deriv exp) (x ⬝ᵥ logMeanCoef μ μ)) := by
  have e₀ : binaryCovariate 0 ⬝ᵥ logMeanCoef μ μ = log μ := by
    rw [binaryCovariate_dotProduct, zero_mul, add_zero, logMeanCoef_zero]
  have e₁ : binaryCovariate 1 ⬝ᵥ logMeanCoef μ μ = log μ := by
    rw [binaryCovariate_dotProduct, one_mul, logMeanCoef_add]
  refine ⟨fitRegular_binary hw₀ hw₁ isCumulantFunction_poisson (isCompact_closedBall _ _)
      (memLp_id_law_poissonBase (log μ)) (memLp_id_law_poissonBase (log μ)),
    memLp_binary (memLp_id_law_poissonBase _) (memLp_id_law_poissonBase _), ?_, ?_⟩
  · exact ae_binaryDesignLaw
      (by rw [binaryKernel_zero, e₀, integral_law_poissonBase, Real.deriv_exp])
      (by rw [binaryKernel_one, e₁, integral_law_poissonBase, Real.deriv_exp])
  · exact ae_binaryDesignLaw
      (by rw [binaryKernel_zero, e₀, Real.deriv_exp, Real.deriv_exp,
        integral_sub_sq_law_poissonBase, one_mul])
      (by rw [binaryKernel_one, e₁, Real.deriv_exp, Real.deriv_exp,
        integral_sub_sq_law_poissonBase, one_mul])

variable [IsProbabilityMeasure (binaryDesignLaw w₀ w₁)] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → (Fin 2 → ℝ) × ℝ}

/-- **The deviance difference of the nested Poisson pair converges to `χ²₁`.** Both groups have
Poisson responses of natural parameter `log μ`; the full fit is on
`K = closedBall (log μ, 0) 1`, the fit without the binary covariate on `T⁻¹(K)`, and the
dispersion is `1`. -/
theorem tendstoInDistribution_nestedDeviance_poissonNested (hO : IsIIDSample O P) {μ : ℝ}
    (hlaw : P.map (O 0) = binaryDesignLaw w₀ w₁ ⊗ₘ
      binaryKernel (law poissonBase 1 (log μ)) (law poissonBase 1 (log μ)))
    (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquared 1) P') :
    TendstoInDistribution (fun (n : ℕ) ω => nestedDeviance exp univ
        (Metric.closedBall (logMeanCoef μ μ) 1)
        (dropCovariate.mulVec ⁻¹' Metric.closedBall (logMeanCoef μ μ) 1) dropCovariate O n ω)
      atTop W (fun _ => P) P' := by
  obtain ⟨⟨L, h⟩, hY2, hmean, hvar⟩ := poissonNested_hypotheses (w₀ := w₀) μ hw₀ hw₁
  rw [← dropCovariate_mulVec_log μ] at h hmean hvar
  have key := tendstoInDistribution_nestedDeviance_preimage hO
    hlaw h hY2 injective_dropCovariate
    (by rw [dropCovariate_mulVec_log]; exact Metric.closedBall_mem_nhds _ one_pos)
    hmean one_pos hvar (W := W) (by simpa using hW)
  simpa [dropCovariate_mulVec_log] using key

/-- **Equal groups and common Poisson mean `2`**: the deviance difference of the full model and
the model without the binary covariate converges to `χ²₁`. -/
theorem tendstoInDistribution_nestedDeviance_poissonNested_half (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = binaryDesignLaw (1 / 2) (1 / 2) ⊗ₘ
      binaryKernel (law poissonBase 1 (log 2)) (law poissonBase 1 (log 2)))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquared 1) P') :
    TendstoInDistribution (fun (n : ℕ) ω => nestedDeviance exp univ
        (Metric.closedBall (logMeanCoef 2 2) 1)
        (dropCovariate.mulVec ⁻¹' Metric.closedBall (logMeanCoef 2 2) 1) dropCovariate O n ω)
      atTop W (fun _ => P) P' :=
  tendstoInDistribution_nestedDeviance_poissonNested hO hlaw half_ne_zero_nnreal
    half_ne_zero_nnreal hW

/-- **The nested Poisson pair with the Pearson estimate of the dispersion**: the deviance
difference over the Pearson estimate of the full fit converges to `χ²₁`. -/
theorem tendstoInDistribution_nestedDeviance_pearson_poissonNested (hO : IsIIDSample O P)
    {μ : ℝ} (hlaw : P.map (O 0) = binaryDesignLaw w₀ w₁ ⊗ₘ
      binaryKernel (law poissonBase 1 (log μ)) (law poissonBase 1 (log μ)))
    (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquared 1) P') :
    TendstoInDistribution (fun (n : ℕ) ω => nestedDeviance exp univ
        (Metric.closedBall (logMeanCoef μ μ) 1)
        (dropCovariate.mulVec ⁻¹' Metric.closedBall (logMeanCoef μ μ) 1) dropCovariate O n ω /
          pearsonDispersion exp univ (Metric.closedBall (logMeanCoef μ μ) 1) O n ω)
      atTop W (fun _ => P) P' := by
  obtain ⟨⟨L, h⟩, hY2, hmean, hvar⟩ := poissonNested_hypotheses (w₀ := w₀) μ hw₀ hw₁
  rw [← dropCovariate_mulVec_log μ] at h hmean hvar
  have hβ₀ : Metric.closedBall (dropCovariate *ᵥ ![log μ]) 1 ∈ 𝓝 (dropCovariate *ᵥ ![log μ]) :=
    Metric.closedBall_mem_nhds _ one_pos
  have key := tendstoInDistribution_nestedDeviance_pearson hO hlaw h hY2 injective_dropCovariate
    (isCompact_preimage_mulVec injective_dropCovariate h.isCompact) (fun _ hγ => hγ)
    ((Continuous.matrix_mulVec continuous_const continuous_id).continuousAt.preimage_mem_nhds
      hβ₀) hβ₀ hmean one_pos hvar (W := W) (by simpa using hW)
  simpa [dropCovariate_mulVec_log] using key

/-- **The Wald statistic of the nested Poisson pair converges to `χ²₁`**, under the law of
`tendstoInDistribution_nestedDeviance_poissonNested`. -/
theorem tendstoInDistribution_nestedWald_poissonNested (hO : IsIIDSample O P) {μ : ℝ}
    (hlaw : P.map (O 0) = binaryDesignLaw w₀ w₁ ⊗ₘ
      binaryKernel (law poissonBase 1 (log μ)) (law poissonBase 1 (log μ)))
    (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquared 1) P') :
    TendstoInDistribution (fun (n : ℕ) ω => nestedWald exp univ
        (Metric.closedBall (logMeanCoef μ μ) 1)
        (dropCovariate.mulVec ⁻¹' Metric.closedBall (logMeanCoef μ μ) 1) dropCovariate O n ω)
      atTop W (fun _ => P) P' := by
  obtain ⟨⟨L, h⟩, hY2, hmean, hvar⟩ := poissonNested_hypotheses (w₀ := w₀) μ hw₀ hw₁
  rw [← dropCovariate_mulVec_log μ] at h hmean hvar
  have hβ₀ : Metric.closedBall (dropCovariate *ᵥ ![log μ]) 1 ∈ 𝓝 (dropCovariate *ᵥ ![log μ]) :=
    Metric.closedBall_mem_nhds _ one_pos
  have key := tendstoInDistribution_nestedWald hO hlaw h hY2 injective_dropCovariate
    (isCompact_preimage_mulVec injective_dropCovariate h.isCompact) (fun _ hγ => hγ)
    ((Continuous.matrix_mulVec continuous_const continuous_id).continuousAt.preimage_mem_nhds
      hβ₀) hβ₀ hmean one_pos hvar (W := W) (by simpa using hW)
  simpa [dropCovariate_mulVec_log] using key

/-- **The score statistic of the nested Poisson pair converges to `χ²₁`**, under the law of
`tendstoInDistribution_nestedDeviance_poissonNested`. -/
theorem tendstoInDistribution_nestedScore_poissonNested (hO : IsIIDSample O P) {μ : ℝ}
    (hlaw : P.map (O 0) = binaryDesignLaw w₀ w₁ ⊗ₘ
      binaryKernel (law poissonBase 1 (log μ)) (law poissonBase 1 (log μ)))
    (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquared 1) P') :
    TendstoInDistribution (fun (n : ℕ) ω => nestedScore exp univ
        (dropCovariate.mulVec ⁻¹' Metric.closedBall (logMeanCoef μ μ) 1) dropCovariate O n ω)
      atTop W (fun _ => P) P' := by
  obtain ⟨⟨L, h⟩, hY2, hmean, hvar⟩ := poissonNested_hypotheses (w₀ := w₀) μ hw₀ hw₁
  rw [← dropCovariate_mulVec_log μ] at h hmean hvar
  have hβ₀ : Metric.closedBall (dropCovariate *ᵥ ![log μ]) 1 ∈ 𝓝 (dropCovariate *ᵥ ![log μ]) :=
    Metric.closedBall_mem_nhds _ one_pos
  have key := tendstoInDistribution_nestedScore hO hlaw h hY2 injective_dropCovariate
    (isCompact_preimage_mulVec injective_dropCovariate h.isCompact) (fun _ hγ => hγ)
    ((Continuous.matrix_mulVec continuous_const continuous_id).continuousAt.preimage_mem_nhds
      hβ₀) hβ₀ hmean one_pos hvar (W := W) (by simpa using hW)
  simpa [dropCovariate_mulVec_log] using key

/-- **The three statistics of the nested Poisson pair differ by `o_p(1)`**: under the law of
`tendstoInDistribution_nestedDeviance_poissonNested`, `Wₙ - Dₙ`, `Sₙ - Dₙ` and `Sₙ - Wₙ` tend
to zero in probability. -/
theorem tendstoInMeasure_nestedTests_poissonNested (hO : IsIIDSample O P) {μ : ℝ}
    (hlaw : P.map (O 0) = binaryDesignLaw w₀ w₁ ⊗ₘ
      binaryKernel (law poissonBase 1 (log μ)) (law poissonBase 1 (log μ)))
    (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
        nestedWald exp univ (Metric.closedBall (logMeanCoef μ μ) 1)
          (dropCovariate.mulVec ⁻¹' Metric.closedBall (logMeanCoef μ μ) 1) dropCovariate O n ω -
        nestedDeviance exp univ (Metric.closedBall (logMeanCoef μ μ) 1)
          (dropCovariate.mulVec ⁻¹' Metric.closedBall (logMeanCoef μ μ) 1) dropCovariate O n ω)
        atTop (fun _ => 0) ∧
      TendstoInMeasure P (fun (n : ℕ) ω =>
        nestedScore exp univ
          (dropCovariate.mulVec ⁻¹' Metric.closedBall (logMeanCoef μ μ) 1) dropCovariate O n ω -
        nestedDeviance exp univ (Metric.closedBall (logMeanCoef μ μ) 1)
          (dropCovariate.mulVec ⁻¹' Metric.closedBall (logMeanCoef μ μ) 1) dropCovariate O n ω)
        atTop (fun _ => 0) ∧
      TendstoInMeasure P (fun (n : ℕ) ω =>
        nestedScore exp univ
          (dropCovariate.mulVec ⁻¹' Metric.closedBall (logMeanCoef μ μ) 1) dropCovariate O n ω -
        nestedWald exp univ (Metric.closedBall (logMeanCoef μ μ) 1)
          (dropCovariate.mulVec ⁻¹' Metric.closedBall (logMeanCoef μ μ) 1) dropCovariate O n ω)
        atTop (fun _ => 0) := by
  obtain ⟨⟨L, h⟩, hY2, hmean, -⟩ := poissonNested_hypotheses (w₀ := w₀) μ hw₀ hw₁
  rw [← dropCovariate_mulVec_log μ] at h hmean
  have hβ₀ : Metric.closedBall (dropCovariate *ᵥ ![log μ]) 1 ∈ 𝓝 (dropCovariate *ᵥ ![log μ]) :=
    Metric.closedBall_mem_nhds _ one_pos
  have hγ₀ := (Continuous.matrix_mulVec continuous_const
    continuous_id).continuousAt.preimage_mem_nhds hβ₀
  have hK' := isCompact_preimage_mulVec injective_dropCovariate h.isCompact
  have hscore := popScore_compProd_eq_zero h (mem_of_mem_nhds hβ₀) hmean
  rw [← hlaw] at h hY2 hscore
  have h1 := tendstoInMeasure_nestedWald_sub_nestedDeviance hO h hY2 injective_dropCovariate hK'
    (fun _ hγ => hγ) hγ₀ hβ₀ hscore
  have h2 := tendstoInMeasure_nestedScore_sub_nestedDeviance hO h hY2 injective_dropCovariate hK'
    (fun _ hγ => hγ) hγ₀ hβ₀ hscore
  have h3 := tendstoInMeasure_nestedScore_sub_nestedWald hO h hY2 injective_dropCovariate hK'
    (fun _ hγ => hγ) hγ₀ hβ₀ hscore
  rw [dropCovariate_mulVec_log] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **The Pearson estimate of the nested Poisson pair converges to the dispersion `1`.** -/
theorem tendstoInMeasure_pearsonDispersion_poissonNested (hO : IsIIDSample O P) {μ : ℝ}
    (hlaw : P.map (O 0) = binaryDesignLaw w₀ w₁ ⊗ₘ
      binaryKernel (law poissonBase 1 (log μ)) (law poissonBase 1 (log μ)))
    (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0) :
    TendstoInMeasure P (pearsonDispersion exp univ (Metric.closedBall (logMeanCoef μ μ) 1) O)
      atTop (fun _ => 1) := by
  obtain ⟨⟨L, h⟩, hY2, hmean, hvar⟩ := poissonNested_hypotheses (w₀ := w₀) μ hw₀ hw₁
  exact tendstoInMeasure_pearsonDispersion hO hlaw h hY2
    (Metric.closedBall_mem_nhds _ one_pos) hmean hvar

end GLM

end CausalInference
