/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelFitInstances

/-!
# Worked examples of the asymptotic theory of the canonical fit

Numbers computed in Lean for the instances of `GeneralizedLinearModelFitInstances`, with two
groups of equal mass `w₀ = w₁ = 1/2`.

* **Poisson on a binary covariate**, group means `μ₀ = 1`, `μ₁ = 2`: the limit covariance is
  `!![2, -2; -2, 3]` (`tendstoInDistribution_canonicalFit_poissonBinary_half`). On the data
  `z = (0, 0, 1, 1)`, `y = (1, 3, 2, 6)` the fit is `(log 2, log 2)`, the log of the group
  means `2` and `4` (`eq_poissonData_fit`).
* **The misspecified Poisson fit** to Bernoulli responses of success probability `1/2` in both
  groups: the sandwich is `!![2, -2; -2, 4]` while the inverse bread is `!![4, -4; -4, 8]`
  (`glmSandwich_bernoulliBinary_half`, `inv_glmBread_bernoulliBinary_half`).
* **Gamma with an intercept only**, shape `4`, natural parameter `-1/2` (mean `2`): the limit
  variance is `1/16` (`tendstoInDistribution_canonicalFit_gammaIntercept_example`).
* **The nested pair with one degree of freedom**, common Poisson mean `2`: the nested form is
  `!![1/2, -1; -1, 2]` (`nestedForm_poissonNested_half`) and the quadratic form of the
  normalized score converges to `χ²₁` (`tendstoInDistribution_quadForm_poissonNested_half`).
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix ExpDispersion
open scoped NNReal

instance isProbabilityMeasure_binaryDesignLaw_half :
    IsProbabilityMeasure (binaryDesignLaw (1 / 2) (1 / 2)) :=
  isProbabilityMeasure_binaryDesignLaw (add_halves 1)

theorem half_ne_zero_nnreal : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num

theorem coe_half_nnreal : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num

/-! ### Poisson regression on a binary covariate -/

/-- **The Poisson limit covariance** with equal groups and means `1` and `2`. -/
theorem binaryInvMatrix_poisson_half :
    binaryInvMatrix (((1 / 2 : ℝ≥0) : ℝ) * 1)⁻¹ (((1 / 2 : ℝ≥0) : ℝ) * 2)⁻¹ =
      !![2, -2; -2, 3] := by
  rw [coe_half_nnreal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [binaryInvMatrix]

/-- **Poisson regression with equal groups and means `1` and `2`**:
`√n (β̂_n - (0, log 2)) ⇒ N(0, !![2, -2; -2, 3])`. -/
theorem tendstoInDistribution_canonicalFit_poissonBinary_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → (Fin 2 → ℝ) × ℝ}
    (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = binaryDesignLaw (1 / 2) (1 / 2) ⊗ₘ
      binaryKernel (law poissonBase 1 (log 1)) (law poissonBase 1 (log 2)))
    {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) (hβ₀ : K ∈ 𝓝 (logMeanCoef 1 2))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → Fin 2 → ℝ}
    (hY : HasLaw Y ((multivariateGaussian 0 !![2, -2; -2, 3]).map
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => √(n : ℝ) • (canonicalFit exp univ K O n ω - logMeanCoef 1 2))
      atTop Y (fun _ => P) P' := by
  rw [← binaryInvMatrix_poisson_half] at hY
  exact tendstoInDistribution_canonicalFit_poissonBinary hO hlaw half_ne_zero_nnreal
    half_ne_zero_nnreal one_pos two_pos hK hβ₀ hY

/-- Four records: `z = (0, 0, 1, 1)` and `y = (1, 3, 2, 6)`. -/
noncomputable def poissonData : Fin 4 → (Fin 2 → ℝ) × ℝ :=
  ![(binaryCovariate 0, 1), (binaryCovariate 0, 3), (binaryCovariate 1, 2),
    (binaryCovariate 1, 6)]

/-- **The Poisson fit on `poissonData` is `(log 2, log 2)`**: every maximizer of the Poisson
criterion over a `K` containing `(log 2, log 2)` equals it, the log of the group means `2` and
`4`. -/
theorem eq_poissonData_fit {K : Set (Fin 2 → ℝ)} {β : Fin 2 → ℝ}
    (hmax : IsMaxOn (fitSum exp univ K poissonData) K β) (hK : ![log 2, log 2] ∈ K) :
    β = ![log 2, log 2] := by
  have hc : ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} := by decide
  have e₀ : ∑ i ∈ ({2, 3} : Finset (Fin 4))ᶜ, (poissonData i).2 = 4 := by
    rw [hc, Finset.sum_pair (by decide)]
    norm_num [poissonData]
  have e₁ : ∑ i ∈ ({2, 3} : Finset (Fin 4)), (poissonData i).2 = 8 := by
    rw [Finset.sum_pair (by decide)]
    norm_num [poissonData]
  have n₀ : (({2, 3} : Finset (Fin 4))ᶜ.card : ℝ) = 2 := by rw [hc]; rfl
  have n₁ : (({2, 3} : Finset (Fin 4)).card : ℝ) = 2 := rfl
  have hcoef : logMeanCoef ((∑ i ∈ ({2, 3} : Finset (Fin 4))ᶜ, (poissonData i).2) /
      (({2, 3} : Finset (Fin 4))ᶜ.card : ℝ))
      ((∑ i ∈ ({2, 3} : Finset (Fin 4)), (poissonData i).2) /
        (({2, 3} : Finset (Fin 4)).card : ℝ)) = ![log 2, log 2] := by
    rw [e₀, e₁, n₀, n₁]
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    norm_num [logMeanCoef]
    rw [h4, log_mul two_ne_zero two_ne_zero]
    ring
  rw [← hcoef] at hK ⊢
  refine eq_logMeanCoef_of_isMaxOn (G := {2, 3}) (fun i => ?_) (by rw [e₀]; norm_num)
    (by rw [e₁]; norm_num) hmax hK
  fin_cases i <;> simp [poissonData]

/-! ### The misspecified Poisson fit -/

/-- **The sandwich of the misspecified Poisson fit** with equal groups and Bernoulli responses of
success probability `1/2`. -/
theorem glmSandwich_bernoulliBinary_half :
    glmSandwich (binaryDesignLaw (1 / 2) (1 / 2) ⊗ₘ
        binaryKernel (law bernoulliBase 1 0) (law bernoulliBase 1 0)) exp
        (logMeanCoef (sigmoid 0) (sigmoid 0)) = !![2, -2; -2, 4] := by
  rw [glmSandwich_bernoulliBinary half_ne_zero_nnreal half_ne_zero_nnreal, Real.sigmoid_zero,
    coe_half_nnreal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [binaryInvMatrix]

/-- **The inverse bread of the misspecified Poisson fit**, the covariance the Poisson model
assigns, is `!![4, -4; -4, 8]`, twice the sandwich in the first entry. -/
theorem inv_glmBread_bernoulliBinary_half :
    (glmBread (binaryDesignLaw (1 / 2) (1 / 2) ⊗ₘ
        binaryKernel (law bernoulliBase 1 0) (law bernoulliBase 1 0)) exp
        (logMeanCoef (sigmoid 0) (sigmoid 0)))⁻¹ = !![4, -4; -4, 8] := by
  rw [inv_glmBread_bernoulliBinary half_ne_zero_nnreal half_ne_zero_nnreal, Real.sigmoid_zero,
    coe_half_nnreal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [binaryInvMatrix]

/-! ### Gamma regression with an intercept only -/

/-- **Gamma regression with an intercept only**, shape `4` and natural parameter `-1/2`, mean
`2`: `√n (θ̂_n + 1/2) ⇒ N(0, 1/16)`. -/
theorem tendstoInDistribution_canonicalFit_gammaIntercept_example {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → (Fin 1 → ℝ) × ℝ}
    (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) =
      Measure.dirac interceptCovariate ⊗ₘ Kernel.const _ (law (gammaBase 4) 4⁻¹ (-1 / 2)))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → Fin 1 → ℝ}
    (hY : HasLaw Y ((multivariateGaussian 0 (Matrix.of fun _ _ => 1 / 16)).map
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 1 => ℝ)) P') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      (canonicalFit gammaCumulant (Iio 0) (gammaInterceptSet (-1 / 2)) O n ω - fun _ => -1 / 2))
      atTop Y (fun _ => P) P' := by
  have e : (Matrix.of fun _ _ => (-1 / 2 : ℝ) ^ 2 / 4 : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.of fun _ _ => 1 / 16 := by
    ext i j
    norm_num
  rw [← e] at hY
  exact tendstoInDistribution_canonicalFit_gammaIntercept hO (by norm_num) (by norm_num) hlaw hY

/-! ### The nested pair with one degree of freedom -/

/-- **The nested form with equal groups and common Poisson mean `2`** is `!![1/2, -1; -1, 2]`. -/
theorem nestedForm_poissonNested_half :
    nestedForm (binaryMatrix (((1 / 2 : ℝ≥0) : ℝ) * 2) (((1 / 2 : ℝ≥0) : ℝ) * 2))
      dropCovariate = !![1 / 2, -1; -1, 2] := by
  have h : ((1 / 2 : ℝ≥0) : ℝ) * 2 = 1 := by norm_num
  rw [h, nestedForm_binaryMatrix one_ne_zero one_ne_zero (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- **The chi-squared limit with one degree of freedom**, equal groups and common Poisson mean
`2`: the quadratic form `Zₙᵀ !![1/2, -1; -1, 2] Zₙ` of the normalized score at `(log 2, 0)`
converges to `χ²₁`. -/
theorem tendstoInDistribution_quadForm_poissonNested_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → (Fin 2 → ℝ) × ℝ}
    (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = binaryDesignLaw (1 / 2) (1 / 2) ⊗ₘ
      binaryKernel (law poissonBase 1 (log 2)) (law poissonBase 1 (log 2)))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquared 1) P') :
    TendstoInDistribution (fun (n : ℕ) ω => quadForm !![1 / 2, -1; -1, 2]
        (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          glmEstFun exp (O i ω) (WithLp.toLp 2 (logMeanCoef 2 2)))))
      atTop W (fun _ => P) P' := by
  rw [← nestedForm_poissonNested_half]
  exact tendstoInDistribution_quadForm_poissonNested hO two_pos hlaw half_ne_zero_nnreal
    half_ne_zero_nnreal hW

end GLM

end CausalInference
