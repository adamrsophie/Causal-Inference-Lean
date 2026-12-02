/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelFitDeviance
public import CausalInference.Estimation.ExponentialDispersionInstances
public import CausalInference.Estimation.ExponentialDispersionInstancesCount

/-!
# Instances of the asymptotic theory of the canonical fit

The general results on the canonical maximum likelihood fit with random design are applied to
concrete laws, with every hypothesis discharged.

* **An intercept and one binary covariate.** The covariate is `x = (1, z)` with `z ∈ {0, 1}`,
  taking the value `z = g` with probability `w_g > 0`, and the response given `z = g` has law
  `m_g`. For any cumulant function on the whole line the bread is `binaryMatrix` and the
  sandwich is `binaryInvMatrix` with explicit entries (`glmSandwich_binary`), and
  `√n (β̂ - β₀) ⇒ N(0, A⁻¹ B A⁻¹)` (`tendstoInDistribution_canonicalFit_binary`).
* **Poisson regression on a binary covariate.** With Poisson responses of means `μ₀, μ₁`, the
  sample fit is the log of the group means (`eq_logMeanCoef_of_isMaxOn`,
  `canonicalFit_poisson_eq_logMeanCoef`) and
  `√n (β̂ - β₀) ⇒ N(0, V)` with `V₀₀ = 1 / (w₀ μ₀)`, `V₀₁ = -1 / (w₀ μ₀)` and
  `V₁₁ = 1 / (w₀ μ₀) + 1 / (w₁ μ₁)` (`tendstoInDistribution_canonicalFit_poissonBinary`).
* **A misspecified Poisson fit.** With Bernoulli responses of means `σ₀, σ₁` the Poisson
  working model has the correct mean, but the sandwich has entries `(1 - σ_g) / (w_g σ_g)` in
  place of the `1 / (w_g σ_g)` of the inverse bread (`glmSandwich_bernoulliBinary`,
  `glmSandwich_bernoulliBinary_ne`).
* **Gamma regression with an intercept only.** With gamma responses of shape `k` and natural
  parameter `θ₀ < 0`, on the natural parameter set `θ < 0`, `√n (θ̂ - θ₀) ⇒ N(0, θ₀² / k)`
  (`tendstoInDistribution_canonicalFit_gammaIntercept`).
* **A nested pair with one degree of freedom.** Dropping the binary covariate of the Poisson
  model, the nested quadratic form of the normalized score converges to `χ²₁` under the
  smaller model (`tendstoInDistribution_quadForm_poissonNested`).

## References

* L. Fahrmeir and H. Kaufmann (1985), *Consistency and asymptotic normality of the maximum
  likelihood estimator in generalized linear models*, Annals of Statistics 13.
* P. McCullagh and J. A. Nelder (1989), *Generalized Linear Models*, second edition.
* H. White (1982), *Maximum likelihood estimation of misspecified models*, Econometrica 50.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix ExpDispersion
open scoped NNReal ENNReal

/-! ### Records built from a covariate law and a response kernel -/

section CompProd

variable {κ : Type*} [Fintype κ] {Θ L : Set ℝ} {b : ℝ → ℝ} {K : Set (κ → ℝ)}
  {R : Measure (κ → ℝ)} {η : Kernel (κ → ℝ) ℝ} [IsMarkovKernel η]

omit [Fintype κ] in
/-- A property of almost every covariate holds for almost every record. -/
theorem ae_fst_compProd [IsFiniteMeasure R] {p : (κ → ℝ) → Prop} (h : ∀ᵐ x ∂R, p x) :
    ∀ᵐ q ∂(R ⊗ₘ η), p q.1 := by
  refine ae_of_ae_map measurable_fst.aemeasurable ?_
  rw [← Measure.fst, Measure.fst_compProd]
  exact h

omit [Fintype κ] in
/-- **The response is square integrable** when the conditional second moments are integrable
and bounded. -/
theorem memLp_snd_compProd [IsFiniteMeasure R]
    (hint : ∀ x, Integrable (fun y : ℝ => y ^ 2) (η x)) {C : ℝ}
    (hC : ∀ x, ∫ y, y ^ 2 ∂(η x) ≤ C) :
    MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (R ⊗ₘ η) := by
  refine (memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).2 ?_
  have hm : StronglyMeasurable fun q : (κ → ℝ) × ℝ => q.2 ^ 2 :=
    (measurable_snd.pow_const 2).stronglyMeasurable
  refine (Measure.integrable_compProd_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ hint, ?_⟩
  refine (integrable_const C).mono' hm.norm.integral_kernel_prod_right'.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun y => ?_)) (hC x)
  simp only [norm_pow, Real.norm_eq_abs, sq_abs]

/-- **The bread of a record law built from a kernel** only involves the covariate law. -/
theorem glmBread_compProd [IsProbabilityMeasure R] (h : FitRegular (R ⊗ₘ η) b Θ K L)
    {β : κ → ℝ} (hβ : β ∈ K) :
    glmBread (R ⊗ₘ η) b β =
      Matrix.of fun i j => ∫ x, deriv (deriv b) (x ⬝ᵥ β) * x i * x j ∂R := by
  ext i j
  exact integral_compProd_fst (g := fun x => deriv (deriv b) (x ⬝ᵥ β) * x i * x j)
    (h.integrable_breadEntry hβ i j)

/-- **The meat of a record law built from a kernel**: the conditional second moments of the
residual weight the covariate products. -/
theorem glmMeat_compProd [IsProbabilityMeasure R] (h : FitRegular (R ⊗ₘ η) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (R ⊗ₘ η)) {β : κ → ℝ} (hβ : β ∈ K) :
    glmMeat (R ⊗ₘ η) b β = Matrix.of fun i j =>
      ∫ x, (∫ y, (y - deriv b (x ⬝ᵥ β)) ^ 2 ∂(η x)) * x i * x j ∂R := by
  ext i j
  simp only [glmMeat, Matrix.of_apply]
  rw [Measure.integral_compProd (h.integrable_meatEntry hY2 hβ i j)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [integral_mul_const, integral_mul_const]

end CompProd

/-! ### An intercept and one binary covariate -/

section Binary

/-- The covariate `(1, z)` of a model with an intercept and one covariate `z`. -/
def binaryCovariate (z : ℝ) : Fin 2 → ℝ := ![1, z]

theorem binaryCovariate_dotProduct (z : ℝ) (β : Fin 2 → ℝ) :
    binaryCovariate z ⬝ᵥ β = β 0 + z * β 1 := by
  simp [binaryCovariate, dotProduct, Fin.sum_univ_two]

/-- The **law of the covariate** `(1, z)` with `z = 0` of mass `w₀` and `z = 1` of mass `w₁`. -/
noncomputable def binaryDesignLaw (w₀ w₁ : ℝ≥0) : Measure (Fin 2 → ℝ) :=
  w₀ • Measure.dirac (binaryCovariate 0) + w₁ • Measure.dirac (binaryCovariate 1)

theorem isProbabilityMeasure_binaryDesignLaw {w₀ w₁ : ℝ≥0} (hw : w₀ + w₁ = 1) :
    IsProbabilityMeasure (binaryDesignLaw w₀ w₁) := by
  constructor
  simp [binaryDesignLaw, ← ENNReal.coe_add, hw]

open Classical in
/-- The **response kernel** of the binary covariate: the response has law `m₁` when `z = 1` and
`m₀` otherwise. -/
noncomputable def binaryKernel (m₀ m₁ : Measure ℝ) : Kernel (Fin 2 → ℝ) ℝ :=
  Kernel.piecewise (s := {x | x 1 = 1})
    (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)
    (Kernel.const _ m₁) (Kernel.const _ m₀)

instance (m₀ m₁ : Measure ℝ) [IsProbabilityMeasure m₀] [IsProbabilityMeasure m₁] :
    IsMarkovKernel (binaryKernel m₀ m₁) := by
  unfold binaryKernel
  infer_instance

theorem binaryKernel_apply (m₀ m₁ : Measure ℝ) (x : Fin 2 → ℝ) :
    binaryKernel m₀ m₁ x = if x 1 = 1 then m₁ else m₀ := by
  simp [binaryKernel, Kernel.piecewise_apply]

theorem binaryKernel_zero (m₀ m₁ : Measure ℝ) : binaryKernel m₀ m₁ (binaryCovariate 0) = m₀ := by
  simp [binaryKernel_apply, binaryCovariate]

theorem binaryKernel_one (m₀ m₁ : Measure ℝ) : binaryKernel m₀ m₁ (binaryCovariate 1) = m₁ := by
  simp [binaryKernel_apply, binaryCovariate]

variable {w₀ w₁ : ℝ≥0}

instance : IsFiniteMeasure (binaryDesignLaw w₀ w₁) := by
  unfold binaryDesignLaw
  infer_instance

/-- **The integral over the binary covariate law** is the weighted sum of the two values. -/
theorem integral_binaryDesignLaw (g : (Fin 2 → ℝ) → ℝ) :
    ∫ x, g x ∂binaryDesignLaw w₀ w₁ = w₀ * g (binaryCovariate 0) + w₁ * g (binaryCovariate 1) := by
  rw [binaryDesignLaw, integral_add_measure
    ((integrable_dirac (by simp)).smul_measure_nnreal)
    ((integrable_dirac (by simp)).smul_measure_nnreal), integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  simp [NNReal.smul_def]

theorem ae_binaryDesignLaw {p : (Fin 2 → ℝ) → Prop} (h₀ : p (binaryCovariate 0))
    (h₁ : p (binaryCovariate 1)) : ∀ᵐ x ∂binaryDesignLaw w₀ w₁, p x := by
  rw [binaryDesignLaw, ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩
  · rw [ae_dirac_eq]; exact Filter.eventually_pure.2 h₀
  · rw [ae_dirac_eq]; exact Filter.eventually_pure.2 h₁

theorem of_ae_binaryDesignLaw (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0) {p : (Fin 2 → ℝ) → Prop}
    (h : ∀ᵐ x ∂binaryDesignLaw w₀ w₁, p x) : p (binaryCovariate 0) ∧ p (binaryCovariate 1) := by
  rw [binaryDesignLaw, ae_add_measure_iff, Measure.ae_smul_measure_iff hw₀,
    Measure.ae_smul_measure_iff hw₁,
    ae_dirac_eq, ae_dirac_eq] at h
  exact ⟨Filter.eventually_pure.1 h.1, Filter.eventually_pure.1 h.2⟩

/-- The matrix `a₀ e₀ e₀ᵀ + a₁ e₁ e₁ᵀ` with `e_g = (1, g)`. -/
def binaryMatrix (a₀ a₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a₀ + a₁, a₁; a₁, a₁]

/-- The matrix `!![c₀, -c₀; -c₀, c₀ + c₁]`, the inverse of `binaryMatrix c₀⁻¹ c₁⁻¹`. -/
def binaryInvMatrix (c₀ c₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![c₀, -c₀; -c₀, c₀ + c₁]

theorem binaryMatrix_mul_binaryInvMatrix {a₀ a₁ : ℝ} (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) :
    binaryMatrix a₀ a₁ * binaryInvMatrix a₀⁻¹ a₁⁻¹ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binaryMatrix, binaryInvMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem binaryMatrix_inv {a₀ a₁ : ℝ} (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) :
    (binaryMatrix a₀ a₁)⁻¹ = binaryInvMatrix a₀⁻¹ a₁⁻¹ :=
  Matrix.inv_eq_right_inv (binaryMatrix_mul_binaryInvMatrix ha₀ ha₁)

theorem binaryInvMatrix_mul_binaryMatrix_mul (c₀ c₁ v₀ v₁ : ℝ) :
    binaryInvMatrix c₀ c₁ * binaryMatrix v₀ v₁ * binaryInvMatrix c₀ c₁ =
      binaryInvMatrix (c₀ ^ 2 * v₀) (c₁ ^ 2 * v₁) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binaryMatrix, binaryInvMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

variable {m₀ m₁ : Measure ℝ} [IsProbabilityMeasure m₀] [IsProbabilityMeasure m₁]
  {b : ℝ → ℝ} {Θ L : Set ℝ} {K : Set (Fin 2 → ℝ)}

/-- The response of the binary covariate model is square integrable. -/
theorem memLp_binary (hm₀ : MemLp id 2 m₀) (hm₁ : MemLp id 2 m₁) :
    MemLp (fun q : (Fin 2 → ℝ) × ℝ => q.2) 2 (binaryDesignLaw w₀ w₁ ⊗ₘ binaryKernel m₀ m₁) :=
  memLp_snd_compProd (fun x => by
      rw [binaryKernel_apply]
      split_ifs
      · exact hm₁.integrable_sq
      · exact hm₀.integrable_sq)
    (C := max (∫ y, y ^ 2 ∂m₀) (∫ y, y ^ 2 ∂m₁)) fun x => by
      rw [binaryKernel_apply]
      split_ifs
      · exact le_max_right _ _
      · exact le_max_left _ _

/-- **Regularity of the binary covariate model** on the whole line: a cumulant function on `ℝ`,
a compact `K`, positive weights and square integrable responses. -/
theorem fitRegular_binary (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0) (hb : IsCumulantFunction univ b)
    (hK : IsCompact K) (hm₀ : MemLp id 2 m₀) (hm₁ : MemLp id 2 m₁) :
    ∃ L, FitRegular (binaryDesignLaw w₀ w₁ ⊗ₘ binaryKernel m₀ m₁) b univ K L := by
  have hY2 := memLp_binary (w₀ := w₀) (w₁ := w₁) hm₀ hm₁
  suffices ∃ R, FitRegular (binaryDesignLaw w₀ w₁ ⊗ₘ binaryKernel m₀ m₁) b univ K
      (Icc (-R) R) from this.elim fun _ h => ⟨_, h⟩
  refine FitRegular.of_univ hb hK (B := 1)
    (ae_fst_compProd (p := fun x => ∀ j, |x j| ≤ 1) (ae_binaryDesignLaw ?_ ?_))
    (hY2.integrable one_le_two) fun v hv => ?_
  · intro j; fin_cases j <;> simp [binaryCovariate]
  · intro j; fin_cases j <;> simp [binaryCovariate]
  obtain ⟨h₀, h₁⟩ := of_ae_binaryDesignLaw hw₀ hw₁ (Measure.ae_ae_of_ae_compProd hv)
  obtain ⟨_, e₀⟩ := h₀.exists
  obtain ⟨_, e₁⟩ := h₁.exists
  simp only [binaryCovariate_dotProduct] at e₀ e₁
  funext j
  fin_cases j
  · simpa using e₀
  · simp only [zero_mul, add_zero] at e₀
    simpa [e₀] using e₁

end Binary

/-! ### The canonical fit on the binary covariate -/

section BinaryFit

variable {w₀ w₁ : ℝ≥0} [IsProbabilityMeasure (binaryDesignLaw w₀ w₁)]
  {m₀ m₁ : Measure ℝ} [IsProbabilityMeasure m₀] [IsProbabilityMeasure m₁]
  {b : ℝ → ℝ} {Θ L : Set ℝ} {K : Set (Fin 2 → ℝ)}

/-- **The bread on the binary covariate** is `binaryMatrix (w₀ b''(β₀)) (w₁ b''(β₀ + β₁))`. -/
theorem glmBread_binary (h : FitRegular (binaryDesignLaw w₀ w₁ ⊗ₘ binaryKernel m₀ m₁) b Θ K L)
    {β : Fin 2 → ℝ} (hβ : β ∈ K) :
    glmBread (binaryDesignLaw w₀ w₁ ⊗ₘ binaryKernel m₀ m₁) b β =
      binaryMatrix (w₀ * deriv (deriv b) (β 0)) (w₁ * deriv (deriv b) (β 0 + β 1)) := by
  rw [glmBread_compProd h hβ]
  ext i j
  rw [Matrix.of_apply, integral_binaryDesignLaw]
  simp only [binaryCovariate_dotProduct]
  fin_cases i <;> fin_cases j <;> simp [binaryMatrix, binaryCovariate]

/-- **The meat on the binary covariate** weights the two covariates by the second moments of the
residuals of the two groups. -/
theorem glmMeat_binary (h : FitRegular (binaryDesignLaw w₀ w₁ ⊗ₘ binaryKernel m₀ m₁) b Θ K L)
    (hY2 : MemLp (fun q : (Fin 2 → ℝ) × ℝ => q.2) 2 (binaryDesignLaw w₀ w₁ ⊗ₘ binaryKernel m₀ m₁))
    {β : Fin 2 → ℝ} (hβ : β ∈ K) :
    glmMeat (binaryDesignLaw w₀ w₁ ⊗ₘ binaryKernel m₀ m₁) b β =
      binaryMatrix (w₀ * ∫ y, (y - deriv b (β 0)) ^ 2 ∂m₀)
        (w₁ * ∫ y, (y - deriv b (β 0 + β 1)) ^ 2 ∂m₁) := by
  rw [glmMeat_compProd h hY2 hβ]
  ext i j
  rw [Matrix.of_apply, integral_binaryDesignLaw]
  simp only [binaryKernel_zero, binaryKernel_one, binaryCovariate_dotProduct]
  fin_cases i <;> fin_cases j <;> simp [binaryMatrix, binaryCovariate]

/-- **The sandwich on the binary covariate**: with `a_g = b''` and `v_g` the second moment of the
residual in group `g`, `A⁻¹ B A⁻¹ = binaryInvMatrix (v₀ / (w₀ a₀²)) (v₁ / (w₁ a₁²))`. -/
theorem glmSandwich_binary (h : FitRegular (binaryDesignLaw w₀ w₁ ⊗ₘ binaryKernel m₀ m₁) b Θ K L)
    (hY2 : MemLp (fun q : (Fin 2 → ℝ) × ℝ => q.2) 2 (binaryDesignLaw w₀ w₁ ⊗ₘ binaryKernel m₀ m₁))
    {β : Fin 2 → ℝ} (hβ : β ∈ K) (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0)
    (ha₀ : deriv (deriv b) (β 0) ≠ 0) (ha₁ : deriv (deriv b) (β 0 + β 1) ≠ 0) :
    glmSandwich (binaryDesignLaw w₀ w₁ ⊗ₘ binaryKernel m₀ m₁) b β =
      binaryInvMatrix ((∫ y, (y - deriv b (β 0)) ^ 2 ∂m₀) / (w₀ * deriv (deriv b) (β 0) ^ 2))
        ((∫ y, (y - deriv b (β 0 + β 1)) ^ 2 ∂m₁) /
          (w₁ * deriv (deriv b) (β 0 + β 1) ^ 2)) := by
  have hw₀' : (w₀ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hw₀
  have hw₁' : (w₁ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hw₁
  rw [glmSandwich, glmBread_binary h hβ, glmMeat_binary h hY2 hβ,
    binaryMatrix_inv (mul_ne_zero hw₀' ha₀) (mul_ne_zero hw₁' ha₁),
    binaryInvMatrix_mul_binaryMatrix_mul]
  congr 1 <;> field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → (Fin 2 → ℝ) × ℝ}

/-- **Asymptotic normality on the binary covariate.** For an i.i.d. sample with the law of the
binary covariate model, a cumulant function on the whole line, a compact `K` with `β₀` in its
interior, square integrable responses with means `b'(β₀₀)` and `b'(β₀₀ + β₀₁)` in the two
groups, `√n (β̂_n - β₀) ⇒ N(0, binaryInvMatrix c₀ c₁)` with `c_g = v_g / (w_g b''²)`, where
`v_g` is the second moment of the residual in group `g` and `b''` is taken at the linear
predictor of group `g`. -/
theorem tendstoInDistribution_canonicalFit_binary (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = binaryDesignLaw w₀ w₁ ⊗ₘ binaryKernel m₀ m₁) (hw₀ : w₀ ≠ 0)
    (hw₁ : w₁ ≠ 0) (hb : IsCumulantFunction univ b) (hK : IsCompact K) (hm₀ : MemLp id 2 m₀)
    (hm₁ : MemLp id 2 m₁) {β₀ : Fin 2 → ℝ} (hβ₀ : K ∈ 𝓝 β₀)
    (hmean₀ : ∫ y, y ∂m₀ = deriv b (β₀ 0)) (hmean₁ : ∫ y, y ∂m₁ = deriv b (β₀ 0 + β₀ 1))
    {c₀ c₁ : ℝ}
    (hc₀ : ∫ y, (y - deriv b (β₀ 0)) ^ 2 ∂m₀ = c₀ * (w₀ * deriv (deriv b) (β₀ 0) ^ 2))
    (hc₁ : ∫ y, (y - deriv b (β₀ 0 + β₀ 1)) ^ 2 ∂m₁ =
      c₁ * (w₁ * deriv (deriv b) (β₀ 0 + β₀ 1) ^ 2))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → Fin 2 → ℝ}
    (hY : HasLaw Y ((multivariateGaussian 0 (binaryInvMatrix c₀ c₁)).map
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ)) P') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (canonicalFit b univ K O n ω - β₀))
      atTop Y (fun _ => P) P' := by
  obtain ⟨L, h⟩ := fitRegular_binary (K := K) hw₀ hw₁ hb hK hm₀ hm₁
  have hY2 := memLp_binary (w₀ := w₀) (w₁ := w₁) hm₀ hm₁
  have hβK : β₀ ∈ K := mem_of_mem_nhds hβ₀
  have hmean : ∀ᵐ x ∂binaryDesignLaw w₀ w₁,
      ∫ y, y ∂(binaryKernel m₀ m₁ x) = deriv b (x ⬝ᵥ β₀) :=
    ae_binaryDesignLaw (by rw [binaryKernel_zero, binaryCovariate_dotProduct, hmean₀]; simp)
      (by rw [binaryKernel_one, binaryCovariate_dotProduct, hmean₁]; simp)
  have hscore := popScore_compProd_eq_zero h hβK hmean
  have ha₀ := (hb.deriv_deriv_pos _ (mem_univ (β₀ 0))).ne'
  have ha₁ := (hb.deriv_deriv_pos _ (mem_univ (β₀ 0 + β₀ 1))).ne'
  have hS := glmSandwich_binary h hY2 hβK hw₀ hw₁ ha₀ ha₁
  rw [hc₀, hc₁,
    mul_div_cancel_right₀ _ (mul_ne_zero (NNReal.coe_ne_zero.2 hw₀) (pow_ne_zero 2 ha₀)),
    mul_div_cancel_right₀ _ (mul_ne_zero (NNReal.coe_ne_zero.2 hw₁) (pow_ne_zero 2 ha₁))] at hS
  rw [← hS, ← hlaw] at hY
  rw [← hlaw] at h hY2 hscore
  exact tendstoInDistribution_canonicalFit hO h hY2 hβ₀ hscore hY

end BinaryFit

/-! ### Poisson regression on a binary covariate -/

section Poisson

instance isProbabilityMeasure_law_poissonBase (θ : ℝ) :
    IsProbabilityMeasure (law poissonBase 1 θ) := by
  refine isProbabilityMeasure_law (fun h => ?_) (by rw [natParamSet_poissonBase]; exact mem_univ θ)
  have := mgf_id_poissonBase 0
  rw [h, mgf_zero_measure] at this
  simp only [Pi.zero_apply, exp_zero] at this
  exact (exp_pos 1).ne this

/-- The **variance of the Poisson member** with natural parameter `θ` is its mean `e^θ`. -/
theorem integral_sub_sq_law_poissonBase (θ : ℝ) :
    ∫ y, (y - exp θ) ^ 2 ∂law poissonBase 1 θ = exp θ := by
  have h := integral_law_sub_sq one_ne_zero (ν₀ := poissonBase)
    (by rw [natParamSet_poissonBase]; exact mem_univ θ)
  rwa [cumulant_poissonBase, Real.deriv_exp, Real.deriv_exp, one_mul] at h

theorem memLp_id_law_poissonBase (θ : ℝ) : MemLp id 2 (law poissonBase 1 θ) :=
  memLp_id_law (by rw [natParamSet_poissonBase]; exact mem_univ θ) 2

/-- The **log linear coefficient** `(log μ₀, log μ₁ - log μ₀)` of two group means. -/
noncomputable def logMeanCoef (μ₀ μ₁ : ℝ) : Fin 2 → ℝ := ![log μ₀, log μ₁ - log μ₀]

@[simp] theorem logMeanCoef_zero (μ₀ μ₁ : ℝ) : logMeanCoef μ₀ μ₁ 0 = log μ₀ := rfl

@[simp] theorem logMeanCoef_add (μ₀ μ₁ : ℝ) :
    logMeanCoef μ₀ μ₁ 0 + logMeanCoef μ₀ μ₁ 1 = log μ₁ := by
  simp [logMeanCoef]

variable {w₀ w₁ : ℝ≥0} [IsProbabilityMeasure (binaryDesignLaw w₀ w₁)] {K : Set (Fin 2 → ℝ)}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → (Fin 2 → ℝ) × ℝ}

/-- **Asymptotic normality of Poisson regression on a binary covariate.** With Poisson responses
of means `μ₀, μ₁ > 0` in the two groups of masses `w₀, w₁ > 0`, the canonical fit satisfies
`√n (β̂_n - (log μ₀, log μ₁ - log μ₀)) ⇒ N(0, V)` with
`V = !![1 / (w₀ μ₀), -1 / (w₀ μ₀); -1 / (w₀ μ₀), 1 / (w₀ μ₀) + 1 / (w₁ μ₁)]`. -/
theorem tendstoInDistribution_canonicalFit_poissonBinary (hO : IsIIDSample O P) {μ₀ μ₁ : ℝ}
    (hlaw : P.map (O 0) = binaryDesignLaw w₀ w₁ ⊗ₘ
      binaryKernel (law poissonBase 1 (log μ₀)) (law poissonBase 1 (log μ₁)))
    (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hK : IsCompact K)
    (hβ₀ : K ∈ 𝓝 (logMeanCoef μ₀ μ₁))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → Fin 2 → ℝ}
    (hY : HasLaw Y ((multivariateGaussian 0 (binaryInvMatrix (w₀ * μ₀)⁻¹ (w₁ * μ₁)⁻¹)).map
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => √(n : ℝ) • (canonicalFit exp univ K O n ω - logMeanCoef μ₀ μ₁))
      atTop Y (fun _ => P) P' := by
  have hw₀' : (w₀ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hw₀
  have hw₁' : (w₁ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hw₁
  refine tendstoInDistribution_canonicalFit_binary hO hlaw hw₀ hw₁ isCumulantFunction_poisson hK
    (memLp_id_law_poissonBase _) (memLp_id_law_poissonBase _) hβ₀ ?_ ?_ ?_ ?_ hY
  · rw [integral_law_poissonBase, Real.deriv_exp, logMeanCoef_zero]
  · rw [integral_law_poissonBase, Real.deriv_exp, logMeanCoef_add]
  · rw [logMeanCoef_zero, Real.deriv_exp, Real.deriv_exp, integral_sub_sq_law_poissonBase,
      exp_log hμ₀]
    field_simp
  · rw [logMeanCoef_add, Real.deriv_exp, Real.deriv_exp, integral_sub_sq_law_poissonBase,
      exp_log hμ₁]
    field_simp

/-- **The Poisson fit is the log of the group means.** If the covariate of record `i` is
`(1, 1)` for `i ∈ G` and `(1, 0)` otherwise, and both groups have a positive response total,
then every maximizer over `K` of the Poisson criterion is `(log ȳ₀, log ȳ₁ - log ȳ₀)` with
`ȳ_g` the mean response of group `g`, provided this coefficient lies in `K`. -/
theorem eq_logMeanCoef_of_isMaxOn {n : ℕ} {x : Fin n → (Fin 2 → ℝ) × ℝ} {G : Finset (Fin n)}
    (hx : ∀ i, (x i).1 = binaryCovariate (if i ∈ G then 1 else 0))
    (h₀ : 0 < ∑ i ∈ Gᶜ, (x i).2) (h₁ : 0 < ∑ i ∈ G, (x i).2) {K : Set (Fin 2 → ℝ)}
    {β : Fin 2 → ℝ} (hmax : IsMaxOn (fitSum exp univ K x) K β)
    (hK : logMeanCoef ((∑ i ∈ Gᶜ, (x i).2) / Gᶜ.card) ((∑ i ∈ G, (x i).2) / G.card) ∈ K) :
    β = logMeanCoef ((∑ i ∈ Gᶜ, (x i).2) / Gᶜ.card) ((∑ i ∈ G, (x i).2) / G.card) := by
  set β' := logMeanCoef ((∑ i ∈ Gᶜ, (x i).2) / Gᶜ.card) ((∑ i ∈ G, (x i).2) / G.card)
  obtain ⟨i₀, hi₀⟩ := Finset.nonempty_of_sum_ne_zero h₀.ne'
  obtain ⟨i₁, hi₁⟩ := Finset.nonempty_of_sum_ne_zero h₁.ne'
  have hN₀ : (Gᶜ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hi₀)
  have hN₁ : (G.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hi₁)
  have hy₀ : 0 < (∑ i ∈ Gᶜ, (x i).2) / Gᶜ.card := div_pos h₀ (by positivity)
  have hy₁ : 0 < (∑ i ∈ G, (x i).2) / G.card := div_pos h₁ (by positivity)
  have hx₀ : ∀ i ∈ Gᶜ, (x i).1 = binaryCovariate 0 := fun i hi => by
    simp [hx i, Finset.mem_compl.1 hi]
  have hx₁ : ∀ i ∈ G, (x i).1 = binaryCovariate 1 := fun i hi => by simp [hx i, hi]
  have hβ'₀ : β' 0 = log ((∑ i ∈ Gᶜ, (x i).2) / Gᶜ.card) := rfl
  have hβ'₁ : β' 0 + β' 1 = log ((∑ i ∈ G, (x i).2) / G.card) := logMeanCoef_add _ _
  have hroot : ∀ j, ∑ i, (x i).1 j * ((x i).2 - deriv exp ((x i).1 ⬝ᵥ β')) = 0 := by
    intro j
    rw [Real.deriv_exp, ← Finset.sum_add_sum_compl G]
    have e₁ : ∑ i ∈ G, (x i).1 j * ((x i).2 - exp ((x i).1 ⬝ᵥ β')) =
        binaryCovariate 1 j * ∑ i ∈ G, ((x i).2 - (∑ i ∈ G, (x i).2) / G.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hx₁ i hi, binaryCovariate_dotProduct, one_mul, hβ'₁, exp_log hy₁]
    have e₀ : ∑ i ∈ Gᶜ, (x i).1 j * ((x i).2 - exp ((x i).1 ⬝ᵥ β')) =
        binaryCovariate 0 j * ∑ i ∈ Gᶜ, ((x i).2 - (∑ i ∈ Gᶜ, (x i).2) / Gᶜ.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hx₀ i hi, binaryCovariate_dotProduct, zero_mul, add_zero, hβ'₀, exp_log hy₀]
    rw [e₀, e₁, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_div_cancel₀ _ hN₀,
      mul_div_cancel₀ _ hN₁]
    simp
  have hadm : ∀ i, (x i).1 ∈ admissibleCovariates K univ := fun i => by
    rw [admissibleCovariates_univ]
    trivial
  have hsum := fitSum_sub_fitSum_eq_sum_bregman (b := exp) hadm hroot β
  have hle := isMaxOn_iff.1 hmax β' hK
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ bregman exp ((x i).1 ⬝ᵥ β) ((x i).1 ⬝ᵥ β') :=
    fun i _ => bregman_nonneg isCumulantFunction_poisson (mem_univ _) (mem_univ _)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
    (le_antisymm (by linarith) (Finset.sum_nonneg hnn))
  have heq : ∀ i, (x i).1 ⬝ᵥ β = (x i).1 ⬝ᵥ β' := fun i =>
    (bregman_eq_zero_iff isCumulantFunction_poisson (mem_univ _) (mem_univ _)).1
      (hzero i (Finset.mem_univ i))
  have e₀ := heq i₀
  have e₁ := heq i₁
  rw [hx₀ i₀ hi₀, binaryCovariate_dotProduct, binaryCovariate_dotProduct] at e₀
  rw [hx₁ i₁ hi₁, binaryCovariate_dotProduct, binaryCovariate_dotProduct] at e₁
  funext j
  fin_cases j
  · simpa using e₀
  · simp only [zero_mul, add_zero, one_mul] at e₀ e₁
    simp only [Fin.mk_one, Fin.isValue]
    linarith

/-- **The canonical Poisson fit is the log of the group means** at every sample point where both
groups of the first `n` records have a positive response total and the log of the group means
lies in the compact `K`. -/
theorem canonicalFit_poisson_eq_logMeanCoef {Ω : Type*} {K : Set (Fin 2 → ℝ)} (hK : IsCompact K)
    (O : ℕ → Ω → (Fin 2 → ℝ) × ℝ) (n : ℕ) (ω : Ω) {G : Finset (Fin n)}
    (hx : ∀ i : Fin n, (O i ω).1 = binaryCovariate (if i ∈ G then 1 else 0))
    (h₀ : 0 < ∑ i ∈ Gᶜ, (O i ω).2) (h₁ : 0 < ∑ i ∈ G, (O i ω).2)
    (hβ : logMeanCoef ((∑ i ∈ Gᶜ, (O i ω).2) / Gᶜ.card) ((∑ i ∈ G, (O i ω).2) / G.card) ∈ K) :
    canonicalFit exp univ K O n ω =
      logMeanCoef ((∑ i ∈ Gᶜ, (O i ω).2) / Gᶜ.card) ((∑ i ∈ G, (O i ω).2) / G.card) :=
  have hm := canonicalFit_mem_isMaxOn isCumulantFunction_poisson hK ⟨_, hβ⟩ O n ω
  eq_logMeanCoef_of_isMaxOn (x := fun i : Fin n => O i ω) hx h₀ h₁ hm.2 hβ

end Poisson

/-! ### A misspecified Poisson fit: Bernoulli responses -/

section Misspecified

instance isProbabilityMeasure_law_bernoulliBase (θ : ℝ) :
    IsProbabilityMeasure (law bernoulliBase 1 θ) :=
  isProbabilityMeasure_law bernoulliBase_ne_zero
    (by rw [natParamSet_bernoulliBase]; exact mem_univ θ)

/-- The **variance of the Bernoulli member** with natural parameter `θ` is `σ(θ) (1 - σ(θ))`. -/
theorem integral_sub_sq_law_bernoulliBase (θ : ℝ) :
    ∫ y, (y - sigmoid θ) ^ 2 ∂law bernoulliBase 1 θ = sigmoid θ * (1 - sigmoid θ) := by
  have h := integral_law_sub_sq one_ne_zero (ν₀ := bernoulliBase)
    (by rw [natParamSet_bernoulliBase]; exact mem_univ θ)
  rwa [cumulant_bernoulliBase, deriv_deriv_bernoulliCumulant, deriv_bernoulliCumulant,
    one_mul] at h

theorem memLp_id_law_bernoulliBase (θ : ℝ) : MemLp id 2 (law bernoulliBase 1 θ) :=
  memLp_id_law (by rw [natParamSet_bernoulliBase]; exact mem_univ θ) 2

variable {w₀ w₁ : ℝ≥0} [IsProbabilityMeasure (binaryDesignLaw w₀ w₁)]

/-- **The sandwich of the Poisson fit to Bernoulli responses**: with success probabilities
`σ_g = σ(θ_g)`, the Poisson working model has the correct mean at
`β₀ = (log σ₀, log σ₁ - log σ₀)` and `A⁻¹ B A⁻¹ = binaryInvMatrix ((1 - σ₀) / (w₀ σ₀))
((1 - σ₁) / (w₁ σ₁))`. -/
theorem glmSandwich_bernoulliBinary (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0) (θ₀ θ₁ : ℝ) :
    glmSandwich (binaryDesignLaw w₀ w₁ ⊗ₘ
        binaryKernel (law bernoulliBase 1 θ₀) (law bernoulliBase 1 θ₁)) exp
        (logMeanCoef (sigmoid θ₀) (sigmoid θ₁)) =
      binaryInvMatrix ((1 - sigmoid θ₀) / (w₀ * sigmoid θ₀))
        ((1 - sigmoid θ₁) / (w₁ * sigmoid θ₁)) := by
  obtain ⟨L, h⟩ := fitRegular_binary (K := Metric.closedBall (logMeanCoef (sigmoid θ₀)
    (sigmoid θ₁)) 1) hw₀ hw₁ isCumulantFunction_poisson (isCompact_closedBall _ _)
    (memLp_id_law_bernoulliBase θ₀) (memLp_id_law_bernoulliBase θ₁)
  have hs₀ := sigmoid_pos θ₀
  have hs₁ := sigmoid_pos θ₁
  rw [glmSandwich_binary h (memLp_binary (memLp_id_law_bernoulliBase θ₀)
    (memLp_id_law_bernoulliBase θ₁)) (Metric.mem_closedBall_self zero_le_one) hw₀ hw₁
    (by rw [Real.deriv_exp, Real.deriv_exp]; exact (exp_pos _).ne')
    (by rw [Real.deriv_exp, Real.deriv_exp]; exact (exp_pos _).ne'),
    logMeanCoef_add, logMeanCoef_zero, Real.deriv_exp, Real.deriv_exp, exp_log hs₀,
    exp_log hs₁, integral_sub_sq_law_bernoulliBase, integral_sub_sq_law_bernoulliBase]
  congr 1 <;> field_simp

/-- **The inverse bread of the Poisson fit to Bernoulli responses** is
`binaryInvMatrix (1 / (w₀ σ₀)) (1 / (w₁ σ₁))`, the covariance the Poisson model assigns. -/
theorem inv_glmBread_bernoulliBinary (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0) (θ₀ θ₁ : ℝ) :
    (glmBread (binaryDesignLaw w₀ w₁ ⊗ₘ
        binaryKernel (law bernoulliBase 1 θ₀) (law bernoulliBase 1 θ₁)) exp
        (logMeanCoef (sigmoid θ₀) (sigmoid θ₁)))⁻¹ =
      binaryInvMatrix (w₀ * sigmoid θ₀)⁻¹ (w₁ * sigmoid θ₁)⁻¹ := by
  obtain ⟨L, h⟩ := fitRegular_binary (K := Metric.closedBall (logMeanCoef (sigmoid θ₀)
    (sigmoid θ₁)) 1) hw₀ hw₁ isCumulantFunction_poisson (isCompact_closedBall _ _)
    (memLp_id_law_bernoulliBase θ₀) (memLp_id_law_bernoulliBase θ₁)
  rw [glmBread_binary h (Metric.mem_closedBall_self zero_le_one), logMeanCoef_add,
    logMeanCoef_zero, Real.deriv_exp, Real.deriv_exp, exp_log (sigmoid_pos θ₀),
    exp_log (sigmoid_pos θ₁), binaryMatrix_inv
      (mul_ne_zero (NNReal.coe_ne_zero.2 hw₀) (sigmoid_pos θ₀).ne')
      (mul_ne_zero (NNReal.coe_ne_zero.2 hw₁) (sigmoid_pos θ₁).ne')]

/-- **Under misspecification the sandwich differs from the inverse bread**: for the Poisson fit
to Bernoulli responses, `A⁻¹ B A⁻¹ ≠ A⁻¹`. -/
theorem glmSandwich_bernoulliBinary_ne (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0) (θ₀ θ₁ : ℝ) :
    glmSandwich (binaryDesignLaw w₀ w₁ ⊗ₘ
        binaryKernel (law bernoulliBase 1 θ₀) (law bernoulliBase 1 θ₁)) exp
        (logMeanCoef (sigmoid θ₀) (sigmoid θ₁)) ≠
      (glmBread (binaryDesignLaw w₀ w₁ ⊗ₘ
        binaryKernel (law bernoulliBase 1 θ₀) (law bernoulliBase 1 θ₁)) exp
        (logMeanCoef (sigmoid θ₀) (sigmoid θ₁)))⁻¹ := by
  rw [glmSandwich_bernoulliBinary hw₀ hw₁, inv_glmBread_bernoulliBinary hw₀ hw₁]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  have hs := sigmoid_pos θ₀
  have hw : (0 : ℝ) < w₀ := lt_of_le_of_ne w₀.coe_nonneg (NNReal.coe_ne_zero.2 hw₀).symm
  simp only [binaryInvMatrix, of_apply, cons_val', cons_val_zero, empty_val',
    cons_val_fin_one] at h00
  field_simp at h00
  linarith

variable {K : Set (Fin 2 → ℝ)} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {O : ℕ → Ω → (Fin 2 → ℝ) × ℝ}

/-- **Asymptotic normality of the misspecified Poisson fit.** With Bernoulli responses of
success probabilities `σ_g = σ(θ_g)` in the two groups, the canonical Poisson fit satisfies
`√n (β̂_n - (log σ₀, log σ₁ - log σ₀)) ⇒ N(0, V)` with the sandwich
`V = binaryInvMatrix ((1 - σ₀) / (w₀ σ₀)) ((1 - σ₁) / (w₁ σ₁))`. -/
theorem tendstoInDistribution_canonicalFit_bernoulliBinary (hO : IsIIDSample O P) {θ₀ θ₁ : ℝ}
    (hlaw : P.map (O 0) = binaryDesignLaw w₀ w₁ ⊗ₘ
      binaryKernel (law bernoulliBase 1 θ₀) (law bernoulliBase 1 θ₁))
    (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0) (hK : IsCompact K)
    (hβ₀ : K ∈ 𝓝 (logMeanCoef (sigmoid θ₀) (sigmoid θ₁)))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → Fin 2 → ℝ}
    (hY : HasLaw Y ((multivariateGaussian 0 (binaryInvMatrix
      ((1 - sigmoid θ₀) / (w₀ * sigmoid θ₀)) ((1 - sigmoid θ₁) / (w₁ * sigmoid θ₁)))).map
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ)) P') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      (canonicalFit exp univ K O n ω - logMeanCoef (sigmoid θ₀) (sigmoid θ₁)))
      atTop Y (fun _ => P) P' := by
  have hs₀ := sigmoid_pos θ₀
  have hs₁ := sigmoid_pos θ₁
  have hw₀' : (w₀ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hw₀
  have hw₁' : (w₁ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hw₁
  refine tendstoInDistribution_canonicalFit_binary hO hlaw hw₀ hw₁ isCumulantFunction_poisson hK
    (memLp_id_law_bernoulliBase _) (memLp_id_law_bernoulliBase _) hβ₀ ?_ ?_ ?_ ?_ hY
  · rw [integral_law_bernoulliBase, Real.deriv_exp, logMeanCoef_zero, exp_log hs₀]
  · rw [integral_law_bernoulliBase, Real.deriv_exp, logMeanCoef_add, exp_log hs₁]
  · rw [logMeanCoef_zero, Real.deriv_exp, Real.deriv_exp, exp_log hs₀,
      integral_sub_sq_law_bernoulliBase]
    field_simp
  · rw [logMeanCoef_add, Real.deriv_exp, Real.deriv_exp, exp_log hs₁,
      integral_sub_sq_law_bernoulliBase]
    field_simp

end Misspecified

/-! ### Gamma regression with an intercept only -/

section Gamma

/-- The covariate of a model with an intercept only. -/
def interceptCovariate : Fin 1 → ℝ := fun _ => 1

theorem interceptCovariate_dotProduct (β : Fin 1 → ℝ) : interceptCovariate ⬝ᵥ β = β 0 := by
  simp [interceptCovariate, dotProduct]

variable {k θ₀ : ℝ}

/-- The **coefficient set** of the gamma fit: the coefficients within `-θ₀ / 2` of `θ₀`, whose
linear predictors stay in `[3 θ₀ / 2, θ₀ / 2] ⊆ (-∞, 0)`. -/
noncomputable def gammaInterceptSet (θ₀ : ℝ) : Set (Fin 1 → ℝ) :=
  Metric.closedBall (fun _ => θ₀) (-θ₀ / 2)

/-- **Regularity of the intercept only gamma model** on the natural parameter set `θ < 0`. -/
theorem fitRegular_gammaIntercept (hk : 0 < k) (hθ₀ : θ₀ < 0) :
    FitRegular (Measure.dirac interceptCovariate ⊗ₘ Kernel.const _ (law (gammaBase k) k⁻¹ θ₀))
      gammaCumulant (Iio 0) (gammaInterceptSet θ₀) (Icc (3 * θ₀ / 2) (θ₀ / 2)) := by
  have hmem := Iio_subset_natParamSet_gammaBase hk hθ₀
  have := isProbabilityMeasure_law (gammaBase_ne_zero hk) hmem
  have hm := memLp_id_law hmem 2
  refine ⟨isCumulantFunction_gamma, isCompact_closedBall _ _, isCompact_Icc,
    fun t ht => lt_of_le_of_lt ht.2 (by linarith),
    ae_fst_compProd (p := fun x => ∀ β ∈ gammaInterceptSet θ₀, x ⬝ᵥ β ∈ Icc (3 * θ₀ / 2) (θ₀ / 2))
      ?_, ⟨1, ae_fst_compProd (p := fun x => ∀ j, |x j| ≤ 1) ?_⟩,
    (memLp_snd_compProd (fun _ => by rw [Kernel.const_apply]; exact hm.integrable_sq)
      (C := ∫ y, y ^ 2 ∂law (gammaBase k) k⁻¹ θ₀) fun _ => by rw [Kernel.const_apply]).integrable
      one_le_two,
    fun v hv => ?_⟩
  · rw [ae_dirac_eq]
    refine Filter.eventually_pure.2 fun β hβ => ?_
    have h1 := (dist_le_pi_dist β (fun _ => θ₀) 0).trans (Metric.mem_closedBall.1 hβ)
    rw [Real.dist_eq, abs_le] at h1
    rw [interceptCovariate_dotProduct]
    constructor <;> linarith [h1.1, h1.2]
  · rw [ae_dirac_eq]
    exact Filter.eventually_pure.2 fun j => by simp [interceptCovariate]
  · have h := Measure.ae_ae_of_ae_compProd hv
    rw [ae_dirac_eq] at h
    obtain ⟨_, e⟩ := (Filter.eventually_pure.1 h).exists
    rw [interceptCovariate_dotProduct] at e
    funext j
    fin_cases j
    simpa using e

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → (Fin 1 → ℝ) × ℝ}

/-- **Asymptotic normality of the intercept only gamma fit.** With gamma responses of shape
`k > 0` and natural parameter `θ₀ < 0` (mean `μ = -1 / θ₀`), the canonical fit on the natural
parameter set `θ < 0` satisfies `√n (θ̂_n - θ₀) ⇒ N(0, θ₀² / k)`, that is `N(0, 1 / (k μ²))`. -/
theorem tendstoInDistribution_canonicalFit_gammaIntercept (hO : IsIIDSample O P) (hk : 0 < k)
    (hθ₀ : θ₀ < 0)
    (hlaw : P.map (O 0) =
      Measure.dirac interceptCovariate ⊗ₘ Kernel.const _ (law (gammaBase k) k⁻¹ θ₀))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → Fin 1 → ℝ}
    (hY : HasLaw Y ((multivariateGaussian 0 (Matrix.of fun _ _ => θ₀ ^ 2 / k)).map
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 1 => ℝ)) P') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      (canonicalFit gammaCumulant (Iio 0) (gammaInterceptSet θ₀) O n ω - fun _ => θ₀))
      atTop Y (fun _ => P) P' := by
  have hmem := Iio_subset_natParamSet_gammaBase hk hθ₀
  have := isProbabilityMeasure_law (gammaBase_ne_zero hk) hmem
  have hm := memLp_id_law hmem 2
  have h := fitRegular_gammaIntercept hk hθ₀
  have hpos : 0 < -θ₀ / 2 := by linarith
  have hβK : (fun _ => θ₀ : Fin 1 → ℝ) ∈ gammaInterceptSet θ₀ :=
    Metric.mem_closedBall_self hpos.le
  have hc := cumulant_gammaBase_eventuallyEq hk hθ₀
  have hx : interceptCovariate ⬝ᵥ (fun _ => θ₀ : Fin 1 → ℝ) = θ₀ := by
    rw [interceptCovariate_dotProduct]
  have hA : glmBread (Measure.dirac interceptCovariate ⊗ₘ
      Kernel.const _ (law (gammaBase k) k⁻¹ θ₀)) gammaCumulant (fun _ => θ₀) =
      Matrix.of fun _ _ => (θ₀ ^ 2)⁻¹ := by
    rw [glmBread_compProd h hβK]
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, integral_dirac, hx, deriv_deriv_gammaCumulant hθ₀]
    simp [interceptCovariate]
  have hinv : (Matrix.of fun _ _ => (θ₀ ^ 2)⁻¹ : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ =
      Matrix.of fun _ _ => θ₀ ^ 2 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, hθ₀.ne]
  have hS : k⁻¹ • (Matrix.of fun _ _ => θ₀ ^ 2 : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.of fun _ _ => θ₀ ^ 2 / k := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    ring
  refine tendstoInDistribution_canonicalFit_compProd hO hlaw h
    (memLp_snd_compProd (fun _ => by rw [Kernel.const_apply]; exact hm.integrable_sq)
      (C := ∫ y, y ^ 2 ∂law (gammaBase k) k⁻¹ θ₀) fun _ => by rw [Kernel.const_apply])
    (Metric.closedBall_mem_nhds _ hpos) ?_ (φ := k⁻¹) ?_ ?_
  · rw [ae_dirac_eq]
    refine Filter.eventually_pure.2 ?_
    rw [Kernel.const_apply, hx, integral_law_gammaBase hk hθ₀,
      (hasDerivAt_gammaCumulant hθ₀).deriv]
  · rw [ae_dirac_eq]
    refine Filter.eventually_pure.2 ?_
    rw [Kernel.const_apply, hx]
    have := integral_law_sub_sq (inv_ne_zero hk.ne') hmem
    rwa [hc.deriv_eq, hc.deriv.deriv_eq] at this
  · rwa [hA, hinv, hS]

end Gamma

/-! ### A nested pair with one degree of freedom -/

section Nested

/-- The **restriction dropping the binary covariate**: `β = T γ = (γ, 0)`. -/
def dropCovariate : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 0 then 1 else 0

theorem injective_dropCovariate : Function.Injective dropCovariate.mulVec := by
  intro u v h
  have h0 := congrFun h 0
  simp [dropCovariate, mulVec, dotProduct] at h0
  funext j
  fin_cases j
  simpa using h0

/-- **The nested form of the binary covariate model**: for the bread
`binaryMatrix a₀ a₁` and the restriction `dropCovariate`,
`N = !![a₁ / (a₀ (a₀ + a₁)), -1 / a₀; -1 / a₀, 1 / a₀ + 1 / a₁]`. -/
theorem nestedForm_binaryMatrix {a₀ a₁ : ℝ} (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha : a₀ + a₁ ≠ 0) :
    nestedForm (binaryMatrix a₀ a₁) dropCovariate =
      !![a₁ / (a₀ * (a₀ + a₁)), -a₀⁻¹; -a₀⁻¹, a₀⁻¹ + a₁⁻¹] := by
  have hT : dropCovariateᵀ * binaryMatrix a₀ a₁ * dropCovariate =
      Matrix.of fun _ _ => a₀ + a₁ := by
    ext i j
    fin_cases i
    fin_cases j
    simp [dropCovariate, binaryMatrix, Matrix.mul_apply]
  have hTi : (Matrix.of fun _ _ => a₀ + a₁ : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ =
      Matrix.of fun _ _ => (a₀ + a₁)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, ha]
  rw [nestedForm, binaryMatrix_inv ha₀ ha₁, hT, hTi]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binaryInvMatrix, dropCovariate, Matrix.mul_apply]
  field_simp
  ring

variable {w₀ w₁ : ℝ≥0} [IsProbabilityMeasure (binaryDesignLaw w₀ w₁)] {Ω : Type*}
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → (Fin 2 → ℝ) × ℝ}

/-- **The chi-squared limit of the nested pair with one degree of freedom.** When both groups
have Poisson responses of the same mean `μ > 0`, so that the model without the binary covariate
holds with coefficient `(log μ, 0)`, the nested quadratic form of the normalized score of the
full model at `(log μ, 0)` converges to `χ²₁`. The nested form is
`nestedForm (binaryMatrix (w₀ μ) (w₁ μ)) dropCovariate`, explicit by `nestedForm_binaryMatrix`. -/
theorem tendstoInDistribution_quadForm_poissonNested (hO : IsIIDSample O P) {μ : ℝ}
    (hμ : 0 < μ) (hlaw : P.map (O 0) = binaryDesignLaw w₀ w₁ ⊗ₘ
      binaryKernel (law poissonBase 1 (log μ)) (law poissonBase 1 (log μ)))
    (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquared 1) P') :
    TendstoInDistribution (fun (n : ℕ) ω =>
      quadForm (nestedForm (binaryMatrix (w₀ * μ) (w₁ * μ)) dropCovariate)
        (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          glmEstFun exp (O i ω) (WithLp.toLp 2 (logMeanCoef μ μ)))))
      atTop W (fun _ => P) P' := by
  obtain ⟨L, h⟩ := fitRegular_binary (K := Metric.closedBall (logMeanCoef μ μ) 1) hw₀ hw₁
    isCumulantFunction_poisson (isCompact_closedBall _ _) (memLp_id_law_poissonBase (log μ))
    (memLp_id_law_poissonBase (log μ))
  have hβK : logMeanCoef μ μ ∈ Metric.closedBall (logMeanCoef μ μ) 1 :=
    Metric.mem_closedBall_self zero_le_one
  have e₀ : binaryCovariate 0 ⬝ᵥ logMeanCoef μ μ = log μ := by
    rw [binaryCovariate_dotProduct, zero_mul, add_zero, logMeanCoef_zero]
  have e₁ : binaryCovariate 1 ⬝ᵥ logMeanCoef μ μ = log μ := by
    rw [binaryCovariate_dotProduct, one_mul, logMeanCoef_add]
  have hA := glmBread_binary h hβK
  rw [logMeanCoef_add, logMeanCoef_zero, Real.deriv_exp, Real.deriv_exp, exp_log hμ] at hA
  have key := tendstoInDistribution_quadForm_nestedForm_score hO hlaw h
    (memLp_binary (memLp_id_law_poissonBase _) (memLp_id_law_poissonBase _)) hβK
    (ae_binaryDesignLaw
      (by rw [binaryKernel_zero, e₀, integral_law_poissonBase, Real.deriv_exp])
      (by rw [binaryKernel_one, e₁, integral_law_poissonBase, Real.deriv_exp]))
    one_pos
    (ae_binaryDesignLaw
      (by rw [binaryKernel_zero, e₀, Real.deriv_exp, Real.deriv_exp,
        integral_sub_sq_law_poissonBase, one_mul])
      (by rw [binaryKernel_one, e₁, Real.deriv_exp, Real.deriv_exp,
        integral_sub_sq_law_poissonBase, one_mul]))
    injective_dropCovariate (W := W) (by simpa using hW)
  rwa [hA, inv_one, one_smul] at key

end Nested

end GLM

end CausalInference
