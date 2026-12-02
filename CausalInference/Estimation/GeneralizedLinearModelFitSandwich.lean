/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelFitNormality

/-!
# The sandwich under correct specification and the information equality

Let the records `(X, Y)` have the law `R ⊗ η`: the covariates have law `R` and, given `X = x`,
the response has law `η x` for a Markov kernel `η`.

**Correct conditional mean and variance.** If `∫ y dη x = b'(x ⬝ β₀)` and
`∫ (y - b'(x ⬝ β₀))² dη x = φ b''(x ⬝ β₀)` for `R`-almost every `x`, then `β₀` is a root of the
population score equation (`popScore_compProd_eq_zero`), the meat is `φ` times the bread
(`glmMeat_compProd_eq_smul`), the sandwich is `φ A⁻¹` (`glmSandwich_eq_smul_inv`), and the canonical
fit satisfies `√n (β̂_n - β₀) ⇒ N(0, φ A⁻¹)` (`tendstoInDistribution_canonicalFit_compProd`).

**The full exponential dispersion family.** If `η x` is the member with natural parameter
`x ⬝ β₀` of the exponential dispersion family with base measure `ν₀` and dispersion `φ`, the two
moment conditions hold (`integral_law_sub_sq`), the bread is `φ` times the Fisher information
`I(β₀) = E[i(X ⬝ β₀) X Xᵀ]` built from the Fisher information `i` of the one parameter family
(`glmBread_compProd_eq_smul_glmFisherInfo`), the sandwich is the inverse Fisher information
(`glmSandwich_compProd_eq_inv_glmFisherInfo`), and `√n (β̂_n - β₀) ⇒ N(0, I(β₀)⁻¹)`
(`tendstoInDistribution_canonicalFit_family`).

## Main definitions

* `GLM.glmFisherInfo`.

## Main results

* `popScore_compProd_eq_zero`, `glmMeat_compProd_eq_smul`, `glmSandwich_eq_smul_inv`.
* `tendstoInDistribution_canonicalFit_compProd`.
* `glmBread_compProd_eq_smul_glmFisherInfo`, `glmSandwich_compProd_eq_inv_glmFisherInfo`,
  `tendstoInDistribution_canonicalFit_family`.

## References

* P. McCullagh and J. A. Nelder (1989), *Generalized Linear Models*, second edition.
* H. White (1982), *Maximum likelihood estimation of misspecified models*, Econometrica 50.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix ExpDispersion

variable {κ : Type*} [Fintype κ] {Θ L : Set ℝ} {b : ℝ → ℝ} {K : Set (κ → ℝ)}
  {R : Measure (κ → ℝ)} [IsProbabilityMeasure R] {η : Kernel (κ → ℝ) ℝ} [IsMarkovKernel η]

namespace FitRegular

variable {ν : Measure ((κ → ℝ) × ℝ)}

/-- **The entries of the meat are integrable** for a square integrable response. -/
theorem integrable_meatEntry [IsFiniteMeasure ν] (h : FitRegular ν b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 ν) {β : κ → ℝ} (hβ : β ∈ K) (i j : κ) :
    Integrable (fun q : (κ → ℝ) × ℝ => (q.2 - deriv b (q.1 ⬝ᵥ β)) ^ 2 * q.1 i * q.1 j) ν := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  obtain ⟨B, hB⟩ := h.bound
  set C := max B 0
  refine h.integrable ((((continuous_snd.continuousOn.sub (continuousOn_comp_dotProduct
    h.cumulant.continuousOn_deriv hβ)).pow 2).mul
    ((continuous_apply i).comp continuous_fst).continuousOn).mul
    ((continuous_apply j).comp continuous_fst).continuousOn)
    ((hY2.integrable_sq.const_mul (2 * C * C)).add (integrable_const (2 * C * C * M ^ 2))) ?_
  filter_upwards [h.pred_mem, hB] with q hq hqB
  have hm := (hM _ (hq β hβ)).2.2.1
  have hi : |q.1 i| ≤ C := (hqB i).trans (le_max_left _ _)
  have hj : |q.1 j| ≤ C := (hqB j).trans (le_max_left _ _)
  have hs : (q.2 - deriv b (q.1 ⬝ᵥ β)) ^ 2 ≤ 2 * q.2 ^ 2 + 2 * M ^ 2 := by
    have h1 : |deriv b (q.1 ⬝ᵥ β)| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hm 2
    nlinarith [sq_abs (deriv b (q.1 ⬝ᵥ β)), sq_nonneg (q.2 + deriv b (q.1 ⬝ᵥ β))]
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc (q.2 - deriv b (q.1 ⬝ᵥ β)) ^ 2 * |q.1 i| * |q.1 j| ≤
        (2 * q.2 ^ 2 + 2 * M ^ 2) * C * C :=
        mul_le_mul (mul_le_mul hs hi (abs_nonneg _) (by positivity)) hj (abs_nonneg _)
          (by positivity)
    _ = 2 * C * C * q.2 ^ 2 + 2 * C * C * M ^ 2 := by ring

end FitRegular

/-! ### Correct conditional mean and variance -/

omit [Fintype κ] in
/-- The integral of a function of the covariates under `R ⊗ η` is its integral under `R`. -/
theorem integral_compProd_fst {g : (κ → ℝ) → ℝ}
    (hg : Integrable (fun q : (κ → ℝ) × ℝ => g q.1) (R ⊗ₘ η)) :
    ∫ q, g q.1 ∂(R ⊗ₘ η) = ∫ x, g x ∂R := by
  rw [Measure.integral_compProd hg]
  simp

/-- **A correct conditional mean gives a root of the population score**: if
`∫ y dη x = b'(x ⬝ β₀)` for `R`-almost every `x`, then `E[X (Y - b'(X ⬝ β₀))] = 0`. -/
theorem popScore_compProd_eq_zero (h : FitRegular (R ⊗ₘ η) b Θ K L) {β₀ : κ → ℝ}
    (hβ₀ : β₀ ∈ K) (hmean : ∀ᵐ x ∂R, ∫ y, y ∂(η x) = deriv b (x ⬝ᵥ β₀)) :
    popScore (R ⊗ₘ η) b β₀ = 0 := by
  have hae := ((Measure.integrable_compProd_iff h.integrable_resp.aestronglyMeasurable).1
    h.integrable_resp).1
  funext j
  change ∫ q, q.1 j * (q.2 - deriv b (q.1 ⬝ᵥ β₀)) ∂(R ⊗ₘ η) = 0
  rw [Measure.integral_compProd (h.integrable_scoreIntegrand hβ₀ j)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hmean, hae] with x hx hix
  simp only [Pi.zero_apply]
  rw [integral_const_mul, integral_sub hix (integrable_const _), integral_const, hx]
  simp

/-- **A correct conditional variance makes the meat `φ` times the bread**: if
`∫ (y - b'(x ⬝ β₀))² dη x = φ b''(x ⬝ β₀)` for `R`-almost every `x`, then `B = φ A`. -/
theorem glmMeat_compProd_eq_smul (h : FitRegular (R ⊗ₘ η) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (R ⊗ₘ η)) {β₀ : κ → ℝ} (hβ₀ : β₀ ∈ K) {φ : ℝ}
    (hvar : ∀ᵐ x ∂R, ∫ y, (y - deriv b (x ⬝ᵥ β₀)) ^ 2 ∂(η x) =
      φ * deriv (deriv b) (x ⬝ᵥ β₀)) :
    glmMeat (R ⊗ₘ η) b β₀ = φ • glmBread (R ⊗ₘ η) b β₀ := by
  ext i j
  simp only [glmMeat, glmBread, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Measure.integral_compProd (h.integrable_meatEntry hY2 hβ₀ i j),
    integral_compProd_fst (g := fun x => deriv (deriv b) (x ⬝ᵥ β₀) * x i * x j)
      (h.integrable_breadEntry hβ₀ i j), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hvar] with x hx
  rw [integral_mul_const, integral_mul_const, hx]
  ring

/-- **The sandwich is `φ A⁻¹`** when the meat is `φ` times an invertible bread. -/
theorem glmSandwich_eq_smul_inv [DecidableEq κ] {ν : Measure ((κ → ℝ) × ℝ)} {β : κ → ℝ}
    {φ : ℝ} (hmeat : glmMeat ν b β = φ • glmBread ν b β) (hA : (glmBread ν b β).det ≠ 0) :
    glmSandwich ν b β = φ • (glmBread ν b β)⁻¹ := by
  rw [glmSandwich, hmeat, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mul]

section Sample

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → (κ → ℝ) × ℝ} [DecidableEq κ]

/-- **Asymptotic normality under a correct conditional mean and variance.** For an i.i.d.
sample with law `R ⊗ η` satisfying `FitRegular` with a square integrable response, `β₀`
interior to `K`, `∫ y dη x = b'(x ⬝ β₀)` and `∫ (y - b'(x ⬝ β₀))² dη x = φ b''(x ⬝ β₀)` for
`R`-almost every `x`, the canonical fit satisfies `√n (β̂_n - β₀) ⇒ N(0, φ A⁻¹)` with
`A = E[b''(X ⬝ β₀) X Xᵀ]`. -/
theorem tendstoInDistribution_canonicalFit_compProd (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = R ⊗ₘ η) (h : FitRegular (R ⊗ₘ η) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (R ⊗ₘ η)) {β₀ : κ → ℝ} (hβ₀ : K ∈ 𝓝 β₀)
    (hmean : ∀ᵐ x ∂R, ∫ y, y ∂(η x) = deriv b (x ⬝ᵥ β₀)) {φ : ℝ}
    (hvar : ∀ᵐ x ∂R, ∫ y, (y - deriv b (x ⬝ᵥ β₀)) ^ 2 ∂(η x) =
      φ * deriv (deriv b) (x ⬝ᵥ β₀))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → κ → ℝ}
    (hY : HasLaw Y ((multivariateGaussian 0 (φ • (glmBread (R ⊗ₘ η) b β₀)⁻¹)).map
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ => ℝ)) P') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (canonicalFit b Θ K O n ω - β₀))
      atTop Y (fun _ => P) P' := by
  have hβK : β₀ ∈ K := mem_of_mem_nhds hβ₀
  rw [← glmSandwich_eq_smul_inv (glmMeat_compProd_eq_smul h hY2 hβK hvar)
    (h.posDef_glmBread hβK).det_pos.ne'] at hY
  have hscore := popScore_compProd_eq_zero h hβK hmean
  rw [← hlaw] at h hY2 hY hscore
  exact tendstoInDistribution_canonicalFit hO h hY2 hβ₀ hscore hY

end Sample

/-! ### The full exponential dispersion family -/

section Family

variable {ν₀ : Measure ℝ} {φ : ℝ}

/-- **The conditional moments of a member**: the mean of the member with natural parameter `θ`
is `b'(θ)` and its second central moment is `φ b''(θ)`. -/
theorem integral_law_sub_sq (hφ : φ ≠ 0) {θ : ℝ} (hθ : θ ∈ natParamSet ν₀ φ) :
    ∫ y, (y - deriv (cumulant ν₀ φ) θ) ^ 2 ∂(law ν₀ φ θ) =
      φ * deriv (deriv (cumulant ν₀ φ)) θ := by
  rw [← variance_law hφ hθ, variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq]
  rw [integral_law_id hφ hθ]

/-- Almost every covariate under `R` has its linear predictor at `β` in `Θ`. -/
theorem ae_mem_of_compProd (h : FitRegular (R ⊗ₘ η) b Θ K L) {β : κ → ℝ} (hβ : β ∈ K) :
    ∀ᵐ x ∂R, x ⬝ᵥ β ∈ Θ := by
  filter_upwards [Measure.ae_ae_of_ae_compProd h.ae_admissible] with x hx
  obtain ⟨y, hy⟩ := hx.exists
  exact hy β hβ

/-- The **Fisher information matrix** of the generalized linear model built on the exponential
dispersion family: `I(β) = E[i(X ⬝ β) X Xᵀ]` with `i` the Fisher information of the one
parameter family. -/
noncomputable def glmFisherInfo (R : Measure (κ → ℝ)) (ν₀ : Measure ℝ) (φ : ℝ) (hν₀ : ν₀ ≠ 0)
    (hφ : φ ≠ 0) (β : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun i j => ∫ x, (family ν₀ φ hν₀ hφ).fisherInfo (x ⬝ᵥ β) * x i * x j ∂R

/-- **The bread is `φ` times the Fisher information** of the full family. -/
theorem glmBread_compProd_eq_smul_glmFisherInfo (hν₀ : ν₀ ≠ 0) (hφ : φ ≠ 0)
    (h : FitRegular (R ⊗ₘ η) (cumulant ν₀ φ) (natParamSet ν₀ φ) K L) {β : κ → ℝ}
    (hβ : β ∈ K) :
    glmBread (R ⊗ₘ η) (cumulant ν₀ φ) β = φ • glmFisherInfo R ν₀ φ hν₀ hφ β := by
  ext i j
  simp only [glmBread, glmFisherInfo, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_compProd_fst (g := fun x => deriv (deriv (cumulant ν₀ φ)) (x ⬝ᵥ β) * x i * x j)
    (h.integrable_breadEntry hβ i j), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_of_compProd h hβ] with x hx
  rw [fisherInfo_family hν₀ hφ hx]
  field_simp

/-- **The information equality under the full family**: when the response given `X = x` follows
the member with natural parameter `x ⬝ β₀`, the meat is `φ²` times the Fisher information, so
the variance `B / φ²` of the score `ψ / φ` of the family and its curvature `A / φ`
(`glmBread_compProd_eq_smul_glmFisherInfo`) both equal `I(β₀)`. -/
theorem glmMeat_compProd_eq_smul_glmFisherInfo (hν₀ : ν₀ ≠ 0) (hφ : φ ≠ 0)
    (h : FitRegular (R ⊗ₘ η) (cumulant ν₀ φ) (natParamSet ν₀ φ) K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (R ⊗ₘ η)) {β₀ : κ → ℝ} (hβ₀ : β₀ ∈ K)
    (hη : ∀ᵐ x ∂R, η x = law ν₀ φ (x ⬝ᵥ β₀)) :
    glmMeat (R ⊗ₘ η) (cumulant ν₀ φ) β₀ = φ ^ 2 • glmFisherInfo R ν₀ φ hν₀ hφ β₀ := by
  have hvar : ∀ᵐ x ∂R, ∫ y, (y - deriv (cumulant ν₀ φ) (x ⬝ᵥ β₀)) ^ 2 ∂(η x) =
      φ * deriv (deriv (cumulant ν₀ φ)) (x ⬝ᵥ β₀) := by
    filter_upwards [hη, ae_mem_of_compProd h hβ₀] with x hx hθ
    rw [hx, integral_law_sub_sq hφ hθ]
  rw [glmMeat_compProd_eq_smul h hY2 hβ₀ hvar,
    glmBread_compProd_eq_smul_glmFisherInfo hν₀ hφ h hβ₀, smul_smul, sq]

variable [DecidableEq κ]

/-- **The sandwich is the inverse Fisher information** under the full family: when the
response given `X = x` follows the member with natural parameter `x ⬝ β₀`,
`A⁻¹ B A⁻¹ = I(β₀)⁻¹`. -/
theorem glmSandwich_compProd_eq_inv_glmFisherInfo (hν₀ : ν₀ ≠ 0) (hφ : 0 < φ)
    (h : FitRegular (R ⊗ₘ η) (cumulant ν₀ φ) (natParamSet ν₀ φ) K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (R ⊗ₘ η)) {β₀ : κ → ℝ} (hβ₀ : β₀ ∈ K)
    (hη : ∀ᵐ x ∂R, η x = law ν₀ φ (x ⬝ᵥ β₀)) :
    glmSandwich (R ⊗ₘ η) (cumulant ν₀ φ) β₀ = (glmFisherInfo R ν₀ φ hν₀ hφ.ne' β₀)⁻¹ := by
  have hvar : ∀ᵐ x ∂R, ∫ y, (y - deriv (cumulant ν₀ φ) (x ⬝ᵥ β₀)) ^ 2 ∂(η x) =
      φ * deriv (deriv (cumulant ν₀ φ)) (x ⬝ᵥ β₀) := by
    filter_upwards [hη, ae_mem_of_compProd h hβ₀] with x hx hθ
    rw [hx, integral_law_sub_sq hφ.ne' hθ]
  have hA := (h.posDef_glmBread hβ₀).det_pos.ne'
  rw [glmSandwich_eq_smul_inv (glmMeat_compProd_eq_smul h hY2 hβ₀ hvar) hA]
  have hI : glmFisherInfo R ν₀ φ hν₀ hφ.ne' β₀ = φ⁻¹ • glmBread (R ⊗ₘ η) (cumulant ν₀ φ) β₀ := by
    rw [glmBread_compProd_eq_smul_glmFisherInfo hν₀ hφ.ne' h hβ₀, smul_smul,
      inv_mul_cancel₀ hφ.ne', one_smul]
  rw [hI]
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hφ.ne', one_smul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → (κ → ℝ) × ℝ}

/-- **Asymptotic normality of the canonical fit under the full family, with the inverse Fisher
information as limit covariance.** For an i.i.d. sample with law `R ⊗ η` satisfying
`FitRegular` with a square integrable response, where the response given `X = x` follows the
member with natural parameter `x ⬝ β₀` of the exponential dispersion family with base measure
`ν₀` and dispersion `φ > 0`, and `β₀` interior to `K`, the canonical fit satisfies
`√n (β̂_n - β₀) ⇒ N(0, I(β₀)⁻¹)`. -/
theorem tendstoInDistribution_canonicalFit_family (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = R ⊗ₘ η) (hν₀ : ν₀ ≠ 0) (hφ : 0 < φ)
    (h : FitRegular (R ⊗ₘ η) (cumulant ν₀ φ) (natParamSet ν₀ φ) K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (R ⊗ₘ η)) {β₀ : κ → ℝ} (hβ₀ : K ∈ 𝓝 β₀)
    (hη : ∀ᵐ x ∂R, η x = law ν₀ φ (x ⬝ᵥ β₀))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → κ → ℝ}
    (hY : HasLaw Y ((multivariateGaussian 0 (glmFisherInfo R ν₀ φ hν₀ hφ.ne' β₀)⁻¹).map
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ => ℝ)) P') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      (canonicalFit (cumulant ν₀ φ) (natParamSet ν₀ φ) K O n ω - β₀)) atTop Y (fun _ => P) P' := by
  have hβK : β₀ ∈ K := mem_of_mem_nhds hβ₀
  have hmean : ∀ᵐ x ∂R, ∫ y, y ∂(η x) = deriv (cumulant ν₀ φ) (x ⬝ᵥ β₀) := by
    filter_upwards [hη, ae_mem_of_compProd h hβK] with x hx hθ
    rw [hx, integral_law_id hφ.ne' hθ]
  rw [← glmSandwich_compProd_eq_inv_glmFisherInfo hν₀ hφ h hY2 hβK hη] at hY
  have hscore := popScore_compProd_eq_zero h hβK hmean
  rw [← hlaw] at h hY2 hY hscore
  have key := tendstoInDistribution_canonicalFit hO h hY2 hβ₀ hscore hY
  convert key using 0

end Family

end GLM

end CausalInference
