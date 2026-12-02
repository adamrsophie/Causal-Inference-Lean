/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelFitDelta
public import CausalInference.Estimation.GeneralizedLinearModelDeviance
public import CausalInference.Estimation.ChiSquared
public import CausalInference.MetaAnalysis.CochranQLaw
public import CausalInference.NetworkMetaAnalysis.LinearModelProjection

/-!
# The deviance difference of nested canonical fits: expansion and the chi-squared form

Two canonical fits are nested when the smaller model restricts the coefficient to the column
space of a matrix `T : κ × ι` of full column rank, `β = T γ`; the smaller model is the same
generalized linear model with covariates `Tᵀ x`. By `deviance_sub_deviance` the difference of
two deviances is `2 φ` times the difference of the log likelihoods `GLM.logLik` at dispersion
`φ`, and by `fitSum_eq_logLik` the criterion `S_n` is `GLM.logLik` at unit weights and unit
dispersion.

This file proves a quadratic expansion of `S_n` at a sample score root and the chi-squared law of
the limiting nested quadratic form of the normalized score.

**The quadratic expansion.** At a root `β̂` of the sample score equations,
`S_n(β̂) - S_n(β) = ∑ᵢ D_b(xᵢ ⬝ β, xᵢ ⬝ β̂)` exactly (`fitSum_sub_fitSum_eq_sum_bregman`), and the
Bregman divergence is a quadratic up to the oscillation of `b''`:
`|D_b(θ, θ₀) - b''(θ₀) (θ - θ₀)² / 2| ≤ ε (θ - θ₀)²` when `|b'' - b''(θ₀)| ≤ ε` between `θ₀`
and `θ` (`abs_bregman_sub_half_sq_le`). Together
`|2 (S_n(β̂) - S_n(β)) - ∑ᵢ b''(xᵢ ⬝ β̂) (xᵢ ⬝ (β - β̂))²| ≤ 2 ε ∑ᵢ (xᵢ ⬝ (β - β̂))²`
(`abs_two_mul_fitSum_sub_sub_le`).

**The chi-squared law of the limiting form.** With the nested form
`N = A⁻¹ - T (Tᵀ A T)⁻¹ Tᵀ`, if `Z ∼ N(0, φ A)` with `A` positive definite then
`Zᵀ N Z / φ ∼ χ²` with `dim κ - dim ι` degrees of freedom
(`multivariateGaussian_map_quadForm_nestedForm`). Under a correct conditional mean and variance
`Var(Y | X) = φ b''(X ⬝ β₀)`, the normalized score `Zₙ = n^{-1/2} ∑ᵢ ψ(Oᵢ, β₀)` satisfies
`Zₙᵀ N Zₙ / φ ⇒ χ²_{dim κ - dim ι}` (`tendstoInDistribution_quadForm_nestedForm_score`).

## Main definitions

* `GLM.nestedForm`.

## Main results

* `abs_bregman_sub_half_sq_le`, `fitSum_sub_fitSum_eq_sum_bregman`,
  `abs_two_mul_fitSum_sub_sub_le`.
* `multivariateGaussian_map_quadForm_nestedForm`,
  `tendstoInDistribution_quadForm_nestedForm_score`.

## References

* S. S. Wilks (1938), *The large sample distribution of the likelihood ratio for testing
  composite hypotheses*, Annals of Mathematical Statistics 9.
* P. McCullagh and J. A. Nelder (1989), *Generalized Linear Models*, second edition.
* A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix ExpDispersion
open NetworkMetaAnalysis MetaAnalysis

variable {κ : Type*} [Fintype κ] {Θ L : Set ℝ} {b : ℝ → ℝ} {K : Set (κ → ℝ)}

/-! ### The quadratic expansion -/

/-- **The Bregman divergence is a quadratic up to the oscillation of `b''`.** If `b''` stays
within `ε` of `b''(θ₀)` on the segment between `θ₀` and `θ`, then
`|D_b(θ, θ₀) - b''(θ₀) (θ - θ₀)² / 2| ≤ ε (θ - θ₀)²`. -/
theorem abs_bregman_sub_half_sq_le (hb : IsCumulantFunction Θ b) {θ θ₀ ε : ℝ} (hθ : θ ∈ Θ)
    (hθ₀ : θ₀ ∈ Θ) (hε : ∀ s ∈ uIcc θ₀ θ, |deriv (deriv b) s - deriv (deriv b) θ₀| ≤ ε) :
    |bregman b θ θ₀ - deriv (deriv b) θ₀ / 2 * (θ - θ₀) ^ 2| ≤ ε * (θ - θ₀) ^ 2 := by
  have hsub : uIcc θ₀ θ ⊆ Θ := (hb.convex.ordConnected).uIcc_subset hθ₀ hθ
  set c := deriv (deriv b) θ₀
  set g : ℝ → ℝ := fun t => bregman b t θ₀ - c / 2 * (t - θ₀) ^ 2
  set g' : ℝ → ℝ := fun t => deriv b t - deriv b θ₀ - c * (t - θ₀)
  have hg : ∀ t ∈ uIcc θ₀ θ, HasDerivWithinAt g (g' t) (uIcc θ₀ θ) t := fun t ht => by
    have h1 := hb.hasDerivAt (hsub ht)
    have h2 : HasDerivAt (fun t => c / 2 * (t - θ₀) ^ 2) (c * (t - θ₀)) t := by
      have := (((hasDerivAt_id t).sub_const θ₀).pow 2).const_mul (c / 2)
      refine this.congr_deriv ?_
      simp only [id]
      ring
    have h3 : HasDerivAt (fun t => bregman b t θ₀) (deriv b t - deriv b θ₀) t := by
      have := (h1.sub_const (b θ₀)).sub (((hasDerivAt_id t).sub_const θ₀).const_mul
        (deriv b θ₀))
      refine this.congr_deriv ?_
      ring
    exact (h3.sub h2).hasDerivWithinAt
  have hg'' : ∀ t ∈ uIcc θ₀ θ, HasDerivWithinAt g'
      (deriv (deriv b) t - c) (uIcc θ₀ θ) t := fun t ht => by
    have h1 := hb.hasDerivAt_deriv (hsub ht)
    have := (h1.sub_const (deriv b θ₀)).sub (((hasDerivAt_id t).sub_const θ₀).const_mul c)
    refine (this.congr_deriv ?_).hasDerivWithinAt
    ring
  have hθ₀m : θ₀ ∈ uIcc θ₀ θ := left_mem_uIcc
  have hθm : θ ∈ uIcc θ₀ θ := right_mem_uIcc
  have hdist : ∀ t ∈ uIcc θ₀ θ, |t - θ₀| ≤ |θ - θ₀| := fun t ht => by
    rw [← Real.dist_eq, ← Real.dist_eq]
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total θ₀ θ with h | h
    · rw [uIcc_of_le h] at ht
      rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith)]
      exact sub_le_sub_right ht.2 _
    · rw [uIcc_of_ge h] at ht
      rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith)]
      linarith [ht.1]
  have hg'b : ∀ t ∈ uIcc θ₀ θ, ‖g' t‖ ≤ ε * ‖θ - θ₀‖ := fun t ht => by
    have := (convex_uIcc θ₀ θ).norm_image_sub_le_of_norm_hasDerivWithin_le hg''
      (fun s hs => by rw [Real.norm_eq_abs]; exact hε s hs) hθ₀m ht
    have hg'0 : g' θ₀ = 0 := by simp [g']
    rw [hg'0, sub_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans (hε θ₀ hθ₀m)))
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hdist t ht
  have hmain := (convex_uIcc θ₀ θ).norm_image_sub_le_of_norm_hasDerivWithin_le hg hg'b hθ₀m hθm
  have hg0 : g θ₀ = 0 := by simp [g, bregman_self]
  rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmain
  calc |g θ| ≤ ε * |θ - θ₀| * |θ - θ₀| := hmain
    _ = ε * (θ - θ₀) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- **The exact quadratic identity at a sample score root**: if `β̂` solves the sample score
equations and every covariate is admissible, then
`S_n(β̂) - S_n(β) = ∑ᵢ D_b(xᵢ ⬝ β, xᵢ ⬝ β̂)` for every `β`. -/
theorem fitSum_sub_fitSum_eq_sum_bregman {n : ℕ} {x : Fin n → (κ → ℝ) × ℝ}
    (hx : ∀ i, (x i).1 ∈ admissibleCovariates K Θ) {β' : κ → ℝ}
    (hroot : ∀ j, ∑ i, (x i).1 j * ((x i).2 - deriv b ((x i).1 ⬝ᵥ β')) = 0) (β : κ → ℝ) :
    fitSum b Θ K x β' - fitSum b Θ K x β =
      ∑ i, bregman b ((x i).1 ⬝ᵥ β) ((x i).1 ⬝ᵥ β') := by
  rw [fitSum_eq_logLik hx, fitSum_eq_logLik hx]
  have hscore : (sampleDesign x)ᵀ *ᵥ (fun i => (fun _ => (1 : ℝ)) i *
      (sampleResponse x i - deriv b ((sampleDesign x *ᵥ β') i))) = 0 := by
    funext j
    rw [Pi.zero_apply, ← hroot j]
    simp only [mulVec, dotProduct, transpose_apply, sampleDesign, sampleResponse,
      Matrix.of_apply, one_mul]
  rw [logLik_sub_eq_sum_bregman b _ _ _ 1 hscore β]
  simp [sampleDesign_mulVec]

/-- **The quadratic expansion of the canonical log likelihood at a sample score root.** If `β̂`
solves the sample score equations, every covariate is admissible for `K`, `β, β̂ ∈ K`, and `b''`
stays within `ε` of `b''(xᵢ ⬝ β̂)` between `xᵢ ⬝ β̂` and `xᵢ ⬝ β` for every `i`, then
`|2 (S_n(β̂) - S_n(β)) - ∑ᵢ b''(xᵢ ⬝ β̂) (xᵢ ⬝ (β - β̂))²| ≤ 2 ε ∑ᵢ (xᵢ ⬝ (β - β̂))²`. -/
theorem abs_two_mul_fitSum_sub_sub_le (hb : IsCumulantFunction Θ b) {n : ℕ}
    {x : Fin n → (κ → ℝ) × ℝ} (hx : ∀ i, (x i).1 ∈ admissibleCovariates K Θ) {β β' : κ → ℝ}
    (hβ : β ∈ K) (hβ' : β' ∈ K)
    (hroot : ∀ j, ∑ i, (x i).1 j * ((x i).2 - deriv b ((x i).1 ⬝ᵥ β')) = 0) {ε : ℝ}
    (hε : ∀ i, ∀ s ∈ uIcc ((x i).1 ⬝ᵥ β') ((x i).1 ⬝ᵥ β),
      |deriv (deriv b) s - deriv (deriv b) ((x i).1 ⬝ᵥ β')| ≤ ε) :
    |2 * (fitSum b Θ K x β' - fitSum b Θ K x β) -
        ∑ i, deriv (deriv b) ((x i).1 ⬝ᵥ β') * ((x i).1 ⬝ᵥ (β - β')) ^ 2| ≤
      2 * ε * ∑ i, ((x i).1 ⬝ᵥ (β - β')) ^ 2 := by
  rw [fitSum_sub_fitSum_eq_sum_bregman hx hroot, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h := abs_bregman_sub_half_sq_le hb (hx i β hβ) (hx i β' hβ') (hε i)
  have e : (x i).1 ⬝ᵥ (β - β') = (x i).1 ⬝ᵥ β - (x i).1 ⬝ᵥ β' := dotProduct_sub _ _ _
  rw [e]
  calc |2 * bregman b ((x i).1 ⬝ᵥ β) ((x i).1 ⬝ᵥ β') - deriv (deriv b) ((x i).1 ⬝ᵥ β') *
        ((x i).1 ⬝ᵥ β - (x i).1 ⬝ᵥ β') ^ 2| =
        2 * |bregman b ((x i).1 ⬝ᵥ β) ((x i).1 ⬝ᵥ β') - deriv (deriv b) ((x i).1 ⬝ᵥ β') / 2 *
          ((x i).1 ⬝ᵥ β - (x i).1 ⬝ᵥ β') ^ 2| := by
        rw [← abs_two, ← abs_mul, abs_two]
        congr 1
        ring
    _ ≤ 2 * (ε * ((x i).1 ⬝ᵥ β - (x i).1 ⬝ᵥ β') ^ 2) := by gcongr
    _ = 2 * ε * ((x i).1 ⬝ᵥ β - (x i).1 ⬝ᵥ β') ^ 2 := by ring

/-! ### The chi-squared law of the nested quadratic form -/

section Nested

variable {ι : Type*} [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- The **nested form** `A⁻¹ - T (Tᵀ A T)⁻¹ Tᵀ` of a bread `A` and a restriction `β = T γ`. -/
noncomputable def nestedForm (A : Matrix κ κ ℝ) (T : Matrix κ ι ℝ) : Matrix κ κ ℝ :=
  A⁻¹ - T * (Tᵀ * A * T)⁻¹ * Tᵀ

open scoped MatrixOrder in
/-- **Whitening the nested form**: with `S = A^{1/2}`, `S N S` is the residual maker of `S T`. -/
theorem sqrt_mul_nestedForm_mul_sqrt {A : Matrix κ κ ℝ} (hA : A.PosDef) (T : Matrix κ ι ℝ) :
    CFC.sqrt A * nestedForm A T * CFC.sqrt A = residualMaker (CFC.sqrt A * T) := by
  set S := CFC.sqrt A with hSdef
  have hS : S.PosSemidef := nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)
  have hSS : S * S = A := by
    rw [← sq]; exact CFC.sq_sqrt A (nonneg_iff_posSemidef.2 hA.posSemidef)
  have hSt : Sᵀ = S := by
    have := hS.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hdetS : IsUnit S.det := by
    refine isUnit_iff_ne_zero.2 fun h => hA.det_pos.ne' ?_
    rw [← hSS, det_mul, h, zero_mul]
  have hkey : S * A⁻¹ * S = 1 := by
    rw [← hSS, Matrix.mul_inv_rev]
    calc S * (S⁻¹ * S⁻¹) * S = (S * S⁻¹) * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv _ hdetS, nonsing_inv_mul _ hdetS, Matrix.one_mul]
  have hgram : (S * T)ᵀ * (S * T) = Tᵀ * A * T := by
    rw [transpose_mul, hSt, ← hSS]
    simp only [Matrix.mul_assoc]
  rw [residualMaker, hatMatrix, glsMatrix_one, hgram, nestedForm, Matrix.mul_sub, Matrix.sub_mul,
    hkey, transpose_mul, hSt]
  simp only [Matrix.mul_assoc]

open scoped MatrixOrder in
/-- **The nested quadratic form of a Gaussian vector is chi-squared.** If `A` is positive
definite, `φ > 0` and `T` has full column rank, then under `Z ∼ N(0, φ A)`,
`Zᵀ (A⁻¹ - T (Tᵀ A T)⁻¹ Tᵀ) Z / φ ∼ χ²` with `dim κ - dim ι` degrees of freedom. -/
theorem multivariateGaussian_map_quadForm_nestedForm {A : Matrix κ κ ℝ} (hA : A.PosDef)
    {φ : ℝ} (hφ : 0 < φ) {T : Matrix κ ι ℝ} (hT : Function.Injective T.mulVec) :
    (multivariateGaussian 0 (φ • A)).map (quadForm (φ⁻¹ • nestedForm A T)) =
      chiSquared (Fintype.card κ - Fintype.card ι) := by
  set S := CFC.sqrt A with hSdef
  have hS : S.PosSemidef := nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)
  have hSS : S * S = A := by
    rw [← sq]; exact CFC.sq_sqrt A (nonneg_iff_posSemidef.2 hA.posSemidef)
  have hSt : Sᵀ = S := by
    have := hS.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hdetS : IsUnit S.det := by
    refine isUnit_iff_ne_zero.2 fun h => hA.det_pos.ne' ?_
    rw [← hSS, det_mul, h, zero_mul]
  have hinj : Function.Injective (S * T).mulVec := by
    intro u v huv
    apply hT
    have h1 : S⁻¹ *ᵥ ((S * T) *ᵥ u) = S⁻¹ *ᵥ ((S * T) *ᵥ v) := by rw [huv]
    simpa [mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul _ hdetS] using h1
  set D := √φ • S with hD
  have hDD : D * 1 * Dᵀ = φ • A := by
    rw [Matrix.mul_one, hD, transpose_smul, hSt, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt hφ.le, hSS]
  have hmap := multivariateGaussian_map_matrixCLM (PosSemidef.one (n := κ) (R := ℝ)) 0 D
  rw [hDD, map_zero] at hmap
  have hR := residualMaker_mul_self hinj
  rw [← hmap, Measure.map_map (continuous_quadForm _).measurable
    (matrixCLM D).continuous.measurable,
    ← multivariateGaussian_map_quadForm_of_idempotent (transpose_residualMaker _) hR
      (rank_residualMaker hinj).2]
  congr 1
  funext g
  simp only [Function.comp_apply, quadForm, matrixCLM_apply, WithLp.ofLp_toLp]
  have hsym : ∀ y, (D *ᵥ WithLp.ofLp g) ⬝ᵥ y = WithLp.ofLp g ⬝ᵥ (D *ᵥ y) := fun y => by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hD, transpose_smul, hSt,
      dotProduct_comm]
  rw [hsym, mulVec_mulVec, mulVec_mulVec, ← sqrt_mul_nestedForm_mul_sqrt hA T]
  congr 2
  rw [hD, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Real.mul_self_sqrt hφ.le, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_inv_cancel₀ hφ.ne', one_smul]

/-! ### The quadratic form of the normalized score -/

variable {R : Measure (κ → ℝ)} [IsProbabilityMeasure R] {η : Kernel (κ → ℝ) ℝ}
  [IsMarkovKernel η] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → (κ → ℝ) × ℝ}

/-- **The nested quadratic form of the normalized score converges to a chi-squared law.** For an
i.i.d. sample with law `R ⊗ η` satisfying `FitRegular` with a square integrable response,
`β₀ ∈ K` with `∫ y dη x = b'(x ⬝ β₀)` and `∫ (y - b'(x ⬝ β₀))² dη x = φ b''(x ⬝ β₀)` for
`R`-almost every `x`, `φ > 0` and `T` of full column rank, the normalized score
`Zₙ = √n n⁻¹ ∑_{i < n} ψ(Oᵢ, β₀)` satisfies `Zₙᵀ N Zₙ / φ ⇒ χ²_{dim κ - dim ι}` with `N` the
nested form of the bread `A = E[b''(X ⬝ β₀) X Xᵀ]`. -/
theorem tendstoInDistribution_quadForm_nestedForm_score (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = R ⊗ₘ η) (h : FitRegular (R ⊗ₘ η) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (R ⊗ₘ η)) {β₀ : κ → ℝ} (hβ₀ : β₀ ∈ K)
    (hmean : ∀ᵐ x ∂R, ∫ y, y ∂(η x) = deriv b (x ⬝ᵥ β₀)) {φ : ℝ} (hφ : 0 < φ)
    (hvar : ∀ᵐ x ∂R, ∫ y, (y - deriv b (x ⬝ᵥ β₀)) ^ 2 ∂(η x) =
      φ * deriv (deriv b) (x ⬝ᵥ β₀))
    {T : Matrix κ ι ℝ} (hT : Function.Injective T.mulVec)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquared (Fintype.card κ - Fintype.card ι)) P') :
    TendstoInDistribution (fun (n : ℕ) ω =>
      quadForm (φ⁻¹ • nestedForm (glmBread (R ⊗ₘ η) b β₀) T)
        (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, glmEstFun b (O i ω) (WithLp.toLp 2 β₀))))
      atTop W (fun _ => P) P' := by
  have hmeat := glmMeat_compProd_eq_smul h hY2 hβ₀ hvar
  have hA := h.posDef_glmBread hβ₀
  have hscore := popScore_compProd_eq_zero h hβ₀ hmean
  rw [← hlaw] at h hY2 hscore
  have hzero := integral_glmEstFun_eq_zero hO h hβ₀ hscore
  have hB := memLp_glmEstFun hO h hY2 hβ₀
  have hψm := measurable_glmEstFun b (WithLp.toLp 2 β₀)
  have hcov := covMatrix_eq_meatMatrix hO hψm hB hzero
  rw [meatMatrix_glmEstFun, hlaw, hmeat] at hcov
  have hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • ((n : ℝ)⁻¹ •
      ∑ i ∈ Finset.range n, glmEstFun b (O i ω) (WithLp.toLp 2 β₀) -
        P[fun ω => glmEstFun b (O 0 ω) (WithLp.toLp 2 β₀)])) atTop id (fun _ => P)
      (multivariateGaussian 0 (BiasAnalysis.MeasurementError.covMatrix P
        fun i ω => glmEstFun b (O 0 ω) (WithLp.toLp 2 β₀) i)) :=
    hO.tendstoInDistribution_multivariateGaussian hψm hB HasLaw.id
  rw [hcov] at hclt
  simp only [hzero, sub_zero] at hclt
  have h1 := hclt.continuous_comp
    (continuous_quadForm (φ⁻¹ • nestedForm (glmBread (R ⊗ₘ η) b β₀) T))
  have hlawQ : HasLaw (fun x => quadForm (φ⁻¹ • nestedForm (glmBread (R ⊗ₘ η) b β₀) T) (id x))
      (chiSquared (Fintype.card κ - Fintype.card ι))
      (multivariateGaussian 0 (φ • glmBread (R ⊗ₘ η) b β₀)) :=
    ⟨(continuous_quadForm _).measurable.aemeasurable,
      multivariateGaussian_map_quadForm_nestedForm hA hφ hT⟩
  exact h1.of_hasLaw hlawQ hW

end Nested

end GLM

end CausalInference
