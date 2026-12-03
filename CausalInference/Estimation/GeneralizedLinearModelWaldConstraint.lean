/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelWaldAlgebra
public import CausalInference.Estimation.GeneralizedLinearModelNestedScore

/-!
# The Wald statistic of a linear constraint on a canonical fit

For a canonical fit `β̂_n` on a compact `K` and a constraint matrix `C : Matrix ρ κ ℝ` of full row
rank, the **Wald statistic in constraint form** of the hypothesis `C β = 0` is
`W^C_n = n (C β̂_n)ᵀ (C Âₙ(β̂_n)⁻¹ Cᵀ)⁻¹ (C β̂_n)`, with `Âₙ` the empirical information
`GLM.empiricalInfo`. Only the full fit is needed. This file proves:

* the **convergence in probability of the inverse Gram matrix**
  `(C Âₙ(β̂_n)⁻¹ Cᵀ)⁻¹ → (C A⁻¹ Cᵀ)⁻¹` (`GLM.tendstoInMeasure_constraintGramInv`), from the
  continuity of `M ↦ (C M⁻¹ Cᵀ)⁻¹` at the bread `A` (`GLM.continuousAt_constraintGramInv`);
* the **expansion** `√n C β̂_n = C A⁻¹ Zₙ + o_p(1)` under `C β₀ = 0`
  (`GLM.tendstoInMeasure_sqrt_smul_constraint_sub`);
* `W^C_n - Zₙᵀ A⁻¹ Cᵀ (C A⁻¹ Cᵀ)⁻¹ C A⁻¹ Zₙ → 0` in probability, with no model for the response
  (`GLM.tendstoInMeasure_constraintWald_sub_quadForm`);
* **the chi-squared limit** `W^C_n / φ ⇒ χ²_{dim ρ}` under a correct conditional mean and variance
  `φ b''`, with hypotheses on the full model only (`GLM.tendstoInDistribution_constraintWald`);
* **the equivalence with the nested statistics**: when `C` and a restriction `T` describe the same
  hypothesis (`GLM.IsComplementPair`), `W^C_n - Wₙ`, `W^C_n - Dₙ` and `W^C_n - Sₙ` tend to zero in
  probability, with `Wₙ`, `Dₙ`, `Sₙ` the Wald statistic in difference form, the deviance
  difference and the score statistic of the nested pair
  (`GLM.tendstoInMeasure_constraintWald_sub_nestedWald`,
  `GLM.tendstoInMeasure_constraintWald_sub_nestedDeviance`,
  `GLM.tendstoInMeasure_constraintWald_sub_nestedScore`).

The chi-squared limit uses a restriction `T` with `IsComplementPair C T`
(`GLM.exists_isComplementPair`) only inside the proof: by `GLM.constraintForm_eq` the limiting
quadratic form is the nested form of `T`, whose law is known.

## Main definitions

* `GLM.constraintWald`.

## Main results

* `GLM.continuousAt_constraintGramInv`, `GLM.tendstoInMeasure_constraintGramInv`.
* `GLM.tendstoInMeasure_sqrt_smul_constraint_sub`, `GLM.aemeasurable_constraintWald`.
* `GLM.tendstoInMeasure_constraintWald_sub_quadForm`, `GLM.tendstoInDistribution_constraintWald`.
* `GLM.tendstoInMeasure_constraintWald_sub_nestedWald`,
  `GLM.tendstoInMeasure_constraintWald_sub_nestedDeviance`,
  `GLM.tendstoInMeasure_constraintWald_sub_nestedScore`.

## References

* A. Wald (1943), *Tests of statistical hypotheses concerning several parameters when the number
  of observations is large*, Transactions of the American Mathematical Society 54.
* L. Fahrmeir and H. Kaufmann (1985), *Consistency and asymptotic normality of the maximum
  likelihood estimator in generalized linear models*, Annals of Statistics 13.
* P. McCullagh and J. A. Nelder (1989), *Generalized Linear Models*, 2nd ed., Chapman and Hall.
* A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix ExpDispersion

variable {κ ρ ι : Type*} [Fintype κ] [Fintype ρ] [Fintype ι] [DecidableEq κ] [DecidableEq ρ]
  [DecidableEq ι] {Θ L : Set ℝ} {b : ℝ → ℝ} {K : Set (κ → ℝ)} {K' : Set (ι → ℝ)}

/-- The **Wald statistic in constraint form** `n (C β̂_n)ᵀ (C Âₙ(β̂_n)⁻¹ Cᵀ)⁻¹ (C β̂_n)` of the
hypothesis `C β = 0`, from the canonical fit on `K` of the first `n` records. -/
noncomputable def constraintWald {Ω : Type*} (b : ℝ → ℝ) (Θ : Set ℝ) (K : Set (κ → ℝ))
    (C : Matrix ρ κ ℝ) (O : ℕ → Ω → (κ → ℝ) × ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  quadForm (C * (Matrix.of (empiricalInfo b O n ω (canonicalFit b Θ K O n ω)))⁻¹ * Cᵀ)⁻¹
    (√(n : ℝ) • WithLp.toLp 2 (C *ᵥ canonicalFit b Θ K O n ω))

omit [DecidableEq ι] [Fintype ι] in
/-- The constraint form statistic is `n` times the quadratic form at `C β̂_n`. -/
theorem constraintWald_eq_mul {Ω : Type*} (b : ℝ → ℝ) (Θ : Set ℝ) (K : Set (κ → ℝ))
    (C : Matrix ρ κ ℝ) (O : ℕ → Ω → (κ → ℝ) × ℝ) (n : ℕ) (ω : Ω) :
    constraintWald b Θ K C O n ω = n *
      quadForm (C * (Matrix.of (empiricalInfo b O n ω (canonicalFit b Θ K O n ω)))⁻¹ * Cᵀ)⁻¹
        (WithLp.toLp 2 (C *ᵥ canonicalFit b Θ K O n ω)) := by
  rw [constraintWald, quadForm_smul, Real.sq_sqrt (Nat.cast_nonneg n)]

omit [Fintype ρ] [DecidableEq ρ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
/-- **The inverse of a square array is measurable** as a function of the array. -/
theorem measurable_inv_array [Fintype ρ] [DecidableEq ρ] :
    Measurable fun M : ρ → ρ → ℝ => (fun j k => (Matrix.of M)⁻¹ j k) := by
  have hdet : Continuous fun M : ρ → ρ → ℝ => (Matrix.of M).det :=
    Continuous.matrix_det continuous_id
  have hadj : Continuous fun M : ρ → ρ → ℝ => (fun j k => (Matrix.of M).adjugate j k) :=
    Continuous.matrix_adjugate continuous_id
  refine measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun k => ?_
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact hdet.measurable.inv.mul ((continuous_apply k).comp
    ((continuous_apply j).comp hadj)).measurable

omit [Fintype ι] [DecidableEq ι] in
/-- **The inverse Gram map is measurable**: `M ↦ (C M⁻¹ Cᵀ)⁻¹` on arrays. -/
theorem measurable_constraintGramInv (C : Matrix ρ κ ℝ) :
    Measurable fun M : κ → κ → ℝ =>
      (fun i j => (C * (Matrix.of M)⁻¹ * Cᵀ)⁻¹ i j) := by
  have hmid : Continuous fun X : κ → κ → ℝ => (fun i j => (C * Matrix.of X * Cᵀ) i j) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact (measurable_inv_array (ρ := ρ)).comp (hmid.measurable.comp (measurable_inv_array (ρ := κ)))

omit [Fintype ι] [DecidableEq ι] in
/-- **Continuity of the inverse Gram map** `M ↦ (C M⁻¹ Cᵀ)⁻¹` at a positive definite `A`, for `Cᵀ`
injective. -/
theorem continuousAt_constraintGramInv {A : Matrix κ κ ℝ} (hA : A.PosDef) {C : Matrix ρ κ ℝ}
    (hC : Function.Injective Cᵀ.mulVec) :
    ContinuousAt (fun M : κ → κ → ℝ => (fun i j => (C * (Matrix.of M)⁻¹ * Cᵀ)⁻¹ i j))
      (fun j k => A j k) := by
  have h1 : ContinuousAt (fun M : Matrix κ κ ℝ => M⁻¹) A :=
    continuousAt_matrix_inv A (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hA.det_pos.ne')
  have h3 : ContinuousAt (fun X : Matrix ρ ρ ℝ => X⁻¹) (C * A⁻¹ * Cᵀ) :=
    continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (posDef_mul_inv_mul_transpose hA hC).det_pos.ne')
  have hmid : Continuous fun X : Matrix κ κ ℝ => C * X * Cᵀ :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact ContinuousAt.comp (f := (fun X : Matrix κ κ ℝ => C * X * Cᵀ) ∘ fun M => M⁻¹) h3
    (hmid.continuousAt.comp h1)

section Sample

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → (κ → ℝ) × ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- **The inverse Gram matrix converges in probability**: for an i.i.d. sample whose law
satisfies `FitRegular`, a root `β₀` of the population score interior to `K` and `Cᵀ` injective,
`(C Âₙ(β̂_n)⁻¹ Cᵀ)⁻¹ → (C A⁻¹ Cᵀ)⁻¹` in probability, with `A` the bread at `β₀`. -/
theorem tendstoInMeasure_constraintGramInv (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L) {β₀ : κ → ℝ} (hβ₀ : K ∈ 𝓝 β₀)
    (hscore : popScore (P.map (O 0)) b β₀ = 0) {C : Matrix ρ κ ℝ}
    (hC : Function.Injective Cᵀ.mulVec) :
    TendstoInMeasure P (fun n ω => fun i j =>
      (C * (Matrix.of (empiricalInfo b O n ω (canonicalFit b Θ K O n ω)))⁻¹ * Cᵀ)⁻¹ i j) atTop
      (fun _ => fun i j => (C * (glmBread (P.map (O 0)) b β₀)⁻¹ * Cᵀ)⁻¹ i j) := by
  have : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  have hβK : β₀ ∈ K := mem_of_mem_nhds hβ₀
  have hcons := tendstoInMeasure_canonicalFit hO h hβK hscore
  have hinfo := tendstoInMeasure_empiricalInfo hO h hβ₀ hcons
  exact hinfo.comp_continuousAt (continuousAt_constraintGramInv (h.posDef_glmBread hβK) hC)

omit [Fintype ι] [DecidableEq ι] [DecidableEq ρ] in
/-- **The expansion of the constrained coefficient**: under `C β₀ = 0`,
`√n C β̂_n - C A⁻¹ Zₙ → 0` in probability, with `A` the bread at `β₀` and
`Zₙ = √n n⁻¹ ∑_{i < n} ψ(Oᵢ, β₀)`, under the hypotheses of
`tendstoInMeasure_sqrt_smul_canonicalFit_sub`. -/
theorem tendstoInMeasure_sqrt_smul_constraint_sub (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (P.map (O 0))) {β₀ : κ → ℝ} (hβ₀ : K ∈ 𝓝 β₀)
    (hscore : popScore (P.map (O 0)) b β₀ = 0) (C : Matrix ρ κ ℝ) (hH0 : C *ᵥ β₀ = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      √(n : ℝ) • (WithLp.toLp 2 (C *ᵥ canonicalFit b Θ K O n ω) : EuclideanSpace ℝ ρ) -
      WithLp.toLp 2 ((C * (glmBread (P.map (O 0)) b β₀)⁻¹) *ᵥ
        WithLp.ofLp (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          glmEstFun b (O i ω) (WithLp.toLp 2 β₀))))) atTop (fun _ => 0) := by
  have E := tendstoInMeasure_sqrt_smul_canonicalFit_sub hO h hY2 hβ₀ hscore
  have hg : Continuous fun w : EuclideanSpace ℝ κ => (WithLp.toLp 2 (C *ᵥ WithLp.ofLp w) :
      EuclideanSpace ℝ ρ) :=
    (PiLp.continuous_toLp 2 _).comp
      (Continuous.matrix_mulVec continuous_const (PiLp.continuous_ofLp 2 _))
  have E' := E.comp_continuousAt hg.continuousAt
  refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => by ext; simp) E'
  ext k
  simp only [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_sub, WithLp.ofLp_smul,
    mulVec_sub, mulVec_smul, hH0, sub_zero, mulVec_mulVec, PiLp.sub_apply, Pi.sub_apply]

/-- **The constraint form statistic is a quadratic form of the score up to `o_p(1)`.** For an
i.i.d. sample whose law satisfies `FitRegular` with a square integrable response, a root `β₀` of
the population score interior to `K`, `Cᵀ` injective and `C β₀ = 0`,
`W^C_n - Zₙᵀ A⁻¹ Cᵀ (C A⁻¹ Cᵀ)⁻¹ C A⁻¹ Zₙ → 0` in probability, with `A` the bread at `β₀`. No model
for the response is assumed. -/
theorem tendstoInMeasure_constraintWald_sub_quadForm (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (P.map (O 0))) {β₀ : κ → ℝ} (hβ₀ : K ∈ 𝓝 β₀)
    (hscore : popScore (P.map (O 0)) b β₀ = 0) {C : Matrix ρ κ ℝ}
    (hC : Function.Injective Cᵀ.mulVec) (hH0 : C *ᵥ β₀ = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => constraintWald b Θ K C O n ω -
      quadForm ((glmBread (P.map (O 0)) b β₀)⁻¹ * constraintForm (glmBread (P.map (O 0)) b β₀) C *
        (glmBread (P.map (O 0)) b β₀)⁻¹)
        (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          glmEstFun b (O i ω) (WithLp.toLp 2 β₀)))) atTop (fun _ => 0) := by
  have : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  have hβK : β₀ ∈ K := mem_of_mem_nhds hβ₀
  set A := glmBread (P.map (O 0)) b β₀ with hAdef
  set Z : ℕ → Ω → EuclideanSpace ℝ κ := fun n ω => √(n : ℝ) • ((n : ℝ)⁻¹ •
    ∑ i ∈ Finset.range n, glmEstFun b (O i ω) (WithLp.toLp 2 β₀)) with hZ
  have hzero := integral_glmEstFun_eq_zero hO h hβK hscore
  have hclt := hO.tendstoInDistribution_multivariateGaussian
    (measurable_glmEstFun b (WithLp.toLp 2 β₀)) (memLp_glmEstFun hO h hY2 hβK) HasLaw.id
  simp only [hzero, sub_zero] at hclt
  have hZb : BoundedInProbability P (fun n ω => ‖Z n ω‖) := hclt.boundedInProbability
  set F : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ρ :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (C * A⁻¹)) with hF
  have hFapp : ∀ z, F z = WithLp.toLp 2 ((C * A⁻¹) *ᵥ WithLp.ofLp z) := fun z => rfl
  have hcb : BoundedInProbability P (fun n ω => ‖F (Z n ω)‖) := by
    refine boundedInProbability_of_abs_le (hZb.const_mul (c := fun _ => ‖F‖) (B := ‖F‖)
      (Eventually.of_forall fun _ => le_of_eq (abs_norm _))) fun n ω => ?_
    rw [abs_norm, abs_of_nonneg (by positivity)]
    exact F.le_opNorm _
  have hac : TendstoInMeasure P (fun (n : ℕ) ω =>
      √(n : ℝ) • (WithLp.toLp 2 (C *ᵥ canonicalFit b Θ K O n ω) : EuclideanSpace ℝ ρ) -
        F (Z n ω)) atTop (fun _ => 0) := by
    simp only [hFapp]
    exact tendstoInMeasure_sqrt_smul_constraint_sub hO h hY2 hβ₀ hscore C hH0
  have hinv := tendstoInMeasure_constraintGramInv hO h hβ₀ hscore hC
  have hQ := tendstoInMeasure_quadForm_sub_quadForm hinv hac hcb
  refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => rfl) hQ
  simp only [constraintWald]
  congr 1
  rw [hFapp, quadForm_toLp_mulVec, transpose_mul, transpose_nonsing_inv, ← hAdef,
    transpose_glmBread, constraintForm]
  simp only [Matrix.mul_assoc]
  rfl

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure P] in
/-- **The constraint form statistic is almost everywhere measurable.** -/
theorem aemeasurable_constraintWald (hO : IsIIDSample O P) (h : FitRegular (P.map (O 0)) b Θ K L)
    (hne : K.Nonempty) (C : Matrix ρ κ ℝ) (n : ℕ) :
    AEMeasurable (constraintWald b Θ K C O n) P := by
  have hβ := aemeasurable_canonicalFit h.cumulant h.isCompact hne (fun i => hO.aemeasurable i) n
  have hdot : Measurable fun p : ((κ → ℝ) × ℝ) × (κ → ℝ) => p.1.1 ⬝ᵥ p.2 :=
    ((continuous_fst.comp continuous_fst).dotProduct continuous_snd).measurable
  have hinfo : Measurable fun p : ((κ → ℝ) × ℝ) × (κ → ℝ) => infoArray b p.1 p.2 :=
    measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun k =>
      (((measurable_deriv _).comp hdot).mul
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))).mul
        ((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst))
  have hM : AEMeasurable (fun ω => empiricalInfo b O n ω (canonicalFit b Θ K O n ω)) P :=
    (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      hinfo.comp_aemeasurable ((hO.aemeasurable i).prodMk hβ)).const_smul ((n : ℝ)⁻¹)
  have hv : AEMeasurable (fun ω => √(n : ℝ) •
      (WithLp.toLp 2 (C *ᵥ canonicalFit b Θ K O n ω) : EuclideanSpace ℝ ρ)) P :=
    ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      ((Continuous.matrix_mulVec continuous_const continuous_id).measurable.comp_aemeasurable
        hβ)).const_smul (√(n : ℝ))
  have hq : Continuous fun p : (ρ → ρ → ℝ) × EuclideanSpace ℝ ρ =>
      quadForm (Matrix.of p.1) p.2 :=
    ((PiLp.continuous_ofLp 2 _).comp continuous_snd).dotProduct
      (Continuous.matrix_mulVec continuous_fst ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  exact hq.measurable.comp_aemeasurable
    (((measurable_constraintGramInv C).comp_aemeasurable hM).prodMk hv)

/-- The limit form of the constraint statistic is the nested form of a complementary
restriction: `A⁻¹ Cᵀ (C A⁻¹ Cᵀ)⁻¹ C A⁻¹ = A⁻¹ - T (Tᵀ A T)⁻¹ Tᵀ`. -/
theorem inv_mul_constraintForm_mul_inv {C : Matrix ρ κ ℝ} {T : Matrix κ ι ℝ}
    (hCT : IsComplementPair C T) {A : Matrix κ κ ℝ} (hA : A.PosDef) :
    A⁻¹ * constraintForm A C * A⁻¹ = nestedForm A T := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA.det_pos.ne'
  rw [constraintForm_eq hCT hA, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv A hAu,
    Matrix.mul_one, ← Matrix.mul_assoc, nonsing_inv_mul A hAu, Matrix.one_mul]

variable {R : Measure (κ → ℝ)} [IsProbabilityMeasure R] {η : Kernel (κ → ℝ) ℝ}
  [IsMarkovKernel η]

omit [Fintype ι] [DecidableEq ι] in
/-- **The chi-squared limit of the Wald statistic in constraint form.** For an i.i.d. sample with
law `R ⊗ η` satisfying `FitRegular` on `K` with a square integrable response, `β₀` interior to
`K`, a correct conditional mean `∫ y dη x = b'(x ⬝ β₀)` and conditional variance
`∫ (y - b'(x ⬝ β₀))² dη x = φ b''(x ⬝ β₀)` with `φ > 0`, a constraint `C` with `Cᵀ` injective and
the hypothesis `C β₀ = 0`, `W^C_n / φ ⇒ χ²_{dim ρ}`. Only the full fit enters. -/
theorem tendstoInDistribution_constraintWald (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = R ⊗ₘ η) (h : FitRegular (R ⊗ₘ η) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (R ⊗ₘ η)) {β₀ : κ → ℝ} (hβ₀ : K ∈ 𝓝 β₀)
    (hmean : ∀ᵐ x ∂R, ∫ y, y ∂(η x) = deriv b (x ⬝ᵥ β₀)) {φ : ℝ} (hφ : 0 < φ)
    (hvar : ∀ᵐ x ∂R, ∫ y, (y - deriv b (x ⬝ᵥ β₀)) ^ 2 ∂(η x) = φ * deriv (deriv b) (x ⬝ᵥ β₀))
    {C : Matrix ρ κ ℝ} (hC : Function.Injective Cᵀ.mulVec) (hH0 : C *ᵥ β₀ = 0)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquared (Fintype.card ρ)) P') :
    TendstoInDistribution (fun (n : ℕ) ω => constraintWald b Θ K C O n ω / φ)
      atTop W (fun _ => P) P' := by
  obtain ⟨T, hCT⟩ := exists_isComplementPair hC
  have hβK : β₀ ∈ K := mem_of_mem_nhds hβ₀
  have hcard : Fintype.card κ - Fintype.card
      (Fin (Module.finrank ℝ (LinearMap.ker C.mulVecLin))) = Fintype.card ρ := by
    have := hCT.card_add_card
    omega
  have hA := h.posDef_glmBread hβK
  have hY := tendstoInDistribution_quadForm_nestedForm_score hO hlaw h hY2 hβK hmean hφ hvar
    hCT.injective_restrict (W := W) (by rw [hcard]; exact hW)
  have hscore := popScore_compProd_eq_zero h hβK hmean
  rw [inv_mul_constraintForm_mul_inv hCT hA |>.symm] at hY
  rw [← hlaw] at h hY2 hscore hY
  have hD := (tendstoInMeasure_constraintWald_sub_quadForm hO h hY2 hβ₀ hscore hC hH0).const_mul
    φ⁻¹
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ W hY ?_ fun n =>
    (aemeasurable_constraintWald hO h ⟨β₀, hβK⟩ C n).div_const φ
  refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => by simp) hD
  simp only [Pi.sub_apply, quadForm_smul_matrix]
  rw [div_eq_inv_mul]
  ring

/-! ### The equivalence with the nested statistics -/

omit [DecidableEq ι] in
/-- **The constraint form and the difference form of the Wald statistic differ by `o_p(1)`.**
Under the hypotheses of `tendstoInMeasure_nestedWald_sub_quadForm`, for a constraint `C` with
`IsComplementPair C T`, `W^C_n - Wₙ → 0` in probability. The hypothesis `C β₀ = 0` follows from
`β₀ = T γ₀` and `C T = 0`. -/
theorem tendstoInMeasure_constraintWald_sub_nestedWald (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (P.map (O 0))) {C : Matrix ρ κ ℝ}
    {T : Matrix κ ι ℝ} (hCT : IsComplementPair C T) (hK' : IsCompact K')
    (hmaps : MapsTo T.mulVec K' K) {γ₀ : ι → ℝ} (hγ₀ : K' ∈ 𝓝 γ₀) (hβ₀ : K ∈ 𝓝 (T *ᵥ γ₀))
    (hscore : popScore (P.map (O 0)) b (T *ᵥ γ₀) = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => constraintWald b Θ K C O n ω -
      nestedWald b Θ K K' T O n ω) atTop (fun _ => 0) := by
  classical
  have : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  have hH0 : C *ᵥ (T *ᵥ γ₀) = 0 := by rw [mulVec_mulVec, hCT.mul_eq_zero, zero_mulVec]
  have hA := h.posDef_glmBread (mem_of_mem_nhds hβ₀)
  have h1 := tendstoInMeasure_constraintWald_sub_quadForm hO h hY2 hβ₀ hscore
    hCT.injective_transpose hH0
  rw [inv_mul_constraintForm_mul_inv hCT hA] at h1
  have h2 := tendstoInMeasure_nestedWald_sub_quadForm hO h hY2 hCT.injective_restrict hK' hmaps
    hγ₀ hβ₀ hscore
  exact TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => by simp)
    (ae_of_all _ fun ω => by simp) (h1.sub h2)

omit [DecidableEq ι] in
/-- **The constraint form statistic and the deviance difference differ by `o_p(1)`**, under the
hypotheses of `tendstoInMeasure_constraintWald_sub_nestedWald`. -/
theorem tendstoInMeasure_constraintWald_sub_nestedDeviance (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (P.map (O 0))) {C : Matrix ρ κ ℝ}
    {T : Matrix κ ι ℝ} (hCT : IsComplementPair C T) (hK' : IsCompact K')
    (hmaps : MapsTo T.mulVec K' K) {γ₀ : ι → ℝ} (hγ₀ : K' ∈ 𝓝 γ₀) (hβ₀ : K ∈ 𝓝 (T *ᵥ γ₀))
    (hscore : popScore (P.map (O 0)) b (T *ᵥ γ₀) = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => constraintWald b Θ K C O n ω -
      nestedDeviance b Θ K K' T O n ω) atTop (fun _ => 0) := by
  classical
  exact TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => by simp)
    (ae_of_all _ fun ω => by simp)
    ((tendstoInMeasure_constraintWald_sub_nestedWald hO h hY2 hCT hK' hmaps hγ₀ hβ₀ hscore).add
      (tendstoInMeasure_nestedWald_sub_nestedDeviance hO h hY2 hCT.injective_restrict hK' hmaps
        hγ₀ hβ₀ hscore))

omit [DecidableEq ι] in
/-- **The constraint form statistic and the score statistic differ by `o_p(1)`**, under the
hypotheses of `tendstoInMeasure_constraintWald_sub_nestedWald`. -/
theorem tendstoInMeasure_constraintWald_sub_nestedScore (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (P.map (O 0))) {C : Matrix ρ κ ℝ}
    {T : Matrix κ ι ℝ} (hCT : IsComplementPair C T) (hK' : IsCompact K')
    (hmaps : MapsTo T.mulVec K' K) {γ₀ : ι → ℝ} (hγ₀ : K' ∈ 𝓝 γ₀) (hβ₀ : K ∈ 𝓝 (T *ᵥ γ₀))
    (hscore : popScore (P.map (O 0)) b (T *ᵥ γ₀) = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => constraintWald b Θ K C O n ω -
      nestedScore b Θ K' T O n ω) atTop (fun _ => 0) := by
  classical
  exact TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => by simp)
    (ae_of_all _ fun ω => by simp)
    ((tendstoInMeasure_constraintWald_sub_nestedWald hO h hY2 hCT hK' hmaps hγ₀ hβ₀ hscore).sub
      (tendstoInMeasure_nestedScore_sub_nestedWald hO h hY2 hCT.injective_restrict hK' hmaps
        hγ₀ hβ₀ hscore))

end Sample

end GLM

end CausalInference
