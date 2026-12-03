/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelNested

/-!
# The Wald statistic of a nested pair of canonical fits

For the nested pair of `GLM.nestedDeviance`, the **Wald statistic in difference form**
`Wₙ = n (β̂_n - T γ̂_n)ᵀ Âₙ(β̂_n) (β̂_n - T γ̂_n)`, with `Âₙ(β) = n⁻¹ ∑_{i < n} b''(Xᵢ ⬝ β) Xᵢ Xᵢᵀ`
the empirical information, satisfies:

* `Wₙ - Zₙᵀ N Zₙ → 0` in probability with the same nested form `N = A⁻¹ - T (Tᵀ A T)⁻¹ Tᵀ` and
  normalized score `Zₙ` as the deviance difference (`tendstoInMeasure_nestedWald_sub_quadForm`),
  with no model for the response;
* `Wₙ - Dₙ → 0` in probability (`tendstoInMeasure_nestedWald_sub_nestedDeviance`);
* `Wₙ / φ ⇒ χ²_{dim κ - dim ι}` under the hypotheses of Wilks's theorem
  (`tendstoInDistribution_nestedWald`).

The proof combines the linear expansions `√n (β̂_n - β₀) = A⁻¹ Zₙ + o_p(1)` and
`√n (T γ̂_n - T γ₀) = T (Tᵀ A T)⁻¹ Tᵀ Zₙ + o_p(1)`, the convergence of the empirical information
and the identity `N A N = N`.

## Main definitions

* `GLM.nestedWald`.

## Main results

* `GLM.nestedForm_mul_mul_nestedForm`, `GLM.tendstoInMeasure_sqrt_smul_restrictedFit_sub`.
* `GLM.tendstoInMeasure_nestedWald_sub_quadForm`,
  `GLM.tendstoInMeasure_nestedWald_sub_nestedDeviance`, `GLM.tendstoInDistribution_nestedWald`.

## References

* A. Wald (1943), *Tests of statistical hypotheses concerning several parameters when the number
  of observations is large*, Transactions of the American Mathematical Society 54.
* A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix ExpDispersion

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {Θ L : Set ℝ} {b : ℝ → ℝ} {K : Set (κ → ℝ)} {K' : Set (ι → ℝ)}

/-! ### Algebra of the nested form -/

/-- The nested form of a symmetric matrix is symmetric. -/
theorem transpose_nestedForm {A : Matrix κ κ ℝ} (hA : Aᵀ = A) (T : Matrix κ ι ℝ) :
    (nestedForm A T)ᵀ = nestedForm A T := by
  simp only [nestedForm, transpose_sub, transpose_mul, transpose_nonsing_inv, hA,
    transpose_transpose, Matrix.mul_assoc]

/-- **The nested form is a generalized inverse**: `N A N = N`. -/
theorem nestedForm_mul_mul_nestedForm {A : Matrix κ κ ℝ} (hA : IsUnit A.det)
    {T : Matrix κ ι ℝ} (hM : IsUnit (Tᵀ * A * T).det) :
    nestedForm A T * A * nestedForm A T = nestedForm A T := by
  have hM' : IsUnit (Tᵀ * (A * T)).det := by rwa [← Matrix.mul_assoc]
  have k1 : ∀ X : Matrix κ κ ℝ, A⁻¹ * (A * X) = X := fun X => by
    rw [← Matrix.mul_assoc, nonsing_inv_mul A hA, Matrix.one_mul]
  have k2 : A * A⁻¹ = 1 := mul_nonsing_inv A hA
  have k3 : ∀ X : Matrix ι κ ℝ, (Tᵀ * (A * T))⁻¹ * (Tᵀ * (A * (T * X))) = X := fun X => by
    rw [show Tᵀ * (A * (T * X)) = Tᵀ * (A * T) * X by simp only [Matrix.mul_assoc],
      ← Matrix.mul_assoc, nonsing_inv_mul _ hM', Matrix.one_mul]
  simp only [nestedForm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, k1, k2, k3,
    Matrix.mul_one]
  abel

omit [DecidableEq κ] in
/-- A quadratic form at `B z` is the quadratic form of `Bᵀ C B` at `z`. -/
theorem quadForm_mulVec (C : Matrix κ κ ℝ) (B : Matrix κ κ ℝ) (z : EuclideanSpace ℝ κ) :
    quadForm C (WithLp.toLp 2 (B *ᵥ WithLp.ofLp z)) = quadForm (Bᵀ * C * B) z := by
  simp only [quadForm]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (WithLp.ofLp z) Bᵀ, vecMul_transpose]

/-- The Wald limit form: `(N z)ᵀ A (N z) = zᵀ N z` for a symmetric invertible `A` and an
invertible `Tᵀ A T`. -/
theorem quadForm_nestedForm_mulVec {A : Matrix κ κ ℝ} (hAs : Aᵀ = A) (hA : IsUnit A.det)
    {T : Matrix κ ι ℝ} (hM : IsUnit (Tᵀ * A * T).det) (z : EuclideanSpace ℝ κ) :
    quadForm A (WithLp.toLp 2 (nestedForm A T *ᵥ WithLp.ofLp z)) =
      quadForm (nestedForm A T) z := by
  rw [quadForm_mulVec, transpose_nestedForm hAs, nestedForm_mul_mul_nestedForm hA hM]

/-! ### The Wald statistic -/

/-- The **Wald statistic in difference form** `n (β̂_n - T γ̂_n)ᵀ Âₙ(β̂_n) (β̂_n - T γ̂_n)`. -/
noncomputable def nestedWald {Ω : Type*} (b : ℝ → ℝ) (Θ : Set ℝ) (K : Set (κ → ℝ))
    (K' : Set (ι → ℝ)) (T : Matrix κ ι ℝ) (O : ℕ → Ω → (κ → ℝ) × ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  quadForm (Matrix.of (empiricalInfo b O n ω (canonicalFit b Θ K O n ω)))
    (√(n : ℝ) • (WithLp.toLp 2 (canonicalFit b Θ K O n ω) -
      WithLp.toLp 2 (T *ᵥ canonicalFit b Θ K' (fun i ω => restrictRecord T (O i ω)) n ω)))

section Sample

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → (κ → ℝ) × ℝ}

omit [DecidableEq κ] in
/-- **The linear expansion of the restricted fit in the full coordinates**:
`√n (T γ̂_n - T γ₀) - T (Tᵀ A T)⁻¹ Tᵀ Zₙ → 0` in probability, under the hypotheses of
`tendstoInMeasure_nestedDeviance_sub_quadForm`. -/
theorem tendstoInMeasure_sqrt_smul_restrictedFit_sub (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (P.map (O 0))) {T : Matrix κ ι ℝ}
    (hT : Function.Injective T.mulVec) (hK' : IsCompact K') (hmaps : MapsTo T.mulVec K' K)
    {γ₀ : ι → ℝ} (hγ₀ : K' ∈ 𝓝 γ₀) (hβK : T *ᵥ γ₀ ∈ K)
    (hscore : popScore (P.map (O 0)) b (T *ᵥ γ₀) = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) • (WithLp.toLp 2 (T *ᵥ canonicalFit b Θ K'
        (fun i ω => restrictRecord T (O i ω)) n ω) - WithLp.toLp 2 (T *ᵥ γ₀)) -
      WithLp.toLp 2 ((T * (Tᵀ * glmBread (P.map (O 0)) b (T *ᵥ γ₀) * T)⁻¹ * Tᵀ) *ᵥ
        WithLp.ofLp (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          glmEstFun b (O i ω) (WithLp.toLp 2 (T *ᵥ γ₀)))))) atTop (fun _ => 0) := by
  classical
  have : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  set O' : ℕ → Ω → (ι → ℝ) × ℝ := fun i ω => restrictRecord T (O i ω) with hO'def
  have hO' : IsIIDSample O' P := hO.comp (measurable_restrictRecord T)
  have hlaw' : P.map (O' 0) = (P.map (O 0)).map (restrictRecord T) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_restrictRecord T).aemeasurable
      (hO.aemeasurable 0)).symm
  have h' : FitRegular (P.map (O' 0)) b Θ K' L := by
    rw [hlaw']; exact h.restrict hT hK' hmaps
  have hY2' : MemLp (fun q : (ι → ℝ) × ℝ => q.2) 2 (P.map (O' 0)) := by
    rw [hlaw']; exact memLp_map_restrictRecord T hY2
  have hscore' : popScore (P.map (O' 0)) b γ₀ = 0 := by
    rw [hlaw']; exact popScore_map_restrictRecord_eq_zero h T hβK hscore
  have hbread : glmBread (P.map (O' 0)) b γ₀ = Tᵀ * glmBread (P.map (O 0)) b (T *ᵥ γ₀) * T := by
    rw [hlaw']; exact glmBread_map_restrictRecord h T hβK
  have E2 := tendstoInMeasure_sqrt_smul_canonicalFit_sub hO' h' hY2' hγ₀ hscore'
  rw [hbread] at E2
  have hg : Continuous fun w : EuclideanSpace ℝ ι => (WithLp.toLp 2 (T *ᵥ WithLp.ofLp w) :
      EuclideanSpace ℝ κ) :=
    (PiLp.continuous_toLp 2 _).comp
      (Continuous.matrix_mulVec continuous_const (PiLp.continuous_ofLp 2 _))
  have E := E2.comp_continuousAt hg.continuousAt
  refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => by simp) E
  ext k
  simp only [hO'def, glmEstFun_restrictRecord, map_sum, map_smul, Matrix.toEuclideanCLM_toLp,
    Matrix.toLpLin_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_sum,
    mulVec_sub, mulVec_smul, mulVec_mulVec, Matrix.mulVec_sum, Matrix.mul_assoc]

/-- **The Wald statistic is the nested quadratic form of the score up to `o_p(1)`.** Under the
hypotheses of `tendstoInMeasure_nestedDeviance_sub_quadForm`, with no model for the response,
`Wₙ - Zₙᵀ (A⁻¹ - T (Tᵀ A T)⁻¹ Tᵀ) Zₙ → 0` in probability. -/
theorem tendstoInMeasure_nestedWald_sub_quadForm (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (P.map (O 0))) {T : Matrix κ ι ℝ}
    (hT : Function.Injective T.mulVec) (hK' : IsCompact K') (hmaps : MapsTo T.mulVec K' K)
    {γ₀ : ι → ℝ} (hγ₀ : K' ∈ 𝓝 γ₀) (hβ₀ : K ∈ 𝓝 (T *ᵥ γ₀))
    (hscore : popScore (P.map (O 0)) b (T *ᵥ γ₀) = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => nestedWald b Θ K K' T O n ω -
      quadForm (nestedForm (glmBread (P.map (O 0)) b (T *ᵥ γ₀)) T)
        (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          glmEstFun b (O i ω) (WithLp.toLp 2 (T *ᵥ γ₀))))) atTop (fun _ => 0) := by
  have : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  have hβK : T *ᵥ γ₀ ∈ K := mem_of_mem_nhds hβ₀
  set A := glmBread (P.map (O 0)) b (T *ᵥ γ₀) with hAdef
  have hApd := h.posDef_glmBread hβK
  have hA : IsUnit A.det := isUnit_iff_ne_zero.2 hApd.det_pos.ne'
  have hM : IsUnit (Tᵀ * A * T).det := by
    have := hApd.conjTranspose_mul_mul_same hT
    rw [conjTranspose_eq_transpose_of_trivial] at this
    exact isUnit_iff_ne_zero.2 this.det_pos.ne'
  set Z : ℕ → Ω → EuclideanSpace ℝ κ := fun n ω => √(n : ℝ) • ((n : ℝ)⁻¹ •
    ∑ i ∈ Finset.range n, glmEstFun b (O i ω) (WithLp.toLp 2 (T *ᵥ γ₀))) with hZ
  have hzero := integral_glmEstFun_eq_zero hO h hβK hscore
  have hclt := hO.tendstoInDistribution_multivariateGaussian
    (measurable_glmEstFun b (WithLp.toLp 2 (T *ᵥ γ₀))) (memLp_glmEstFun hO h hY2 hβK) HasLaw.id
  simp only [hzero, sub_zero] at hclt
  have hZb : BoundedInProbability P (fun n ω => ‖Z n ω‖) := hclt.boundedInProbability
  set G := Matrix.toEuclideanCLM (𝕜 := ℝ) (nestedForm A T) with hG
  have hcb : BoundedInProbability P (fun n ω => ‖G (Z n ω)‖) := by
    refine boundedInProbability_of_abs_le (hZb.const_mul (c := fun _ => ‖G‖) (B := ‖G‖)
      (Eventually.of_forall fun _ => le_of_eq (abs_norm _))) fun n ω => ?_
    rw [abs_norm, abs_of_nonneg (by positivity)]
    exact G.le_opNorm _
  have hexp1 := tendstoInMeasure_sqrt_smul_canonicalFit_sub hO h hY2 hβ₀ hscore
  have hexp2 := tendstoInMeasure_sqrt_smul_restrictedFit_sub hO h hY2 hT hK' hmaps hγ₀ hβK hscore
  have hac : TendstoInMeasure P (fun (n : ℕ) ω =>
      √(n : ℝ) • (WithLp.toLp 2 (canonicalFit b Θ K O n ω) - WithLp.toLp 2
        (T *ᵥ canonicalFit b Θ K' (fun i ω => restrictRecord T (O i ω)) n ω)) -
        G (Z n ω)) atTop (fun _ => 0) := by
    refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_)
      (ae_of_all _ fun ω => by simp) (hexp1.sub hexp2)
    have hGZ : G (Z n ω) = Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ (Z n ω) -
        WithLp.toLp 2 ((T * (Tᵀ * A * T)⁻¹ * Tᵀ) *ᵥ WithLp.ofLp (Z n ω)) := by
      rw [hG, nestedForm, map_sub]
      rfl
    simp only [Pi.sub_apply]
    rw [hGZ, smul_sub, smul_sub, smul_sub]
    abel
  have hcons := tendstoInMeasure_canonicalFit hO h hβK hscore
  have hinfo := tendstoInMeasure_empiricalInfo hO h hβ₀ hcons
  have hQ := tendstoInMeasure_quadForm_sub_quadForm hinfo hac hcb
  refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => rfl) hQ
  simp only [nestedWald]
  congr 1
  rw [← quadForm_nestedForm_mulVec (transpose_glmBread _ _ _) hA hM]
  rfl

omit [DecidableEq κ] [DecidableEq ι] [IsProbabilityMeasure P] in
/-- **The Wald statistic is almost everywhere measurable.** -/
theorem aemeasurable_nestedWald (hO : IsIIDSample O P) (h : FitRegular (P.map (O 0)) b Θ K L)
    {T : Matrix κ ι ℝ} (hK' : IsCompact K') (hne' : K'.Nonempty) (hmaps : MapsTo T.mulVec K' K)
    (n : ℕ) : AEMeasurable (nestedWald b Θ K K' T O n) P := by
  have hne : K.Nonempty := hne'.image _ |>.mono (image_subset_iff.2 hmaps)
  have hO' : ∀ i, AEMeasurable (fun ω => restrictRecord T (O i ω)) P := fun i =>
    (measurable_restrictRecord T).comp_aemeasurable (hO.aemeasurable i)
  have hβ := aemeasurable_canonicalFit h.cumulant h.isCompact hne (fun i => hO.aemeasurable i) n
  have hγ : AEMeasurable (fun ω => T *ᵥ canonicalFit b Θ K'
      (fun i ω => restrictRecord T (O i ω)) n ω) P :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable.comp_aemeasurable
      (aemeasurable_canonicalFit h.cumulant hK' hne' hO' n)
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
  have hv : AEMeasurable (fun ω => √(n : ℝ) • (WithLp.toLp 2 (canonicalFit b Θ K O n ω) -
      WithLp.toLp 2 (T *ᵥ canonicalFit b Θ K' (fun i ω => restrictRecord T (O i ω)) n ω) :
        EuclideanSpace ℝ κ)) P :=
    (((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hβ).sub
      ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hγ)).const_smul (√(n : ℝ))
  have hq : Continuous fun p : (κ → κ → ℝ) × EuclideanSpace ℝ κ =>
      quadForm (Matrix.of p.1) p.2 :=
    ((PiLp.continuous_ofLp 2 _).comp continuous_snd).dotProduct
      (Continuous.matrix_mulVec continuous_fst ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  exact hq.measurable.comp_aemeasurable (hM.prodMk hv)

omit [DecidableEq κ] [DecidableEq ι] in
/-- **The Wald statistic and the deviance difference differ by `o_p(1)`**, under the hypotheses
of `tendstoInMeasure_nestedDeviance_sub_quadForm`. -/
theorem tendstoInMeasure_nestedWald_sub_nestedDeviance (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (P.map (O 0))) {T : Matrix κ ι ℝ}
    (hT : Function.Injective T.mulVec) (hK' : IsCompact K') (hmaps : MapsTo T.mulVec K' K)
    {γ₀ : ι → ℝ} (hγ₀ : K' ∈ 𝓝 γ₀) (hβ₀ : K ∈ 𝓝 (T *ᵥ γ₀))
    (hscore : popScore (P.map (O 0)) b (T *ᵥ γ₀) = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => nestedWald b Θ K K' T O n ω -
      nestedDeviance b Θ K K' T O n ω) atTop (fun _ => 0) := by
  classical
  exact TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => by simp)
    (ae_of_all _ fun ω => by simp)
    ((tendstoInMeasure_nestedWald_sub_quadForm hO h hY2 hT hK' hmaps hγ₀ hβ₀ hscore).sub
      (tendstoInMeasure_nestedDeviance_sub_quadForm hO h hY2 hT hK' hmaps hγ₀ hβ₀ hscore))

variable {R : Measure (κ → ℝ)} [IsProbabilityMeasure R] {η : Kernel (κ → ℝ) ℝ}
  [IsMarkovKernel η]

omit [DecidableEq κ] [DecidableEq ι] in
/-- **The chi-squared limit of the Wald statistic.** Under the hypotheses of
`tendstoInDistribution_nestedDeviance`, `Wₙ / φ ⇒ χ²_{dim κ - dim ι}`. -/
theorem tendstoInDistribution_nestedWald (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = R ⊗ₘ η) (h : FitRegular (R ⊗ₘ η) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (R ⊗ₘ η)) {T : Matrix κ ι ℝ}
    (hT : Function.Injective T.mulVec) (hK' : IsCompact K') (hmaps : MapsTo T.mulVec K' K)
    {γ₀ : ι → ℝ} (hγ₀ : K' ∈ 𝓝 γ₀) (hβ₀ : K ∈ 𝓝 (T *ᵥ γ₀))
    (hmean : ∀ᵐ x ∂R, ∫ y, y ∂(η x) = deriv b (x ⬝ᵥ T *ᵥ γ₀)) {φ : ℝ} (hφ : 0 < φ)
    (hvar : ∀ᵐ x ∂R, ∫ y, (y - deriv b (x ⬝ᵥ T *ᵥ γ₀)) ^ 2 ∂(η x) =
      φ * deriv (deriv b) (x ⬝ᵥ T *ᵥ γ₀))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquared (Fintype.card κ - Fintype.card ι)) P') :
    TendstoInDistribution (fun (n : ℕ) ω => nestedWald b Θ K K' T O n ω / φ)
      atTop W (fun _ => P) P' := by
  classical
  have hD := tendstoInDistribution_nestedDeviance hO hlaw h hY2 hT hK' hmaps hγ₀ hβ₀ hmean hφ
    hvar hW
  have hβK : T *ᵥ γ₀ ∈ K := mem_of_mem_nhds hβ₀
  have hscore := popScore_compProd_eq_zero h hβK hmean
  rw [← hlaw] at h hY2 hscore
  have hWD := (tendstoInMeasure_nestedWald_sub_nestedDeviance hO h hY2 hT hK' hmaps hγ₀ hβ₀
    hscore).const_mul φ⁻¹
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ W hD ?_ fun n =>
    (aemeasurable_nestedWald hO h hK' ⟨γ₀, mem_of_mem_nhds hγ₀⟩ hmaps n).div_const φ
  refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => by simp) hWD
  simp only [Pi.sub_apply]
  ring

end Sample

end GLM

end CausalInference
