/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelNestedExpansion
public import CausalInference.Estimation.GeneralizedLinearModelNestedRestrict

/-!
# The large sample law of the deviance difference of nested canonical fits

Let the full canonical model have coefficients in a compact `K ⊆ ℝ^κ` and the restricted model
the coefficients `T γ` with `γ` in a compact `K' ⊆ ℝ^ι` that `T : Matrix κ ι ℝ`, of full column
rank, maps into `K`. Write `β̂_n` for the full fit and `γ̂_n` for the fit of the restricted
records `(Tᵀ X, Y)`. The **deviance difference** is
`Dₙ = 2 (S_n(β̂_n) - S_n(T γ̂_n))`, `S_n` the criterion of the first `n` records.

* **Without a model for the response** (`tendstoInMeasure_nestedDeviance_sub_quadForm`): if the
  population score has a root `T γ₀` with `γ₀` interior to `K'` and `T γ₀` interior to `K`, then
  `Dₙ - Zₙᵀ N Zₙ → 0` in probability, `Zₙ` the normalized score at `T γ₀` and
  `N = A⁻¹ - T (Tᵀ A T)⁻¹ Tᵀ` the nested form of the bread `A`.
* **Wilks's theorem for canonical models** (`tendstoInDistribution_nestedDeviance`): if moreover
  the mean of the response given `X = x` is `b'(x ⬝ T γ₀)` and its variance `φ b''(x ⬝ T γ₀)`,
  then `Dₙ / φ ⇒ χ²_{dim κ - dim ι}`.
* The same with the preimage `K' = T⁻¹(K)` (`tendstoInDistribution_nestedDeviance_preimage`),
  where every hypothesis on `K'` follows from those on `K`.

The proof applies the quadratic expansion of the criterion at the fit to the full records and to
the restricted records, whose regularity, score, bread and estimating function follow from the
full model and the rank of `T`, and subtracts.

## Main definitions

* `GLM.nestedDeviance`.

## Main results

* `GLM.tendstoInMeasure_nestedDeviance_sub_quadForm`.
* `GLM.tendstoInDistribution_nestedDeviance`.
* `GLM.tendstoInDistribution_nestedDeviance_preimage`.

## References

* S. S. Wilks (1938), *The large sample distribution of the likelihood ratio for testing
  composite hypotheses*, Annals of Mathematical Statistics 9.
* L. Fahrmeir and H. Kaufmann (1985), *Consistency and asymptotic normality of the maximum
  likelihood estimator in generalized linear models*, Annals of Statistics 13.
* P. McCullagh and J. A. Nelder (1989), *Generalized Linear Models*, 2nd ed., Chapman and Hall.
* A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix ExpDispersion

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {Θ L : Set ℝ} {b : ℝ → ℝ} {K : Set (κ → ℝ)} {K' : Set (ι → ℝ)}

/-- The **deviance difference** `2 (S_n(β̂_n) - S_n(T γ̂_n))` of the full fit on `K` and the fit
of the restricted records on `K'`, from the first `n` records. -/
noncomputable def nestedDeviance {Ω : Type*} (b : ℝ → ℝ) (Θ : Set ℝ) (K : Set (κ → ℝ))
    (K' : Set (ι → ℝ)) (T : Matrix κ ι ℝ) (O : ℕ → Ω → (κ → ℝ) × ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  2 * (fitSum b Θ K (fun i : Fin n => O i ω) (canonicalFit b Θ K O n ω) -
    fitSum b Θ K (fun i : Fin n => O i ω)
      (T *ᵥ canonicalFit b Θ K' (fun i ω => restrictRecord T (O i ω)) n ω))

omit [DecidableEq κ] [DecidableEq ι] in
/-- The quadratic form of a multiple of a matrix. -/
theorem quadForm_smul_matrix (c : ℝ) (A : Matrix κ κ ℝ) (z : EuclideanSpace ℝ κ) :
    quadForm (c • A) z = c * quadForm A z := by
  simp only [quadForm, smul_mulVec, dotProduct_smul, smul_eq_mul]

section Sample

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → (κ → ℝ) × ℝ}

omit [DecidableEq κ] [DecidableEq ι] [IsProbabilityMeasure P] in
/-- **The deviance difference is almost everywhere measurable.** -/
theorem aemeasurable_nestedDeviance (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L) {T : Matrix κ ι ℝ} (hK' : IsCompact K')
    (hne' : K'.Nonempty) (hmaps : MapsTo T.mulVec K' K) (n : ℕ) :
    AEMeasurable (nestedDeviance b Θ K K' T O n) P := by
  have hne : K.Nonempty := hne'.image _ |>.mono (image_subset_iff.2 hmaps)
  have hO' : ∀ i, AEMeasurable (fun ω => restrictRecord T (O i ω)) P := fun i =>
    (measurable_restrictRecord T).comp_aemeasurable (hO.aemeasurable i)
  have hγ := aemeasurable_canonicalFit h.cumulant hK' hne' hO' n
  have h1 := aemeasurable_fitSum_comp h.cumulant h.isCompact (fun i => hO.aemeasurable i) n
    (aemeasurable_canonicalFit h.cumulant h.isCompact hne (fun i => hO.aemeasurable i) n)
    fun ω => (canonicalFit_mem_isMaxOn h.cumulant h.isCompact hne O n ω).1
  have h2 := aemeasurable_fitSum_comp h.cumulant h.isCompact (fun i => hO.aemeasurable i) n
    ((Continuous.matrix_mulVec continuous_const continuous_id).measurable.comp_aemeasurable hγ)
    fun ω => hmaps (canonicalFit_mem_isMaxOn h.cumulant hK' hne' _ n ω).1
  exact (h1.sub h2).const_mul 2

/-- **The deviance difference is the nested quadratic form of the score up to `o_p(1)`.** For an
i.i.d. sample whose law satisfies `FitRegular` on `K` with a square integrable response, `T` of
full column rank mapping the compact `K'` into `K`, and a root `T γ₀` of the population score
with `γ₀` interior to `K'` and `T γ₀` interior to `K`,
`Dₙ - Zₙᵀ (A⁻¹ - T (Tᵀ A T)⁻¹ Tᵀ) Zₙ → 0` in probability, with `A` the bread at `T γ₀` and
`Zₙ = √n n⁻¹ ∑_{i < n} ψ(Oᵢ, T γ₀)`. No model for the response is assumed. -/
theorem tendstoInMeasure_nestedDeviance_sub_quadForm (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (P.map (O 0))) {T : Matrix κ ι ℝ}
    (hT : Function.Injective T.mulVec) (hK' : IsCompact K') (hmaps : MapsTo T.mulVec K' K)
    {γ₀ : ι → ℝ} (hγ₀ : K' ∈ 𝓝 γ₀) (hβ₀ : K ∈ 𝓝 (T *ᵥ γ₀))
    (hscore : popScore (P.map (O 0)) b (T *ᵥ γ₀) = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => nestedDeviance b Θ K K' T O n ω -
      quadForm (nestedForm (glmBread (P.map (O 0)) b (T *ᵥ γ₀)) T)
        (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          glmEstFun b (O i ω) (WithLp.toLp 2 (T *ᵥ γ₀))))) atTop (fun _ => 0) := by
  have : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  set O' : ℕ → Ω → (ι → ℝ) × ℝ := fun i ω => restrictRecord T (O i ω) with hO'def
  have hO' : IsIIDSample O' P := hO.comp (measurable_restrictRecord T)
  have hlaw' : P.map (O' 0) = (P.map (O 0)).map (restrictRecord T) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_restrictRecord T).aemeasurable
      (hO.aemeasurable 0)).symm
  have hβK : T *ᵥ γ₀ ∈ K := mem_of_mem_nhds hβ₀
  have h' : FitRegular (P.map (O' 0)) b Θ K' L := by
    rw [hlaw']; exact h.restrict hT hK' hmaps
  have hY2' : MemLp (fun q : (ι → ℝ) × ℝ => q.2) 2 (P.map (O' 0)) := by
    rw [hlaw']; exact memLp_map_restrictRecord T hY2
  have hscore' : popScore (P.map (O' 0)) b γ₀ = 0 := by
    rw [hlaw']; exact popScore_map_restrictRecord_eq_zero h T hβK hscore
  have hbread : glmBread (P.map (O' 0)) b γ₀ = Tᵀ * glmBread (P.map (O 0)) b (T *ᵥ γ₀) * T := by
    rw [hlaw']; exact glmBread_map_restrictRecord h T hβK
  have E1 := tendstoInMeasure_two_mul_fitSum_sub_sub_quadForm hO h hY2 hβ₀ hscore
  have E2 := tendstoInMeasure_two_mul_fitSum_sub_sub_quadForm hO' h' hY2' hγ₀ hscore'
  refine TendstoInMeasure.congr (fun n => ?_) (ae_of_all _ fun ω => by simp) (E1.sub E2)
  filter_upwards [ae_forall_admissible hO h] with ω hω
  have hfit : ∀ γ, fitSum b Θ K' (fun i : Fin n => O' i ω) γ =
      fitSum b Θ K (fun i : Fin n => O i ω) (T *ᵥ γ) := fun γ =>
    fitSum_restrictRecord hmaps (x := fun i : Fin n => O i ω) (fun i => hω i) γ
  have hZ : (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      glmEstFun b (O' i ω) (WithLp.toLp 2 γ₀)) : EuclideanSpace ℝ ι) =
      Matrix.toEuclideanLin Tᵀ (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        glmEstFun b (O i ω) (WithLp.toLp 2 (T *ᵥ γ₀)))) := by
    simp only [hO'def, glmEstFun_restrictRecord, map_sum, map_smul]
  have hq := quadForm_inv_sub_quadForm_inv_transpose (glmBread (P.map (O 0)) b (T *ᵥ γ₀)) T
    (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      glmEstFun b (O i ω) (WithLp.toLp 2 (T *ᵥ γ₀))))
  simp only [Pi.sub_apply]
  rw [hfit, hfit, hbread, hZ, nestedDeviance, ← hq]
  ring

variable {R : Measure (κ → ℝ)} [IsProbabilityMeasure R] {η : Kernel (κ → ℝ) ℝ}
  [IsMarkovKernel η]

omit [DecidableEq κ] [DecidableEq ι] in
/-- **Wilks's theorem for nested canonical generalized linear models.** For an i.i.d. sample
with law `R ⊗ η` satisfying `FitRegular` on `K` with a square integrable response, `T` of full
column rank mapping the compact `K'` into `K`, `γ₀` interior to `K'` and `T γ₀` interior to `K`,
a correct conditional mean `∫ y dη x = b'(x ⬝ T γ₀)` and conditional variance
`∫ (y - b'(x ⬝ T γ₀))² dη x = φ b''(x ⬝ T γ₀)` with `φ > 0`, the deviance difference satisfies
`Dₙ / φ ⇒ χ²_{dim κ - dim ι}`. -/
theorem tendstoInDistribution_nestedDeviance (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = R ⊗ₘ η) (h : FitRegular (R ⊗ₘ η) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (R ⊗ₘ η)) {T : Matrix κ ι ℝ}
    (hT : Function.Injective T.mulVec) (hK' : IsCompact K') (hmaps : MapsTo T.mulVec K' K)
    {γ₀ : ι → ℝ} (hγ₀ : K' ∈ 𝓝 γ₀) (hβ₀ : K ∈ 𝓝 (T *ᵥ γ₀))
    (hmean : ∀ᵐ x ∂R, ∫ y, y ∂(η x) = deriv b (x ⬝ᵥ T *ᵥ γ₀)) {φ : ℝ} (hφ : 0 < φ)
    (hvar : ∀ᵐ x ∂R, ∫ y, (y - deriv b (x ⬝ᵥ T *ᵥ γ₀)) ^ 2 ∂(η x) =
      φ * deriv (deriv b) (x ⬝ᵥ T *ᵥ γ₀))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquared (Fintype.card κ - Fintype.card ι)) P') :
    TendstoInDistribution (fun (n : ℕ) ω => nestedDeviance b Θ K K' T O n ω / φ)
      atTop W (fun _ => P) P' := by
  classical
  have hβK : T *ᵥ γ₀ ∈ K := mem_of_mem_nhds hβ₀
  have hscore := popScore_compProd_eq_zero h hβK hmean
  have hY := tendstoInDistribution_quadForm_nestedForm_score hO hlaw h hY2 hβK hmean hφ hvar hT hW
  rw [← hlaw] at h hY2 hscore hY
  have hD := tendstoInMeasure_nestedDeviance_sub_quadForm hO h hY2 hT hK' hmaps hγ₀ hβ₀ hscore
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ W hY ?_ fun n =>
    (aemeasurable_nestedDeviance hO h hK' ⟨γ₀, mem_of_mem_nhds hγ₀⟩ hmaps n).div_const φ
  have hc := hD.const_mul φ⁻¹
  refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => by simp) hc
  simp only [Pi.sub_apply, quadForm_smul_matrix]
  rw [div_eq_inv_mul]
  ring

omit [DecidableEq κ] [DecidableEq ι] in
/-- **Wilks's theorem with the preimage restricted set.** The conclusion of
`tendstoInDistribution_nestedDeviance` with `K' = T⁻¹(K)`; compactness of `K'`, the inclusion
`T K' ⊆ K` and the interior point `γ₀` of `K'` follow from the hypotheses on `K`. -/
theorem tendstoInDistribution_nestedDeviance_preimage (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = R ⊗ₘ η) (h : FitRegular (R ⊗ₘ η) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (R ⊗ₘ η)) {T : Matrix κ ι ℝ}
    (hT : Function.Injective T.mulVec) {γ₀ : ι → ℝ} (hβ₀ : K ∈ 𝓝 (T *ᵥ γ₀))
    (hmean : ∀ᵐ x ∂R, ∫ y, y ∂(η x) = deriv b (x ⬝ᵥ T *ᵥ γ₀)) {φ : ℝ} (hφ : 0 < φ)
    (hvar : ∀ᵐ x ∂R, ∫ y, (y - deriv b (x ⬝ᵥ T *ᵥ γ₀)) ^ 2 ∂(η x) =
      φ * deriv (deriv b) (x ⬝ᵥ T *ᵥ γ₀))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquared (Fintype.card κ - Fintype.card ι)) P') :
    TendstoInDistribution (fun (n : ℕ) ω => nestedDeviance b Θ K (T.mulVec ⁻¹' K) T O n ω / φ)
      atTop W (fun _ => P) P' :=
  tendstoInDistribution_nestedDeviance hO hlaw h hY2 hT (isCompact_preimage_mulVec hT h.isCompact)
    (fun _ hγ => hγ)
    ((Continuous.matrix_mulVec continuous_const continuous_id).continuousAt.preimage_mem_nhds hβ₀)
    hβ₀ hmean hφ hvar hW

end Sample

end GLM

end CausalInference
