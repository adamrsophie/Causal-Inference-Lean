/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelFitSandwich

/-!
# The delta method for the canonical generalized linear model fit

**A smooth scalar function of the fit.** If `√n (β̂_n - β*) ⇒ N(0, V)` and `g` is measurable
and differentiable at `β*` with gradient `d`, then `√n (g(β̂_n) - g(β*)) ⇒ N(0, dᵀ V d)`
(`tendstoInDistribution_comp_of_gaussian`). For the canonical fit the limit covariance is the
sandwich, which is positive semidefinite (`posSemidef_glmSandwich`), and the result holds with
`V = A⁻¹ B A⁻¹` (`tendstoInDistribution_comp_canonicalFit`).

**The mean prediction over a target covariate law.** For a finite measure `F` on the covariates,
the mean prediction `m(β) = ∫ b'(u ⬝ β) dF(u)` is differentiable at every `β*` interior to `K`
with gradient `ζ = ∫ b''(u ⬝ β*) u dF(u)` (`hasFDerivAt_meanPrediction`), provided the covariates
under `F` are bounded and `u ⬝ β` stays in a compact part of `Θ` for `β ∈ K`. Hence
`√n (m(β̂_n) - m(β*)) ⇒ N(0, ζᵀ A⁻¹ B A⁻¹ ζ)` (`tendstoInDistribution_meanPrediction`).

## Main definitions

* `GLM.meanPrediction`, `GLM.predictionGradient`, `GLM.PredRegular`.

## Main results

* `posSemidef_glmMeat`, `posSemidef_glmSandwich`.
* `tendstoInDistribution_comp_of_gaussian`, `tendstoInDistribution_comp_canonicalFit`.
* `hasFDerivAt_meanPrediction`, `tendstoInDistribution_meanPrediction`.

## References

* A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press.
* P. McCullagh and J. A. Nelder (1989), *Generalized Linear Models*, second edition.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix ExpDispersion
open PopulationAdjustment.BayesStandardization

variable {κ : Type*} [Fintype κ] {Θ L : Set ℝ} {b : ℝ → ℝ} {K : Set (κ → ℝ)}

/-! ### The sandwich is positive semidefinite -/

/-- **The meat is positive semidefinite**: `vᵀ B v = E[(Y - b'(X ⬝ β))² (X ⬝ v)²] ≥ 0`. -/
theorem FitRegular.posSemidef_glmMeat {ν : Measure ((κ → ℝ) × ℝ)} [IsFiniteMeasure ν]
    (h : FitRegular ν b Θ K L) (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 ν) {β : κ → ℝ}
    (hβ : β ∈ K) : (glmMeat ν b β).PosSemidef := by
  have hi := h.integrable_meatEntry hY2 hβ
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [transpose_apply, glmMeat, Matrix.of_apply]
    exact integral_congr_ae (ae_of_all _ fun q => by ring)
  · rw [star_trivial]
    have e : v ⬝ᵥ glmMeat ν b β *ᵥ v = ∫ q, (q.2 - deriv b (q.1 ⬝ᵥ β)) ^ 2 * (q.1 ⬝ᵥ v) ^ 2 ∂ν := by
      have e' : ∀ q : (κ → ℝ) × ℝ, (q.2 - deriv b (q.1 ⬝ᵥ β)) ^ 2 * (q.1 ⬝ᵥ v) ^ 2 =
          ∑ j, ∑ k, v j * v k * ((q.2 - deriv b (q.1 ⬝ᵥ β)) ^ 2 * q.1 j * q.1 k) := fun q =>
        PosteriorLimit.sq_dotProduct_mul_eq _ _ _
      simp_rw [e']
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (hi j k).const_mul _]
      have h' : ∀ j, ∫ q, ∑ k, v j * v k * ((q.2 - deriv b (q.1 ⬝ᵥ β)) ^ 2 * q.1 j * q.1 k) ∂ν =
          ∑ k, v j * v k * glmMeat ν b β j k := fun j => by
        rw [integral_finsetSum _ fun k _ => (hi j k).const_mul _]
        exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, glmMeat, Matrix.of_apply]
      rw [Finset.sum_congr rfl fun j _ => h' j]
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    exact integral_nonneg fun q => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- **The sandwich is positive semidefinite.** -/
theorem FitRegular.posSemidef_glmSandwich [DecidableEq κ] {ν : Measure ((κ → ℝ) × ℝ)}
    [IsFiniteMeasure ν] (h : FitRegular ν b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 ν) {β : κ → ℝ} (hβ : β ∈ K) :
    (glmSandwich ν b β).PosSemidef := by
  have hs : ((glmBread ν b β)⁻¹)ᴴ = (glmBread ν b β)⁻¹ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, transpose_glmBread]
  have := (h.posSemidef_glmMeat hY2 hβ).mul_mul_conjTranspose_same (glmBread ν b β)⁻¹
  rwa [hs] at this

/-! ### A smooth scalar function of the fit -/

section Delta

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **The delta method for a scalar function of an asymptotically normal estimator** on
`κ → ℝ`. If `√n (T_n - β*) ⇒ Y` with `Y ∼ N(0, V)` for a positive semidefinite `V`, `T_n` is
almost everywhere measurable, and `g` is measurable and differentiable at `β*` with gradient
`d`, then `√n (g(T_n) - g(β*)) ⇒ N(0, dᵀ V d)`. -/
theorem tendstoInDistribution_comp_of_gaussian [DecidableEq κ] {T : ℕ → Ω → κ → ℝ} {β' : κ → ℝ}
    {V : Matrix κ κ ℝ} (hV : V.PosSemidef) (hTm : ∀ n, AEMeasurable (T n) P) {Y : Ω' → κ → ℝ}
    (hT : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (T n ω - β')) atTop Y
      (fun _ => P) P')
    (hY : HasLaw Y ((multivariateGaussian 0 V).map
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ => ℝ)) P')
    {g : (κ → ℝ) → ℝ} (hgm : Measurable g) {d : κ → ℝ} (hg : HasFDerivAt g (designCLM d) β')
    {Ω'' : Type*} {mΩ'' : MeasurableSpace Ω''} {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Z : Ω'' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (d ⬝ᵥ V *ᵥ d).toNNReal) P'') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * (g (T n ω) - g β')) atTop Z
      (fun _ => P) P'' := by
  have h1 := hT.delta_method hg fun n => by
    have hm : AEMeasurable (fun ω => g (T n ω)) P := hgm.comp_aemeasurable (hTm n)
    exact (hm.sub_const (g β')).const_smul (√(n : ℝ) : ℝ)
  simp only [smul_eq_mul] at h1
  have hYE := PosteriorLimit.hasLaw_toLp_of_hasLaw hY
  have hlaw := hasLaw_inner_multivariateGaussian hV hYE (WithLp.toLp 2 d)
  simp only at hlaw
  have hfun : (fun ω => designCLM d (Y ω)) =
      fun ω => @inner ℝ _ _ (WithLp.toLp 2 (Y ω) : EuclideanSpace ℝ κ) (WithLp.toLp 2 d) := by
    funext ω
    rw [designCLM_apply, PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  rw [← hfun] at hlaw
  exact h1.of_hasLaw hlaw hZ

/-- **The delta method for the canonical fit**: under the hypotheses of
`tendstoInDistribution_canonicalFit`, for a measurable `g` differentiable at `β*` with gradient
`d`, `√n (g(β̂_n) - g(β*)) ⇒ N(0, dᵀ A⁻¹ B A⁻¹ d)`. -/
theorem tendstoInDistribution_comp_canonicalFit [DecidableEq κ]
    {O : ℕ → Ω → (κ → ℝ) × ℝ} (hO : IsIIDSample O P) (h : FitRegular (P.map (O 0)) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (P.map (O 0))) {β' : κ → ℝ} (hβ' : K ∈ 𝓝 β')
    (hscore : popScore (P.map (O 0)) b β' = 0) {g : (κ → ℝ) → ℝ} (hgm : Measurable g)
    {d : κ → ℝ} (hg : HasFDerivAt g (designCLM d) β')
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (d ⬝ᵥ glmSandwich (P.map (O 0)) b β' *ᵥ d).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * (g (canonicalFit b Θ K O n ω) - g β'))
      atTop Z (fun _ => P) P' := by
  have : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  have hβK : β' ∈ K := mem_of_mem_nhds hβ'
  have hV := h.posSemidef_glmSandwich hY2 hβK
  obtain ⟨Y, hY⟩ : ∃ Y : (κ → ℝ) → κ → ℝ, HasLaw Y ((multivariateGaussian 0
      (glmSandwich (P.map (O 0)) b β')).map (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ => ℝ))
      ((multivariateGaussian 0 (glmSandwich (P.map (O 0)) b β')).map
        (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ => ℝ)) :=
    ⟨id, HasLaw.id⟩
  have : IsProbabilityMeasure ((multivariateGaussian 0 (glmSandwich (P.map (O 0)) b β')).map
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ => ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  exact tendstoInDistribution_comp_of_gaussian hV
    (aemeasurable_canonicalFit h.cumulant h.isCompact ⟨β', hβK⟩ hO.aemeasurable)
    (tendstoInDistribution_canonicalFit hO h hY2 hβ' hscore hY) hY hgm hg hZ

end Delta

/-! ### The mean prediction over a target covariate law -/

/-- The **mean prediction** `m(β) = ∫ b'(u ⬝ β) dF(u)` over a covariate law `F`. -/
noncomputable def meanPrediction (F : Measure (κ → ℝ)) (b : ℝ → ℝ) (β : κ → ℝ) : ℝ :=
  ∫ u, deriv b (u ⬝ᵥ β) ∂F

/-- The **gradient of the mean prediction** `ζ(β) = ∫ b''(u ⬝ β) u dF(u)`. -/
noncomputable def predictionGradient (F : Measure (κ → ℝ)) (b : ℝ → ℝ) (β : κ → ℝ) :
    κ → ℝ :=
  fun j => ∫ u, deriv (deriv b) (u ⬝ᵥ β) * u j ∂F

/-- **Regularity of a target covariate law over `K`**: `b` is a cumulant function on `Θ`, `L ⊆ Θ`
is compact and contains `u ⬝ β` for `F`-almost every `u` and every `β ∈ K`, and the covariates
are bounded under `F`. -/
structure PredRegular (F : Measure (κ → ℝ)) (b : ℝ → ℝ) (Θ : Set ℝ) (K : Set (κ → ℝ))
    (L : Set ℝ) : Prop where
  cumulant : IsCumulantFunction Θ b
  isCompact_pred : IsCompact L
  pred_subset : L ⊆ Θ
  pred_mem : ∀ᵐ u ∂F, ∀ β ∈ K, u ⬝ᵥ β ∈ L
  bound : ∃ B, ∀ᵐ u ∂F, ∀ j, |u j| ≤ B

theorem measurable_meanPrediction (F : Measure (κ → ℝ)) [SFinite F] (b : ℝ → ℝ) :
    Measurable (meanPrediction F b) := by
  have hf : StronglyMeasurable fun p : (κ → ℝ) × (κ → ℝ) => deriv b (p.2 ⬝ᵥ p.1) :=
    ((measurable_deriv b).comp (continuous_snd.dotProduct continuous_fst).measurable)
      |>.stronglyMeasurable
  exact (hf.integral_prod_right' (ν := F)).measurable

omit [Fintype κ] in
/-- The norm of the linear form `v ↦ u ⬝ v` is at most `∑ |u j|`. -/
theorem norm_designCLM_le [Fintype κ] (u : κ → ℝ) : ‖designCLM u‖ ≤ ∑ j, |u j| :=
  ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun j _ => abs_nonneg _) fun v => by
    rw [designCLM_apply, Real.norm_eq_abs, mul_comm]
    exact PopulationAdjustment.abs_dotProduct_le_norm_mul u v

/-- **The mean prediction is differentiable at every point interior to `K`** with gradient
`ζ = ∫ b''(u ⬝ β) u dF(u)`. -/
theorem PredRegular.hasFDerivAt_meanPrediction {F : Measure (κ → ℝ)} [IsFiniteMeasure F]
    (h : PredRegular F b Θ K L) {β : κ → ℝ} (hβ : K ∈ 𝓝 β) :
    HasFDerivAt (meanPrediction F b) (designCLM (predictionGradient F b β)) β := by
  obtain ⟨M, hM⟩ := h.isCompact_pred.exists_bound_of_continuousOn
    (h.cumulant.continuousOn_deriv_deriv.mono h.pred_subset)
  obtain ⟨B, hB⟩ := h.bound
  have hdc : Continuous fun u : κ → ℝ => designCLM u := by
    unfold designCLM
    fun_prop
  have hlin : ∀ x : κ → ℝ, Measurable fun u : κ → ℝ => u ⬝ᵥ x := fun x =>
    (continuous_id.dotProduct continuous_const).measurable
  have hF'm : ∀ x : κ → ℝ, Measurable fun u : κ → ℝ => deriv (deriv b) (u ⬝ᵥ x) • designCLM u :=
    fun x => by
      have h1 : Measurable fun u : κ → ℝ => deriv (deriv b) (u ⬝ᵥ x) :=
        (measurable_deriv _).comp (hlin x)
      exact h1.smul hdc.measurable
  have hbound : ∀ᵐ u ∂F, ∀ x ∈ K,
      ‖deriv (deriv b) (u ⬝ᵥ x) • designCLM u‖ ≤ M * (Fintype.card κ * max B 0) := by
    filter_upwards [h.pred_mem, hB] with u hu huB x hx
    rw [norm_smul]
    refine mul_le_mul (hM _ (hu x hx)) ((norm_designCLM_le u).trans ?_) (norm_nonneg _)
      ((norm_nonneg _).trans (hM _ (hu x hx)))
    calc ∑ j, |u j| ≤ ∑ _j : κ, max B 0 :=
          Finset.sum_le_sum fun j _ => (huB j).trans (le_max_left _ _)
      _ = Fintype.card κ * max B 0 := by simp
  have hint' : Integrable (fun u : κ → ℝ => deriv (deriv b) (u ⬝ᵥ β) • designCLM u) F :=
    (integrable_const (M * (Fintype.card κ * max B 0))).mono' (hF'm β).aestronglyMeasurable
      (hbound.mono fun u hu => hu β (mem_of_mem_nhds hβ))
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := F) hβ
    (F := fun x u => deriv b (u ⬝ᵥ x))
    (F' := fun x u => deriv (deriv b) (u ⬝ᵥ x) • designCLM u)
    (bound := fun _ => M * (Fintype.card κ * max B 0))
    (Eventually.of_forall fun x => ((measurable_deriv b).comp (hlin x)).aestronglyMeasurable)
    ?_ (hF'm β).aestronglyMeasurable hbound (integrable_const _) ?_
  · have hval : ∫ u, deriv (deriv b) (u ⬝ᵥ β) • designCLM u ∂F =
        designCLM (predictionGradient F b β) := by
      ext v
      rw [ContinuousLinearMap.integral_apply hint', designCLM_apply]
      simp only [FunLike.coe_smul, Pi.smul_apply, designCLM_apply, smul_eq_mul]
      have hi : ∀ j, Integrable (fun u : κ → ℝ => deriv (deriv b) (u ⬝ᵥ β) * u j) F := fun j =>
        (integrable_const (M * max B 0)).mono'
          (((measurable_deriv _).comp (hlin β)).mul (measurable_pi_apply j)).aestronglyMeasurable
          (by
            filter_upwards [h.pred_mem, hB] with u hu huB
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hM _ (hu β (mem_of_mem_nhds hβ)))
              ((huB j).trans (le_max_left _ _)) (abs_nonneg _)
              ((abs_nonneg _).trans (hM _ (hu β (mem_of_mem_nhds hβ)))))
      simp only [predictionGradient, dotProduct, Finset.mul_sum]
      rw [integral_finsetSum _ fun j _ => by
        simpa [mul_assoc, dotProduct] using (hi j).mul_const (v j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun u => by ring)
    rw [← hval]
    exact hd
  · obtain ⟨M₁, hM₁⟩ := h.isCompact_pred.exists_bound_of_continuousOn
      (h.cumulant.continuousOn_deriv.mono h.pred_subset)
    refine (integrable_const M₁).mono' ((measurable_deriv b).comp (hlin β)).aestronglyMeasurable ?_
    filter_upwards [h.pred_mem] with u hu
    exact hM₁ _ (hu β (mem_of_mem_nhds hβ))
  · filter_upwards [h.pred_mem] with u hu x hx
    have hθ : u ⬝ᵥ x ∈ Θ := h.pred_subset (hu x hx)
    have hl : HasFDerivAt (fun x : κ → ℝ => u ⬝ᵥ x) (designCLM u) x := by
      have : (fun x : κ → ℝ => u ⬝ᵥ x) = ⇑(designCLM u) :=
        funext fun x => (designCLM_apply u x).symm
      rw [this]
      exact (designCLM u).hasFDerivAt
    exact (h.cumulant.hasDerivAt_deriv hθ).comp_hasFDerivAt x hl

/-- **The delta method for the mean prediction.** Under the hypotheses of
`tendstoInDistribution_canonicalFit` and a regular target covariate law `F`,
`√n (m(β̂_n) - m(β*)) ⇒ N(0, ζᵀ A⁻¹ B A⁻¹ ζ)` with `ζ = ∫ b''(u ⬝ β*) u dF(u)`. -/
theorem tendstoInDistribution_meanPrediction [DecidableEq κ] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → (κ → ℝ) × ℝ} (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (P.map (O 0))) {β' : κ → ℝ} (hβ' : K ∈ 𝓝 β')
    (hscore : popScore (P.map (O 0)) b β' = 0) {F : Measure (κ → ℝ)} [IsFiniteMeasure F]
    {L' : Set ℝ} (hF : PredRegular F b Θ K L')
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (predictionGradient F b β' ⬝ᵥ
      glmSandwich (P.map (O 0)) b β' *ᵥ predictionGradient F b β').toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      (meanPrediction F b (canonicalFit b Θ K O n ω) - meanPrediction F b β'))
      atTop Z (fun _ => P) P' :=
  tendstoInDistribution_comp_canonicalFit hO h hY2 hβ' hscore (measurable_meanPrediction F b)
    (hF.hasFDerivAt_meanPrediction hβ') hZ

end GLM

end CausalInference
