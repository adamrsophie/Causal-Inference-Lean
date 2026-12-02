/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelFitConsistency
public import CausalInference.Estimation.LogisticFitNormality

/-!
# Asymptotic normality of the canonical generalized linear model fit

Let the records `(X, Y)` have a law `ν` satisfying `GLM.FitRegular ν b Θ K L` with a square
integrable response, and let `β*` be a root of the population score equation
`E[X (Y - b'(X ⬝ β*))] = 0` interior to `K`. No model for the law of the response given the
covariates is assumed. With the **bread** and the **meat**

`A = E[b''(X ⬝ β*) X Xᵀ]`, `B = E[(Y - b'(X ⬝ β*))² X Xᵀ]`,

the canonical fit satisfies `√n (β̂_n - β*) ⇒ N(0, A⁻¹ B A⁻¹)`
(`tendstoInDistribution_canonicalFit`). The bread is positive definite (`posDef_glmBread`).

The proof applies the vector Z-estimator theorem to the estimating function
`ψ((x, y), β) = (y - b'(x ⬝ β)) x` with derivative `-b''(x ⬝ β) x xᵀ`; with probability tending to
one the fit lies in the interior of `K` and is a root of the sample score equations
(`withProbTendingToOne_sum_glmEstFun_eq_zero`).

## Main definitions

* `GLM.glmEstFun`, `GLM.glmEstJac`: the estimating function and its derivative.
* `GLM.glmBread`, `GLM.glmMeat`, `GLM.glmSandwich`.

## Main results

* `posDef_glmBread`, `breadMatrix_glmEstJac`, `meatMatrix_glmEstFun`.
* `sampleScore_eq_zero_of_isMaxOn`, `withProbTendingToOne_sum_glmEstFun_eq_zero`.
* `tendstoInDistribution_canonicalFit`.

## References

* L. Fahrmeir and H. Kaufmann (1985), *Consistency and asymptotic normality of the maximum
  likelihood estimator in generalized linear models*, Annals of Statistics 13.
* H. White (1982), *Maximum likelihood estimation of misspecified models*, Econometrica 50.
* A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix ExpDispersion
open PopulationAdjustment.BayesStandardization

variable {κ : Type*} [Fintype κ] {Θ L : Set ℝ} {b : ℝ → ℝ} {K : Set (κ → ℝ)}
  {ν : Measure ((κ → ℝ) × ℝ)}

/-! ### The estimating function -/

/-- The **estimating function** of the canonical fit in Euclidean coordinates:
`ψ((x, y), β) = (y - b'(x ⬝ β)) x`. -/
noncomputable def glmEstFun (b : ℝ → ℝ) (q : (κ → ℝ) × ℝ) (θ : EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ κ :=
  WithLp.toLp 2 ((q.2 - deriv b (q.1 ⬝ᵥ WithLp.ofLp θ)) • q.1)

/-- The **derivative of the estimating function**: the matrix `-b''(x ⬝ β) x xᵀ`. -/
noncomputable def glmEstJac (b : ℝ → ℝ) (q : (κ → ℝ) × ℝ) (θ : EuclideanSpace ℝ κ) :
    Matrix κ κ ℝ :=
  Matrix.of fun i j => -(deriv (deriv b) (q.1 ⬝ᵥ WithLp.ofLp θ) * q.1 i * q.1 j)

theorem glmEstFun_apply (b : ℝ → ℝ) (q : (κ → ℝ) × ℝ) (θ : EuclideanSpace ℝ κ) (i : κ) :
    glmEstFun b q θ i = (q.2 - deriv b (q.1 ⬝ᵥ WithLp.ofLp θ)) * q.1 i := rfl

/-- **The bread** `A = E[b''(X ⬝ β) X Xᵀ]`. -/
noncomputable def glmBread (ν : Measure ((κ → ℝ) × ℝ)) (b : ℝ → ℝ) (β : κ → ℝ) :
    Matrix κ κ ℝ :=
  Matrix.of fun i j => ∫ q, deriv (deriv b) (q.1 ⬝ᵥ β) * q.1 i * q.1 j ∂ν

/-- **The meat** `B = E[(Y - b'(X ⬝ β))² X Xᵀ]`. -/
noncomputable def glmMeat (ν : Measure ((κ → ℝ) × ℝ)) (b : ℝ → ℝ) (β : κ → ℝ) :
    Matrix κ κ ℝ :=
  Matrix.of fun i j => ∫ q, (q.2 - deriv b (q.1 ⬝ᵥ β)) ^ 2 * q.1 i * q.1 j ∂ν

/-- **The sandwich** `A⁻¹ B A⁻¹`. -/
noncomputable def glmSandwich [DecidableEq κ] (ν : Measure ((κ → ℝ) × ℝ)) (b : ℝ → ℝ)
    (β : κ → ℝ) : Matrix κ κ ℝ :=
  (glmBread ν b β)⁻¹ * glmMeat ν b β * (glmBread ν b β)⁻¹

theorem transpose_glmBread (ν : Measure ((κ → ℝ) × ℝ)) (b : ℝ → ℝ) (β : κ → ℝ) :
    (glmBread ν b β)ᵀ = glmBread ν b β := by
  ext i j
  simp only [transpose_apply, glmBread, Matrix.of_apply]
  exact integral_congr_ae (ae_of_all _ fun q => by ring)

/-- The bread matrix of the estimating function is the bread. -/
theorem breadMatrix_glmEstJac (ν : Measure ((κ → ℝ) × ℝ)) (b : ℝ → ℝ) (β : κ → ℝ) :
    breadMatrix ν (glmEstJac b) (WithLp.toLp 2 β) = glmBread ν b β := by
  ext i j
  simp only [breadMatrix, glmBread, glmEstJac, Matrix.of_apply]
  rw [integral_neg, neg_neg]

/-- The meat matrix of the estimating function is the meat. -/
theorem meatMatrix_glmEstFun (ν : Measure ((κ → ℝ) × ℝ)) (b : ℝ → ℝ) (β : κ → ℝ) :
    meatMatrix ν (glmEstFun b) (WithLp.toLp 2 β) = glmMeat ν b β := by
  ext i j
  simp only [meatMatrix, glmMeat, glmEstFun_apply, Matrix.of_apply]
  exact integral_congr_ae (ae_of_all _ fun q => by ring)

/-- **The derivative of the estimating function** at a parameter whose linear predictor lies in
the natural parameter set. -/
theorem hasFDerivAt_glmEstFun [DecidableEq κ] (hb : IsCumulantFunction Θ b) (q : (κ → ℝ) × ℝ)
    {θ : EuclideanSpace ℝ κ} (hθ : q.1 ⬝ᵥ WithLp.ofLp θ ∈ Θ) :
    HasFDerivAt (glmEstFun b q) (Matrix.toEuclideanCLM (𝕜 := ℝ) (glmEstJac b q θ)) θ := by
  set Lc : EuclideanSpace ℝ κ →L[ℝ] ℝ :=
    (designCLM q.1).comp (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ => ℝ).toContinuousLinearMap
    with hL
  have hLapp : ∀ θ', Lc θ' = q.1 ⬝ᵥ WithLp.ofLp θ' := fun θ' => by
    simp only [hL, ContinuousLinearMap.coe_comp, Function.comp_apply, designCLM_apply]
    rfl
  have hlin : HasFDerivAt (fun θ' : EuclideanSpace ℝ κ => q.1 ⬝ᵥ WithLp.ofLp θ') Lc θ := by
    have : (fun θ' : EuclideanSpace ℝ κ => q.1 ⬝ᵥ WithLp.ofLp θ') = ⇑Lc := funext fun θ' =>
      (hLapp θ').symm
    rw [this]
    exact Lc.hasFDerivAt
  have hs : HasDerivAt (fun t => q.2 - deriv b t) (-deriv (deriv b) (q.1 ⬝ᵥ WithLp.ofLp θ))
      (q.1 ⬝ᵥ WithLp.ofLp θ) := (hb.hasDerivAt_deriv hθ).const_sub _
  have h2 := (hs.comp_hasFDerivAt θ hlin).smul_const (WithLp.toLp 2 q.1 : EuclideanSpace ℝ κ)
  have hfun : glmEstFun b q = fun θ' => ((fun t => q.2 - deriv b t) ∘
      fun θ' : EuclideanSpace ℝ κ => q.1 ⬝ᵥ WithLp.ofLp θ') θ' •
        (WithLp.toLp 2 q.1 : EuclideanSpace ℝ κ) := by
    funext θ'
    exact WithLp.toLp_smul 2 _ _
  rw [hfun]
  refine h2.congr_fderiv ?_
  ext v i
  simp only [ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul,
    hLapp, PiLp.smul_apply, ofLp_toEuclideanCLM, glmEstJac, mulVec, dotProduct, Matrix.of_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### The bread is positive definite -/

namespace FitRegular

variable (h : FitRegular ν b Θ K L)
include h

/-- The entries of the bread are integrable. -/
theorem integrable_breadEntry [IsFiniteMeasure ν] {β : κ → ℝ} (hβ : β ∈ K) (i j : κ) :
    Integrable (fun q : (κ → ℝ) × ℝ => deriv (deriv b) (q.1 ⬝ᵥ β) * q.1 i * q.1 j) ν := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  obtain ⟨B, hB⟩ := h.bound
  refine h.integrable (((continuousOn_comp_dotProduct h.cumulant.continuousOn_deriv_deriv
    hβ).mul ((continuous_apply i).comp continuous_fst).continuousOn).mul
    ((continuous_apply j).comp continuous_fst).continuousOn)
    (integrable_const (M * max B 0 * max B 0)) ?_
  filter_upwards [h.pred_mem, hB] with q hq hqB
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul (hM _ (hq β hβ)).2.2.2 ((hqB i).trans (le_max_left _ _))
    (abs_nonneg _) hM0) ((hqB j).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)

/-- **The quadratic form of the bread**: `vᵀ A v = E[b''(X ⬝ β) (X ⬝ v)²]`. -/
theorem dotProduct_mulVec_glmBread [IsFiniteMeasure ν] {β : κ → ℝ} (hβ : β ∈ K)
    (v : κ → ℝ) :
    v ⬝ᵥ glmBread ν b β *ᵥ v = ∫ q, deriv (deriv b) (q.1 ⬝ᵥ β) * (q.1 ⬝ᵥ v) ^ 2 ∂ν := by
  have hi := h.integrable_breadEntry hβ
  have e : ∀ q : (κ → ℝ) × ℝ, deriv (deriv b) (q.1 ⬝ᵥ β) * (q.1 ⬝ᵥ v) ^ 2 =
      ∑ j, ∑ k, v j * v k * (deriv (deriv b) (q.1 ⬝ᵥ β) * q.1 j * q.1 k) := fun q =>
    PosteriorLimit.sq_dotProduct_mul_eq _ _ _
  simp_rw [e]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (hi j k).const_mul _]
  have h' : ∀ j, ∫ q, ∑ k, v j * v k * (deriv (deriv b) (q.1 ⬝ᵥ β) * q.1 j * q.1 k) ∂ν =
      ∑ k, v j * v k * glmBread ν b β j k := fun j => by
    rw [integral_finsetSum _ fun k _ => (hi j k).const_mul _]
    exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, glmBread, Matrix.of_apply]
  rw [Finset.sum_congr rfl fun j _ => h' j]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- **The bread is positive definite** at every `β ∈ K`. -/
theorem posDef_glmBread [IsFiniteMeasure ν] {β : κ → ℝ} (hβ : β ∈ K) :
    (glmBread ν b β).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_glmBread]
  · rw [star_trivial, h.dotProduct_mulVec_glmBread hβ]
    have hint : Integrable (fun q : (κ → ℝ) × ℝ =>
        deriv (deriv b) (q.1 ⬝ᵥ β) * (q.1 ⬝ᵥ v) ^ 2) ν := by
      have e : (fun q : (κ → ℝ) × ℝ => deriv (deriv b) (q.1 ⬝ᵥ β) * (q.1 ⬝ᵥ v) ^ 2) =
          fun q => ∑ j, ∑ k, v j * v k * (deriv (deriv b) (q.1 ⬝ᵥ β) * q.1 j * q.1 k) :=
        funext fun q => PosteriorLimit.sq_dotProduct_mul_eq _ _ _
      rw [e]
      exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
        (h.integrable_breadEntry hβ j k).const_mul _
    refine h.integral_pos_of_ne hint hv ?_
    filter_upwards [h.ae_admissible] with q hq
    have hpos := h.cumulant.deriv_deriv_pos _ (hq β hβ)
    exact ⟨mul_nonneg hpos.le (sq_nonneg _), fun hd => mul_pos hpos
      (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hd)))⟩

end FitRegular

/-! ### The fit is a root of the sample score equations -/

omit [Fintype κ] in
/-- **A maximizer over `K` interior to `K` solves the sample score equations** when every
covariate is admissible: `∑ᵢ xᵢ (yᵢ - b'(xᵢ ⬝ β)) = 0`. -/
theorem sampleScore_eq_zero_of_isMaxOn [Fintype κ] (hb : IsCumulantFunction Θ b) {n : ℕ}
    {x : Fin n → (κ → ℝ) × ℝ} (hx : ∀ i, (x i).1 ∈ admissibleCovariates K Θ) {β : κ → ℝ}
    (hβ : K ∈ 𝓝 β) (hmax : IsMaxOn (fitSum b Θ K x) K β) (j : κ) :
    ∑ i, (x i).1 j * ((x i).2 - deriv b ((x i).1 ⬝ᵥ β)) = 0 := by
  classical
  have heq : fitSum b Θ K x = logLik b id (sampleDesign x) (fun _ => 1) (sampleResponse x) 1 :=
    funext (fitSum_eq_logLik hx)
  have hloc : IsLocalMax (logLik b id (sampleDesign x) (fun _ => 1) (sampleResponse x) 1) β := by
    rw [← heq]
    exact hmax.isLocalMax hβ
  have hΘ : ∀ i, (sampleDesign x *ᵥ β) i ∈ Θ := fun i => by
    rw [sampleDesign_mulVec]
    exact hx i β (mem_of_mem_nhds hβ)
  have hc : ContinuousAt (fun t => Function.update β j t) (β j) :=
    (continuous_const.update j continuous_id).continuousAt
  have hloc' : IsLocalMax (logLik b id (sampleDesign x) (fun _ => 1) (sampleResponse x) 1)
      (Function.update β j (β j)) := by
    rwa [Function.update_eq_self]
  have h0 := (hloc'.comp_continuous hc).hasDerivAt_eq_zero
    (hasDerivAt_logLik_canonical hb (sampleDesign x) (fun _ => 1) (sampleResponse x) 1 hΘ j)
  rw [div_one] at h0
  rw [← h0]
  simp only [mulVec, dotProduct, transpose_apply, sampleDesign, sampleResponse, Matrix.of_apply,
    one_mul]

section Sample

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → (κ → ℝ) × ℝ}

omit [IsProbabilityMeasure P] in
/-- Almost surely every record of an i.i.d. sample has admissible covariates. -/
theorem ae_forall_admissible (hO : IsIIDSample O P) (h : FitRegular (P.map (O 0)) b Θ K L) :
    ∀ᵐ ω ∂P, ∀ i, (O i ω).1 ∈ admissibleCovariates K Θ := by
  rw [ae_all_iff]
  intro i
  have hmap : P.map (O i) = P.map (O 0) := (hO.ident i).map_eq
  exact ae_of_ae_map (hO.aemeasurable i) (hmap ▸ h.ae_admissible)

omit [IsProbabilityMeasure P] in
/-- **The canonical fit is a root of the sample score equations with probability tending to
one** when it converges in probability to a point interior to `K`. -/
theorem withProbTendingToOne_sum_glmEstFun_eq_zero (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L) {β' : κ → ℝ} (hβ' : K ∈ 𝓝 β')
    (hcons : TendstoInMeasure P (canonicalFit b Θ K O) atTop (fun _ => β')) :
    WithProbTendingToOne P fun n => {ω | ∑ i ∈ Finset.range n,
      glmEstFun b (O i ω) (WithLp.toLp 2 (canonicalFit b Θ K O n ω)) = 0} := by
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.1 hβ'
  have hne : K.Nonempty := ⟨β', mem_of_mem_nhds hβ'⟩
  refine ((hcons.withProbTendingToOne_dist_lt hr).inter
    (WithProbTendingToOne.of_ae (ae_forall_admissible hO h))).mono fun n ω hω => ?_
  obtain ⟨h1, h2⟩ := hω
  simp only [mem_ofPred_eq] at h1 h2 ⊢
  have hKn : K ∈ 𝓝 (canonicalFit b Θ K O n ω) := Metric.mem_nhds_iff.2
    ⟨r - dist (canonicalFit b Θ K O n ω) β', sub_pos.2 h1, fun y hy => hrK (by
      rw [Metric.mem_ball] at hy ⊢
      linarith [dist_triangle y (canonicalFit b Θ K O n ω) β'])⟩
  have hroot := sampleScore_eq_zero_of_isMaxOn h.cumulant (x := fun i : Fin n => O i ω)
    (fun i => h2 i) hKn (canonicalFit_mem_isMaxOn h.cumulant h.isCompact hne O n ω).2
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply, ← hroot j,
    ← Fin.sum_univ_eq_sum_range (fun i => WithLp.ofLp (glmEstFun b (O i ω)
      (WithLp.toLp 2 (canonicalFit b Θ K O n ω))) j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change glmEstFun b _ _ j = _
  rw [glmEstFun_apply, WithLp.ofLp_toLp, mul_comm]

/-! ### The estimating function at the pseudo true value -/

omit [IsProbabilityMeasure P] in
/-- The estimating function is measurable in the record. -/
theorem measurable_glmEstFun (b : ℝ → ℝ) (θ : EuclideanSpace ℝ κ) :
    Measurable fun q : (κ → ℝ) × ℝ => glmEstFun b q θ :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun k =>
    (measurable_snd.sub ((measurable_deriv b).comp
      (continuous_fst.dotProduct continuous_const).measurable)).mul
      ((measurable_pi_apply k).comp measurable_fst))

/-- **The estimating function has mean zero** at a root of the population score equation. -/
theorem integral_glmEstFun_eq_zero (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L) {β' : κ → ℝ} (hβK : β' ∈ K)
    (hscore : popScore (P.map (O 0)) b β' = 0) :
    P[fun ω => glmEstFun b (O 0 ω) (WithLp.toLp 2 β')] = 0 := by
  have : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  have hint : ∀ k, Integrable (fun q : (κ → ℝ) × ℝ => glmEstFun b q (WithLp.toLp 2 β') k)
      (P.map (O 0)) :=
    fun k => (h.integrable_scoreIntegrand hβK k).congr (ae_of_all _ fun q => by
      simp only [glmEstFun_apply]; ring)
  rw [← integral_map (hO.aemeasurable 0)
    (measurable_glmEstFun b (WithLp.toLp 2 β')).aestronglyMeasurable]
  ext k
  rw [eval_integral_piLp hint k]
  refine (integral_congr_ae (ae_of_all _ fun q => ?_)).trans (congrFun hscore k)
  simp only [glmEstFun_apply]
  ring

/-- **The estimating function is square integrable** for a square integrable response. -/
theorem memLp_glmEstFun (hO : IsIIDSample O P) (h : FitRegular (P.map (O 0)) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (P.map (O 0))) {β' : κ → ℝ} (hβK : β' ∈ K) :
    MemLp (fun ω => glmEstFun b (O 0 ω) (WithLp.toLp 2 β')) 2 P := by
  have : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  obtain ⟨B, hB⟩ := h.bound
  refine memLp_piLp_iff.2 fun k => ?_
  have hm : Measurable fun q : (κ → ℝ) × ℝ => glmEstFun b q (WithLp.toLp 2 β') k :=
    (measurable_snd.sub ((measurable_deriv b).comp
      (continuous_fst.dotProduct continuous_const).measurable)).mul
      ((measurable_pi_apply k).comp measurable_fst)
  refine (memLp_map_measure_iff (g := fun q : (κ → ℝ) × ℝ => glmEstFun b q
    (WithLp.toLp 2 β') k) hm.aestronglyMeasurable (hO.aemeasurable 0)).1 ?_
  refine (((hY2.norm.const_mul (max B 0)).add (memLp_const (max B 0 * M)))).of_le
    hm.aestronglyMeasurable ?_
  filter_upwards [h.pred_mem, hB] with q hq hqB
  have hMb := (hM _ (hq β' hβK)).2.2.1
  have hx : |q.1 k| ≤ max B 0 := (hqB k).trans (le_max_left _ _)
  simp only [Pi.add_apply, Real.norm_eq_abs, glmEstFun_apply]
  rw [abs_mul, abs_of_nonneg (show 0 ≤ max B 0 * |q.2| + max B 0 * M by positivity)]
  calc |q.2 - deriv b (q.1 ⬝ᵥ β')| * |q.1 k| ≤ (|q.2| + M) * max B 0 :=
        mul_le_mul ((abs_sub _ _).trans (by linarith)) hx (abs_nonneg _) (by positivity)
    _ = max B 0 * |q.2| + max B 0 * M := by ring

/-! ### Asymptotic normality -/

variable [DecidableEq κ]

/-- **Asymptotic normality of the canonical fit under misspecification.** For an i.i.d. sample
whose law `ν` satisfies `FitRegular` with a square integrable response, and a root `β*` of the
population score equation `E[X (Y - b'(X ⬝ β*))] = 0` interior to `K`, the canonical fit
satisfies `√n (β̂_n - β*) ⇒ N(0, A⁻¹ B A⁻¹)` with the bread `A = E[b''(X ⬝ β*) X Xᵀ]` and the
meat `B = E[(Y - b'(X ⬝ β*))² X Xᵀ]`. No model for the law of the response given the covariates
is assumed. -/
theorem tendstoInDistribution_canonicalFit (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (P.map (O 0))) {β' : κ → ℝ} (hβ' : K ∈ 𝓝 β')
    (hscore : popScore (P.map (O 0)) b β' = 0)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → κ → ℝ}
    (hY : HasLaw Y ((multivariateGaussian 0 (glmSandwich (P.map (O 0)) b β')).map
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ => ℝ)) P') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (canonicalFit b Θ K O n ω - β'))
      atTop Y (fun _ => P) P' := by
  have : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  set ν := P.map (O 0) with hν
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  obtain ⟨B, hB⟩ := h.bound
  have hβK : β' ∈ K := mem_of_mem_nhds hβ'
  have hcons := tendstoInMeasure_canonicalFit hO h hβK hscore
  -- a closed ball in Euclidean coordinates inside `K`
  have hpre : WithLp.ofLp ⁻¹' K ∈ 𝓝 (WithLp.toLp 2 β' : EuclideanSpace ℝ κ) :=
    (PiLp.continuous_ofLp 2 _).continuousAt.preimage_mem_nhds (by simpa using hβ')
  obtain ⟨r, hr, hrK⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hpre
  have hball : ∀ θ ∈ Metric.closedBall (WithLp.toLp 2 β' : EuclideanSpace ℝ κ) r,
      WithLp.ofLp θ ∈ K := fun θ hθ => hrK hθ
  have hlinm : ∀ β : κ → ℝ, Measurable fun q : (κ → ℝ) × ℝ => q.1 ⬝ᵥ β := fun β =>
    (continuous_fst.dotProduct continuous_const).measurable
  have hψm := measurable_glmEstFun b (WithLp.toLp 2 β')
  have hJm : ∀ θ ∈ Metric.closedBall (WithLp.toLp 2 β' : EuclideanSpace ℝ κ) r, ∀ i j,
      Measurable fun q : (κ → ℝ) × ℝ => glmEstJac b q θ i j := fun θ _ i j =>
    ((((measurable_deriv (deriv b)).comp (hlinm _)).mul
      ((measurable_pi_apply i).comp measurable_fst)).mul
      ((measurable_pi_apply j).comp measurable_fst)).neg
  have hderiv : ∀ᵐ q ∂ν, ∀ θ ∈ Metric.closedBall (WithLp.toLp 2 β' : EuclideanSpace ℝ κ) r,
      HasFDerivAt (glmEstFun b q) (Matrix.toEuclideanCLM (𝕜 := ℝ) (glmEstJac b q θ)) θ :=
    h.ae_admissible.mono fun q hq θ hθ =>
      hasFDerivAt_glmEstFun h.cumulant q (hq _ (hball θ hθ))
  have hcont : ∀ᵐ q ∂ν, ∀ i j, ContinuousOn (fun θ => glmEstJac b q θ i j)
      (Metric.closedBall (WithLp.toLp 2 β' : EuclideanSpace ℝ κ) r) := by
    filter_upwards [h.ae_admissible] with q hq i j
    have hc : ContinuousOn (fun θ : EuclideanSpace ℝ κ => deriv (deriv b)
        (q.1 ⬝ᵥ WithLp.ofLp θ)) (Metric.closedBall (WithLp.toLp 2 β') r) :=
      h.cumulant.continuousOn_deriv_deriv.comp
        (continuous_const.dotProduct (PiLp.continuous_ofLp 2 _)).continuousOn
        fun θ hθ => hq _ (hball θ hθ)
    exact ((hc.mul continuousOn_const).mul continuousOn_const).neg
  have hdom : ∀ᵐ q ∂ν, ∀ θ ∈ Metric.closedBall (WithLp.toLp 2 β' : EuclideanSpace ℝ κ) r,
      ∀ i j, |glmEstJac b q θ i j| ≤ (fun _ => M * max B 0 * max B 0) q := by
    filter_upwards [h.pred_mem, hB] with q hq hqB θ hθ i j
    simp only [glmEstJac, Matrix.of_apply, abs_neg, abs_mul]
    exact mul_le_mul (mul_le_mul (hM _ (hq _ (hball θ hθ))).2.2.2
      ((hqB i).trans (le_max_left _ _)) (abs_nonneg _) hM0)
      ((hqB j).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  have hzero := integral_glmEstFun_eq_zero hO h hβK hscore
  have hmemLp := memLp_glmEstFun hO h hY2 hβK
  have hbread := breadMatrix_glmEstJac ν b β'
  have hA : (breadMatrix ν (glmEstJac b) (WithLp.toLp 2 β')).det ≠ 0 := by
    rw [hbread]
    exact (h.posDef_glmBread hβK).det_pos.ne'
  have hYE := PosteriorLimit.hasLaw_toLp_of_hasLaw hY
  have hsand : glmSandwich ν b β' = (breadMatrix ν (glmEstJac b) (WithLp.toLp 2 β'))⁻¹ *
      meatMatrix ν (glmEstFun b) (WithLp.toLp 2 β') *
      ((breadMatrix ν (glmEstJac b) (WithLp.toLp 2 β'))⁻¹)ᵀ := by
    rw [hbread, meatMatrix_glmEstFun, transpose_nonsing_inv, transpose_glmBread, glmSandwich]
  rw [hsand] at hYE
  have hres := vectorZEstimator_tendstoInDistribution_of_root hO hr hψm hJm hderiv hcont
    (integrable_const _) hdom hzero hmemLp hA
    (θh := fun n ω => WithLp.toLp 2 (canonicalFit b Θ K O n ω))
    (fun n => (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (aemeasurable_canonicalFit h.cumulant h.isCompact ⟨β', hβK⟩ hO.aemeasurable n))
    (hcons.comp_continuousAt (PiLp.continuous_toLp 2 _).continuousAt)
    (withProbTendingToOne_sum_glmEstFun_eq_zero hO h hβ' hcons) hYE
  exact hres.continuous_comp (PiLp.continuous_ofLp 2 _)

end Sample

end GLM

end CausalInference
