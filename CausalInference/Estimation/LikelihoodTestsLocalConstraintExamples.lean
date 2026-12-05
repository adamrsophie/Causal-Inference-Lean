/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.LikelihoodTestsLocalConstraint
public import CausalInference.Estimation.NormalLocationFamily
public import CausalInference.Estimation.LikelihoodInvariance
public import CausalInference.Estimation.GeneralizedLinearModelFitInstances

/-!
# A Gaussian intercept constraint under local alternatives

The unit variance Gaussian intercept is tested at two, with local direction three.

## Main definitions

* `GLM.normalConstraintFamily`: the Gaussian location family with one coefficient.
* `GLM.normalConstraintRecord`: the record with intercept covariate one.

## Main results

* `GLM.normal_constraint_wald_local`: the limit has one degree of freedom and noncentrality nine.

## References

* A. Wald (1943), Tests of statistical hypotheses concerning several parameters when the
  number of observations is large, Transactions of the American Mathematical Society.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Metric Filter Set Real
open scoped Topology NNReal

namespace CausalInference.GLM

open ParametricFamily

/-- The unit variance Gaussian location family parametrized by a single coefficient. -/
noncomputable def normalConstraintFamily : ParametricFamily (Fin 1 → ℝ) ℝ :=
  normalLocation.reparam (fun θ ↦ θ 0) univ (fun _ _ ↦ mem_univ _)

instance : SigmaFinite normalConstraintFamily.ν :=
  inferInstanceAs (SigmaFinite normalLocation.ν)

/-- One Gaussian response with a constant intercept covariate. -/
def normalConstraintRecord (x : ℝ) : (Fin 1 → ℝ) × ℝ := (interceptCovariate, x)

private theorem normalConstraint_record_measurable : Measurable normalConstraintRecord :=
  measurable_const.prodMk measurable_id

private theorem normalConstraint_law (θ : Fin 1 → ℝ) :
    normalConstraintFamily.law θ = gaussianReal (θ 0) 1 :=
  normalLocation_law _

private theorem normalConstraint_partial (θ : Fin 1 → ℝ) (x : ℝ) (j : Fin 1) :
    normalConstraintFamily.partialDeriv j θ x = normalLocation.densityDeriv (θ 0) x := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  change deriv (fun t ↦ normalLocation.density (Function.update θ 0 t 0) x) (θ 0) = _
  simp only [Function.update_self, densityDeriv]

private theorem normalConstraint_score (θ : Fin 1 → ℝ) (x : ℝ) (j : Fin 1) :
    normalConstraintFamily.scoreVec θ x j = x - θ 0 := by
  rw [scoreVec, normalConstraint_partial, ← normalLocation_score]
  rfl

private theorem normalConstraint_hessian (θ : Fin 1 → ℝ) (x : ℝ) (j k : Fin 1) :
    normalConstraintFamily.hessianLogLik j k θ x = -1 := by
  have hj : j = 0 := Subsingleton.elim _ _
  have hk : k = 0 := Subsingleton.elim _ _
  subst j k
  change deriv (fun u ↦ deriv (fun v ↦ Real.log (normalLocation.density
      (Function.update (Function.update θ 0 u) 0 v 0) x)) (Function.update θ 0 u 0))
    (θ 0) = _
  simp only [Function.update_self]
  exact normalLocation_hessLogLik _ _

private theorem normalConstraint_smooth (x : ℝ) :
    ContDiff ℝ 2 (fun θ ↦ normalConstraintFamily.density θ x) := by
  change ContDiff ℝ 2 (fun θ : Fin 1 → ℝ ↦ normalLocation.density (θ 0) x)
  simp_rw [normalLocation_density]
  fun_prop

private theorem normalConstraint_regular (θ : Fin 1 → ℝ) :
    normalConstraintFamily.IsRegularAtVec θ := by
  have hs := normalLocation_isRegularAt (θ 0)
  obtain ⟨r, hr, -, -, b₁, b₂, hb₁, hb₂, hbound⟩ := hs.smooth_dominated
  refine ⟨Eventually.of_forall fun u x ↦ iff_of_true (normalLocation_density_pos (u 0) x)
      (normalLocation_density_pos (θ 0) x),
    ⟨r, hr, subset_univ _, ae_of_all _ fun x ↦ (normalConstraint_smooth x).contDiffOn,
      b₁, b₂, hb₁, hb₂, ?_⟩, ?_⟩
  · filter_upwards [hbound] with x hx u hu j k
    have hmem : u 0 ∈ ball (θ 0) r :=
      mem_ball.mpr ((dist_le_pi_dist u θ 0).trans_lt (mem_ball.mp hu))
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simpa only [partialDeriv2, normalConstraint_partial, Function.update_self, densityDeriv2]
      using hx (u 0) hmem
  · intro j
    rw [show (fun x ↦ normalConstraintFamily.scoreVec θ x j) = normalLocation.score (θ 0)
      from funext fun x ↦ (normalConstraint_score θ x j).trans (normalLocation_score _ _).symm]
    exact hs.memLp_score

private theorem normalConstraint_score_regular (θ : Fin 1 → ℝ) :
    normalConstraintFamily.IsScoreRegularVec θ 1 := by
  have : IsProbabilityMeasure (normalConstraintFamily.law θ) := isProbabilityMeasure_law
    (mem_univ θ)
  refine IsScoreRegularVec.of_contDiffOn (F := normalConstraintFamily) (ε := 2) one_pos one_lt_two
    (ae_of_all _ fun x ↦ (normalConstraint_smooth x).contDiffOn)
    (ae_of_all _ fun x u _ ↦ normalLocation_density_pos (u 0) x)
    (measurable_pi_iff.2 fun j ↦ ?_) (fun u _ j k ↦ ?_)
    (H := fun _ ↦ 1) (integrable_const _) (ae_of_all _ fun x u _ j k ↦ ?_)
  · simp only [normalConstraint_score]
    exact measurable_id.sub_const _
  · rw [show normalConstraintFamily.hessianLogLik j k u = fun _ ↦ -1 from
      funext fun x ↦ normalConstraint_hessian u x j k]
    exact measurable_const
  · simp [normalConstraint_hessian]

private theorem normalConstraint_line (θ h : Fin 1 → ℝ) :
    normalConstraintFamily.LineMeasurable θ h := by
  let G := normalConstraintFamily.line θ h
  let u (t : ℝ) := θ 0 + t * h 0
  have hu (t : ℝ) : HasDerivAt u (h 0) t := by
    simpa [u] using ((hasDerivAt_id' t).mul_const (h 0)).const_add (θ 0)
  have hscore (t x : ℝ) : G.score t x = (x - u t) * h 0 := by
    have hd := (normalLocation_hasDerivAt_density x (u t)).comp t (hu t)
    change deriv (fun t ↦ normalLocation.density (u t) x) t /
      normalLocation.density (u t) x = _
    rw [show deriv (fun t ↦ normalLocation.density (u t) x) t = _ from hd.deriv]
    field_simp [(normalLocation_density_pos (u t) x).ne']
  have hess (t x : ℝ) : G.hessLogLik t x = -(h 0) ^ 2 := by
    have hd (s : ℝ) : deriv (fun v ↦ G.logLik v x) s = (x - u s) * h 0 :=
      ((normalLocation_hasDerivAt_logLik x (u s)).comp s (hu s)).deriv.trans
        (by rw [normalLocation_score])
    simp only [hessLogLik, hd]
    rw [(((hu t).const_sub x).mul_const (h 0)).deriv]
    ring
  refine ⟨?_, Eventually.of_forall fun t ↦ ?_⟩
  · change Measurable (G.score 0)
    have he : G.score 0 = fun x ↦ (x - u 0) * h 0 := funext (hscore 0)
    rw [he]
    exact (measurable_id.sub_const _).mul_const _
  · change Measurable (G.hessLogLik t)
    rw [show G.hessLogLik t = fun _ ↦ -(h 0) ^ 2 from funext (hess t)]
    exact measurable_const

private theorem normalConstraint_information (θ : Fin 1 → ℝ) :
    normalConstraintFamily.fisherInfoMatrix θ = 1 := by
  ext j k
  fin_cases j
  fin_cases k
  simpa [fisherInfoMatrix, normalConstraint_score, normalConstraint_law, fisherInfo,
    normalLocation_score, normalLocation_law, pow_two] using normalLocation_fisherInfo (θ 0)

private theorem normalConstraint_fit (θ : Fin 1 → ℝ) :
    FitRegular ((normalConstraintFamily.law θ).map normalConstraintRecord)
      (fun x ↦ x ^ 2 / 2) univ (closedBall θ 1) (closedBall (θ 0) 1) := by
  rw [normalConstraint_law]
  have hm := normalConstraint_record_measurable.aemeasurable (μ := gaussianReal (θ 0) 1)
  have hY : MemLp (id : ℝ → ℝ) 2 (gaussianReal (θ 0) 1) :=
    memLp_id_gaussianReal' 2 (by norm_num)
  have hX : ∀ᵐ q ∂(gaussianReal (θ 0) 1).map normalConstraintRecord,
      q.1 = interceptCovariate :=
    (ae_map_iff hm (isClosed_eq continuous_fst continuous_const).measurableSet).2
      (ae_of_all _ fun _ ↦ rfl)
  refine ⟨ExpDispersion.isCumulantFunction_normal, isCompact_closedBall _ _,
    isCompact_closedBall _ _, subset_univ _, ?_, ⟨1, ?_⟩, ?_, ?_⟩
  · filter_upwards [hX] with q hq β hβ
    rw [hq, interceptCovariate_dotProduct]
    exact mem_closedBall.mpr ((dist_le_pi_dist β θ 0).trans (mem_closedBall.mp hβ))
  · filter_upwards [hX] with q hq j
    simp [hq, interceptCovariate]
  · exact ((memLp_map_measure_iff measurable_snd.aestronglyMeasurable hm).2 hY).integrable
      (by norm_num)
  · intro v hv
    have hv' := (ae_map_iff hm (isClosed_eq
      (continuous_fst.dotProduct continuous_const) continuous_const).measurableSet).1 hv
    have h0 : v 0 = 0 := by
      simpa [normalConstraintRecord, interceptCovariate_dotProduct] using hv'
    ext j
    simpa only [Pi.zero_apply, Subsingleton.elim j (0 : Fin 1)] using h0

/-- The intercept Wald statistic for a null mean of two and a shift of three over
the square root of the sample size has one degree of freedom and noncentrality nine. -/
theorem normal_constraint_wald_local :
    TendstoInDistribution (fun (n : ℕ) x ↦ constraintWaldAt (fun u ↦ u ^ 2 / 2)
      univ (closedBall (2 : Fin 1 → ℝ) 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) 2 n
      (normalConstraintRecord ∘ x)) atTop id
      (fun n ↦ (normalConstraintFamily.localAlternativeSampleLaw
        (θ₀ := (2 : Fin 1 → ℝ)) (mem_univ _) 3 n : Measure _))
      (noncentralChiSquared 1 9) := by
  let θ : Fin 1 → ℝ := 2
  have := isProbabilityMeasure_law (F := normalConstraintFamily) (θ := θ) (mem_univ θ)
  obtain ⟨Ω, _, μ, O, _, -, hO, hlaw⟩ :=
    exists_isIIDSample (normalConstraintFamily.law θ)
  have hI : (normalConstraintFamily.fisherInfoMatrix θ).PosDef := by
    rw [normalConstraint_information]
    exact Matrix.PosDef.one
  have hY : MemLp (fun x ↦ (normalConstraintRecord x).2) 2 (normalConstraintFamily.law θ) := by
    rw [normalConstraint_law]
    exact memLp_id_gaussianReal' 2 (by norm_num)
  have hψ x : glmEstFun (fun u ↦ u ^ 2 / 2) (normalConstraintRecord x) (WithLp.toLp 2 θ) =
      (1 : ℝ) • WithLp.toLp 2 (normalConstraintFamily.scoreVec θ x) := by
    ext j
    simp [glmEstFun_apply, normalConstraint_score,
      normalConstraintRecord, interceptCovariate_dotProduct, interceptCovariate]
  have hinfo : glmBread ((normalConstraintFamily.law θ).map normalConstraintRecord)
      (fun u ↦ u ^ 2 / 2) θ = (1 : ℝ) • normalConstraintFamily.fisherInfoMatrix θ := by
    rw [normalConstraint_information, one_smul]
    ext j k
    fin_cases j
    fin_cases k
    simp only [glmBread, Matrix.of_apply, ExpDispersion.deriv_normalCumulant, deriv_id,
      one_mul, Matrix.one_apply_eq]
    rw [integral_map normalConstraint_record_measurable.aemeasurable (by fun_prop)]
    simp [normalConstraintRecord, interceptCovariate]
  have hC : Function.Injective ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ).mulVec := by
    intro u v huv
    simpa only [transpose_one, one_mulVec] using huv
  have ht := tendstoInDistribution_constraintWaldAt_local hO (hlaw 0).map_eq
    (normalConstraint_regular θ) (normalConstraint_score_regular θ) hI 3
    (normalConstraint_line θ 3) normalConstraint_record_measurable
    (normalConstraint_fit θ) hY (closedBall_mem_nhds θ one_pos) one_pos hψ hinfo hC
    (c := θ) (one_mulVec _)
  have hlam : (quadForm ((1 : Matrix (Fin 1) (Fin 1) ℝ) *
      (normalConstraintFamily.fisherInfoMatrix θ)⁻¹ * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ)⁻¹
        (WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (3 : Fin 1 → ℝ)))).toNNReal =
        9 := by
    rw [normalConstraint_information]
    norm_num [quadForm, dotProduct, Fin.sum_univ_one]
  rw [hlam] at ht
  simpa only [θ, div_one, Fintype.card_fin] using ht

end CausalInference.GLM
