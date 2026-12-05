/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PearsonChiSquared
public import CausalInference.Estimation.LikelihoodTestsLocal

/-!
# Pearson's statistic under local categorical alternatives

## Main definitions

* `pearsonLocalSampleLaw` is the categorical product law at the local alternative.

## Main results

* Pearson's statistic converges to a noncentral chi-squared law along a tangent direction
  to the probability simplex.

## References

* A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Matrix Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace CausalInference

open EffectMeasure NetworkMetaRegression ParametricFamily
open BiasAnalysis.MeasurementError (covMatrix)

variable {K : Type*} [Fintype K] [DecidableEq K]
  [MeasurableSpace K] [MeasurableSingletonClass K] {p h : K → ℝ}

private noncomputable def pearsonLine (p h : K → ℝ) (hw : IsWeights p)
    (hh : ∑ k, h k = 0) : ParametricFamily ℝ K where
  ν := Measure.count
  Θ := {u | ∀ k, 0 < p k + u * h k}
  density u k := p k + u * h k
  measurable_density _ := measurable_of_countable _
  density_nonneg _ hu k := (hu k).le
  integrable_density _ _ := Integrable.of_finite
  integral_density u _ := by
    rw [integral_count, sum_add_distrib, ← mul_sum, hw.2, hh, mul_zero, add_zero]

private instance (hw : IsWeights p) (hh : ∑ k, h k = 0) :
    IsFiniteMeasure (pearsonLine p h hw hh).ν :=
  inferInstanceAs (IsFiniteMeasure (Measure.count : Measure K))

omit [DecidableEq K] in
private theorem pearsonLine_law (hw : IsWeights p) (hh : ∑ k, h k = 0) (u : ℝ) :
    (pearsonLine p h hw hh).law u = stratumLaw (fun k => p k + u * h k) := by
  apply Measure.ext_of_singleton
  intro k
  rw [stratumLaw_singleton, ParametricFamily.law, withDensity_apply _ (measurableSet_singleton k)]
  change ∫⁻ x in {k}, ENNReal.ofReal (p x + u * h x) ∂(Measure.count : Measure K) = _
  rw [lintegral_singleton, Measure.count_singleton, mul_one]

omit [Fintype K] [DecidableEq K] [MeasurableSpace K] [MeasurableSingletonClass K] in
private theorem pearsonLine_near [Finite K] (hp : ∀ k, 0 < p k) (h : K → ℝ) :
    {u : ℝ | ∀ k, p k / 2 < p k + u * h k} ∈ 𝓝 0 := by
  have ho : IsOpen (⋂ k, {u : ℝ | p k / 2 < p k + u * h k}) :=
    isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop)
  rw [show {u : ℝ | ∀ k, p k / 2 < p k + u * h k} =
    ⋂ k, {u : ℝ | p k / 2 < p k + u * h k} by ext; simp]
  exact ho.mem_nhds (by simp [half_lt_self (hp _)])

omit [DecidableEq K] in
private theorem pearsonLine_density_hasDerivAt (hw : IsWeights p) (hh : ∑ k, h k = 0)
    (u : ℝ) (k : K) : HasDerivAt (fun z => (pearsonLine p h hw hh).density z k) (h k) u := by
  simpa [pearsonLine] using ((hasDerivAt_id u).mul_const (h k)).const_add (p k)

omit [DecidableEq K] in
private theorem pearsonLine_score (hw : IsWeights p) (hh : ∑ k, h k = 0)
    (u : ℝ) (k : K) : (pearsonLine p h hw hh).score u k = h k / (p k + u * h k) := by
  rw [ParametricFamily.score, densityDeriv, (pearsonLine_density_hasDerivAt hw hh u k).deriv]
  rfl

omit [DecidableEq K] in
private theorem pearsonLine_regular (hp : ∀ k, 0 < p k) (hw : IsWeights p)
    (hh : ∑ k, h k = 0) : (pearsonLine p h hw hh).IsRegularAt 0 := by
  have hnear := pearsonLine_near hp h
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hnear
  have h0 : (0 : ℝ) ∈ (pearsonLine p h hw hh).Θ := by simpa [pearsonLine] using hp
  have hpμ := isProbabilityMeasure_law h0
  refine ⟨?_, ⟨r, hr, ?_, ?_, fun k => |h k|, fun _ => 0,
    Integrable.of_finite, integrable_const _, ?_⟩, MemLp.of_discrete⟩
  · filter_upwards [hnear] with u hu k
    exact iff_of_true ((half_pos (hp k)).trans (hu k)) (by simpa [pearsonLine] using hp k)
  · exact fun u hu k => (half_pos (hp k)).trans (hb hu k)
  · exact ae_of_all _ fun k => show ContDiffOn ℝ 2 (fun u : ℝ => p k + u * h k) _ by fun_prop
  · refine ae_of_all _ fun k u _ =>
      ⟨by rw [densityDeriv, (pearsonLine_density_hasDerivAt hw hh u k).deriv], ?_⟩
    have he : (fun u => (pearsonLine p h hw hh).densityDeriv u k) = fun _ => h k :=
      funext fun z => (pearsonLine_density_hasDerivAt hw hh z k).deriv
    simp [densityDeriv2, he]

omit [DecidableEq K] in
private theorem pearsonLine_log_deriv (hw : IsWeights p) (hh : ∑ k, h k = 0)
    {u : ℝ} {k : K} (hu : 0 < p k + u * h k) :
    HasDerivAt (fun z => (pearsonLine p h hw hh).logLik z k)
      ((pearsonLine p h hw hh).score u k) u := by
  rw [pearsonLine_score]
  exact (pearsonLine_density_hasDerivAt hw hh u k).log hu.ne'

omit [DecidableEq K] in
private theorem pearsonLine_score_deriv (hw : IsWeights p) (hh : ∑ k, h k = 0)
    {u : ℝ} {k : K} (hu : 0 < p k + u * h k) :
    HasDerivAt (fun z => (pearsonLine p h hw hh).score z k)
      (-(h k ^ 2) / (p k + u * h k) ^ 2) u := by
  simp_rw [pearsonLine_score hw hh]
  convert (hasDerivAt_const u (h k)).div (pearsonLine_density_hasDerivAt hw hh u k) hu.ne'
    using 1
  · rfl
  · change -(h k ^ 2) / _ = (0 * (p k + u * h k) - h k * h k) / _
    simp [pow_two, pearsonLine]

omit [DecidableEq K] in
private theorem pearsonLine_hess (hw : IsWeights p) (hh : ∑ k, h k = 0)
    {u : ℝ} {k : K} (hu : 0 < p k + u * h k) :
    (pearsonLine p h hw hh).hessLogLik u k = -(h k ^ 2) / (p k + u * h k) ^ 2 := by
  rw [hessLogLik, ← (pearsonLine_score_deriv hw hh hu).deriv]
  apply Filter.EventuallyEq.deriv_eq
  have ho : IsOpen {z : ℝ | 0 < p k + z * h k} :=
    isOpen_lt continuous_const (by fun_prop)
  filter_upwards [ho.mem_nhds hu] with z hz
  exact (pearsonLine_log_deriv hw hh hz).deriv

omit [DecidableEq K] in
private theorem pearsonLine_score_regular (hp : ∀ k, 0 < p k) (hw : IsWeights p)
    (hh : ∑ k, h k = 0) :
    ∃ r, (pearsonLine p h hw hh).IsScoreRegular 0 r ∧
      (∀ᵐ k ∂(pearsonLine p h hw hh).law 0, ∀ u ∈ closedBall (0 : ℝ) r,
        HasDerivAt (fun z => (pearsonLine p h hw hh).logLik z k)
          ((pearsonLine p h hw hh).score u k) u) := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (pearsonLine_near hp h)
  have hb' (u : ℝ) (hu : u ∈ closedBall (0 : ℝ) (r / 2)) (k : K) :
      p k / 2 < p k + u * h k :=
    hb (mem_ball.2 ((mem_closedBall.1 hu).trans_lt (half_lt_self hr))) k
  have hpos (u : ℝ) (hu : u ∈ closedBall (0 : ℝ) (r / 2)) (k : K) :
      0 < p k + u * h k := (half_pos (hp k)).trans (hb' u hu k)
  have h0 : (0 : ℝ) ∈ (pearsonLine p h hw hh).Θ := by simpa [pearsonLine] using hp
  have hμ := isProbabilityMeasure_law h0
  refine ⟨r / 2, ⟨half_pos hr, measurable_of_countable _, fun _ _ => measurable_of_countable _,
    ?_, ?_, ?_⟩, ae_of_all _ fun k u hu => pearsonLine_log_deriv hw hh (hpos u hu k)⟩
  · exact ae_of_all _ fun k u hu => by
      rw [pearsonLine_hess hw hh (hpos u hu k)]
      exact pearsonLine_score_deriv hw hh (hpos u hu k)
  · refine ae_of_all _ fun k => ContinuousOn.congr ?_ fun u hu =>
      pearsonLine_hess hw hh (hpos u hu k)
    exact continuousOn_const.div (by fun_prop)
      fun u hu => pow_ne_zero _ (hpos u hu k).ne'
  · refine ⟨fun k => h k ^ 2 / (p k / 2) ^ 2, Integrable.of_finite,
      ae_of_all _ fun k u hu => ?_⟩
    rw [pearsonLine_hess hw hh (hpos u hu k), abs_div, abs_neg, abs_of_nonneg (sq_nonneg (h k)),
      abs_of_nonneg (sq_nonneg _)]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (half_pos (hp k)))
      (pow_le_pow_left₀ (half_pos (hp k)).le (hb' u hu k).le _)

omit [DecidableEq K] [MeasurableSpace K] [MeasurableSingletonClass K] in
private theorem pearsonLine_weights (hw : IsWeights p) (hh : ∑ k, h k = 0) {u : ℝ}
    (hu : ∀ k, 0 ≤ p k + u * h k) : IsWeights (fun k => p k + u * h k) :=
  ⟨hu, by rw [sum_add_distrib, ← mul_sum, hw.2, hh, mul_zero, add_zero]⟩

omit [DecidableEq K] [MeasurableSingletonClass K] in
/-- The categorical product at `p + h / √n` when this vector lies in the simplex.
At other indices the sample law is the null product. -/
noncomputable def pearsonLocalSampleLaw (p h : K → ℝ) (hw : IsWeights p) (n : ℕ) :
    ProbabilityMeasure (Fin n → K) := by
  classical
  let q : K → ℝ := fun k => p k + h k / √(n : ℝ)
  exact if hq : IsWeights q then
    ⟨Measure.pi fun _ : Fin n => stratumLaw q, by
      have := isProbabilityMeasure_stratumLaw hq
      infer_instance⟩
  else ⟨Measure.pi fun _ : Fin n => stratumLaw p, by
    have := isProbabilityMeasure_stratumLaw hw
    infer_instance⟩

omit [DecidableEq K] [MeasurableSingletonClass K] in
/-- At a positive null, local alternatives in a simplex tangent direction eventually
use the stated shifted categorical product laws. -/
theorem pearsonLocalSampleLaw_eventually_eq (hp : ∀ k, 0 < p k) (hw : IsWeights p)
    (hh : ∑ k, h k = 0) :
    ∀ᶠ n : ℕ in atTop, (pearsonLocalSampleLaw p h hw n : Measure (Fin n → K)) =
      Measure.pi (fun _ : Fin n => stratumLaw fun k => p k + h k / √(n : ℝ)) := by
  filter_upwards [tendsto_inv_sqrt_natCast.eventually (pearsonLine_near hp h)] with n hn
  have hq : IsWeights (fun k => p k + h k / √(n : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_comm (h _)] using
      pearsonLine_weights hw hh (fun k => (half_pos (hp k)).le.trans (hn k).le)
  simp [pearsonLocalSampleLaw, hq]

omit [DecidableEq K] in
private theorem pearsonLine_information_pos (hp : ∀ k, 0 < p k) (hw : IsWeights p)
    (hh : ∑ k, h k = 0) (hne : h ≠ 0) : 0 < (pearsonLine p h hw hh).fisherInfo 0 := by
  rw [fisherInfo, pearsonLine_law, integral_stratumLaw (by simpa using hw.1), standardizedRisk]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  apply Finset.sum_pos' (fun j _ => mul_nonneg (by simpa using (hp j).le) (sq_nonneg _))
  refine ⟨k, mem_univ _, mul_pos (by simpa using hp k) ?_⟩
  rw [pearsonLine_score, zero_mul, add_zero]
  exact sq_pos_of_ne_zero (div_ne_zero hk (hp k).ne')

/-- The displacement after standardizing each cell by the square root null probability. -/
noncomputable def pearsonLocalShift (p h : K → ℝ) : EuclideanSpace ℝ K :=
  WithLp.toLp 2 fun k => h k / √(p k)

omit [MeasurableSpace K] [MeasurableSingletonClass K] in
private theorem pearsonLocalShift_sum (p h : K → ℝ) (hh : ∑ k, h k = 0) :
    ∑ k, h k • pearsonCell p k = pearsonLocalShift p h := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, pearsonCell, pearsonLocalShift,
    WithLp.ofLp_toLp, smul_eq_mul]
  simp_rw [← mul_div_assoc, mul_sub, mul_ite, mul_one, mul_zero]
  simp [← Finset.sum_div, sum_sub_distrib, ← Finset.sum_mul, hh]

omit [MeasurableSpace K] [MeasurableSingletonClass K] in
private theorem pearsonLocalShift_fixed (hp : ∀ k, 0 < p k) (hh : ∑ k, h k = 0) :
    matrixCLM (pearsonProjection p) (pearsonLocalShift p h) = pearsonLocalShift p h := by
  let s : K → ℝ := fun k => √(p k)
  let m : K → ℝ := fun k => h k / √(p k)
  have hd : s ⬝ᵥ m = 0 := by
    rw [← hh, dotProduct]
    exact sum_congr rfl fun k _ => by
      dsimp [s, m]
      field_simp [(Real.sqrt_pos.2 (hp k)).ne']
  rw [matrixCLM_apply]
  change WithLp.toLp 2 ((1 - vecMulVec s s) *ᵥ m) = WithLp.toLp 2 m
  rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, hd, MulOpposite.op_zero, zero_smul, sub_zero]

omit [DecidableEq K] [MeasurableSpace K] [MeasurableSingletonClass K] in
private theorem pearsonLocalShift_norm (hp : ∀ k, 0 < p k) :
    ‖pearsonLocalShift p h‖ ^ 2 = ∑ k, h k ^ 2 / p k := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [pearsonLocalShift, div_pow, Real.sq_sqrt (hp _).le]

omit [MeasurableSpace K] [MeasurableSingletonClass K] in
private theorem pearsonProjection_psd (hw : IsWeights p) : (pearsonProjection p).PosSemidef := by
  have hP := Matrix.posSemidef_conjTranspose_mul_self (pearsonProjection p)
  rwa [conjTranspose_eq_transpose_of_trivial, pearsonProjection_transpose,
    pearsonProjection_mul p hw] at hP

omit [MeasurableSpace K] [MeasurableSingletonClass K] in
private theorem pearsonLocal_gaussian_inner (hw : IsWeights p) (t : EuclideanSpace ℝ K) :
    (multivariateGaussian (pearsonLocalShift p h) (pearsonProjection p)).map
        (fun z => ⟪z, t⟫) =
      gaussianReal ⟪pearsonLocalShift p h, t⟫ (quadForm (pearsonProjection p) t).toNNReal := by
  have he : (fun z : EuclideanSpace ℝ K => ⟪z, t⟫) = ⇑(innerSL ℝ t) := by
    funext z
    exact real_inner_comm t z
  rw [he, IsGaussian.map_eq_gaussianReal]
  congr 1
  · rw [(innerSL ℝ t).integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian]
    exact real_inner_comm (pearsonLocalShift p h) t
  · congr 1
    unfold quadForm
    rw [← covarianceBilin_multivariateGaussian (μ := pearsonLocalShift p h)
      (pearsonProjection_psd hw) t t, covarianceBilin_self IsGaussian.memLp_two_id]
    rfl

/-- The normalized standardized cell counts have a shifted Gaussian limit under the
categorical local alternatives. -/
theorem pearsonCellSum_tendstoInDistribution_local (hp : ∀ k, 0 < p k) (hw : IsWeights p)
    (hh : ∑ k, h k = 0) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → K) =>
      (√(n : ℝ))⁻¹ • ∑ i, pearsonCell p (x i)) atTop id
      (fun n => (pearsonLocalSampleLaw p h hw n : Measure (Fin n → K)))
      (multivariateGaussian (pearsonLocalShift p h) (pearsonProjection p)) := by
  classical
  let P := stratumLaw p
  have hpP : IsProbabilityMeasure P := isProbabilityMeasure_stratumLaw hw
  let μ := Measure.infinitePi fun _ : ℕ => P
  have hpμ : IsProbabilityMeasure μ := inferInstance
  let O (i : ℕ) (ω : ℕ → K) := ω i
  have hO : IsIIDSample O μ := pearson_categorical_iid hw
  have h0 : HasLaw (O 0) P μ :=
    ⟨(measurable_pi_apply 0).aemeasurable, Measure.infinitePi_map_eval _ 0⟩
  let Z (n : ℕ) (x : Fin n → K) := (√(n : ℝ))⁻¹ • ∑ i, pearsonCell p (x i)
  have hm (n : ℕ) : Measurable (Z n) := measurable_of_countable _
  let Q (n : ℕ) : Measure (Fin n → K) := pearsonLocalSampleLaw p h hw n
  have hprob (n : ℕ) : IsProbabilityMeasure (Q n) := (pearsonLocalSampleLaw p h hw n).prop
  change TendstoInDistribution Z atTop id Q _
  have hQ := pearsonLocalSampleLaw_eventually_eq hp hw hh
  by_cases hz : h = 0
  · have hm0 : pearsonLocalShift p h = 0 := by ext k; simp [pearsonLocalShift, hz]
    rw [hm0]
    have ht := (pearsonCellSum_tendstoInDistribution hp hw hO h0).tendsto
    refine ⟨fun n => (hm n).aemeasurable, aemeasurable_id, ht.congr' ?_⟩
    filter_upwards [hQ] with n hn
    apply Subtype.ext
    change μ.map (fun ω => Z n (fun i => O i ω)) = (Q n).map (Z n)
    have hr := hO.map_fin_eq_pi n
    rw [h0.map_eq] at hr
    rw [show Q n = _ from hn, hz]
    simp only [Pi.zero_apply, zero_div, add_zero]
    rw [← hr, Measure.map_map (hm n) (Measurable.of_eval fun i => measurable_pi_apply (i : ℕ))]
    rfl
  let F := pearsonLine p h hw hh
  have hF : F.law 0 = P := by simp [F, P, pearsonLine_law]
  have hreg : F.IsRegularAt 0 := pearsonLine_regular hp hw hh
  obtain ⟨r, hs, hd⟩ := pearsonLine_score_regular hp hw hh
  have hI : 0 < F.fisherInfo 0 := pearsonLine_information_pos hp hw hh hz
  have hP : ∀ᶠ n : ℕ in atTop, (1 / √(n : ℝ)) ∈ F.Θ := by
    have ht : Tendsto (fun n : ℕ => 1 / √(n : ℝ)) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_inv_sqrt_natCast
    exact ht.eventually hreg.mem_nhds
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (hm n).aemeasurable) aemeasurable_id).2 fun f => ?_
  have hν : ∀ᶠ n in atTop, IsProbabilityMeasure ((Q n).map (Z n)) :=
    Eventually.of_forall fun n =>
      (Measure.isProbabilityMeasure_map_iff (hm n).aemeasurable).2 (hprob n)
  refine (tendsto_integral_of_forall_inner hν (L := multivariateGaussian
    (pearsonLocalShift p h) (pearsonProjection p)) ?_ f).congr fun n =>
      integral_map (hm n).aemeasurable f.continuous.aestronglyMeasurable
  intro t g
  let φ (k : K) := ⟪pearsonCell p k, t⟫
  let T (n : ℕ) (x : Fin n → K) := (n : ℝ)⁻¹ * ∑ i, φ (x i)
  have hφm : Measurable φ := measurable_of_countable _
  have hv : MemLp (fun ω => pearsonCell p (O 0 ω)) 2 μ :=
    h0.memLp_fun_comp (f := pearsonCell p) MemLp.of_discrete
  obtain ⟨hmean, hcov⟩ := pearsonCell_moments hp hw h0
  have hφ0 : μ[fun ω => φ (O 0 ω)] = 0 := by
    have he := (innerSL ℝ t).integral_comp_comm (hv.integrable one_le_two)
    simpa only [innerSL_apply_apply, real_inner_comm t, hmean, map_zero, φ] using he
  have hlin : IsAsymptoticallyLinear (fun n ω => T n fun i => O i ω) 0 φ O μ := by
    have hl := sampleMean_isAsymptoticallyLinear hφm (hv.inner_const t)
    have he : (fun n ω => T n fun i => O i ω) = sampleMean φ O := by
      funext n ω
      exact congrArg ((n : ℝ)⁻¹ * ·) (Fin.sum_univ_eq_sum_range (fun i => φ (O i ω)) n)
    rw [he]
    simpa only [hφ0, sub_zero] using hl
  have hcross : (∫ k, φ k * F.score 0 k ∂F.law 0) = ⟪pearsonLocalShift p h, t⟫ := by
    rw [hF, integral_stratumLaw hw.1, standardizedRisk, ← pearsonLocalShift_sum p h hh, sum_inner]
    refine sum_congr rfl fun k _ => ?_
    rw [show F.score 0 k = h k / p k by
      simpa [F] using pearsonLine_score hw hh 0 k, real_inner_smul_left]
    change p k * (φ k * (h k / p k)) = h k * φ k
    field_simp [(hp k).ne']
  have hvar : (∫ k, φ k ^ 2 ∂F.law 0) = quadForm (pearsonProjection p) t := by
    have he := variance_inner_eq_covMatrix hv t
    rw [hcov, variance_of_integral_eq_zero (hv.inner_const t).aemeasurable hφ0] at he
    rw [hF, ← h0.integral_comp (f := fun k => φ k ^ 2) (hφm.pow_const 2).aestronglyMeasurable]
    exact he
  let g' := g.compContinuous ⟨fun y => y + 1, continuous_id.add continuous_const⟩
  have ht := F.tendsto_integral_pi_law_of_isAsymptoticallyLinear hO
    (h0.map_eq.trans hF.symm) hreg hs hd hI (fun n => measurable_of_countable (T n)) hlin 1 g'
  rw [hcross, hvar] at ht
  have hc : Continuous (fun z : EuclideanSpace ℝ K => ⟪z, t⟫) :=
    continuous_id.inner continuous_const
  rw [← integral_map hc.measurable.aemeasurable g.continuous.aestronglyMeasurable,
    pearsonLocal_gaussian_inner hw]
  have he : (∫ y, g' y ∂gaussianReal ((⟪pearsonLocalShift p h, t⟫ - 1) * 1)
      (quadForm (pearsonProjection p) t).toNNReal) =
      ∫ y, g y ∂gaussianReal ⟪pearsonLocalShift p h, t⟫
        (quadForm (pearsonProjection p) t).toNNReal := by
    change (∫ y, g (y + 1) ∂gaussianReal _ _) = _
    rw [mul_one, ← integral_map (φ := fun y : ℝ => y + 1) (by fun_prop)
      g.continuous.aestronglyMeasurable, gaussianReal_map_add_const, sub_add_cancel]
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [hQ, hP, eventually_gt_atTop 0] with n hn hFn hn0
  simp only [zero_add]
  have hmap := integral_map (μ := Q n) (φ := Z n) (f := fun z => g ⟪z, t⟫)
    (hm n).aemeasurable (g.continuous.comp hc).aestronglyMeasurable
  rw [F.pi_law n hFn, show F.law (1 / √(n : ℝ)) = _ from pearsonLine_law hw hh _,
    hmap, show Q n = _ from hn]
  have hp_eq (k : K) : 1 / √(n : ℝ) * h k = h k / √(n : ℝ) := by ring
  simp_rw [hp_eq]
  refine integral_congr_ae (ae_of_all _ fun x => congrArg g ?_)
  change √(n : ℝ) * (T n x - 1 / √(n : ℝ)) + 1 = ⟪Z n x, t⟫
  have hroot : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hn0)).ne'
  rw [mul_sub, mul_one_div_cancel hroot, sub_add_cancel]
  simp only [T, Z, inner_smul_left, RCLike.conj_to_real, sum_inner, φ]
  rw [← mul_assoc, sqrt_mul_inv_self]

omit [MeasurableSpace K] [MeasurableSingletonClass K] in
private theorem pearsonLocal_gaussian_norm [NeZero (Fintype.card K - 1)]
    (hp : ∀ k, 0 < p k) (hw : IsWeights p) (hh : ∑ k, h k = 0) :
    (multivariateGaussian (pearsonLocalShift p h) (pearsonProjection p)).map
        (fun z => ‖z‖ ^ 2) =
      noncentralChiSquared (Fintype.card K - 1) (∑ k, h k ^ 2 / p k).toNNReal := by
  let P := pearsonProjection p
  let m := pearsonLocalShift p h
  have hm := multivariateGaussian_map_matrixCLM (PosSemidef.one (n := K) (R := ℝ)) m P
  rw [Matrix.mul_one, pearsonProjection_transpose, pearsonProjection_mul p hw,
    pearsonLocalShift_fixed hp hh] at hm
  have hq := multivariateGaussian_map_quadForm_projection_noncentral
    (PosDef.one (n := K) (R := ℝ)) (pearsonProjection_transpose p)
    (by simpa only [Matrix.mul_one] using pearsonProjection_mul p hw)
    (r := Fintype.card K - 1) (by
      simpa only [Matrix.mul_one] using pearsonProjection_trace p hw) m
  have hl : quadForm P m = ∑ k, h k ^ 2 / p k := by
    rw [← pearsonProjection_norm p hw, pearsonLocalShift_fixed hp hh, pearsonLocalShift_norm hp]
  rw [hl] at hq
  rw [← hm, Measure.map_map (by fun_prop) (matrixCLM P).continuous.measurable]
  simpa only [P, Function.comp_def, pearsonProjection_norm p hw] using hq

/-- Under the categorical local alternatives `p + h / √n`, Pearson's statistic converges
to noncentral chi-squared with one fewer degree of freedom than cells and noncentrality
`∑ k, h k ^ 2 / p k`. -/
theorem pearsonStatistic_tendsto_noncentralChiSquared [NeZero (Fintype.card K - 1)]
    (hp : ∀ k, 0 < p k) (hw : IsWeights p) (hh : ∑ k, h k = 0) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → K) =>
      pearsonStatistic p n (categoryCount x)) atTop id
      (fun n => (pearsonLocalSampleLaw p h hw n : Measure (Fin n → K)))
      (noncentralChiSquared (Fintype.card K - 1) (∑ k, h k ^ 2 / p k).toNNReal) := by
  have hnorm : Continuous (fun z : EuclideanSpace ℝ K => ‖z‖ ^ 2) := by fun_prop
  have hc := (pearsonCellSum_tendstoInDistribution_local hp hw hh).continuous_comp hnorm
  refine ⟨fun n => (measurable_of_countable _).aemeasurable, aemeasurable_id, ?_⟩
  have he : (⟨(multivariateGaussian (pearsonLocalShift p h) (pearsonProjection p)).map
      (fun z => ‖z‖ ^ 2), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(noncentralChiSquared (Fintype.card K - 1) (∑ k, h k ^ 2 / p k).toNNReal).map id,
          inferInstance⟩ :=
    Subtype.ext ((pearsonLocal_gaussian_norm hp hw hh).trans Measure.map_id.symm)
  have ht := hc.tendsto
  simp only [Function.comp_id] at ht
  rw [he] at ht
  refine ht.congr fun n => Subtype.ext (congrArg (Measure.map · _) ?_)
  funext x
  exact (pearsonStatistic_eq_norm_sum p hp x).symm

/-- With one cell, Pearson's statistic has the degenerate zero degree of freedom limit under
the local sample laws. -/
theorem pearsonStatistic_tendsto_chiSquared_of_card_one (hK : Fintype.card K = 1)
    (hw : IsWeights p) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → K) =>
      pearsonStatistic p n (categoryCount x)) atTop id
      (fun n => (pearsonLocalSampleLaw p h hw n : Measure (Fin n → K))) (chiSquared 0) := by
  have hsub := Fintype.card_le_one_iff_subsingleton.mp hK.le
  let k : K := Classical.choice (Fintype.card_pos_iff.mp (by rw [hK]; decide))
  let _ : Unique K := ⟨⟨k⟩, fun _ => Subsingleton.elim _ _⟩
  have hk : p default = 1 := by simpa only [Fintype.sum_unique] using hw.2
  have hstat (n : ℕ) (x : Fin n → K) : pearsonStatistic p n (categoryCount x) = 0 := by
    have hcount : categoryCount x default = n := by
      simpa only [Fintype.sum_unique] using sum_categoryCount x
    simp [pearsonStatistic, hk, hcount]
  have hχ : chiSquared 0 = Measure.dirac (0 : ℝ) := by
    rw [chiSquared, show (fun z : EuclideanSpace ℝ (Fin 0) => ‖z‖ ^ 2) = fun _ => 0 by
      funext z
      rw [Subsingleton.elim z 0]
      simp, Measure.map_const]
    simp
  refine ⟨fun n => (measurable_of_countable _).aemeasurable, aemeasurable_id, ?_⟩
  have he (n : ℕ) : (⟨(pearsonLocalSampleLaw p h hw n : Measure (Fin n → K)).map
      (fun x => pearsonStatistic p n (categoryCount x)), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(chiSquared 0).map id, inferInstance⟩ :=
    Subtype.ext (by
      change (pearsonLocalSampleLaw p h hw n : Measure (Fin n → K)).map _ = (chiSquared 0).map id
      rw [Measure.map_id, hχ, show (fun x => pearsonStatistic p n (categoryCount x)) =
        fun _ => 0 from funext (hstat n), Measure.map_const]
      simp)
  change Tendsto (fun n => (⟨(pearsonLocalSampleLaw p h hw n : Measure (Fin n → K)).map
    (fun x => pearsonStatistic p n (categoryCount x)), inferInstance⟩ : ProbabilityMeasure ℝ))
    atTop _
  simp only [he]
  exact tendsto_const_nhds (X := ProbabilityMeasure ℝ)

end CausalInference
