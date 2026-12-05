/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.HajekRegularLinearVector
public import CausalInference.Estimation.LikelihoodTestsVector
public import CausalInference.Estimation.NoncentralChiSquared
public import Mathlib.Probability.ProductMeasure

/-!
# Likelihood tests under local alternatives

## Main definitions

* `ParametricFamily.localAlternativeSampleLaw`: product sample laws along a local direction.
* `ParametricFamily.scoreSumLocal`, `ParametricFamily.scoreStatVecLocal`, and
  `ParametricFamily.lrStatVecLocal`: the normalized score and the two tests on finite samples.

## Main results

* `ParametricFamily.tendsto_measure_abs_ge_zero_local`: convergence in probability to zero
  transfers from the null to a local alternative.
* `ParametricFamily.scoreSumLocal_tendstoInDistribution`: the score has a shifted Gaussian limit.
* `ParametricFamily.waldStatVec_tendstoInDistribution_local`,
  `ParametricFamily.scoreStatVec_tendstoInDistribution_local`, and
  `ParametricFamily.lrStatVec_tendstoInDistribution_local`: the three tests have the same
  noncentral chi-squared limit.

## References

* A. W. van der Vaart (1998), Asymptotic Statistics, Cambridge University Press.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Matrix Set
open scoped Topology NNReal ENNReal RealInnerProductSpace

namespace CausalInference

namespace ParametricFamily

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {μ : Measure Ω}
  {O : ℕ → Ω → S} {p : ℕ} {F : ParametricFamily (Fin p → ℝ) S} {θ₀ : Fin p → ℝ}
  [SigmaFinite F.ν]

/-- The sample law at the local alternative `θ₀ + h / √n`. At indices for which the
alternative lies outside the parameter set, use the null sample law. -/
noncomputable def localAlternativeSampleLaw (F : ParametricFamily (Fin p → ℝ) S)
    [SigmaFinite F.ν] {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ F.Θ) (h : Fin p → ℝ) (n : ℕ) :
    ProbabilityMeasure (Fin n → S) := by
  classical
  exact if hθ : θ₀ + (√(n : ℝ))⁻¹ • h ∈ F.Θ then
    ⟨(F.pi n).law (θ₀ + (√(n : ℝ))⁻¹ • h), isProbabilityMeasure_law hθ⟩
  else ⟨(F.pi n).law θ₀, isProbabilityMeasure_law hθ₀⟩

/-- At an interior null, the local sample laws eventually equal the model's sample laws
evaluated at the local parameter. -/
theorem localAlternativeSampleLaw_eventually_eq (hΘ : F.Θ ∈ 𝓝 θ₀) (h : Fin p → ℝ) :
    ∀ᶠ n in atTop,
      (F.localAlternativeSampleLaw (mem_of_mem_nhds hΘ) h n : Measure (Fin n → S)) =
        (F.pi n).law (θ₀ + (√(n : ℝ))⁻¹ • h) := by
  filter_upwards [(tendsto_localAlternative θ₀ h).eventually hΘ] with n hn
  have hmem : θ₀ + (√(n : ℝ))⁻¹ • h ∈ F.Θ := hn
  let Q : ProbabilityMeasure (Fin n → S) :=
    ⟨(F.pi n).law (θ₀ + (√(n : ℝ))⁻¹ • h), isProbabilityMeasure_law hmem⟩
  have he : F.localAlternativeSampleLaw (mem_of_mem_nhds hΘ) h n = Q :=
    dite_eq_left hmem
  exact congrArg (fun P : ProbabilityMeasure (Fin n → S) ↦ (P : Measure (Fin n → S))) he

private theorem local_measure_tendsto {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [HasOuterApproxClosed E] {Q : ∀ n : ℕ, Measure (Fin n → S)}
    [∀ n, IsProbabilityMeasure (Q n)] {A : ∀ n : ℕ, (Fin n → S) → E} {L : Measure E}
    [IsProbabilityMeasure L] (hA : TendstoInDistribution A atTop id Q L)
    {B : Set E} (hB : MeasurableSet B) (hb : L (frontier B) = 0) :
    Tendsto (fun n ↦ Q n (A n ⁻¹' B)) atTop (𝓝 (L B)) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hA.tendsto
    (E := B) (by simpa using hb)
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at h
  exact h.congr fun n ↦ Measure.map_apply_of_aemeasurable (hA.forall_aemeasurable n) hB

variable [IsProbabilityMeasure μ]

omit [SigmaFinite F.ν] in
private theorem local_line_logLikRatio_limit (hO : IsIIDSample O μ)
    (hlaw : μ.map (O 0) = F.law θ₀) (hreg : F.IsRegularAtVec θ₀) {r : ℝ}
    (hs : F.IsScoreRegularVec θ₀ r) (h : Fin p → ℝ) (hm : F.LineMeasurable θ₀ h) :
    TendstoInDistribution
      (fun n : ℕ ↦ (F.line θ₀ h).logLikRatio O 0 (1 / √(n : ℝ)) n) atTop id
      (fun _ ↦ μ) (gaussianReal (-(F.line θ₀ h).fisherInfo 0 / 2)
        ((F.line θ₀ h).fisherInfo 0).toNNReal) := by
  let G := F.line θ₀ h
  let I := G.fisherInfo 0
  have hGlaw : μ.map (O 0) = G.law 0 := hlaw.trans (line_law_zero h).symm
  have hR := hreg.line_isRegularAt h
  obtain ⟨ρ, -, hS, hdl⟩ := line_isScoreRegular hreg hs h hm.1 hm.2
  have hN := sum_score_tendstoInDistribution hO hGlaw hR hm.1
    (P' := gaussianReal 0 I.toNNReal) (Y := id) HasLaw.id
  have hN' := hN.continuous_comp (g := fun z : ℝ ↦ z - I / 2) (by fun_prop)
  have hmap : (gaussianReal 0 I.toNNReal).map (fun z ↦ z - I / 2) =
      gaussianReal (-I / 2) I.toNNReal := by
    rw [gaussianReal_map_sub_const, zero_sub, neg_div]
  have hN'' := hN'.of_hasLaw ⟨(by fun_prop), hmap⟩ HasLaw.id
  have hD := G.logLikRatio_sub_tendstoInMeasure hO hGlaw hR hS hdl 1
  simp only [zero_add, one_mul, one_pow] at hD
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ hN'' hD
    (fun n ↦ G.aemeasurable_logLikRatio hO _ n)

private theorem local_weak_dirac_of_gaussian_tilt
    {Q : ∀ n : ℕ, Measure (Fin n → S)} [∀ n, IsProbabilityMeasure (Q n)]
    {D : ∀ n : ℕ, (Fin n → S) → ℝ} (hD : ∀ n, Measurable (D n))
    (hnull : TendstoInMeasure μ (fun n ω ↦ D n fun i ↦ O i ω) atTop 0)
    (hO : IsIIDSample O μ) {L : ℕ → Ω → ℝ} {v : ℝ≥0}
    (hL : TendstoInDistribution L atTop id (fun _ ↦ μ) (gaussianReal (-(v : ℝ) / 2) v))
    (hdom : ∀ᶠ n in atTop, ∀ g : ℝ → ℝ≥0∞, Measurable g →
      (∫⁻ ω, g (D n fun i ↦ O i ω) * ENNReal.ofReal (Real.exp (L n ω)) ∂μ) ≤
        ∫⁻ x, g (D n x) ∂Q n) :
    TendstoInDistribution D atTop id Q (Measure.dirac 0) := by
  let G := gaussianReal (-(v : ℝ) / 2) v
  let j : ℝ → ℝ × ℝ := fun z ↦ (0, z)
  let ρ := G.map j
  have hj : Measurable j := by unfold j; fun_prop
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hj.aemeasurable).2
    inferInstance
  have hDm n : AEMeasurable (fun ω ↦ D n fun i ↦ O i ω) μ :=
    (hD n).comp_aemeasurable (AEMeasurable.of_eval fun i ↦ hO.aemeasurable i)
  have h0 : TendstoInMeasure μ (fun n ω ↦ D n fun i ↦ O i ω) atTop (fun _ ↦ 0) := hnull
  have hprod := hL.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := Prod.swap) continuous_swap h0 hDm
  have hJoint : TendstoInDistribution (fun n ω ↦ (D n (fun i ↦ O i ω), L n ω))
      atTop id (fun _ ↦ μ) ρ :=
    hprod.of_hasLaw ⟨hj.aemeasurable, rfl⟩ HasLaw.id
  have hmass : (∫ z, Real.exp z ∂G) = 1 := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := -(v : ℝ) / 2) (v := v)) 1
    simpa [G, mgf, neg_div] using h
  have hmass' : (∫ z, Real.exp z.2 ∂ρ) = 1 := by
    rw [integral_map hj.aemeasurable (by fun_prop)]
    exact hmass
  let ν (n : ℕ) := (Q n).map (D n)
  have hν : ∀ᶠ n in atTop, ν n univ ≤ 1 := Eventually.of_forall fun n ↦ by
    change (Q n).map (D n) univ ≤ _
    rw [Measure.map_apply (hD n) MeasurableSet.univ, preimage_univ, measure_univ]
  have hdom' : ∀ᶠ n in atTop, ∀ g : ℝ → ℝ≥0∞, Measurable g →
      (∫⁻ ω, g (D n fun i ↦ O i ω) * ENNReal.ofReal (Real.exp (L n ω)) ∂μ) ≤
        ∫⁻ x, g x ∂ν n := by
    filter_upwards [hdom] with n hn g hg
    change _ ≤ ∫⁻ x, g x ∂(Q n).map (D n)
    rw [lintegral_map hg (hD n)]
    exact hn g hg
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (hD n).aemeasurable) aemeasurable_id).2 fun f ↦ ?_
  have hlim : (∫ z, f z.1 * Real.exp z.2 ∂ρ) = f 0 := by
    rw [integral_map hj.aemeasurable (by fun_prop)]
    change (∫ z, f 0 * Real.exp z ∂G) = _
    rw [integral_const_mul, hmass, mul_one]
  have ht := lecam_third_lemma hJoint hmass' hν hdom' f
  rw [hlim] at ht
  simp only [id_eq, integral_dirac]
  exact ht.congr fun n ↦ integral_map (hD n).aemeasurable f.continuous.aestronglyMeasurable

/-- A measurable statistic converging to zero in probability under the null also converges
to zero in probability under every fixed local direction with a measurable line. -/
theorem tendsto_measure_abs_ge_zero_local (hO : IsIIDSample O μ)
    (hlaw : μ.map (O 0) = F.law θ₀) (hreg : F.IsRegularAtVec θ₀) {r : ℝ}
    (hs : F.IsScoreRegularVec θ₀ r) (h : Fin p → ℝ) (hm : F.LineMeasurable θ₀ h)
    {D : ∀ n : ℕ, (Fin n → S) → ℝ} (hD : ∀ n, Measurable (D n))
    (hnull : TendstoInMeasure μ (fun n ω ↦ D n fun i ↦ O i ω) atTop 0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (F.pi n).law (θ₀ + (√(n : ℝ))⁻¹ • h) {x | ε ≤ |D n x|})
      atTop (𝓝 0) := by
  let G := F.line θ₀ h
  have hΘ := hreg.mem_nhds
  let Q (n : ℕ) : Measure (Fin n → S) :=
    F.localAlternativeSampleLaw (mem_of_mem_nhds hΘ) h n
  have : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦ (F.localAlternativeSampleLaw
    (mem_of_mem_nhds hΘ) h n).prop
  have hQ := localAlternativeSampleLaw_eventually_eq hΘ h
  have hR := hreg.line_isRegularAt h
  have hGlaw : μ.map (O 0) = G.law 0 := hlaw.trans (line_law_zero h).symm
  have hθ : Tendsto (fun n : ℕ ↦ 1 / √(n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_sqrt_natCast
  let v := (G.fisherInfo 0).toNNReal
  have hv : (v : ℝ) = G.fisherInfo 0 := Real.coe_toNNReal _ (G.fisherInfo_nonneg 0)
  have hL := local_line_logLikRatio_limit hO hlaw hreg hs h hm
  have hL' : TendstoInDistribution (fun n : ℕ ↦ G.logLikRatio O 0 (1 / √(n : ℝ)) n)
      atTop id (fun _ ↦ μ) (gaussianReal (-(v : ℝ) / 2) v) := by
    rw [hv]
    exact hL
  have hd := local_weak_dirac_of_gaussian_tilt (Q := Q) hD hnull hO hL' ?_
  · let B : Set ℝ := {z | ε ≤ |z|}
    have hc : IsClosed B := isClosed_le continuous_const continuous_abs
    have hb : Measure.dirac (0 : ℝ) B = 0 := by
      rw [Measure.dirac_apply' _ hc.measurableSet]
      simp [B, hε.not_ge]
    have ht := local_measure_tendsto hd hc.measurableSet (measure_mono_null hc.frontier_subset hb)
    rw [hb] at ht
    refine ht.congr' ?_
    filter_upwards [hQ] with n hn
    rw [show Q n = _ from hn]
    rfl
  · filter_upwards [hQ, hθ.eventually hR.mem_nhds, hθ.eventually hR.support] with n hn hGn hsup g hg
    have k := G.lintegral_mul_exp_logLikRatio hO hGlaw (mem_of_mem_nhds hR.mem_nhds)
      hGn hsup n (hg.comp (hD n))
    refine k.le.trans_eq ?_
    rw [show Q n = _ from hn, ← one_div]
    rfl

/-- The normalized sum of scores evaluated at the null in a sample of size `n`. -/
noncomputable def scoreSumLocal (F : ParametricFamily (Fin p → ℝ) S) (θ₀ : Fin p → ℝ)
    (n : ℕ) (x : Fin n → S) : EuclideanSpace ℝ (Fin p) :=
  (√(n : ℝ))⁻¹ • ∑ i : Fin n, WithLp.toLp 2 (F.scoreVec θ₀ (x i))

private theorem local_gaussian_add (m a : EuclideanSpace ℝ (Fin p))
    (I : Matrix (Fin p) (Fin p) ℝ) :
    (multivariateGaussian m I).map (fun z ↦ z + a) = multivariateGaussian (m + a) I := by
  conv_lhs =>
    rw [multivariateGaussian, Measure.map_map
      (show Measurable (fun z : EuclideanSpace ℝ (Fin p) ↦ z + a) by fun_prop) (by fun_prop)]
  conv_rhs => rw [multivariateGaussian]
  congr 1
  funext x
  simp only [Function.comp_apply]
  abel

private theorem local_gaussian_inner (I : Matrix (Fin p) (Fin p) ℝ) (hI : I.PosSemidef)
    (m t : EuclideanSpace ℝ (Fin p)) :
    (multivariateGaussian m I).map (fun z ↦ ⟪z, t⟫) =
      gaussianReal ⟪m, t⟫ (quadForm I t).toNNReal := by
  have hshift := local_gaussian_add 0 m I
  rw [zero_add] at hshift
  rw [← hshift, Measure.map_map (by fun_prop) (by fun_prop)]
  have hfun : ((fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪z, t⟫) ∘ fun z ↦ z + m) =
      (fun a : ℝ ↦ a + ⟪m, t⟫) ∘ fun z ↦ ⟪z, t⟫ := by
    funext z
    exact inner_add_left _ _ _
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
    multivariateGaussian_map_inner hI, gaussianReal_map_add_const, zero_add]
  rfl

omit [SigmaFinite F.ν] in
private theorem measurable_scoreSumLocal (hm : Measurable (F.scoreVec θ₀)) (n : ℕ) :
    Measurable (F.scoreSumLocal θ₀ n) := by
  have hsum : Measurable (fun x : Fin n → S ↦ ∑ i : Fin n, WithLp.toLp 2 (F.scoreVec θ₀ (x i))) :=
    Finset.measurable_fun_sum Finset.univ fun i _ ↦
      (PiLp.continuous_toLp 2 _).measurable.comp (hm.comp (measurable_pi_apply i))
  exact hsum.const_smul ((√(n : ℝ))⁻¹)

private theorem local_shifted_sampleMean_linear {f : S → ℝ} (hfm : Measurable f)
    (hfLp : MemLp (fun ω ↦ f (O 0 ω)) 2 μ) (hf0 : (∫ ω, f (O 0 ω) ∂μ) = 0) (a : ℝ) :
    IsAsymptoticallyLinear (fun n ω ↦ a + (n : ℝ)⁻¹ * ∑ i : Fin n, f (O i ω)) a f O μ := by
  have hAL := sampleMean_isAsymptoticallyLinear hfm hfLp
  simp only [hf0, sub_zero] at hAL
  refine ⟨hfm, hfLp, hf0, hAL.remainder.congr_left ?_⟩
  intro n
  refine ae_of_all _ fun ω ↦ ?_
  have hshift : a + (n : ℝ)⁻¹ * ∑ i : Fin n, f (O i ω) - a =
      sampleMean f O n ω := by
    rw [add_sub_cancel_left, sampleMean, Finset.sum_range]
  exact congrArg (fun a : ℝ ↦ √(n : ℝ) * a - (√(n : ℝ))⁻¹ * ∑ i ∈ range n, f (O i ω))
    ((sub_zero _).trans hshift.symm)

private theorem local_score_projection_null
    (hO : IsIIDSample O μ) (hlaw : μ.map (O 0) = F.law θ₀)
    (hreg : F.IsRegularAtVec θ₀) {r : ℝ} (hs : F.IsScoreRegularVec θ₀ r)
    (hI : (F.fisherInfoMatrix θ₀).PosSemidef)
    (t : EuclideanSpace ℝ (Fin p)) (g : BoundedContinuousFunction ℝ ℝ) :
    let I := F.fisherInfoMatrix θ₀
    let Q (n : ℕ) : Measure (Fin n → S) :=
      F.localAlternativeSampleLaw (mem_of_mem_nhds hreg.mem_nhds) 0 n
    Tendsto (fun n ↦ ∫ z, g ⟪z, t⟫ ∂(Q n).map (F.scoreSumLocal θ₀ n)) atTop
      (𝓝 (∫ z, g z ∂gaussianReal 0 (quadForm I t).toNNReal)) := by
  let I := F.fisherInfoMatrix θ₀
  let Q (n : ℕ) : Measure (Fin n → S) :=
    F.localAlternativeSampleLaw (mem_of_mem_nhds hreg.mem_nhds) 0 n
  let Z := F.scoreSumLocal θ₀
  let ν (n : ℕ) := (Q n).map (Z n)
  have hZm n : Measurable (Z n) := measurable_scoreSumLocal hs.measurable_scoreVec n
  have hQ := localAlternativeSampleLaw_eventually_eq hreg.mem_nhds 0
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪z, t⟫ :=
    continuous_id.inner continuous_const
  change Tendsto (fun n ↦ ∫ z, g ⟪z, t⟫ ∂ν n) atTop _
  have hN := sum_scoreVecE_tendstoInDistribution hO hlaw hreg hs.measurable_scoreVec
    (P' := multivariateGaussian 0 I) (Y := id) HasLaw.id
  have hN' := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hN.forall_aemeasurable hN.aemeasurable_limit).1 hN (g.compContinuous ⟨_, hc⟩)
  have hlim : (∫ z, g ⟪z, t⟫ ∂multivariateGaussian 0 I) =
      ∫ z, g z ∂gaussianReal 0 (quadForm I t).toNNReal := by
    rw [← integral_map hc.aemeasurable g.continuous.aestronglyMeasurable,
      local_gaussian_inner I hI, inner_zero_left]
  change Tendsto _ _ (𝓝 (∫ z, g ⟪z, t⟫ ∂multivariateGaussian 0 I)) at hN'
  rw [hlim] at hN'
  refine hN'.congr' ?_
  filter_upwards [hQ] with n hn
  have hmap : μ.map (fun ω (i : Fin n) ↦ O i ω) = (F.pi n).law θ₀ := by
    rw [hO.map_fin_eq_pi n, hlaw, pi_law n (mem_of_mem_nhds hreg.mem_nhds)]
  simp only [ν]
  rw [integral_map (f := fun z ↦ g ⟪z, t⟫) (hZm n).aemeasurable
      (g.continuous.comp hc).aestronglyMeasurable,
    show Q n = _ from hn, smul_zero, add_zero, ← hmap]
  rw [integral_map (f := fun x : Fin n → S ↦ g ⟪Z n x, t⟫)
    (AEMeasurable.of_eval fun i : Fin n ↦ hO.aemeasurable i)
    ((g.continuous.comp hc).measurable.comp (hZm n)).aestronglyMeasurable]
  simp [Z, scoreSumLocal, scoreVecE, Finset.sum_range]

private theorem local_score_projection_shift
    (hO : IsIIDSample O μ) (hlaw : μ.map (O 0) = F.law θ₀)
    (hreg : F.IsRegularAtVec θ₀) {r : ℝ} (hs : F.IsScoreRegularVec θ₀ r)
    (hI : (F.fisherInfoMatrix θ₀).PosDef)
    {h : Fin p → ℝ} (hh : h ≠ 0) (hm : F.LineMeasurable θ₀ h)
    (t : EuclideanSpace ℝ (Fin p)) (g : BoundedContinuousFunction ℝ ℝ) :
    let I := F.fisherInfoMatrix θ₀
    let Q (n : ℕ) : Measure (Fin n → S) :=
      F.localAlternativeSampleLaw (mem_of_mem_nhds hreg.mem_nhds) h n
    Tendsto (fun n ↦ ∫ z, g ⟪z, t⟫ ∂(Q n).map (F.scoreSumLocal θ₀ n)) atTop
      (𝓝 (∫ z, g z ∂gaussianReal ⟪WithLp.toLp 2 (I *ᵥ h), t⟫ (quadForm I t).toNNReal)) := by
  let I := F.fisherInfoMatrix θ₀
  let Q (n : ℕ) : Measure (Fin n → S) :=
    F.localAlternativeSampleLaw (mem_of_mem_nhds hreg.mem_nhds) h n
  let Z := F.scoreSumLocal θ₀
  let ν (n : ℕ) := (Q n).map (Z n)
  have hZm n : Measurable (Z n) := measurable_scoreSumLocal hs.measurable_scoreVec n
  have hQ := localAlternativeSampleLaw_eventually_eq hreg.mem_nhds h
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪z, t⟫ :=
    continuous_id.inner continuous_const
  change Tendsto (fun n ↦ ∫ z, g ⟪z, t⟫ ∂ν n) atTop _
  let T (n : ℕ) (x : Fin n → S) (j : Fin p) :=
    θ₀ j + (n : ℝ)⁻¹ * ∑ i : Fin n, F.scoreVec θ₀ (x i) j
  have hTm (n : ℕ) : Measurable (T n) := by
    refine Measurable.of_eval fun j ↦ ?_
    have hj : Measurable (fun z : S ↦ F.scoreVec θ₀ z j) :=
      (measurable_pi_apply j).comp hs.measurable_scoreVec
    have hsum : Measurable (fun x : Fin n → S ↦ ∑ i : Fin n, F.scoreVec θ₀ (x i) j) :=
      Finset.measurable_fun_sum Finset.univ fun i _ ↦ hj.comp (measurable_pi_apply i)
    exact measurable_const.add (hsum.const_mul (n : ℝ)⁻¹)
  have hlin j : IsAsymptoticallyLinear (fun n ω ↦ T n (fun i ↦ O i ω) j)
      (θ₀ j) (fun x ↦ F.scoreVec θ₀ x j) O μ := by
    have hsm : Measurable (fun z : S ↦ F.scoreVec θ₀ z j) :=
      (measurable_pi_apply j).comp hs.measurable_scoreVec
    have hmem : MemLp (fun z ↦ F.scoreVec θ₀ z j) 2 (μ.map (O 0)) := by
      rw [hlaw]
      exact hreg.memLp_scoreVec j
    have hLp := (memLp_map_measure_iff hsm.aestronglyMeasurable (hO.aemeasurable 0)).1 hmem
    have hmean : (∫ x, F.scoreVec θ₀ x j ∂F.law θ₀) = 0 :=
      integral_scoreVec_eq_zero hreg.mem_nhds hreg.interchange.1.self_of_nhds j
    have hz : (∫ ω, F.scoreVec θ₀ (O 0 ω) j ∂μ) = 0 := by
      rw [← integral_map (hO.aemeasurable 0) hsm.aestronglyMeasurable, hlaw]
      exact hmean
    exact local_shifted_sampleMean_linear hsm hLp hz (θ₀ j)
  let t' := WithLp.ofLp t
  let c := t' ⬝ᵥ h
  let g' := g.compContinuous ⟨fun x ↦ x + c, continuous_id.add continuous_const⟩
  have hN := tendsto_integral_pi_law_dotProduct hO hlaw hreg hs hI hh hm hTm hlin t' 1 g'
  have hcross : crossMoment (F.law θ₀) (F.scoreVec θ₀) (F.scoreVec θ₀) = I := rfl
  have hv : (∫ x, (t' ⬝ᵥ F.scoreVec θ₀ x) ^ 2 ∂F.law θ₀) = quadForm I t := by
    simp_rw [sq]
    rw [integral_dotProduct_mul_dotProduct hreg.memLp_scoreVec hreg.memLp_scoreVec, hcross]
    rfl
  rw [integral_dotProduct_mul_dotProduct hreg.memLp_scoreVec hreg.memLp_scoreVec, hcross,
    hv, one_mul, one_smul] at hN
  have hg' : (∫ x, g' x ∂gaussianReal (t' ⬝ᵥ I *ᵥ h - c) (quadForm I t).toNNReal) =
      (∫ x, g x ∂gaussianReal ⟪WithLp.toLp 2 (I *ᵥ h), t⟫ (quadForm I t).toNNReal) := by
    rw [show t = WithLp.toLp 2 t' from rfl, inner_toLp_toLp]
    conv_lhs =>
      change ∫ x, g (x + c) ∂gaussianReal (t' ⬝ᵥ I *ᵥ h - c) (quadForm I t).toNNReal
      rw [← integral_map (by fun_prop) g.continuous.aestronglyMeasurable,
        gaussianReal_map_add_const, sub_add_cancel]
  rw [hg'] at hN
  refine hN.congr' ?_
  filter_upwards [hQ, eventually_gt_atTop 0] with n hn hn0
  simp only [ν]
  rw [integral_map (f := fun z ↦ g ⟪z, t⟫) (hZm n).aemeasurable
      (g.continuous.comp hc).aestronglyMeasurable,
    show Q n = _ from hn]
  refine integral_congr_ae (ae_of_all _ fun x ↦ congrArg g ?_)
  change √(n : ℝ) * (t' ⬝ᵥ T n x - t' ⬝ᵥ (θ₀ + (√(n : ℝ))⁻¹ • h)) + c =
    ⟪Z n x, t⟫
  have hT : T n x = θ₀ + (n : ℝ)⁻¹ • ∑ i : Fin n, F.scoreVec θ₀ (x i) := by
    ext j
    simp [T]
  have hsqrt : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hn0)).ne'
  simp only [hT, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sum,
    Z, scoreSumLocal, ← WithLp.toLp_sum, ← WithLp.toLp_smul,
    show t = WithLp.toLp 2 t' from rfl, inner_toLp_toLp]
  dsimp [c]
  simp only [mul_sub, mul_add, ← mul_assoc, sqrt_mul_inv_self, mul_inv_cancel₀ hsqrt, one_mul]
  ring

/-- Under `θ₀ + h / √n` the normalized score at `θ₀` tends in distribution to a
Gaussian with mean `I(θ₀) h` and covariance `I(θ₀)`. -/
theorem scoreSumLocal_tendstoInDistribution (hO : IsIIDSample O μ)
    (hlaw : μ.map (O 0) = F.law θ₀) (hreg : F.IsRegularAtVec θ₀) {r : ℝ}
    (hs : F.IsScoreRegularVec θ₀ r) (hI : (F.fisherInfoMatrix θ₀).PosDef)
    {h : Fin p → ℝ} (hm : F.LineMeasurable θ₀ h) :
    TendstoInDistribution (F.scoreSumLocal θ₀) atTop id
      (fun n ↦ (F.localAlternativeSampleLaw (mem_of_mem_nhds hreg.mem_nhds) h n : Measure _))
      (multivariateGaussian (WithLp.toLp 2 (F.fisherInfoMatrix θ₀ *ᵥ h))
        (F.fisherInfoMatrix θ₀)) := by
  let I := F.fisherInfoMatrix θ₀
  let Q (n : ℕ) : Measure (Fin n → S) :=
    F.localAlternativeSampleLaw (mem_of_mem_nhds hreg.mem_nhds) h n
  have : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦
    (F.localAlternativeSampleLaw (mem_of_mem_nhds hreg.mem_nhds) h n).prop
  let Z := F.scoreSumLocal θ₀
  have hZm n : Measurable (Z n) := measurable_scoreSumLocal hs.measurable_scoreVec n
  change TendstoInDistribution Z atTop id Q _
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (hZm n).aemeasurable) aemeasurable_id).2 fun f ↦ ?_
  let ν (n : ℕ) := (Q n).map (Z n)
  have hν : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n) := Eventually.of_forall fun n ↦
    (Measure.isProbabilityMeasure_map_iff (hZm n).aemeasurable).2 inferInstance
  have ht := tendsto_integral_of_forall_inner hν
    (L := multivariateGaussian (WithLp.toLp 2 (I *ᵥ h)) I) ?_ f
  · exact ht.congr fun n ↦ integral_map (hZm n).aemeasurable f.continuous.aestronglyMeasurable
  intro t g
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪z, t⟫ :=
    continuous_id.inner continuous_const
  rw [← integral_map hc.aemeasurable g.continuous.aestronglyMeasurable,
    local_gaussian_inner I hI.posSemidef]
  by_cases hh : h = 0
  · subst h
    simp only [mulVec_zero, WithLp.toLp_zero, inner_zero_left]
    exact local_score_projection_null hO hlaw hreg hs hI.posSemidef t g
  · exact local_score_projection_shift hO hlaw hreg hs hI hh hm t g

private theorem local_integral_eval {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] {Q : ∀ n : ℕ, Measure (Fin n → S)} [∀ n, IsProbabilityMeasure (Q n)]
    (n : ℕ) {U : (Fin n → S) → A} (hU : AEMeasurable U (Q n))
    (f : BoundedContinuousFunction A ℝ) :
    (∫ x, f (U (x n)) ∂Measure.infinitePi Q) = ∫ x, f (U x) ∂Q n := by
  have hm := measurePreserving_eval_infinitePi Q n
  rw [← hm.map_eq]
  symm
  exact integral_map hm.measurable.aemeasurable
    (f.continuous.measurable.comp_aemeasurable (by rwa [hm.map_eq])).aestronglyMeasurable

private theorem local_slutsky {E G R : Type*} [SeminormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace R] [MeasurableSpace R] [BorelSpace R]
    {Q : ∀ n : ℕ, Measure (Fin n → S)} [∀ n, IsProbabilityMeasure (Q n)]
    {X : ∀ n : ℕ, (Fin n → S) → E} {Y : ∀ n : ℕ, (Fin n → S) → G}
    {L : Measure E} [IsProbabilityMeasure L] {c : G} {g : E × G → R}
    (hg : Continuous g) (hX : TendstoInDistribution X atTop id Q L)
    (hY : ∀ n, Measurable (Y n))
    (hp : ∀ ε > 0, Tendsto (fun n ↦ Q n {x | ε ≤ ‖Y n x - c‖}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n x ↦ g (X n x, Y n x)) atTop (fun z ↦ g (z, c)) Q L := by
  let P := Measure.infinitePi Q
  have hm n : MeasurePreserving (fun x : ∀ n : ℕ, Fin n → S ↦ x n) P (Q n) :=
    measurePreserving_eval_infinitePi Q n
  have hXm n : AEMeasurable (fun x : ∀ k : ℕ, Fin k → S ↦ X n (x n)) P := by
    have h := hX.forall_aemeasurable n
    rw [← (hm n).map_eq] at h
    exact h.comp_measurable (hm n).measurable
  have hYm n := (hY n).comp (hm n).measurable
  have hXp : TendstoInDistribution (fun n x ↦ X n (x n)) atTop id (fun _ ↦ P) L := by
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hXm
      hX.aemeasurable_limit).2 fun f ↦ ?_
    exact ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hX.forall_aemeasurable hX.aemeasurable_limit).1 hX f).congr
        (fun n ↦ (local_integral_eval n (hX.forall_aemeasurable n) f).symm)
  have hYp : TendstoInMeasure P (fun n x ↦ Y n (x n)) atTop (fun _ ↦ c) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine (hp ε hε).congr fun n ↦ ?_
    have hm' : MeasurableSet {x | ε ≤ ‖Y n x - c‖} :=
      measurableSet_le measurable_const (((hY n).sub_const _).norm)
    exact ((hm n).measure_preimage hm'.nullMeasurableSet).symm
  have h := hXp.continuous_comp_prodMk_of_tendstoInMeasure_const hg hYp
    (fun n ↦ (hYm n).aemeasurable)
  have hA n : AEMeasurable (fun x ↦ g (X n x, Y n x)) (Q n) :=
    hg.measurable.comp_aemeasurable ((hX.forall_aemeasurable n).prodMk (hY n).aemeasurable)
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hA
    h.aemeasurable_limit).2 fun f ↦ ?_
  exact ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).1 h f).congr
      (fun n ↦ local_integral_eval n (hA n) f)

private theorem local_regularVec_nullCentered (hΘ : F.Θ ∈ 𝓝 θ₀)
    {T : ∀ n : ℕ, (Fin n → S) → Fin p → ℝ} {I : Matrix (Fin p) (Fin p) ℝ}
    (hT : F.IsHajekRegularVec T θ₀ (multivariateGaussian 0 I)) (h : Fin p → ℝ) :
    TendstoInDistribution (fun (n : ℕ) x ↦
      √(n : ℝ) • (WithLp.toLp 2 (T n x) - WithLp.toLp 2 θ₀ : EuclideanSpace ℝ (Fin p)))
      atTop id (fun n ↦ (F.localAlternativeSampleLaw (mem_of_mem_nhds hΘ) h n : Measure _))
      (multivariateGaussian (WithLp.toLp 2 h) I) := by
  let a : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 h
  have hm (n : ℕ) : Measurable fun x ↦
      √(n : ℝ) • (WithLp.toLp 2 (T n x) - WithLp.toLp 2 θ₀ : EuclideanSpace ℝ (Fin p)) := by
    have ht : Measurable (fun x ↦ WithLp.toLp 2 (T n x) : (Fin n → S) → EuclideanSpace ℝ (Fin p)) :=
      (PiLp.continuous_toLp 2 _).measurable.comp (hT.measurable n)
    exact (ht.sub_const (WithLp.toLp 2 θ₀)).const_smul (√(n : ℝ))
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (hm n).aemeasurable) aemeasurable_id).2 fun f ↦ ?_
  let g := f.compContinuous ⟨fun z ↦ z + a, continuous_id.add continuous_const⟩
  have ht := hT.tendsto h g
  have hmap := local_gaussian_add 0 a I
  rw [zero_add] at hmap
  have hlim : (∫ z, g z ∂multivariateGaussian 0 I) = ∫ z, f z ∂multivariateGaussian a I := by
    rw [← hmap, integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
    rfl
  rw [hlim] at ht
  refine ht.congr' ?_
  filter_upwards [localAlternativeSampleLaw_eventually_eq hΘ h, eventually_gt_atTop 0]
    with n hn hn0
  simp only [hn]
  refine integral_congr_ae (ae_of_all _ fun x ↦ congrArg f ?_)
  change √(n : ℝ) • (WithLp.toLp 2 (T n x) - WithLp.toLp 2 (θ₀ + (√(n : ℝ))⁻¹ • h))
    + a = √(n : ℝ) • (WithLp.toLp 2 (T n x) - WithLp.toLp 2 θ₀)
  have hroot : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hn0)).ne'
  rw [WithLp.toLp_add, WithLp.toLp_smul, sub_add_eq_sub_sub, smul_sub, smul_smul,
    mul_inv_cancel₀ hroot, one_smul, sub_add_cancel]

variable [NeZero p] {T : ∀ n : ℕ, (Fin n → S) → Fin p → ℝ}

/-- The Wald statistic under a local alternative converges to the noncentral chi-squared
law, with noncentrality `hᵀ I(θ₀) h`. The information estimate is allowed to be random
and consistent at the null. -/
theorem waldStatVec_tendstoInDistribution_local (hO : IsIIDSample O μ)
    (hlaw : μ.map (O 0) = F.law θ₀) (hreg : F.IsRegularAtVec θ₀) {r : ℝ}
    (hs : F.IsScoreRegularVec θ₀ r) (hI : (F.fisherInfoMatrix θ₀).PosDef)
    (hm : ∀ u, F.LineMeasurable θ₀ u) (hT : ∀ n, Measurable (T n))
    (hθ : TendstoInMeasure μ (fun n ω ↦ T n fun i ↦ O i ω) atTop (fun _ ↦ θ₀))
    (hroot : WithProbTendingToOne μ
      (fun n ↦ {ω | ∑ i ∈ range n, F.scoreVec (T n fun i ↦ O i ω) (O i ω) = 0}))
    (h : Fin p → ℝ) {Ih : ∀ n : ℕ, (Fin n → S) → Fin p → Fin p → ℝ}
    (hIm : ∀ n, Measurable (Ih n))
    (hIc : TendstoInMeasure μ (fun n ω ↦ Ih n fun i ↦ O i ω) atTop
      (fun _ ↦ (F.fisherInfoMatrix θ₀ : Fin p → Fin p → ℝ))) :
    TendstoInDistribution
      (fun n ↦ waldStatVec (fun _ ↦ T n) θ₀ (fun _ x ↦ Matrix.of (Ih n x)) n) atTop id
      (fun n ↦ (F.localAlternativeSampleLaw (mem_of_mem_nhds hreg.mem_nhds) h n : Measure _))
      (noncentralChiSquared p (quadForm (F.fisherInfoMatrix θ₀) (WithLp.toLp 2 h)).toNNReal) := by
  let I := F.fisherInfoMatrix θ₀
  let J : Fin p → Fin p → ℝ := I
  let Q (n : ℕ) : Measure (Fin n → S) :=
    F.localAlternativeSampleLaw (mem_of_mem_nhds hreg.mem_nhds) h n
  have : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦
    (F.localAlternativeSampleLaw (mem_of_mem_nhds hreg.mem_nhds) h n).prop
  have hReg := (mle_isHajekRegularVec hO hlaw hreg hs hI hm hT hθ hroot).1
  have hN := local_regularVec_nullCentered hreg.mem_nhds hReg h
  let g (z : EuclideanSpace ℝ (Fin p) × (Fin p → Fin p → ℝ)) :=
    quadForm (Matrix.of z.2) z.1
  have hg : Continuous g := by
    have hc : Continuous (fun z : EuclideanSpace ℝ (Fin p) × (Fin p → Fin p → ℝ) ↦
        WithLp.ofLp z.1) := (PiLp.continuous_ofLp 2 _).comp continuous_fst
    exact hc.dotProduct (Continuous.matrix_mulVec continuous_snd hc)
  have hD n : Measurable fun x ↦ ‖Ih n x - J‖ :=
    ((hIm n).sub_const _).norm
  have hnull : TendstoInMeasure μ (fun n ω ↦ ‖Ih n (fun i ↦ O i ω) - J‖) atTop 0 := by
    change TendstoInMeasure μ (fun n ω ↦ ‖Ih n (fun i ↦ O i ω) - J‖) atTop (fun _ ↦ 0)
    have hcont : Continuous fun A : Fin p → Fin p → ℝ ↦ ‖A - J‖ :=
      (continuous_id.sub continuous_const).norm
    have ht := hIc.comp_continuousAt hcont.continuousAt
    change TendstoInMeasure μ (fun n ω ↦ ‖Ih n (fun i ↦ O i ω) - J‖) atTop
      (fun _ ↦ ‖J - J‖) at ht
    simpa only [sub_self, norm_zero] using ht
  have hsmall (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ Q n {x | ε ≤ ‖Ih n x - J‖}) atTop (𝓝 0) := by
    have H := tendsto_measure_abs_ge_zero_local hO hlaw hreg hs h (hm h) hD hnull hε
    simp only [abs_of_nonneg (norm_nonneg _)] at H
    refine H.congr' ?_
    filter_upwards [localAlternativeSampleLaw_eventually_eq hreg.mem_nhds h] with n hn
    exact congrArg (fun P : Measure (Fin n → S) ↦ P _) hn.symm
  have hW := local_slutsky (Q := Q) hg hN hIm hsmall
  change TendstoInDistribution _ atTop (quadForm I) Q _ at hW
  have hmap := multivariateGaussian_map_quadForm_inv_noncentral hI.inv (WithLp.toLp 2 h)
  rw [nonsing_inv_nonsing_inv I (isUnit_iff_ne_zero.2 hI.det_pos.ne')] at hmap
  have hW' : TendstoInDistribution (fun (n : ℕ) x ↦
      g (√(n : ℝ) • (WithLp.toLp 2 (T n x) - WithLp.toLp 2 θ₀), Ih n x)) atTop id Q
      (noncentralChiSquared p (quadForm I (WithLp.toLp 2 h)).toNNReal) := by
    refine ⟨hW.forall_aemeasurable, aemeasurable_id, ?_⟩
    convert hW.tendsto using 2
    apply congrArg nhds
    apply Subtype.ext
    change (noncentralChiSquared p (quadForm I (WithLp.toLp 2 h)).toNNReal).map id =
      (multivariateGaussian (WithLp.toLp 2 h) I⁻¹).map (quadForm I)
    rw [Measure.map_id, hmap]
  refine hW'.congr (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
  exact (waldStatVec_eq_quadForm (fun _ ↦ T n) θ₀
    (fun _ x ↦ Matrix.of (Ih n x)) n x).symm

/-- The Wald limit with information evaluated at the estimator, when the information is
measurable and continuous at the null parameter. -/
theorem waldStatVec_fisherInfo_tendstoInDistribution_local (hO : IsIIDSample O μ)
    (hlaw : μ.map (O 0) = F.law θ₀) (hreg : F.IsRegularAtVec θ₀) {r : ℝ}
    (hs : F.IsScoreRegularVec θ₀ r) (hI : (F.fisherInfoMatrix θ₀).PosDef)
    (hm : ∀ u, F.LineMeasurable θ₀ u) (hT : ∀ n, Measurable (T n))
    (hθ : TendstoInMeasure μ (fun n ω ↦ T n fun i ↦ O i ω) atTop (fun _ ↦ θ₀))
    (hroot : WithProbTendingToOne μ
      (fun n ↦ {ω | ∑ i ∈ range n, F.scoreVec (T n fun i ↦ O i ω) (O i ω) = 0}))
    (h : Fin p → ℝ)
    (hIm : ∀ n, Measurable fun x ↦ (F.fisherInfoMatrix (T n x) : Fin p → Fin p → ℝ))
    (hIc : ContinuousAt (fun θ ↦ (F.fisherInfoMatrix θ : Fin p → Fin p → ℝ)) θ₀) :
    TendstoInDistribution
      (fun n ↦ waldStatVec (fun _ ↦ T n) θ₀ (fun _ x ↦ F.fisherInfoMatrix (T n x)) n)
      atTop id
      (fun n ↦ (F.localAlternativeSampleLaw (mem_of_mem_nhds hreg.mem_nhds) h n : Measure _))
      (noncentralChiSquared p (quadForm (F.fisherInfoMatrix θ₀) (WithLp.toLp 2 h)).toNNReal) := by
  let info : (Fin p → ℝ) → Fin p → Fin p → ℝ := fun θ ↦ F.fisherInfoMatrix θ
  have hIh : TendstoInMeasure μ (fun n ω ↦ info (T n fun i ↦ O i ω)) atTop
      (fun _ ↦ info θ₀) :=
    hθ.comp_continuousAt (show ContinuousAt info θ₀ from hIc)
  exact waldStatVec_tendstoInDistribution_local hO hlaw hreg hs hI hm hT hθ hroot h
    (Ih := fun n x ↦ F.fisherInfoMatrix (T n x)) hIm hIh

/-- The score statistic on a finite sample is the squared length of the normalized score
in the inverse information metric. -/
noncomputable def scoreStatVecLocal (F : ParametricFamily (Fin p → ℝ) S) (θ₀ : Fin p → ℝ)
    (n : ℕ) (x : Fin n → S) : ℝ :=
  quadForm (F.fisherInfoMatrix θ₀)⁻¹ (F.scoreSumLocal θ₀ n x)

/-- The likelihood ratio statistic on a finite sample is twice the increase in the
log likelihood from `θ₀` to the fitted parameter. -/
noncomputable def lrStatVecLocal (F : ParametricFamily (Fin p → ℝ) S)
    (T : ∀ n : ℕ, (Fin n → S) → Fin p → ℝ) (θ₀ : Fin p → ℝ) (n : ℕ) (x : Fin n → S) : ℝ :=
  2 * ∑ i : Fin n, (F.logLik (T n x) (x i) - F.logLik θ₀ (x i))

private theorem local_wald_equivalent (hO : IsIIDSample O μ)
    (hlaw : μ.map (O 0) = F.law θ₀) (hreg : F.IsRegularAtVec θ₀) {r : ℝ}
    (hs : F.IsScoreRegularVec θ₀ r) (hI : (F.fisherInfoMatrix θ₀).PosDef)
    (hm : ∀ u, F.LineMeasurable θ₀ u) (hT : ∀ n, Measurable (T n))
    (hθ : TendstoInMeasure μ (fun n ω ↦ T n fun i ↦ O i ω) atTop (fun _ ↦ θ₀))
    (hroot : WithProbTendingToOne μ
      (fun n ↦ {ω | ∑ i ∈ range n, F.scoreVec (T n fun i ↦ O i ω) (O i ω) = 0}))
    (h : Fin p → ℝ) {A : ∀ n : ℕ, (Fin n → S) → ℝ} (hA : ∀ n, Measurable (A n))
    (hnull : TendstoInMeasure μ (fun n ω ↦ A n (fun i ↦ O i ω) -
      waldStatVec (fun n ω ↦ T n fun i ↦ O i ω) θ₀
        (fun _ _ ↦ F.fisherInfoMatrix θ₀) n ω) atTop 0) :
    TendstoInDistribution A atTop id
      (fun n ↦ (F.localAlternativeSampleLaw (mem_of_mem_nhds hreg.mem_nhds) h n : Measure _))
      (noncentralChiSquared p (quadForm (F.fisherInfoMatrix θ₀) (WithLp.toLp 2 h)).toNNReal) := by
  let I := F.fisherInfoMatrix θ₀
  let Q (n : ℕ) : Measure (Fin n → S) :=
    F.localAlternativeSampleLaw (mem_of_mem_nhds hreg.mem_nhds) h n
  let W (n : ℕ) := waldStatVec (fun _ ↦ T n) θ₀ (fun _ _ ↦ I) n
  let D (n : ℕ) (x : Fin n → S) := A n x - W n x
  have hW : TendstoInDistribution W atTop id Q _ :=
    waldStatVec_tendstoInDistribution_local hO hlaw hreg hs hI hm hT hθ hroot h
      (Ih := fun _ _ ↦ I) (fun _ ↦ measurable_const) (tendstoInMeasure_const _)
  have hD n : Measurable (D n) := by
    let Y (x : Fin n → S) :=
      √(n : ℝ) • (WithLp.toLp 2 (T n x) - WithLp.toLp 2 θ₀ : EuclideanSpace ℝ (Fin p))
    have hY : Measurable Y := by
      have h : Measurable (fun x ↦ WithLp.toLp 2 (T n x) :
          (Fin n → S) → EuclideanSpace ℝ (Fin p)) :=
        (PiLp.continuous_toLp 2 _).measurable.comp (hT n)
      exact (h.sub_const (WithLp.toLp 2 θ₀)).const_smul (√(n : ℝ))
    have heq : W n = quadForm I ∘ Y := funext fun x ↦ waldStatVec_eq_quadForm _ _ _ n x
    exact (hA n).sub (heq ▸ (continuous_quadForm I).measurable.comp hY)
  have hsmall (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ Q n {x | ε ≤ ‖D n x - (0 : ℝ)‖}) atTop (𝓝 0) := by
    have H := tendsto_measure_abs_ge_zero_local hO hlaw hreg hs h (hm h) hD hnull hε
    simp only [sub_zero, Real.norm_eq_abs]
    refine H.congr' ?_
    filter_upwards [localAlternativeSampleLaw_eventually_eq hreg.mem_nhds h] with n hn
    exact congrArg (fun P : Measure (Fin n → S) ↦ P _) hn.symm
  have ht := local_slutsky (g := fun z : ℝ × ℝ ↦ z.1 + z.2) (c := 0)
    (by fun_prop) hW hD hsmall
  exact ht.congr (fun n ↦ ae_of_all _ fun x ↦ by simp [D, add_sub_cancel])
    (ae_of_all _ fun z ↦ add_zero z)

/-- The score statistic has a noncentral chi-squared limit under the local alternative, with
noncentrality `hᵀ I(θ₀) h`. The score and Wald difference is negligible under that law. -/
theorem scoreStatVec_tendstoInDistribution_local (hO : IsIIDSample O μ)
    (hlaw : μ.map (O 0) = F.law θ₀) (hreg : F.IsRegularAtVec θ₀) {r : ℝ}
    (hs : F.IsScoreRegularVec θ₀ r) (hI : (F.fisherInfoMatrix θ₀).PosDef)
    (hm : ∀ u, F.LineMeasurable θ₀ u) (hT : ∀ n, Measurable (T n))
    (hθ : TendstoInMeasure μ (fun n ω ↦ T n fun i ↦ O i ω) atTop (fun _ ↦ θ₀))
    (hroot : WithProbTendingToOne μ
      (fun n ↦ {ω | ∑ i ∈ range n, F.scoreVec (T n fun i ↦ O i ω) (O i ω) = 0}))
    (h : Fin p → ℝ) :
    TendstoInDistribution (F.scoreStatVecLocal θ₀) atTop id
      (fun n ↦ (F.localAlternativeSampleLaw (mem_of_mem_nhds hreg.mem_nhds) h n : Measure _))
      (noncentralChiSquared p (quadForm (F.fisherInfoMatrix θ₀) (WithLp.toLp 2 h)).toNNReal) := by
  refine local_wald_equivalent hO hlaw hreg hs hI hm hT hθ hroot h (fun n ↦ ?_) ?_
  · exact (continuous_quadForm (F.fisherInfoMatrix θ₀)⁻¹).measurable.comp
      (measurable_scoreSumLocal hs.measurable_scoreVec n)
  · have he : ∀ n ω, F.scoreStatVecLocal θ₀ n (fun i ↦ O i ω) = F.scoreStatVec O θ₀ n ω := by
      intro n ω
      simp [scoreStatVecLocal, scoreStatVec, scoreSumLocal, scoreVecE, Finset.sum_range]
    refine (scoreStatVec_sub_waldStatVec_tendstoInMeasure hO hlaw hreg hs hI hθ hroot).congr'
      (Eventually.of_forall fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
    exact congrArg (fun a : ℝ ↦ a - _) (he n ω).symm

/-- The likelihood ratio statistic has a noncentral chi-squared limit under the local
alternative, with noncentrality `hᵀ I(θ₀) h`. The likelihood ratio and Wald difference is
negligible under that law. -/
theorem lrStatVec_tendstoInDistribution_local (hO : IsIIDSample O μ)
    (hlaw : μ.map (O 0) = F.law θ₀) (hreg : F.IsRegularAtVec θ₀) {r : ℝ}
    (hs : F.IsScoreRegularVec θ₀ r) (hI : (F.fisherInfoMatrix θ₀).PosDef)
    (hm : ∀ u, F.LineMeasurable θ₀ u) (hT : ∀ n, Measurable (T n))
    (hθ : TendstoInMeasure μ (fun n ω ↦ T n fun i ↦ O i ω) atTop (fun _ ↦ θ₀))
    (hroot : WithProbTendingToOne μ
      (fun n ↦ {ω | ∑ i ∈ range n, F.scoreVec (T n fun i ↦ O i ω) (O i ω) = 0}))
    (hlog : Measurable fun z : (Fin p → ℝ) × S ↦ F.logLik z.1 z.2) (h : Fin p → ℝ) :
    TendstoInDistribution (F.lrStatVecLocal T θ₀) atTop id
      (fun n ↦ (F.localAlternativeSampleLaw (mem_of_mem_nhds hreg.mem_nhds) h n : Measure _))
      (noncentralChiSquared p (quadForm (F.fisherInfoMatrix θ₀) (WithLp.toLp 2 h)).toNNReal) := by
  refine local_wald_equivalent hO hlaw hreg hs hI hm hT hθ hroot h (fun n ↦ ?_) ?_
  · unfold lrStatVecLocal
    apply Measurable.const_mul
    exact Finset.measurable_fun_sum _ fun i _ ↦
      (hlog.comp ((hT n).prodMk (measurable_pi_apply i))).sub
        (hlog.comp (measurable_const.prodMk (measurable_pi_apply i)))
  · have he : ∀ n ω, F.lrStatVecLocal T θ₀ n (fun i ↦ O i ω) =
        F.lrStatVec O (fun n ω ↦ T n fun i ↦ O i ω) θ₀ n ω := by
      intro n ω
      simp [lrStatVecLocal, lrStatVec, Finset.sum_range]
    refine (lrStatVec_sub_waldStatVec_tendstoInMeasure hO hlaw hreg hs hI
      (fun n ↦ (hT n).comp_aemeasurable (AEMeasurable.of_eval fun i ↦ hO.aemeasurable i))
      hθ hroot).congr' (Eventually.of_forall fun n ↦ ae_of_all _ fun ω ↦ ?_)
        (ae_of_all _ fun _ ↦ rfl)
    exact congrArg (fun a : ℝ ↦ a - _) (he n ω).symm

/-- For every fixed critical value, the rejection probability converges to the upper tail
of the noncentral chi-squared limit. -/
theorem tendsto_rejectionProbability_local (hΘ : F.Θ ∈ 𝓝 θ₀) (h : Fin p → ℝ)
    {A : ∀ n : ℕ, (Fin n → S) → ℝ}
    (hA : TendstoInDistribution A atTop id
      (fun n ↦ (F.localAlternativeSampleLaw (mem_of_mem_nhds hΘ) h n : Measure _))
      (noncentralChiSquared p (quadForm (F.fisherInfoMatrix θ₀) (WithLp.toLp 2 h)).toNNReal))
    (c : ℝ) :
    Tendsto (fun n ↦ (F.pi n).law (θ₀ + (√(n : ℝ))⁻¹ • h) {x | c < A n x}) atTop
      (𝓝 (noncentralChiSquared p (quadForm (F.fisherInfoMatrix θ₀) (WithLp.toLp 2 h)).toNNReal
        (Ioi c))) := by
  have ht := local_measure_tendsto hA (B := Ioi c) measurableSet_Ioi
    (by rw [frontier_Ioi, measure_singleton])
  refine ht.congr' ?_
  filter_upwards [localAlternativeSampleLaw_eventually_eq hΘ h] with n hn
  exact congrArg (fun P : Measure (Fin n → S) ↦ P _) hn

end ParametricFamily

end CausalInference
