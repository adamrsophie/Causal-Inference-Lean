/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.StudentTMomentMatch
public import CausalInference.NetworkMetaRegression.BaselineBridgeStudentT

/-!
# The Gaussian limit of moment matched Student t laws

## Main definitions

* `matchedStudentTProbability`: the Student t probability measure at fixed mean,
  variance and kurtosis.

## Main results

* `matched_student_t_gaussian_limit`: the weak limit at a fixed mean and variance as
  kurtosis tends to three from above.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089, Section 2.2.1.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory Estimation Filter Set MetaAnalysis
open scoped ENNReal ProbabilityTheory Topology

/-- The Student t probability measure with the prescribed mean, variance and kurtosis. -/
noncomputable def matchedStudentTProbability (m : ℝ) {v κ : ℝ} (hv : 0 < v) (hκ : 3 < κ) :
    ProbabilityMeasure ℝ := by
  have h := (student_t_moment_match_iff m hv).2 ⟨hκ, rfl, rfl⟩
  have hν : 0 < studentTMomentMatchDF κ := by linarith [h.1]
  exact ⟨_, isProbabilityMeasure_studentTLocationScaleLaw hν h.2.1 m⟩

private theorem matched_student_mixing_spread (m : ℝ) {v κ : ℝ} (hv : 0 < v) (hκ : 3 < κ) :
    let ν := studentTMomentMatchDF κ
    let σ := studentTMomentMatchScale v κ
    let G := inverseGammaVarianceLaw (ν / 2) (ν * σ ^ 2 / 2)
    (∫⁻ q, ENNReal.ofReal ((q - v) ^ 2) ∂G) = ENNReal.ofReal (v ^ 2 * (κ - 3) / 3) := by
  intro ν σ G
  have hs := (student_t_moment_match_iff m hv).2 ⟨hκ, rfl, rfl⟩
  have hν : 4 < ν := hs.1
  have hσ : 0 < σ := hs.2.1
  have hν₀ : 0 < ν := by linarith
  have ha : 0 < ν / 2 := by positivity
  have hb : 0 < ν * σ ^ 2 / 2 := by positivity
  have hG : IsProbabilityMeasure G :=
    (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).2
      (isProbabilityMeasure_gammaMeasure ha hb)
  have hq : ∀ᵐ q ∂G, 0 < q := ae_pos_inverseGammaVarianceLaw _ _
  have hq₂ := lintegral_rpow_inverseGammaVarianceLaw ha hb (show (2 : ℝ) < ν / 2 by linarith)
  simp only [Real.rpow_two] at hq₂
  have hi : Integrable (fun q => q ^ 2) G :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ sq_nonneg)).1
      (hq₂.trans_ne ENNReal.ofReal_ne_top)
  have hmix : posteriorPredictive G (studentTNormalVarianceKernel m) =
      studentTLocationScaleLaw ν m σ := student_t_location_scale_mixture hν₀ hσ m
  have hmean := (normal_variance_mixture_moments G m hq hi).2.2.1
  have hk := (normal_variance_mixture_kurtosis G m hq hi).1
  rw [hmix, hs.2.2.1] at hmean
  rw [hmix, hs.2.2.2, ← hmean] at hk
  have he := variance_eq_sub ((memLp_two_iff_integrable_sq (by fun_prop)).2 hi)
  change Var[id; G] = (∫ q, q ^ 2 ∂G) - (∫ q, q ∂G) ^ 2 at he
  rw [← hmean] at he
  have hκ' := (eq_div_iff (pow_ne_zero 2 hv.ne')).1 hk
  have hvar : Var[id; G] = v ^ 2 * (κ - 3) / 3 := by
    rw [he]
    linarith [show v ^ 2 * (κ - 3) / 3 = κ * v ^ 2 / 3 - v ^ 2 by ring]
  rw [variance_eq_integral measurable_id.aemeasurable] at hvar
  have hvar' : (∫ q, (q - v) ^ 2 ∂G) = v ^ 2 * (κ - 3) / 3 := by
    simpa only [id_eq, ← hmean] using hvar
  have hm : MemLp (fun q => q - v) 2 G :=
    ((memLp_two_iff_integrable_sq (by fun_prop)).2 hi).sub (memLp_const v)
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq (by fun_prop)).1 hm) (ae_of_all _ fun _ => sq_nonneg _), hvar']

/-- At fixed positive variance, Student t laws matched to kurtoses tending to three from
above converge weakly to the Gaussian with the same mean and variance. -/
theorem matched_student_t_gaussian_limit (m : ℝ) {v : ℝ} (hv : 0 < v) (κ : ℕ → ℝ)
    (hκ : ∀ n, 3 < κ n) (h : Tendsto κ atTop (𝓝 3)) :
    Tendsto (fun n => matchedStudentTProbability m hv (hκ n)) atTop
      (𝓝 (baselineBridgeGaussianProbability m v)) := by
  let ν n := studentTMomentMatchDF (κ n)
  let σ n := studentTMomentMatchScale v (κ n)
  have hν (n : ℕ) : 0 < ν n := by
    have hp := ((student_t_moment_match_iff m hv).2 ⟨hκ n, rfl, rfl⟩).1
    change 4 < ν n at hp
    linarith
  have hσ (n : ℕ) : 0 < σ n :=
    ((student_t_moment_match_iff m hv).2 ⟨hκ n, rfl, rfl⟩).2.1
  let G (n : ℕ) : ProbabilityMeasure ℝ := ⟨inverseGammaVarianceLaw (ν n / 2)
    (ν n * (σ n) ^ 2 / 2), (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).2
      (isProbabilityMeasure_gammaMeasure (by have := hν n; positivity)
        (by have := hν n; have := hσ n; positivity))⟩
  have hSpread : Tendsto (fun n => ∫⁻ q, ENNReal.ofReal ((q - v) ^ 2) ∂(G n : Measure ℝ))
      atTop (𝓝 0) := by
    simp_rw [show ∀ n, (∫⁻ q, ENNReal.ofReal ((q - v) ^ 2) ∂(G n : Measure ℝ)) =
      ENNReal.ofReal (v ^ 2 * (κ n - 3) / 3) from
        fun n => matched_student_mixing_spread m hv (hκ n)]
    have ht : Tendsto (fun n => v ^ 2 * (κ n - 3) / 3) atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero, zero_div] using
        ((h.sub_const 3).const_mul (v ^ 2)).div_const 3
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  have hG : Tendsto G atTop (𝓝 (diracProba v)) := by
    apply tendsto_of_forall_isClosed_limsup_le'
    intro F hF
    change limsup (fun n => (G n : Measure ℝ) F) atTop ≤ Measure.dirac v F
    by_cases hv : v ∈ F
    · rw [Measure.dirac_apply_of_mem hv]
      exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ => prob_le_one)
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hF.isOpen_compl v hv
      let d := ENNReal.ofReal (ε ^ 2)
      have hd : d ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
      have ht : Tendsto (fun n => (∫⁻ q, ENNReal.ofReal ((q - v) ^ 2) ∂(G n : Measure ℝ)) / d)
          atTop (𝓝 0) := by
        simpa only [ENNReal.zero_div, Function.comp_def] using
          ((ENNReal.continuous_div_const d hd).tendsto 0).comp hSpread
      rw [Measure.dirac_apply' _ hF.measurableSet, indicator_of_notMem hv, ← ht.limsup_eq]
      refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
        (by isBoundedDefault) (by isBoundedDefault)
      refine (measure_mono (t := {q | d ≤ ENNReal.ofReal ((q - v) ^ 2)}) ?_).trans
        (meas_ge_le_lintegral_div (by fun_prop) hd ENNReal.ofReal_ne_top)
      intro q hq
      have hdist : ε ≤ |q - v| := by
        by_contra! hc
        exact (hball (show q ∈ Metric.ball v ε by simpa [Real.dist_eq] using hc)) hq
      exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by simpa [abs_of_pos hε] using hdist))
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  let f (q : ℝ) := ∫ x, g x ∂gaussianReal m q.toNNReal
  have hc : Continuous f := by
    change Continuous fun q : ℝ => ∫ x, g x ∂(baselineBridgeGaussianProbability m q : Measure ℝ)
    exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp
      (baseline_bridge_gaussian_probability_continuous.comp (continuous_const.prodMk continuous_id))
  have hb (q : ℝ) : ‖f q‖ ≤ ‖g‖ := by
    simpa only [f, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      norm_integral_le_of_norm_le_const
        (ae_of_all (gaussianReal m q.toNNReal) fun x => g.norm_coe_le_norm x)
  let F : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨f, hc⟩ (‖g‖ + ‖g‖) fun q r => by
      change dist (f q) (f r) ≤ _
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add (hb q) (hb r))
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hG F
  change Tendsto (fun n => ∫ q, f q ∂(G n : Measure ℝ)) atTop
    (𝓝 (∫ q, f q ∂Measure.dirac v)) at ht
  rw [integral_dirac] at ht
  refine ht.congr fun n => ?_
  have hmix : studentTNormalVarianceKernel m ∘ₘ (G n : Measure ℝ) =
      studentTLocationScaleLaw (ν n) m (σ n) :=
    student_t_location_scale_mixture (hν n) (hσ n) m
  change (∫ q, f q ∂(G n : Measure ℝ)) =
    ∫ x, g x ∂studentTLocationScaleLaw (ν n) m (σ n)
  have hinst : IsProbabilityMeasure (studentTNormalVarianceKernel m ∘ₘ (G n : Measure ℝ)) :=
    inferInstance
  have hi : Integrable (g : ℝ → ℝ) (studentTNormalVarianceKernel m ∘ₘ (G n : Measure ℝ)) :=
    BoundedContinuousFunction.integrable (studentTNormalVarianceKernel m ∘ₘ (G n : Measure ℝ)) g
  rw [← hmix, Measure.comp_eq_comp_const_apply]
  rw [Measure.comp_eq_comp_const_apply] at hi
  exact (Kernel.integral_comp hi).symm

end CausalInference.NetworkMetaRegression
