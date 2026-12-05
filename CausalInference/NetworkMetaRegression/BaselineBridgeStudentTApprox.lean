/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.BaselineBridgeStudentTApproxLimit

/-!
# Student t moment matching for a new study baseline

## Main definitions

* `baselineConditionalMeanPosterior`: the joint posterior for a Gaussian conditional mean.

## Main results

* `baseline_predictive_posterior_moments`: the predictive mean and variance.
* `baseline_predictive_conditional_mean_mixture`: the reduction to a variance mixture.
* `baseline_predictive_moment_match_iff`: the existence and uniqueness criterion.
* `baseline_reference_moment_matched_student_t`: exactness under a Gaussian reference prior.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089, Section 2.2.1, pp. 5 to 6. The conditional Gaussian prediction accounts for
  uncertainty in the baseline mean and variance by mixing over their posterior. The authors fit
  a Student t law by maximum likelihood to the predictive draws, then use it as the prior for
  study baselines in the disconnected part of the network.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory MetaAnalysis Estimation
open scoped ENNReal NNReal ProbabilityTheory

/-- Mixing the conditional Gaussian law over a joint posterior gives mean equal to the
posterior mean of the location and variance equal to its variance plus the posterior
mean of the conditional variance. -/
theorem baseline_predictive_posterior_moments (Q : Measure (ℝ × ℝ)) [IsProbabilityMeasure Q]
    (hq : ∀ᵐ p ∂Q, 0 < p.2) (hm : MemLp Prod.fst 2 Q) (hi : Integrable Prod.snd Q) :
    let P := posteriorPredictive Q normalReferenceNewObservationKernel
    MemLp id 2 P ∧ (∫ x, x ∂P) = (∫ p, p.1 ∂Q) ∧
      Var[id; P] = Var[Prod.fst; Q] + (∫ p, p.2 ∂Q) := by
  intro P
  let K := normalReferenceNewObservationKernel
  have hcomp : K ∘ₘ Q = P := rfl
  have : IsProbabilityMeasure P := by rw [← hcomp]; infer_instance
  have hgauss (p : ℝ × ℝ) :
      (∫ x, x ^ 2 ∂gaussianReal p.1 p.2.toNNReal) = (p.2.toNNReal : ℝ) + p.1 ^ 2 := by
    have hv := variance_eq_sub (memLp_id_gaussianReal (μ := p.1) (v := p.2.toNNReal) 2)
    simp only [variance_id_gaussianReal, id_eq, Pi.pow_apply, integral_id_gaussianReal] at hv
    linarith
  have hs : (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂P) =
      ∫⁻ p, ENNReal.ofReal (p.2 + p.1 ^ 2) ∂Q := by
    rw [← hcomp, Measure.lintegral_bind K.aemeasurable (by fun_prop)]
    apply lintegral_congr_ae
    filter_upwards [hq] with p hp
    change (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂gaussianReal p.1 p.2.toNNReal) = _
    have hi₂ : Integrable (fun x : ℝ => x ^ 2) (gaussianReal p.1 p.2.toNNReal) :=
      (memLp_id_gaussianReal 2).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hi₂
      (ae_of_all _ sq_nonneg), hgauss, Real.coe_toNNReal _ hp.le]
  have hsQ : Integrable (fun p : ℝ × ℝ => p.2 + p.1 ^ 2) Q := hi.add hm.integrable_sq
  have hn : ∀ᵐ p : ℝ × ℝ ∂Q, 0 ≤ p.2 + p.1 ^ 2 := hq.mono fun _ h => by positivity
  have hsP : Integrable (fun x => x ^ 2) P :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ sq_nonneg)).1
      (hs.trans_ne ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hn).2 hsQ))
  have hp : MemLp id 2 P := (memLp_two_iff_integrable_sq (by fun_prop)).2 hsP
  have hx : (∫ x, x ∂P) = ∫ p, p.1 ∂Q := by
    rw [← hcomp, Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
    · change (∫ p : ℝ × ℝ, ∫ x, x ∂gaussianReal p.1 p.2.toNNReal ∂Q) = _
      simp only [integral_id_gaussianReal]
    · rw [← Measure.comp_eq_comp_const_apply, hcomp]
      exact hp.integrable one_le_two
  have hxx : (∫ x, x ^ 2 ∂P) = (∫ p, p.2 ∂Q) + (∫ p, p.1 ^ 2 ∂Q) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ sq_nonneg) (by fun_prop), hs,
      ← integral_eq_lintegral_of_nonneg_ae hn (by fun_prop), integral_add hi hm.integrable_sq]
  refine ⟨hp, hx, ?_⟩
  rw [variance_eq_sub hp, variance_eq_sub hm]
  change (∫ x, x ^ 2 ∂P) - (∫ x, x ∂P) ^ 2 =
    (∫ p, p.1 ^ 2 ∂Q) - (∫ p, p.1 ∂Q) ^ 2 + (∫ p, p.2 ∂Q)
  rw [hx, hxx]
  ring

/-- The joint posterior with variance law `G` and conditional mean law
Gaussian with center `c` and variance `k * q` at variance `q`. -/
noncomputable def baselineConditionalMeanPosterior (G : Measure ℝ) (c k : ℝ) :
    Measure (ℝ × ℝ) :=
  (G ⊗ₘ (studentTNormalVarianceKernel c).comap (fun q => k * q) (by fun_prop)).map Prod.swap

instance (G : Measure ℝ) [IsProbabilityMeasure G] (c k : ℝ) :
    IsProbabilityMeasure (baselineConditionalMeanPosterior G c k) := by
  unfold baselineConditionalMeanPosterior
  exact (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance

/-- A Gaussian conditional mean with variance `k * q` inflates the variance of the
predictive Gaussian component to `(1 + k) * q`. -/
theorem baseline_predictive_conditional_mean_mixture (G : Measure ℝ) [IsProbabilityMeasure G]
    {c k : ℝ} (hk : 0 ≤ k) (hq : ∀ᵐ q ∂G, 0 < q) :
    posteriorPredictive (baselineConditionalMeanPosterior G c k)
        normalReferenceNewObservationKernel =
      posteriorPredictive (G.map (fun q => (1 + k) * q)) (studentTNormalVarianceKernel c) := by
  let M := (studentTNormalVarianceKernel c).comap (fun q => k * q) (by fun_prop)
  let L := studentTNormalVarianceKernel c
  let K := normalReferenceNewObservationKernel
  let scale := fun q : ℝ => (1 + k) * q
  change ((G ⊗ₘ M).map Prod.swap).bind K = (G.map scale).bind L
  have hs : Measurable scale := by dsimp [scale]; fun_prop
  rw [Measure.bind_map measurable_swap.aemeasurable K.aemeasurable,
    Measure.bind_map hs.aemeasurable L.aemeasurable]
  ext s hms
  have hm : Measurable fun p : ℝ × ℝ => K p.swap s :=
    (K.measurable_coe hms).comp measurable_swap
  change ((G ⊗ₘ M).bind (K ∘ Prod.swap)) s = (G.bind (L ∘ scale)) s
  rw [Measure.bind_apply hms (K.measurable.comp measurable_swap).aemeasurable,
    Measure.bind_apply hms (L.measurable.comp hs).aemeasurable]
  simp only [Function.comp_apply]
  rw [Measure.lintegral_compProd hm]
  apply lintegral_congr_ae
  filter_upwards [hq] with q hq
  change (∫⁻ m, gaussianReal m q.toNNReal s ∂gaussianReal c (k * q).toNNReal) =
    gaussianReal c (scale q).toNNReal s
  let w := (k * q).toNNReal
  let t := q.toNNReal
  have hGaussian : (gaussianReal c w).bind (fun m => gaussianReal m t) =
      gaussianReal c (w + t) := by
    rw [← show gaussianReal c w ∗ gaussianReal 0 t = gaussianReal c (w + t) by
      rw [gaussianReal_conv_gaussianReal, add_zero]]
    ext s hs
    have hmeas : Measurable (fun m => gaussianReal m t) :=
      measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)
    have hi : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hs
    rw [Measure.bind_apply hs hmeas.aemeasurable, ← lintegral_indicator_one hs,
      Measure.lintegral_conv hi]
    refine lintegral_congr fun m => ?_
    have hadd : (gaussianReal 0 t).map (m + ·) = gaussianReal m t := by
      simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := t) m
    rw [← hadd, Measure.map_apply (by fun_prop) hs,
      ← lintegral_indicator_one (hs.preimage (by fun_prop))]
    rfl
  have he := congrArg (fun μ : Measure ℝ => μ s) hGaussian
  dsimp only [w, t] at he
  have hm' : Measurable (fun m => gaussianReal m q.toNNReal) :=
    measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)
  rw [Measure.bind_apply hms hm'.aemeasurable] at he
  rw [he, ← Real.toNNReal_add (mul_nonneg hk hq.le) hq.le]
  congr 2
  dsimp [scale]
  ring_nf

private theorem baseline_scaled_variance_second_moment {G : Measure ℝ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun q => q ^ 2) (G.map (fun q => a * q)) ↔
      Integrable (fun q => q ^ 2) G := by
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  change Integrable (fun q => (a * q) ^ 2) G ↔ _
  simp_rw [mul_pow]
  constructor
  · intro h
    convert h.const_mul (a ^ 2)⁻¹ using 1
    funext q
    field_simp [ha.ne']
  · intro h
    exact h.const_mul _

/-- The predictive mixture with a Gaussian conditional mean has a finite fourth moment
match precisely when the variance law has finite second moment and is not concentrated
at one point. -/
theorem baseline_predictive_moment_match_iff (G : Measure ℝ) [IsProbabilityMeasure G]
    {c k : ℝ} (hk : 0 ≤ k) (hq : ∀ᵐ q ∂G, 0 < q) :
    let P := posteriorPredictive (baselineConditionalMeanPosterior G c k)
      normalReferenceNewObservationKernel
    (Integrable (fun x => (x - c) ^ 4) P ∧
      ∃! p : ℝ × ℝ, 4 < p.1 ∧ 0 < p.2 ∧
        Var[id; studentTLocationScaleLaw p.1 c p.2] = Var[id; P] ∧
        lawKurtosis (studentTLocationScaleLaw p.1 c p.2) = lawKurtosis P) ↔
      Integrable (fun q => q ^ 2) G ∧ ¬ ∃ a : ℝ, ∀ᵐ q ∂G, q = a := by
  intro P
  let a := 1 + k
  let H := G.map (fun q => a * q)
  have ha : 0 < a := by dsimp [a]; linarith
  have hmeas : Measurable (fun q : ℝ => a * q) := by fun_prop
  have : IsProbabilityMeasure H := (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2
    inferInstance
  have hq' : ∀ᵐ q ∂H, 0 < q := by
    rw [show H = G.map (fun q => a * q) from rfl, ae_map_iff hmeas.aemeasurable
      (measurableSet_Ioi (a := (0 : ℝ)))]
    exact hq.mono fun _ h => mul_pos ha h
  have he : P = posteriorPredictive H (studentTNormalVarianceKernel c) :=
    baseline_predictive_conditional_mean_mixture G hk hq
  have h4 := lintegral_fourth_normal_variance_mixture H c (hq'.mono fun _ h => h.le)
  rw [← he] at h4
  have hFin : Integrable (fun x => (x - c) ^ 4) P ↔ Integrable (fun q => q ^ 2) H := by
    rw [← lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun _ => by positivity), h4,
      ← lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ sq_nonneg)]
    simp [ENNReal.mul_eq_top]
  have hconst : (∃ b : ℝ, ∀ᵐ q ∂H, q = b) ↔ (∃ b : ℝ, ∀ᵐ q ∂G, q = b) := by
    constructor
    · rintro ⟨b, hb⟩
      have hpre := (ae_map_iff hmeas.aemeasurable (measurableSet_singleton b)).1 hb
      refine ⟨b / a, hpre.mono fun q h => ?_⟩
      exact (eq_div_iff ha.ne').2 (by simpa [mul_comm] using h)
    · rintro ⟨b, hb⟩
      exact ⟨a * b, (ae_map_iff hmeas.aemeasurable (measurableSet_singleton (a * b))).2
        (hb.mono fun q h => congrArg (a * ·) h)⟩
  have hfit (hI : Integrable (fun q => q ^ 2) H) :
      (∃! p : ℝ × ℝ, 4 < p.1 ∧ 0 < p.2 ∧
        Var[id; studentTLocationScaleLaw p.1 c p.2] = Var[id; P] ∧
        lawKurtosis (studentTLocationScaleLaw p.1 c p.2) = lawKurtosis P) ↔
          ¬ ∃ b : ℝ, ∀ᵐ q ∂G, q = b := by
    obtain ⟨_, _, hV, hVpos, _, _⟩ := normal_variance_mixture_moments H c hq' hI
    obtain ⟨_, hK, hEq⟩ := normal_variance_mixture_kurtosis H c hq' hI
    rw [he, existsUnique_student_t_moment_match_iff c (hV ▸ hVpos), ← hconst, ← hEq]
    exact ⟨fun h => (ne_of_gt h), fun h => lt_of_le_of_ne hK (fun e => h e.symm)⟩
  rw [← baseline_scaled_variance_second_moment ha, hFin]
  exact and_congr_right hfit

/-- With at least six exactly observed baselines and positive scatter, the moment matched
Student t law is the exact predictive law. -/
theorem baseline_reference_moment_matched_student_t {n : ℕ} (hn : 6 ≤ n) {y : Fin n → ℝ}
    (hQ : 0 < regSxx y) :
    let P := (baselineBridgeStudentTProbability (by omega : 2 ≤ n) y hQ : Measure ℝ)
    let v := Var[id; P]
    let κ := lawKurtosis P
    0 < v ∧ 3 < κ ∧
      P = studentTLocationScaleLaw (studentTMomentMatchDF κ) (regMean y)
        (studentTMomentMatchScale v κ) := by
  intro P v κ
  let ν := (n : ℝ) - 1
  let σ := √(regSxx y / ν) * √(1 + 1 / (n : ℝ))
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hν : 4 < ν := by dsimp [ν]; linarith
  have hν₀ : 0 < ν := by linarith
  have hσ : 0 < σ := by unfold σ; positivity
  have h := baseline_bridge_student_t (by omega : 2 ≤ n) hQ
  change P = studentTLocationScaleLaw ν (regMean y) σ at h
  have hV : Var[id; studentTLocationScaleLaw ν (regMean y) σ] = v := by
    dsimp only [v]
    rw [h]
  have hK : lawKurtosis (studentTLocationScaleLaw ν (regMean y) σ) = κ := by
    dsimp only [κ]
    rw [h]
  have hv : 0 < v := by
    have : 0 < ν - 2 := by linarith
    rw [← hV, variance_studentTLocationScaleLaw (by linarith) hσ]
    positivity
  obtain ⟨hκ, hd, hs⟩ := (student_t_moment_match_iff (regMean y) hv).1 ⟨hν, hσ, hV, hK⟩
  exact ⟨hv, hκ, by rw [← hd, ← hs, h]⟩

end CausalInference.NetworkMetaRegression
