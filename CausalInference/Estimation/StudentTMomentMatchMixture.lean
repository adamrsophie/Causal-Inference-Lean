/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.StudentTMomentMatchFourth

/-!
# Moments of normal variance mixtures

## Main results

* `normal_variance_mixture_moments`: the mean, variance and fourth central moment.
* `normal_variance_mixture_kurtosis`: the kurtosis is at least three, with equality
  precisely for an almost surely constant mixing variance.

## References

* A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin (2013),
  *Bayesian Data Analysis*, third edition, CRC Press, Section 3.2, for normal variance mixtures.
-/

@[expose] public section

namespace CausalInference.Estimation

open MeasureTheory ProbabilityTheory MetaAnalysis
open scoped ENNReal NNReal ProbabilityTheory

/-- The nonnegative integral of the squared distance from the mean of a Gaussian law. -/
theorem lintegral_sq_sub_gaussianReal (m : ℝ) (q : ℝ≥0) :
    (∫⁻ x, ENNReal.ofReal ((x - m) ^ 2) ∂gaussianReal m q) = ENNReal.ofReal (q : ℝ) := by
  have hi : Integrable (fun x => (x - m) ^ 2) (gaussianReal m q) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).1
      ((memLp_id_gaussianReal 2).sub (memLp_const m))
  have hv := variance_id_gaussianReal (μ := m) (v := q)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  simp only [id_eq, integral_id_gaussianReal] at hv
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg (x - m)), hv]

private theorem normal_variance_mix_lintegral_sq (G : Measure ℝ) (m : ℝ)
    (hq : ∀ᵐ q ∂G, 0 < q) :
    (∫⁻ x, ENNReal.ofReal ((x - m) ^ 2)
        ∂posteriorPredictive G (studentTNormalVarianceKernel m)) =
      ∫⁻ q, ENNReal.ofReal q ∂G := by
  rw [posteriorPredictive, Measure.lintegral_bind (Kernel.aemeasurable _) (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [hq] with q hq
  change (∫⁻ x, ENNReal.ofReal ((x - m) ^ 2) ∂gaussianReal m q.toNNReal) = _
  rw [lintegral_sq_sub_gaussianReal, Real.coe_toNNReal _ hq.le]

/-- A normal variance mixture has its common location as mean, its mixing mean as positive
variance, and three times its mixing second moment as fourth central moment. -/
theorem normal_variance_mixture_moments (G : Measure ℝ) [IsProbabilityMeasure G] (m : ℝ)
    (hq : ∀ᵐ q ∂G, 0 < q) (hG : Integrable (fun q => q ^ 2) G) :
    let P := posteriorPredictive G (studentTNormalVarianceKernel m)
    MemLp id 2 P ∧ (∫ x, x ∂P) = m ∧ Var[id; P] = (∫ q, q ∂G) ∧
      0 < (∫ q, q ∂G) ∧ Integrable (fun x => (x - m) ^ 4) P ∧
      (∫ x, (x - ∫ y, y ∂P) ^ 4 ∂P) = 3 * (∫ q, q ^ 2 ∂G) := by
  intro P
  have : IsProbabilityMeasure P := by change IsProbabilityMeasure (G.bind _); infer_instance
  have hq₀ := hq.mono fun _ h => h.le
  have hi := ((memLp_two_iff_integrable_sq (by fun_prop)).2 hG).integrable one_le_two
  have h₂ := normal_variance_mix_lintegral_sq G m hq
  have hi₂ : Integrable (fun x => (x - m) ^ 2) P :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => sq_nonneg _)).1
      (h₂.trans_ne ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hq₀).2 hi))
  have hp : MemLp id 2 P := by
    convert ((memLp_two_iff_integrable_sq (by fun_prop)).2 hi₂).add (memLp_const m) using 1
    funext x
    exact (sub_add_cancel x m).symm
  have hm : (∫ x, x ∂P) = m := by
    change (∫ x, x ∂(studentTNormalVarianceKernel m ∘ₘ G)) = _
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
    · change (∫ q, ∫ x, x ∂gaussianReal m q.toNNReal ∂G) = _
      simp [measureReal_def]
    · rw [← Measure.comp_eq_comp_const_apply]
      exact hp.integrable one_le_two
  have hv : Var[id; P] = ∫ q, q ∂G := by
    rw [variance_eq_integral measurable_id.aemeasurable, show (∫ x, id x ∂P) = m from hm,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) (by fun_prop)]
    change (∫⁻ x, ENNReal.ofReal ((x - m) ^ 2) ∂P).toReal = _
    rw [h₂, integral_eq_lintegral_of_nonneg_ae hq₀ (by fun_prop)]
  have hpos : 0 < ∫ q, q ∂G := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hq₀) ?_
    intro hz
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hq₀ hi).1 hz.symm
    have hfalse : ∀ᵐ q ∂G, False := by
      filter_upwards [hq, hzero] with q hq hzero
      exact hq.ne' hzero
    have hzeroG : G = 0 := by simpa using hfalse
    have hG1 : G Set.univ = 1 := measure_univ
    simp [hzeroG] at hG1
  have h₄ := lintegral_fourth_normal_variance_mixture G m hq₀
  rw [← ofReal_integral_eq_lintegral_ofReal hG (ae_of_all _ sq_nonneg)] at h₄
  have hn : 0 ≤ ∫ q, q ^ 2 ∂G := integral_nonneg fun _ => sq_nonneg _
  have hi₄ : Integrable (fun x => (x - m) ^ 4) P :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => by positivity)).1
      (by rw [h₄]; finiteness)
  refine ⟨hp, hm, hv, hpos, hi₄, ?_⟩
  rw [hm, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => by positivity)
    (by fun_prop)]
  change (∫⁻ x, ENNReal.ofReal ((x - m) ^ 4) ∂P).toReal = _
  rw [h₄, ENNReal.toReal_mul, ENNReal.toReal_ofReal hn]
  norm_num

/-- Kurtosis is three times the ratio of the mixing second moment to the square of its mean.
It is equal to three exactly when the mixing variance is constant almost surely. -/
theorem normal_variance_mixture_kurtosis (G : Measure ℝ) [IsProbabilityMeasure G] (m : ℝ)
    (hq : ∀ᵐ q ∂G, 0 < q) (hG : Integrable (fun q => q ^ 2) G) :
    let K := lawKurtosis (posteriorPredictive G (studentTNormalVarianceKernel m))
    K = 3 * (∫ q, q ^ 2 ∂G) / (∫ q, q ∂G) ^ 2 ∧ 3 ≤ K ∧
      (K = 3 ↔ ∃ c : ℝ, ∀ᵐ q ∂G, q = c) := by
  intro K
  obtain ⟨_, _, hv, hz, _, h₄⟩ := normal_variance_mixture_moments G m hq hG
  have hK : K = 3 * (∫ q, q ^ 2 ∂G) / (∫ q, q ∂G) ^ 2 := by
    change lawKurtosis _ = _
    rw [lawKurtosis, hv, h₄]
  have hp : MemLp id 2 G := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 hG
  have hx := variance_eq_sub hp
  change Var[id; G] = (∫ q, q ^ 2 ∂G) - (∫ q, q ∂G) ^ 2 at hx
  have hvG := variance_nonneg id G
  have hz₂ : 0 < (∫ q, q ∂G) ^ 2 := by positivity
  refine ⟨hK, ?_, ?_⟩
  · rw [hK, le_div_iff₀ hz₂]
    linarith
  · rw [hK, div_eq_iff hz₂.ne']
    constructor
    · intro he
      have h0 : Var[id; G] = 0 := by linarith
      exact ⟨_, ae_eq_integral_of_variance_eq_zero hp h0⟩
    · rintro ⟨c, hc⟩
      have h₁ : (∫ q, q ∂G) = c := by
        rw [integral_congr_ae hc]
        simp [measureReal_def]
      have h₂ : (∫ q, q ^ 2 ∂G) = c ^ 2 := by
        rw [integral_congr_ae (hc.mono fun _ h => congrArg (fun q : ℝ => q ^ 2) h)]
        simp [measureReal_def]
      rw [h₁, h₂]

end CausalInference.Estimation
