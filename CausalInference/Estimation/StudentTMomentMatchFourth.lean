/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.StudentTPredictiveMoments

/-!
# Fourth moments of the Student t law

## Main definitions

* `lawKurtosis`: the fourth central moment divided by the squared variance.

## Main results

* `fourth_central_moment_studentTLocationScaleLaw`: the finite fourth central moment.
* `lintegral_fourth_studentTLocationScaleLaw_eq_top`: the infinite fourth moment.
* `kurtosis_studentTLocationScaleLaw`: the kurtosis above four degrees of freedom.

## References

* A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin (2013),
  *Bayesian Data Analysis*, third edition, CRC Press, Section 3.2.
-/

@[expose] public section

namespace CausalInference.Estimation

open MeasureTheory ProbabilityTheory MetaAnalysis Set
open scoped ENNReal NNReal ProbabilityTheory

/-- The fourth central moment divided by the squared variance. -/
noncomputable def lawKurtosis (P : Measure ℝ) : ℝ :=
  (∫ x, (x - ∫ y, y ∂P) ^ 4 ∂P) / Var[id; P] ^ 2

private theorem gaussian_centered_fourth (m : ℝ) (v : ℝ≥0) :
    (∫ x, (x - m) ^ 4 ∂gaussianReal m v) = 3 * (v : ℝ) ^ 2 := by
  have hm : (gaussianReal m v).map (fun x => x - m) = gaussianReal 0 v := by
    simp [gaussianReal_map_sub_const]
  have hc : (∫ x, (x - m) ^ 4 ∂gaussianReal m v) = ∫ x, x ^ 4 ∂gaussianReal 0 v := by
    rw [← hm, integral_map (by fun_prop) (by fun_prop)]
  rw [hc]
  change (∫ x, (((fun x : ℝ => x) ^ (4 : ℕ)) x) ∂gaussianReal 0 v) = _
  rw [← iteratedDeriv_mgf_zero (by simp) 4, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add]
  let a : ℝ := v
  let E := fun t : ℝ => Real.exp (a * t ^ 2 / 2)
  have hE (t : ℝ) : HasDerivAt E (a * t * E t) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul a |>.div_const 2).exp using 1
    · funext x
      simp [E, div_eq_mul_inv]
    · simp only [E, id_eq, Pi.pow_apply, div_eq_mul_inv]
      ring
  have hD (P P' : ℝ → ℝ) (hP : ∀ t, HasDerivAt P (P' t) t) :
      deriv (fun t => P t * E t) = fun t => (P' t + P t * a * t) * E t := by
    funext t
    change deriv (P * E) t = _
    rw [((hP t).mul (hE t)).deriv]
    ring
  have h₁ : deriv E = fun t => a * t * E t := funext fun t => (hE t).deriv
  have h₂ : deriv (fun t => a * t * E t) = fun t => (a + a ^ 2 * t ^ 2) * E t := by
    rw [hD (fun t => a * t) (fun _ => a) (fun t => by
      simpa using (hasDerivAt_id t).const_mul a)]
    funext t
    ring
  have h₃ : deriv (fun t => (a + a ^ 2 * t ^ 2) * E t) =
      fun t => (3 * a ^ 2 * t + a ^ 3 * t ^ 3) * E t := by
    rw [hD _ (fun t => 2 * a ^ 2 * t) (fun t => by
      convert (((hasDerivAt_id t).pow 2).const_mul (a ^ 2)).const_add a using 1
      · rfl
      · norm_num [id_eq]
        ring)]
    funext t
    ring
  have h₄ : deriv (fun t => (3 * a ^ 2 * t + a ^ 3 * t ^ 3) * E t) 0 = 3 * a ^ 2 := by
    rw [hD _ (fun t => 3 * a ^ 2 + 3 * a ^ 3 * t ^ 2) (fun t => by
      convert ((hasDerivAt_id t).const_mul (3 * a ^ 2)).add
        (((hasDerivAt_id t).pow 3).const_mul (a ^ 3)) using 1
      · rfl
      · norm_num [id_eq]
        ring)]
    simp [E]
  change iteratedDeriv 4 E 0 = _
  simpa only [iteratedDeriv_succ', iteratedDeriv_zero, h₁, h₂, h₃] using h₄

/-- The fourth moment about the Gaussian mean as a nonnegative integral. -/
theorem lintegral_gaussian_centered_fourth (m : ℝ) (v : ℝ≥0) :
    (∫⁻ x, ENNReal.ofReal ((x - m) ^ 4) ∂gaussianReal m v) =
      ENNReal.ofReal (3 * (v : ℝ) ^ 2) := by
  have hi : Integrable (fun x => (x - m) ^ 4) (gaussianReal m v) := by
    have hm : (gaussianReal m v).map (fun x => x - m) = gaussianReal 0 v := by
      simp [gaussianReal_map_sub_const]
    change Integrable ((fun x : ℝ => x ^ 4) ∘ (fun x : ℝ => x - m)) _
    rw [← integrable_map_measure (by fun_prop) (by fun_prop)]
    rw [hm]
    exact integrable_pow_of_mem_interior_integrableExpSet (by simp) 4
  rw [← gaussian_centered_fourth m v, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => by positivity)]

/-- The mixing variable of an inverse gamma variance law is positive almost surely. -/
theorem ae_pos_inverseGammaVarianceLaw (a b : ℝ) :
    ∀ᵐ q ∂inverseGammaVarianceLaw a b, 0 < q := by
  rw [inverse_gamma_variance_withDensity, ae_withDensity_iff (by fun_prop)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq _
  exact hq

/-- The fourth moment about the common center is three times the mixing second moment. -/
theorem lintegral_fourth_normal_variance_mixture (G : Measure ℝ) (m : ℝ)
    (hq : ∀ᵐ q ∂G, 0 ≤ q) :
    (∫⁻ x, ENNReal.ofReal ((x - m) ^ 4)
        ∂posteriorPredictive G (studentTNormalVarianceKernel m)) =
      (3 : ℝ≥0∞) * ∫⁻ q, ENNReal.ofReal (q ^ 2) ∂G := by
  rw [posteriorPredictive, Measure.lintegral_bind (Kernel.aemeasurable _) (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [hq] with q hq
  change (∫⁻ x, ENNReal.ofReal ((x - m) ^ 4) ∂gaussianReal m q.toNNReal) = _
  rw [lintegral_gaussian_centered_fourth, Real.coe_toNNReal _ hq,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private theorem inverse_gamma_sq_finite {a b : ℝ} (ha : 2 < a) (hb : 0 < b) :
    (∫⁻ q, ENNReal.ofReal (q ^ 2) ∂inverseGammaVarianceLaw a b) =
      ENNReal.ofReal (b ^ 2 / ((a - 1) * (a - 2))) := by
  have h := lintegral_rpow_inverseGammaVarianceLaw (by linarith : 0 < a) hb ha
  simp only [Real.rpow_two] at h
  rw [h]
  have hG (u : ℝ) (hu : 1 < u) : Real.Gamma u = (u - 1) * Real.Gamma (u - 1) := by
    conv_lhs => rw [show u = (u - 1) + 1 by ring]
    exact Real.Gamma_add_one (by linarith)
  rw [hG a (by linarith), hG (a - 1) (by linarith)]
  congr 1
  have hpos : 0 < Real.Gamma (a - 1 - 1) := Real.Gamma_pos_of_pos (by linarith)
  field_simp [show a - 1 ≠ 0 by linarith, show a - 2 ≠ 0 by linarith,
    show a - 1 - 1 ≠ 0 by linarith]
  ring_nf

private theorem inverse_gamma_sq_infinite {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha' : a ≤ 2) : (∫⁻ q, ENNReal.ofReal (q ^ 2) ∂inverseGammaVarianceLaw a b) = ∞ := by
  let t := 1 - a
  have hnt : -1 ≤ t := by dsimp [t]; linarith
  have hdiv : (∫⁻ q in Ioi (1 : ℝ), ENNReal.ofReal (q ^ t)) = ∞ := by
    by_contra h
    have hn : ∀ᵐ q ∂volume.restrict (Ioi (1 : ℝ)), 0 ≤ q ^ t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      exact Real.rpow_nonneg (zero_le_one.trans (mem_Ioi.mp hq).le) _
    exact (not_lt_of_ge hnt) ((integrableOn_Ioi_rpow_iff zero_lt_one).mp
      ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hn).mp h))
  let C := b ^ a / Real.Gamma a * Real.exp (-b)
  have hC : 0 < C := by unfold C; positivity
  rw [inverse_gamma_variance_withDensity, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (by fun_prop)]
  apply top_unique
  calc
    ∞ = ENNReal.ofReal C * ∫⁻ q in Ioi (1 : ℝ), ENNReal.ofReal (q ^ t) := by
      rw [hdiv, ENNReal.mul_top]
      exact (ENNReal.ofReal_pos.mpr hC).ne'
    _ ≤ ∫⁻ q in Ioi (1 : ℝ),
          (fun q => ENNReal.ofReal (b ^ a / Real.Gamma a * (q ^ (-a - 1) * Real.exp (-b / q)))) q *
            ENNReal.ofReal (q ^ 2) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      have hq' : 1 < q := hq
      have hq0 : 0 < q := zero_lt_one.trans hq'
      rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hpow : q ^ (-a - 1) * q ^ (2 : ℕ) = q ^ t := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hq0]
        congr 1
        dsimp [t]
        ring
      rw [show b ^ a / Real.Gamma a * (q ^ (-a - 1) * Real.exp (-b / q)) * q ^ (2 : ℕ) =
        b ^ a / Real.Gamma a * (q ^ (-a - 1) * q ^ (2 : ℕ)) * Real.exp (-b / q) by ring, hpow]
      dsimp [C]
      rw [mul_right_comm]
      gcongr
      rw [le_div_iff₀ hq0]
      nlinarith
    _ ≤ _ := lintegral_mono_set (Ioi_subset_Ioi zero_le_one)

private theorem student_t_centered_fourth {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (m : ℝ) :
    (∫⁻ x, ENNReal.ofReal ((x - m) ^ 4) ∂studentTLocationScaleLaw ν m σ) =
      (3 : ℝ≥0∞) * ∫⁻ q, ENNReal.ofReal (q ^ 2)
        ∂inverseGammaVarianceLaw (ν / 2) (ν * σ ^ 2 / 2) := by
  rw [← student_t_location_scale_mixture hν hσ m]
  exact lintegral_fourth_normal_variance_mixture _ m
    ((ae_pos_inverseGammaVarianceLaw _ _).mono fun _ h => h.le)

private theorem memLp_four_iff_integrable_fourth {P : Measure ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) : MemLp f 4 P ↔ Integrable (fun x => (f x) ^ 4) P := by
  have h := integrable_norm_rpow_iff (μ := P) (p := (4 : ℝ≥0∞)) hf.aestronglyMeasurable
    (by norm_num) (by simp)
  have he : (fun x => ‖f x‖ ^ (4 : ℝ≥0∞).toReal) = fun x => f x ^ 4 := by
    funext x
    rw [show (4 : ℝ≥0∞).toReal = (4 : ℝ) by norm_num, Real.rpow_ofNat,
      Real.norm_eq_abs, pow_abs, abs_of_nonneg ((show Even (4 : ℕ) by decide).pow_nonneg (f x))]
  rw [he] at h
  exact h.symm

/-- Above four degrees of freedom the fourth central moment is finite and has the stated
closed form. -/
theorem fourth_central_moment_studentTLocationScaleLaw {ν σ : ℝ} (hν : 4 < ν) (hσ : 0 < σ)
    (m : ℝ) :
    let P := studentTLocationScaleLaw ν m σ
    (∫ x, x ∂P) = m ∧ Integrable (fun x => (x - m) ^ 4) P ∧
      (∫ x, (x - ∫ y, y ∂P) ^ 4 ∂P) = 3 * σ ^ 4 * ν ^ 2 / ((ν - 2) * (ν - 4)) := by
  intro P
  have hν0 : 0 < ν := by linarith
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_studentTLocationScaleLaw hν0 hσ m
  have h := student_t_centered_fourth hν0 hσ m
  rw [inverse_gamma_sq_finite (by linarith) (by positivity)] at h
  have hn : 0 ≤ (ν * σ ^ 2 / 2) ^ 2 / ((ν / 2 - 1) * (ν / 2 - 2)) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
  have hc : Integrable (fun x => (x - m) ^ 4) P :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun x => by positivity)).1 (by rw [h]; finiteness)
  have hp := (memLp_four_iff_integrable_fourth (by fun_prop)).2 hc
  have hi : Integrable (fun x => x) P := by
    convert ((hp.add (memLp_const m)).integrable (by norm_num)) using 1
    funext x
    exact (sub_add_cancel x m).symm
  have hm : (∫ x, x ∂P) = m := by
    have hG := isProbabilityMeasure_gammaMeasure (a := ν / 2) (r := ν * σ ^ 2 / 2)
      (by positivity) (by positivity)
    have : IsProbabilityMeasure (inverseGammaVarianceLaw (ν / 2) (ν * σ ^ 2 / 2)) :=
      (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).2 hG
    have hmix : studentTNormalVarianceKernel m ∘ₘ
        inverseGammaVarianceLaw (ν / 2) (ν * σ ^ 2 / 2) = P :=
      student_t_location_scale_mixture hν0 hσ m
    rw [← hmix, Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
    · change (∫ q, ∫ x, x ∂gaussianReal m q.toNNReal
          ∂inverseGammaVarianceLaw (ν / 2) (ν * σ ^ 2 / 2)) = _
      simp [measureReal_def]
    · rwa [← Measure.comp_eq_comp_const_apply, hmix]
  refine ⟨hm, hc, ?_⟩
  rw [hm, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => by positivity)
    (by fun_prop)]
  change (∫⁻ x, ENNReal.ofReal ((x - m) ^ 4) ∂studentTLocationScaleLaw ν m σ).toReal = _
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal hn]
  norm_num
  rw [show ν / 2 - 1 = (ν - 2) / 2 by ring, show ν / 2 - 2 = (ν - 4) / 2 by ring]
  field_simp [show ν - 2 ≠ 0 by linarith, show ν - 4 ≠ 0 by linarith]

/-- At most four positive degrees of freedom give an infinite fourth moment about any center. -/
theorem lintegral_fourth_studentTLocationScaleLaw_eq_top {ν σ : ℝ} (hν : 0 < ν)
    (hν' : ν ≤ 4) (hσ : 0 < σ) (m c : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((x - c) ^ 4) ∂studentTLocationScaleLaw ν m σ = ∞ := by
  let P := studentTLocationScaleLaw ν m σ
  have : IsProbabilityMeasure P := isProbabilityMeasure_studentTLocationScaleLaw hν hσ m
  have hc := student_t_centered_fourth hν hσ m
  rw [inverse_gamma_sq_infinite (by positivity) (by positivity) (by linarith),
    ENNReal.mul_top (by norm_num)] at hc
  by_contra hfin
  have hi : Integrable (fun x => (x - c) ^ 4) P :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun x => by positivity)).1 hfin
  have hp := (memLp_four_iff_integrable_fourth (by fun_prop)).2 hi
  have hp' : MemLp (fun x => x - m) 4 P := by
    convert hp.add (memLp_const (c - m)) using 1
    funext x
    dsimp
    ring
  have hi' := (memLp_four_iff_integrable_fourth (by fun_prop)).1 hp'
  exact ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (ae_of_all _ fun x => by positivity)).2 hi') hc

/-- The Student t kurtosis above four degrees of freedom is three plus its excess kurtosis. -/
theorem kurtosis_studentTLocationScaleLaw {ν σ : ℝ} (hν : 4 < ν) (hσ : 0 < σ) (m : ℝ) :
    lawKurtosis (studentTLocationScaleLaw ν m σ) = 3 + 6 / (ν - 4) := by
  rw [lawKurtosis, (fourth_central_moment_studentTLocationScaleLaw hν hσ m).2.2,
    variance_studentTLocationScaleLaw (by linarith) hσ]
  have hν0 : 0 < ν := by linarith
  field_simp [hσ.ne', hν0.ne', show ν - 2 ≠ 0 by linarith, show ν - 4 ≠ 0 by linarith]
  ring

end CausalInference.Estimation
