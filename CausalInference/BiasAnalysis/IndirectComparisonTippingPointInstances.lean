/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.IndirectComparisonTippingPoint
public import CausalInference.BiasAnalysis.DistributionsExamples

/-!
# Numerical instances for tipping points of an indirect comparison

Instances on concrete models, with every hypothesis discharged, of the results of
`IndirectComparisonTippingPoint`.

* A simulated omitted covariate on the uniform probability space `((0, 1), volume)`: `T` the
  identity (a uniform draw), the location family `Q m t = m + t`, no measured predictor, outcome
  coefficient `β_U = 1`, the log link with inverse `exp`, and comparator mean `e - 1`. The
  predicted mean is `∫₀¹ exp(m + t) dt = eᵐ (e - 1)` (`integral_exp_add_uniform`), so the
  simulated effect is exactly `m` (`simulatedEffect_exp_eq`).
  `strictMonoOn_integral_coupling_instance`, `strictMonoOn_simulatedEffect_instance`,
  `continuousOn_simulatedEffect_instance` and `existsUnique_tipping_simulatedEffect_instance`
  discharge every hypothesis on `[0, 1]`; the tipping point for `c = 1/2` is `m = 1/2`.
* Linear arm models on two covariates with point mass covariate laws:
  `integral_linkContrast_linear_instance`, `anchored_bias_linear_instance` and
  `linkConditional_eq_sub_omitted_instance`: the anchored comparison is `9`, the target effect
  `3`, and the bias `6 = D κ` with imbalance `D = 2` of the omitted covariate and interaction
  coefficient `κ = 3`.
-/

@[expose] public section

namespace CausalInference

namespace BiasAnalysis

namespace IndirectComparisonBias

open MeasureTheory ProbabilityTheory Set Filter Topology EffectMeasure IndirectComparison
  PopulationAdjustment

/-! ### A simulated omitted covariate with the log link -/

/-- The uniform law on `(0, 1)`. -/
noncomputable abbrev unitUniform : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

/-- `∫₀¹ exp(m + t) dt = eᵐ (e - 1)`. -/
theorem integral_exp_add_uniform (m : ℝ) :
    ∫ t, Real.exp (m + t) ∂unitUniform = Real.exp m * (Real.exp 1 - 1) := by
  rw [unitUniform, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_left (fun x => Real.exp x) m, integral_exp, add_zero,
    Real.exp_add]
  ring

/-- `e - 1 > 0`. -/
lemma exp_one_sub_one_pos : 0 < Real.exp 1 - 1 := by
  have := Real.add_one_lt_exp (x := 1) one_ne_zero
  linarith

/-- The predicted responses `exp(m + t)` are integrable under the uniform law. -/
lemma integrable_exp_add_uniform (m : ℝ) :
    Integrable (fun t => Real.exp (m + t)) unitUniform :=
  ((by fun_prop : Continuous fun t => Real.exp (m + t)).integrableOn_Icc).mono_set
    Ioo_subset_Icc_self

/-- **The simulated effect with the log link equals the parameter.** With `T` uniform on
`(0, 1)`, `Q m t = m + t`, `η = 0`, `β_U = 1`, inverse link `exp`, link `log` and comparator mean
`e - 1`, the simulated effect is `log(eᵐ (e - 1)) - log(e - 1) = m`. -/
theorem simulatedEffect_exp_eq (m : ℝ) :
    simulatedEffect unitUniform Real.log Real.exp (fun _ => 0) 1 (fun m t => m + t) id
      (Real.exp 1 - 1) m = m := by
  rw [simulatedEffect_eq]
  simp only [zero_add, one_mul, id]
  rw [integral_exp_add_uniform, Real.log_mul (Real.exp_pos m).ne' exp_one_sub_one_pos.ne',
    Real.log_exp]
  ring

/-- The set `{t | m + t < m' + t}` is everything for `m < m'`, so it has probability one. -/
lemma uniform_coupling_strict {m m' : ℝ} (h : m < m') :
    unitUniform {t | m + id t < m' + id t} ≠ 0 := by
  rw [show {t : ℝ | m + id t < m' + id t} = univ from eq_univ_of_forall fun t => by
    simp only [id, mem_ofPred_eq]; linarith, measure_univ]
  exact one_ne_zero

/-- The location family `Q m t = m + t` is nondecreasing in `m`. -/
lemma monotone_add_right' : ∀ t ∈ Ioo (0 : ℝ) 1, Monotone fun m : ℝ => m + t :=
  fun t _ _ _ h => by simp only; linarith

/-- A uniform draw lies in `(0, 1)` almost surely. -/
lemma ae_mem_Ioo_uniform : ∀ᵐ t ∂unitUniform, id t ∈ Ioo (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

/-- The envelope `e²` of the predicted responses for `m ∈ [0, 1]`. -/
lemma norm_exp_le_envelope {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ t ∂unitUniform,
      ‖Real.exp ((fun _ => (0 : ℝ)) t + 1 * (fun m t => m + t) m (id t))‖ ≤ Real.exp 2 := by
  filter_upwards [ae_mem_Ioo_uniform] with t ht
  simp only [id, zero_add, one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at ht ⊢
  exact Real.exp_le_exp.2 (by linarith [hm.2, ht.2])

/-- **Instance of `strictMonoOn_integral_coupling`.** Under the uniform coupling with
`Q m t = m + t` and `φ(t, u) = exp u`, the mean `m ↦ ∫ exp(m + t) dt = eᵐ (e - 1)` is strictly
increasing on `[0, 1]`. -/
theorem strictMonoOn_integral_coupling_instance :
    StrictMonoOn (fun m => ∫ t, (fun _ u => Real.exp u) t ((fun m t => m + t) m (id t))
      ∂unitUniform) (Icc 0 1) :=
  strictMonoOn_integral_coupling (Q := fun m t => m + t)
    (fun _ _ _ _ => ae_of_all _ fun _ h => Real.exp_strictMono h)
    (fun m _ => integrable_exp_add_uniform m) ae_mem_Ioo_uniform monotone_add_right'
    (fun _ _ _ _ h => uniform_coupling_strict h)

/-- **Instance of `strictMonoOn_simulatedEffect`.** The simulated effect of the log link model
is strictly increasing on `[0, 1]` (the outcome coefficient is positive). -/
theorem strictMonoOn_simulatedEffect_instance :
    StrictMonoOn (simulatedEffect unitUniform Real.log Real.exp (fun _ => 0) 1
      (fun m t => m + t) id (Real.exp 1 - 1)) (Icc 0 1) :=
  (strictMonoOn_simulatedEffect (D := univ) (I := Ioi 0) (G := fun _ => Real.exp 2)
    ae_mem_Ioo_uniform monotone_add_right' (fun _ _ _ _ h => uniform_coupling_strict h)
    (Or.inl ⟨Real.exp_strictMono.strictMonoOn _, Real.strictMonoOn_log⟩)
    (fun _ _ => ae_of_all _ fun _ => mem_univ _)
    (fun _ _ => (by fun_prop : Measurable fun t : ℝ =>
      Real.exp ((fun _ => (0 : ℝ)) t + 1 * (fun m t => m + t) _ (id t))).aestronglyMeasurable)
    (integrable_const _) (fun _ hm => norm_exp_le_envelope hm)
    (fun m _ => by
      simp only [id, zero_add, one_mul]
      rw [integral_exp_add_uniform]
      exact mul_pos (Real.exp_pos m) exp_one_sub_one_pos)).1 one_pos

/-- **Instance of `continuousOn_simulatedEffect`.** The simulated effect of the log link model is
continuous on `[0, 1]`. -/
theorem continuousOn_simulatedEffect_instance :
    ContinuousOn (simulatedEffect unitUniform Real.log Real.exp (fun _ => 0) 1
      (fun m t => m + t) id (Real.exp 1 - 1)) (Icc 0 1) :=
  continuousOn_simulatedEffect (D := univ) (I := Ioi 0) (G := fun _ => Real.exp 2)
    Real.continuous_exp.continuousOn
    (Real.continuousOn_log.mono fun _ hx => ne_of_gt hx)
    (fun _ _ => ae_of_all _ fun _ => mem_univ _)
    (fun _ _ x hx => ae_of_all _ fun t =>
      (tendsto_nhdsWithin_iff.1 hx).1.add_const (id t))
    (fun _ _ => (by fun_prop : Measurable fun t : ℝ =>
      Real.exp ((fun _ => (0 : ℝ)) t + 1 * (fun m t => m + t) _ (id t))).aestronglyMeasurable)
    (integrable_const _) (fun _ hm => norm_exp_le_envelope hm)
    (fun m _ => by
      simp only [id, zero_add, one_mul]
      rw [integral_exp_add_uniform]
      exact mul_pos (Real.exp_pos m) exp_one_sub_one_pos)

/-- **Instance of `existsUnique_tipping_simulatedEffect`.** For the log link model on `[0, 1]`
and the threshold `c = 1/2`, there is exactly one parameter `m ∈ [0, 1]` at which the simulated
effect equals `1/2`, and it is `m = 1/2`. -/
theorem existsUnique_tipping_simulatedEffect_instance :
    (∃! m, m ∈ Icc (0 : ℝ) 1 ∧ simulatedEffect unitUniform Real.log Real.exp (fun _ => 0) 1
      (fun m t => m + t) id (Real.exp 1 - 1) m = 1 / 2) ∧
    ∀ m, m ∈ Icc (0 : ℝ) 1 → simulatedEffect unitUniform Real.log Real.exp (fun _ => 0) 1
      (fun m t => m + t) id (Real.exp 1 - 1) m = 1 / 2 → m = 1 / 2 := by
  have h := existsUnique_tipping_simulatedEffect (P := unitUniform) (μ₀ := Real.exp 1 - 1)
    (c := 1 / 2) (D := univ) (I := Ioi 0) (G := fun _ => Real.exp 2) zero_le_one one_ne_zero
    ae_mem_Ioo_uniform monotone_add_right' (fun _ _ _ _ h => uniform_coupling_strict h)
    (Or.inl ⟨Real.exp_strictMono.strictMonoOn _, Real.strictMonoOn_log⟩)
    Real.continuous_exp.continuousOn (Real.continuousOn_log.mono fun _ hx => ne_of_gt hx)
    (fun _ _ => ae_of_all _ fun _ => mem_univ _)
    (fun _ _ x hx => ae_of_all _ fun t =>
      (tendsto_nhdsWithin_iff.1 hx).1.add_const (id t))
    (fun _ _ => (by fun_prop : Measurable fun t : ℝ =>
      Real.exp ((fun _ => (0 : ℝ)) t + 1 * (fun m t => m + t) _ (id t))).aestronglyMeasurable)
    (integrable_const _) (fun _ hm => norm_exp_le_envelope hm)
    (fun m _ => by
      simp only [id, zero_add, one_mul]
      rw [integral_exp_add_uniform]
      exact mul_pos (Real.exp_pos m) exp_one_sub_one_pos)
  refine ⟨h.1 ?_, fun m _ hm => by rwa [simulatedEffect_exp_eq] at hm⟩
  rw [simulatedEffect_exp_eq, simulatedEffect_exp_eq, uIcc_of_le zero_le_one]
  norm_num

/-! ### Linear arm models with an omitted effect modifier -/

/-- The covariate vector `(a, b)`. -/
abbrev covPoint (a b : ℝ) : Fin 2 → ℝ := ![a, b]

/-- Coordinates are integrable under a point mass. -/
lemma integrable_coord_dirac (x : Fin 2 → ℝ) (k : Fin 2) :
    Integrable (fun y : Fin 2 → ℝ => y k) (Measure.dirac x) :=
  integrable_dirac' (continuous_apply k).measurable.stronglyMeasurable eNorm_lt_top

/-- The covariate mean of a point mass is the point. -/
lemma covMean_dirac (x : Fin 2 → ℝ) (k : Fin 2) : covMean (Measure.dirac x) k = x k := by
  change ∫ y, y k ∂Measure.dirac x = x k
  exact integral_dirac' (fun y : Fin 2 → ℝ => y k) x
    (continuous_apply k).measurable.stronglyMeasurable

/-- The arm model `x ↦ α + x₀ β₀ + x₁ β₁` on the identity scale. -/
def linArm (α β₀ β₁ : ℝ) (x : Fin 2 → ℝ) : ℝ := α + ∑ j, x j * ![β₀, β₁] j

/-- **Instance of `integral_linkContrast_linear`.** Arms `a: 0 + x₀ + 2 x₁` and
`c: 2 + 0 x₀ + 5 x₁` on the identity scale, covariate law the point mass at `(1, 1)`: the average
conditional effect of `c` relative to `a` is `2 + 1 (0 - 1) + 1 (5 - 2) = 4`. -/
theorem integral_linkContrast_linear_instance :
    Integrable (linkContrast id (linArm 0 1 2) (linArm 2 0 5)) (Measure.dirac (covPoint 1 1)) ∧
      ∫ x, linkContrast id (linArm 0 1 2) (linArm 2 0 5) x ∂Measure.dirac (covPoint 1 1) = 4 := by
  obtain ⟨hi, he⟩ := integral_linkContrast_linear (ν := Measure.dirac (covPoint 1 1))
    (g := id) (ma := linArm 0 1 2) (mc := linArm 2 0 5) (αa := 0) (αc := 2) (βa := ![1, 2])
    (βc := ![0, 5])
    (integrable_coord_dirac _) (fun _ => rfl) (fun _ => rfl)
  refine ⟨hi, ?_⟩
  rw [he]
  simp [covMean_dirac, Fin.sum_univ_two]
  norm_num

/-- **Instance of `anchored_bias_linear`.** Arms `a: x₀ + 2 x₁`, `b: 1 + 3 x₀ + 2 x₁`,
`c: 2 + 5 x₁` on the identity scale, trial covariate laws the point masses at `(1, 1)` and
`(1, -1)`, target the point mass at `(1, 0)`. The anchored comparison minus the target effect
is `[(0)(-1) + (1)(3)] - [(0)(-3) + (-1)(3)] = 6`. -/
theorem anchored_bias_linear_instance :
    (∫ x, linkContrast id (linArm 0 1 2) (linArm 2 0 5) x ∂Measure.dirac (covPoint 1 1) -
        ∫ x, linkContrast id (linArm 1 3 2) (linArm 2 0 5) x ∂Measure.dirac (covPoint 1 (-1))) -
      linkConditional id (Measure.dirac (covPoint 1 0)) (linArm 0 1 2) (linArm 1 3 2) = 6 := by
  rw [anchored_bias_linear (g := id) (ma := linArm 0 1 2) (mb := linArm 1 3 2)
    (mc := linArm 2 0 5) (αa := 0) (αb := 1) (αc := 2) (βa := ![1, 2]) (βb := ![3, 2])
    (βc := ![0, 5]) (integrable_coord_dirac _) (integrable_coord_dirac _)
    (integrable_coord_dirac _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
  simp [covMean_dirac, Fin.sum_univ_two]
  norm_num

/-- **Instance of `linkConditional_eq_sub_omitted`.** In the model of
`anchored_bias_linear_instance` the adjusted covariate `x₀` has mean `1` everywhere and the
omitted covariate `x₁` modifies `a` and `b` equally (`β_{a,1} = β_{b,1} = 2`). The target
effect `3` is the anchored comparison `9` minus `D κ` with `D = 1 - (-1) = 2` and
`κ = 5 - 2 = 3`. -/
theorem linkConditional_eq_sub_omitted_instance :
    linkConditional id (Measure.dirac (covPoint 1 0)) (linArm 0 1 2) (linArm 1 3 2) = 3 ∧
      (∫ x, linkContrast id (linArm 0 1 2) (linArm 2 0 5) x ∂Measure.dirac (covPoint 1 1) -
        ∫ x, linkContrast id (linArm 1 3 2) (linArm 2 0 5) x
          ∂Measure.dirac (covPoint 1 (-1))) = 9 ∧
      linkConditional id (Measure.dirac (covPoint 1 0)) (linArm 0 1 2) (linArm 1 3 2) =
        (∫ x, linkContrast id (linArm 0 1 2) (linArm 2 0 5) x ∂Measure.dirac (covPoint 1 1) -
          ∫ x, linkContrast id (linArm 1 3 2) (linArm 2 0 5) x
            ∂Measure.dirac (covPoint 1 (-1))) -
          (covMean (Measure.dirac (covPoint 1 1)) 1 -
            covMean (Measure.dirac (covPoint 1 (-1))) 1) * (![(0 : ℝ), 5] 1 - ![(1 : ℝ), 2] 1) := by
  have hom := linkConditional_eq_sub_omitted (j₀ := 1) (αa := 0) (αb := 1) (αc := 2)
    (βa := ![1, 2]) (βb := ![3, 2]) (βc := ![0, 5]) (g := id) (ma := linArm 0 1 2)
    (mb := linArm 1 3 2) (mc := linArm 2 0 5) (integrable_coord_dirac (covPoint 1 1))
    (integrable_coord_dirac (covPoint 1 (-1))) (integrable_coord_dirac (covPoint 1 0))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun j hj => by
      fin_cases j
      · simp [covMean_dirac]
      · exact absurd rfl hj)
    rfl
  have ht : linkConditional id (Measure.dirac (covPoint 1 0)) (linArm 0 1 2) (linArm 1 3 2) =
      3 := by
    rw [linkConditional, (integral_linkContrast_linear (g := id) (ma := linArm 0 1 2)
      (mc := linArm 1 3 2) (αa := 0) (αc := 1) (βa := ![1, 2])
      (βc := ![3, 2]) (integrable_coord_dirac (covPoint 1 0)) (fun _ => rfl) (fun _ => rfl)).2]
    simp [covMean_dirac, Fin.sum_univ_two]
  have hD : (covMean (Measure.dirac (covPoint 1 1)) 1 -
      covMean (Measure.dirac (covPoint 1 (-1))) 1) * (![(0 : ℝ), 5] 1 - ![(1 : ℝ), 2] 1) = 6 := by
    simp [covMean_dirac]
    norm_num
  refine ⟨ht, ?_, hom⟩
  rw [ht, hD] at hom
  linarith

end IndirectComparisonBias

end BiasAnalysis

end CausalInference
