/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.SimulationPerformanceExamples

/-!
# Examples: limits of the performance measures for normal estimates

The model of `SimulationPerformanceExamples`: estimates `N(1, 4)` of `θ = 0`, model based
standard error `2`, interval `est ± 4`, a second method `2 est`. The almost sure limits are
computed: bias `1`, mean squared error `5`, empirical standard error `2`, average model based
standard error `2`, relative error `0`, relative increase in precision `-3/4`; the asymptotic
variance of `√n (EmpSE - 2)` is `(48 - 16) / 16 = 2 = 4 / 2`, and `√n EmpSE / √(2 (n - 1))`
converges to `√2`. Limit laws are instantiated with the identity under the limit law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace CausalInference

namespace SimulationPerformance

namespace Examples

open BiasAnalysis.MeasurementError (covMatrix)

/-- `Var χ²₃ = 6`. -/
example : Var[id; chiSquared 3] = 6 := by
  rw [variance_id_chiSquared]
  norm_num

/-- For `σ² = 4`, `μ₄ = 48 = 3 σ⁴`: the asymptotic variance is `σ² / 2 = 2`. -/
example : ((48 : ℝ) - 4 ^ 2) / (4 * 4) = 4 / 2 :=
  (limitVariance_empiricalSE_eq_half_iff (by norm_num)).2 (by norm_num)

/-- The identity has its own law. -/
lemma hasLaw_id_self (μ : Measure ℝ) : HasLaw id μ μ := ⟨aemeasurable_id, Measure.map_id⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℕ → Ω → ℝ} (hT : IsIIDSample T P)
  (hlaw : HasLaw (T 0) (gaussianReal 1 (4 : ℝ).toNNReal) P)
include hT hlaw

omit [IsProbabilityMeasure P] hT in
/-- The second method `2 est`: variance `16`, finite fourth moment. -/
lemma second_method_facts :
    Var[fun ω ↦ 2 * T 0 ω; P] = 16 ∧ MemLp (fun ω ↦ 2 * T 0 ω) 4 P := by
  obtain ⟨-, h2, -, h4⟩ := model_facts hlaw
  refine ⟨?_, h4.const_mul 2⟩
  rw [variance_const_mul]
  simp only [id] at h2
  rw [h2]
  norm_num

/-- **Almost sure limits.** Bias `1`, mean squared error `5`, empirical variance `4`, empirical
standard error `2`, average model based standard error `2`, relative error `0` and relative
increase in precision `-3/4`. -/
example : ∀ᵐ ω ∂P,
    Tendsto (fun n ↦ biasEstimate id 0 T n ω) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ mseEstimate id 0 T n ω) atTop (𝓝 5) ∧
    Tendsto (fun n ↦ empiricalVariance id T n ω) atTop (𝓝 4) ∧
    Tendsto (fun n ↦ empiricalSE id T n ω) atTop (𝓝 2) ∧
    Tendsto (fun n ↦ modelSEEstimate se2 T n ω) atTop (𝓝 2) ∧
    Tendsto (fun n ↦ relErrorModelSE id se2 T n ω) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ relPrecision id (fun x ↦ 2 * x) T n ω) atTop (𝓝 (-3 / 4)) := by
  obtain ⟨h1, h2, -, h4⟩ := model_facts hlaw
  obtain ⟨hB2, hB4⟩ := second_method_facts hlaw
  have m2 : MemLp (fun ω ↦ id (T 0 ω)) 2 P := h4.mono_exponent (by norm_num)
  have s2 : MemLp (fun ω ↦ se2 (T 0 ω)) 2 P := memLp_se2 2
  have hs4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  filter_upwards [tendsto_ae_biasEstimate hT measurable_id (m2.integrable one_le_two) 0,
    tendsto_ae_mseEstimate hT measurable_id m2 0, tendsto_ae_empiricalVariance hT measurable_id m2,
    tendsto_ae_empiricalSE hT measurable_id m2,
    tendsto_ae_modelSEEstimate (se := se2) hT measurable_const s2,
    tendsto_ae_relErrorModelSE (se := se2) hT measurable_id measurable_const m2 s2
      (by rw [h2]; norm_num),
    tendsto_ae_relPrecision hT measurable_id (measurable_const_mul (2 : ℝ)) m2
      (hB4.mono_exponent (by norm_num)) (by rw [hB2]; norm_num)] with ω a1 a2 a3 a4 a5 a6 a7
  have hse : ∫ x, se2 (T 0 x) ^ 2 ∂P = 4 := integral_se2_sq
  simp only [h1, h2, hs4, hse] at a1 a2 a3 a4 a5 a6 a7
  rw [hB2] at a7
  refine ⟨by simpa using a1, by norm_num at a2; exact a2, a3, a4, a5, by simpa using a6,
    by convert a7 using 2; norm_num⟩

/-- **Rates and coverage converge**, including the bias eliminated coverage of `est ± 4`: the
endpoints `x ∓ 4` have no atom at the mean `1` of the normal law. -/
example : ∀ᵐ ω ∂P,
    Tendsto (fun n ↦ rejectionRate (Iic 1) T n ω) atTop (𝓝 ((P.map (T 0)).real (Iic 1))) ∧
    Tendsto (fun n ↦ coverageEstimate (fun x ↦ x - 4) (fun x ↦ x + 4) 0 T n ω) atTop
      (𝓝 ((P.map (T 0)).real (coverSet (fun x ↦ x - 4) (fun x ↦ x + 4) 0))) ∧
    Tendsto (fun n ↦ biasElimCoverageEstimate (fun x ↦ x - 4) (fun x ↦ x + 4) id T n ω) atTop
      (𝓝 ((P.map (T 0)).real (coverSet (fun x ↦ x - 4) (fun x ↦ x + 4) 1))) := by
  obtain ⟨h1, -, -, h4⟩ := model_facts hlaw
  have hi : Integrable (fun ω ↦ id (T 0 ω)) P := (h4.integrable (by norm_num))
  have hmap : P.map (T 0) = gaussianReal 1 (4 : ℝ).toNNReal := hlaw.map_eq
  have hatom : ∀ a : ℝ, (P.map (T 0)) {a} = 0 := fun a ↦ by
    have := nullSingletonClass_gaussianReal (μ := 1) (v := (4 : ℝ).toNNReal) (by norm_num)
    rw [hmap]; exact measure_singleton a
  have hlo : (P.map (T 0)) ((fun x : ℝ ↦ x - 4) ⁻¹' {P[fun ω ↦ id (T 0 ω)]}) = 0 := by
    rw [h1]
    refine measure_mono_null (fun x hx ↦ ?_) (hatom 5)
    simp only [mem_preimage, mem_singleton_iff] at hx ⊢
    linarith
  have hup : (P.map (T 0)) ((fun x : ℝ ↦ x + 4) ⁻¹' {P[fun ω ↦ id (T 0 ω)]}) = 0 := by
    rw [h1]
    refine measure_mono_null (fun x hx ↦ ?_) (hatom (-3))
    simp only [mem_preimage, mem_singleton_iff] at hx ⊢
    linarith
  filter_upwards [tendsto_ae_rejectionRate hT measurableSet_Iic,
    tendsto_ae_coverageEstimate hT (measurable_id.sub_const 4) (measurable_id.add_const 4) 0,
    tendsto_ae_biasElimCoverageEstimate hT measurable_id (measurable_id.sub_const 4)
      (measurable_id.add_const 4) hi hlo hup] with ω a1 a2 a3
  rw [h1] at a3
  exact ⟨a1, a2, a3⟩

/-- **The normal theory formula**: `√n EmpSE / √(2 (n - 1)) → √2` almost surely. -/
example : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ √(n : ℝ) * (empiricalSE id T n ω / √(2 * ((n : ℝ) - 1))))
    atTop (𝓝 (√2)) := by
  obtain ⟨-, h2, -, h4⟩ := model_facts hlaw
  have h := tendsto_ae_sqrt_mul_normalTheorySE hT measurable_id (h4.mono_exponent (by norm_num))
  rw [h2, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    Real.div_sqrt] at h
  exact h

/-- **Asymptotic normality of the empirical standard error**: limit `N(0, 2)`, both from the
general fourth moment result and from the normal theory result. -/
example : TendstoInDistribution (fun (n : ℕ) ω ↦ √n * (empiricalSE id T n ω - 2)) atTop id
      (fun _ ↦ P) (gaussianReal 0 (2 : ℝ).toNNReal) := by
  obtain ⟨-, h2, h4c, h4⟩ := model_facts hlaw
  have hs : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hA := tendstoInDistribution_empiricalSE hT measurable_id h4 (by rw [h2]; norm_num)
    (hasLaw_id_self _)
  have hB := tendstoInDistribution_empiricalSE_of_gaussian hT measurable_id
    (by norm_num : (0 : ℝ) < 4) hlaw (hasLaw_id_self _)
  rw [hs] at hB
  convert hB using 2
  norm_num

/-- The general limit law `N(0, (μ₄ - σ⁴) / (4 σ²))` is `N(0, 2)` here. -/
example : ((P[fun ω ↦ (id (T 0 ω) - P[fun ω ↦ id (T 0 ω)]) ^ 4] -
    Var[fun ω ↦ id (T 0 ω); P] ^ 2) / (4 * Var[fun ω ↦ id (T 0 ω); P])) = 2 := by
  obtain ⟨-, h2, h4c, -⟩ := model_facts hlaw
  rw [h4c, h2]
  norm_num

/-- **Asymptotic linearity and limit laws** of the bias, mean squared error, rate, empirical
standard error, model based standard error, the two ratios, the joint `(Bias^, MSE^)` and the
difference of empirical standard errors, with their limit laws. -/
example :
    IsAsymptoticallyLinear (biasEstimate id 0 T) 1 (fun x ↦ id x - 1) T P ∧
    IsAsymptoticallyLinear (mseEstimate id 0 T) (P[fun ω ↦ (id (T 0 ω) - 0) ^ 2])
      (fun x ↦ (id x - 0) ^ 2 - P[fun ω ↦ (id (T 0 ω) - 0) ^ 2]) T P ∧
    IsAsymptoticallyLinear (rejectionRate (Iic 1) T) ((P.map (T 0)).real (Iic 1))
      (fun x ↦ (Iic 1).indicator 1 x - (P.map (T 0)).real (Iic 1)) T P ∧
    IsAsymptoticallyLinear (empiricalSE id T) 2 (fun x ↦ psi P T id x / (2 * 2)) T P ∧
    IsAsymptoticallyLinear (modelSEEstimate se2 T) 2 (fun x ↦ (se2 x ^ 2 - 4) / (2 * 2)) T P ∧
    IsAsymptoticallyLinear (fun n ω ↦ empiricalSE id T n ω - empiricalSE (fun x ↦ 2 * x) T n ω)
      (2 - 4) (fun x ↦ psi P T id x / (2 * 2) - psi P T (fun x ↦ 2 * x) x / (2 * 4)) T P := by
  obtain ⟨h1, h2, -, h4⟩ := model_facts hlaw
  obtain ⟨hB2, hB4⟩ := second_method_facts hlaw
  have m2 : MemLp (fun ω ↦ id (T 0 ω)) 2 P := h4.mono_exponent (by norm_num)
  have s2 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s16 : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have a1 := isAsymptoticallyLinear_biasEstimate measurable_id m2 0 (T := T)
  have a4 := isAsymptoticallyLinear_empiricalSE hT measurable_id h4 (by rw [h2]; norm_num)
  have a5 := isAsymptoticallyLinear_modelSEEstimate hT (measurable_const (a := (2 : ℝ)))
    (memLp_se2 4) (by rw [integral_se2_sq]; norm_num) (se := se2)
  have a6 := isAsymptoticallyLinear_empiricalSE_sub hT measurable_id
    (measurable_const_mul (2 : ℝ)) h4 hB4 (by rw [h2]; norm_num) (by rw [hB2]; norm_num)
  rw [h1] at a1
  rw [h2, s2] at a4
  rw [integral_se2_sq, s2] at a5
  rw [h2, s2] at a6
  simp only [hB2, s16] at a6
  norm_num at a1
  exact ⟨a1, isAsymptoticallyLinear_mseEstimate measurable_id h4 0,
    isAsymptoticallyLinear_rejectionRate hT measurableSet_Iic, a4, a5, a6⟩

/-- **Limit laws of the two ratios and of `(Bias^, MSE^)`**, each against the identity under its
limit law. -/
example :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √n * (relPrecision id (fun x ↦ 2 * x) T n ω -
      (Var[fun ω ↦ id (T 0 ω); P] / Var[fun ω ↦ 2 * T 0 ω; P] - 1))) atTop id (fun _ ↦ P)
      (gaussianReal 0 (∫ ω, (psi P T id (T 0 ω) / Var[fun ω ↦ 2 * T 0 ω; P] -
        Var[fun ω ↦ id (T 0 ω); P] * psi P T (fun x ↦ 2 * x) (T 0 ω) /
          Var[fun ω ↦ 2 * T 0 ω; P] ^ 2) ^ 2 ∂P).toNNReal) ∧
    TendstoInDistribution (fun (n : ℕ) ω ↦ √n * (relErrorModelSE id se2 T n ω -
      (√(P[fun ω ↦ se2 (T 0 ω) ^ 2]) / √(Var[fun ω ↦ id (T 0 ω); P]) - 1))) atTop id
      (fun _ ↦ P) (gaussianReal 0 (∫ ω,
        ((se2 (T 0 ω) ^ 2 - P[fun ω ↦ se2 (T 0 ω) ^ 2]) / (2 * √(P[fun ω ↦ se2 (T 0 ω) ^ 2])) /
          √(Var[fun ω ↦ id (T 0 ω); P]) -
        √(P[fun ω ↦ se2 (T 0 ω) ^ 2]) *
          (psi P T id (T 0 ω) / (2 * √(Var[fun ω ↦ id (T 0 ω); P]))) /
            √(Var[fun ω ↦ id (T 0 ω); P]) ^ 2) ^ 2 ∂P).toNNReal) ∧
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (WithLp.toLp 2 (fun i ↦ ![biasEstimate id 0 T, mseEstimate id 0 T] i n ω) -
        WithLp.toLp 2 ![P[fun ω ↦ id (T 0 ω)] - 0, P[fun ω ↦ (id (T 0 ω) - 0) ^ 2]] :
          EuclideanSpace ℝ (Fin 2))) atTop id (fun _ ↦ P)
      (multivariateGaussian 0 (covMatrix P fun i ω ↦
        ![fun x ↦ id x - P[fun ω ↦ id (T 0 ω)],
          fun x ↦ (id x - 0) ^ 2 - P[fun ω ↦ (id (T 0 ω) - 0) ^ 2]] i (T 0 ω))) := by
  obtain ⟨-, h2, -, h4⟩ := model_facts hlaw
  obtain ⟨hB2, hB4⟩ := second_method_facts hlaw
  refine ⟨?_, ?_, tendstoInDistribution_bias_mse hT measurable_id h4 0
    ⟨aemeasurable_id, Measure.map_id⟩⟩
  · exact tendstoInDistribution_relPrecision hT measurable_id (measurable_const_mul (2 : ℝ)) h4 hB4
      (by rw [hB2]; norm_num) (hasLaw_id_self _)
  · exact tendstoInDistribution_relErrorModelSE (se := se2) hT measurable_id measurable_const h4
      (memLp_se2 4)
      (by rw [h2]; norm_num) (by rw [integral_se2_sq]; norm_num) (hasLaw_id_self _)

end Examples

end SimulationPerformance

end CausalInference
