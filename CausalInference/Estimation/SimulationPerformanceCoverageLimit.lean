/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.SimulationPerformanceCompletionCoverage
public import Mathlib.Probability.CDF
public import CausalInference.NetworkMetaAnalysis.LinearModelGaussian

/-!
# Moments and consistency of bias eliminated coverage with fixed interval width

## Main definitions and results

* `fixedWidthBiasElimCoverage` specializes bias eliminated coverage to intervals of fixed width.
* `fixedWidthCoverageResidual` is a replication estimate minus the sample mean.
* `integral_fixedWidthBiasElimCoverage` computes the expectation as the probability that the
  first replication covers the sample mean.
* `fixedWidthBiasElimCoverage_limits` gives convergence of the expectation and consistency in
  probability when the two boundary points have no atoms.

## References

* T. P. Morris, I. R. White and M. J. Crowther (2019), *Using simulation studies to evaluate
  statistical methods*, Statistics in Medicine 38, 2074 to 2102, Table 6.
-/

@[expose] public section

namespace CausalInference.SimulationPerformance

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℕ → Ω → ℝ}

/-- Bias eliminated coverage for intervals centered at the estimates with fixed half width `w`. -/
noncomputable def fixedWidthBiasElimCoverage (w : ℝ) (T : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  biasElimCoverageEstimate (fun x => x - w) (fun x => x + w) id T n

/-- Difference between replication `i` and the mean of the first `n` estimates. -/
noncomputable def fixedWidthCoverageResidual (T : ℕ → Ω → ℝ) (n i : ℕ) (ω : Ω) : ℝ :=
  T i ω - sampleMean id T n ω

private noncomputable def widthIndicator (w : ℝ) : ℝ → ℝ :=
  (Set.Icc (-w) w).indicator 1

private theorem norm_widthIndicator_le_one (w x : ℝ) : ‖widthIndicator w x‖ ≤ 1 := by
  by_cases h : x ∈ Set.Icc (-w) w <;> simp [widthIndicator, h]

private theorem measurable_widthIndicator (w : ℝ) : Measurable (widthIndicator w) :=
  measurable_one.indicator measurableSet_Icc

omit [IsProbabilityMeasure P] in
private theorem aeMeasurable_residual (hT : IsIIDSample T P) (n i : ℕ) :
    AEMeasurable (fixedWidthCoverageResidual T n i) P :=
  (hT.aemeasurable i).sub
    ((isSampleMeasurable_sampleMean measurable_id T).aemeasurable hT n)

private theorem fixedWidth_eq_sum (w : ℝ) (n : ℕ) (ω : Ω) :
    fixedWidthBiasElimCoverage w T n ω =
      (n : ℝ)⁻¹ * ∑ i : Fin n, widthIndicator w (fixedWidthCoverageResidual T n i ω) := by
  unfold fixedWidthBiasElimCoverage biasElimCoverageEstimate rejectionRate
  rw [sampleMean, Finset.sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he : T i ω ∈ coverSet (fun x => x - w) (fun x => x + w) (sampleMean id T n ω) ↔
      fixedWidthCoverageResidual T n i ω ∈ Set.Icc (-w) w := by
    simp only [coverSet, fixedWidthCoverageResidual, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  change _ = widthIndicator w _
  simp only [widthIndicator, Set.indicator, he, Pi.one_apply]

omit [IsProbabilityMeasure P] in
private theorem aemeasurable_fixedWidth (hT : IsIIDSample T P) (w : ℝ) (n : ℕ) :
    AEMeasurable (fixedWidthBiasElimCoverage w T n) P := by
  rw [funext (fixedWidth_eq_sum (T := T) w n)]
  exact (Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun i _ =>
    (measurable_widthIndicator w).comp_aemeasurable (aeMeasurable_residual hT n i)).const_mul _

private theorem norm_fixedWidth_le_one (w : ℝ) (n : ℕ) (ω : Ω) :
    ‖fixedWidthBiasElimCoverage w T n ω‖ ≤ 1 := by
  rw [fixedWidth_eq_sum, norm_mul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (1 : ℝ) := by
      gcongr
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_widthIndicator_le_one _ _)
    _ ≤ 1 := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_le_one

omit [IsProbabilityMeasure P] in
private theorem coveragePrefix_hasLaw (hT : IsIIDSample T P) (n : ℕ) :
    HasLaw (fun (ω : Ω) (i : Fin n) => T i ω)
      (Measure.pi fun _ : Fin n => P.map (T 0)) P := by
  exact (hT.indep.precomp (g := (Fin.val : Fin n → ℕ)) Fin.val_injective).hasLaw_pi fun i =>
    ⟨hT.aemeasurable i, (hT.ident i).map_eq⟩

private noncomputable def coveragePrefixResidual {n : ℕ} (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  x i - (n : ℝ)⁻¹ * ∑ j, x j

private theorem coveragePrefixResidual_eq {n : ℕ} (i : Fin n) (ω : Ω) :
    coveragePrefixResidual i (fun j => T j ω) = fixedWidthCoverageResidual T n i ω := by
  simp [coveragePrefixResidual, fixedWidthCoverageResidual, sampleMean, Finset.sum_range]

private theorem coveragePrefixResidual_permute {n : ℕ} (e : Equiv.Perm (Fin n))
    (i : Fin n) (x : Fin n → ℝ) :
    coveragePrefixResidual i (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm x) =
      coveragePrefixResidual (e i) x := by
  have h (k : Fin n) : MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm x k = x (e k) := by
    simpa only [Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => ℝ) x (e k))
  simp only [coveragePrefixResidual, h]
  rw [e.sum_comp]
  exact fun k _ => Finset.mem_univ k


private theorem integral_widthIndicator_residual_eq (hT : IsIIDSample T P) (w : ℝ) {n : ℕ}
    (i j : Fin n) :
    P[fun ω => widthIndicator w (fixedWidthCoverageResidual T n i ω)] =
      P[fun ω => widthIndicator w (fixedWidthCoverageResidual T n j ω)] := by
  classical
  have hF : IsProbabilityMeasure (P.map (T 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hT.aemeasurable 0)).mpr inferInstance
  let e := Equiv.swap i j
  let f (k : Fin n) := widthIndicator w ∘ coveragePrefixResidual k
  have hf (k : Fin n) : Measurable (f k) :=
    (measurable_widthIndicator w).comp (by unfold coveragePrefixResidual; fun_prop)
  have hP (k : Fin n) : P[fun ω => widthIndicator w (fixedWidthCoverageResidual T n k ω)] =
      ∫ x, f k x ∂Measure.pi (fun _ : Fin n => P.map (T 0)) := by
    simpa only [f, Function.comp_apply, coveragePrefixResidual_eq] using
      (coveragePrefix_hasLaw hT n).integral_comp (hf k).aestronglyMeasurable
  rw [hP i, hP j]
  have hp := measurePreserving_piCongrLeft (fun _ : Fin n => P.map (T 0)) e.symm
  rw [← hp.integral_comp' (f i)]
  congr 1
  funext x
  change widthIndicator w (coveragePrefixResidual i
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm x)) = _
  rw [coveragePrefixResidual_permute]
  simp [e, f]

/-- For a positive number of i.i.d. replications, expected bias eliminated coverage is the
probability that the first interval contains the sample mean. -/
theorem integral_fixedWidthBiasElimCoverage (hT : IsIIDSample T P) (w : ℝ) {n : ℕ}
    (hn : 0 < n) :
    P[fixedWidthBiasElimCoverage w T n] =
      P.real {ω | |fixedWidthCoverageResidual T n 0 ω| ≤ w} := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hint (i : Fin n) :
      Integrable (fun ω => widthIndicator w (fixedWidthCoverageResidual T n i ω)) P :=
    Integrable.of_bound
      ((measurable_widthIndicator w).comp_aemeasurable
        (aeMeasurable_residual hT n i)).aestronglyMeasurable 1
      (ae_of_all _ fun _ => norm_widthIndicator_le_one _ _)
  simp_rw [fixedWidth_eq_sum]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hint i)]
  simp_rw [fun (i : Fin n) => integral_widthIndicator_residual_eq hT w i i₀]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0), one_mul]
  change P[fun ω => widthIndicator w (fixedWidthCoverageResidual T n 0 ω)] = _
  rw [← integral_map (aeMeasurable_residual hT n 0)
    (measurable_widthIndicator w).aestronglyMeasurable]
  rw [widthIndicator, integral_indicator_one measurableSet_Icc, measureReal_def,
    Measure.map_apply_of_aemeasurable (aeMeasurable_residual hT n 0) measurableSet_Icc,
    ← measureReal_def]
  congr 1
  ext ω
  exact abs_le.symm

private theorem mass_singleton_eq_zero_of_continuousAt_cdf (F : Measure ℝ)
    [IsProbabilityMeasure F] (c : ℝ) (hc : ContinuousAt (cdf F) c) : F {c} = 0 := by
  rw [← measure_cdf F, StieltjesFunction.measure_singleton,
    hc.continuousWithinAt.leftLim_eq, sub_self, ENNReal.ofReal_zero]

/-- The expected fixed width bias eliminated coverage converges to the coverage of the population
mean, and the estimate is consistent in probability when the CDF is continuous at both endpoints. -/
theorem fixedWidthBiasElimCoverage_limits (hT : IsIIDSample T P) (w : ℝ)
    (h2 : MemLp (T 0) 2 P)
    (hlo : ContinuousAt (cdf (P.map (T 0))) (P[T 0] - w))
    (hup : ContinuousAt (cdf (P.map (T 0))) (P[T 0] + w)) :
    let q := (P.map (T 0)).real (Set.Icc (P[T 0] - w) (P[T 0] + w))
    Tendsto (fun n => P[fixedWidthBiasElimCoverage w T n]) atTop (𝓝 q) ∧
      IsConsistent (fixedWidthBiasElimCoverage w T) q P := by
  intro q
  have hF : IsProbabilityMeasure (P.map (T 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hT.aemeasurable 0)).mpr inferInstance
  have hlo' := mass_singleton_eq_zero_of_continuousAt_cdf _ _ hlo
  have hup' := mass_singleton_eq_zero_of_continuousAt_cdf _ _ hup
  have hI : coverSet (fun x : ℝ => x - w) (fun x => x + w) (P[T 0]) =
      Set.Icc (P[T 0] - w) (P[T 0] + w) := by
    ext x
    simp only [coverSet, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hA : ∀ᵐ ω ∂P, Tendsto (fun n => fixedWidthBiasElimCoverage w T n ω) atTop (𝓝 q) := by
    have h := tendsto_ae_biasElimCoverageEstimate hT measurable_id
      (measurable_id.sub_const w) (measurable_id.add_const w) (h2.integrable one_le_two)
      (measure_mono_null (by intro x hx; simpa using (eq_add_of_sub_eq hx)) hup')
      (measure_mono_null (by intro x hx; simpa using (eq_sub_of_add_eq hx)) hlo')
    simp only [id_eq] at h
    rwa [hI] at h
  refine ⟨?_, tendstoInMeasure_of_tendsto_ae (fun n =>
    (aemeasurable_fixedWidth hT w n).aestronglyMeasurable) hA⟩
  have h := tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (aemeasurable_fixedWidth hT w n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (norm_fixedWidth_le_one w n)) hA
  simpa using h


/-- With one replication and nonnegative half width the estimate is one, with zero variance. -/
theorem fixedWidthBiasElimCoverage_one_moments {w : ℝ} (hw : 0 ≤ w) :
    P[fixedWidthBiasElimCoverage w T 1] = 1 ∧
      Var[fixedWidthBiasElimCoverage w T 1; P] = 0 := by
  have he : fixedWidthBiasElimCoverage w T 1 = fun _ => 1 := by
    funext ω
    have hm : (0 : ℝ) ∈ Set.Icc (-w) w := ⟨by linarith, hw⟩
    simp [fixedWidth_eq_sum, fixedWidthCoverageResidual, sampleMean, widthIndicator, hm]
  rw [he, variance_eq_integral aemeasurable_const]
  simp

section Gaussian

open Set Matrix
open scoped NNReal

/-- Lower orthant probability for a standard bivariate normal when `|ρ| ≤ 1`. The law includes
the singular correlations `1` and `-1`. -/
noncomputable def fixedWidthNormalOrthant (ρ a b : ℝ) : ℝ :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
    (Matrix.of fun k l => if k = l then 1 else ρ)).real {z | z 0 ≤ a ∧ z 1 ≤ b}

private theorem delta_centered_row_sum {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (∑ k : Fin n, ((if i = k then 1 else 0) - (n : ℝ)⁻¹)) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp [Finset.sum_sub_distrib, Finset.sum_ite_eq, mul_inv_cancel₀ hn']

private theorem delta_centered_row_dot {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    (∑ k : Fin n, ((if i = k then 1 else 0) - (n : ℝ)⁻¹) *
        ((if j = k then 1 else 0) - (n : ℝ)⁻¹)) =
      (if i = j then 1 else 0) - (n : ℝ)⁻¹ := by
  have e (k : Fin n) : ((if i = k then 1 else 0) - (n : ℝ)⁻¹) *
      ((if j = k then 1 else 0) - (n : ℝ)⁻¹) =
        (if i = k then (if j = k then 1 else 0) - (n : ℝ)⁻¹ else 0) -
          (n : ℝ)⁻¹ * ((if j = k then 1 else 0) - (n : ℝ)⁻¹) := by
    by_cases h : i = k <;> simp [h, sub_mul]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum, delta_centered_row_sum hn, mul_zero, sub_zero]
  by_cases h : i = j <;> simp [h, eq_comm]

omit [IsProbabilityMeasure P] in
private theorem gaussian_residual_pair {n : ℕ} (hn : 2 ≤ n) (hT : IsIIDSample T P)
    {μ s : ℝ} (hs : 0 < s) (hlaw : HasLaw (T 0) (gaussianReal μ s.toNNReal) P)
    (i j : Fin n) (hij : i ≠ j) :
    let d := √(s * (1 - (n : ℝ)⁻¹))
    let ρ := -(1 / ((n : ℝ) - 1))
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun k l => if k = l then 1 else ρ
    R.PosSemidef ∧
      HasLaw (fun ω => WithLp.toLp 2 ![fixedWidthCoverageResidual T n i ω / d,
        fixedWidthCoverageResidual T n j ω / d]) (multivariateGaussian 0 R) P := by
  intro d ρ R
  have hn0 : 0 < n := by omega
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by positivity
  have hd0 : 0 < 1 - (n : ℝ)⁻¹ := by rw [← one_div]; rw [sub_pos, div_lt_one hn']; linarith
  have hd : 0 < d := Real.sqrt_pos.2 (mul_pos hs hd0)
  have hd2 : d ^ 2 = s * (1 - (n : ℝ)⁻¹) := Real.sq_sqrt (mul_pos hs hd0).le
  let c : Fin 2 → Fin n := ![i, j]
  have hc : Function.Injective c := by
    intro k l h
    fin_cases k <;> fin_cases l
    · rfl
    · exact (hij (by simpa [c] using h)).elim
    · exact (hij (by simpa [c] using h.symm)).elim
    · rfl
  let M : Matrix (Fin 2) (Fin n) ℝ :=
    Matrix.of fun k t => ((if c k = t then 1 else 0) - (n : ℝ)⁻¹) / d
  let S : Matrix (Fin n) (Fin n) ℝ := diagonal fun _ => s
  have hS : S.PosSemidef := Matrix.PosSemidef.diagonal fun _ => hs.le
  have hY := NetworkMetaAnalysis.hasLaw_toLp_of_iIndepFun (μ := fun _ : Fin n => μ)
    (fun _ => hs) (hT.indep.precomp (g := (Fin.val : Fin n → ℕ)) Fin.val_injective)
    (fun k => ⟨hT.aemeasurable k, (hT.ident k).map_eq.trans hlaw.map_eq⟩)
  have hmean : matrixCLM M (WithLp.toLp 2 (fun _ : Fin n => μ)) = 0 := by
    ext k
    change (∑ t : Fin n, (((if c k = t then 1 else 0) - (n : ℝ)⁻¹) / d) * μ) = 0
    simp only [div_eq_mul_inv, mul_assoc, ← Finset.sum_mul, delta_centered_row_sum hn0, zero_mul]
  have hcov : M * S * Mᵀ = R := by
    ext k l
    rw [Matrix.mul_apply]
    simp only [S, Matrix.mul_diagonal, Matrix.transpose_apply, M, Matrix.of_apply]
    have h (t : Fin n) :
        (((if c k = t then 1 else 0) - (n : ℝ)⁻¹) / d) * s *
            (((if c l = t then 1 else 0) - (n : ℝ)⁻¹) / d) =
          (s / d ^ 2) * (((if c k = t then 1 else 0) - (n : ℝ)⁻¹) *
            ((if c l = t then 1 else 0) - (n : ℝ)⁻¹)) := by ring
    simp only [h, ← Finset.mul_sum, delta_centered_row_dot hn0, hc.eq_iff, hd2, R,
      Matrix.of_apply]
    have hn1 : 0 < (n : ℝ) - 1 := by linarith
    by_cases hkl : k = l
    · simp only [hkl, ite_true]
      field_simp [hs.ne', hd0.ne', hn1.ne']
    · simp only [hkl, ite_false, zero_sub]
      dsimp only [ρ]
      field_simp [hs.ne', hn'.ne', hn1.ne', hd0.ne']
  have hV := HasLaw.matrixCLM_multivariateGaussian hS hY M
  rw [hmean, hcov] at hV
  refine ⟨hcov ▸ (by simpa using hS.mul_mul_conjTranspose_same M), ?_⟩
  convert hV using 1
  funext ω
  ext k
  have hk : (matrixCLM M (WithLp.toLp 2 (fun t : Fin n => T t ω))) k =
      fixedWidthCoverageResidual T n (c k) ω / d := by
    change (∑ t : Fin n, (((if c k = t then 1 else 0) - (n : ℝ)⁻¹) / d) * T t ω) = _
    simp only [div_eq_mul_inv, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum,
      fixedWidthCoverageResidual, sampleMean, id_eq, Finset.sum_range]
    rw [← mul_assoc]
    ring
  rw [hk]
  fin_cases k <;> rfl

private theorem gaussian_unit_eval {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : R.PosSemidef)
    (k : Fin 2) (hk : R k k = 1) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin 2) => z k) (gaussianReal 0 1)
      (multivariateGaussian 0 R) := by
  have h := measurePreserving_eval_multivariateGaussian (μ := 0) hR (i := k)
  rw [hk] at h
  simpa using h.hasLaw

private theorem stdNormal_Icc_real {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1).real (Icc (-a) a) =
      cdf (gaussianReal 0 1) a - cdf (gaussianReal 0 1) (-a) := by
  let G := gaussianReal 0 1
  have hG : NullSingletonClass G := nullSingletonClass_gaussianReal (by norm_num)
  have h1 : Icc (-a) a \ ({-a} : Set ℝ) = Iic a \ Iic (-a) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Icc, mem_singleton_iff, Set.mem_Iic, not_le]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h2, lt_of_le_of_ne h1 (Ne.symm h3)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2.le, h1⟩, h2.ne'⟩
  change G.real (Icc (-a) a) = cdf G a - cdf G (-a)
  rw [← measureReal_sdiff_null (μ := G) (s₁ := Icc (-a) a)
    (s₂ := {-a}) (by simp [measureReal_def]), h1, measureReal_sdiff
    (Set.Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic, cdf_eq_real, cdf_eq_real]

private theorem normal_rectangle_eq_orthants {ρ a : ℝ} (ha : 0 ≤ a)
    (hR : (Matrix.of (fun k l : Fin 2 => if k = l then 1 else ρ)).PosSemidef) :
    let N := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      (Matrix.of fun k l => if k = l then 1 else ρ)
    N.real {z | z 0 ∈ Icc (-a) a ∧ z 1 ∈ Icc (-a) a} =
      fixedWidthNormalOrthant ρ a a - fixedWidthNormalOrthant ρ (-a) a -
        fixedWidthNormalOrthant ρ a (-a) + fixedWidthNormalOrthant ρ (-a) (-a) := by
  intro N
  have hG : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have hnull (k : Fin 2) : N {z | z k = -a} = 0 := by
    rw [(gaussian_unit_eval hR k (by simp)).measure_eq (p := fun x => x = -a)
      (measurableSet_singleton _)]
    exact measure_singleton _
  let O (x y : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 ≤ x ∧ z 1 ≤ y}
  have hO (x y : ℝ) : MeasurableSet (O x y) :=
    (measurableSet_le (f := fun z : EuclideanSpace ℝ (Fin 2) => z 0)
      (by fun_prop) (g := fun _ => x) measurable_const).inter
      (measurableSet_le (f := fun z : EuclideanSpace ℝ (Fin 2) => z 1)
        (by fun_prop) (g := fun _ => y) measurable_const)
  have hX : O (-a) a ⊆ O a a := fun z hz => ⟨hz.1.trans (by linarith), hz.2⟩
  have hY : O (-a) (-a) ⊆ O a (-a) := fun z hz => ⟨hz.1.trans (by linarith), hz.2⟩
  have hsub : O a (-a) \ O (-a) (-a) ⊆ O a a \ O (-a) a := by
    intro z hz
    change (z 0 ≤ a ∧ z 1 ≤ -a) ∧ ¬ (z 0 ≤ -a ∧ z 1 ≤ -a) at hz
    exact ⟨⟨hz.1.1, hz.1.2.trans (by linarith)⟩, fun h => hz.2 ⟨h.1, hz.1.2⟩⟩
  have he : {z | z 0 ∈ Icc (-a) a ∧ z 1 ∈ Icc (-a) a} =ᵐ[N]
      (O a a \ O (-a) a) \ (O a (-a) \ O (-a) (-a)) := by
    have hne (k : Fin 2) : ∀ᵐ z ∂N, z k ≠ -a := by
      rw [ae_iff]
      simpa using hnull k
    filter_upwards [hne 0, hne 1] with z hz₀ hz₁
    simp only [O, mem_ofPred_eq, Set.mem_Icc, Set.mem_sdiff]
    constructor
    · rintro ⟨⟨h₀, h₀'⟩, ⟨h₁, h₁'⟩⟩
      exact ⟨⟨⟨h₀', h₁'⟩, fun h => hz₀ (le_antisymm h.1 h₀)⟩,
        fun h => hz₁ (le_antisymm h.1.2 h₁)⟩
    · rintro ⟨⟨h, hx⟩, hy⟩
      have h₀ : -a < z 0 := lt_of_not_ge fun hle => hx ⟨hle, h.2⟩
      have h₁ : -a < z 1 := lt_of_not_ge fun hle =>
        hy ⟨⟨h.1, hle⟩, fun he => (not_le_of_gt h₀) he.1⟩
      exact ⟨⟨h₀.le, h.1⟩, ⟨h₁.le, h.2⟩⟩
  rw [measureReal_congr he, measureReal_sdiff hsub ((hO _ _).diff (hO _ _)),
    measureReal_sdiff hX (hO _ _), measureReal_sdiff hY (hO _ _)]
  change fixedWidthNormalOrthant ρ a a - fixedWidthNormalOrthant ρ (-a) a -
    (fixedWidthNormalOrthant ρ a (-a) - fixedWidthNormalOrthant ρ (-a) (-a)) = _
  ring

/-- Exact normal moments for `n ≥ 2`. In units of the residual standard deviation, the half width
is `a`, and two distinct standardized residuals have correlation `ρ = -1/(n-1)`. The variance
includes the covariance of the two corresponding coverage indicators. -/
theorem fixedWidthBiasElimCoverage_normal_moments {n : ℕ} (hn : 2 ≤ n) (hT : IsIIDSample T P)
    {μ s : ℝ} (hs : 0 < s) (hlaw : HasLaw (T 0) (gaussianReal μ s.toNNReal) P)
    {w : ℝ} (hw : 0 ≤ w) :
    let a := w / √(s * (1 - (n : ℝ)⁻¹))
    let ρ := -(1 / ((n : ℝ) - 1))
    let p := cdf (gaussianReal 0 1) a - cdf (gaussianReal 0 1) (-a)
    let p₂ := fixedWidthNormalOrthant ρ a a - fixedWidthNormalOrthant ρ (-a) a -
      fixedWidthNormalOrthant ρ a (-a) + fixedWidthNormalOrthant ρ (-a) (-a)
    P[fixedWidthBiasElimCoverage w T n] = p ∧
      Var[fixedWidthBiasElimCoverage w T n; P] =
        p * (1 - p) / n + ((n : ℝ) - 1) / n * (p₂ - p ^ 2) := by
  intro a ρ p p₂
  let d := √(s * (1 - (n : ℝ)⁻¹))
  have hn' : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < d := by
    have : 0 < 1 - (n : ℝ)⁻¹ := by rw [← one_div, sub_pos, div_lt_one hn']; linarith
    exact Real.sqrt_pos.2 (mul_pos hs this)
  have ha : 0 ≤ a := div_nonneg hw hd.le
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun k l => if k = l then 1 else ρ
  let N := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) R
  let X (i : Fin n) (ω : Ω) := widthIndicator w (fixedWidthCoverageResidual T n i ω)
  let Z (i : Fin n) (ω : Ω) := fixedWidthCoverageResidual T n i ω / d
  have hpair (i j : Fin n) (hij : i ≠ j) :
      R.PosSemidef ∧ HasLaw (fun ω => WithLp.toLp 2 ![Z i ω, Z j ω]) N P :=
    gaussian_residual_pair hn hT hs hlaw i j hij
  have he (t : ℝ) : t / d ∈ Icc (-a) a ↔ t ∈ Icc (-w) w := by
    change - (w / d) ≤ t / d ∧ t / d ≤ w / d ↔ -w ≤ t ∧ t ≤ w
    rw [← neg_div, div_le_div_iff_of_pos_right hd, div_le_div_iff_of_pos_right hd]
  have hX (i : Fin n) (ω : Ω) : X i ω = widthIndicator a (Z i ω) := by
    simp only [X, Z, widthIndicator, Set.indicator, he, Pi.one_apply]
  have hXi (i : Fin n) : MemLp (X i) 2 P :=
    MemLp.of_bound ((measurable_widthIndicator w).comp_aemeasurable
      (aeMeasurable_residual hT n i)).aestronglyMeasurable 1
      (ae_of_all _ fun _ => norm_widthIndicator_le_one _ _)
  have hMean (i : Fin n) : P[X i] = p := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨hR, hij⟩ := hpair i j hj.symm
    have hZ : HasLaw (Z i) (gaussianReal 0 1) P :=
      (gaussian_unit_eval hR 0 (by simp [R])).fun_comp hij
    simp_rw [hX i]
    have hInt := hZ.integral_comp (measurable_widthIndicator a).aestronglyMeasurable
    simp only [Function.comp_apply] at hInt
    rw [hInt, widthIndicator,
      integral_indicator_one measurableSet_Icc, stdNormal_Icc_real ha]
  have hProduct (i j : Fin n) (hij : i ≠ j) : P[fun ω => X i ω * X j ω] = p₂ := by
    obtain ⟨hR, hZ⟩ := hpair i j hij
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 ∈ Icc (-a) a ∧ z 1 ∈ Icc (-a) a}
    have hA : MeasurableSet A :=
      ((measurableSet_Icc : MeasurableSet (Icc (-a) a)).preimage (by fun_prop)).inter
        ((measurableSet_Icc : MeasurableSet (Icc (-a) a)).preimage (by fun_prop))
    have hf : Measurable (A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) :=
      measurable_one.indicator hA
    have hEq (ω : Ω) : X i ω * X j ω =
        A.indicator 1 (WithLp.toLp 2 ![Z i ω, Z j ω]) := by
      rw [hX i, hX j]
      have hmem : WithLp.toLp 2 ![Z i ω, Z j ω] ∈ A ↔
          Z i ω ∈ Icc (-a) a ∧ Z j ω ∈ Icc (-a) a := by rfl
      simp only [widthIndicator, Set.indicator, Pi.one_apply, hmem]
      split <;> split <;> simp_all
    simp_rw [hEq]
    have hInt := hZ.integral_comp hf.aestronglyMeasurable
    simp only [Function.comp_apply] at hInt
    rw [hInt, integral_indicator_one hA]
    exact normal_rectangle_eq_orthants ha hR
  have hOff : ∀ i j : Fin n, cov[X i, X j; P] =
      (p₂ - p ^ 2) + (if i = j then p - p₂ else 0) := by
    intro i j
    rw [covariance_eq_sub (hXi i) (hXi j), hMean i, hMean j]
    by_cases hij : i = j
    · subst j
      have hsq (ω : Ω) : X i ω * X i ω = X i ω := by
        simp only [X, widthIndicator, Set.indicator, Pi.one_apply]
        split <;> simp
      simp_rw [Pi.mul_apply, hsq]
      rw [hMean, ite_true]
      ring
    · change P[fun ω => X i ω * X j ω] - p * p = _
      rw [hProduct i j hij, ite_eq_right hij]
      ring
  have hEq := funext (fixedWidth_eq_sum (T := T) w n)
  rw [hEq]
  change (∫ ω, (n : ℝ)⁻¹ * ∑ i, X i ω ∂P) = p ∧
      Var[fun ω => (n : ℝ)⁻¹ * ∑ i, X i ω; P] = _
  constructor
  · rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hXi i).integrable one_le_two)]
    simp only [hMean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · rw [variance_const_mul, variance_fun_sum hXi]
    simp only [hOff, sum_add_distrib, sum_ite_eq, Finset.mem_univ, ite_true, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

end Gaussian

end CausalInference.SimulationPerformance
