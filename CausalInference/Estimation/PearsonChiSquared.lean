/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.VectorCLT
public import CausalInference.NetworkMetaAnalysis.ComponentCompletionQLaw
public import CausalInference.NetworkMetaRegression.AggregateCountMultinomialKernel
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Pearson's chi-squared statistic under the categorical null

## Main definitions

* `pearsonStatistic` is the sum of the squared cell discrepancies divided by their null counts.
* `pearsonCell` is the centered and standardized indicator vector of one categorical draw.
* `pearsonProjection` projects onto the orthogonal complement of the square root probability vector.

## Main results

* Pearson's statistic for an independent categorical sample with positive null probabilities
  converges in distribution to the chi-squared law with one fewer degree of freedom than cells.

## References

* A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace CausalInference

open EffectMeasure NetworkMetaRegression
open BiasAnalysis.MeasurementError (covMatrix)

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Pearson's statistic for observed counts and null probabilities. -/
noncomputable def pearsonStatistic (p : K → ℝ) (N : ℕ) (n : K → ℕ) : ℝ :=
  ∑ k, ((n k : ℝ) - N * p k) ^ 2 / ((N : ℝ) * p k)

/-- The centered indicator vector of a categorical draw, divided coordinatewise by the
square roots of the cell probabilities. -/
noncomputable def pearsonCell (p : K → ℝ) (x : K) : EuclideanSpace ℝ K :=
  WithLp.toLp 2 fun k => ((if x = k then 1 else 0) - p k) / √(p k)

/-- The orthogonal projection away from the square root probability vector. -/
noncomputable def pearsonProjection (p : K → ℝ) : Matrix K K ℝ :=
  1 - vecMulVec (fun k => √(p k)) (fun k => √(p k))

omit [Fintype K] in
/-- The Pearson projection is symmetric. -/
theorem pearsonProjection_transpose (p : K → ℝ) :
    (pearsonProjection p)ᵀ = pearsonProjection p := by
  simp [pearsonProjection]

/-- The Pearson projection is idempotent on the simplex. -/
theorem pearsonProjection_mul (p : K → ℝ) (hp : IsWeights p) :
    pearsonProjection p * pearsonProjection p = pearsonProjection p := by
  let s : K → ℝ := fun k => √(p k)
  have hs : s ⬝ᵥ s = 1 := by
    simpa only [dotProduct, s, Real.mul_self_sqrt (hp.1 _)] using hp.2
  change (1 - vecMulVec s s) * (1 - vecMulVec s s) = 1 - vecMulVec s s
  rw [sub_mul, one_mul, mul_sub, mul_one, vecMulVec_mul_vecMulVec, hs, one_smul, sub_self,
    sub_zero]

/-- The trace of the Pearson projection is the number of cells minus one. -/
theorem pearsonProjection_trace (p : K → ℝ) (hp : IsWeights p) :
    (pearsonProjection p).trace = ((Fintype.card K - 1 : ℕ) : ℝ) := by
  have hK : 1 ≤ Fintype.card K := by
    by_contra! h
    have hz : Fintype.card K = 0 := by omega
    have hE : IsEmpty K := Fintype.card_eq_zero_iff.mp hz
    exact (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa using hp.2)
  rw [Nat.cast_sub hK, Nat.cast_one, pearsonProjection, trace_sub, trace_one]
  congr 1
  simpa only [Matrix.trace, Matrix.diag, vecMulVec_apply, Real.mul_self_sqrt (hp.1 _)] using hp.2

/-- The squared norm of a projected vector equals the projection quadratic form. -/
theorem pearsonProjection_norm (p : K → ℝ) (hw : IsWeights p)
    (z : EuclideanSpace ℝ K) :
    ‖matrixCLM (pearsonProjection p) z‖ ^ 2 = quadForm (pearsonProjection p) z := by
  rw [← quadForm_one, quadForm, quadForm, one_mulVec, matrixCLM_apply,
    WithLp.ofLp_toLp]
  rw [NetworkMetaAnalysis.mulVec_dotProduct_eq, pearsonProjection_transpose, mulVec_mulVec,
    pearsonProjection_mul p hw]

private theorem pearsonProjection_gaussian_norm (p : K → ℝ) (hw : IsWeights p) :
    (multivariateGaussian 0 (pearsonProjection p)).map (fun z => ‖z‖ ^ 2) =
      chiSquared (Fintype.card K - 1) := by
  have hm := multivariateGaussian_map_matrixCLM (PosSemidef.one (n := K) (R := ℝ))
    0 (pearsonProjection p)
  rw [Matrix.mul_one, pearsonProjection_transpose, pearsonProjection_mul p hw, map_zero] at hm
  have hq := NetworkMetaAnalysis.multivariateGaussian_map_dotProduct
    (PosDef.one (n := K) (R := ℝ)) (pearsonProjection_transpose p)
    (by simpa only [Matrix.mul_one] using pearsonProjection_mul p hw)
    (μ := (0 : K → ℝ)) (mulVec_zero _) (r := Fintype.card K - 1) (by
      simpa only [Matrix.mul_one] using pearsonProjection_trace p hw)
  rw [← hm, Measure.map_map (by fun_prop) (matrixCLM _).continuous.measurable]
  rw [show WithLp.toLp 2 (0 : K → ℝ) = (0 : EuclideanSpace ℝ K) from rfl] at hq
  simpa only [Function.comp_def, pearsonProjection_norm p hw, quadForm] using hq

/-- The squared norm of the normalized sum of standardized indicators equals Pearson's
statistic for the categorical sample. -/
theorem pearsonStatistic_eq_norm_sum (p : K → ℝ) (hp : ∀ k, 0 < p k)
    {N : ℕ} (x : Fin N → K) :
    pearsonStatistic p N (categoryCount x) =
      ‖(√(N : ℝ))⁻¹ • ∑ i, pearsonCell p (x i)‖ ^ 2 := by
  rw [pearsonStatistic, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsum : (∑ i, pearsonCell p (x i)) k =
      ((categoryCount x k : ℝ) - N * p k) / √(p k) := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [pearsonCell, PiLp.toLp_apply, ← Finset.sum_div, sum_sub_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [categoryCount_eq_sum]
  simp only [PiLp.smul_apply, smul_eq_mul, hsum, mul_pow, div_pow,
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt (hp k).le]
  rw [div_eq_mul_inv, _root_.mul_inv_rev, div_eq_mul_inv]
  ring

section Categorical

variable [MeasurableSpace K] [MeasurableSingletonClass K]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → K} {p : K → ℝ}

/-- Under the null, standardized cell indicators have mean zero and covariance equal to
the Pearson projection. -/
theorem pearsonCell_moments (hp : ∀ k, 0 < p k) (hw : IsWeights p)
    (hX : HasLaw X (stratumLaw p) μ) :
    (∫ ω, pearsonCell p (X ω) ∂μ) = 0 ∧
      covMatrix μ (fun k ω => pearsonCell p (X ω) k) = pearsonProjection p := by
  let I (k : K) (ω : Ω) : ℝ := if X ω = k then 1 else 0
  have he (f : K → ℝ) : (∫ ω, f (X ω) ∂μ) = ∑ x, p x * f x := by
    rw [show (fun ω => f (X ω)) = f ∘ X from rfl,
      hX.integral_comp (measurable_of_countable f).aestronglyMeasurable, integral_stratumLaw hw.1]
    rfl
  have hI (k : K) : μ[I k] = p k := by
    simpa [I, mul_ite] using he (fun x => if x = k then 1 else 0)
  have hmem (k : K) : MemLp (I k) 2 μ :=
    hX.memLp_fun_comp (f := fun x => if x = k then 1 else 0) MemLp.of_discrete
  have hv : MemLp (fun ω => pearsonCell p (X ω)) 2 μ :=
    hX.memLp_fun_comp (f := pearsonCell p) MemLp.of_discrete
  constructor
  · ext k
    have hcoord := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm
      (hv.integrable one_le_two)
    change (∫ ω, (I k ω - p k) / √(p k) ∂μ) =
      (∫ ω, pearsonCell p (X ω) ∂μ) k at hcoord
    rw [← hcoord, integral_div, integral_sub (hmem k |>.integrable one_le_two)
      (integrable_const _), hI]
    simp
  · ext j k
    change cov[fun ω => (I j ω - p j) / √(p j), fun ω => (I k ω - p k) / √(p k); μ] = _
    rw [covariance_fun_div_left, covariance_fun_div_right,
      covariance_sub_const_left (hmem j |>.integrable one_le_two),
      covariance_sub_const_right (hmem k |>.integrable one_le_two),
      covariance_eq_sub (hmem j) (hmem k), hI, hI]
    simp only [Pi.mul_apply]
    by_cases h : j = k
    · subst k
      have hsq : (∫ ω, I j ω * I j ω ∂μ) = p j := by
        rw [← hI j]
        exact integral_congr_ae (ae_of_all _ fun ω => by by_cases hh : X ω = j <;> simp [I, hh])
      rw [hsq, pearsonProjection]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.vecMulVec_apply]
      rw [div_div, Real.mul_self_sqrt (hp j).le]
      field_simp [(hp j).ne']
    · have hmul : (∫ ω, I j ω * I k ω ∂μ) = 0 := by
        rw [show (fun ω => I j ω * I k ω) = 0 by
          funext ω
          by_cases hj : X ω = j
          · have hk : X ω ≠ k := fun hk => h (hj.symm.trans hk)
            simp [I, hk]
          · simp [I, hj]]
        simp
      rw [hmul, pearsonProjection]
      simp only [Matrix.sub_apply, Matrix.one_apply_ne h, Matrix.vecMulVec_apply]
      rw [div_div, zero_sub]
      have hj := Real.sq_sqrt (hp j).le
      have hk := Real.sq_sqrt (hp k).le
      apply (div_eq_iff (mul_ne_zero (Real.sqrt_pos.2 (hp k)).ne'
        (Real.sqrt_pos.2 (hp j)).ne')).2
      calc -(p j * p k) = -(√(p j) ^ 2 * √(p k) ^ 2) := by rw [hj, hk]
        _ = _ := by ring

/-- An independent categorical sample satisfies the Gaussian limit for the normalized sum of
standardized indicators. -/
theorem pearsonCellSum_tendstoInDistribution {O : ℕ → Ω → K} (hp : ∀ k, 0 < p k)
    (hw : IsWeights p) (hO : IsIIDSample O μ) (hX : HasLaw (O 0) (stratumLaw p) μ) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      (√(n : ℝ))⁻¹ • ∑ i : Fin n, pearsonCell p (O i ω)) atTop id (fun _ => μ)
      (multivariateGaussian 0 (pearsonProjection p)) := by
  obtain ⟨hm, hcov⟩ := pearsonCell_moments hp hw hX
  have hY : HasLaw id (multivariateGaussian 0 (covMatrix μ
      fun k ω => pearsonCell p (O 0 ω) k)) (multivariateGaussian 0 (pearsonProjection p)) := by
    rw [hcov]
    exact HasLaw.id
  have hclt := hO.tendstoInDistribution_multivariateGaussian
    (measurable_of_countable (pearsonCell p))
    (hX.memLp_fun_comp (f := pearsonCell p) MemLp.of_discrete) hY
  convert hclt using 1
  funext n ω
  rw [sqrt_smul_inv_smul_sub, hm, smul_zero, sub_zero]
  exact congrArg ((√(n : ℝ))⁻¹ • ·)
    (Fin.sum_univ_eq_sum_range (fun i => pearsonCell p (O i ω)) n)

/-- Under a positive categorical null, Pearson's statistic converges to chi-squared with one
fewer degree of freedom than cells. -/
theorem pearsonStatistic_tendsto_chiSquared {O : ℕ → Ω → K} (hp : ∀ k, 0 < p k)
    (hw : IsWeights p) (hO : IsIIDSample O μ) (hX : HasLaw (O 0) (stratumLaw p) μ) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      pearsonStatistic p n (categoryCount fun i : Fin n => O i ω)) atTop id (fun _ => μ)
      (chiSquared (Fintype.card K - 1)) := by
  have hnorm : Continuous (fun z : EuclideanSpace ℝ K => ‖z‖ ^ 2) := by fun_prop
  have h := (pearsonCellSum_tendstoInDistribution hp hw hO hX).continuous_comp hnorm
  have hY : HasLaw (fun z : EuclideanSpace ℝ K => ‖z‖ ^ 2)
      (chiSquared (Fintype.card K - 1)) (multivariateGaussian 0 (pearsonProjection p)) :=
    ⟨hnorm.measurable.aemeasurable, pearsonProjection_gaussian_norm p hw⟩
  have hc := h.of_hasLaw hY HasLaw.id
  exact hc.congr (fun n => ae_of_all _ fun ω =>
    (pearsonStatistic_eq_norm_sum p hp (fun i : Fin n => O i ω)).symm) (ae_eq_refl _)

omit [DecidableEq K] [MeasurableSingletonClass K] in
/-- The coordinate observations on the countable categorical product form an i.i.d. sample. -/
theorem pearson_categorical_iid (hw : IsWeights p) :
    letI := isProbabilityMeasure_stratumLaw hw
    IsIIDSample (fun (i : ℕ) (ω : ℕ → K) => ω i)
      (Measure.infinitePi fun _ => stratumLaw p) := by
  have hprob := isProbabilityMeasure_stratumLaw hw
  have h (i : ℕ) : HasLaw (fun ω : ℕ → K => ω i) (stratumLaw p)
      (Measure.infinitePi fun _ : ℕ => stratumLaw p) :=
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  exact ⟨iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id,
    fun i => (h i).identDistrib (h 0)⟩

end Categorical

end CausalInference
