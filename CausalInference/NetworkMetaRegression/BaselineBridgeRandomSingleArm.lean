/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.BaselineBridgeRandom
public import CausalInference.NetworkMetaAnalysis.ThresholdBayesDesignConditioning

/-!
# A Gaussian baseline bridge for one disconnected arm

## Main results

* `baseline_bridge_single_arm_posterior`: the joint baseline and treatment effect posterior.
* `baseline_bridge_single_arm_marginals`: the two marginal Gaussian laws.
* `baseline_bridge_single_arm_flat_limit`: their weak limits under a vague treatment prior.
* `baseline_bridge_single_arm_variance_floor`: the limiting effect variance cannot be below
  the predictive baseline variance and tends to that floor as measurement noise vanishes.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open Matrix MeasureTheory ProbabilityTheory NetworkMetaAnalysis Filter
open scoped Matrix Topology

local notation "BridgeMat[" m ", " n "]" => Matrix (Fin m) (Fin n) ℝ

private theorem baseline_bridge_single_arm_parameters {s V v : ℝ}
    (hs : 0 < s) (hV : 0 < V) (hv : 0 < v) (m c : ℝ) :
    let X : BridgeMat[1, 2] := !![1, 1]
    let W : BridgeMat[1, 1] := diagonal ![v]
    let S : BridgeMat[2, 2] := diagonal ![s, V]
    let D := s + V + v
    let C : BridgeMat[2, 2] := !![s - s ^ 2 / D, -(s * V) / D;
      -(s * V) / D, V * (s + v) / D]
    penalizedEstimate X W S⁻¹ ![m, 0] ![c] =
      ![m + s / D * (c - m), V / D * (c - m)] ∧
      (designPrecision X W S)⁻¹ = C ∧ C.PosSemidef := by
  dsimp only
  let X : BridgeMat[1, 2] := !![1, 1]
  let W : BridgeMat[1, 1] := diagonal ![v]
  let S : BridgeMat[2, 2] := diagonal ![s, V]
  let D := s + V + v
  let B : BridgeMat[2, 1] := !![s / D; V / D]
  have hD : 0 < D := by dsimp [D]; positivity
  have hW : W.PosDef := PosDef.diagonal fun i => by fin_cases i; exact hv
  have hS : S.PosDef := PosDef.diagonal fun i => by fin_cases i <;> assumption
  have hA := posDef_gram_add (X := X) hW hS.inv
  have hdet := (isUnit_iff_isUnit_det _).1 hA.isUnit
  obtain ⟨hN, hC⟩ := design_conditioning_matrices_of_posDef (X := X) hW hS
  have hcross : X * S = !![s, V] := by
    ext i j
    fin_cases i
    fin_cases j <;> simp [X, S, Matrix.mul_apply, Matrix.diagonal_apply]
  have hobs : designObservedCov X W S = !![D] := by
    rw [designObservedCov, hcross]
    ext i j
    fin_cases i
    fin_cases j
    simp [W, X, D, vecHead, vecTail, Function.swap]
  have hB : penalizedMatrix X W S⁻¹ = B := by
    rw [hobs, hcross] at hN
    have he (i : Fin 2) : D * penalizedMatrix X W S⁻¹ i 0 = (!![s, V] : BridgeMat[1, 2]) 0 i := by
      have hi := congrArg (fun A : BridgeMat[1, 2] => A 0 i) hN
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply] at hi
      exact hi
    ext i j
    rw [show j = 0 from Subsingleton.elim _ _]
    have hi := he i
    fin_cases i
    · change penalizedMatrix X W S⁻¹ 0 0 = s / D
      apply (eq_div_iff hD.ne').2
      rw [mul_comm]
      exact hi
    · change penalizedMatrix X W S⁻¹ 1 0 = V / D
      apply (eq_div_iff hD.ne').2
      rw [mul_comm]
      exact hi
  have hmean : penalizedEstimate X W S⁻¹ ![m, 0] ![c] =
      ![m + s / D * (c - m), V / D * (c - m)] := by
    have he := design_block_mean_eq (m0 := (![m, 0] : Fin 2 → ℝ)) hdet ![c]
    rw [hB] at he
    apply WithLp.toLp_injective 2
    rw [← he, matrixCLM_apply]
    ext i
    fin_cases i <;> simp [B, X, vecHead, mul_comm]
  have hcov : (designPrecision X W S)⁻¹ =
      !![s - s ^ 2 / D, -(s * V) / D; -(s * V) / D, V * (s + v) / D] := by
    rw [← hC, gaussianCondCov, Matrix.mul_assoc, hN, hcross, hB]
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> simp [B, S]
    all_goals field_simp [hD.ne']
    simp [D]
    ring
  exact ⟨hmean, hcov, hcov ▸ hA.inv.posSemidef⟩

/-- A single noisy sum of a baseline and effect produces the stated bivariate posterior
under independent normal priors of variances `s` and `V`. -/
theorem baseline_bridge_single_arm_posterior {s V v : ℝ}
    (hs : 0 < s) (hV : 0 < V) (hv : 0 < v) (m c : ℝ) :
    let D := s + V + v
    posteriorKernel (!![1, 1] : BridgeMat[1, 2]) (diagonal ![v]) (diagonal ![s, V])
      ![m, 0] ![c] =
      (multivariateGaussian (WithLp.toLp 2 ![m + s / D * (c - m), V / D * (c - m)])
        !![s - s ^ 2 / D, -(s * V) / D; -(s * V) / D, V * (s + v) / D]).map
        WithLp.ofLp := by
  obtain ⟨hm, hc, _⟩ := baseline_bridge_single_arm_parameters hs hV hv m c
  dsimp only
  rw [posteriorKernel_eq_multivariateGaussian, hm, hc]

/-- The marginal laws are obtained by projecting the joint normal posterior. -/
theorem baseline_bridge_single_arm_marginals {s V v : ℝ}
    (hs : 0 < s) (hV : 0 < V) (hv : 0 < v) (m c : ℝ) :
    let D := s + V + v
    let post := posteriorKernel (!![1, 1] : BridgeMat[1, 2]) (diagonal ![v])
      (diagonal ![s, V]) ![m, 0] ![c]
    post.map (fun x => x 0) = gaussianReal (m + s / D * (c - m)) (s - s ^ 2 / D).toNNReal ∧
      post.map (fun x => x 1) = gaussianReal (V / D * (c - m)) (V * (s + v) / D).toNNReal := by
  obtain ⟨_, _, hC⟩ := baseline_bridge_single_arm_parameters hs hV hv m c
  dsimp only
  rw [baseline_bridge_single_arm_posterior hs hV hv]
  constructor <;> rw [Measure.map_map (by fun_prop) (by fun_prop)]
  · exact (measurePreserving_eval_multivariateGaussian hC (i := 0)).map_eq
  · exact (measurePreserving_eval_multivariateGaussian hC (i := 1)).map_eq

private theorem baseline_bridge_single_arm_gain_limits (s v : ℝ) :
    Tendsto (fun V : ℝ => (s + V + v)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun V : ℝ => V / (s + V + v)) atTop (𝓝 1) := by
  have hD : Tendsto (fun V : ℝ => s + V + v) atTop atTop := by
    simpa only [id_eq, add_comm s, add_assoc] using
      tendsto_atTop_add_const_right atTop (s + v) tendsto_id
  have h0 : Tendsto (fun V : ℝ => (s + V + v)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hD
  refine ⟨h0, ?_⟩
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (h0.const_mul (s + v))
  simp only [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [hD.eventually_gt_atTop 0] with V hV
  have hV' : (s + V + v) ≠ 0 := ne_of_gt hV
  field_simp
  ring

/-- In the vague effect prior limit the baseline marginal returns to its prior and the
effect marginal has mean `c - m` and variance `s + v`. -/
theorem baseline_bridge_single_arm_flat_limit (s v m c : ℝ) :
    Tendsto (fun V : ℝ => baselineBridgeGaussianProbability
      (m + s / (s + V + v) * (c - m)) (s - s ^ 2 / (s + V + v))) atTop
        (𝓝 (baselineBridgeGaussianProbability m s)) ∧
    Tendsto (fun V : ℝ => baselineBridgeGaussianProbability
      (V / (s + V + v) * (c - m)) (V * (s + v) / (s + V + v))) atTop
        (𝓝 (baselineBridgeGaussianProbability (c - m) (s + v))) := by
  obtain ⟨h0, h1⟩ := baseline_bridge_single_arm_gain_limits s v
  have hb : Tendsto (fun V : ℝ => (m + s / (s + V + v) * (c - m), s - s ^ 2 / (s + V + v)))
      atTop (𝓝 (m, s)) := by
    simpa only [div_eq_mul_inv, mul_zero, zero_mul, add_zero, sub_zero] using
      (((h0.const_mul s).mul_const (c - m)).const_add m).prodMk_nhds
        ((tendsto_const_nhds (x := s)).sub (h0.const_mul (s ^ 2)))
  have he : Tendsto (fun V : ℝ => (V / (s + V + v) * (c - m), V * (s + v) / (s + V + v)))
      atTop (𝓝 (c - m, s + v)) := by
    have eq (V : ℝ) : V * (s + v) / (s + V + v) = V / (s + V + v) * (s + v) := by
      ring
    simpa only [eq, one_mul] using (h1.mul_const (c - m)).prodMk_nhds (h1.mul_const (s + v))
  exact ⟨Tendsto.comp baseline_bridge_gaussian_probability_continuous.continuousAt hb,
    Tendsto.comp baseline_bridge_gaussian_probability_continuous.continuousAt he⟩

/-- The vague prior effect variance is at least the baseline variance for nonnegative noise,
and converges to it as the noise variance tends to zero from above. -/
theorem baseline_bridge_single_arm_variance_floor (s : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    s ≤ s + v ∧ Tendsto (fun u : ℝ => s + u) (𝓝[>] 0) (𝓝 s) :=
  ⟨le_add_of_nonneg_right hv,
    by
      have h : Continuous (fun u : ℝ => s + u) := by fun_prop
      have ht : Tendsto (fun u : ℝ => s + u) (𝓝[>] 0) (𝓝 (s + 0)) :=
        h.continuousWithinAt
      simpa only [add_zero] using ht⟩

end CausalInference.NetworkMetaRegression
