/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.BaselineBridgeRandom

/-!
# Several Gaussian baseline anchors

## Main results

* `baseline_bridge_several_arm_effect_variance_limit`: the effect variance with independent
  Gaussian baseline priors and a vague effect prior.
* `baseline_bridge_several_arm_exact_data_limit`: the variance limit without measurement noise.
* `baseline_bridge_product_average_variance` and `baseline_bridge_joint_average_variance`:
  variance of the baseline average under two different prior laws.
* `baseline_bridge_average_variance_comparison`: their ordering and equality cases.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory MetaAnalysis Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

/-- For independent normal baseline priors of mean `m` and variance `s`, integrating them
out of one cell estimate per study gives the common effect likelihood for the centered data,
with variance `s + v`. In the vague effect prior limit the effect variance is `(s + v) / r`. -/
theorem baseline_bridge_several_arm_effect_variance_limit {r : ℕ} (hr : 0 < r)
    {s v : ℝ} (hs : 0 < s) (hv : 0 ≤ v) (m : ℝ) (y : Fin r → ℝ) :
    Tendsto (fun V : ℝ => Var[id; normalizedPosterior (gaussianReal 0 V.toNNReal)
      (fun g => ENNReal.ofReal (commonEffectLikelihood (fun _ => s + v) g
        (fun i => y i - m)))]) atTop (𝓝 ((s + v) / (r : ℝ))) := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hp : 0 < s + v := add_pos_of_pos_of_nonneg hs hv
  have hvar (V : ℝ) (hV : 0 < V) :
      Var[id; normalizedPosterior (gaussianReal 0 V.toNNReal)
        (fun g => ENNReal.ofReal (commonEffectLikelihood (fun _ => s + v) g
          (fun i => y i - m)))] = posteriorVariance V (fun _ : Fin r => s + v) := by
    have he := (posterior_commonEffectLikelihood (θ0 := 0) hV
      (s := fun _ : Fin r => s + v) (fun _ => hp) (fun i => y i - m)).2.2
    rw [normalizedPosterior, he, variance_id_gaussianReal, Real.coe_toNNReal _ (by
      exact (posteriorVariance_pos hV (fun _ : Fin r => hp)).le)]
  have hW : ∑ i, ivWeight (fun _ : Fin r => s + v) i = (r : ℝ) / (s + v) := by
    simp [ivWeight, nsmul_eq_mul, div_eq_mul_inv]
  have hlim : Tendsto (fun V => posteriorVariance V (fun _ : Fin r => s + v))
      atTop (𝓝 ((s + v) / (r : ℝ))) := by
    simpa only [hW, one_div, inv_div] using
      tendsto_posteriorVariance_atTop (fun _ : Fin r => hp)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV using (hvar V hV).symm

/-- Taking the common observation variance to zero gives effect variance `s / r`. -/
theorem baseline_bridge_several_arm_exact_data_limit {r : ℕ} (hr : 0 < r) (s : ℝ) :
    Tendsto (fun v : ℝ => (s + v) / (r : ℝ)) (𝓝[>] 0) (𝓝 (s / (r : ℝ))) := by
  have h : Continuous (fun v : ℝ => s + v) := by fun_prop
  have ht : Tendsto (fun v : ℝ => s + v) (𝓝[>] 0) (𝓝 (s + 0)) := h.continuousWithinAt
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hdiv := ht.div (tendsto_const_nhds (x := (r : ℝ))) hr'
  change Tendsto (fun v : ℝ => (s + v) / (r : ℝ)) _ _ at hdiv
  simpa only [add_zero] using hdiv

private theorem baseline_bridge_average_memLp (r : ℕ) (m : ℝ) (q : ℝ≥0) :
    MemLp (fun x : Fin r → ℝ => (r : ℝ)⁻¹ * ∑ i, x i) 2
      (Measure.pi fun _ : Fin r => gaussianReal m q) :=
  (memLp_finsetSum _ fun i _ => (memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin r => gaussianReal m q) i)).const_mul _

private theorem baseline_bridge_average_variance {r : ℕ} (hr : 0 < r) (m : ℝ) (q : ℝ≥0) :
    Var[fun x : Fin r → ℝ => (r : ℝ)⁻¹ * ∑ i, x i;
      Measure.pi fun _ : Fin r => gaussianReal m q] = (q : ℝ) / (r : ℝ) := by
  have he : (fun x : Fin r → ℝ => ∑ i, x i) = ∑ i, fun x : Fin r → ℝ => x i := by
    funext x
    simp only [Finset.sum_apply]
  rw [variance_const_mul, he]
  rw [variance_sum_pi (μ := fun _ : Fin r => gaussianReal m q)
    (X := fun _ : Fin r => fun x : ℝ => x) (fun _ => memLp_id_gaussianReal 2)]
  have h : Var[fun x : ℝ => x; gaussianReal m q] = (q : ℝ) := variance_id_gaussianReal
  simp only [h, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

/-- With independent copies of the one-study predictive law, the average has variance
`(t + w) / r`. -/
theorem baseline_bridge_product_average_variance {r : ℕ} (hr : 0 < r) (m : ℝ) (t w : ℝ≥0) :
    Var[fun x : Fin r → ℝ => (r : ℝ)⁻¹ * ∑ i, x i;
      Measure.pi fun _ : Fin r => gaussianReal m (t + w)] = ((t : ℝ) + w) / (r : ℝ) :=
  baseline_bridge_average_variance hr m (t + w)

/-- Under the joint predictive law, one common Gaussian mean of variance `w` is added to
independent centered Gaussian deviations of variance `t`. The baseline average therefore
has variance `t / r + w`. -/
theorem baseline_bridge_joint_average_variance {r : ℕ} (hr : 0 < r) (m : ℝ) (t w : ℝ≥0) :
    Var[fun p : ℝ × (Fin r → ℝ) => (r : ℝ)⁻¹ * ∑ i, (p.1 + p.2 i);
      (gaussianReal m w).prod (Measure.pi fun _ : Fin r => gaussianReal 0 t)] =
      (t : ℝ) / (r : ℝ) + w := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have he (p : ℝ × (Fin r → ℝ)) :
      (r : ℝ)⁻¹ * (∑ i, (p.1 + p.2 i)) = p.1 + (r : ℝ)⁻¹ * ∑ i, p.2 i := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hr', one_mul]
  simp_rw [he]
  rw [variance_add_prod (X := fun x : ℝ => x) (μ := gaussianReal m w)
    (memLp_id_gaussianReal 2) (baseline_bridge_average_memLp r 0 t)]
  change Var[id; gaussianReal m w] + _ = _
  rw [variance_id_gaussianReal, baseline_bridge_average_variance hr, add_comm]

/-- The independent predictive prior has no larger variance for the average. Equality holds
exactly for one baseline or zero common mean variance. -/
theorem baseline_bridge_average_variance_comparison {r : ℕ} (hr : 0 < r) (t w : ℝ≥0) :
    ((t : ℝ) + w) / (r : ℝ) ≤ (t : ℝ) / (r : ℝ) + w ∧
      (((t : ℝ) + w) / (r : ℝ) = (t : ℝ) / (r : ℝ) + w ↔ r = 1 ∨ w = 0) := by
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h : (t : ℝ) / (r : ℝ) + w - ((t : ℝ) + w) / (r : ℝ) =
      w * ((r : ℝ) - 1) / (r : ℝ) := by field_simp; ring
  constructor
  · apply sub_nonneg.mp
    rw [h]
    exact div_nonneg (mul_nonneg w.coe_nonneg (sub_nonneg.2 hr1)) hr0.le
  · rw [eq_comm, ← sub_eq_zero, h, div_eq_zero_iff, mul_eq_zero,
      sub_eq_zero, or_iff_left hr0.ne', or_comm]
    norm_cast

end CausalInference.NetworkMetaRegression
