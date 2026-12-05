/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.LikelihoodTestsLocal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Upper tails of noncentral chi-squared laws

A shift along one Gaussian coordinate decreases the probability of a centered interval.
Integrating over the remaining coordinates gives the upper tail comparison.

## Main definitions

* `noncentralChiSquaredUpperTail`

## Main results

* `noncentralChiSquared_upperTail_mono`
* `noncentralChiSquaredUpperTail_mono`
* `chiSquared_upperTail_le_noncentral`
* `ParametricFamily.tendsto_rejectionProbability_local_ge_level`

## References

* T. W. Anderson (1955), The integral of a symmetric unimodal function over a symmetric
  convex set and some probability inequalities, Proceedings of the American Mathematical
  Society 6, pages 170 to 176.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal Topology

namespace CausalInference

private theorem stdGaussian_sq_upperTail_mono (s : ℝ) :
    MonotoneOn (fun a : ℝ ↦ gaussianReal 0 1 {x | s < (a + x) ^ 2}) (Ici 0) := by
  intro a ha b hb hab
  change gaussianReal 0 1 {x | s < (a + x) ^ 2} ≤ gaussianReal 0 1 {x | s < (b + x) ^ 2}
  by_cases hs : 0 ≤ s
  swap
  · have hall (u : ℝ) : {x : ℝ | s < (u + x) ^ 2} = univ := by
      ext x
      simp [lt_of_lt_of_le (lt_of_not_ge hs) (sq_nonneg (u + x))]
    rw [hall, hall]
  let c := √s
  have hc : 0 ≤ c := sqrt_nonneg _
  let f := gaussianPDFReal 0 1
  have hf : Continuous f := by unfold f gaussianPDFReal; fun_prop
  let F (u : ℝ) := ∫ x in (0 : ℝ)..u, f x
  have hF (u : ℝ) : HasDerivAt F (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  let H (u : ℝ) := F (c - u) - F (-c - u)
  have hH (u : ℝ) : HasDerivAt H (f (-c - u) - f (c - u)) u := by
    have hd := ((hF (c - u)).comp u ((hasDerivAt_const u c).sub (hasDerivAt_id u))).sub
      ((hF (-c - u)).comp u ((hasDerivAt_const u (-c)).sub (hasDerivAt_id u)))
    convert hd using 1
    · rfl
    · ring
  have hanti : AntitoneOn H (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun u _ ↦ (hH u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hH u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    have hu' : 0 ≤ u := interior_subset hu
    rw [(hH u).deriv, sub_nonpos]
    unfold f gaussianPDFReal
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by positivity)
    simp only [sub_zero, NNReal.coe_one, mul_one]
    nlinarith [mul_nonneg hc hu']
  have htail (u : ℝ) :
      gaussianReal 0 1 {x | s < (u + x) ^ 2} = 1 - ENNReal.ofReal (H u) := by
    have hset : {x : ℝ | s < (u + x) ^ 2} = (Icc (-c - u) (c - u))ᶜ := by
      ext x
      have hsq : c ^ 2 = s := sq_sqrt hs
      simp only [mem_ofPred_eq, mem_compl_iff, mem_Icc, ← not_le, ← hsq, sq_le_sq,
        abs_of_nonneg hc, abs_le]
      constructor
      · intro hn ⟨hl, hr⟩
        exact hn ⟨by linarith, by linarith⟩
      · intro hn ⟨hl, hr⟩
        exact hn ⟨by linarith, by linarith⟩
    rw [hset, measure_compl measurableSet_Icc (measure_ne_top _ _), measure_univ,
      gaussianReal_apply_eq_integral _ one_ne_zero, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show -c - u ≤ c - u by linarith)]
    congr 2
    exact (intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable 0 (c - u)) (hf.intervalIntegrable 0 (-c - u))).symm
  rw [htail, htail]
  exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (hanti ha hb hab)) _

private theorem noncentral_upperTail_sections (k : ℕ) (t : ℝ) (lam : ℝ≥0) :
    noncentralChiSquared (k + 1) lam (Ioi t) =
      ∫⁻ y : Fin k → ℝ, gaussianReal 0 1 {x | t - ∑ i, (y i) ^ 2 < (√lam + x) ^ 2}
        ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) := by
  let G := gaussianReal 0 1
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
  have he : MeasurePreserving e (Measure.pi fun _ : Fin (k + 1) ↦ G)
      (G.prod (Measure.pi fun _ : Fin k ↦ G)) := measurePreserving_piFinSuccAbove _ _
  let m := EuclideanSpace.single (0 : Fin (k + 1)) (√lam)
  let q (p : ℝ × (Fin k → ℝ)) := (√lam + p.1) ^ 2 + ∑ i, (p.2 i) ^ 2
  have hq : Measurable q := by unfold q; fun_prop
  have hmap : noncentralChiSquared (k + 1) lam =
      (G.prod (Measure.pi fun _ : Fin k ↦ G)).map q := by
    unfold noncentralChiSquared multivariateGaussian
    simp only [CFC.sqrt_one, ← matrixCLM_eq_toEuclideanCLM, matrixCLM_one,
      ContinuousLinearMap.id_apply]
    rw [← map_pi_eq_stdGaussian, ← he.symm.map_eq]
    rw [Measure.map_map (g := fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦ ‖z‖ ^ 2)
      (by fun_prop) (by fun_prop),
      Measure.map_map (g := WithLp.toLp 2) (by fun_prop) e.symm.measurable,
      Measure.map_map (by fun_prop) ((PiLp.continuous_toLp 2 _).measurable.comp
        e.symm.measurable)]
    congr 1
    funext p
    change ‖m + WithLp.toLp 2 (e.symm p)‖ ^ 2 = q p
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp [m, q, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [hmap, Measure.map_apply hq measurableSet_Ioi,
    Measure.prod_apply_symm (hq measurableSet_Ioi)]
  refine lintegral_congr fun y ↦ congrArg G ?_
  ext x
  change t < (√lam + x) ^ 2 + ∑ i, (y i) ^ 2 ↔ _
  exact sub_lt_iff_lt_add.symm

/-- At positive degrees of freedom the upper tail increases with the noncentrality. -/
theorem noncentralChiSquared_upperTail_mono (k : ℕ) [NeZero k] (t : ℝ) :
    Monotone (fun lam : ℝ≥0 ↦ noncentralChiSquared k lam (Ioi t)) := by
  cases k with
  | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
  | succ k =>
    intro a b hab
    change noncentralChiSquared (k + 1) a (Ioi t) ≤ noncentralChiSquared (k + 1) b (Ioi t)
    rw [noncentral_upperTail_sections, noncentral_upperTail_sections]
    exact lintegral_mono fun y ↦ stdGaussian_sq_upperTail_mono _ (sqrt_nonneg _)
      (sqrt_nonneg _) (sqrt_le_sqrt (show (a : ℝ) ≤ b from hab))

/-- The upper tail at any natural number of degrees of freedom. At zero degrees of
freedom it is the upper tail of the squared norm of the empty Gaussian vector. -/
noncomputable def noncentralChiSquaredUpperTail (k : ℕ) (t : ℝ) (lam : ℝ≥0) : ℝ≥0∞ :=
  match k with
  | 0 => chiSquared 0 (Ioi t)
  | k + 1 => noncentralChiSquared (k + 1) lam (Ioi t)

/-- Upper tails are nondecreasing in the noncentrality at every degree of freedom. -/
theorem noncentralChiSquaredUpperTail_mono (k : ℕ) (t : ℝ) :
    Monotone (noncentralChiSquaredUpperTail k t) := by
  cases k with
  | zero => exact fun _ _ _ ↦ le_rfl
  | succ k => exact noncentralChiSquared_upperTail_mono (k + 1) t

/-- The central upper tail is bounded above by the noncentral upper tail. -/
theorem chiSquared_upperTail_le_noncentral (k : ℕ) [NeZero k] (t : ℝ) (lam : ℝ≥0) :
    chiSquared k (Ioi t) ≤ noncentralChiSquared k lam (Ioi t) := by
  simpa only [noncentralChiSquared_zero] using
    (noncentralChiSquared_upperTail_mono k t (zero_le : 0 ≤ lam))

namespace ParametricFamily

/-- At every fixed critical value, the local rejection probability converges to an
upper tail at least as large as the limiting level under the null. -/
theorem tendsto_rejectionProbability_local_ge_level
    {S : Type*} [MeasurableSpace S] {p : ℕ} [NeZero p]
    {F : ParametricFamily (Fin p → ℝ) S} [SigmaFinite F.ν] {θ₀ : Fin p → ℝ}
    (hΘ : F.Θ ∈ 𝓝 θ₀) (h : Fin p → ℝ) {A : ∀ n : ℕ, (Fin n → S) → ℝ}
    (hA : TendstoInDistribution A atTop id
      (fun n ↦ (F.localAlternativeSampleLaw (mem_of_mem_nhds hΘ) h n : Measure _))
      (noncentralChiSquared p (quadForm (F.fisherInfoMatrix θ₀) (WithLp.toLp 2 h)).toNNReal))
    (c : ℝ) (α : ℝ≥0∞) (hα : chiSquared p (Ioi c) = α) :
    ∃ β ≥ α, Tendsto
      (fun n ↦ (F.pi n).law (θ₀ + (√(n : ℝ))⁻¹ • h) {x | c < A n x}) atTop (𝓝 β) := by
  exact ⟨_, hα ▸ chiSquared_upperTail_le_noncentral p c _,
    tendsto_rejectionProbability_local hΘ h hA c⟩

end ParametricFamily

end CausalInference
