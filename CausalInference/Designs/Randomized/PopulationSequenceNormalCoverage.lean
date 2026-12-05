/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Designs.Randomized.PopulationSequenceNormalContrast
public import CausalInference.Designs.Randomized.PopulationSequenceSlopes
public import CausalInference.Estimation.ConfidenceInterval
public import Mathlib.Probability.ProductMeasure

/-!
# Conservative Wald intervals under complete randomization

## Main definitions

* `PopulationSequence.NeymanRatioConsistent`: the observable variance estimator divided by
  the conservative population variance converges in design probability to one.
* `PopulationSequence.neymanWaldCoverage`: coverage for the average treatment effect.

## Main results

* `PopulationSequence.le_liminf_neymanWaldCoverage`: asymptotic coverage is at least the
  nominal level under the finite-population Lindeberg condition and ratio consistency.
* `PopulationSequence.neymanRatioConsistent_of_fourth`: fourth-moment conditions sufficient
  for consistency relative to the conservative variance.

## References

* X. Li and P. Ding (2017), General forms of finite population central limit theorems with
  applications to causal inference, Journal of the American Statistical Association 112,
  1759 to 1769.
-/

@[expose] public section

namespace CausalInference.Randomized.PopulationSequence

open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology NNReal

variable (P : PopulationSequence)

/-- Consistency of the sample Neyman variance relative to the conservative population
variance, not relative to the exact variance. -/
def NeymanRatioConsistent : Prop :=
  P.IsDesignConsistent (fun k a => (P.outcomes k).neymanVarEst a / P.neymanUpper k) (fun _ => 1)

/-- The randomization probability that the Wald interval contains the population average
treatment effect. -/
noncomputable def neymanWaldCoverage (z : ℝ) (k : ℕ) : ℝ := by
  classical
  exact (P.design k).prob (fun a => (P.outcomes k).ate ∈
    waldIntervalSE ((P.outcomes k).diffInMeansObs a)
      (Real.sqrt ((P.outcomes k).neymanVarEst a)) z)

private theorem exactNeymanVariance_le_upper (k : ℕ) :
    P.exactNeymanVariance k ≤ P.neymanUpper k := by
  have hN : 1 < Fintype.card (P.Unit k) := by
    have := P.arm_sum k
    have := P.two_le_n1 k
    omega
  exact sub_le_self _ (div_nonneg (popVar_nonneg _ hN) (Nat.cast_nonneg _))

private theorem designProduct_map_eval (k : ℕ) (f : (P.Unit k → Bool) → ℝ) :
    (Measure.infinitePi P.designMeasure).map (fun a => f (a k)) =
      (P.designMeasure k).map f := by
  have hp := measurePreserving_eval_infinitePi P.designMeasure k
  rw [show (fun a : ∀ j, P.Unit j → Bool => f (a k)) = f ∘ Function.eval k from rfl,
    ← Measure.map_map (measurable_of_finite f) hp.measurable, hp.map_eq]

private theorem gaussian_wald_preimage (z : ℝ) :
    (fun x : ℝ => |x| - z) ⁻¹' Iic 0 = Icc (-z) z := by
  ext x
  simp only [mem_preimage, mem_Iic, sub_nonpos, abs_le, mem_Icc]

private theorem gaussian_wald_frontier_null (z : ℝ) (hz : 0 ≤ z) :
    ((gaussianReal 0 1).map (fun x : ℝ => |x| - z)) (frontier (Iic 0)) = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero (α := ℝ≥0))
  apply measure_mono_null (frontier_Iic_subset 0)
  rw [Measure.map_apply (by fun_prop : Measurable fun x : ℝ => |x| - z)
    (measurableSet_singleton 0)]
  apply measure_mono_null (t := {z, -z}) ?_ ((Set.toFinite _).measure_zero _)
  intro x hx
  simp only [mem_preimage, mem_singleton_iff, sub_eq_zero] at hx
  rcases (abs_eq hz).1 hx with hx | hx <;> simp [hx]

private theorem wald_scaled_error_tendsto
    (h : P.HajekLindebergCondition P.contrastVector) (hr : P.NeymanRatioConsistent) (z : ℝ) :
    TendstoInDistribution (fun k a => |P.standardizedDifferenceInMeans k a| -
      z * Real.sqrt ((P.outcomes k).neymanVarEst a / P.neymanUpper k))
      atTop (fun x : ℝ => |x| - z) P.designMeasure (gaussianReal 0 1) := by
  let Q := Measure.infinitePi P.designMeasure
  let X (k : ℕ) (a : ∀ j, P.Unit j → Bool) := P.standardizedDifferenceInMeans k (a k)
  let R (k : ℕ) (a : ∀ j, P.Unit j → Bool) := (P.outcomes k).neymanVarEst (a k) / P.neymanUpper k
  have hfm (k : ℕ) (f : (P.Unit k → Bool) → ℝ) :
      Measurable (fun a : ∀ j, P.Unit j → Bool => f (a k)) :=
    (measurable_of_finite f).comp (measurable_pi_apply k)
  have hx : TendstoInDistribution X atTop id (fun _ => Q) (gaussianReal 0 1) := by
    refine ⟨fun k => (hfm k _).aemeasurable, measurable_id.aemeasurable, ?_⟩
    refine (P.standardized_diffInMeans_tendstoInDistribution h).tendsto.congr fun k => ?_
    exact Subtype.ext (P.designProduct_map_eval k _).symm
  have hp : TendstoInMeasure Q R atTop (fun _ => (1 : ℝ)) := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    refine (hr ε hε).congr fun k => ?_
    simp only [Design.prob_eq_measureReal, Real.norm_eq_abs]
    have hm := measurePreserving_eval_infinitePi P.designMeasure k
    let S : Set (P.Unit k → Bool) :=
      {a | ε ≤ |(P.outcomes k).neymanVarEst a / P.neymanUpper k - 1|}
    change (P.designMeasure k).real S = Q.real (Function.eval k ⁻¹' S)
    rw [measureReal_def, measureReal_def, ← Measure.map_apply hm.measurable
      MeasurableSet.of_discrete, hm.map_eq]
  let g (p : ℝ × ℝ) := |p.1| - z * Real.sqrt p.2
  have hgc : Continuous g := by unfold g; fun_prop
  have hc := hx.continuous_comp_prodMk_of_tendstoInMeasure_const hgc hp
    (fun k => (hfm k (fun a => (P.outcomes k).neymanVarEst a / P.neymanUpper k)).aemeasurable)
  let F (k : ℕ) (a : P.Unit k → Bool) :=
    |P.standardizedDifferenceInMeans k a| -
      z * Real.sqrt ((P.outcomes k).neymanVarEst a / P.neymanUpper k)
  refine ⟨fun k => (measurable_of_finite (F k)).aemeasurable, by fun_prop, ?_⟩
  have hg : (fun x : ℝ => g (id x, 1)) = (fun x : ℝ => |x| - z) := by
    funext x
    simp [g]
  have hl := hc.tendsto
  rw [hg] at hl
  refine hl.congr fun k => ?_
  exact Subtype.ext (P.designProduct_map_eval k (F k))

private theorem scaled_error_prob_tendsto
    (h : P.HajekLindebergCondition P.contrastVector) (hr : P.NeymanRatioConsistent)
    {z α : ℝ} (hz : 0 ≤ z) (hzα : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun k => (P.design k).prob (fun a => |P.standardizedDifferenceInMeans k a| -
      z * Real.sqrt ((P.outcomes k).neymanVarEst a / P.neymanUpper k) ≤ 0))
      atTop (𝓝 (1 - α)) := by
  have hc := P.wald_scaled_error_tendsto h hr z
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hc.tendsto
    (gaussian_wald_frontier_null z hz)
  have hlim : ((gaussianReal 0 1).map (fun x : ℝ => |x| - z) (Iic 0)).toReal = 1 - α := by
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic, gaussian_wald_preimage,
      ← measureReal_def, gaussianReal_real_Icc_neg_self hz hzα]
  simp only [ProbabilityMeasure.coe_mk] at ht
  have hmap : ((gaussianReal 0 1).map (fun x : ℝ => |x| - z)) (Iic 0) ≠ ⊤ := measure_ne_top _ _
  have hreal := (ENNReal.tendsto_toReal hmap).comp ht
  rw [hlim] at hreal
  refine hreal.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [Measure.map_apply_of_aemeasurable (hc.forall_aemeasurable k) measurableSet_Iic,
    Design.prob_eq_measureReal, measureReal_def]
  rfl

private theorem scaled_error_implies_coverage (k : ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hv : 0 < P.exactNeymanVariance k) (a : P.Unit k → Bool)
    (h : |P.standardizedDifferenceInMeans k a| -
      z * Real.sqrt ((P.outcomes k).neymanVarEst a / P.neymanUpper k) ≤ 0) :
    (P.outcomes k).ate ∈ waldIntervalSE ((P.outcomes k).diffInMeansObs a)
      (Real.sqrt ((P.outcomes k).neymanVarEst a)) z := by
  let V := P.exactNeymanVariance k
  let U := P.neymanUpper k
  let W := (P.outcomes k).neymanVarEst a
  have hU := hv.trans_le (P.exactNeymanVariance_le_upper k)
  have hD : |(P.outcomes k).diffInMeansObs a - (P.outcomes k).ate| ≤
      (z * Real.sqrt (W / U)) * Real.sqrt V := by
    rw [standardizedDifferenceInMeans, abs_div, abs_of_pos (Real.sqrt_pos.mpr hv),
      sub_nonpos] at h
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hv)).1 h
  have hS : Real.sqrt V * Real.sqrt (W / U) ≤ Real.sqrt W := by
    calc
      _ ≤ Real.sqrt U * Real.sqrt (W / U) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (P.exactNeymanVariance_le_upper k))
          (Real.sqrt_nonneg _)
      _ = _ := by rw [← Real.sqrt_mul hU.le, mul_div_cancel₀ _ hU.ne']
  have hrad : |(P.outcomes k).diffInMeansObs a - (P.outcomes k).ate| ≤ z * Real.sqrt W :=
    hD.trans (by
    rw [mul_assoc, mul_comm (Real.sqrt (W / U)) (Real.sqrt V)]
    exact mul_le_mul_of_nonneg_left hS hz)
  rw [waldIntervalSE, mem_Icc]
  exact ⟨by linarith [(abs_le.mp hrad).2], by linarith [(abs_le.mp hrad).1]⟩

/-- With ratio consistency for the conservative variance and the normal limit for the contrast,
the limiting lower coverage probability is at least the nominal level. -/
theorem le_liminf_neymanWaldCoverage
    (h : P.HajekLindebergCondition P.contrastVector) (hr : P.NeymanRatioConsistent)
    {z α : ℝ} (hz : 0 < z) (hzα : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    1 - α ≤ Filter.liminf (P.neymanWaldCoverage z) atTop := by
  let q (k : ℕ) := (P.design k).prob (fun a => |P.standardizedDifferenceInMeans k a| -
    z * Real.sqrt ((P.outcomes k).neymanVarEst a / P.neymanUpper k) ≤ 0)
  have ht : Tendsto q atTop (𝓝 (1 - α)) := P.scaled_error_prob_tendsto h hr hz.le hzα
  have hle (k : ℕ) : q k ≤ P.neymanWaldCoverage z k := by
    classical
    unfold q neymanWaldCoverage
    exact (P.design k).prob_mono fun a _ ha =>
      P.scaled_error_implies_coverage k hz.le (P.exactNeymanVariance_pos k (h.1 k)) a ha
  rw [← ht.liminf_eq]
  have hu : IsBoundedUnder (· ≤ ·) atTop (P.neymanWaldCoverage z) := by
    classical
    exact ⟨1, eventually_map.2 (.of_forall fun k => (P.design k).prob_le_one _)⟩
  exact liminf_le_liminf (Eventually.of_forall hle)
    ⟨0, eventually_map.2 (.of_forall fun k => (P.design k).prob_nonneg _)⟩
    hu.isCoboundedUnder_flip

private noncomputable def outcomeSampleVar (z : Bool) (k : ℕ) (a : P.Unit k → Bool) : ℝ :=
  if z then (P.outcomes k).sampleVarTreated a else (P.outcomes k).sampleVarControl a

private theorem sampleVar_eq_armCross (z : Bool) (k : ℕ) (a : P.Unit k → Bool)
    (ha : a ∈ (P.design k).support) :
    P.outcomeSampleVar z k a =
      (P.armSize z k : ℝ) / ((P.armSize z k : ℝ) - 1) *
        P.armCross z (P.armOutcome z) (P.armOutcome z) k a := by
  let n := P.armSize z k
  let B := armInd z a
  let y := P.armOutcome z k
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (P.arm_size_pos z k).ne'
  have hs : ∑ i, B i = (n : ℝ) := P.sum_arm_ind z k ha
  have heq : P.outcomeSampleVar z k a = armSampleVar B n y := by
    have hc := P.design_counts k ha
    cases z
    · simp only [outcomeSampleVar, Bool.false_eq_true, ↓reduceIte,
        PotentialOutcomes.sampleVarControl, hc.2, B, n, y, armSize, armOutcome]
      apply armSampleVar_congr
      intro i hi
      cases hi' : a i <;> simp_all [treatInd, PotentialOutcomes.observed]
    · simp only [outcomeSampleVar, ↓reduceIte, PotentialOutcomes.sampleVarTreated,
        hc.1, B, n, y, armSize, armOutcome]
      apply armSampleVar_congr
      intro i hi
      cases hi' : a i <;> simp_all [treatInd, PotentialOutcomes.observed]
  rw [heq, armSampleVar, sum_mul_sq_sub_armMean B y n hs hn]
  simp only [armCross, armMean, ← pow_two]
  change _ = (n : ℝ) / ((n : ℝ) - 1) *
    (regressionArmMean B n (fun i => y i ^ 2) - regressionArmMean B n y ^ 2)
  unfold regressionArmMean
  field_simp

private theorem population_var_eq_cross_coverage {ι : Type*} [Fintype ι]
    (y : ι → ℝ) (hN : 1 < Fintype.card ι) :
    popVar y = (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) * populationCross y y := by
  have hn : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hN0 : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hN1 : ((Fintype.card ι : ℝ) - 1) ≠ 0 := by linarith
  rw [popVar, sum_sq_sub_popMean y (by omega)]
  simp only [populationCross, popMean, ← pow_two]
  field_simp

private theorem armSize_two_le_coverage (z : Bool) (k : ℕ) : 2 ≤ P.armSize z k := by
  cases z
  · exact P.two_le_n0 k
  · exact P.two_le_n1 k

private theorem armSize_le_card_coverage (z : Bool) (k : ℕ) :
    P.armSize z k ≤ Fintype.card (P.Unit k) := by
  have h := P.arm_sum k
  cases z <;> simp only [armSize, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem variance_factor_control {m N : ℝ} (hm : 2 ≤ m) (hN : m ≤ N) :
    0 ≤ m / (m - 1) ∧ m / (m - 1) ≤ 2 ∧
    |m / (m - 1) - N / (N - 1)| ≤ (m - 1)⁻¹ := by
  have hm1 : 0 < m - 1 := by linarith
  have hN1 : 0 < N - 1 := by linarith
  have hm' : m / (m - 1) = 1 + (m - 1)⁻¹ := by field_simp; ring
  have hN' : N / (N - 1) = 1 + (N - 1)⁻¹ := by field_simp; ring
  have hInv := inv_anti₀ hm1 (show m - 1 ≤ N - 1 by linarith)
  refine ⟨by positivity, (div_le_iff₀ hm1).2 (by linarith), ?_⟩
  rw [hm', hN', add_sub_add_left_eq_sub, abs_of_nonneg (sub_nonneg.mpr hInv)]
  exact sub_le_self _ (inv_nonneg.mpr hN1.le)

private theorem outcomeSampleVar_consistent (z : Bool) (M : ℝ)
    (hM : ∀ k, popMean (fun i => P.armOutcome z k i ^ 4) ≤ M)
    (hn : Tendsto (P.armSize z) atTop atTop) :
    P.IsDesignConsistent (P.outcomeSampleVar z) (fun k => popVar (P.armOutcome z k)) := by
  have hcross := P.arm_cross_consistent z (P.armOutcome z) (P.armOutcome z) M hM hM hn
  let C := 2 * (1 + M)
  have hCt : Tendsto (fun k => C / ((P.armSize z k : ℝ) - 1)) atTop (𝓝 0) := by
    have hd : Tendsto (fun k => (P.armSize z k : ℝ) - 1) atTop atTop := by
      simpa only [sub_eq_add_neg, Function.comp_apply] using tendsto_atTop_add_const_right
        atTop (-1 : ℝ) (tendsto_natCast_atTop_atTop.comp hn)
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hd).const_mul C
  intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun k => (P.design k).prob_nonneg _) ?_
    (hcross (ε / 4) (by positivity))
  filter_upwards [hCt.eventually (gt_mem_nhds (half_pos hε))] with k hk
  apply Design.prob_mono
  intro a ha htail
  let y := P.armOutcome z k
  let c := populationCross y y
  let A := P.armCross z (P.armOutcome z) (P.armOutcome z) k a
  let m : ℝ := P.armSize z k
  let N : ℝ := Fintype.card (P.Unit k)
  have hm : 2 ≤ m := by dsimp only [m]; exact_mod_cast P.armSize_two_le_coverage z k
  have hmN : m ≤ N := by dsimp only [m, N]; exact_mod_cast P.armSize_le_card_coverage z k
  have hN : (1 : ℝ) < N := by linarith
  have hN1 : 0 < N - 1 := by linarith
  have hNnat : 1 < Fintype.card (P.Unit k) := by
    exact_mod_cast (show (1 : ℝ) < Fintype.card (P.Unit k) from hN)
  have hv : popVar y = N / (N - 1) * c := population_var_eq_cross_coverage y hNnat
  have hle : 1 ≤ N / (N - 1) := (le_div_iff₀ hN1).2 (by linarith)
  have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_right (hv ▸ popVar_nonneg y hNnat)
    (lt_of_lt_of_le zero_lt_one hle)
  have hc : c ≤ C := by
    have ht := P.variance_le_of_fourth (P.armOutcome z) hM k
    rw [hv] at ht
    exact (le_mul_of_one_le_left hc0 hle).trans ht
  obtain ⟨hfm, hfm', hfd⟩ := variance_factor_control hm hmN
  have hb :
      |P.outcomeSampleVar z k a - popVar y| ≤ 2 * |A - c| + C / (m - 1) := by
    rw [P.sampleVar_eq_armCross z k a ha, hv]
    change |m / (m - 1) * A - N / (N - 1) * c| ≤ _
    rw [show m / (m - 1) * A - N / (N - 1) * c =
      m / (m - 1) * (A - c) + (m / (m - 1) - N / (N - 1)) * c by ring]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg hfm, abs_of_nonneg hc0]
    rw [show C / (m - 1) = (m - 1)⁻¹ * C from div_eq_inv_mul _ _]
    exact add_le_add (mul_le_mul_of_nonneg_right hfm' (abs_nonneg _))
      (mul_le_mul hfd hc hc0 (inv_nonneg.mpr (by linarith)))
  change ε / 4 ≤ |A - c|
  change ε ≤ |P.outcomeSampleVar z k a - popVar y| at htail
  linarith only [hb, htail, hk]

/-- Bounded fourth moments, growing arms, and a positive lower bound on the conservative
variance times the smaller arm size suffice for Neyman ratio consistency. -/
theorem neymanRatioConsistent_of_fourth (M c : ℝ) (hc : 0 < c)
    (hM : ∀ z k, popMean (fun i => P.armOutcome z k i ^ 4) ≤ M)
    (h1 : Tendsto P.n1 atTop atTop) (h0 : Tendsto P.n0 atTop atTop)
    (hU : ∀ k, c ≤ ((min (P.n1 k) (P.n0 k) : ℕ) : ℝ) * P.neymanUpper k) :
    P.NeymanRatioConsistent := by
  let f (z : Bool) (k : ℕ) (a : P.Unit k → Bool) :=
    P.outcomeSampleVar z k a - popVar (P.armOutcome z k)
  have ht (z : Bool) : Tendsto (P.armSize z) atTop atTop := by
    cases z
    · exact h0
    · exact h1
  have hf (z : Bool) := P.outcomeSampleVar_consistent z M (hM z) (ht z)
  intro ε hε
  have hδ : 0 < ε * c / 2 := by positivity
  refine squeeze_zero (fun k => (P.design k).prob_nonneg _) (fun k => ?_)
    (P.tendsto_prob_or (hf true _ hδ) (hf false _ hδ))
  apply Design.prob_mono
  intro a ha htail
  by_contra! hgood
  change |f true k a| < ε * c / 2 ∧ |f false k a| < ε * c / 2 at hgood
  let m : ℝ := ((min (P.n1 k) (P.n0 k) : ℕ) : ℝ)
  let U := P.neymanUpper k
  have hm : 0 < m := by
    dsimp only [m]
    exact_mod_cast (lt_min (P.arm_size_pos true k) (P.arm_size_pos false k))
  have hUp : 0 < U := pos_of_mul_pos_right (hc.trans_le (hU k)) hm.le
  have hm1 : m ≤ P.n1 k := by dsimp only [m]; exact_mod_cast min_le_left (P.n1 k) (P.n0 k)
  have hm0 : m ≤ P.n0 k := by dsimp only [m]; exact_mod_cast min_le_right (P.n1 k) (P.n0 k)
  have hsub : (P.outcomes k).neymanVarEst a - U =
      f true k a / P.n1 k + f false k a / P.n0 k := by
    obtain ⟨h₁, h₀⟩ := P.design_counts k ha
    have hc0 : Fintype.card (P.Unit k) - P.n1 k = P.n0 k := by simpa only [h₁] using h₀
    simp only [PotentialOutcomes.neymanVarEst, h₁, hc0, U, neymanUpper, f,
      outcomeSampleVar, armOutcome, ↓reduceIte, Bool.false_eq_true,
      PotentialOutcomes.varTreated, PotentialOutcomes.varControl]
    ring
  have hbound :
      m * |(P.outcomes k).neymanVarEst a - U| ≤ |f true k a| + |f false k a| := by
    rw [hsub]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hm.le).trans ?_
    have hb (x t : ℝ) (hmt : m ≤ t) : m * |x / t| ≤ |x| := by
      have ht' := hm.trans_le hmt
      rw [abs_div, abs_of_pos ht', ← mul_div_assoc, div_le_iff₀ ht', mul_comm]
      exact mul_le_mul_of_nonneg_left hmt (abs_nonneg _)
    rw [mul_add]
    exact add_le_add (hb _ _ hm1) (hb _ _ hm0)
  change ε ≤ |(P.outcomes k).neymanVarEst a / U - 1| at htail
  rw [← div_self hUp.ne', ← sub_div, abs_div, abs_of_pos hUp, le_div_iff₀ hUp] at htail
  have ht' := mul_le_mul_of_nonneg_left htail hm.le
  have hlow := mul_le_mul_of_nonneg_left (hU k) hε.le
  nlinarith only [ht', hlow, hbound, hgood.1, hgood.2]

end CausalInference.Randomized.PopulationSequence
