/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Designs.Randomized.PopulationSequenceNormalCoupling
public import CausalInference.Designs.Randomized.PopulationSequenceMoments
public import CausalInference.Estimation.TriangularArrayLimit
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# The central limit theorem for simple random sampling

## Main definitions

* `PopulationSequence.treatedMeanVariance`: the variance of the treated sample mean.
* `PopulationSequence.HajekLindebergCondition` and `PopulationSequence.HajekMaxCondition`:
  the truncated squared-mass condition and the maximal-deviation condition.

## Main results

* `PopulationSequence.standardized_treated_mean_tendstoInDistribution`: the central limit
  theorem using the truncated squared-mass condition.
* `PopulationSequence.standardized_treated_mean_tendstoInDistribution_of_max`:
  the same limit under the maximal-deviation condition.

## References

* J. Hájek (1960), Limiting distributions in simple random sampling from a finite population,
  Publications of the Mathematical Institute of the Hungarian Academy of Sciences 5, 361 to 374.
* X. Li and P. Ding (2017), General forms of finite population central limit theorems with
  applications to causal inference, Journal of the American Statistical Association 112,
  1759 to 1769.
-/

@[expose] public section

namespace CausalInference.Randomized

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

private theorem bernoulli_measure_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (bernoulliDesign (ι := ι) p hp hp').allocationMeasure =
      Measure.pi (fun _ : ι => bernoulliMeasure true false ⟨p, hp, hp'⟩) := by
  apply Measure.ext_of_singleton
  intro a
  rw [Design.allocationMeasure_singleton, Measure.pi_singleton,
    (bernoulliDesign p hp hp').mass_of_mem (show a ∈ univ from mem_univ a)]
  change ENNReal.ofReal (∏ i, if a i then p else 1 - p) = _
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => by split_ifs <;> linarith)]
  refine prod_congr rfl fun i _ => ?_
  cases a i <;> simp [unitInterval.toNNReal, unitInterval.symm, ENNReal.ofReal_eq_coe_nnreal,
    hp, sub_nonneg.mpr hp'] <;> rfl

private theorem bernoulli_integral_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (i : ι) (f : Bool → ℝ) :
    (∫ a, f (a i) ∂(bernoulliDesign p hp hp').allocationMeasure) =
      p * f true + (1 - p) * f false := by
  rw [bernoulli_measure_eq_pi p hp hp']
  have h := measurePreserving_eval (fun _ : ι =>
    bernoulliMeasure true false ⟨p, hp, hp'⟩) i
  calc
    _ = ∫ b, f b ∂((Measure.pi fun _ : ι =>
        bernoulliMeasure true false ⟨p, hp, hp'⟩).map (Function.eval i)) :=
      (integral_map h.measurable.aemeasurable (measurable_of_finite f).aestronglyMeasurable).symm
    _ = ∫ b, f b ∂bernoulliMeasure true false ⟨p, hp, hp'⟩ := by rw [h.map_eq]
    _ = _ := by
      simpa only [smul_eq_mul] using integral_bernoulliMeasure true false ⟨p, hp, hp'⟩ f

namespace PopulationSequence

variable (P : PopulationSequence)

/-- The design variance of the treated mean of a fixed vector sampled without replacement. -/
noncomputable def treatedMeanVariance (v : ∀ k, P.Unit k → ℝ) (k : ℕ) : ℝ :=
  popVar (v k) * ((P.n1 k : ℝ)⁻¹ - (Fintype.card (P.Unit k) : ℝ)⁻¹)

/-- The finite-population formula equals the variance of the treated arm statistic. -/
theorem treated_mean_variance_eq (v : ∀ k, P.Unit k → ℝ) (k : ℕ) :
    (P.design k).variance (P.armMean true v k) = P.treatedMeanVariance v k :=
  variance_treated_regressionArmMean (v k) (P.arm_sum k)
    (P.arm_size_pos true k) (P.arm_size_pos false k)

/-- The standardized treated mean, using its design standard deviation. -/
noncomputable def standardizedTreatedMean (v : ∀ k, P.Unit k → ℝ) (k : ℕ)
    (a : P.Unit k → Bool) : ℝ :=
  (P.armMean true v k a - popMean (v k)) / Real.sqrt (P.treatedMeanVariance v k)

/-- The maximal squared deviation, divided by the smaller arm size and population variance,
tends to zero. Positive population variances are required at every index. -/
def HajekMaxCondition (v : ∀ k, P.Unit k → ℝ) : Prop :=
  (∀ k, 0 < popVar (v k)) ∧
    Tendsto (fun k => sSup (Set.range (fun i : P.Unit k => (v k i - popMean (v k)) ^ 2)) /
      (((min (P.n1 k) (P.n0 k) : ℕ) : ℝ) * popVar (v k))) atTop (𝓝 0)

/-- Both arms diverge and the fraction of centered squared mass at deviations larger than
any fixed positive multiple of the design standard deviation of the treated total tends to
zero. Positive population variances are required at every index. -/
def HajekLindebergCondition (v : ∀ k, P.Unit k → ℝ) : Prop :=
  (∀ k, 0 < popVar (v k)) ∧ Tendsto P.n1 atTop atTop ∧ Tendsto P.n0 atTop atTop ∧
    ∀ ε > (0 : ℝ), Tendsto (fun k =>
      (∑ i with ε * ((P.n1 k : ℝ) * Real.sqrt (P.treatedMeanVariance v k)) <
        |v k i - popMean (v k)|, (v k i - popMean (v k)) ^ 2) /
      (∑ i, (v k i - popMean (v k)) ^ 2)) atTop (𝓝 0)

private theorem centered_sum_zero (v : ∀ k, P.Unit k → ℝ) (k : ℕ) :
    ∑ i, (v k i - popMean (v k)) = 0 := by
  have h := P.arm_sum k
  have h1 := P.two_le_n1 k
  have hn : (Fintype.card (P.Unit k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [popMean, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

private theorem card_gt_one_normal (k : ℕ) : 1 < Fintype.card (P.Unit k) := by
  have := P.arm_sum k
  have := P.two_le_n1 k
  have := P.two_le_n0 k
  omega

private noncomputable def samplingFraction (k : ℕ) : ℝ :=
  (P.n1 k : ℝ) / Fintype.card (P.Unit k)

private theorem samplingFraction_pos (k : ℕ) : 0 < P.samplingFraction k := by
  refine div_pos (by exact_mod_cast P.arm_size_pos true k) ?_
  exact_mod_cast (Nat.zero_lt_of_lt (P.card_gt_one_normal k))

private theorem samplingFraction_lt_one (k : ℕ) : P.samplingFraction k < 1 := by
  have h := P.arm_sum k
  have h0 := P.two_le_n0 k
  have hn : (0 : ℝ) < Fintype.card (P.Unit k) := by exact_mod_cast (by omega : 0 < _)
  exact (div_lt_one hn).2 (by exact_mod_cast (by omega : P.n1 k < Fintype.card (P.Unit k)))

private noncomputable def bernoulliRow (k : ℕ) : Design (P.Unit k) :=
  bernoulliDesign (P.samplingFraction k) (P.samplingFraction_pos k).le
    (P.samplingFraction_lt_one k).le

private noncomputable def sumSD (v : ∀ k, P.Unit k → ℝ) (k : ℕ) : ℝ :=
  (P.n1 k : ℝ) * Real.sqrt (P.treatedMeanVariance v k)

private theorem sumSD_sq (v : ∀ k, P.Unit k → ℝ) (k : ℕ) :
    P.sumSD v k ^ 2 = (P.n1 k : ℝ) * (1 - P.samplingFraction k) * popVar (v k) := by
  have hn : (P.n1 k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (P.arm_size_pos true k).ne'
  have hN : (Fintype.card (P.Unit k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (by have := P.card_gt_one_normal k; omega)
  have hvar : 0 ≤ P.treatedMeanVariance v k := by
    rw [← P.treated_mean_variance_eq]
    exact Design.variance_nonneg _ _
  rw [sumSD, mul_pow, Real.sq_sqrt hvar, treatedMeanVariance, samplingFraction]
  field_simp

private theorem sumSD_pos (v : ∀ k, P.Unit k → ℝ) (hv : ∀ k, 0 < popVar (v k)) (k : ℕ) :
    0 < P.sumSD v k := by
  have hn : (0 : ℝ) < P.n1 k := by exact_mod_cast P.arm_size_pos true k
  have hpos : 0 < P.sumSD v k ^ 2 := by
    rw [P.sumSD_sq v]
    exact mul_pos (mul_pos hn (sub_pos.mpr (P.samplingFraction_lt_one k))) (hv k)
  have hnon : 0 ≤ P.sumSD v k := by unfold sumSD; positivity
  exact lt_of_le_of_ne hnon (fun he => by simp [← he] at hpos)

private theorem bernoulli_scaled_abs_le (b : Bool) (x p s : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hs : 0 < s) :
    |((if b then (1 : ℝ) else 0) - p) * x / s| ≤ |x| / s := by
  have hb : |(if b then (1 : ℝ) else 0) - p| ≤ 1 := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_le] <;> constructor <;> linarith
  rw [abs_div, abs_mul, abs_of_pos hs]
  exact div_le_div_of_nonneg_right
    (by simpa using mul_le_mul_of_nonneg_right hb (abs_nonneg x)) hs.le

private theorem truncated_sq_le (u x s ε : ℝ) (hs : 0 < s) (h : |u| ≤ |x| / s) :
    {r : ℝ | ε < |r|}.indicator (fun r => r ^ 2) u ≤
      if ε * s < |x| then u ^ 2 else 0 := by
  by_cases hx : ε * s < |x|
  · rw [ite_eq_left hx]
    exact Set.indicator_le_self' (fun _ _ => sq_nonneg _) _
  · rw [ite_eq_right hx, Set.indicator_of_notMem]
    exact not_lt.mpr (h.trans ((div_le_iff₀ hs).2 (not_lt.mp hx)))

private theorem truncated_row_le {ι Ω : Type*} [Fintype ι] [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (y : ι → Ω → ℝ)
    (x : ι → ℝ) (s ε C : ℝ) (hs : 0 < s)
    (hy : ∀ i a, |y i a| ≤ |x i| / s) (hC : ∀ i, ∫ a, y i a ^ 2 ∂μ = C * x i ^ 2)
    (hx : 0 < ∑ i, x i ^ 2) (hr : ∑ i, ∫ a, y i a ^ 2 ∂μ ≤ 1) :
    (∑ i, ∫ a, {r : ℝ | ε < |r|}.indicator (fun r => r ^ 2) (y i a) ∂μ) ≤
      (∑ i with ε * s < |x i|, x i ^ 2) / (∑ i, x i ^ 2) := by
  classical
  let S : Finset ι := {i | ε * s < |x i|}
  calc
    _ ≤ ∑ i, ∫ a, if ε * s < |x i| then y i a ^ 2 else 0 ∂μ :=
      sum_le_sum fun i _ => integral_mono Integrable.of_finite Integrable.of_finite
        (fun a => truncated_sq_le _ _ _ _ hs (hy i a))
    _ = ∑ i ∈ S, ∫ a, y i a ^ 2 ∂μ := by
      rw [sum_filter]
      exact sum_congr rfl fun i _ => by by_cases hi : ε * s < |x i| <;> simp [hi]
    _ = ((∑ i ∈ S, x i ^ 2) / (∑ i, x i ^ 2)) * (∑ i, ∫ a, y i a ^ 2 ∂μ) := by
      simp only [hC, ← mul_sum]
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hr

private theorem bernoulli_centered_sum_tendsto (v : ∀ k, P.Unit k → ℝ)
    (h : P.HajekLindebergCondition v) :
    TendstoInDistribution
      (fun k a => allocationTotal (fun i => v k i - popMean (v k)) a / P.sumSD v k)
      atTop id (fun k => (P.bernoulliRow k).allocationMeasure) (gaussianReal 0 1) := by
  obtain ⟨hv, h1, _, hL⟩ := h
  let N (k : ℕ) := Fintype.card (P.Unit k)
  let e (k : ℕ) := (Fintype.equivFin (P.Unit k)).symm
  let x (k : ℕ) (i : P.Unit k) := v k i - popMean (v k)
  let X (k : ℕ) (i : P.Unit k) (b : Bool) : ℝ :=
    ((if b then 1 else 0) - P.samplingFraction k) * x k i / P.sumSD v k
  let A (k : ℕ) (i : Fin (N k)) (a : P.Unit k → Bool) := X k (e k i) (a (e k i))
  let μ (k : ℕ) := (P.bernoulliRow k).allocationMeasure
  have hind (k : ℕ) : iIndepFun (A k) (μ k) := by
    change iIndepFun (A k) (P.bernoulliRow k).allocationMeasure
    rw [bernoulliRow, bernoulli_measure_eq_pi]
    exact iIndepFun.precomp (e k).injective (iIndepFun_pi (X := X k)
      (fun _ => (measurable_of_finite _).aemeasurable))
  have hmem (k : ℕ) (i : Fin (N k)) : MemLp (A k i) 2 (μ k) := .of_discrete
  have hc (k : ℕ) (i : P.Unit k) (f : Bool → ℝ) :
      (∫ a, f (a i) ∂μ k) =
        P.samplingFraction k * f true + (1 - P.samplingFraction k) * f false :=
    bernoulli_integral_coord _ _ _ _ _
  have hmean (k : ℕ) (i : Fin (N k)) : ∫ a, A k i a ∂μ k = 0 := by
    rw [hc k (e k i) (X k (e k i))]
    simp only [X, ↓reduceIte, Bool.false_eq_true, zero_sub]
    ring
  have hsq (k : ℕ) (i : P.Unit k) :
      (∫ a, (X k i (a i)) ^ 2 ∂μ k) =
        P.samplingFraction k * (1 - P.samplingFraction k) * x k i ^ 2 / P.sumSD v k ^ 2 := by
    rw [hc k i (fun b => (X k i b) ^ 2)]
    simp only [X, ↓reduceIte, Bool.false_eq_true, zero_sub]
    ring
  have hvar (k : ℕ) :
      (∑ i, ∫ a, A k i a ^ 2 ∂μ k) = 1 - (N k : ℝ)⁻¹ := by
    simp only [A, hsq, ← sum_div, ← mul_sum]
    rw [Equiv.sum_comp (e k) (fun i => x k i ^ 2), P.sumSD_sq v]
    have hv' := (hv k).ne'
    have hn : (P.n1 k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (P.arm_size_pos true k).ne'
    have hp' := (sub_pos.mpr (P.samplingFraction_lt_one k)).ne'
    have hNr : (1 : ℝ) < N k := by exact_mod_cast P.card_gt_one_normal k
    have hN : (N k : ℝ) ≠ 0 := by linarith
    have hs : ∑ i, x k i ^ 2 = ((N k : ℝ) - 1) * popVar (v k) := by
      simp only [x, popVar, N]
      field_simp [show (Fintype.card (P.Unit k) : ℝ) - 1 ≠ 0 from (sub_pos.mpr hNr).ne']
    rw [hs]
    calc
      _ = P.samplingFraction k * ((N k : ℝ) - 1) / P.n1 k := by field_simp
      _ = _ := by
        rw [show P.samplingFraction k = (P.n1 k : ℝ) / N k from rfl]
        field_simp
  have hNt : Tendsto N atTop atTop := by
    apply tendsto_atTop_mono _ h1
    intro k
    exact Nat.le.intro (P.arm_sum k)
  have hvlim : Tendsto (fun k => ∑ i, ∫ a, A k i a ^ 2 ∂μ k) atTop (𝓝 1) := by
    simpa only [hvar, sub_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_nhds_zero_nat.comp hNt)
  have hindicator (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun k => ∑ i, ∫ a, {r : ℝ | ε < |r|}.indicator (fun r => r ^ 2)
        (A k i a) ∂μ k) atTop (𝓝 0) := by
    have hpt (k : ℕ) (i : P.Unit k) (b : Bool) : |X k i b| ≤ |x k i| / P.sumSD v k :=
      bernoulli_scaled_abs_le b _ _ _ (P.samplingFraction_pos k).le
        (P.samplingFraction_lt_one k).le (P.sumSD_pos v hv k)
    have hT : Tendsto (fun k =>
        (∑ i with ε * P.sumSD v k < |x k i|, x k i ^ 2) / (∑ i, x k i ^ 2)) atTop (𝓝 0) := by
      refine (hL ε hε).congr fun k => ?_
      dsimp only [x, sumSD]
      congr 1
    refine squeeze_zero (fun k => sum_nonneg fun i _ => integral_nonneg fun a =>
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) _) (fun k => ?_) hT
    let J (j : P.Unit k) :=
      ∫ a, {r : ℝ | ε < |r|}.indicator (fun r => r ^ 2) (X k j (a j)) ∂μ k
    change (∑ i, J (e k i)) ≤ _
    rw [Equiv.sum_comp (e k) J]
    have hspos : 0 < ∑ i, x k i ^ 2 := by
      by_contra! hz
      have hnn := sum_nonneg (s := univ) (fun i _ => sq_nonneg (x k i))
      have hzero := le_antisymm hz hnn
      have hp := hv k
      change 0 < ((N k : ℝ) - 1)⁻¹ * ∑ i, x k i ^ 2 at hp
      simp [hzero] at hp
    refine truncated_row_le (μ k) (fun i a => X k i (a i)) (x k) (P.sumSD v k) ε
      (P.samplingFraction k * (1 - P.samplingFraction k) / P.sumSD v k ^ 2)
      (P.sumSD_pos v hv k) (fun i a => hpt k i (a i)) (fun i => ?_) hspos ?_
    · rw [hsq]
      ring
    · rw [← Equiv.sum_comp (e k) (fun i => ∫ a, X k i (a i) ^ 2 ∂μ k)]
      change (∑ i, ∫ a, A k i a ^ 2 ∂μ k) ≤ 1
      rw [hvar]
      exact sub_le_self _ (by positivity)
  have hres := TriangularArray.tendstoInDistribution_sum hind hmem hmean hvlim hindicator
    (Y := id) (P' := gaussianReal 0 1) (by simp)
  have heq (k : ℕ) (a : P.Unit k → Bool) :
      (∑ i, A k i a) = allocationTotal (x k) a / P.sumSD v k := by
    simp only [A, X, ← sum_div]
    rw [Equiv.sum_comp (e k) (fun i => ((if a i then 1 else 0) -
      P.samplingFraction k) * x k i)]
    have hx : ∑ i, x k i = 0 := P.centered_sum_zero v k
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hx, mul_zero, sub_zero,
      allocationTotal, treatInd]
  exact hres.congr (fun k => ae_of_all _ (heq k)) (ae_of_all _ fun _ => rfl)

private noncomputable def countVariance (k : ℕ) : ℝ :=
  (P.n1 k : ℝ) * (1 - P.samplingFraction k)

private theorem bernoulli_count_sq (k : ℕ) :
    (P.bernoulliRow k).expect (fun a => ((numTreated a : ℝ) - P.n1 k) ^ 2) =
      P.countVariance k := by
  classical
  let d := P.bernoulliRow k
  let p := P.samplingFraction k
  let f (a : P.Unit k → Bool) : ℝ := numTreated a
  have hN : (Fintype.card (P.Unit k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := P.card_gt_one_normal k; omega)
  have hsum : (Fintype.card (P.Unit k) : ℝ) * p = P.n1 k := by
    dsimp only [p, samplingFraction]
    field_simp
  have hm : ∀ i, d.inclusionProb i = p := fun i => bernoulliDesign_inclusionProb _ _ _ i
  have he : d.expect f = P.n1 k := by
    change d.expect (fun a => (numTreated a : ℝ)) = _
    simp only [numTreated_eq_sum, Design.expect_sum]
    change ∑ i, d.inclusionProb i = _
    simp only [hm, sum_const, card_univ, nsmul_eq_mul, hsum]
  change d.expect (fun a => (f a - P.n1 k) ^ 2) = _
  rw [← d.variance_eq_of_expect _ _ he,
    d.variance_of_linear f 0 (fun _ => 1) (fun a _ => by simp [f, numTreated_eq_sum])]
  have hcov (i j : P.Unit k) :
      d.pairInclusionProb i j - d.inclusionProb i * d.inclusionProb j =
        if i = j then p - p * p else 0 := by
    split_ifs with hij
    · subst j
      rw [d.pairInclusionProb_self, hm]
    · have hpij : d.pairInclusionProb i j = p * p :=
        bernoulliDesign_pairInclusionProb _ _ _ hij
      rw [hm, hm, hpij, sub_self]
  simp only [hcov, mul_one, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
  change _ = (P.n1 k : ℝ) * (1 - p)
  rw [show p - p * p = p * (1 - p) by ring, ← mul_assoc, hsum]

private theorem countVariance_pos (k : ℕ) : 0 < P.countVariance k := by
  have hn : (0 : ℝ) < P.n1 k := by exact_mod_cast P.arm_size_pos true k
  exact mul_pos hn (sub_pos.mpr (P.samplingFraction_lt_one k))

private theorem bernoulli_count_abs_le (k : ℕ) :
    (P.bernoulliRow k).expect (fun a => |(numTreated a : ℝ) - P.n1 k|) ≤
      Real.sqrt (P.countVariance k) := by
  let d := P.bernoulliRow k
  let r := Real.sqrt (P.countVariance k)
  have hr : 0 < r := Real.sqrt_pos.mpr (P.countVariance_pos k)
  have hrsq : r ^ 2 = P.countVariance k := Real.sq_sqrt (P.countVariance_pos k).le
  calc
    _ ≤ d.expect (fun a => r / 2 + (2 * r)⁻¹ * ((numTreated a : ℝ) - P.n1 k) ^ 2) := by
      apply d.expect_mono
      intro a _
      let u := (numTreated a : ℝ) - P.n1 k
      change |u| ≤ r / 2 + (2 * r)⁻¹ * u ^ 2
      rw [← sq_abs u]
      field_simp
      nlinarith only [sq_nonneg (r - |u|)]
    _ = r := by
      rw [d.expect_add, d.expect_const, d.expect_mul_left, P.bernoulli_count_sq, ← hrsq]
      field_simp
      ring

private theorem half_min_le_countVariance (k : ℕ) :
    (1 / 2 : ℝ) * (min (P.n1 k) (P.n0 k) : ℕ) ≤ P.countVariance k := by
  have hN : (Fintype.card (P.Unit k) : ℝ) = (P.n1 k : ℝ) + P.n0 k := by
    exact_mod_cast (P.arm_sum k).symm
  have hp1 : (0 : ℝ) < P.n1 k := by exact_mod_cast P.arm_size_pos true k
  have hp0 : (0 : ℝ) < P.n0 k := by exact_mod_cast P.arm_size_pos false k
  rw [countVariance, samplingFraction, hN, Nat.cast_min]
  rcases le_total (P.n1 k : ℝ) (P.n0 k : ℝ) with hle | hle
  · rw [min_eq_left hle]
    field_simp
    nlinarith only [mul_nonneg hp1.le (sub_nonneg.mpr hle)]
  · rw [min_eq_right hle]
    field_simp
    nlinarith only [mul_nonneg hp0.le (sub_nonneg.mpr hle)]

private theorem countVariance_tendsto_atTop (h1 : Tendsto P.n1 atTop atTop)
    (h0 : Tendsto P.n0 atTop atTop) : Tendsto P.countVariance atTop atTop := by
  have hmin : Tendsto (fun k => min (P.n1 k) (P.n0 k)) atTop atTop := by
    rw [tendsto_atTop] at *
    intro m
    filter_upwards [h1 m, h0 m] with k h₁ h₀ using le_min h₁ h₀
  exact tendsto_atTop_mono P.half_min_le_countVariance
    ((tendsto_natCast_atTop_atTop.comp hmin).const_mul_atTop
      (show (0 : ℝ) < 1 / 2 by norm_num))

private theorem standardized_mean_eq_total (v : ∀ k, P.Unit k → ℝ) (k : ℕ)
    (a : P.Unit k → Bool) (ha : a ∈ (P.design k).support) :
    P.standardizedTreatedMean v k a =
      allocationTotal (fun i => v k i - popMean (v k)) a / P.sumSD v k := by
  have hn : (P.n1 k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (P.arm_size_pos true k).ne'
  have hct : ∑ i, treatInd a i = P.n1 k := P.sum_arm_ind true k ha
  simp only [standardizedTreatedMean, armMean, armSize, armInd,
    ↓reduceIte, regressionArmMean, allocationTotal, sumSD, mul_sub, sum_sub_distrib,
    ← sum_mul, hct, ← div_div]
  congr 1
  field_simp

/-- Under the finite-population Lindeberg condition and diverging arm sizes, the treated
sample mean centered at the population mean and scaled by its design standard deviation
converges in distribution to the standard normal law. -/
theorem standardized_treated_mean_tendstoInDistribution (v : ∀ k, P.Unit k → ℝ)
    (h : P.HajekLindebergCondition v) :
    TendstoInDistribution (P.standardizedTreatedMean v) atTop id P.designMeasure
      (gaussianReal 0 1) := by
  let X (k : ℕ) (a : P.Unit k → Bool) :=
    allocationTotal (fun i => v k i - popMean (v k)) a / P.sumSD v k
  have hX : TendstoInDistribution X atTop id
      (fun k => (P.bernoulliRow k).allocationMeasure) (gaussianReal 0 1) :=
    P.bernoulli_centered_sum_tendsto v h
  have hr := P.countVariance_tendsto_atTop h.2.1 h.2.2.1
  have hmeas (k : ℕ) : Measurable (X k) := measurable_of_finite _
  have hlaw := (tendsto_iff_forall_lipschitz_integral_tendsto (Ω := ℝ)).mp hX.tendsto
  have htarget : TendstoInDistribution X atTop id P.designMeasure (gaussianReal 0 1) := by
    refine ⟨fun k => (hmeas k).aemeasurable, measurable_id.aemeasurable, ?_⟩
    apply (tendsto_iff_forall_lipschitz_integral_tendsto (Ω := ℝ)).2
    intro g hg hlip
    obtain ⟨L, hLip⟩ := hlip
    have hgl (u w : ℝ) : |g u - g w| ≤ (L : ℝ) * |u - w| := by
      simpa only [Real.dist_eq] using hLip.dist_le_mul u w
    have heq (k : ℕ) (d : Design (P.Unit k)) :
        ∫ z, g z ∂d.allocationMeasure.map (X k) = d.expect (fun a => g (X k a)) := by
      rw [integral_map (hmeas k).aemeasurable hLip.continuous.aestronglyMeasurable,
        Design.expect_eq_integral]
    have hclt := hlaw g hg ⟨L, hLip⟩
    simp only [ProbabilityMeasure.coe_mk, heq, designMeasure] at hclt ⊢
    let err k := (P.design k).expect (fun a => g (X k a)) -
      (P.bernoulliRow k).expect (fun a => g (X k a))
    have herr : Tendsto err atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let δ : ℝ := ε / (2 * ((L : ℝ) + 1))
      have hδ : 0 < δ := by dsimp [δ]; positivity
      have hLδ : (L : ℝ) * δ ≤ ε / 2 := by
        dsimp only [δ]
        field_simp
        linarith
      have hsmall : Tendsto
          (fun k => ((L : ℝ) / (4 * δ)) * (Real.sqrt (P.countVariance k))⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp hr)).const_mul ((L : ℝ) / (4 * δ))
      filter_upwards [hsmall.eventually (gt_mem_nhds (half_pos hε))] with k hk
      have hs := P.sumSD_pos v h.1 k
      have hv := h.1 k
      have hbound := complete_bernoulli_test_bound _ (P.centered_sum_zero v k)
        (P.card_gt_one_normal k) (P.n1 k) (Nat.le.intro (P.arm_sum k))
        (P.samplingFraction k) (P.samplingFraction_pos k).le (P.samplingFraction_lt_one k).le
        (P.sumSD v k) δ ↑L hs hδ L.coe_nonneg g hgl
      have hcr := P.countVariance_pos k
      have hrpos := Real.sqrt_pos.mpr hcr
      have hcv : popVar (fun i => v k i - popMean (v k)) = popVar (v k) := by
        have : Nonempty (P.Unit k) := Fintype.card_pos_iff.mp
          (Nat.zero_lt_of_lt (P.card_gt_one_normal k))
        simp only [popVar, popMean_sub, popMean_const, sub_self, sub_zero]
      rw [hcv] at hbound
      have hbound' : |err k| ≤ (L : ℝ) * δ +
          ((L : ℝ) / (4 * δ)) * (Real.sqrt (P.countVariance k))⁻¹ := by
        refine hbound.trans ((add_le_add_right
          (mul_le_mul_of_nonneg_left (P.bernoulli_count_abs_le k) (by positivity)) _).trans ?_)
        rw [show P.sumSD v k ^ 2 = P.countVariance k * popVar (v k) from P.sumSD_sq v k]
        have heq' : Real.sqrt (P.countVariance k) / P.countVariance k =
            (Real.sqrt (P.countVariance k))⁻¹ := by
          apply (div_eq_iff hcr.ne').2
          calc
            _ = (Real.sqrt (P.countVariance k))⁻¹ * (Real.sqrt (P.countVariance k)) ^ 2 := by
              field_simp
            _ = _ := by rw [Real.sq_sqrt hcr.le]
        have hcancel :
            (L : ℝ) * popVar (v k) / (4 * δ * (P.countVariance k * popVar (v k))) *
              Real.sqrt (P.countVariance k) =
            ((L : ℝ) / (4 * δ)) * (Real.sqrt (P.countVariance k) / P.countVariance k) := by
          field_simp
        rw [hcancel, heq']
      rw [Real.dist_eq, sub_zero]
      linarith only [hbound', hLδ, hk]
    have ht := herr.add hclt
    simpa only [err, sub_add_cancel, zero_add] using ht
  exact htarget.congr (fun k => ((P.design k).ae_mem_allocationSupport).mono
    fun a ha => (P.standardized_mean_eq_total v k a ha).symm) (ae_of_all _ fun _ => rfl)

private theorem unit_sq_le_maximum (v : ∀ k, P.Unit k → ℝ) (k : ℕ) (i : P.Unit k) :
    (v k i - popMean (v k)) ^ 2 ≤
      sSup (Set.range (fun j : P.Unit k => (v k j - popMean (v k)) ^ 2)) :=
  le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

private theorem variance_le_twice_maximum (v : ∀ k, P.Unit k → ℝ) (k : ℕ) :
    popVar (v k) ≤ 2 * sSup (Set.range (fun i : P.Unit k => (v k i - popMean (v k)) ^ 2)) := by
  let M := sSup (Set.range (fun i : P.Unit k => (v k i - popMean (v k)) ^ 2))
  have hN : (2 : ℝ) ≤ Fintype.card (P.Unit k) := by exact_mod_cast P.card_gt_one_normal k
  have hM : 0 ≤ M := by
    have ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (P.card_gt_one_normal k))
    exact (sq_nonneg _).trans (P.unit_sq_le_maximum v k i)
  rw [popVar, ← div_eq_inv_mul, div_le_iff₀ (by linarith)]
  calc
    _ ≤ ∑ _ : P.Unit k, M := sum_le_sum fun i _ => P.unit_sq_le_maximum v k i
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      nlinarith only [mul_nonneg hM (sub_nonneg.mpr hN)]

private theorem min_arm_tendsto_of_hajekMax (v : ∀ k, P.Unit k → ℝ)
    (h : P.HajekMaxCondition v) :
    Tendsto (fun k => min (P.n1 k) (P.n0 k)) atTop atTop := by
  obtain ⟨hv, hM⟩ := h
  rw [tendsto_atTop]
  intro m
  have hm : 0 < (1 : ℝ) / (2 * (m + 1)) := by positivity
  filter_upwards [hM.eventually (gt_mem_nhds hm)] with k hk
  let mₖ := min (P.n1 k) (P.n0 k)
  let M := sSup (Set.range (fun i : P.Unit k => (v k i - popMean (v k)) ^ 2))
  have hp : 0 < mₖ := lt_min (P.arm_size_pos true k) (P.arm_size_pos false k)
  have hd : 0 < (mₖ : ℝ) * popVar (v k) := mul_pos (by exact_mod_cast hp) (hv k)
  have hk' : M / ((mₖ : ℝ) * popVar (v k)) < 1 / (2 * (m + 1)) := hk
  have hh := (div_lt_div_iff₀ hd (by positivity)).1 hk'
  have hV : popVar (v k) ≤ 2 * M := P.variance_le_twice_maximum v k
  by_contra! he
  have hr : (mₖ : ℝ) ≤ m := by exact_mod_cast he.le
  have hg := mul_le_mul_of_nonneg_right hr (hv k).le
  have hmv := mul_le_mul_of_nonneg_right hV (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)
  linarith only [hh, hg, hmv, hv k]

/-- The maximal-deviation condition implies the truncated squared-mass condition and
divergence of both treatment and control arm sizes. -/
theorem hajekLindebergCondition_of_max (v : ∀ k, P.Unit k → ℝ)
    (h : P.HajekMaxCondition v) : P.HajekLindebergCondition v := by
  have hmin := P.min_arm_tendsto_of_hajekMax v h
  refine ⟨h.1, tendsto_atTop_mono (fun _ => min_le_left _ _) hmin,
    tendsto_atTop_mono (fun _ => min_le_right _ _) hmin, fun ε hε => ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [h.2.eventually (gt_mem_nhds (show 0 < ε ^ 2 / 2 by positivity))] with k hk
  let m := min (P.n1 k) (P.n0 k)
  have hm : 0 < m := lt_min (P.arm_size_pos true k) (P.arm_size_pos false k)
  have hD : 0 < (m : ℝ) * popVar (v k) := mul_pos (by exact_mod_cast hm) (h.1 k)
  have hM := (div_lt_iff₀ hD).1 hk
  have hr := mul_le_mul_of_nonneg_right (P.half_min_le_countVariance k) (h.1 k).le
  have hs : (P.sumSD v k) ^ 2 = P.countVariance k * popVar (v k) := P.sumSD_sq v k
  have hi (i : P.Unit k) : |v k i - popMean (v k)| ≤ ε * P.sumSD v k := by
    have hu := (P.unit_sq_le_maximum v k i).trans hM.le
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
      (mul_nonneg hε.le (P.sumSD_pos v h.1 k).le)
    rw [sq_abs, mul_pow, hs]
    nlinarith only [hu, mul_le_mul_of_nonneg_left hr (sq_nonneg ε)]
  change 0 = _
  rw [show (∑ i with ε * (↑(P.n1 k) * Real.sqrt (P.treatedMeanVariance v k)) <
    |v k i - popMean (v k)|, (v k i - popMean (v k)) ^ 2) = 0 by
      apply sum_eq_zero
      intro i hii
      exact ((mem_filter.mp hii).2.not_ge (hi i)).elim, zero_div]

/-- Under the maximal-deviation condition, the standardized treated mean converges
in distribution to the standard normal law. -/
theorem standardized_treated_mean_tendstoInDistribution_of_max
    (v : ∀ k, P.Unit k → ℝ) (h : P.HajekMaxCondition v) :
    TendstoInDistribution (P.standardizedTreatedMean v) atTop id P.designMeasure
      (gaussianReal 0 1) :=
  P.standardized_treated_mean_tendstoInDistribution v (P.hajekLindebergCondition_of_max v h)

end PopulationSequence

end CausalInference.Randomized
