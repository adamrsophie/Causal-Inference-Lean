/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Designs.Randomized.PopulationSequenceNormal
public import CausalInference.Designs.Randomized.PopulationSequenceSlopes
public import CausalInference.Estimation.TriangularArrayConverse
public import CausalInference.Designs.Randomized.PopulationSequenceNormalConverseFactor

/-!
# Weak limits and the converse for finite-population sampling

## Main definitions

* `PopulationSequence.samplingFraction`: the treatment fraction of each row.
* `PopulationSequence.bernoulliRow`: independent assignment at that fraction.
* `PopulationSequence.standardizedBernoulliTotal`: the centered total on the
  complete-randomization standard deviation scale.
* `PopulationSequence.CenteredSquareNegligible`: the largest share of centered squared mass
  tends to zero.

## Main results

* `PopulationSequence.tendstoInDistribution_treatedMean_iff_bernoulliTotal`:
  the standardized treated mean and the Bernoulli total have the same weak limits.
* `PopulationSequence.hajekLindebergCondition_of_normal_of_row_negligible`:
  the converse under negligible unit shares of centered squared mass.
* `PopulationSequence.centeredSquareNegligible_of_normal`: the Gaussian limit implies
  negligible unit shares of centered squared mass.
* `PopulationSequence.hajekLindebergCondition_of_normal` and
  `PopulationSequence.standardized_treated_mean_normal_iff_hajekLindebergCondition`:
  the converse and the equivalence for diverging arms.

## References

* J. Hájek (1960), Limiting distributions in simple random sampling from a finite population,
  Publications of the Mathematical Institute of the Hungarian Academy of Sciences 5, 361 to 374.
* X. Li and P. Ding (2017), General forms of finite population central limit theorems with
  applications to causal inference, Journal of the American Statistical Association 112,
  1759 to 1769.
-/

@[expose] public section

namespace CausalInference.Randomized.PopulationSequence

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

variable (P : PopulationSequence)

private theorem centered_sum_zero (v : ∀ k, P.Unit k → ℝ) (k : ℕ) :
    ∑ i, (v k i - popMean (v k)) = 0 := by
  have h := P.arm_sum k
  have h1 := P.two_le_n1 k
  have hn : (Fintype.card (P.Unit k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [popMean, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- The treatment count divided by the population size. -/
noncomputable def samplingFraction (k : ℕ) : ℝ :=
  (P.n1 k : ℝ) / Fintype.card (P.Unit k)

private theorem samplingFraction_pos (k : ℕ) : 0 < P.samplingFraction k := by
  refine div_pos (by exact_mod_cast P.arm_size_pos true k) ?_
  exact_mod_cast (Nat.zero_lt_of_lt (P.card_gt_one k))

private theorem samplingFraction_lt_one (k : ℕ) : P.samplingFraction k < 1 := by
  have h := P.arm_sum k
  have h0 := P.two_le_n0 k
  have hn : (0 : ℝ) < Fintype.card (P.Unit k) := by exact_mod_cast (by omega : 0 < _)
  exact (div_lt_one hn).2 (by exact_mod_cast (by omega : P.n1 k < Fintype.card (P.Unit k)))

/-- Independent assignment with the same expected treatment count as complete randomization. -/
noncomputable def bernoulliRow (k : ℕ) : Design (P.Unit k) :=
  bernoulliDesign (P.samplingFraction k) (by unfold samplingFraction; positivity) (by
      have h := P.arm_sum k
      have h0 := P.two_le_n0 k
      have hN : (0 : ℝ) < Fintype.card (P.Unit k) := by
        exact_mod_cast (by omega : 0 < Fintype.card (P.Unit k))
      exact (div_le_one hN).2 (by exact_mod_cast (by omega : P.n1 k ≤ _)))

private noncomputable def sumSD (v : ∀ k, P.Unit k → ℝ) (k : ℕ) : ℝ :=
  (P.n1 k : ℝ) * Real.sqrt (P.treatedMeanVariance v k)

private theorem sumSD_sq (v : ∀ k, P.Unit k → ℝ) (k : ℕ) :
    P.sumSD v k ^ 2 = (P.n1 k : ℝ) * (1 - P.samplingFraction k) * popVar (v k) := by
  have hn : (P.n1 k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (P.arm_size_pos true k).ne'
  have hN : (Fintype.card (P.Unit k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (by have := P.card_gt_one k; omega)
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

/-- The centered Bernoulli total divided by the complete-randomization total standard
deviation. Centering the population values makes its Bernoulli expectation zero. -/
noncomputable def standardizedBernoulliTotal (v : ∀ k, P.Unit k → ℝ) (k : ℕ)
    (a : P.Unit k → Bool) : ℝ :=
  allocationTotal (fun i => v k i - popMean (v k)) a /
    ((P.n1 k : ℝ) * Real.sqrt (P.treatedMeanVariance v k))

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
    Nat.cast_ne_zero.mpr (by have := P.card_gt_one k; omega)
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

private theorem lipschitz_expectation_gap_tendsto_zero (v : ∀ k, P.Unit k → ℝ)
    (hv : ∀ k, 0 < popVar (v k)) (h1 : Tendsto P.n1 atTop atTop)
    (h0 : Tendsto P.n0 atTop atTop) (g : ℝ → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L g) :
    Tendsto (fun k =>
      (P.design k).expect (fun a => g (P.standardizedBernoulliTotal v k a)) -
      (P.bernoulliRow k).expect (fun a => g (P.standardizedBernoulliTotal v k a)))
      atTop (𝓝 0) := by
  have hr := P.countVariance_tendsto_atTop h1 h0
  have hgl (u w : ℝ) : |g u - g w| ≤ (L : ℝ) * |u - w| := by
    simpa only [Real.dist_eq] using hLip.dist_le_mul u w
  let err k := (P.design k).expect (fun a => g (P.standardizedBernoulliTotal v k a)) -
    (P.bernoulliRow k).expect (fun a => g (P.standardizedBernoulliTotal v k a))
  change Tendsto err atTop (𝓝 0)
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
  have hs := P.sumSD_pos v hv k
  have hvk := hv k
  have hbound := complete_bernoulli_test_bound _ (P.centered_sum_zero v k)
    (P.card_gt_one k) (P.n1 k) (Nat.le.intro (P.arm_sum k))
    (P.samplingFraction k) (P.samplingFraction_pos k).le (P.samplingFraction_lt_one k).le
    (P.sumSD v k) δ ↑L hs hδ L.coe_nonneg g hgl
  have hcr := P.countVariance_pos k
  have hrpos := Real.sqrt_pos.mpr hcr
  have hcv : popVar (fun i => v k i - popMean (v k)) = popVar (v k) := by
    have : Nonempty (P.Unit k) := Fintype.card_pos_iff.mp
      (Nat.zero_lt_of_lt (P.card_gt_one k))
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
/-- If both arm sizes diverge and the population variances are positive, the standardized
treated mean converges to a candidate law exactly when the standardized centered Bernoulli
total converges to that law. -/
theorem tendstoInDistribution_treatedMean_iff_bernoulliTotal (v : ∀ k, P.Unit k → ℝ)
    (hv : ∀ k, 0 < popVar (v k)) (h1 : Tendsto P.n1 atTop atTop)
    (h0 : Tendsto P.n0 atTop atTop) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    TendstoInDistribution (P.standardizedTreatedMean v) atTop id P.designMeasure ν ↔
    TendstoInDistribution (P.standardizedBernoulliTotal v) atTop id
      (fun k => (P.bernoulliRow k).allocationMeasure) ν := by
  let X := P.standardizedBernoulliTotal v
  have hmeas (k : ℕ) : Measurable (X k) := measurable_of_finite _
  have hstat (k : ℕ) : P.standardizedTreatedMean v k =ᵐ[P.designMeasure k] X k :=
    ((P.design k).ae_mem_allocationSupport).mono (P.standardized_mean_eq_total v k)
  have htest (μ : ∀ k, Design (P.Unit k)) :
      TendstoInDistribution X atTop id (fun k => (μ k).allocationMeasure) ν ↔
      ∀ g : ℝ → ℝ, (∃ C, ∀ x y, dist (g x) (g y) ≤ C) →
        (∃ L, LipschitzWith L g) →
        Tendsto (fun k => (μ k).expect (fun a => g (X k a))) atTop (𝓝 (∫ z, g z ∂ν)) := by
    have heq (g : ℝ → ℝ) (hg : Continuous g) (k : ℕ) :
        ∫ z, g z ∂((μ k).allocationMeasure.map (X k)) =
          (μ k).expect (fun a => g (X k a)) := by
      rw [integral_map (hmeas k).aemeasurable hg.aestronglyMeasurable, Design.expect_eq_integral]
    constructor
    · intro h g hb hl
      simpa only [ProbabilityMeasure.coe_mk, Measure.map_id, heq g hl.choose_spec.continuous] using
        (tendsto_iff_forall_lipschitz_integral_tendsto (Ω := ℝ)).1 h.tendsto g hb hl
    · intro h
      refine ⟨fun k => (hmeas k).aemeasurable, measurable_id.aemeasurable, ?_⟩
      apply (tendsto_iff_forall_lipschitz_integral_tendsto (Ω := ℝ)).2
      intro g hb hl
      simpa only [ProbabilityMeasure.coe_mk, Measure.map_id, heq g hl.choose_spec.continuous] using
        h g hb hl
  constructor
  · intro h
    apply (htest P.bernoulliRow).2
    intro g hb hl
    obtain ⟨L, hL⟩ := hl
    have hc := (htest P.design).1 (h.congr hstat (ae_of_all _ fun _ => rfl)) g hb ⟨L, hL⟩
    have he := P.lipschitz_expectation_gap_tendsto_zero v hv h1 h0 g L hL
    simpa only [X, sub_sub_cancel, sub_zero] using hc.sub he
  · intro h
    have hc : TendstoInDistribution X atTop id P.designMeasure ν := by
      apply (htest P.design).2
      intro g hb hl
      obtain ⟨L, hL⟩ := hl
      have he := P.lipschitz_expectation_gap_tendsto_zero v hv h1 h0 g L hL
      simpa only [X, sub_add_cancel, zero_add] using
        he.add ((htest P.bernoulliRow).1 h g hb ⟨L, hL⟩)
    exact hc.congr (fun k => (hstat k).symm) (ae_of_all _ fun _ => rfl)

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

variable (v : ∀ k, P.Unit k → ℝ)

private noncomputable def bernoulliSummand (k : ℕ) (i : P.Unit k) (b : Bool) : ℝ :=
  ((if b then 1 else 0) - P.samplingFraction k) * (v k i - popMean (v k)) / P.sumSD v k

private theorem integral_bernoulli_row_coord (k : ℕ) (i : P.Unit k) (f : Bool → ℝ) :
    (∫ a, f (a i) ∂(P.bernoulliRow k).allocationMeasure) =
      P.samplingFraction k * f true + (1 - P.samplingFraction k) * f false :=
  bernoulli_integral_coord _ _ _ _ _

private theorem bernoulli_summand_mean (k : ℕ) (i : P.Unit k) :
    ∫ a, P.bernoulliSummand v k i (a i) ∂(P.bernoulliRow k).allocationMeasure = 0 := by
  rw [P.integral_bernoulli_row_coord k i (P.bernoulliSummand v k i)]
  simp only [bernoulliSummand, ↓reduceIte, Bool.false_eq_true, zero_sub]
  ring

private theorem bernoulli_summand_second_moment (k : ℕ) (i : P.Unit k) :
    (∫ a, P.bernoulliSummand v k i (a i) ^ 2 ∂(P.bernoulliRow k).allocationMeasure) =
      P.samplingFraction k * (1 - P.samplingFraction k) *
        (v k i - popMean (v k)) ^ 2 / P.sumSD v k ^ 2 := by
  rw [P.integral_bernoulli_row_coord k i (fun b => P.bernoulliSummand v k i b ^ 2)]
  simp only [bernoulliSummand, ↓reduceIte, Bool.false_eq_true, zero_sub]
  ring

private theorem bernoulli_summand_sum (k : ℕ) (a : P.Unit k → Bool) :
    (∑ i, P.bernoulliSummand v k i (a i)) = P.standardizedBernoulliTotal v k a := by
  simp only [bernoulliSummand, standardizedBernoulliTotal, sumSD, allocationTotal, treatInd,
    ← sum_div, sub_mul, sum_sub_distrib, ← mul_sum, P.centered_sum_zero v k, mul_zero, sub_zero]

private theorem centered_sq_sum (k : ℕ) :
    ∑ i, (v k i - popMean (v k)) ^ 2 =
      ((Fintype.card (P.Unit k) : ℝ) - 1) * popVar (v k) := by
  have hN : (1 : ℝ) < Fintype.card (P.Unit k) := by exact_mod_cast P.card_gt_one k
  rw [popVar, ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hN).ne', one_mul]

private theorem centered_sq_sum_pos (hv : ∀ k, 0 < popVar (v k)) (k : ℕ) :
    0 < ∑ i, (v k i - popMean (v k)) ^ 2 := by
  rw [P.centered_sq_sum v k]
  exact mul_pos (sub_pos.mpr (by exact_mod_cast P.card_gt_one k)) (hv k)

private theorem bernoulli_summand_moment_eq_share (hv : ∀ k, 0 < popVar (v k))
    (k : ℕ) (i : P.Unit k) :
    (∫ a, P.bernoulliSummand v k i (a i) ^ 2 ∂(P.bernoulliRow k).allocationMeasure) =
      (1 - (Fintype.card (P.Unit k) : ℝ)⁻¹) *
        ((v k i - popMean (v k)) ^ 2 / (∑ j, (v k j - popMean (v k)) ^ 2)) := by
  have hN : (1 : ℝ) < Fintype.card (P.Unit k) := by exact_mod_cast P.card_gt_one k
  have hn : (P.n1 k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (P.arm_size_pos true k).ne'
  rw [P.bernoulli_summand_second_moment v k i, P.sumSD_sq v k, P.centered_sq_sum v k]
  have hd : (Fintype.card (P.Unit k) : ℝ) - P.n1 k ≠ 0 := by
    have h := P.arm_sum k
    have h0 := P.two_le_n0 k
    exact (sub_pos.mpr (by exact_mod_cast (by omega : P.n1 k < Fintype.card (P.Unit k)))).ne'
  unfold samplingFraction
  field_simp [hd, (hv k).ne', show (Fintype.card (P.Unit k) : ℝ) ≠ 0 by linarith,
    (sub_pos.mpr hN).ne']

private theorem bernoulli_row_moment_sum (hv : ∀ k, 0 < popVar (v k)) (k : ℕ) :
    (∑ i, ∫ a, P.bernoulliSummand v k i (a i) ^ 2 ∂(P.bernoulliRow k).allocationMeasure) =
      1 - (Fintype.card (P.Unit k) : ℝ)⁻¹ := by
  simp only [P.bernoulli_summand_moment_eq_share v hv, ← mul_sum, ← sum_div,
    div_self (P.centered_sq_sum_pos v hv k).ne', mul_one]

/-- The largest centered square has a vanishing share of the row's centered squared mass. -/
def CenteredSquareNegligible : Prop :=
  Tendsto (fun k => sSup (Set.range (fun i : P.Unit k => (v k i - popMean (v k)) ^ 2)) /
    (∑ i, (v k i - popMean (v k)) ^ 2)) atTop (𝓝 0)

private theorem bernoulli_point_tail_ge (p s x ε : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (hs : 0 < s) (hx : ε * s < |x|) :
    let X (b : Bool) := ((if b then 1 else 0) - p) * x / s
    let J := {y : ℝ | ε / 2 < |y|}.indicator (fun y => y ^ 2)
    p * (1 - p) * x ^ 2 / s ^ 2 / 2 ≤ p * J (X true) + (1 - p) * J (X false) := by
  dsimp only
  have hx' := (lt_div_iff₀ hs).2 hx
  by_cases h : p ≤ 1 / 2
  · have hb : ε / 2 < |((if true then (1 : ℝ) else 0) - p) * x / s| := by
      rw [ite_eq_left rfl, abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr hq), abs_of_pos hs,
        mul_div_assoc]
      calc
        ε / 2 < (1 / 2) * (|x| / s) := by linarith
        _ ≤ _ := by gcongr; linarith
    rw [Set.indicator_of_mem (show _ ∈ {y : ℝ | ε / 2 < |y|} from hb), ite_eq_left rfl]
    refine le_add_of_le_of_nonneg ?_
      (mul_nonneg (sub_nonneg.mpr hq) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))
    rw [div_pow, mul_pow]
    have hh := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - p by linarith)
      (mul_nonneg hp (sub_nonneg.mpr hq))
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg x)
    rw [div_right_comm _ (s ^ 2) 2, ← mul_div_assoc]
    apply (div_le_div_iff_of_pos_right (sq_pos_of_pos hs)).2
    nlinarith only [hh']
  · have hb : ε / 2 < |((if false then (1 : ℝ) else 0) - p) * x / s| := by
      rw [ite_eq_right Bool.false_ne_true, zero_sub, abs_div, abs_mul, abs_neg, abs_of_nonneg hp,
        abs_of_pos hs, mul_div_assoc]
      calc
        ε / 2 < (1 / 2) * (|x| / s) := by linarith
        _ ≤ _ := by gcongr; linarith
    rw [Set.indicator_of_mem (show _ ∈ {y : ℝ | ε / 2 < |y|} from hb),
      ite_eq_right Bool.false_ne_true, zero_sub]
    refine le_add_of_nonneg_of_le
      (mul_nonneg hp (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)) ?_
    rw [div_pow, mul_pow, neg_sq]
    have hh := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ p by linarith)
      (mul_nonneg hp (sub_nonneg.mpr hq))
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg x)
    rw [div_right_comm _ (s ^ 2) 2, ← mul_div_assoc]
    apply (div_le_div_iff_of_pos_right (sq_pos_of_pos hs)).2
    nlinarith only [hh']

private theorem bernoulli_truncated_share_bound (hv : ∀ k, 0 < popVar (v k))
    (k : ℕ) (ε : ℝ) :
    (∑ i with ε * P.sumSD v k < |v k i - popMean (v k)|,
      (v k i - popMean (v k)) ^ 2) / (∑ i, (v k i - popMean (v k)) ^ 2) ≤
      4 * ∑ i, ∫ a, {y : ℝ | ε / 2 < |y|}.indicator (fun y => y ^ 2)
        (P.bernoulliSummand v k i (a i)) ∂(P.bernoulliRow k).allocationMeasure := by
  have hN : (2 : ℝ) ≤ Fintype.card (P.Unit k) := by exact_mod_cast P.card_gt_one k
  have hcoef : (1 : ℝ) / 2 ≤ 1 - (Fintype.card (P.Unit k) : ℝ)⁻¹ := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hN
    linarith
  rw [sum_filter, sum_div, mul_sum]
  refine sum_le_sum fun i _ => ?_
  let J := {y : ℝ | ε / 2 < |y|}.indicator (fun y => y ^ 2)
  by_cases hi : ε * P.sumSD v k < |v k i - popMean (v k)|
  · rw [ite_eq_left hi]
    have h := bernoulli_point_tail_ge _ _ _ _ (P.samplingFraction_pos k).le
      (P.samplingFraction_lt_one k).le (P.sumSD_pos v hv k) hi
    change _ ≤ P.samplingFraction k * J (P.bernoulliSummand v k i true) +
      (1 - P.samplingFraction k) * J (P.bernoulliSummand v k i false) at h
    rw [← P.integral_bernoulli_row_coord k i (fun b => J (P.bernoulliSummand v k i b)),
      ← P.bernoulli_summand_second_moment v k i, P.bernoulli_summand_moment_eq_share v hv] at h
    have hm := mul_le_mul_of_nonneg_right hcoef
      (div_nonneg (sq_nonneg (v k i - popMean (v k))) (P.centered_sq_sum_pos v hv k).le)
    change _ ≤ 4 * ∫ a, J (P.bernoulliSummand v k i (a i))
      ∂(P.bernoulliRow k).allocationMeasure
    linarith only [h, hm]
  · rw [ite_eq_right hi, zero_div]
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ =>
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)

/-- For negligible centered squared mass per unit, a standard normal limit of the treated mean
implies the finite-population Lindeberg condition. -/
theorem hajekLindebergCondition_of_normal_of_row_negligible
    (hv : ∀ k, 0 < popVar (v k)) (h1 : Tendsto P.n1 atTop atTop)
    (h0 : Tendsto P.n0 atTop atTop) (hneg : P.CenteredSquareNegligible v)
    (h : TendstoInDistribution (P.standardizedTreatedMean v) atTop id P.designMeasure
      (gaussianReal 0 1)) :
    P.HajekLindebergCondition v := by
  let N (k : ℕ) := Fintype.card (P.Unit k)
  let e (k : ℕ) := (Fintype.equivFin (P.Unit k)).symm
  let μ (k : ℕ) := (P.bernoulliRow k).allocationMeasure
  let A (k : ℕ) (i : Fin (N k)) (a : P.Unit k → Bool) :=
    P.bernoulliSummand v k (e k i) (a (e k i))
  have hind (k : ℕ) : iIndepFun (A k) (μ k) := by
    change iIndepFun (A k) (P.bernoulliRow k).allocationMeasure
    rw [bernoulliRow, bernoulli_measure_eq_pi]
    exact iIndepFun.precomp (e k).injective (iIndepFun_pi (X := P.bernoulliSummand v k)
      (fun _ => (measurable_of_finite _).aemeasurable))
  have hs (k : ℕ) : (∑ i, ∫ a, A k i a ^ 2 ∂μ k) = 1 - (N k : ℝ)⁻¹ := by
    exact (Equiv.sum_comp (e k)
      (fun i => ∫ a, P.bernoulliSummand v k i (a i) ^ 2 ∂μ k)).trans
      (P.bernoulli_row_moment_sum v hv k)
  have hNt : Tendsto N atTop atTop := tendsto_atTop_mono (fun k => Nat.le.intro (P.arm_sum k)) h1
  have hvlim : Tendsto (fun k => ∑ i, ∫ a, A k i a ^ 2 ∂μ k) atTop (𝓝 1) := by
    simpa only [hs, sub_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_nhds_zero_nat.comp hNt)
  have hmax (η : ℝ) (hη : 0 < η) : ∀ᶠ k in atTop, ∀ i, ∫ a, A k i a ^ 2 ∂μ k ≤ η := by
    filter_upwards [hneg.eventually (gt_mem_nhds hη)] with k hk i
    change (∫ a, P.bernoulliSummand v k (e k i) (a (e k i)) ^ 2 ∂μ k) ≤ η
    rw [P.bernoulli_summand_moment_eq_share v hv k]
    refine (mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))).trans ?_
    have hi : (v k (e k i) - popMean (v k)) ^ 2 ≤
        sSup (Set.range (fun j : P.Unit k => (v k j - popMean (v k)) ^ 2)) :=
      le_csSup (Set.finite_range _).bddAbove ⟨e k i, rfl⟩
    exact (div_le_div_of_nonneg_right hi (P.centered_sq_sum_pos v hv k).le).trans hk.le
  have hb := (P.tendstoInDistribution_treatedMean_iff_bernoulliTotal v hv h1 h0 _).1 h
  have hclt : TendstoInDistribution (fun k a => ∑ i, A k i a) atTop id μ (gaussianReal 0 1) :=
    hb.congr (fun k => ae_of_all _ fun a => ((Equiv.sum_comp (e k)
      (fun i => P.bernoulliSummand v k i (a i))).trans (P.bernoulli_summand_sum v k a)).symm)
      (ae_of_all _ fun _ => rfl)
  have ht := TriangularArray.lindeberg_of_tendstoInDistribution_sum hind
    (fun _ _ => MemLp.of_discrete) (fun k i => P.bernoulli_summand_mean v k (e k i))
    hvlim hmax (by simp : HasLaw id (gaussianReal 0 (1 : ℝ).toNNReal) (gaussianReal 0 1)) hclt
  refine ⟨hv, h1, h0, fun ε hε => ?_⟩
  have ht' := (ht (ε / 2) (half_pos hε)).const_mul 4
  simp only [mul_zero] at ht'
  refine squeeze_zero (fun _ => by positivity) (fun k => ?_) ht'
  have he := Equiv.sum_comp (e k) (fun i =>
    ∫ a, {y : ℝ | ε / 2 < |y|}.indicator (fun y => y ^ 2) (P.bernoulliSummand v k i (a i)) ∂μ k)
  exact (P.bernoulli_truncated_share_bound v hv k ε).trans
    (le_of_eq (congrArg (4 * ·) he.symm))


private theorem bernoulli_summand_indep (k : ℕ) :
    iIndepFun (fun (i : P.Unit k) (a : P.Unit k → Bool) => P.bernoulliSummand v k i (a i))
      (P.bernoulliRow k).allocationMeasure := by
  rw [bernoulliRow, bernoulli_measure_eq_pi]
  exact iIndepFun_pi (X := P.bernoulliSummand v k) (fun _ => (measurable_of_finite _).aemeasurable)

private noncomputable def bernoulliRemainder (k : ℕ) (i : P.Unit k) (a : P.Unit k → Bool) : ℝ :=
  ∑ j ∈ univ.erase i, P.bernoulliSummand v k j (a j)

private theorem bernoulli_remainder_second_moment (hv : ∀ k, 0 < popVar (v k))
    (k : ℕ) (i : P.Unit k) :
    (∫ a, P.bernoulliRemainder v k i a ^ 2 ∂(P.bernoulliRow k).allocationMeasure) +
      (∫ a, P.bernoulliSummand v k i (a i) ^ 2 ∂(P.bernoulliRow k).allocationMeasure) =
        1 - (Fintype.card (P.Unit k) : ℝ)⁻¹ := by
  let μ := (P.bernoulliRow k).allocationMeasure
  let X (j : P.Unit k) (a : P.Unit k → Bool) := P.bernoulliSummand v k j (a j)
  let S := univ.erase i
  have hm (j) : ∫ a, X j a ∂μ = 0 := P.bernoulli_summand_mean v k j
  have hv' (f : (P.Unit k → Bool) → ℝ) (hf : ∫ a, f a ∂μ = 0) :
      variance f μ = ∫ a, f a ^ 2 ∂μ := by
    rw [variance_eq_sub MemLp.of_discrete, hf, zero_pow (by decide : 2 ≠ 0), sub_zero]
    rfl
  have hmS : ∫ a, P.bernoulliRemainder v k i a ∂μ = 0 := by
    change ∫ a, ∑ j ∈ S, X j a ∂μ = _
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    simp only [hm, sum_const_zero]
  rw [← hv' _ hmS, ← hv' _ (hm i)]
  have heq : P.bernoulliRemainder v k i = ∑ j ∈ S, X j :=
    funext fun a => (map_sum (Pi.evalAddMonoidHom (fun _ => ℝ) a) X S).symm
  rw [heq, IndepFun.variance_sum (fun _ _ => MemLp.of_discrete)
    (fun _ _ _ _ hij => (P.bernoulli_summand_indep v k).indepFun hij)]
  change (∑ j ∈ univ.erase i, variance (X j) μ) + variance (X i) μ = _
  rw [sum_erase_add _ _ (mem_univ i)]
  simp only [hv' _ (hm _)]
  exact P.bernoulli_row_moment_sum v hv k

private theorem bernoulli_remainder_charFun_split (k : ℕ) (i : P.Unit k) (t : ℝ) :
    let μ := (P.bernoulliRow k).allocationMeasure
    let p : Set.Icc (0 : ℝ) 1 := ⟨P.samplingFraction k, (P.samplingFraction_pos k).le,
      (P.samplingFraction_lt_one k).le⟩
    charFun (μ.map (P.standardizedBernoulliTotal v k)) t =
      charFun (bernoulliMeasure (P.bernoulliSummand v k i true)
        (P.bernoulliSummand v k i false) p) t *
      charFun (μ.map (P.bernoulliRemainder v k i)) t := by
  dsimp only
  let μ := (P.bernoulliRow k).allocationMeasure
  let X (j : P.Unit k) (a : P.Unit k → Bool) := P.bernoulliSummand v k j (a j)
  let S := univ.erase i
  have heq : P.bernoulliRemainder v k i = ∑ j ∈ S, X j :=
    funext fun a => (map_sum (Pi.evalAddMonoidHom (fun _ => ℝ) a) X S).symm
  have hind : IndepFun (X i) (P.bernoulliRemainder v k i) μ := by
    rw [heq]
    exact ((P.bernoulli_summand_indep v k).indepFun_finsetSum_of_notMem
      (fun _ => measurable_of_finite _) (notMem_erase i univ)).symm
  have hsum : P.standardizedBernoulliTotal v k = fun a => X i a + P.bernoulliRemainder v k i a := by
    funext a
    rw [← P.bernoulli_summand_sum v k a, add_comm]
    exact (sum_erase_add _ _ (mem_univ i)).symm
  rw [hsum, hind.charFun_map_fun_add_eq_mul (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aemeasurable, Pi.mul_apply]
  congr 1
  rw [charFun_apply_real, integral_map (measurable_of_finite _).aemeasurable (by fun_prop),
    charFun_apply_real, integral_bernoulliMeasure]
  have hf (f : Bool → ℂ) :
      (∫ a, f (a i) ∂μ) = P.samplingFraction k • f true + (1 - P.samplingFraction k) • f false := by
    rw [show μ = Measure.pi (fun _ : P.Unit k =>
      bernoulliMeasure true false ⟨P.samplingFraction k, (P.samplingFraction_pos k).le,
        (P.samplingFraction_lt_one k).le⟩) from bernoulli_measure_eq_pi _ _ _]
    have h := measurePreserving_eval (fun _ : P.Unit k => bernoulliMeasure true false
      ⟨P.samplingFraction k, (P.samplingFraction_pos k).le, (P.samplingFraction_lt_one k).le⟩) i
    rw [← integral_map h.measurable.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
      h.map_eq, integral_bernoulliMeasure]
  exact hf (fun b => Complex.exp ((t : ℂ) * P.bernoulliSummand v k i b * Complex.I))


/-- A standard normal limit of the standardized treated mean forces the largest share of
centered squared mass to vanish. -/
theorem centeredSquareNegligible_of_normal
    (hv : ∀ k, 0 < popVar (v k)) (h1 : Tendsto P.n1 atTop atTop)
    (h0 : Tendsto P.n0 atTop atTop)
    (h : TendstoInDistribution (P.standardizedTreatedMean v) atTop id P.designMeasure
      (gaussianReal 0 1)) :
    P.CenteredSquareNegligible v := by
  let x (k : ℕ) (i : P.Unit k) := v k i - popMean (v k)
  let D (k : ℕ) := ∑ i, x k i ^ 2
  let M (k : ℕ) := sSup (Set.range (fun i => x k i ^ 2)) / D k
  have hD (k) : 0 < D k := P.centered_sq_sum_pos v hv k
  have hPop (k) : Nonempty (P.Unit k) :=
    Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (P.card_gt_one k))
  have hM (k) : 0 ≤ M k := by
    let i := (hPop k).some
    exact div_nonneg ((sq_nonneg _).trans (le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩))
      (hD k).le
  change Tendsto M atTop (𝓝 0)
  by_contra hn
  have hn' : ¬ ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, M k < ε := fun he =>
    hn (tendsto_order.2 ⟨fun _ hb => Eventually.of_forall fun k => hb.trans_le (hM k), he⟩)
  push Not at hn'
  obtain ⟨η, hη, hfreq⟩ := hn'
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hfreq
  have hunit (n : ℕ) : ∃ i : P.Unit (φ n), η / 2 ≤ x (φ n) i ^ 2 / D (φ n) := by
    by_contra! hi
    have : Nonempty (P.Unit (φ n)) := hPop (φ n)
    have hs : sSup (Set.range (fun i => x (φ n) i ^ 2)) ≤ η / 2 * D (φ n) := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩
      exact ((div_lt_iff₀ (hD (φ n))).1 (hi i)).le
    have hm := (div_le_iff₀ (hD (φ n))).2 hs
    exact (not_lt_of_ge (hbad n)) (hm.trans_lt (half_lt_self hη))
  choose i hi using hunit
  let p (n : ℕ) : Set.Icc (0 : ℝ) 1 := ⟨P.samplingFraction (φ n),
    (P.samplingFraction_pos _).le, (P.samplingFraction_lt_one _).le⟩
  let a (n : ℕ) := x (φ n) (i n) / P.sumSD v (φ n)
  let u (n : ℕ) := Real.sqrt (p n : ℝ) * Real.sqrt (1 - (p n : ℝ)) * a n
  let ρ (n : ℕ) := (P.bernoulliRow (φ n)).allocationMeasure
  let R (n : ℕ) := P.bernoulliRemainder v (φ n) (i n)
  let μ (n : ℕ) : ProbabilityMeasure ℝ :=
    ⟨(ρ n).map (R n), inferInstance⟩
  have hvar (n) :
      u n ^ 2 = ∫ b, P.bernoulliSummand v (φ n) (i n) (b (i n)) ^ 2 ∂ρ n := by
    rw [show ρ n = (P.bernoulliRow (φ n)).allocationMeasure from rfl,
      P.bernoulli_summand_second_moment]
    simp only [u, a, x, p, mul_pow, div_pow, Real.sq_sqrt (P.samplingFraction_pos _).le,
      Real.sq_sqrt (sub_pos.mpr (P.samplingFraction_lt_one _)).le]
    ring
  have hR (n) : (∫ b, R n b ^ 2 ∂ρ n) + u n ^ 2 =
      1 - (Fintype.card (P.Unit (φ n)) : ℝ)⁻¹ := by
    rw [hvar]
    exact P.bernoulli_remainder_second_moment v hv (φ n) (i n)
  have hu (n) : η / 4 ≤ u n ^ 2 ∧ u n ^ 2 ≤ 1 := by
    have hN : (2 : ℝ) ≤ Fintype.card (P.Unit (φ n)) := by exact_mod_cast P.card_gt_one (φ n)
    have hcoef : (1 : ℝ) / 2 ≤ 1 - (Fintype.card (P.Unit (φ n)) : ℝ)⁻¹ := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hN
      linarith
    constructor
    · rw [hvar, show ρ n = (P.bernoulliRow (φ n)).allocationMeasure from rfl,
        P.bernoulli_summand_moment_eq_share v hv]
      have hm := mul_le_mul hcoef (hi n) (half_pos hη).le
        ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hcoef)
      linarith only [hm]
    · linarith only [hR n, integral_nonneg (μ := ρ n) (fun b => sq_nonneg (R n b)),
        inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card (P.Unit (φ n))))]
  have hμ (n) : ∫⁻ z, ENNReal.ofReal (z ^ 2) ∂(μ n : Measure ℝ) ≤ ENNReal.ofReal (1 - η / 4) := by
    change ∫⁻ z, ENNReal.ofReal (z ^ 2) ∂((ρ n).map (R n)) ≤ _
    rw [lintegral_map (by fun_prop) (measurable_of_finite _),
      ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ fun z => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    linarith only [hR n, (hu n).1,
      inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card (P.Unit (φ n))))]
  have hβ (n) : varianceScaledBernoulli (p n) (u n) =
      bernoulliMeasure (P.bernoulliSummand v (φ n) (i n) true)
        (P.bernoulliSummand v (φ n) (i n) false) (p n) := by
    have hpos : 0 < (p n : ℝ) := P.samplingFraction_pos _
    have hqpos : 0 < 1 - (p n : ℝ) := sub_pos.mpr (P.samplingFraction_lt_one _)
    unfold varianceScaledBernoulli
    congr 1
    · simp only [bernoulliSummand, ↓reduceIte]
      conv_rhs => rw [mul_div_assoc]
      change u n * Real.sqrt (1 - (p n : ℝ)) / Real.sqrt (p n : ℝ) = (1 - (p n : ℝ)) * a n
      rw [show u n * Real.sqrt (1 - (p n : ℝ)) =
        Real.sqrt (p n : ℝ) * a n * Real.sqrt (1 - (p n : ℝ)) ^ 2 by dsimp only [u]; ring,
        Real.sq_sqrt hqpos.le]
      field_simp
    · simp only [bernoulliSummand, Bool.false_eq_true, ↓reduceIte, zero_sub]
      conv_rhs => rw [mul_div_assoc]
      change -u n * Real.sqrt (p n : ℝ) / Real.sqrt (1 - (p n : ℝ)) = -(p n : ℝ) * a n
      rw [show -u n * Real.sqrt (p n : ℝ) =
        -Real.sqrt (1 - (p n : ℝ)) * a n * Real.sqrt (p n : ℝ) ^ 2 by dsimp only [u]; ring,
        Real.sq_sqrt hpos.le]
      field_simp
  apply no_standard_normal_of_two_point_factor p u μ (η / 4) (by positivity) hu hμ
  intro t
  have hb := (P.tendstoInDistribution_treatedMean_iff_bernoulliTotal v hv h1 h0 _).1 h
  have ht := (hb.tendsto_charFun t).comp hφ.tendsto_atTop
  rw [Measure.map_id] at ht
  refine ht.congr fun n => ?_
  rw [hβ]
  exact P.bernoulli_remainder_charFun_split v (φ n) (i n) t

/-- A standard normal limit of the standardized treated mean implies the finite-population
Lindeberg condition when both arm sizes diverge and all population variances are positive. -/
theorem hajekLindebergCondition_of_normal
    (hv : ∀ k, 0 < popVar (v k)) (h1 : Tendsto P.n1 atTop atTop)
    (h0 : Tendsto P.n0 atTop atTop)
    (h : TendstoInDistribution (P.standardizedTreatedMean v) atTop id P.designMeasure
      (gaussianReal 0 1)) :
    P.HajekLindebergCondition v :=
  P.hajekLindebergCondition_of_normal_of_row_negligible v hv h1 h0
    (P.centeredSquareNegligible_of_normal v hv h1 h0 h) h

/-- With positive population variances and diverging arm sizes, the standardized treated mean
has a standard normal limit exactly under the finite-population Lindeberg condition. -/
theorem standardized_treated_mean_normal_iff_hajekLindebergCondition
    (hv : ∀ k, 0 < popVar (v k)) (h1 : Tendsto P.n1 atTop atTop)
    (h0 : Tendsto P.n0 atTop atTop) :
    TendstoInDistribution (P.standardizedTreatedMean v) atTop id P.designMeasure
      (gaussianReal 0 1) ↔ P.HajekLindebergCondition v :=
  ⟨P.hajekLindebergCondition_of_normal v hv h1 h0,
    P.standardized_treated_mean_tendstoInDistribution v⟩

end CausalInference.Randomized.PopulationSequence
