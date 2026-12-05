/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Designs.Randomized.RegressionAdjustment

/-!
# Exact error and bias of regression adjustment with fitted slopes

## Main definitions

* `PotentialOutcomes.sampleTreatedOlsSlope` and `PotentialOutcomes.sampleControlOlsSlope`:
  the slopes from separate regressions of observed outcomes on the covariate in each arm.
* `PotentialOutcomes.diffInMeansAdjEstimated`: the adjusted contrast using those slopes.

## Main results

* `diffInMeansAdjEstimated_sub_ate`: the difference between the fitted-slope error and the
  fixed population-slope error is the signed contrast of slope errors times arm imbalances.
* `complete_diffInMeansAdjEstimated_bias`: the exact design bias is the control covariance
  minus the treated covariance between the fitted slope and the covariate mean.

## References

* Winston Lin (2013), *Agnostic notes on regression adjustments to experimental data:
  Reexamining Freedman's critique*, The Annals of Applied Statistics.
-/

@[expose] public section

namespace CausalInference.Randomized

open Finset

variable {ι : Type*} [Fintype ι]

/-- The least-squares slope within the treated arm, using its realized size. -/
noncomputable def PotentialOutcomes.sampleTreatedOlsSlope (po : PotentialOutcomes ι)
    (x : ι → ℝ) (a : ι → Bool) : ℝ :=
  withinArmOlsSlope (treatInd a) (numTreated a) x (po.observed a)

/-- The least-squares slope within the control arm, using its realized size. -/
noncomputable def PotentialOutcomes.sampleControlOlsSlope (po : PotentialOutcomes ι)
    (x : ι → ℝ) (a : ι → Bool) : ℝ :=
  withinArmOlsSlope (fun i => 1 - treatInd a i) (Fintype.card ι - numTreated a) x (po.observed a)

/-- The adjusted contrast with separate within-arm least-squares slopes. When both arms have
covariate variation, `olsSlope_treat_interacted_eq` identifies it with the coefficient of the
treatment indicator in the interacted regression. -/
noncomputable def PotentialOutcomes.diffInMeansAdjEstimated (po : PotentialOutcomes ι)
    (x : ι → ℝ) (a : ι → Bool) : ℝ :=
  po.diffInMeansAdjObs x (po.sampleTreatedOlsSlope x a) (po.sampleControlOlsSlope x a) a

private theorem regressionArmMean_centered_of_ss_pos (B x : ι → ℝ) {n : ℕ}
    (hB : ∀ i, 0 ≤ B i) (hcount : ∑ i, B i = n)
    (hv : 0 < regressionArmCovariateSS B n x) :
    regressionArmMean B n (fun i => x i - popMean x) =
      regressionArmMean B n x - popMean x := by
  have hne : (n : ℝ) ≠ 0 := by
    intro hz
    have hzero := (sum_eq_zero_iff_of_nonneg fun i _ => hB i).mp (hcount.trans hz)
    simp [regressionArmCovariateSS, hzero] at hv
  simp only [regressionArmMean, mul_sub, sum_sub_distrib, ← sum_mul, hcount,
    mul_sub, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- At an allocation with variation in both arms, the fitted-slope estimation error is the
fixed population-slope error minus the treated slope error times the treated imbalance plus
the control slope error times the control imbalance. -/
theorem diffInMeansAdjEstimated_sub_ate (po : PotentialOutcomes ι) (x : ι → ℝ)
    (a : ι → Bool)
    (hv1 : 0 < regressionArmCovariateSS (treatInd a) (numTreated a) x)
    (hv0 : 0 < regressionArmCovariateSS (fun i => 1 - treatInd a i)
      (Fintype.card ι - numTreated a) x) :
    po.diffInMeansAdjEstimated x a - po.ate =
      (po.diffInMeansAdjObs x (populationOlsSlope po.y1 x) (populationOlsSlope po.y0 x) a -
        po.ate) - (po.sampleTreatedOlsSlope x a - populationOlsSlope po.y1 x) *
          (regressionArmMean (treatInd a) (numTreated a) x - popMean x) +
        (po.sampleControlOlsSlope x a - populationOlsSlope po.y0 x) *
          (regressionArmMean (fun i => 1 - treatInd a i)
            (Fintype.card ι - numTreated a) x - popMean x) := by
  have hle : numTreated a ≤ Fintype.card ι := by
    simpa only [numTreated, card_univ] using
      card_filter_le (univ : Finset ι) (fun i => a i = true)
  have hc : ∑ i, (1 - treatInd a i) = ((Fintype.card ι - numTreated a : ℕ) : ℝ) := by
    simp [sum_sub_distrib, ← numTreated_eq_sum, Nat.cast_sub hle]
  have h1 := regressionArmMean_centered_of_ss_pos _ x
    (fun i => by cases h : a i <;> simp [treatInd, h]) (numTreated_eq_sum a).symm hv1
  have h0 := regressionArmMean_centered_of_ss_pos _ x
    (fun i => by cases h : a i <;> simp [treatInd, h]) hc hv0
  unfold PotentialOutcomes.diffInMeansAdjEstimated PotentialOutcomes.diffInMeansAdjObs
    PotentialOutcomes.diffInMeansAdj
  rw [h1, h0]
  ring

variable [DecidableEq ι]

private theorem complete_expect_regressionArmMeans (x : ι → ℝ) {n1 n0 : ℕ}
    (hn : n1 + n0 = Fintype.card ι) (hn1 : 0 < n1) (hn0 : 0 < n0) :
    let d := completeDesign (ι := ι) n1 (by omega)
    d.expect (fun a => regressionArmMean (treatInd a) n1 x) = popMean x ∧
      d.expect (fun a => regressionArmMean (fun i => 1 - treatInd a i) n0 x) = popMean x := by
  dsimp only
  let d := completeDesign (ι := ι) n1 (by omega)
  have hN : 0 < Fintype.card ι := by omega
  have p1 (i : ι) : d.expect (fun a => treatInd a i) = n1 / Fintype.card ι :=
    completeDesign_inclusionProb n1 _ hN i
  have p0 (i : ι) : d.expect (fun a => 1 - treatInd a i) = n0 / Fintype.card ι := by
    rw [d.expect_sub, d.expect_const, p1, ← hn]
    push_cast
    have h : (0 : ℝ) < ↑n1 + ↑n0 := by exact_mod_cast (by omega : 0 < n1 + n0)
    field_simp
    ring
  have mean (B : (ι → Bool) → ι → ℝ) {n : ℕ} (hp : 0 < n)
      (hB : ∀ i, d.expect (fun a => B a i) = n / Fintype.card ι) :
      d.expect (fun a => regressionArmMean (B a) n x) = popMean x := by
    simp only [regressionArmMean, d.expect_mul_left, d.expect_sum]
    simp_rw [mul_comm (B _ _) (x _), d.expect_mul_left, hB]
    simp_rw [mul_comm (x _) (_ / _), ← mul_sum]
    rw [popMean, ← mul_assoc, div_eq_mul_inv, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'), one_mul]
  exact ⟨mean _ hn1 p1, mean _ hn0 p0⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem expect_slope_error_mul_imbalance (d : Design ι) (b m : (ι → Bool) → ℝ)
    (β μ : ℝ) (hm : d.expect m = μ) :
    d.expect (fun a => (b a - β) * (m a - μ)) = d.covariance b m := by
  rw [Design.covariance, hm]
  have hshift (c : ℝ) :
      d.expect (fun a => (b a - c) * (m a - μ)) = d.expect (fun a => b a * (m a - μ)) := by
    simp only [sub_mul, d.expect_sub, d.expect_mul_left, d.expect_const, hm, mul_sub]
    ring
  rw [hshift, hshift]

/-- If both within-arm covariate sums of squares are positive throughout the complete-design
support, the fitted-slope bias is the control slope and mean covariance minus the corresponding
treated covariance. -/
theorem complete_diffInMeansAdjEstimated_bias (po : PotentialOutcomes ι) (x : ι → ℝ)
    {n1 n0 : ℕ} (hn : n1 + n0 = Fintype.card ι) (hn1 : 0 < n1) (hn0 : 0 < n0)
    (hv : ∀ a ∈ completeSupport n1,
      0 < regressionArmCovariateSS (treatInd a) n1 x ∧
        0 < regressionArmCovariateSS (fun i => 1 - treatInd a i) n0 x) :
    let d := completeDesign (ι := ι) n1 (by omega)
    d.expect (po.diffInMeansAdjEstimated x) - po.ate =
      -d.covariance (po.sampleTreatedOlsSlope x) (fun a => regressionArmMean (treatInd a) n1 x) +
      d.covariance (po.sampleControlOlsSlope x)
        (fun a => regressionArmMean (fun i => 1 - treatInd a i) n0 x) := by
  dsimp only
  let d := completeDesign (ι := ι) n1 (by omega)
  let f := po.diffInMeansAdj x (populationOlsSlope po.y1 x) (populationOlsSlope po.y0 x) n1 n0
  let m1 := fun a => regressionArmMean (treatInd a) n1 x
  let m0 := fun a => regressionArmMean (fun i => 1 - treatInd a i) n0 x
  change d.expect (po.diffInMeansAdjEstimated x) - po.ate =
    -d.covariance (po.sampleTreatedOlsSlope x) m1 + d.covariance (po.sampleControlOlsSlope x) m0
  have pointwise (a : ι → Bool) (ha : a ∈ d.support) :
      po.diffInMeansAdjEstimated x a - po.ate =
        (f a - po.ate) - (po.sampleTreatedOlsSlope x a - populationOlsSlope po.y1 x) *
          (m1 a - popMean x) + (po.sampleControlOlsSlope x a - populationOlsSlope po.y0 x) *
          (m0 a - popMean x) := by
    have ht := mem_completeSupport.mp ha
    have hc : Fintype.card ι - numTreated a = n0 := by omega
    obtain ⟨hv1, hv0⟩ := hv a ha
    have h := diffInMeansAdjEstimated_sub_ate po x a (by rwa [ht]) (by rwa [hc])
    rwa [diffInMeansAdjObs_eq_diffInMeansAdj _ _ _ _ hn ha, hc, ht] at h
  obtain ⟨hm1, hm0⟩ := complete_expect_regressionArmMeans x hn hn1 hn0
  rw [← d.expect_const po.ate, ← d.expect_sub, d.expect_congr pointwise, d.expect_add,
    d.expect_sub, d.expect_sub, d.expect_const,
    complete_diffInMeansAdj_unbiased po x _ _ hn hn1 hn0,
    expect_slope_error_mul_imbalance d _ _ _ _ hm1,
    expect_slope_error_mul_imbalance d _ _ _ _ hm0, sub_self, zero_sub]

end CausalInference.Randomized
