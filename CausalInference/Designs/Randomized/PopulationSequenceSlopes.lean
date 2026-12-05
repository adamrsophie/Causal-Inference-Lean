/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Designs.Randomized.PopulationSequenceMoments
public import CausalInference.Designs.Randomized.RegressionAdjustmentEstimated

/-!
# Within-arm regression slopes in finite population sequences

## Main definitions

* `PopulationSequence.BoundedFourthMoments`: a common bound on outcome and covariate moments.
* `PopulationSequence.populationCross` and `PopulationSequence.armCross`: centered cross
  moments with divisors equal to the population and arm sizes.

## Main results

* `PopulationSequence.arm_cross_variance_tendsto_zero`: vanishing design variances of
  within-arm centered cross moments.
* `PopulationSequence.arm_cross_consistent`: consistency of within-arm centered cross moments.
* `PopulationSequence.ols_slopes_consistent`: consistency of the within-arm regression slopes.
* `PopulationSequence.zero_ss_probability_tendsto_zero`: vanishing probability of a
  degenerate within-arm regression.
* `PopulationSequence.estimated_adjustment_consistent`: consistency of adjustment with
  separate fitted slopes.

## References

* D. A. Freedman (2008), On regression adjustments to experimental data,
  Advances in Applied Mathematics.
* W. Lin (2013), Agnostic notes on regression adjustments to experimental data:
  Reexamining Freedman's critique, The Annals of Applied Statistics.
* X. Li and P. Ding (2017), General Forms of Finite Population Central Limit Theorems
  with Applications to Causal Inference, Journal of the American Statistical Association.
-/

@[expose] public section

namespace CausalInference.Randomized

open Filter Finset
open scoped Topology

namespace PopulationSequence

variable (P : PopulationSequence)

/-- A common upper bound on the raw fourth moments of the covariate and both outcomes. -/
def BoundedFourthMoments (M : ℝ) : Prop :=
  ∀ k, popMean (fun i => P.covariate k i ^ 4) ≤ M ∧
    popMean (fun i => (P.outcomes k).y1 i ^ 4) ≤ M ∧
    popMean (fun i => (P.outcomes k).y0 i ^ 4) ≤ M

/-- The potential outcome vector corresponding to the designated arm. -/
def armOutcome (z : Bool) (k : ℕ) : P.Unit k → ℝ :=
  if z then (P.outcomes k).y1 else (P.outcomes k).y0

/-- The population mean of the centered product, using divisor `N`. -/
noncomputable def populationCross {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  popMean (fun i => x i * y i) - popMean x * popMean y

/-- The arm mean of the centered product, using the arm size as divisor. -/
noncomputable def armCross (z : Bool) (x y : ∀ k, P.Unit k → ℝ)
    (k : ℕ) (a : P.Unit k → Bool) : ℝ :=
  P.armMean z (fun j i => x j i * y j i) k a -
    P.armMean z x k a * P.armMean z y k a

/-- The two arm sizes ensure that the population contains more than one unit. -/
theorem card_gt_one (k : ℕ) : 1 < Fintype.card (P.Unit k) := by
  have := P.arm_sum k
  have := P.two_le_n1 k
  omega

private theorem pop_mean_mono {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (h : ∀ i, f i ≤ g i) : popMean f ≤ popMean g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)

private theorem abs_pop_mean_le {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    |popMean x| ≤ popMean (fun i => |x i|) := by
  rw [popMean, abs_mul, abs_of_nonneg (by positivity), popMean]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)

private theorem pop_second_le {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    popMean (fun i => x i ^ 2) ≤ 1 + popMean (fun i => x i ^ 4) := by
  rw [← popMean_const (ι := ι) (1 : ℝ), ← popMean_add]
  exact pop_mean_mono (fun i => by nlinarith [sq_nonneg (x i ^ 2 - 1)])

private theorem pop_abs_mean_le {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    |popMean x| ≤ 1 + popMean (fun i => x i ^ 2) := by
  rw [← popMean_const (ι := ι) (1 : ℝ), ← popMean_add]
  exact (abs_pop_mean_le x).trans (pop_mean_mono (fun i => by
    nlinarith only [sq_nonneg (|x i| - 1), sq_abs (x i)]))

private theorem pop_second_prod_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    popMean (fun i => (x i * y i) ^ 2) ≤
      (popMean (fun i => x i ^ 4) + popMean (fun i => y i ^ 4)) / 2 := by
  rw [div_eq_inv_mul, ← popMean_add, ← popMean_smul]
  exact pop_mean_mono (fun i => by norm_num; nlinarith only [sq_nonneg (x i ^ 2 - y i ^ 2)])

/-- A bound on a raw fourth moment implies a bound on the Neyman population variance. -/
theorem variance_le_of_fourth (v : ∀ k, P.Unit k → ℝ) {M : ℝ}
    (hv : ∀ k, popMean (fun i => v k i ^ 4) ≤ M) (k : ℕ) :
    popVar (v k) ≤ 2 * (1 + M) := by
  have : Nonempty (P.Unit k) := Fintype.card_pos_iff.mp (by have := P.card_gt_one k; omega)
  linarith [pop_var_le_two_second_moment (v k) (P.card_gt_one k), pop_second_le (v k), hv k]

private theorem abs_population_cross_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (x y : ι → ℝ) {M : ℝ} (hM : 0 ≤ M) (hx : popMean (fun i => x i ^ 4) ≤ M)
    (hy : popMean (fun i => y i ^ 4) ≤ M) :
    |populationCross x y| ≤ 1 + M + (2 + M) ^ 2 := by
  have hx' : |popMean x| ≤ 2 + M := by linarith [pop_abs_mean_le x, pop_second_le x]
  have hy' : |popMean y| ≤ 2 + M := by linarith [pop_abs_mean_le y, pop_second_le y]
  have hxy : |popMean (fun i => x i * y i)| ≤ 1 + M := by
    linarith [pop_abs_mean_le (fun i => x i * y i), pop_second_prod_le x y]
  unfold populationCross
  have h := abs_sub_le (popMean (fun i => x i * y i)) 0 (popMean x * popMean y)
  rw [sub_zero, zero_sub, abs_neg, abs_mul] at h
  nlinarith only [h, hxy, mul_le_mul hx' hy' (abs_nonneg _) (by positivity : 0 ≤ 2 + M)]

private theorem weighted_centered_cross {ι : Type*} [Fintype ι] (B x y : ι → ℝ) {n : ℕ}
    (hn : 0 < n) (hcount : ∑ i, B i = (n : ℝ)) :
    (∑ i, B i * (x i - regressionArmMean B n x) *
      (y i - regressionArmMean B n y)) =
      (n : ℝ) * (regressionArmMean B n (fun i => x i * y i) -
        regressionArmMean B n x * regressionArmMean B n y) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  let f (i : ι) := B i * (x i - regressionArmMean B n x) * (y i - regressionArmMean B n y)
  have hf (i : ι) : f i = B i * (x i * y i) -
      regressionArmMean B n x * (B i * y i) -
      regressionArmMean B n y * (B i * x i) +
      (regressionArmMean B n x * regressionArmMean B n y) * B i := by
    dsimp only [f]
    ring
  change (∑ i, f i) = _
  simp only [hf, sum_add_distrib, sum_sub_distrib, ← mul_sum, hcount, regressionArmMean]
  field_simp
  ring

private theorem arm_mean_sq_le (z : Bool) (v : ∀ k, P.Unit k → ℝ) (k : ℕ)
    {a : P.Unit k → Bool} (ha : a ∈ (P.design k).support) :
    (P.armMean z v k a) ^ 2 ≤ P.armMean z (fun j i => v j i ^ 2) k a := by
  have hn : (0 : ℝ) < P.armSize z k := by exact_mod_cast P.arm_size_pos z k
  have h := weighted_centered_cross (armInd z a) (v k) (v k)
    (P.arm_size_pos z k) (P.sum_arm_ind z k ha)
  have hnon : 0 ≤ (P.armSize z k : ℝ) * P.armCross z v v k a := by
    unfold armCross armMean
    rw [← h]
    apply sum_nonneg
    intro i _
    rw [mul_assoc, ← sq]
    apply mul_nonneg _ (sq_nonneg _)
    cases z <;> cases hi : a i <;> simp [armInd, treatInd, hi]
  have := nonneg_of_mul_nonneg_right hnon hn
  simpa only [armCross, ← sq, sub_nonneg] using this

/-- The fourth moment of the arm mean error tends to zero under a uniform fourth
moment bound and diverging arm sizes. -/
theorem arm_mean_fourth_error_tendsto_zero (z : Bool) (v : ∀ k, P.Unit k → ℝ) (M : ℝ)
    (hv : ∀ k, popMean (fun i => v k i ^ 4) ≤ M)
    (hn : Tendsto (P.armSize z) atTop atTop) :
    Tendsto (fun k => (P.design k).expect (fun a => (P.armMean z v k a - popMean (v k)) ^ 4))
      atTop (𝓝 0) := by
  let C := 2 * (1 + M) + 2 * (2 + M) ^ 2
  let e k a := P.armMean z v k a - popMean (v k)
  let r k a := P.armMean z (fun j i => v j i ^ 2) k a - popMean (fun i => v k i ^ 2)
  have hvar (k : ℕ) : popVar (fun i => v k i ^ 2) ≤ 2 * M := by
    have h := pop_var_le_two_second_moment (fun i => v k i ^ 2) (P.card_gt_one k)
    simp only [← pow_mul, show 2 * 2 = (4 : ℕ) from rfl] at h
    linarith only [h, hv k]
  have hE := P.arm_mean_mse_tendsto_zero z v _ (P.variance_le_of_fourth v hv) hn
  have hR := P.arm_mean_mse_tendsto_zero z (fun j i => v j i ^ 2) _ hvar hn
  have ht : Tendsto (fun k => 2 * C * (P.design k).expect (fun a => e k a ^ 2) +
      4 * (P.design k).expect (fun a => r k a ^ 2)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds (x := 2 * C)).mul hE).add ((tendsto_const_nhds (x := 4)).mul hR)
  refine squeeze_zero (fun k => (P.design k).expect_nonneg fun _ _ => by positivity)
    (fun k => ?_) ht
  rw [← Design.expect_mul_left, ← Design.expect_mul_left, ← Design.expect_add]
  apply Design.expect_mono
  intro a ha
  have : Nonempty (P.Unit k) := Fintype.card_pos_iff.mp (by have := P.card_gt_one k; omega)
  have hq : popMean (fun i => v k i ^ 2) ≤ 1 + M :=
    (pop_second_le (v k)).trans (add_le_add le_rfl (hv k))
  have hu : |popMean (v k)| ≤ 2 + M := by linarith [pop_abs_mean_le (v k)]
  have hu₂ := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hu₂
  have hs := P.arm_mean_sq_le z v k ha
  have hr := le_abs_self (r k a)
  have he : e k a ^ 2 ≤ C + 2 * |r k a| := by
    dsimp only [e, C]
    dsimp only [r] at hr
    nlinarith only [hq, hu₂, hs, hr, sq_nonneg (P.armMean z v k a + popMean (v k))]
  have hb := mul_le_mul_of_nonneg_right he (sq_nonneg (e k a))
  change e k a ^ 4 ≤ 2 * C * e k a ^ 2 + 4 * r k a ^ 2
  nlinarith only [hb, sq_nonneg (e k a ^ 2 - 2 * |r k a|), sq_abs (r k a)]

private theorem cross_sq_bound (r u v e₁ e₂ K : ℝ)
    (hu : u ^ 2 ≤ K) (hv : v ^ 2 ≤ K) :
    (r - (u * e₂ + v * e₁ + e₁ * e₂)) ^ 2 ≤
      4 * (r ^ 2 + K * (e₁ ^ 2 + e₂ ^ 2) + (1 / 2) * (e₁ ^ 4 + e₂ ^ 4)) := by
  let s := u * e₂
  let t := v * e₁
  let w := e₁ * e₂
  have h : (r - (s + t + w)) ^ 2 ≤ 4 * (r ^ 2 + s ^ 2 + t ^ 2 + w ^ 2) := by
    nlinarith only [sq_nonneg (r + s), sq_nonneg (r + t), sq_nonneg (r + w),
      sq_nonneg (s - t), sq_nonneg (s - w), sq_nonneg (t - w)]
  refine h.trans ?_
  dsimp only [s, t, w]
  nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg e₂),
    mul_le_mul_of_nonneg_right hv (sq_nonneg e₁), sq_nonneg (e₁ ^ 2 - e₂ ^ 2)]

private theorem arm_cross_mse_tendsto_zero (z : Bool) (x y : ∀ k, P.Unit k → ℝ)
    (M : ℝ) (hx : ∀ k, popMean (fun i => x k i ^ 4) ≤ M)
    (hy : ∀ k, popMean (fun i => y k i ^ 4) ≤ M)
    (hn : Tendsto (P.armSize z) atTop atTop) :
    Tendsto (fun k => (P.design k).expect
      (fun a => (P.armCross z x y k a - populationCross (x k) (y k)) ^ 2)) atTop (𝓝 0) := by
  let K := (2 + M) ^ 2
  let e₁ k a := P.armMean z x k a - popMean (x k)
  let e₂ k a := P.armMean z y k a - popMean (y k)
  let r k a := P.armMean z (fun j i => x j i * y j i) k a - popMean (fun i => x k i * y k i)
  have hp (k : ℕ) : popVar (fun i => x k i * y k i) ≤ 2 * M := by
    linarith [pop_var_le_two_second_moment (fun i => x k i * y k i) (P.card_gt_one k),
      pop_second_prod_le (x k) (y k), hx k, hy k]
  have hxy := P.arm_mean_mse_tendsto_zero z _ _ hp hn
  have hx₂ := P.arm_mean_mse_tendsto_zero z x _ (P.variance_le_of_fourth x hx) hn
  have hy₂ := P.arm_mean_mse_tendsto_zero z y _ (P.variance_le_of_fourth y hy) hn
  have hx₄ := P.arm_mean_fourth_error_tendsto_zero z x M hx hn
  have hy₄ := P.arm_mean_fourth_error_tendsto_zero z y M hy hn
  have ht : Tendsto (fun k => 4 * ((P.design k).expect (fun a => r k a ^ 2) +
      K * ((P.design k).expect (fun a => e₁ k a ^ 2) +
        (P.design k).expect (fun a => e₂ k a ^ 2)) +
      (1 / 2) * ((P.design k).expect (fun a => e₁ k a ^ 4) +
        (P.design k).expect (fun a => e₂ k a ^ 4)))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := (4 : ℝ))).mul
      ((hxy.add ((tendsto_const_nhds (x := K)).mul (hx₂.add hy₂))).add
        ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hx₄.add hy₄)))
  refine squeeze_zero (fun k => (P.design k).expect_nonneg fun _ _ => sq_nonneg _)
    (fun k => ?_) ht
  rw [← Design.expect_add, ← Design.expect_add, ← Design.expect_mul_left,
    ← Design.expect_mul_left, ← Design.expect_add, ← Design.expect_add, ← Design.expect_mul_left]
  apply Design.expect_mono
  intro a _
  have : Nonempty (P.Unit k) := Fintype.card_pos_iff.mp (by have := P.card_gt_one k; omega)
  have hb (q : P.Unit k → ℝ) (hq : popMean (fun i => q i ^ 4) ≤ M) : popMean q ^ 2 ≤ K := by
    have hq' : |popMean q| ≤ 2 + M := by linarith [pop_abs_mean_le q, pop_second_le q]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hq' 2
  have heq : P.armCross z x y k a - populationCross (x k) (y k) =
      r k a - (popMean (x k) * e₂ k a + popMean (y k) * e₁ k a + e₁ k a * e₂ k a) := by
    dsimp only [armCross, populationCross, r, e₁, e₂]
    ring
  rw [heq]
  exact cross_sq_bound _ _ _ _ _ _ (hb (x k) (hx k)) (hb (y k) (hy k))

/-- The design variance of the within-arm sample cross moment tends to zero under bounded
fourth moments and diverging arm sizes. Taking the same vector twice gives sample variance. -/
theorem arm_cross_variance_tendsto_zero (z : Bool) (x y : ∀ k, P.Unit k → ℝ)
    (M : ℝ) (hx : ∀ k, popMean (fun i => x k i ^ 4) ≤ M)
    (hy : ∀ k, popMean (fun i => y k i ^ 4) ≤ M)
    (hn : Tendsto (P.armSize z) atTop atTop) :
    Tendsto (fun k => (P.design k).variance (P.armCross z x y k)) atTop (𝓝 0) :=
  P.variance_tendsto_of_mse (P.arm_cross_mse_tendsto_zero z x y M hx hy hn)

/-- The within-arm sample cross moment is consistent for the population cross moment
under bounded fourth moments and diverging arm sizes. -/
theorem arm_cross_consistent (z : Bool) (x y : ∀ k, P.Unit k → ℝ) (M : ℝ)
    (hx : ∀ k, popMean (fun i => x k i ^ 4) ≤ M)
    (hy : ∀ k, popMean (fun i => y k i ^ 4) ≤ M)
    (hn : Tendsto (P.armSize z) atTop atTop) :
    P.IsDesignConsistent (P.armCross z x y) (fun k => populationCross (x k) (y k)) :=
  P.consistent_of_mse (P.arm_cross_mse_tendsto_zero z x y M hx hy hn)

private theorem population_cov_eq_cross {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (hN : 0 < Fintype.card ι) :
    popCov y x = (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) * populationCross x y := by
  have h := weighted_centered_cross (fun _ : ι => 1) x y hN (by simp)
  have hm (v : ι → ℝ) : regressionArmMean (fun _ : ι => 1) (Fintype.card ι) v =
      popMean v := by simp [regressionArmMean, popMean]
  simp only [one_mul, hm] at h
  unfold popCov
  rw [show (∑ i, (y i - popMean y) * (x i - popMean x)) =
    ∑ i, (x i - popMean x) * (y i - popMean y) from sum_congr rfl fun _ _ => mul_comm _ _]
  rw [h]
  unfold populationCross
  ring

private theorem pop_var_eq_cross {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hN : 0 < Fintype.card ι) :
    popVar x = (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) * populationCross x x := by
  rw [← population_cov_eq_cross x x hN]
  simp only [popVar, popCov, pow_two]

/-- Half the positive Neyman variance lower bound is a lower bound for the centered
population second moment, since `N / (N - 1) ≤ 2`. -/
theorem population_cross_lower (c : ℝ) (hc : 0 < c)
    (hx : ∀ k, c ≤ popVar (P.covariate k)) (k : ℕ) :
    c / 2 ≤ populationCross (P.covariate k) (P.covariate k) := by
  have hN := P.card_gt_one k
  have hN' : (1 : ℝ) < Fintype.card (P.Unit k) := by exact_mod_cast hN
  have hN2 : (2 : ℝ) ≤ Fintype.card (P.Unit k) := by exact_mod_cast hN
  have h := hx k
  rw [pop_var_eq_cross _ (by omega), div_mul_eq_mul_div,
    le_div_iff₀ (show 0 < (Fintype.card (P.Unit k) : ℝ) - 1 by linarith)] at h
  apply (le_of_mul_le_mul_left ?_ (show 0 < (Fintype.card (P.Unit k) : ℝ) by linarith))
  nlinarith only [h, mul_nonneg hc.le (sub_nonneg.mpr hN2)]

/-- The least-squares slope calculated from the outcomes observed in the designated arm. -/
noncomputable def sampleOlsSlope (z : Bool) (k : ℕ) (a : P.Unit k → Bool) : ℝ :=
  if z then (P.outcomes k).sampleTreatedOlsSlope (P.covariate k) a
  else (P.outcomes k).sampleControlOlsSlope (P.covariate k) a

/-- The within-arm sum of squares using the complete design arm count. -/
noncomputable def armCovariateSS (z : Bool) (k : ℕ) (a : P.Unit k → Bool) : ℝ :=
  regressionArmCovariateSS (armInd z a) (P.armSize z k) (P.covariate k)

/-- The within-arm sum of squares equals the centered second moment times the arm size. -/
theorem arm_covariate_ss_eq (z : Bool) (k : ℕ) {a : P.Unit k → Bool}
    (ha : a ∈ (P.design k).support) :
    P.armCovariateSS z k a =
      (P.armSize z k : ℝ) * P.armCross z P.covariate P.covariate k a := by
  have h := weighted_centered_cross (armInd z a) (P.covariate k) (P.covariate k)
    (P.arm_size_pos z k) (P.sum_arm_ind z k ha)
  simp only [armCovariateSS, regressionArmCovariateSS, armCross, armMean, pow_two]
  simpa only [mul_assoc] using h

private theorem slope_eq_arm_cross (z : Bool) (k : ℕ) {a : P.Unit k → Bool}
    (ha : a ∈ (P.design k).support) :
    P.sampleOlsSlope z k a =
      P.armCross z P.covariate (P.armOutcome z) k a /
        P.armCross z P.covariate P.covariate k a := by
  obtain ⟨h1, h0⟩ := P.design_counts k ha
  let n := P.armSize z k
  let B := armInd z a
  let x := P.covariate k
  let y := P.armOutcome z k
  have hsample : P.sampleOlsSlope z k a =
      (∑ i, B i * (x i - regressionArmMean B n x) * y i) / P.armCovariateSS z k a := by
    unfold sampleOlsSlope PotentialOutcomes.sampleTreatedOlsSlope
      PotentialOutcomes.sampleControlOlsSlope withinArmOlsSlope
    rw [h0, h1]
    have hb0 : armInd false a = (fun i => 1 - treatInd a i) := rfl
    have hb1 : armInd true a = treatInd a := rfl
    cases z
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte, B, n, x, y, armCovariateSS,
        armSize, hb0, hb1, armOutcome]
      congr 1
      apply sum_congr rfl
      intro i _
      cases hi : a i <;> simp [treatInd, PotentialOutcomes.observed, hi]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (P.arm_size_pos z k).ne'
  have hs : (∑ i, B i * (x i - regressionArmMean B n x) * y i) =
      (n : ℝ) * P.armCross z P.covariate (P.armOutcome z) k a := by
    have hs' (i : P.Unit k) : B i * (x i - regressionArmMean B n x) * y i =
        B i * (x i * y i) - regressionArmMean B n x * (B i * y i) := by ring
    simp only [hs', sum_sub_distrib, ← mul_sum, armCross, armMean]
    change _ = (n : ℝ) * (regressionArmMean B n (fun i => x i * y i) -
      regressionArmMean B n x * regressionArmMean B n y)
    simp only [regressionArmMean]
    field_simp
  rw [hsample, hs, P.arm_covariate_ss_eq z k ha]
  exact mul_div_mul_left _ _ hn

private theorem population_slope_eq_cross {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (hN : 1 < Fintype.card ι) :
    populationOlsSlope y x = populationCross x y / populationCross x x := by
  have hN' : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  rw [populationOlsSlope, population_cov_eq_cross x y (by omega), pop_var_eq_cross x (by omega)]
  exact mul_div_mul_left _ _ (div_ne_zero (by positivity) (by linarith))

/-- With bounded fourth moments and a positive variance lower bound, the probability of zero
within-arm covariate sum of squares tends to zero as the arm size diverges. -/
theorem zero_ss_probability_tendsto_zero (z : Bool) (M c : ℝ) (hc : 0 < c)
    (hm : P.BoundedFourthMoments M) (hx : ∀ k, c ≤ popVar (P.covariate k))
    (hn : Tendsto (P.armSize z) atTop atTop) :
    Tendsto (fun k => (P.design k).prob (fun a => P.armCovariateSS z k a = 0)) atTop (𝓝 0) := by
  have hm' k := (hm k).1
  have hV := P.arm_cross_consistent z P.covariate P.covariate M hm' hm' hn
  refine squeeze_zero (fun k => (P.design k).prob_nonneg _) (fun k => ?_)
    (hV (c / 2) (by positivity))
  apply Design.prob_mono
  intro a ha hzero
  have hn' : (P.armSize z k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (P.arm_size_pos z k).ne'
  rw [P.arm_covariate_ss_eq z k ha, mul_eq_zero, or_iff_right hn'] at hzero
  have h := P.population_cross_lower c hc hx k
  change c / 2 ≤ |P.armCross z P.covariate P.covariate k a -
    populationCross (P.covariate k) (P.covariate k)|
  rw [hzero, zero_sub, abs_neg, abs_of_pos ((by positivity : 0 < c / 2).trans_le h)]
  exact h

/-- Under bounded fourth moments and a positive covariate variance lower bound, the
within-arm slope concentrates around the population slope for its potential outcome. -/
theorem ols_slopes_consistent (z : Bool) (M c : ℝ) (hc : 0 < c)
    (hm : P.BoundedFourthMoments M) (hx : ∀ k, c ≤ popVar (P.covariate k))
    (hn : Tendsto (P.armSize z) atTop atTop) :
    P.IsDesignConsistent (P.sampleOlsSlope z)
      (fun k => populationOlsSlope (P.armOutcome z k) (P.covariate k)) := by
  have hnon : 0 ≤ popMean (fun i => P.covariate 0 i ^ 4) := by
    unfold popMean
    have hp (i : P.Unit 0) : 0 ≤ P.covariate 0 i ^ 4 := by
      nlinarith only [sq_nonneg (P.covariate 0 i ^ 2)]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => hp i)
  have hM := hnon.trans (hm 0).1
  have hmx k := (hm k).1
  have hmy (k : ℕ) : popMean (fun i => P.armOutcome z k i ^ 4) ≤ M := by
    cases z
    · exact (hm k).2.2
    · exact (hm k).2.1
  have hC := P.arm_cross_consistent z P.covariate (P.armOutcome z) M hmx hmy hn
  have hV := P.arm_cross_consistent z P.covariate P.covariate M hmx hmx hn
  have hl := P.population_cross_lower c hc hx
  have br (k : ℕ) : |populationCross (P.covariate k) (P.armOutcome z k) /
      populationCross (P.covariate k) (P.covariate k)| ≤
        (1 + M + (2 + M) ^ 2) / (c / 2) := by
    have : Nonempty (P.Unit k) := Fintype.card_pos_iff.mp (by have := P.card_gt_one k; omega)
    have hpos : 0 < c / 2 := by positivity
    rw [abs_div, abs_of_pos (hpos.trans_le (hl k))]
    exact (div_le_div_of_nonneg_right
      (abs_population_cross_le _ _ hM (hmx k) (hmy k)) (hpos.trans_le (hl k)).le).trans
      (div_le_div_of_nonneg_left (by positivity) hpos (hl k))
  have hR := P.consistent_div hC hV (c / 2) _ (by positivity) (by positivity) hl br
  intro ε hε
  refine squeeze_zero (fun k => (P.design k).prob_nonneg _) (fun k => ?_) (hR ε hε)
  apply Design.prob_mono
  intro a ha he
  dsimp only at he
  rw [P.slope_eq_arm_cross z k ha, population_slope_eq_cross _ _ (P.card_gt_one k)] at he
  exact he

private noncomputable def populationSlopeAdjusted (k : ℕ) (a : P.Unit k → Bool) : ℝ :=
  (P.outcomes k).diffInMeansAdjObs (P.covariate k)
    (populationOlsSlope (P.outcomes k).y1 (P.covariate k))
    (populationOlsSlope (P.outcomes k).y0 (P.covariate k)) a

private theorem population_slope_adjustment_consistent
    (h : Tendsto P.neymanUpper atTop (𝓝 0)) (c : ℝ) (hc : 0 < c)
    (hx : ∀ k, c ≤ popVar (P.covariate k)) :
    P.IsDesignConsistent P.populationSlopeAdjusted (fun k => (P.outcomes k).ate) := by
  intro ε hε
  refine squeeze_zero (g := fun k => P.neymanUpper k / ε ^ 2)
    (fun k => (P.design k).prob_nonneg _) (fun k => ?_)
    (by simpa only [zero_div] using h.div_const (ε ^ 2))
  let po := P.outcomes k
  let x := P.covariate k
  let b1 := populationOlsSlope po.y1 x
  let b0 := populationOlsSlope po.y0 x
  let f := po.diffInMeansAdj x b1 b0 (P.n1 k) (P.n0 k)
  have hn1 : 0 < P.n1 k := P.arm_size_pos true k
  have hn0 : 0 < P.n0 k := P.arm_size_pos false k
  have he : (P.design k).expect f = po.ate :=
    complete_diffInMeansAdj_unbiased _ _ _ _ (P.arm_sum k) hn1 hn0
  have hx' : ∃ i j, x i ≠ x j := by
    by_contra! hconst
    have hz := (popVar_eq_zero_iff x (P.card_gt_one k)).2 hconst
    exact (ne_of_gt (hc.trans_le (hx k))) hz
  calc
    _ ≤ (P.design k).prob (fun a => ε ≤ |f a - (P.design k).expect f|) := by
      apply Design.prob_mono
      intro a ha htail
      change a ∈ completeSupport (P.n1 k) at ha
      change ε ≤ |po.diffInMeansAdjObs x b1 b0 a - po.ate| at htail
      rw [he]
      change ε ≤ |po.diffInMeansAdj x b1 b0 (P.n1 k) (P.n0 k) a - po.ate|
      rwa [← diffInMeansAdjObs_eq_diffInMeansAdj po x b1 b0 (P.arm_sum k) ha]
    _ ≤ (P.design k).variance f / ε ^ 2 :=
      (P.design k).prob_abs_sub_expect_le_variance_div_sq f hε
    _ ≤ _ := div_le_div_of_nonneg_right
      ((variance_diffInMeansAdj_le_unadjusted po x (P.arm_sum k) hn1 hn0 hx').trans
        (neyman_variance_le po (P.arm_sum k) hn1 hn0)) (sq_nonneg ε)

private theorem arm_covariate_ss_nonneg (z : Bool) (k : ℕ) (a : P.Unit k → Bool) :
    0 ≤ P.armCovariateSS z k a := by
  apply sum_nonneg
  intro i _
  apply mul_nonneg _ (sq_nonneg _)
  cases z <;> cases hi : a i <;> simp [armInd, treatInd, hi]

/-- Adjustment with the two within-arm slopes is design consistent with bounded raw fourth
moments, a positive lower bound on the covariate variance, and diverging arm sizes. No limit
for the treatment fraction or population moments is required. -/
theorem estimated_adjustment_consistent (M c : ℝ) (hc : 0 < c)
    (hm : P.BoundedFourthMoments M) (hx : ∀ k, c ≤ popVar (P.covariate k))
    (h1 : Tendsto P.n1 atTop atTop) (h0 : Tendsto P.n0 atTop atTop) :
    P.IsDesignConsistent (fun k => (P.outcomes k).diffInMeansAdjEstimated (P.covariate k))
      (fun k => (P.outcomes k).ate) := by
  have hn (z : Bool) : Tendsto (P.armSize z) atTop atTop := by
    cases z
    · exact h0
    · exact h1
  have hupper := P.neymanUpper_tendsto_of_bounded (2 * (1 + M)) (fun k =>
    ⟨P.variance_le_of_fourth (fun j => (P.outcomes j).y1) (fun j => (hm j).2.1) k,
     P.variance_le_of_fourth (fun j => (P.outcomes j).y0) (fun j => (hm j).2.2) k⟩) h1 h0
  have hF := P.population_slope_adjustment_consistent hupper c hc hx
  let fixedErr k a := P.populationSlopeAdjusted k a - (P.outcomes k).ate
  let slopeErr z k a := P.sampleOlsSlope z k a -
    populationOlsSlope (P.armOutcome z k) (P.covariate k)
  let imbalance z k a := P.armMean z P.covariate k a - popMean (P.covariate k)
  have hFE : P.IsDesignConsistent fixedErr (fun _ => 0) := by
    intro ε hε
    simpa only [fixedErr, sub_zero] using hF ε hε
  have hS (z : Bool) : P.IsDesignConsistent (slopeErr z) (fun _ => 0) := by
    intro ε hε
    simpa only [slopeErr, sub_zero] using
      P.ols_slopes_consistent z M c hc hm hx (hn z) ε hε
  have hX (z : Bool) : P.IsDesignConsistent (imbalance z) (fun _ => 0) := by
    intro ε hε
    simpa only [imbalance, sub_zero] using
      P.arm_mean_consistent z P.covariate _ (P.variance_le_of_fourth _
        (fun j => (hm j).1)) (hn z) ε hε
  have hE (z : Bool) : P.IsDesignConsistent (fun k a => slopeErr z k a * imbalance z k a)
      (fun _ => 0) := by
    simpa only [zero_mul] using
      P.consistent_mul (hS z) (hX z) 0 le_rfl (fun _ => by simp) (fun _ => by simp)
  let err k a := fixedErr k a -
    (slopeErr true k a * imbalance true k a - slopeErr false k a * imbalance false k a)
  have hErr : P.IsDesignConsistent err (fun _ => 0) := by
    simpa only [err, sub_zero] using P.consistent_sub hFE (P.consistent_sub (hE true) (hE false))
  intro ε hε
  have hbad := P.tendsto_prob_or
    (P.zero_ss_probability_tendsto_zero true M c hc hm hx h1)
    (P.zero_ss_probability_tendsto_zero false M c hc hm hx h0)
  refine squeeze_zero (fun k => (P.design k).prob_nonneg _) (fun k => ?_)
    (P.tendsto_prob_or hbad (hErr ε hε))
  apply Design.prob_mono
  intro a ha htail
  by_cases hv1 : P.armCovariateSS true k a = 0
  · exact Or.inl (Or.inl hv1)
  by_cases hv0 : P.armCovariateSS false k a = 0
  · exact Or.inl (Or.inr hv0)
  obtain ⟨hc1, hc0⟩ := P.design_counts k ha
  have hp1 := lt_of_le_of_ne (P.arm_covariate_ss_nonneg true k a) (Ne.symm hv1)
  have hp0 := lt_of_le_of_ne (P.arm_covariate_ss_nonneg false k a) (Ne.symm hv0)
  change 0 < regressionArmCovariateSS (treatInd a) (P.n1 k) (P.covariate k) at hp1
  change 0 < regressionArmCovariateSS (fun i => 1 - treatInd a i) (P.n0 k)
    (P.covariate k) at hp0
  have eqErr := diffInMeansAdjEstimated_sub_ate (P.outcomes k) (P.covariate k) a
    (hc1 ▸ hp1) (hc0 ▸ hp0)
  rw [hc0, hc1] at eqErr
  have heq : (P.outcomes k).diffInMeansAdjEstimated (P.covariate k) a - (P.outcomes k).ate =
      err k a := by
    have h : _ - _ = fixedErr k a - slopeErr true k a * imbalance true k a +
        slopeErr false k a * imbalance false k a := eqErr
    rw [h]
    dsimp only [err]
    ring
  right
  change ε ≤ |err k a - 0|
  rw [sub_zero, ← heq]
  exact htail

end PopulationSequence

end CausalInference.Randomized
