/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Designs.Randomized.Neyman

/-!
# Regression adjustment under complete randomization

Fixed scalar coefficients adjust the observed arm means for imbalance in a covariate centered
at its population mean.

## Main definitions

* `PotentialOutcomes.adjust`: the pair of covariate-adjusted potential outcomes.
* `PotentialOutcomes.diffInMeansAdj` and `PotentialOutcomes.diffInMeansAdjObs`: the adjusted
  contrast with fixed and realized arm counts, respectively.
* `populationOlsSlope`, `withinArmOlsSlope`: the scalar least-squares slopes.
* `IsTreatmentOls`, `IsInteractedTreatmentOls`: the observed-data normal equations.

## Main results

* `diffInMeansAdj_eq_diffInMeans_adjust`: reduction to a difference in means.
* `ate_adjust`: the average treatment effect is invariant to adjustment.
* `complete_diffInMeansAdj_unbiased`, `neyman_variance_adj`: the design mean and variance.
* `diffInMeansAdj_eq_sub_mul`: reduction to one covariate imbalance coefficient.
* `variance_diffInMeansAdj_projCoef`, `variance_diffInMeansAdj_le`: the projection coefficient
  and the variance comparison for the population slopes.
* `olsSlope_treat_eq_diffInMeansObs`, `olsSlope_treat_interacted_eq`: the treatment
  coefficients in the unadjusted and interacted regressions.

## References

* Peng Ding (2024), *A First Course in Causal Inference*, Chapman & Hall/CRC.
* Winston Lin (2013), *Agnostic notes on regression adjustments to experimental data:
  Reexamining Freedman's critique*, The Annals of Applied Statistics.
-/

@[expose] public section

namespace CausalInference.Randomized

open Finset

variable {ι : Type*} [Fintype ι]

/-- The sum of a vector over an arm, divided by the supplied arm size. -/
noncomputable def regressionArmMean (B : ι → ℝ) (n : ℕ) (v : ι → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, B i * v i

/-- Subtract the arm-specific coefficient times the centered covariate from each outcome. -/
noncomputable def PotentialOutcomes.adjust (po : PotentialOutcomes ι) (x : ι → ℝ)
    (b1 b0 : ℝ) : PotentialOutcomes ι where
  y1 i := po.y1 i - b1 * (x i - popMean x)
  y0 i := po.y0 i - b0 * (x i - popMean x)

/-- Contrast the two adjusted observed outcome means. Each mean subtracts its coefficient
times the arm mean of the population-centered covariate, using the supplied arm size. -/
noncomputable def PotentialOutcomes.diffInMeansAdj (po : PotentialOutcomes ι) (x : ι → ℝ)
    (b1 b0 : ℝ) (n1 n0 : ℕ) (a : ι → Bool) : ℝ :=
  (regressionArmMean (treatInd a) n1 (po.observed a) -
    b1 * regressionArmMean (treatInd a) n1 (fun i => x i - popMean x)) -
  (regressionArmMean (fun i => 1 - treatInd a i) n0 (po.observed a) -
    b0 * regressionArmMean (fun i => 1 - treatInd a i) n0 (fun i => x i - popMean x))

/-- With fixed denominators the adjusted contrast equals the difference in means
of the adjusted potential outcomes for every assignment. -/
theorem diffInMeansAdj_eq_diffInMeans_adjust (po : PotentialOutcomes ι) (x : ι → ℝ)
    (b1 b0 : ℝ) (n1 n0 : ℕ) (a : ι → Bool) :
    po.diffInMeansAdj x b1 b0 n1 n0 a = (po.adjust x b1 b0).diffInMeans n1 n0 a := by
  have htreated (i : ι) :
      treatInd a i * (po.adjust x b1 b0).observed a i =
        treatInd a i * po.observed a i - b1 * (treatInd a i * (x i - popMean x)) := by
    cases h : a i <;> simp [treatInd, PotentialOutcomes.observed, PotentialOutcomes.adjust, h]
  have hcontrol (i : ι) :
      (1 - treatInd a i) * (po.adjust x b1 b0).observed a i =
        (1 - treatInd a i) * po.observed a i -
          b0 * ((1 - treatInd a i) * (x i - popMean x)) := by
    cases h : a i <;> simp [treatInd, PotentialOutcomes.observed, PotentialOutcomes.adjust, h]
  simp only [PotentialOutcomes.diffInMeansAdj, PotentialOutcomes.diffInMeans,
    regressionArmMean, htreated, hcontrol, sum_sub_distrib, ← mul_sum]
  ring

/-- Zero coefficients recover the unadjusted difference in means. -/
theorem diffInMeansAdj_zero (po : PotentialOutcomes ι) (x : ι → ℝ) (n1 n0 : ℕ) :
    po.diffInMeansAdj x 0 0 n1 n0 = po.diffInMeans n1 n0 := by
  funext a
  simp only [PotentialOutcomes.diffInMeansAdj, PotentialOutcomes.diffInMeans, regressionArmMean,
    zero_mul, sub_zero]

private theorem adjust_unitEffect (po : PotentialOutcomes ι) (x : ι → ℝ) (b1 b0 : ℝ) :
    (po.adjust x b1 b0).unitEffect =
      fun i => po.unitEffect i - (b1 - b0) * (x i - popMean x) := by
  funext i
  dsimp [PotentialOutcomes.adjust, PotentialOutcomes.unitEffect]
  ring

/-- Centering the covariate preserves the finite-population average treatment effect. -/
theorem ate_adjust [Nonempty ι] (po : PotentialOutcomes ι) (x : ι → ℝ) (b1 b0 : ℝ) :
    (po.adjust x b1 b0).ate = po.ate := by
  simp [PotentialOutcomes.ate, adjust_unitEffect, popMean_sub, popMean_smul, popMean_const]

variable [DecidableEq ι]

/-- For fixed coefficients, the adjusted contrast is design unbiased for the average effect. -/
theorem complete_diffInMeansAdj_unbiased (po : PotentialOutcomes ι) (x : ι → ℝ) (b1 b0 : ℝ)
    {n1 n0 : ℕ} (hn : n1 + n0 = Fintype.card ι) (hn1 : 0 < n1) (hn0 : 0 < n0) :
    (completeDesign n1 (by omega)).expect (po.diffInMeansAdj x b1 b0 n1 n0) = po.ate := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [funext (diffInMeansAdj_eq_diffInMeans_adjust po x b1 b0 n1 n0),
    complete_diffInMeans_unbiased _ hn hn1 hn0, ate_adjust]

/-- Neyman's exact variance formula applied to the adjusted outcomes and unit effects. -/
theorem neyman_variance_adj (po : PotentialOutcomes ι) (x : ι → ℝ) (b1 b0 : ℝ)
    {n1 n0 : ℕ} (hn : n1 + n0 = Fintype.card ι) (hn1 : 0 < n1) (hn0 : 0 < n0) :
    (completeDesign n1 (by omega)).variance (po.diffInMeansAdj x b1 b0 n1 n0) =
      popVar (po.adjust x b1 b0).y1 / n1 + popVar (po.adjust x b1 b0).y0 / n0 -
        popVar (fun i => po.unitEffect i - (b1 - b0) * (x i - popMean x)) / Fintype.card ι := by
  rw [funext (diffInMeansAdj_eq_diffInMeans_adjust po x b1 b0 n1 n0),
    neyman_variance _ hn hn1 hn0, PotentialOutcomes.varEffect, adjust_unitEffect]
  rfl

/-- The adjusted contrast computed using the realized arm counts. -/
noncomputable def PotentialOutcomes.diffInMeansAdjObs (po : PotentialOutcomes ι)
    (x : ι → ℝ) (b1 b0 : ℝ) (a : ι → Bool) : ℝ :=
  po.diffInMeansAdj x b1 b0 (numTreated a) (Fintype.card ι - numTreated a) a

/-- The realized and fixed denominators agree on the complete-randomization support. -/
theorem diffInMeansAdjObs_eq_diffInMeansAdj (po : PotentialOutcomes ι) (x : ι → ℝ)
    (b1 b0 : ℝ) {n1 n0 : ℕ} (hn : n1 + n0 = Fintype.card ι) {a : ι → Bool}
    (ha : a ∈ completeSupport n1) :
    po.diffInMeansAdjObs x b1 b0 a = po.diffInMeansAdj x b1 b0 n1 n0 a := by
  have h1 := mem_completeSupport.mp ha
  have h0 : Fintype.card ι - n1 = n0 := by omega
  simp only [PotentialOutcomes.diffInMeansAdjObs, h1, h0]

/-- On the complete-randomization support, the adjustment uses only the treated arm's
covariate imbalance and the single coefficient `(n0 * b1 + n1 * b0) / n0`. -/
theorem diffInMeansAdj_eq_sub_mul (po : PotentialOutcomes ι) (x : ι → ℝ) (b1 b0 : ℝ)
    {n1 n0 : ℕ} (hn : n1 + n0 = Fintype.card ι) (hn1 : 0 < n1) (hn0 : 0 < n0)
    {a : ι → Bool} (ha : a ∈ completeSupport n1) :
    po.diffInMeansAdj x b1 b0 n1 n0 a = po.diffInMeans n1 n0 a -
      ((n0 * b1 + n1 * b0) / n0) * (regressionArmMean (treatInd a) n1 x - popMean x) := by
  have h1 : (n1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn1.ne'
  have h0 : (n0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcount : ∑ i, treatInd a i = n1 := by
    rw [← numTreated_eq_sum, mem_completeSupport.mp ha]
  have hsum : ∑ i, (x i - popMean x) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, popMean]
    field_simp
    ring
  have hsplit : ∑ i, (1 - treatInd a i) * (x i - popMean x) =
      -(∑ i, treatInd a i * (x i - popMean x)) := by
    simp only [sub_mul, one_mul, sum_sub_distrib, hsum, zero_sub]
  have htreated : regressionArmMean (treatInd a) n1 (fun i => x i - popMean x) =
      regressionArmMean (treatInd a) n1 x - popMean x := by
    simp only [regressionArmMean, mul_sub, sum_sub_distrib, ← sum_mul, hcount]
    field_simp
  rw [← htreated]
  simp only [PotentialOutcomes.diffInMeansAdj, PotentialOutcomes.diffInMeans,
    regressionArmMean, hsplit]
  field_simp
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- The design expectation of the product of two centered assignment statistics. -/
def Design.covariance (d : Design ι) (f g : (ι → Bool) → ℝ) : ℝ :=
  d.expect fun a => (f a - d.expect f) * (g a - d.expect g)

omit [Fintype ι] [DecidableEq ι] in
private theorem variance_sub_scaled (d : Design ι) (f g : (ι → Bool) → ℝ) (c m : ℝ) :
    d.variance (fun a => f a - c * (g a - m)) =
      d.variance f - 2 * c * d.covariance f g + c ^ 2 * d.variance g := by
  simp only [Design.variance, Design.covariance, Design.expect_sub, Design.expect_mul_left,
    Design.expect_const]
  rw [d.expect_congr
    (g := fun a => (f a - d.expect f) ^ 2 -
      (2 * c) * ((f a - d.expect f) * (g a - d.expect g)) +
      c ^ 2 * (g a - d.expect g) ^ 2)
    (fun _ _ => by ring), d.expect_add, d.expect_sub, d.expect_mul_left, d.expect_mul_left]

/-- The adjusted design variance is quadratic in the single imbalance coefficient. -/
theorem variance_diffInMeansAdj_quadratic (po : PotentialOutcomes ι) (x : ι → ℝ) (b1 b0 : ℝ)
    {n1 n0 : ℕ} (hn : n1 + n0 = Fintype.card ι) (hn1 : 0 < n1) (hn0 : 0 < n0) :
    let d := completeDesign (ι := ι) n1 (by omega)
    let f := po.diffInMeans n1 n0
    let g := fun a => regressionArmMean (treatInd a) n1 x
    let c : ℝ := (n0 * b1 + n1 * b0) / n0
    d.variance (po.diffInMeansAdj x b1 b0 n1 n0) =
      d.variance f - 2 * c * d.covariance f g + c ^ 2 * d.variance g := by
  dsimp only
  rw [Design.variance_congr _ fun _ ha => diffInMeansAdj_eq_sub_mul po x b1 b0 hn hn1 hn0 ha]
  exact variance_sub_scaled _ _ _ _ _

omit [DecidableEq ι] in
/-- Finite-population covariance with divisor `N - 1`. -/
noncomputable def popCov (y x : ι → ℝ) : ℝ :=
  ((Fintype.card ι : ℝ) - 1)⁻¹ * ∑ i, (y i - popMean y) * (x i - popMean x)

omit [DecidableEq ι] in
/-- The population least-squares slope of `y` on `x` with an intercept, for nonconstant `x`. -/
noncomputable def populationOlsSlope (y x : ι → ℝ) : ℝ := popCov y x / popVar x

omit [DecidableEq ι] in
private theorem popCov_sub_left (y z x : ι → ℝ) :
    popCov (fun i => y i - z i) x = popCov y x - popCov z x := by
  simp only [popCov, popMean_sub, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

omit [DecidableEq ι] in
private theorem popVar_sub_centered [Nonempty ι] (y x : ι → ℝ) (c : ℝ) :
    popVar (fun i => y i - c * (x i - popMean x)) =
      popVar y - 2 * c * popCov y x + c ^ 2 * popVar x := by
  simp only [popVar, popCov, popMean_sub, popMean_smul, popMean_const, sub_self, mul_zero,
    sub_zero, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- The variance of the treated covariate mean is its finite-population variance multiplied
by the finite-population sampling factor `1/n1 - 1/N`. -/
theorem variance_treated_regressionArmMean (x : ι → ℝ)
    {n1 n0 : ℕ} (hn : n1 + n0 = Fintype.card ι) (hn1 : 0 < n1) (hn0 : 0 < n0) :
    (completeDesign n1 (by omega)).variance (fun a => regressionArmMean (treatInd a) n1 x) =
      popVar x * ((n1 : ℝ)⁻¹ - (Fintype.card ι : ℝ)⁻¹) := by
  let q : PotentialOutcomes ι := ⟨x, fun _ => 0⟩
  have hmean : q.diffInMeans n1 n0 = fun a => regressionArmMean (treatInd a) n1 x := by
    funext a
    simp only [PotentialOutcomes.diffInMeans_eq_linear, q, sum_const_zero, mul_zero, neg_zero,
      zero_add, regressionArmMean, mul_sum, div_eq_mul_inv]
    exact sum_congr rfl fun i _ => by ring
  rw [← hmean, neyman_variance q hn hn1 hn0]
  have heff : q.unitEffect = x := by
    funext i
    simp [q, PotentialOutcomes.unitEffect]
  rw [PotentialOutcomes.varEffect, heff]
  have hz : popVar (fun _ : ι => (0 : ℝ)) = 0 := popVar_const 0 _ (fun _ => rfl) (by omega)
  simp only [q, PotentialOutcomes.varTreated, PotentialOutcomes.varControl,
    hz, zero_div, add_zero]
  ring

/-- The treated covariate mean has positive design variance exactly when the population
covariate takes at least two distinct values. -/
theorem variance_treated_regressionArmMean_pos_iff (x : ι → ℝ)
    {n1 n0 : ℕ} (hn : n1 + n0 = Fintype.card ι) (hn1 : 0 < n1) (hn0 : 0 < n0) :
    0 < (completeDesign n1 (by omega)).variance (fun a => regressionArmMean (treatInd a) n1 x) ↔
      ∃ i j, x i ≠ x j := by
  have h1 : (0 : ℝ) < n1 := by exact_mod_cast hn1
  have hlt : (n1 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : n1 < Fintype.card ι)
  have hp : 0 < (n1 : ℝ)⁻¹ - (Fintype.card ι : ℝ)⁻¹ :=
    sub_pos.mpr (inv_strictAnti₀ h1 hlt)
  rw [variance_treated_regressionArmMean x hn hn1 hn0, mul_pos_iff_of_pos_right hp,
    lt_iff_le_and_ne, and_iff_right (popVar_nonneg x (by omega)), ne_comm,
    ne_eq, popVar_eq_zero_iff x (by omega)]
  push Not
  rfl

/-- The design projection coefficient is the arm-size-weighted combination of the two
population least-squares slopes. -/
theorem variance_diffInMeansAdj_projCoef (po : PotentialOutcomes ι) (x : ι → ℝ)
    {n1 n0 : ℕ} (hn : n1 + n0 = Fintype.card ι) (hn1 : 0 < n1) (hn0 : 0 < n0)
    (hx : ∃ i j, x i ≠ x j) :
    let d := completeDesign (ι := ι) n1 (by omega)
    let g := fun a => regressionArmMean (treatInd a) n1 x
    (n0 * populationOlsSlope po.y1 x + n1 * populationOlsSlope po.y0 x) / n0 =
      d.covariance (po.diffInMeans n1 n0) g / d.variance g := by
  dsimp only
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have h1 : (n1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn1.ne'
  have h0 : (n0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hN : (Fintype.card ι : ℝ) = n1 + n0 := by exact_mod_cast hn.symm
  have hN' : (n1 : ℝ) + n0 ≠ 0 := by positivity
  have hv := (variance_treated_regressionArmMean_pos_iff x hn hn1 hn0).mpr hx
  have hx0 : popVar x ≠ 0 := fun h => hx.elim fun i ⟨j, hij⟩ =>
    hij ((popVar_eq_zero_iff x (by omega)).mp h i j)
  have heff : po.unitEffect = fun i => po.y1 i - po.y0 i := rfl
  let d := completeDesign (ι := ι) n1 (show n1 ≤ Fintype.card ι by omega)
  let g := fun a => regressionArmMean (treatInd a) n1 x
  have hcov : d.covariance (po.diffInMeans n1 n0) g =
      popCov po.y1 x / n1 - (popCov po.y1 x - popCov po.y0 x) / Fintype.card ι := by
    have hq := variance_diffInMeansAdj_quadratic po x 1 0 hn hn1 hn0
    dsimp only at hq
    simp only [mul_one, mul_zero, add_zero, div_self h0, one_pow] at hq
    have ha := neyman_variance_adj po x 1 0 hn hn1 hn0
    rw [hq, neyman_variance po hn hn1 hn0, variance_treated_regressionArmMean x hn hn1 hn0] at ha
    have hcontrol : (po.adjust x 1 0).y0 = po.y0 := by
      funext i
      simp [PotentialOutcomes.adjust]
    rw [hcontrol] at ha
    change _ = popVar (fun i => po.y1 i - 1 * (x i - popMean x)) / n1 +
      popVar po.y0 / n0 -
        popVar (fun i => po.unitEffect i - (1 - 0) * (x i - popMean x)) / Fintype.card ι at ha
    simp only [sub_zero, popVar_sub_centered, PotentialOutcomes.varTreated,
      PotentialOutcomes.varControl, PotentialOutcomes.varEffect, heff, popCov_sub_left] at ha
    change (completeDesign n1 _).covariance (po.diffInMeans n1 n0) _ = _
    ring_nf at ha ⊢
    linarith only [ha]
  change _ = d.covariance _ g / d.variance g
  apply (eq_div_iff hv.ne').mpr
  rw [hcov, show d.variance g = _ from variance_treated_regressionArmMean x hn hn1 hn0, hN]
  unfold populationOlsSlope
  field_simp
  ring

/-- The increase above the projection variance is the squared coefficient error multiplied
by the design variance of the treated covariate mean. -/
theorem variance_diffInMeansAdj_completed_square (po : PotentialOutcomes ι) (x : ι → ℝ)
    (b1 b0 : ℝ) {n1 n0 : ℕ} (hn : n1 + n0 = Fintype.card ι) (hn1 : 0 < n1) (hn0 : 0 < n0)
    (hx : ∃ i j, x i ≠ x j) :
    let d := completeDesign (ι := ι) n1 (by omega)
    let f := po.diffInMeans n1 n0
    let g := fun a => regressionArmMean (treatInd a) n1 x
    let c : ℝ := (n0 * b1 + n1 * b0) / n0
    let C := d.covariance f g
    let V := d.variance g
    d.variance (po.diffInMeansAdj x b1 b0 n1 n0) =
      d.variance f - C ^ 2 / V + V * (c - C / V) ^ 2 := by
  dsimp only
  rw [variance_diffInMeansAdj_quadratic po x b1 b0 hn hn1 hn0]
  have hv := (variance_treated_regressionArmMean_pos_iff x hn hn1 hn0).mpr hx
  field_simp [hv.ne']
  ring

/-- The population least-squares slopes minimize the adjusted design variance among all
fixed coefficient pairs. -/
theorem variance_diffInMeansAdj_le (po : PotentialOutcomes ι) (x : ι → ℝ) (b1 b0 : ℝ)
    {n1 n0 : ℕ} (hn : n1 + n0 = Fintype.card ι) (hn1 : 0 < n1) (hn0 : 0 < n0)
    (hx : ∃ i j, x i ≠ x j) :
    (completeDesign n1 (by omega)).variance
      (po.diffInMeansAdj x (populationOlsSlope po.y1 x) (populationOlsSlope po.y0 x) n1 n0) ≤
      (completeDesign n1 (by omega)).variance (po.diffInMeansAdj x b1 b0 n1 n0) := by
  have hp := variance_diffInMeansAdj_projCoef po x hn hn1 hn0 hx
  rw [variance_diffInMeansAdj_completed_square po x _ _ hn hn1 hn0 hx,
    variance_diffInMeansAdj_completed_square po x b1 b0 hn hn1 hn0 hx]
  dsimp only at hp ⊢
  rw [hp, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  exact le_add_of_nonneg_right
    (mul_nonneg (Design.variance_nonneg _ _) (sq_nonneg _))

/-- The variance attained at the population slopes is no greater than the unadjusted
design variance. -/
theorem variance_diffInMeansAdj_le_unadjusted (po : PotentialOutcomes ι) (x : ι → ℝ)
    {n1 n0 : ℕ} (hn : n1 + n0 = Fintype.card ι) (hn1 : 0 < n1) (hn0 : 0 < n0)
    (hx : ∃ i j, x i ≠ x j) :
    (completeDesign n1 (by omega)).variance
      (po.diffInMeansAdj x (populationOlsSlope po.y1 x) (populationOlsSlope po.y0 x) n1 n0) ≤
      (completeDesign n1 (by omega)).variance (po.diffInMeans n1 n0) := by
  rw [← diffInMeansAdj_zero po x n1 n0]
  exact variance_diffInMeansAdj_le po x 0 0 hn hn1 hn0 hx

section ObservedOls

/-- The normal equations for regressing observed outcomes on an intercept and treatment. -/
def IsTreatmentOls (po : PotentialOutcomes ι) (a : ι → Bool) (α δ : ℝ) : Prop :=
  let r := fun i => po.observed a i - α - δ * treatInd a i
  (∑ i, r i) = 0 ∧ (∑ i, treatInd a i * r i) = 0

/-- The normal equations for regressing observed outcomes on an intercept, treatment, a
population-centered covariate, and its interaction with treatment. -/
noncomputable def IsInteractedTreatmentOls (po : PotentialOutcomes ι) (x : ι → ℝ)
    (a : ι → Bool) (α δ β γ : ℝ) : Prop :=
  let z := fun i => x i - popMean x
  let r := fun i => po.observed a i - α - δ * treatInd a i - β * z i - γ * (treatInd a i * z i)
  (∑ i, r i) = 0 ∧ (∑ i, treatInd a i * r i) = 0 ∧
    (∑ i, z i * r i) = 0 ∧ (∑ i, treatInd a i * z i * r i) = 0

/-- The within-arm sum of squared covariate deviations for the given arm indicator and size. -/
noncomputable def regressionArmCovariateSS (B : ι → ℝ) (n : ℕ) (x : ι → ℝ) : ℝ :=
  ∑ i, B i * (x i - regressionArmMean B n x) ^ 2

/-- The within-arm least-squares slope with an intercept. The denominator is positive
when the covariate varies within the arm. -/
noncomputable def withinArmOlsSlope (B : ι → ℝ) (n : ℕ) (x y : ι → ℝ) : ℝ :=
  (∑ i, B i * (x i - regressionArmMean B n x) * y i) / regressionArmCovariateSS B n x

omit [DecidableEq ι] in
private theorem controlInd_sum (a : ι → Bool) (h : numTreated a ≤ Fintype.card ι) :
    ∑ i, (1 - treatInd a i) = ((Fintype.card ι - numTreated a : ℕ) : ℝ) := by
  simp [sum_sub_distrib, ← numTreated_eq_sum, Nat.cast_sub h]

omit [DecidableEq ι] in
private theorem regressionArm_intercept (B z y : ι → ℝ) {n : ℕ} (α β : ℝ)
    (hcount : ∑ i, B i = n) (hn : 0 < n)
    (hI : ∑ i, B i * (y i - α - β * z i) = 0) :
    α = regressionArmMean B n y - β * regressionArmMean B n z := by
  have h : ∑ i, B i * (y i - α - β * z i) =
      (∑ i, B i * y i) - α * (∑ i, B i) - β * (∑ i, B i * z i) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h, hcount] at hI
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold regressionArmMean
  field_simp
  linarith only [hI]

omit [DecidableEq ι] in
/-- With both arms nonempty the treatment-only normal equations identify the treatment
slope as the observed difference in means. -/
theorem olsSlope_treat_eq_diffInMeansObs (po : PotentialOutcomes ι) (a : ι → Bool) (α δ : ℝ)
    (h1 : 0 < numTreated a) (h0 : numTreated a < Fintype.card ι)
    (hfit : IsTreatmentOls po a α δ) :
    δ = po.diffInMeansObs a := by
  let r := fun i => po.observed a i - α - δ * treatInd a i
  obtain ⟨hI, hT⟩ := hfit
  change ∑ i, r i = 0 at hI
  change ∑ i, treatInd a i * r i = 0 at hT
  have hC : ∑ i, (1 - treatInd a i) * r i = 0 := by
    simp only [sub_mul, one_mul, sum_sub_distrib, hI, hT, sub_self]
  have ht : ∑ i, treatInd a i * (po.observed a i - (α + δ) - 0 * 0) = 0 := by
    calc
      _ = ∑ i, treatInd a i * r i := by
        refine sum_congr rfl fun i _ => ?_
        cases hi : a i <;> simp [treatInd, hi, r, sub_sub]
      _ = 0 := hT
  have hc : ∑ i, (1 - treatInd a i) * (po.observed a i - α - 0 * 0) = 0 := by
    calc
      _ = ∑ i, (1 - treatInd a i) * r i := by
        refine sum_congr rfl fun i _ => ?_
        cases hi : a i <;> simp [treatInd, hi, r]
      _ = 0 := hC
  have e1 := regressionArm_intercept (treatInd a) (fun _ => 0) (po.observed a)
    (α + δ) 0 (numTreated_eq_sum a).symm h1 ht
  have e0 := regressionArm_intercept (fun i => 1 - treatInd a i) (fun _ => 0) (po.observed a)
    α 0 (controlInd_sum a h0.le) (Nat.sub_pos_of_lt h0) hc
  simp only [zero_mul, sub_zero] at e1 e0
  change δ = regressionArmMean (treatInd a) (numTreated a) (po.observed a) -
    regressionArmMean (fun i => 1 - treatInd a i) (Fintype.card ι - numTreated a) (po.observed a)
  linarith only [e1, e0]

omit [DecidableEq ι] in
private theorem regressionArm_slope (B x y : ι → ℝ) {n : ℕ} (m α β : ℝ)
    (hcount : ∑ i, B i = n) (hn : 0 < n) (hv : 0 < regressionArmCovariateSS B n x)
    (hI : ∑ i, B i * (y i - α - β * (x i - m)) = 0)
    (hX : ∑ i, B i * (x i - m) * (y i - α - β * (x i - m)) = 0) :
    β = withinArmOlsSlope B n x y := by
  let r := fun i => y i - α - β * (x i - m)
  let xm := regressionArmMean B n x
  have hcenter : ∑ i, B i * (x i - xm) = 0 := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hcount, xm, regressionArmMean]
    field_simp
    ring
  have hr : ∑ i, B i * (x i - xm) * r i = 0 := by
    calc
      _ = (∑ i, B i * (x i - m) * r i) - (xm - m) * (∑ i, B i * r i) := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [show (∑ i, B i * (x i - m) * r i) = 0 from hX,
        show (∑ i, B i * r i) = 0 from hI, mul_zero, sub_zero]
  have he : ∑ i, B i * (x i - xm) * r i =
      (∑ i, B i * (x i - xm) * y i) - β * regressionArmCovariateSS B n x -
        (α + β * (xm - m)) * (∑ i, B i * (x i - xm)) := by
    rw [regressionArmCovariateSS, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by dsimp [r, xm]; ring
  rw [hr, hcenter, mul_zero, sub_zero] at he
  exact (eq_div_iff hv.ne').mpr (by linarith only [he])

omit [DecidableEq ι] in
/-- With covariate variation in both arms, the interacted normal equations identify the
treatment slope as the observed contrast adjusted by the two within-arm OLS slopes. -/
theorem olsSlope_treat_interacted_eq (po : PotentialOutcomes ι) (x : ι → ℝ)
    (a : ι → Bool) (α δ β γ : ℝ) (h1 : 0 < numTreated a) (h0 : numTreated a < Fintype.card ι)
    (hv1 : 0 < regressionArmCovariateSS (treatInd a) (numTreated a) x)
    (hv0 : 0 < regressionArmCovariateSS (fun i => 1 - treatInd a i)
      (Fintype.card ι - numTreated a) x)
    (hfit : IsInteractedTreatmentOls po x a α δ β γ) :
    δ = po.diffInMeansAdjObs x
      (withinArmOlsSlope (treatInd a) (numTreated a) x (po.observed a))
      (withinArmOlsSlope (fun i => 1 - treatInd a i) (Fintype.card ι - numTreated a)
        x (po.observed a)) a := by
  let z := fun i => x i - popMean x
  let r := fun i => po.observed a i - α - δ * treatInd a i - β * z i - γ * (treatInd a i * z i)
  let r1 := fun i => po.observed a i - (α + δ) - (β + γ) * z i
  let r0 := fun i => po.observed a i - α - β * z i
  obtain ⟨hI, hT, hX, hTX⟩ := hfit
  change ∑ i, r i = 0 at hI
  change ∑ i, treatInd a i * r i = 0 at hT
  change ∑ i, z i * r i = 0 at hX
  change ∑ i, treatInd a i * z i * r i = 0 at hTX
  have ht (i : ι) : treatInd a i * r i = treatInd a i * r1 i := by
    cases hi : a i <;> simp [treatInd, hi, r, r1, add_mul, sub_sub, add_assoc]
  have hc (i : ι) : (1 - treatInd a i) * r i = (1 - treatInd a i) * r0 i := by
    cases hi : a i <;> simp [treatInd, hi, r, r0]
  have hC : ∑ i, (1 - treatInd a i) * r i = 0 := by
    simp only [sub_mul, one_mul, sum_sub_distrib, hI, hT, sub_self]
  have hCX : ∑ i, (1 - treatInd a i) * z i * r i = 0 := by
    simp only [sub_mul, one_mul, sum_sub_distrib, hX, hTX, sub_self]
  have hI1 : ∑ i, treatInd a i * r1 i = 0 := by simpa only [ht] using hT
  have hI0 : ∑ i, (1 - treatInd a i) * r0 i = 0 := by simpa only [hc] using hC
  have weighted (B s : ι → ℝ) (he : ∀ i, B i * r i = B i * s i)
      (h : ∑ i, B i * z i * r i = 0) : ∑ i, B i * z i * s i = 0 := by
    rw [← h]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_right_comm (B i) (z i) (s i), mul_right_comm (B i) (z i) (r i), he i]
  have hX1 := weighted (treatInd a) r1 ht hTX
  have hX0 := weighted (fun i => 1 - treatInd a i) r0 hc hCX
  have e1 := regressionArm_intercept (treatInd a) z (po.observed a)
    (α + δ) (β + γ) (numTreated_eq_sum a).symm h1 hI1
  have e0 := regressionArm_intercept (fun i => 1 - treatInd a i) z (po.observed a)
    α β (controlInd_sum a h0.le) (Nat.sub_pos_of_lt h0) hI0
  have b1 := regressionArm_slope (treatInd a) x (po.observed a) (popMean x) (α + δ) (β + γ)
    (numTreated_eq_sum a).symm h1 hv1 hI1 hX1
  have b0 := regressionArm_slope (fun i => 1 - treatInd a i) x (po.observed a) (popMean x) α β
    (controlInd_sum a h0.le) (Nat.sub_pos_of_lt h0) hv0 hI0 hX0
  rw [← b1, ← b0]
  unfold PotentialOutcomes.diffInMeansAdjObs PotentialOutcomes.diffInMeansAdj
  change δ = _ - (β + γ) * regressionArmMean (treatInd a) (numTreated a) z -
    (_ - β * regressionArmMean (fun i => 1 - treatInd a i) (Fintype.card ι - numTreated a) z)
  linarith only [e1, e0]

end ObservedOls

end CausalInference.Randomized
