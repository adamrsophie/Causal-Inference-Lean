/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.CommonEffect
public import CausalInference.BiasAnalysis.DistributionsExamples

/-!
# Power of the treatment by subgroup interaction test

A two arm trial of `N` patients with `1:1` allocation and a binary subgroup that holds a fraction
`f ∈ (0, 1)` of the patients. The four cell means `Y (a, g)` (arm `a`, subgroup `g`) are
pairwise uncorrelated with variances `σ² / n (a, g)`, where `n (a, g)` is the cell size. The
overall effect is estimated by the subgroup size weighted contrast
`f (Y(1,1) - Y(0,1)) + (1 - f) (Y(1,0) - Y(0,0))`, the interaction by the difference of the two
subgroup contrasts, and each subgroup effect by its own contrast.

A two sided test at critical value `z ≥ 0` of an estimate with law `N(θ, V)` rejects when
`|θ̂| > z √V`. Its power is `twoSidedPower (θ / √V) z = Φ(λ - z) + Φ(-λ - z)` with
`λ = θ / √V`, the noncentrality.

## Main definitions

* `cellSize N f`, `overallCoeff f`, `interactionCoeff`, `subgroupCoeff g`: the cell sizes and the
  coefficients of the three linear estimators.
* `twoSidedPower λ z`: the power of a two sided normal test with noncentrality `λ`.

## Main results

* `variance_overall_estimate`: the overall estimate has variance `4 σ² / N` for every `f`.
* `variance_interaction_estimate`: the interaction estimate has variance
  `4 σ² / (N f (1 - f))`; `variance_interaction_eq_four_mul` gives the factor `4` of Brookes et
  al. (2004) for equal subgroups, and `four_mul_variance_le_variance_interaction` shows that
  unequal subgroups only increase it, with equality only at `f = 1/2`.
* `variance_subgroup_estimate`: a subgroup effect estimate has variance `4 σ² / (N f)`, twice the
  overall variance for equal subgroups.
* `measureReal_lt_abs_gaussianReal`: the power of the two sided test is `twoSidedPower`.
* `interaction_noncentrality_eq`: with equal subgroups and an interaction `ψ δ`, the interaction
  noncentrality is `ψ / 2` times the overall one; `twoSidedPower_interaction_two` gives equal
  power for `ψ = 2`.
* `interaction_noncentrality_eq_iff`: with sample size `N'` the interaction test has the
  noncentrality of the overall test with sample size `N` iff `N' = N / (ψ² f (1 - f))`; for equal
  subgroups the inflation factor is `4 / ψ²`.
* `measureReal_symmDiff_of_indepSet`, `exactlyOne_le_half`: two independent tests that are each
  significant with probability `p` give exactly one significant result with probability
  `2 p (1 - p) ≤ 1/2`, with equality only at `p = 1/2`.
* `twoSidedPower_zero`: under the null the two sided test has size `2 (1 - Φ(z))`.

## References

* S. T. Brookes, E. Whitely, M. Egger, G. Davey Smith, P. A. Mulheran and T. J. Peters, Subgroup
  analyses in randomized trials: risks of subgroup-specific analyses; power and sample size for
  the interaction test, *Journal of Clinical Epidemiology* 57 (2004) 229 to 236.
-/

@[expose] public section

namespace CausalInference

namespace SubgroupInteraction

open MeasureTheory ProbabilityTheory Set

/-! ### Cell sizes and linear estimators -/

/-- The cell size `N/2 · f` (subgroup `true`) or `N/2 · (1 - f)` (subgroup `false`) under `1:1`
allocation; the cell index is `(arm, subgroup)`. -/
noncomputable def cellSize (N f : ℝ) (c : Bool × Bool) : ℝ :=
  N / 2 * if c.2 then f else 1 - f

/-- The sign of the arm: `1` for the experimental arm, `-1` for the control arm. -/
def armSign (c : Bool × Bool) : ℝ := if c.1 then 1 else -1

/-- Coefficients of the overall estimate `f (Y(1,1) - Y(0,1)) + (1 - f) (Y(1,0) - Y(0,0))`. -/
noncomputable def overallCoeff (f : ℝ) (c : Bool × Bool) : ℝ :=
  armSign c * if c.2 then f else 1 - f

/-- Coefficients of the interaction estimate `(Y(1,1) - Y(0,1)) - (Y(1,0) - Y(0,0))`. -/
def interactionCoeff (c : Bool × Bool) : ℝ := armSign c * if c.2 then 1 else -1

/-- Coefficients of the effect estimate `Y(1,g) - Y(0,g)` in subgroup `g`. -/
def subgroupCoeff (g : Bool) (c : Bool × Bool) : ℝ := armSign c * if c.2 = g then 1 else 0

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {Y : Bool × Bool → Ω → ℝ} {N f σ : ℝ}

private lemma sum_bool_bool (h : Bool × Bool → ℝ) :
    ∑ c, h c = h (true, true) + h (true, false) + h (false, true) + h (false, false) := by
  rw [Fintype.sum_prod_type]
  simp
  ring

/-- Variance of a linear estimator of the cell means. -/
private lemma variance_linear (hY : ∀ c, MemLp (Y c) 2 P)
    (hunc : ∀ c d, c ≠ d → cov[Y c, Y d; P] = 0)
    (hvar : ∀ c, Var[Y c; P] = σ ^ 2 / cellSize N f c) (k : Bool × Bool → ℝ) :
    Var[fun ω => ∑ c, k c * Y c ω; P] = ∑ c, k c ^ 2 * (σ ^ 2 / cellSize N f c) := by
  rw [MetaAnalysis.variance_sum_mul_of_uncorrelated hY hunc k]
  simp only [hvar]

/-- **The variance of the overall estimate** is `4 σ² / N`, whatever the subgroup fraction
`f ∈ (0, 1)`. -/
theorem variance_overall_estimate (hN : 0 < N) (hf1 : f < 1)
    (hY : ∀ c, MemLp (Y c) 2 P) (hunc : ∀ c d, c ≠ d → cov[Y c, Y d; P] = 0)
    (hvar : ∀ c, Var[Y c; P] = σ ^ 2 / cellSize N f c) :
    Var[fun ω => ∑ c, overallCoeff f c * Y c ω; P] = 4 * σ ^ 2 / N := by
  rw [variance_linear hY hunc hvar, sum_bool_bool]
  have : 1 - f ≠ 0 := by linarith
  simp only [overallCoeff, armSign, cellSize, Bool.false_eq_true, ↓reduceIte]
  field_simp
  ring

/-- **The variance of the interaction estimate** is `4 σ² / (N f (1 - f))`. -/
theorem variance_interaction_estimate (hN : 0 < N) (hf0 : 0 < f) (hf1 : f < 1)
    (hY : ∀ c, MemLp (Y c) 2 P) (hunc : ∀ c d, c ≠ d → cov[Y c, Y d; P] = 0)
    (hvar : ∀ c, Var[Y c; P] = σ ^ 2 / cellSize N f c) :
    Var[fun ω => ∑ c, interactionCoeff c * Y c ω; P] = 4 * σ ^ 2 / (N * f * (1 - f)) := by
  rw [variance_linear hY hunc hvar, sum_bool_bool]
  have : 1 - f ≠ 0 := by linarith
  simp only [interactionCoeff, armSign, cellSize, Bool.false_eq_true, ↓reduceIte]
  field_simp
  ring

/-- **The variance of a subgroup effect estimate** in the subgroup of fraction `f` is
`4 σ² / (N f)`. -/
theorem variance_subgroup_estimate (hN : 0 < N) (hf0 : 0 < f) (hf1 : f < 1)
    (hY : ∀ c, MemLp (Y c) 2 P) (hunc : ∀ c d, c ≠ d → cov[Y c, Y d; P] = 0)
    (hvar : ∀ c, Var[Y c; P] = σ ^ 2 / cellSize N f c) :
    Var[fun ω => ∑ c, subgroupCoeff true c * Y c ω; P] = 4 * σ ^ 2 / (N * f) := by
  rw [variance_linear hY hunc hvar, sum_bool_bool]
  have : 1 - f ≠ 0 := by linarith
  simp only [subgroupCoeff, armSign, cellSize, Bool.false_eq_true, ↓reduceIte]
  field_simp
  ring

/-- **The interaction estimate has four times the variance of the overall estimate** when the
subgroups have equal size. -/
theorem variance_interaction_eq_four_mul (hN : 0 < N)
    (hY : ∀ c, MemLp (Y c) 2 P) (hunc : ∀ c d, c ≠ d → cov[Y c, Y d; P] = 0)
    (hvar : ∀ c, Var[Y c; P] = σ ^ 2 / cellSize N (1 / 2) c) :
    Var[fun ω => ∑ c, interactionCoeff c * Y c ω; P] =
      4 * Var[fun ω => ∑ c, overallCoeff (1 / 2) c * Y c ω; P] := by
  rw [variance_interaction_estimate hN (by norm_num) (by norm_num) hY hunc hvar,
    variance_overall_estimate hN (by norm_num) hY hunc hvar]
  field_simp
  ring

/-- **Unequal subgroups inflate the interaction variance further**: the interaction variance is
at least four times the overall variance, with equality only for equal subgroups. -/
theorem four_mul_variance_le_variance_interaction (hN : 0 < N) (hf0 : 0 < f) (hf1 : f < 1)
    (hσ : σ ≠ 0) (hY : ∀ c, MemLp (Y c) 2 P) (hunc : ∀ c d, c ≠ d → cov[Y c, Y d; P] = 0)
    (hvar : ∀ c, Var[Y c; P] = σ ^ 2 / cellSize N f c) :
    4 * Var[fun ω => ∑ c, overallCoeff f c * Y c ω; P] ≤
        Var[fun ω => ∑ c, interactionCoeff c * Y c ω; P] ∧
      (4 * Var[fun ω => ∑ c, overallCoeff f c * Y c ω; P] =
        Var[fun ω => ∑ c, interactionCoeff c * Y c ω; P] ↔ f = 1 / 2) := by
  rw [variance_interaction_estimate hN hf0 hf1 hY hunc hvar,
    variance_overall_estimate hN hf1 hY hunc hvar]
  have hg : 0 < f * (1 - f) := mul_pos hf0 (by linarith)
  have hs : 0 < σ ^ 2 := by positivity
  have hq : f * (1 - f) ≤ 1 / 4 := by nlinarith [sq_nonneg (f - 1 / 2)]
  have e : 4 * σ ^ 2 / (N * f * (1 - f)) = 4 * (4 * σ ^ 2 / N) * (1 / (4 * (f * (1 - f)))) := by
    field_simp
  rw [e]
  have h1 : 1 ≤ 1 / (4 * (f * (1 - f))) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hpos : 0 < 4 * (4 * σ ^ 2 / N) := by positivity
  refine ⟨le_mul_of_one_le_right hpos.le h1, ?_⟩
  constructor
  · intro h
    have h2 : 1 / (4 * (f * (1 - f))) = 1 := by
      have := mul_left_cancel₀ hpos.ne' (h.symm.trans (mul_one _).symm)
      exact this
    rw [div_eq_one_iff_eq (by positivity)] at h2
    nlinarith [sq_nonneg (f - 1 / 2)]
  · intro h
    subst h
    norm_num

/-! ### Power of a two sided normal test -/

/-- The power `Φ(λ - z) + Φ(-λ - z)` of the two sided normal test with critical value `z` and
noncentrality `λ`. -/
noncomputable def twoSidedPower (l z : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (l - z) + cdf (gaussianReal 0 1) (-l - z)

/-- **The power of the two sided test.** If `θ̂ ~ N(θ, s²)` with `s > 0` and `z ≥ 0`, then
`P(|θ̂| > z s) = Φ(θ/s - z) + Φ(-θ/s - z)`. -/
theorem measureReal_lt_abs_gaussianReal (θ : ℝ) {s : ℝ} (hs : 0 < s) {v : NNReal}
    (hv : (v : ℝ) = s ^ 2) {z : ℝ} (hz : 0 ≤ z) :
    (gaussianReal θ v).real {x | z * s < |x|} = twoSidedPower (θ / s) z := by
  have hv0 : v ≠ 0 := by
    intro h; rw [h] at hv; simp at hv; nlinarith
  have := nullSingletonClass_gaussianReal (μ := θ) hv0
  have hset : {x : ℝ | z * s < |x|} = Ioi (z * s) ∪ Iio (-(z * s)) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio]
    constructor
    · intro h
      rcases le_or_gt 0 x with hx | hx
      · left; rwa [abs_of_nonneg hx] at h
      · right; rw [abs_of_neg hx] at h; linarith
    · rintro (h | h)
      · exact lt_of_lt_of_le h (le_abs_self x)
      · rw [abs_of_neg (by nlinarith)]; linarith
  have hdisj : Disjoint (Ioi (z * s)) (Iio (-(z * s))) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [mem_Ioi, mem_Iio] at h1 h2
    nlinarith
  rw [hset, measureReal_union hdisj measurableSet_Iio]
  have hA : (gaussianReal θ v).real (Ioi (z * s)) =
      1 - cdf (gaussianReal 0 1) ((z * s - θ) / s) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
    congr 1
    have := BiasAnalysis.Distributions.cdf_gaussianReal_affine θ hs hv ((z * s - θ) / s)
    rw [← this]
    congr 1
    field_simp
    ring
  have hB : (gaussianReal θ v).real (Iio (-(z * s))) =
      cdf (gaussianReal 0 1) ((-(z * s) - θ) / s) := by
    rw [measureReal_congr (Iio_ae_eq_Iic' (measure_singleton _)), ← cdf_eq_real]
    have := BiasAnalysis.Distributions.cdf_gaussianReal_affine θ hs hv ((-(z * s) - θ) / s)
    rw [← this]
    congr 1
    field_simp
    ring
  rw [hA, hB, twoSidedPower]
  have hneg := BiasAnalysis.Distributions.cdf_stdNormal_neg ((z * s - θ) / s)
  have e1 : -((z * s - θ) / s) = θ / s - z := by field_simp; ring
  have e2 : (-(z * s) - θ) / s = -(θ / s) - z := by field_simp; ring
  rw [e1] at hneg
  rw [e2, hneg]

/-- **Size under the null.** With noncentrality `0` the two sided test rejects with
probability `2 (1 - Φ(z))`. -/
theorem twoSidedPower_zero (z : ℝ) : twoSidedPower 0 z = 2 * (1 - cdf (gaussianReal 0 1) z) := by
  rw [twoSidedPower, zero_sub, neg_zero, zero_sub,
    BiasAnalysis.Distributions.cdf_stdNormal_neg]
  ring

/-- The power depends on the noncentrality only through its absolute value. -/
theorem twoSidedPower_neg (l z : ℝ) : twoSidedPower (-l) z = twoSidedPower l z := by
  rw [twoSidedPower, twoSidedPower, neg_neg]
  ring

/-- **The interaction noncentrality with equal subgroups.** If the overall estimate has
variance `V = 4 σ² / N` and the interaction estimate `4 V`, an interaction `θ = ψ δ` has
noncentrality `θ / √(4 V) = (ψ / 2) (δ / √V)`. -/
theorem interaction_noncentrality_eq (ψ δ V : ℝ) :
    ψ * δ / Real.sqrt (4 * V) = ψ / 2 * (δ / Real.sqrt V) := by
  rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

/-- **An interaction twice the overall effect is detected with the power of the overall test**
(equal subgroups). -/
theorem twoSidedPower_interaction_two (δ z V : ℝ) :
    twoSidedPower (2 * δ / Real.sqrt (4 * V)) z = twoSidedPower (δ / Real.sqrt V) z := by
  rw [interaction_noncentrality_eq 2 δ V]
  norm_num

/-- **Sample size for the interaction test.** Let the overall test use `N` patients and the
interaction test `N'` patients with subgroup fraction `f`, and let the interaction be `ψ δ` with
`ψ > 0`. The two noncentralities `δ / √(4 σ² / N)` and `ψ δ / √(4 σ² / (N' f (1 - f)))` agree
exactly when `N' = N / (ψ² f (1 - f))`. -/
theorem interaction_noncentrality_eq_iff {N N' ψ δ σ : ℝ} (hN : 0 < N) (hN' : 0 < N')
    (hf0 : 0 < f) (hf1 : f < 1) (hψ : 0 < ψ) (hδ : δ ≠ 0) (hσ : 0 < σ) :
    ψ * δ / Real.sqrt (4 * σ ^ 2 / (N' * f * (1 - f))) = δ / Real.sqrt (4 * σ ^ 2 / N) ↔
      N' = N / (ψ ^ 2 * (f * (1 - f))) := by
  have hg : 0 < f * (1 - f) := mul_pos hf0 (by linarith)
  have e : ∀ M : ℝ, 0 < M → Real.sqrt (4 * σ ^ 2 / M) = 2 * σ / Real.sqrt M := by
    intro M hM
    rw [Real.sqrt_div' _ hM.le, Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ.le,
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hM : 0 < N' * f * (1 - f) := by nlinarith
  rw [e _ hM, e _ hN]
  have hsN := Real.sqrt_pos.2 hN
  have hsM := Real.sqrt_pos.2 hM
  rw [div_div_eq_mul_div, div_div_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    have h1 : ψ * Real.sqrt (N' * f * (1 - f)) = Real.sqrt N := by
      have : (ψ * Real.sqrt (N' * f * (1 - f)) - Real.sqrt N) * (δ * (2 * σ)) = 0 := by
        linear_combination h
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h (mul_ne_zero hδ (by positivity))
    have h2 := congrArg (· ^ 2) h1
    simp only [mul_pow, Real.sq_sqrt hM.le, Real.sq_sqrt hN.le] at h2
    rw [eq_div_iff (by positivity)]
    linarith
  · intro h
    have h1 : ψ * Real.sqrt (N' * f * (1 - f)) = Real.sqrt N := by
      have hN2 : N = ψ ^ 2 * (N' * f * (1 - f)) := by
        rw [h]; field_simp
      rw [hN2, Real.sqrt_mul (sq_nonneg ψ), Real.sqrt_sq hψ.le]
    rw [← h1]
    ring

/-! ### Exactly one significant subgroup -/

/-- **Exactly one of two independent events.** If `A` and `B` are independent with
`P(A) = P(B) = p`, the probability that exactly one occurs is `2 p (1 - p)`. -/
theorem measureReal_symmDiff_of_indepSet [IsProbabilityMeasure P] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hind : IndepSet A B P) {p : ℝ}
    (hpA : P.real A = p) (hpB : P.real B = p) : P.real (symmDiff A B) = 2 * p * (1 - p) := by
  have hAB : P.real (A ∩ B) = p * p := by
    rw [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, hpA, hpB]
  have h1 := measureReal_inter_add_sdiff (μ := P) (s := A) hB
  have h2 := measureReal_inter_add_sdiff (μ := P) (s := B) hA
  rw [inter_comm] at h2
  rw [symmDiff_def, measureReal_union disjoint_sdiff_sdiff (hB.diff hA)]
  linarith

/-- **At most one half.** `2 p (1 - p) ≤ 1/2`, with equality only at `p = 1/2`. -/
theorem exactlyOne_le_half (p : ℝ) :
    2 * p * (1 - p) ≤ 1 / 2 ∧ (2 * p * (1 - p) = 1 / 2 ↔ p = 1 / 2) := by
  refine ⟨by nlinarith [sq_nonneg (p - 1 / 2)], ⟨fun h => ?_, fun h => by subst h; norm_num⟩⟩
  have : (p - 1 / 2) ^ 2 = 0 := by nlinarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

end SubgroupInteraction

end CausalInference
