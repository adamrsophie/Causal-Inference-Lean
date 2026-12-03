/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import CausalInference.BiasAnalysis.BiasedEstimates
public import CausalInference.Estimation.PosteriorLimitCoverage

/-!
# The adjusted indirect comparison: precision, heterogeneity, discrepancy and regression

The adjusted indirect comparison of `B` and `C` through a common comparator `A` subtracts the
pooled `B` versus `A` and `C` versus `A` estimates. Its mean and variance under independence are
`indirectEstimate` and `variance_indirectEstimate` in
`CausalInference.IndirectComparison.CommonComparator`; the discrepancy (node split) statistic
and its normal law are `inconsistencyEstimate` and `hasLaw_inconsistencyEstimate` in
`CausalInference.NetworkMetaAnalysis.NodeSplitting`; pooling the direct and indirect estimates by
inverse variance is `triangle_pooling` in `CausalInference.NetworkMetaAnalysis.Pooling`. This
file adds the following.

## Main results

* Precision. `four_div_le_inv_add_inv`, `inv_add_inv_eq_four_div_iff`: with `a` and `b` trials
  of the two comparisons against `A`, each of variance `σ²`, the indirect variance
  `σ² (1/a + 1/b)` is at least `4 σ² / (a + b)`, with equality iff `a = b`.
  `four_mul_le_add_of_inv_add_inv_le`: an indirect comparison as precise as a direct comparison
  of `m` similar trials needs `a + b ≥ 4 m` trials; `inv_add_inv_two_mul` shows that
  `a = b = 2 m` attains it. `naiveSE_ratio_bounds`: a standard error too small by the factor
  `1/√2` is about `30%` too small.
* Heterogeneity. `variance_sum_const_mul`: the variance of a linear combination of pairwise
  independent variables. `variance_indirect_randomEffects`: with `k` trials per comparison, trial
  estimates of variance `σ² + τ²_AB` and `σ² + τ²_AC`, the unweighted indirect estimate has
  variance `(2 σ² + τ²_AB + τ²_AC) / k`; `printed_sub_variance_indirect` is the difference with
  the expression `2 σ² / k + τ²_AB + τ²_AC`.
* Discrepancy test. `measureReal_lt_abs_of_hasLaw_gaussian`: for `X ∼ N(ω, s²)`,
  `P(|X| > c s) = Φ(-c - ω/s) + 1 - Φ(c - ω/s)`, the power of the two sided discrepancy test at
  critical value `c`; `measureReal_lt_abs_of_hasLaw_gaussian_zero` gives the level `2 (1 - Φ(c))`.
* Regression. `wlsSlope_indicator`: the weighted least squares slope of the trial estimates on
  an indicator of the comparison equals the difference of the two inverse variance pooled
  estimates; `variance_wlsSlope_indicator`: with independent estimates of variance `1 / wᵢ` its
  variance is `1 / W₁ + 1 / W₀`, the variance of the adjusted indirect comparison.
* Instances: `four_times_example`, `variance_indirect_randomEffects_example`,
  `discrepancyLevel_example`, `wlsSlope_indicator_example`, `variance_wlsSlope_indicator_example`.

## References

* A. M. Glenny, D. G. Altman, F. Song, C. Sakarovitch, J. J. Deeks, R. D'Amico, M. Bradburn and
  A. J. Eastwood, *Indirect comparisons of competing interventions*, Health Technology
  Assessment 9 (26) (2005).
* D. M. Caldwell, A. E. Ades and J. P. T. Higgins, *Simultaneous comparison of multiple
  treatments: combining direct and indirect evidence*, BMJ 331 (2005), 897 to 900.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal

namespace CausalInference

namespace AdjustedComparisonDiscrepancy

open BiasAnalysis BiasAnalysis.Distributions BiasAnalysis.BiasedEstimates PosteriorLimit

/-! ### Precision of the indirect comparison -/

/-- The indirect variance from `a` and `b` trials, `1/a + 1/b` (in units of `σ²`), is at least
`4 / (a + b)`. -/
theorem four_div_le_inv_add_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4 / (a + b) ≤ 1 / a + 1 / b := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a - b)]

/-- Equality in `four_div_le_inv_add_inv` holds iff the trials are split evenly. -/
theorem inv_add_inv_eq_four_div_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / a + 1 / b = 4 / (a + b) ↔ a = b := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    have : (a - b) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
  · rintro rfl; ring

/-- **Four times as many trials.** If an indirect comparison from `a` and `b` trials is at least
as precise as a direct comparison from `m` trials of the same size, `σ² (1/a + 1/b) ≤ σ² / m`,
then `a + b ≥ 4 m`. -/
theorem four_mul_le_add_of_inv_add_inv_le {a b m : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (h : 1 / a + 1 / b ≤ 1 / m) : 4 * m ≤ a + b := by
  have h1 := (four_div_le_inv_add_inv ha hb).trans h
  rw [div_le_div_iff₀ (by positivity) hm] at h1
  linarith

/-- The bound of `four_mul_le_add_of_inv_add_inv_le` is attained by `a = b = 2 m`. -/
theorem inv_add_inv_two_mul {m : ℝ} (hm : 0 < m) : 1 / (2 * m) + 1 / (2 * m) = 1 / m := by
  field_simp; ring

/-- **A standard error too small by the factor `1/√2`.** Ignoring the randomization halves the
variance of the comparison, so the standard error is multiplied by `1/√2`: it is too small by
`1 - 1/√2`, between `29%` and `30%`. -/
theorem naiveSE_ratio_bounds (σsq k : ℝ) :
    √(σsq / k) = (1 / √2) * √(2 * σsq / k) ∧ (0.29 : ℝ) < 1 - 1 / √2 ∧ 1 - 1 / √2 < (0.3 : ℝ) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [show 2 * σsq / k = 2 * (σsq / k) by ring, Real.sqrt_mul (by norm_num)]
    field_simp
  · have : √2 < 1.4286 := by nlinarith [Real.sqrt_nonneg 2]
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ h2]
    nlinarith
  · have : 1.4084 < √2 := by nlinarith [Real.sqrt_nonneg 2]
    rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ h2]
    nlinarith

/-- **Instance.** `10 + 10` indirect trials match `5` direct trials, while `6 + 12` do not. -/
theorem four_times_example :
    1 / (10 : ℝ) + 1 / 10 = 1 / 5 ∧ ¬ (1 / (6 : ℝ) + 1 / 12 ≤ 1 / 5) ∧
      4 / ((6 : ℝ) + 12) < 1 / 6 + 1 / 12 := by
  refine ⟨by norm_num, fun h => ?_, ?_⟩
  · have := four_mul_le_add_of_inv_add_inv_le (by norm_num) (by norm_num) (by norm_num) h
    norm_num at this
  · refine lt_of_le_of_ne (four_div_le_inv_add_inv (by norm_num) (by norm_num)) fun h => ?_
    have := (inv_add_inv_eq_four_div_iff (a := 6) (b := 12) (by norm_num) (by norm_num)).1 h.symm
    norm_num at this

/-! ### Between trial heterogeneity -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The variance of a linear combination of pairwise independent square integrable variables:
`Var(∑ cᵢ Xᵢ) = ∑ cᵢ² Var(Xᵢ)`. -/
theorem variance_sum_const_mul {ι : Type*} {X : ι → Ω → ℝ} (s : Finset ι) (c : ι → ℝ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hind : Set.Pairwise ↑s fun i j => X i ⟂ᵢ[μ] X j) :
    Var[fun ω => ∑ i ∈ s, c i * X i ω; μ] = ∑ i ∈ s, c i ^ 2 * Var[X i; μ] := by
  have h := IndepFun.variance_sum (μ := μ) (X := fun i ω => c i * X i ω) (s := s)
    (fun i hi => (hX i hi).const_mul (c i)) (fun i hi j hj hij =>
      (hind hi hj hij).comp (measurable_const_mul (c i)) (measurable_const_mul (c j)))
  have hfun : (fun ω => ∑ i ∈ s, c i * X i ω) = ∑ i ∈ s, (fun ω => c i * X i ω) := by
    ext ω; simp [Finset.sum_apply]
  rw [hfun, h]
  exact Finset.sum_congr rfl fun i _ => variance_const_mul _ _ _

/-- **Variance of the indirect estimate with heterogeneous trials.** Let `Y (true, i)` be the
`B` versus `A` estimate of trial `i` of the first comparison and `Y (false, i)` the `C` versus
`A` estimate of trial `i` of the second, `k` trials each, all independent. If a trial estimate
has variance `σ² + τ²_AB` (sampling variance plus between trial variance) in the first
comparison and `σ² + τ²_AC` in the second, the indirect estimate
`mean_i Y (true, i) - mean_i Y (false, i)` has variance `(2 σ² + τ²_AB + τ²_AC) / k`. -/
theorem variance_indirect_randomEffects {k : ℕ} (hk : 0 < k) {Y : Bool × Fin k → Ω → ℝ}
    (hY : ∀ j, MemLp (Y j) 2 μ) (hind : iIndepFun Y μ) {σsq τab τac : ℝ}
    (hab : ∀ i, Var[Y (true, i); μ] = σsq + τab) (hac : ∀ i, Var[Y (false, i); μ] = σsq + τac) :
    Var[fun ω => (∑ i, Y (true, i) ω) / k - (∑ i, Y (false, i) ω) / k; μ] =
      (2 * σsq + τab + τac) / k := by
  set c : Bool × Fin k → ℝ := fun j => if j.1 then 1 / k else -(1 / k) with hc
  have hfun : (fun ω => (∑ i, Y (true, i) ω) / k - (∑ i, Y (false, i) ω) / k) =
      fun ω => ∑ j ∈ (Finset.univ : Finset (Bool × Fin k)), c j * Y j ω := by
    ext ω
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [hc, ite_true, Bool.false_eq_true, ite_false, ← Finset.mul_sum, neg_mul,
      Finset.sum_neg_distrib]
    ring
  rw [hfun, variance_sum_const_mul _ c (fun j _ => hY j)
    (fun i _ j _ hij => hind.indepFun hij), Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [hc, ite_true, Bool.false_eq_true, ite_false, hab, hac, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, neg_sq]
  have hk' : (k : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The expression `2 σ² / k + τ²_AB + τ²_AC` exceeds the variance of
`variance_indirect_randomEffects` by `(τ²_AB + τ²_AC) (k - 1) / k`, which is positive when
`k > 1` and some between trial variance is positive. -/
theorem printed_sub_variance_indirect {k σsq τab τac : ℝ} (hk : 0 < k) :
    2 * σsq / k + τab + τac - (2 * σsq + τab + τac) / k = (τab + τac) * (k - 1) / k := by
  field_simp; ring

lemma hasLaw_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (m : ι → ℝ) (v : ι → ℝ≥0) (j : ι) :
    HasLaw (fun ω : ι → ℝ => ω j) (gaussianReal (m j) (v j))
      (Measure.pi fun i => gaussianReal (m i) (v i)) :=
  ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩

lemma iIndepFun_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (m : ι → ℝ) (v : ι → ℝ≥0) :
    iIndepFun (fun j (ω : ι → ℝ) => ω j) (Measure.pi fun i => gaussianReal (m i) (v i)) :=
  iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id

lemma memLp_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (m : ι → ℝ) (v : ι → ℝ≥0) (j : ι) :
    MemLp (fun ω : ι → ℝ => ω j) 2 (Measure.pi fun i => gaussianReal (m i) (v i)) :=
  (hasLaw_eval_pi_gaussianReal m v j).memLp (memLp_id_gaussianReal 2)

lemma variance_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (m : ι → ℝ) (v : ι → ℝ≥0) (j : ι) :
    Var[fun ω : ι → ℝ => ω j; Measure.pi fun i => gaussianReal (m i) (v i)] = v j := by
  rw [(hasLaw_eval_pi_gaussianReal m v j).variance_eq, variance_id_gaussianReal]

/-- **Instance.** Two trials per comparison, `σ² = 1`, `τ²_AB = 1/2`, `τ²_AC = 1/4`: the
indirect estimate has variance `(2 + 3/4) / 2 = 11/8`, not `2/2 + 3/4 = 7/4`. -/
theorem variance_indirect_randomEffects_example :
    let v : Bool × Fin 2 → ℝ≥0 := fun j => if j.1 then 3 / 2 else 5 / 4
    Var[fun ω : Bool × Fin 2 → ℝ => (∑ i, ω (true, i)) / 2 - (∑ i, ω (false, i)) / 2;
      Measure.pi fun j => gaussianReal 0 (v j)] = 11 / 8 ∧
      2 * (1 : ℝ) / 2 + 1 / 2 + 1 / 4 = 7 / 4 := by
  intro v
  refine ⟨?_, by norm_num⟩
  have h := variance_indirect_randomEffects (k := 2) (μ := Measure.pi fun j => gaussianReal 0 (v j))
    (by norm_num) (Y := fun j ω => ω j) (memLp_eval_pi_gaussianReal _ v)
    (iIndepFun_eval_pi_gaussianReal _ v) (σsq := 1) (τab := 1 / 2) (τac := 1 / 4)
    (fun i => by rw [variance_eval_pi_gaussianReal]; simp [v]; norm_num)
    (fun i => by rw [variance_eval_pi_gaussianReal]; simp [v]; norm_num)
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at h
  rw [h]
  norm_num

/-! ### Power of the discrepancy test -/

/-- **Power of the discrepancy test.** For a discrepancy statistic `X ∼ N(ω, s²)` with `s > 0`
and a critical value `c ≥ 0`, the two sided test that rejects when `|X| > c s` (that is
`|X / s| > c`) rejects with probability `Φ(-c - ω/s) + 1 - Φ(c - ω/s)`. -/
theorem measureReal_lt_abs_of_hasLaw_gaussian {X : Ω → ℝ} {ω₀ s c : ℝ} (hs : 0 < s)
    (hc : 0 ≤ c) {v : ℝ≥0} (hv : (v : ℝ) = s ^ 2) (hX : HasLaw X (gaussianReal ω₀ v) μ) :
    μ.real {ω | c * s < |X ω|} =
      cdf (gaussianReal 0 1) (-c - ω₀ / s) + (1 - cdf (gaussianReal 0 1) (c - ω₀ / s)) := by
  have hv0 : v ≠ 0 := fun h => by
    rw [h, NNReal.coe_zero] at hv
    exact (pow_pos hs 2).ne' hv.symm
  have := nullSingletonClass_gaussianReal (μ := ω₀) hv0
  have hset : {x : ℝ | c * s < |x|} = Iio (-(c * s)) ∪ Ioi (c * s) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor <;> rintro (h | h) <;> first | (left; linarith) | (right; linarith)
  have hdisj : Disjoint (Iio (-(c * s))) (Ioi (c * s)) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2
    nlinarith [mul_nonneg hc hs.le]
  have hpre : μ.real {ω | c * s < |X ω|} = (gaussianReal ω₀ v).real {x : ℝ | c * s < |x|} := by
    rw [← hX.map_eq, map_measureReal_apply_of_aemeasurable hX.aemeasurable
      (measurableSet_lt measurable_const continuous_abs.measurable)]
    rfl
  have hlo := cdf_gaussianReal_affine ω₀ hs hv (-c - ω₀ / s)
  have hhi := cdf_gaussianReal_affine ω₀ hs hv (c - ω₀ / s)
  rw [show ω₀ + s * (-c - ω₀ / s) = -(c * s) by field_simp; ring] at hlo
  rw [show ω₀ + s * (c - ω₀ / s) = c * s by field_simp; ring] at hhi
  rw [hpre, hset, measureReal_union hdisj measurableSet_Ioi, ← hlo, ← hhi, cdf_eq_real,
    cdf_eq_real, measureReal_congr Iio_ae_eq_Iic, ← compl_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic]

/-- **Level of the discrepancy test.** With no discrepancy, `ω = 0`, the test rejects with
probability `2 (1 - Φ(c))`. -/
theorem measureReal_lt_abs_of_hasLaw_gaussian_zero {X : Ω → ℝ} {s c : ℝ} (hs : 0 < s)
    (hc : 0 ≤ c) {v : ℝ≥0} (hv : (v : ℝ) = s ^ 2) (hX : HasLaw X (gaussianReal 0 v) μ) :
    μ.real {ω | c * s < |X ω|} = 2 * (1 - cdf (gaussianReal 0 1) c) := by
  rw [measureReal_lt_abs_of_hasLaw_gaussian hs hc hv hX, zero_div, sub_zero, sub_zero,
    cdf_gaussianReal_zero_one_neg]
  ring

/-- **Instance.** For a standard normal discrepancy statistic the test with critical value
`1.96` rejects with probability `2 (1 - Φ(1.96))`. -/
theorem discrepancyLevel_example :
    (gaussianReal 0 1).real {x : ℝ | 1.96 * 1 < |x|} = 2 * (1 - cdf (gaussianReal 0 1) 1.96) :=
  measureReal_lt_abs_of_hasLaw_gaussian_zero (X := id) one_pos (by norm_num) (by simp) HasLaw.id

/-! ### Weighted regression on an indicator of the comparison -/

/-- The inverse variance pooled estimate of the trials with `b i = t`. -/
noncomputable def pooledOn {k : ℕ} (b : Fin k → Bool) (t : Bool) (w y : Fin k → ℝ) : ℝ :=
  (∑ i, if b i = t then w i * y i else 0) / ∑ i, if b i = t then w i else 0

/-- The indicator `xᵢ = 1` if `b i` and `0` otherwise. -/
def indicatorOf {k : ℕ} (b : Fin k → Bool) (i : Fin k) : ℝ := if b i then 1 else 0

lemma sum_mul_sub_sq {k : ℕ} (w x : Fin k → ℝ) (a : ℝ) :
    ∑ i, w i * (x i - a) ^ 2 = ∑ i, w i * x i ^ 2 - 2 * a * ∑ i, w i * x i + a ^ 2 * ∑ i, w i := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma sum_mul_sub_mul_sub {k : ℕ} (w x y : Fin k → ℝ) (a c : ℝ) :
    ∑ i, w i * (x i - a) * (y i - c) =
      ∑ i, w i * x i * y i - a * ∑ i, w i * y i - c * ∑ i, w i * x i + a * c * ∑ i, w i := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Meta-regression on an indicator is the adjusted indirect comparison.** Let trial `i`
estimate the effect of `B` (if `b i`) or of `C` (otherwise) against the common comparator `A`,
with weight `wᵢ > 0`. The weighted least squares slope of the estimates on the indicator of `B`
trials equals the difference of the two inverse variance pooled estimates. -/
theorem wlsSlope_indicator {k : ℕ} (b : Fin k → Bool) (w y : Fin k → ℝ)
    (h1 : 0 < ∑ i, if b i = true then w i else 0) (h0 : 0 < ∑ i, if b i = false then w i else 0) :
    wlsSlope w (indicatorOf b) y = pooledOn b true w y - pooledOn b false w y := by
  set W1 := ∑ i, if b i = true then w i else 0 with hW1
  set W0 := ∑ i, if b i = false then w i else 0 with hW0
  set S1 := ∑ i, if b i = true then w i * y i else 0 with hS1
  set S0 := ∑ i, if b i = false then w i * y i else 0 with hS0
  have hW : ∑ i, w i = W1 + W0 := by
    rw [hW1, hW0, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by cases hb : b i <;> simp
  have hS : ∑ i, w i * y i = S1 + S0 := by
    rw [hS1, hS0, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by cases hb : b i <;> simp
  have hx : ∑ i, w i * indicatorOf b i = W1 :=
    Finset.sum_congr rfl fun i _ => by cases hb : b i <;> simp [indicatorOf, hb]
  have hx2 : ∑ i, w i * indicatorOf b i ^ 2 = W1 :=
    Finset.sum_congr rfl fun i _ => by cases hb : b i <;> simp [indicatorOf, hb]
  have hxy : ∑ i, w i * indicatorOf b i * y i = S1 :=
    Finset.sum_congr rfl fun i _ => by cases hb : b i <;> simp [indicatorOf, hb]
  have hWpos : 0 < W1 + W0 := by linarith
  unfold wlsSlope wSxx
  rw [sum_mul_sub_mul_sub, sum_mul_sub_sq, hxy, hx, hx2, hW, hS]
  simp only [wMean, hx, hW, hS, pooledOn]
  rw [← hW1, ← hW0, ← hS1, ← hS0]
  have h0' := h0.ne'
  have h1' := h1.ne'
  field_simp
  have e : W0 * W0⁻¹ = 1 := mul_inv_cancel₀ h0'
  linear_combination (W0 * S1 - W1 * S0) * e

/-- **Variance of the regression slope.** If the trial estimates are independent with variance
`1 / wᵢ`, the slope of `wlsSlope_indicator` has variance `1 / W₁ + 1 / W₀`, where `W₁` and `W₀`
are the total weights of the two comparisons: the variance of the adjusted indirect comparison
of the two pooled estimates. -/
theorem variance_wlsSlope_indicator {k : ℕ} (b : Fin k → Bool) {w : Fin k → ℝ}
    (hw : ∀ i, 0 < w i) {Y : Fin k → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 μ) (hind : iIndepFun Y μ)
    (hvar : ∀ i, Var[Y i; μ] = 1 / w i)
    (h1 : 0 < ∑ i, if b i = true then w i else 0) (h0 : 0 < ∑ i, if b i = false then w i else 0) :
    Var[fun ω => wlsSlope w (indicatorOf b) (fun i => Y i ω); μ] =
      1 / (∑ i, if b i = true then w i else 0) + 1 / ∑ i, if b i = false then w i else 0 := by
  set W1 := ∑ i, if b i = true then w i else 0 with hW1
  set W0 := ∑ i, if b i = false then w i else 0 with hW0
  set c : Fin k → ℝ := fun i => if b i = true then w i / W1 else -(w i / W0) with hc
  have hfun : (fun ω => wlsSlope w (indicatorOf b) (fun i => Y i ω)) =
      fun ω => ∑ i ∈ (Finset.univ : Finset (Fin k)), c i * Y i ω := by
    ext ω
    rw [wlsSlope_indicator b w _ h1 h0]
    simp only [pooledOn, ← hW1, ← hW0, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by cases hb : b i <;> simp [hc, hb] <;> ring
  rw [hfun, variance_sum_const_mul _ c (fun i _ => hY i) (fun i _ j _ hij => hind.indepFun hij)]
  have hterm : ∀ i, c i ^ 2 * Var[Y i; μ] =
      (if b i = true then w i else 0) / W1 ^ 2 + (if b i = false then w i else 0) / W0 ^ 2 := by
    intro i
    have := (hw i).ne'
    rw [hvar]
    cases hb : b i <;> simp [hc, hb] <;> field_simp
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.sum_div, ← hW1, ← hW0]
  field_simp

/-- **Instance.** Three trials: two of `B` versus `A` with weights `1, 3` and estimates `1, 2`,
one of `C` versus `A` with weight `2` and estimate `0`. The slope is `(1 + 6)/4 - 0 = 7/4`. -/
theorem wlsSlope_indicator_example :
    wlsSlope ![1, 3, 2] (indicatorOf ![true, true, false]) ![1, 2, 0] = 7 / 4 := by
  rw [wlsSlope_indicator _ _ _ (by simp [Fin.sum_univ_three]; norm_num)
    (by simp [Fin.sum_univ_three])]
  simp [pooledOn, Fin.sum_univ_three]
  norm_num

/-- **Instance.** With independent normal estimates of variances `1, 1/3, 1/2` in the design of
`wlsSlope_indicator_example`, the slope has variance `1/4 + 1/2 = 3/4`. -/
theorem variance_wlsSlope_indicator_example :
    Var[fun ω : Fin 3 → ℝ => wlsSlope ![1, 3, 2] (indicatorOf ![true, true, false])
        (fun i => ω i); Measure.pi fun i => gaussianReal 0 (![1, 1 / 3, 1 / 2] i)] = 3 / 4 := by
  have h := variance_wlsSlope_indicator (μ := Measure.pi fun i => gaussianReal 0
      (![1, 1 / 3, 1 / 2] i)) ![true, true, false] (w := ![1, 3, 2])
    (fun i => by fin_cases i <;> norm_num) (Y := fun i ω => ω i)
    (memLp_eval_pi_gaussianReal _ _) (iIndepFun_eval_pi_gaussianReal _ _)
    (fun i => by rw [variance_eval_pi_gaussianReal]; fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num) (by simp [Fin.sum_univ_three])
  rw [h]
  simp [Fin.sum_univ_three]
  norm_num

end AdjustedComparisonDiscrepancy

end CausalInference
