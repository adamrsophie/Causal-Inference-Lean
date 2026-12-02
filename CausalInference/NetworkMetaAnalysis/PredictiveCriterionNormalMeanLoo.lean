/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.PredictiveCriterionNormalMean

/-!
# Leave one out cross validation in the normal mean model

Data `y₁, …, yₙ`, `n ≥ 2`, with density `φ(yᵢ; θ, s)` and a flat prior; `S = ∑ᵢ (yᵢ - ȳ)²`.

The posterior without `yᵢ` is `N(ȳ₋ᵢ, s/(n - 1))` with
`yᵢ - ȳ₋ᵢ = n (yᵢ - ȳ)/(n - 1)`, and
`lppd_loo = -n log(2π s)/2 + (n/2) log(1 - 1/n) - n S/(2 s (n - 1))`. The two differences
`(lppd - p_WAIC) - lppd_loo` are
`-(n/2) (log(1 + 1/n) + log(1 - 1/n)) - 1/(2n) + S/(s n (n² - 1))` for `p_WAIC2`, between
`S/(s n (n² - 1))` and `(S/s + 1/2)/(n (n² - 1))`, and
`(n/2) (log(1 + 1/n) - log(1 - 1/n)) - 1 + S/(s (n² - 1))` for `p_WAIC1`, between
`S/(s (n² - 1))` and `S/(s (n² - 1)) + 1/(3 (n² - 1))`.

## References

* A. Gelman, J. Hwang and A. Vehtari, *Understanding predictive information criteria for
  Bayesian models*, Statistics and Computing 24 (2014), 997 to 1016, section 4.1.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {ι : Type*} [Fintype ι]

/-! ### Leave one out -/

section LeaveOneOut

/-- The **mean without observation `i`**, `ȳ₋ᵢ = (∑ⱼ yⱼ - yᵢ)/(n - 1)`. -/
noncomputable def looMean (y : ι → ℝ) (i : ι) : ℝ :=
  ((∑ j, y j) - y i) / (Fintype.card ι - 1)

/-- The **flat posterior without observation `i`**, `N(ȳ₋ᵢ, s/(n - 1))`. -/
noncomputable def looMeanPosterior (s : ℝ) (y : ι → ℝ) (i : ι) : Measure ℝ :=
  gaussianReal (looMean y i) (s / (Fintype.card ι - 1)).toNNReal

variable {s : ℝ} (hs : 0 < s) (hn : 2 ≤ Fintype.card ι) (y : ι → ℝ)

include hn in
theorem card_sub_one_pos : (0 : ℝ) < Fintype.card ι - 1 := by
  have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  linarith

include hn in
/-- `yᵢ - ȳ₋ᵢ = n (yᵢ - ȳ)/(n - 1)`. -/
theorem sub_looMean (i : ι) :
    y i - looMean y i = Fintype.card ι * (y i - MetaAnalysis.regMean y) /
      (Fintype.card ι - 1) := by
  have h1 := card_sub_one_pos hn
  have h0 : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  rw [looMean, MetaAnalysis.regMean]
  field_simp
  ring

include hs hn

/-- **The leave one out `lppd` under the flat prior**:
`lppd_loo = -n log(2π s)/2 + (n/2) log(1 - 1/n) - n S/(2 s (n - 1))`. -/
theorem lppdLoo_looMeanPosterior :
    lppdLoo (looMeanPosterior s y) (normalMeanDensity s) y =
      -(Fintype.card ι * Real.log (2 * Real.pi * s)) / 2 +
        Fintype.card ι * Real.log (1 - 1 / Fintype.card ι) / 2 -
          Fintype.card ι * withinSS y / (2 * s * (Fintype.card ι - 1)) := by
  have h1 := card_sub_one_pos hn
  have hN : (0 : ℝ) < Fintype.card ι := by linarith
  have hv : 0 ≤ s / (Fintype.card ι - 1) := by positivity
  have hsv : 0 < s + s / (Fintype.card ι - 1) := by positivity
  have hpt : ∀ i, Real.log (predictiveDensity (looMeanPosterior s y i) (normalMeanDensity s)
      (y i)) = (-Real.log (2 * Real.pi * s) + Real.log (1 - 1 / Fintype.card ι)) / 2 -
        (Fintype.card ι / (2 * s * (Fintype.card ι - 1))) *
          (y i - MetaAnalysis.regMean y) ^ 2 := by
    intro i
    rw [looMeanPosterior, normalMeanDensity, predictiveDensity_normalDensity hs measurable_id hv
      Measure.map_id', log_gaussianPDFReal hsv]
    have e1 : 2 * Real.pi * (s + s / (Fintype.card ι - 1)) =
        (2 * Real.pi * s) / (1 - 1 / Fintype.card ι) := by
      field_simp
      ring
    have h2 : 0 < 1 - 1 / (Fintype.card ι : ℝ) := by
      rw [sub_pos, div_lt_one hN]
      linarith
    rw [e1, Real.log_div (by positivity) h2.ne', id, sub_looMean hn]
    field_simp
    ring
  rw [lppdLoo]
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← withinSS]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- **`p_loo` under the flat prior**: `lppd - lppd_loo =
-(n/2) (log(1 + 1/n) + log(1 - 1/n)) + n S/(s (n² - 1))`. -/
theorem lppd_sub_lppdLoo_flat :
    lppd (flatMeanPosterior s y) (normalMeanDensity s) y -
        lppdLoo (looMeanPosterior s y) (normalMeanDensity s) y =
      -(Fintype.card ι * (Real.log (1 + 1 / Fintype.card ι) +
        Real.log (1 - 1 / Fintype.card ι))) / 2 +
        Fintype.card ι * withinSS y / (s * ((Fintype.card ι : ℝ) ^ 2 - 1)) := by
  have h1 := card_sub_one_pos hn
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  rw [lppd_flatMeanPosterior hs, lppdLoo_looMeanPosterior hs hn]
  have h2 : (Fintype.card ι : ℝ) ^ 2 - 1 = (Fintype.card ι - 1) * (Fintype.card ι + 1) := by
    ring
  rw [h2]
  field_simp
  ring

/-- **The gap between `WAIC` with `p_WAIC2` and leave one out under the flat prior**:
`(lppd - p_WAIC2) - lppd_loo =
-(n/2) (log(1 + 1/n) + log(1 - 1/n)) - 1/(2n) + S/(s n (n² - 1))`. -/
theorem waic2_sub_lppdLoo_flat :
    lppd (flatMeanPosterior s y) (normalMeanDensity s) y -
        pWaic2 (flatMeanPosterior s y) (normalMeanDensity s) y -
        lppdLoo (looMeanPosterior s y) (normalMeanDensity s) y =
      (-(Fintype.card ι * (Real.log (1 + 1 / Fintype.card ι) +
        Real.log (1 - 1 / Fintype.card ι))) / 2 - 1 / (2 * Fintype.card ι)) +
        withinSS y / (s * Fintype.card ι * ((Fintype.card ι : ℝ) ^ 2 - 1)) := by
  have h1 := card_sub_one_pos hn
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have h3 : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 2 - 1 := by nlinarith
  have e := lppd_sub_lppdLoo_flat hs hn y
  rw [sub_right_comm, e, pWaic2_flatMeanPosterior hs]
  have hN : (0 : ℝ) < Fintype.card ι := by linarith
  field_simp
  ring

/-- **The gap between `WAIC` with `p_WAIC1` and leave one out under the flat prior**:
`(lppd - p_WAIC1) - lppd_loo = (n/2) (log(1 + 1/n) - log(1 - 1/n)) - 1 + S/(s (n² - 1))`. -/
theorem waic1_sub_lppdLoo_flat :
    lppd (flatMeanPosterior s y) (normalMeanDensity s) y -
        pWaic1 (flatMeanPosterior s y) (normalMeanDensity s) y -
        lppdLoo (looMeanPosterior s y) (normalMeanDensity s) y =
      (Fintype.card ι * (Real.log (1 + 1 / Fintype.card ι) -
        Real.log (1 - 1 / Fintype.card ι)) / 2 - 1) +
        withinSS y / (s * ((Fintype.card ι : ℝ) ^ 2 - 1)) := by
  have h1 := card_sub_one_pos hn
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have h3 : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 2 - 1 := by nlinarith
  have e := lppd_sub_lppdLoo_flat hs hn y
  rw [sub_right_comm, e, pWaic1_flatMeanPosterior hs]
  have hN : (0 : ℝ) < Fintype.card ι := by linarith
  have h2 : (Fintype.card ι : ℝ) ^ 2 - 1 = (Fintype.card ι - 1) * (Fintype.card ι + 1) := by
    ring
  rw [h2]
  field_simp
  ring

end LeaveOneOut

/-! ### Bounds on the constants -/

section Constants

/-- For `n ≥ 2`: `0 ≤ -(n/2) (log(1 + 1/n) + log(1 - 1/n)) - 1/(2n) ≤ 1/(2n (n² - 1))`. -/
theorem waic2_const_bounds {n : ℝ} (hn : 2 ≤ n) :
    0 ≤ -(n * (Real.log (1 + 1 / n) + Real.log (1 - 1 / n))) / 2 - 1 / (2 * n) ∧
      -(n * (Real.log (1 + 1 / n) + Real.log (1 - 1 / n))) / 2 - 1 / (2 * n) ≤
        1 / (2 * n * (n ^ 2 - 1)) := by
  have hn0 : 0 < n := by linarith
  have hq : 0 < 1 - 1 / n ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith
  have e : Real.log (1 + 1 / n) + Real.log (1 - 1 / n) = Real.log (1 - 1 / n ^ 2) := by
    have h1 : 0 < 1 + 1 / n := by positivity
    have h2 : 0 < 1 - 1 / n := by
      rw [sub_pos, div_lt_one hn0]
      linarith
    rw [← Real.log_mul h1.ne' h2.ne']
    congr 1
    field_simp
    ring
  rw [e]
  have up := Real.log_le_sub_one_of_pos hq
  have lo := Real.one_sub_inv_le_log_of_pos hq
  have hd : 0 < n ^ 2 - 1 := by nlinarith
  constructor
  · have h1 : n * Real.log (1 - 1 / n ^ 2) ≤ n * (1 - 1 / n ^ 2 - 1) :=
      mul_le_mul_of_nonneg_left up hn0.le
    have h2 : n * (1 - 1 / n ^ 2 - 1) = -(1 / n) := by field_simp; ring
    have h3 : 1 / (2 * n) = (1 / n) / 2 := by field_simp
    linarith
  · have e2 : 1 - (1 - 1 / n ^ 2)⁻¹ = -(1 / (n ^ 2 - 1)) := by
      field_simp
      ring
    rw [e2] at lo
    have : -(n * Real.log (1 - 1 / n ^ 2)) / 2 ≤ n / (2 * (n ^ 2 - 1)) := by
      have := mul_le_mul_of_nonneg_left lo hn0.le
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : n * (1 / (n ^ 2 - 1)) * (n ^ 2 - 1) = n := by field_simp
      nlinarith
    have e3 : n / (2 * (n ^ 2 - 1)) - 1 / (2 * n) = 1 / (2 * n * (n ^ 2 - 1)) := by
      field_simp
      ring
    linarith

/-- For `n ≥ 2`: `0 ≤ (n/2) (log(1 + 1/n) - log(1 - 1/n)) - 1 ≤ 1/(3 (n² - 1))`. -/
theorem waic1_const_bounds {n : ℝ} (hn : 2 ≤ n) :
    0 ≤ n * (Real.log (1 + 1 / n) - Real.log (1 - 1 / n)) / 2 - 1 ∧
      n * (Real.log (1 + 1 / n) - Real.log (1 - 1 / n)) / 2 - 1 ≤ 1 / (3 * (n ^ 2 - 1)) := by
  have hn0 : 0 < n := by linarith
  set x : ℝ := 1 / n with hx
  have x0 : 0 ≤ x := by positivity
  have x1 : x < 1 := by rw [hx, div_lt_one hn0]; linarith
  have hax : |x| < 1 := by rw [abs_of_nonneg x0]; exact x1
  have hf := Real.hasSum_log_sub_log_of_abs_lt_one hax
  have hf0 : ∀ k : ℕ, 0 ≤ (2 : ℝ) * (1 / (2 * k + 1)) * x ^ (2 * k + 1) := fun k => by
    positivity
  have hnx : n * x = 1 := by rw [hx]; field_simp
  constructor
  · have := le_hasSum hf 0 fun k _ => hf0 k
    simp only [CharP.cast_eq_zero, mul_zero, zero_add, div_one, mul_one, pow_one] at this
    nlinarith
  · have hx2 : x ^ 2 < 1 := by nlinarith
    have hg1 : HasSum (fun k : ℕ => (2 / 3 * x) * (x ^ 2) ^ k) (2 / 3 * x * (1 - x ^ 2)⁻¹) :=
      (hasSum_geometric_of_lt_one (sq_nonneg x) hx2).mul_left _
    have hg2 : HasSum (fun k : ℕ => if k = 0 then 4 / 3 * x else 0) (4 / 3 * x) :=
      hasSum_ite_eq 0 _
    have hle := hasSum_le (fun k : ℕ => ?_) hf (hg1.add hg2)
    · have hq : 0 < 1 - x ^ 2 := by linarith
      have e : n * (2 / 3 * x * (1 - x ^ 2)⁻¹ + 4 / 3 * x) / 2 - 1 =
          1 / (3 * (n ^ 2 - 1)) := by
        have hd : n ^ 2 - 1 ≠ 0 := by nlinarith
        rw [hx]
        field_simp
        ring
      have := mul_le_mul_of_nonneg_left hle hn0.le
      linarith
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
        ring_nf
        rfl
      · have hk' : (3 : ℝ) ≤ 2 * k + 1 := by
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        simp only [hk.ne', ↓reduceIte, add_zero]
        rw [pow_succ, pow_mul]
        have hp : 0 ≤ (x ^ 2) ^ k * x := by positivity
        calc 2 * (1 / (2 * (k : ℝ) + 1)) * ((x ^ 2) ^ k * x)
            = (2 / (2 * k + 1)) * ((x ^ 2) ^ k * x) := by ring
          _ ≤ (2 / 3) * ((x ^ 2) ^ k * x) := by
            gcongr
          _ = 2 / 3 * x * (x ^ 2) ^ k := by ring

end Constants

section LooBounds

variable {s : ℝ} (hs : 0 < s) (hn : 2 ≤ Fintype.card ι) (y : ι → ℝ)
include hs hn

/-- **`WAIC` with `p_WAIC2` and leave one out** under the flat prior:
`S/(s n (n² - 1)) ≤ (lppd - p_WAIC2) - lppd_loo ≤ (S/s + 1/2)/(n (n² - 1))`. -/
theorem waic2_sub_lppdLoo_bounds :
    withinSS y / (s * Fintype.card ι * ((Fintype.card ι : ℝ) ^ 2 - 1)) ≤
        lppd (flatMeanPosterior s y) (normalMeanDensity s) y -
          pWaic2 (flatMeanPosterior s y) (normalMeanDensity s) y -
          lppdLoo (looMeanPosterior s y) (normalMeanDensity s) y ∧
      lppd (flatMeanPosterior s y) (normalMeanDensity s) y -
          pWaic2 (flatMeanPosterior s y) (normalMeanDensity s) y -
          lppdLoo (looMeanPosterior s y) (normalMeanDensity s) y ≤
        (withinSS y / s + 1 / 2) / (Fintype.card ι * ((Fintype.card ι : ℝ) ^ 2 - 1)) := by
  have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hb := waic2_const_bounds h2
  rw [waic2_sub_lppdLoo_flat hs hn]
  have hd : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 2 - 1 := by nlinarith
  have hN : (0 : ℝ) < Fintype.card ι := by linarith
  have e : (withinSS y / s + 1 / 2) / (Fintype.card ι * ((Fintype.card ι : ℝ) ^ 2 - 1)) =
      1 / (2 * Fintype.card ι * ((Fintype.card ι : ℝ) ^ 2 - 1)) +
        withinSS y / (s * Fintype.card ι * ((Fintype.card ι : ℝ) ^ 2 - 1)) := by
    field_simp
    ring
  constructor <;> linarith [hb.1, hb.2]

/-- **`WAIC` with `p_WAIC1` and leave one out** under the flat prior:
`S/(s (n² - 1)) ≤ (lppd - p_WAIC1) - lppd_loo ≤ S/(s (n² - 1)) + 1/(3 (n² - 1))`. -/
theorem waic1_sub_lppdLoo_bounds :
    withinSS y / (s * ((Fintype.card ι : ℝ) ^ 2 - 1)) ≤
        lppd (flatMeanPosterior s y) (normalMeanDensity s) y -
          pWaic1 (flatMeanPosterior s y) (normalMeanDensity s) y -
          lppdLoo (looMeanPosterior s y) (normalMeanDensity s) y ∧
      lppd (flatMeanPosterior s y) (normalMeanDensity s) y -
          pWaic1 (flatMeanPosterior s y) (normalMeanDensity s) y -
          lppdLoo (looMeanPosterior s y) (normalMeanDensity s) y ≤
        withinSS y / (s * ((Fintype.card ι : ℝ) ^ 2 - 1)) +
          1 / (3 * ((Fintype.card ι : ℝ) ^ 2 - 1)) := by
  have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hb := waic1_const_bounds h2
  rw [waic1_sub_lppdLoo_flat hs hn]
  constructor <;> linarith [hb.1, hb.2]

end LooBounds

end NetworkMetaAnalysis

end CausalInference
