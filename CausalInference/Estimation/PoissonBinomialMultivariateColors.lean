/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialMultivariateDraws
public import CausalInference.Estimation.PoissonBinomialConstant
public import CausalInference.Estimation.PoissonBinomialFourierIdentities

/-!
# Ordered binary color patterns

The binary urn laws allocate each count mass uniformly over the patterns with that count.
Comparing their ordered color patterns gives the same distance as comparing their counts.

## Main definitions

* `uniformBinaryCountLift`, `binaryUrnWithoutReplacement`, `binaryUrnWithReplacement`.

## Main results

* `half_tvDist_binaryUrn_eq_counts`, `half_tvDist_binaryUrn_bounds`.
* `binaryUrn_with_replacement_pattern`, `binaryUrn_without_replacement_pattern`.

## References

* W. Ehm, *Binomial approximation to the Poisson binomial distribution*, Statistics and
  Probability Letters 11 (1991), 7 to 16.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal

namespace CausalInference.PoissonBinomial

open NetworkMetaRegression MetaAnalysis

/-- A law on binary patterns assigning the mass of each count uniformly to its arrangements. -/
noncomputable def uniformBinaryCountLift (r : ℕ) (μ : Measure ℕ) : Measure (Fin r → Bool) :=
  ∑ z : Fin r → Bool, (μ {boolCount z} / (r.choose (boolCount z) : ℝ≥0∞)) • Measure.dirac z

/-- The ordered color law from a binary urn without replacement, with uniform sample order. -/
noncomputable def binaryUrnWithoutReplacement (a b r : ℕ) : Measure (Fin r → Bool) :=
  uniformBinaryCountLift r (hypergeometric a b r)

/-- The ordered color law for draws with a common red probability, with uniform sample order. -/
noncomputable def binaryUrnWithReplacement (r : ℕ) (p : I) : Measure (Fin r → Bool) :=
  uniformBinaryCountLift r Bin(r, p)

private theorem binary_lift_singleton {r : ℕ} (μ : Measure ℕ) (z : Fin r → Bool) :
    uniformBinaryCountLift r μ {z} = μ {boolCount z} / (r.choose (boolCount z) : ℝ≥0∞) := by
  rw [uniformBinaryCountLift, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton z),
    Set.indicator, Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq', ite_eq_left (mem_univ z)]

private theorem binary_lift_count_map {r : ℕ} (μ : Measure ℕ) [IsFiniteMeasure μ]
    (hμ : ∀ k, r < k → μ {k} = 0) :
    (uniformBinaryCountLift r μ).map boolCount = μ := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k)]
  have hs : (boolCount : (Fin r → Bool) → ℕ) ⁻¹' {k} =
      (univ.filter (fun z : Fin r → Bool => boolCount z = k) : Finset _) := by ext z; simp
  rw [hs, ← sum_measure_singleton]
  have he : ∑ z ∈ univ.filter (fun z : Fin r → Bool => boolCount z = k),
        uniformBinaryCountLift r μ {z} =
      (r.choose k : ℝ≥0∞) * (μ {k} / (r.choose k : ℝ≥0∞)) := by
    rw [sum_congr rfl (fun z hz => by rw [binary_lift_singleton, (mem_filter.mp hz).2]),
      sum_const, nsmul_eq_mul, card_boolCount_eq]
  rw [he]
  by_cases hk : k ≤ r
  · have hc : (r.choose k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    rw [ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.mul_inv_cancel hc (ENNReal.natCast_ne_top _),
      one_mul]
  · simp [hμ k (lt_of_not_ge hk)]

private theorem binary_lift_fin {r : ℕ} (μ : Measure ℕ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (uniformBinaryCountLift r μ) := by
  constructor
  rw [uniformBinaryCountLift, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr fun z _ =>
    ENNReal.div_lt_top (measure_ne_top _ _)
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (boolCount_le z)).ne')

private theorem tvDist_binary_lift {r : ℕ} (μ ν : Measure ℕ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ k, r < k → μ {k} = 0) (hν : ∀ k, r < k → ν {k} = 0) :
    tvDist (uniformBinaryCountLift r μ) (uniformBinaryCountLift r ν) = tvDist μ ν := by
  let := binary_lift_fin (r := r) μ
  let := binary_lift_fin (r := r) ν
  rw [(tvDist_eq_tsum_abs_measureReal_singleton _ _).2,
    (tvDist_eq_tsum_abs_measureReal_singleton μ ν).2, tsum_fintype,
    tsum_eq_sum (s := range (r + 1)) fun k hk => by
      have h : r < k := by simpa using hk
      simp [measureReal_def, hμ k h, hν k h]]
  simp only [measureReal_def, binary_lift_singleton, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  rw [← sum_fiberwise_of_maps_to (g := boolCount) (t := range (r + 1))
    (fun z _ => mem_range.mpr (Nat.lt_succ_of_le (boolCount_le z)))]
  refine sum_congr rfl fun k hk => ?_
  have hle := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hc : (r.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hle).ne'
  rw [sum_congr rfl (fun z hz => by rw [(mem_filter.mp hz).2]),
    sum_const, nsmul_eq_mul, card_boolCount_eq]
  field_simp

/-- Ehm's Remark 4. The distance for the red or black sequence equals the distance for the red
count. -/
theorem half_tvDist_binaryUrn_eq_counts {a b r : ℕ} (ha : r ≤ a) (hb : r ≤ b) (p : I) :
    tvDist (binaryUrnWithoutReplacement a b r) (binaryUrnWithReplacement r p) / 2 =
      tvDist (hypergeometric a b r) Bin(r, p) / 2 := by
  obtain ⟨q, hq, _⟩ := exists_poissonBinomial_eq_hypergeometric ha hb
  rw [binaryUrnWithoutReplacement, binaryUrnWithReplacement, ← hq]
  apply congrArg (fun x : ℝ => x / 2)
  apply tvDist_binary_lift
  · intro k hk
    rw [← ofReal_measureReal, poissonBinomial_real_singleton_of_lt _ hk, ENNReal.ofReal_zero]
  · intro k hk
    rw [← ofReal_measureReal, binomial_real_eq_binomialMass, binomialMass_of_lt hk,
      ENNReal.ofReal_zero]

/-- Ehm's bounds (6) and (7) apply to the ordered red or black sequence. -/
theorem half_tvDist_binaryUrn_bounds {a b r : ℕ} (ha : r ≤ a) (hb : r ≤ b) (hr : 1 ≤ r)
    (p : I) (hp : (p : ℝ) = a / ((a : ℝ) + b)) :
    let d := tvDist (binaryUrnWithoutReplacement a b r) (binaryUrnWithReplacement r p) / 2
    d ≤ (r : ℝ) / (r + 1) * (1 - (p : ℝ) ^ (r + 1) - (1 - p) ^ (r + 1)) *
        (((r : ℝ) - 1) / (a + b - 1)) ∧
      d ≤ ((r : ℝ) - 1) / (a + b - 1) ∧
      (1 ≤ (r : ℝ) * p * (1 - p) → 1 / 124 * (((r : ℝ) - 1) / (a + b - 1)) ≤ d) := by
  dsimp only
  rw [half_tvDist_binaryUrn_eq_counts ha hb p]
  obtain ⟨h₁, h₂⟩ := half_tvDist_hypergeometric_le ha hb hr p hp
  exact ⟨h₁, h₂, le_half_tvDist_hypergeometric_ehm ha hb hr p hp⟩

/-- A fixed red or black pattern has the independent product probability with replacement. -/
theorem binaryUrn_with_replacement_pattern {r : ℕ} (p : I) (z : Fin r → Bool) :
    (binaryUrnWithReplacement r p).real {z} =
      (p : ℝ) ^ boolCount z * (1 - p) ^ (r - boolCount z) := by
  have hc : (0 : ℝ) < r.choose (boolCount z) := by exact_mod_cast Nat.choose_pos (boolCount_le z)
  rw [binaryUrnWithReplacement, measureReal_def, binary_lift_singleton, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ← measureReal_def, binomial_real_eq_binomialMass, binomialMass]
  field_simp

/-- A fixed color pattern has probability given by the ratio of compatible distinct label
assignments to all distinct label assignments. -/
theorem binaryUrn_without_replacement_pattern {a b r : ℕ} (hr : r ≤ a + b) (z : Fin r → Bool) :
    (binaryUrnWithoutReplacement a b r).real {z} =
      ((a.descFactorial (boolCount z) : ℝ) * b.descFactorial (r - boolCount z)) /
        ((a + b).descFactorial r : ℝ) := by
  let k := boolCount z
  have hk : k ≤ r := boolCount_le z
  have hc : (0 : ℝ) < r.choose k := by exact_mod_cast Nat.choose_pos hk
  have hrC : (0 : ℝ) < (a + b).choose r := by exact_mod_cast Nat.choose_pos hr
  have hmass : 0 ≤ hyperMass a b r k := by rw [hyperMass_of_le hk]; positivity
  rw [binaryUrnWithoutReplacement, measureReal_def, binary_lift_singleton, ENNReal.toReal_div,
    ENNReal.toReal_natCast, hypergeometric_singleton, ENNReal.toReal_ofReal hmass,
    hyperMass_of_le hk]
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have he := Nat.choose_mul_factorial_mul_factorial hk
  have he' : (r.choose k : ℝ) * k.factorial * (r - k).factorial = r.factorial := by
    exact_mod_cast he
  change ((a.choose k : ℝ) * b.choose (r - k) / (a + b).choose r) / r.choose k = _
  field_simp
  linear_combination ((a.choose k : ℝ) * b.choose (r - k)) * he'.symm

end CausalInference.PoissonBinomial
