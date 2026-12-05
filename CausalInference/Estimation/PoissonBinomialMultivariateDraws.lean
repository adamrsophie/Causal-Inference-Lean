/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialMultivariate
public import CausalInference.MetaAnalysis.ExchangeableBinaryMixing
public import Mathlib.Probability.UniformOn

/-!
# Distances between ordered draws

For a labeled urn of size `n`, draws with replacement are uniform on all sequences.
Draws without replacement are uniform on the injective sequences. Their distance equals
the probability of a repeated label in the first law.

## Main definitions

* `urnDrawsWithReplacement`, `urnDrawsWithoutReplacement`.

## Main results

* `half_tvDist_urnDraws_eq`, `half_tvDist_urnDraws_le`.

## References

* W. Ehm, *Binomial approximation to the Poisson binomial distribution*, Statistics and
  Probability Letters 11 (1991), 7 to 16.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CausalInference.PoissonBinomial

open NetworkMetaRegression

/-- The uniform law on all sequences of `r` labels from an urn of size `n`. -/
noncomputable def urnDrawsWithReplacement (n r : ℕ) : Measure (Fin r → Fin n) :=
  uniformOn Set.univ

/-- The uniform law on injective sequences of `r` labels from an urn of size `n`. -/
noncomputable def urnDrawsWithoutReplacement (n r : ℕ) : Measure (Fin r → Fin n) :=
  uniformOn {ω | Function.Injective ω}

private theorem draw_with_singleton {n r : ℕ} (ω : Fin r → Fin n) :
    (urnDrawsWithReplacement n r).real {ω} = 1 / (n : ℝ) ^ r := by
  simp [urnDrawsWithReplacement, measureReal_def, uniformOn_univ]

private theorem draw_without_singleton {n r : ℕ} (ω : Fin r → Fin n) :
    (urnDrawsWithoutReplacement n r).real {ω} =
      if Function.Injective ω then 1 / (n.descFactorial r : ℝ) else 0 := by
  classical
  have hset : ({ω | Function.Injective ω} : Set (Fin r → Fin n)) =
      (univ.filter Function.Injective : Finset (Fin r → Fin n)) := by
    ext z
    simp
  rw [urnDrawsWithoutReplacement, measureReal_def, hset, ← coe_singleton,
    uniformOn_apply_finset, MetaAnalysis.card_filter_injective_fin]
  by_cases hω : Function.Injective ω
  · simp [hω]
  · have he : univ.filter Function.Injective ∩ {ω} = ∅ := by
      ext z
      simp only [mem_inter, mem_filter, mem_univ, true_and, mem_singleton, notMem_empty,
        iff_false, not_and]
      rintro hz rfl
      exact hω hz
    simp [hω, he]

/-- The distance between the two laws of ordered labels is the probability of a collision under
sampling with replacement. -/
theorem half_tvDist_urnDraws_eq {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    tvDist (urnDrawsWithoutReplacement n r) (urnDrawsWithReplacement n r) / 2 =
      1 - (n.descFactorial r : ℝ) / (n : ℝ) ^ r := by
  classical
  let : Nonempty (Fin r → Fin n) := ⟨fun _ => ⟨0, hn⟩⟩
  have hno : ({ω | Function.Injective ω} : Set (Fin r → Fin n)).Nonempty :=
    ⟨Fin.castLE hr, Fin.castLE_injective hr⟩
  let : IsProbabilityMeasure (urnDrawsWithoutReplacement n r) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) hno
  let : IsProbabilityMeasure (urnDrawsWithReplacement n r) :=
    instIsProbabilityMeasure_uniformOn_univ
  have h := (hasSum_min_measureReal_singleton
    (urnDrawsWithoutReplacement n r) (urnDrawsWithReplacement n r)).tsum_eq
  rw [tsum_fintype] at h
  have hpos : (0 : ℝ) < n.descFactorial r := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    have : (0 : ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hr
    positivity
  have hle : 1 / (n : ℝ) ^ r ≤ 1 / (n.descFactorial r : ℝ) := by
    apply one_div_le_one_div_of_le hpos
    exact_mod_cast Nat.descFactorial_le_pow n r
  simp only [draw_without_singleton, draw_with_singleton] at h
  have hterm (ω : Fin r → Fin n) :
      min (if Function.Injective ω then 1 / (n.descFactorial r : ℝ) else 0)
          (1 / (n : ℝ) ^ r) =
        if Function.Injective ω then 1 / (n : ℝ) ^ r else 0 := by
    split_ifs
    · exact min_eq_right hle
    · exact min_eq_left (by positivity)
  simp only [hterm, ← sum_filter, sum_const, nsmul_eq_mul,
    MetaAnalysis.card_filter_injective_fin, mul_one_div] at h
  linarith

/-- For ordered draws, the probability of a repeated label is at most `r(r - 1)/(2n)`. -/
theorem half_tvDist_urnDraws_le {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    tvDist (urnDrawsWithoutReplacement n r) (urnDrawsWithReplacement n r) / 2 ≤
      (r : ℝ) * ((r : ℝ) - 1) / (2 * n) := by
  rw [half_tvDist_urnDraws_eq hn hr]
  exact one_sub_descFactorial_div_pow_le hn hr

end CausalInference.PoissonBinomial
