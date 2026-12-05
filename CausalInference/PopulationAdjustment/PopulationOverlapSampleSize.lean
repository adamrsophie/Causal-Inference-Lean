/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.EffectiveSampleSize
public import CausalInference.PointTreatment.WeightedEstimandsBalance

/-!
# Overlap effective sample size of two pooled samples

## Main definitions

* `overlapSampleESS` applies the effective sample size to complementary arm weights.
* `overlapSamplePercent` expresses it as a percentage of the combined sample size.

## Main results

* `overlap_sample_ess_bounds` gives positivity, the sample size bound and its equality case.
* `overlap_sample_ess_half` gives the full sample size at constant half propensity.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.PopulationAdjustment

open PointTreatment

/-- The effective sample size of the complementary arm weights in the pooled sample. -/
noncomputable def overlapSampleESS {n : ℕ} (S : Fin n → Bool) (e : Fin n → ℝ) : ℝ :=
  ess (fun i => overlapArmWeight (S i) (e i) (S i))

/-- The effective sample size expressed as a percentage of the combined sample size. -/
noncomputable def overlapSamplePercent {n : ℕ} (S : Fin n → Bool) (e : Fin n → ℝ) : ℝ :=
  100 * (overlapSampleESS S e / n)

/-- A nonempty sample with interior propensities has positive effective sample size at most
the pooled size, with equality exactly for constant weights and percentage at most one hundred. -/
theorem overlap_sample_ess_bounds {n : ℕ} (hn : 0 < n) (S : Fin n → Bool)
    (e : Fin n → ℝ) (he : ∀ i, 0 < e i ∧ e i < 1) :
    0 < overlapSampleESS S e ∧ overlapSampleESS S e ≤ n ∧
      (overlapSampleESS S e = n ↔
        ∀ i j, overlapArmWeight (S i) (e i) (S i) = overlapArmWeight (S j) (e j) (S j)) ∧
      overlapSamplePercent S e ≤ 100 := by
  let w := fun i => overlapArmWeight (S i) (e i) (S i)
  have hw (i : Fin n) : 0 < w i := by
    have hi := he i
    cases h : S i <;> simp [w, h, overlapArmWeight] <;> linarith
  have hw0 : ∑ i, w i ≠ 0 := by
    let i : Fin n := ⟨0, hn⟩
    exact (Finset.sum_pos' (fun j _ => (hw j).le) ⟨i, Finset.mem_univ _, hw i⟩).ne'
  have hsq := sum_sq_pos_of_sum_ne_zero hw0
  have hcard : ess w ≤ n := by simpa using ess_le_card hsq
  have hconst : ess w = n ↔ ∀ i j, w i = w j := by simpa using ess_eq_card_iff hsq
  refine ⟨ess_pos hw0, hcard, hconst, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hfrac : ess w / n ≤ 1 := (div_le_one hn').2 hcard
  simpa [overlapSamplePercent, overlapSampleESS, w] using
    mul_le_mul_of_nonneg_left hfrac (by norm_num : (0 : ℝ) ≤ 100)

/-- When the offset propensity is one half throughout a nonempty sample, both arms give
constant weights and the effective sample size equals the combined sample size. -/
theorem overlap_sample_ess_half {n : ℕ} (hn : 0 < n) (S : Fin n → Bool) :
    overlapSampleESS S (fun _ => 1 / 2) = n := by
  apply (overlap_sample_ess_bounds hn S _ (fun _ => by norm_num)).2.2.1.mpr
  intro i j
  cases S i <;> cases S j <;> norm_num [overlapArmWeight]

end CausalInference.PopulationAdjustment

