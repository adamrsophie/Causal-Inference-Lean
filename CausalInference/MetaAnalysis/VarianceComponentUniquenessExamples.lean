/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.VarianceComponentUniquenessBounds

/-!
# Profile score examples for known within study variances

## Main results

* `hasDerivAt_mlProfile_example`, `mlLogLik_unique_unequal_example`.

## References

* E. Demidenko, *Mixed Models: Theory and Applications*, Wiley (2004), pp. 249 to 253.
-/

@[expose] public section

namespace CausalInference
namespace MetaAnalysis

open PopulationAdjustment Set

/-- For variances `(1, 2)` and estimates `(0, 3)`, the profile slope at zero is `1/4`. -/
theorem hasDerivAt_mlProfile_example :
    HasDerivAt (mlProfile (![1, 2] : Fin 2 → ℝ) ![0, 3]) (1 / 4) 0 := by
  have hv : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have h := (mlProfile_firstOrder hv ![0, 3]).1 0 le_rfl
  have he : mlProfileScore (![1, 2] : Fin 2 → ℝ) ![0, 3] 0 = 1 / 4 := by
    norm_num [mlProfileScore, ivwEstimate, weightedMean, ivWeight, Fin.sum_univ_two]
  rw [he] at h
  exact h

/-- At the ratio bound with variances `(1, 2)` and estimates `(2, 2)`,
the only joint maximizer is `(2, 0)`. -/
theorem mlLogLik_unique_unequal_example :
    {p : ℝ × ℝ | 0 ≤ p.2 ∧ IsMaxOn
      (fun q : ℝ × ℝ => mlLogLik (![1, 2] : Fin 2 → ℝ) (fun _ => 2) q.1 q.2)
      (univ ×ˢ Ici 0) p} = {(2, 0)} := by
  let v : Fin 2 → ℝ := ![1, 2]
  have hlo : ∀ i, (1 : ℝ) ≤ v i := by
    intro i
    fin_cases i <;> norm_num [v]
  have hhi : ∀ i, v i ≤ 2 * (1 : ℝ) := by
    intro i
    fin_cases i <;> norm_num [v]
  have h := existsUnique_isMaxOn_mlLogLik_of_variance_ratio_le_two one_pos hlo hhi (fun _ => 2)
  have hx : IsMaxOn (fun q : ℝ × ℝ => mlLogLik v (fun _ => 2) q.1 q.2)
      (univ ×ˢ Ici 0) (2, 0) := isMaxOn_mlLogLik_const (fun i => one_pos.trans_le (hlo i)) 2
  obtain ⟨p, hp, hu⟩ := h
  have h20 := hu (2, 0) ⟨le_rfl, hx⟩
  refine Set.ext fun q => ⟨fun hq => Set.mem_singleton_iff.2 ((hu q hq).trans h20.symm), ?_⟩
  intro hq
  rw [Set.mem_singleton_iff.1 hq]
  exact ⟨le_rfl, hx⟩

end MetaAnalysis
end CausalInference
