/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.RestrictedLikelihoodUnique

/-!
# Near equal within study variances: a unique restricted maximum likelihood estimate

With equal within study variances the restricted likelihood of the between study variance has
exactly one maximizer on `[0, ∞)` (`isMaxOn_restrictedLogLik_const_iff`). This file gives an
explicit tolerance around equality that keeps the maximizer unique, for every number of studies
and all data.

* **Ratio form** (`existsUnique_isMaxOn_restrictedLogLik_of_le_two_mul_all`): if
  `vᵢ ≤ 2 vⱼ` for all `i, j`, the maximizer is unique.
* **Tolerance form** (`existsUnique_isMaxOn_restrictedLogLik_of_abs_sub_le`): if
  `|vᵢ - v₀| ≤ ε` for all `i`, with `v₀ > 0` and `3 ε ≤ v₀`, the maximizer is unique. The tolerance
  `ε = v₀ / 3` does not depend on the number `k ≥ 2` of studies, nor on the estimates (in
  particular not on Cochran's `Q`).

Both follow from `existsUnique_isMaxOn_restrictedLogLik_of_le_two_mul`: the restricted score,
scaled by `(max vᵢ + t)²`, is strictly decreasing.

## Main results

* `existsUnique_isMaxOn_restrictedLogLik_of_le_two_mul_all`,
  `existsUnique_isMaxOn_restrictedLogLik_of_abs_sub_le`.

## References

* H. D. Patterson and R. Thompson, *Recovery of inter-block information when block sizes are
  unequal*, Biometrika 58 (1971).
-/

@[expose] public section

namespace CausalInference

namespace MetaAnalysis

open Set

variable {ι : Type*} [Fintype ι]

/-- **Ratio form**: for `k ≥ 2` studies with positive variances such that `vᵢ ≤ 2 vⱼ` for all
`i, j`, and any estimates, the restricted log likelihood has exactly one maximizer on
`[0, ∞)`. -/
theorem existsUnique_isMaxOn_restrictedLogLik_of_le_two_mul_all {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hk : 2 ≤ Fintype.card ι) (hratio : ∀ i j, v i ≤ 2 * v j)
    (y : ι → ℝ) : ∃! t, 0 ≤ t ∧ IsMaxOn (restrictedLogLik v y) (Ici 0) t := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  exact existsUnique_isMaxOn_restrictedLogLik_of_le_two_mul hv hk (vmin := v j)
    (vmax := 2 * v j) (fun i => hj i (Finset.mem_univ i)) (fun i => hratio i j) le_rfl y

/-- **Tolerance form**: let `v₀ > 0` and `3 ε ≤ v₀`. For `k ≥ 2` studies with variances
`|vᵢ - v₀| ≤ ε` and any estimates, the restricted log likelihood has exactly one maximizer on
`[0, ∞)`. -/
theorem existsUnique_isMaxOn_restrictedLogLik_of_abs_sub_le {v : ι → ℝ} {v₀ ε : ℝ}
    (hv₀ : 0 < v₀) (hε : 3 * ε ≤ v₀) (hk : 2 ≤ Fintype.card ι) (hclose : ∀ i, |v i - v₀| ≤ ε)
    (y : ι → ℝ) : ∃! t, 0 ≤ t ∧ IsMaxOn (restrictedLogLik v y) (Ici 0) t := by
  have hb := fun i => abs_le.1 (hclose i)
  exact existsUnique_isMaxOn_restrictedLogLik_of_le_two_mul (fun i => by linarith [(hb i).1])
    hk (vmin := v₀ - ε) (vmax := v₀ + ε) (fun i => by linarith [(hb i).1])
    (fun i => by linarith [(hb i).2]) (by linarith) y

end MetaAnalysis

end CausalInference
