/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Arm based pooling does not respect randomization

Studies `j` with arm sets `arms j` and arm values `y_{jk}` on a link scale. The **arm based
estimate** of a treatment is the average of its arms over the studies that include it
(`armBasedMean`), and the arm based contrast of `t` against `s` is the difference of these
averages. The **contrast based estimate** averages the within study differences over the studies
that include both (`withinStudyContrast`).

* **Exact bias of arm based pooling** (`armBasedMean_sub`): if every arm is `μ_j + d_k`, every
  study has the same relative effects `d_t - d_s`; the arm based contrast is
  `(d_t - d_s) + (μ̄_t - μ̄_s)`, with `μ̄_k` the average baseline of the studies including `k`.
  It is unbiased exactly when these averages agree (`armBasedMean_sub_eq_iff`).
* **The contrast based estimate is exact** (`withinStudyContrast_eq`): it equals `d_t - d_s`
  whatever the baselines.

This is the argument of Dias and Ades (2016) that arm based pooling breaks randomization: the
studies that include `t` and those that include `s` can differ in their baselines. The worked
example with the same relative effect in every trial and a different arm based contrast is in
the examples file, together with the trial counts of Goring et al. (2016).

## Main definitions

* `armBasedMean`, `withinStudyContrast`.

## Main results

* `armBasedMean_eq`, `armBasedMean_sub`, `armBasedMean_sub_eq_iff`, `withinStudyContrast_eq`.

## References

* S. Dias and A. E. Ades, *Absolute or relative effects? Arm-based synthesis of trial data*,
  Research Synthesis Methods 7 (2016).
* S. M. Goring, P. Gustafson, Y. Liu, S. Saab, S. K. Cline and R. W. Platt, *Disconnected by
  design: analytic approach in treatment networks having no common comparator*, Research
  Synthesis Methods 7 (2016).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

variable {J K : Type*} [Fintype J] [DecidableEq K]

/-- The **arm based estimate** of treatment `k`: the average of `y_{jk}` over the studies `j`
whose arms include `k`. -/
noncomputable def armBasedMean (arms : J → Finset K) (y : J → K → ℝ) (k : K) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j => k ∈ arms j), y j k) /
    (Finset.univ.filter (fun j => k ∈ arms j)).card

/-- The **contrast based estimate** of `t` against `s`: the average of the within study differences
`y_{jt} - y_{js}` over the studies including both. -/
noncomputable def withinStudyContrast (arms : J → Finset K) (y : J → K → ℝ) (s t : K) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j => s ∈ arms j ∧ t ∈ arms j), (y j t - y j s)) /
    (Finset.univ.filter (fun j => s ∈ arms j ∧ t ∈ arms j)).card

/-- With arms `μ_j + d_k`, the arm based estimate of `k` is `d_k` plus the average baseline of the
studies including `k`, if there is one. -/
theorem armBasedMean_eq {arms : J → Finset K} {y : J → K → ℝ} {μ : J → ℝ} {d : K → ℝ}
    (hy : ∀ j k, k ∈ arms j → y j k = μ j + d k) {k : K}
    (hk : (Finset.univ.filter (fun j => k ∈ arms j)).Nonempty) :
    armBasedMean arms y k = d k + armBasedMean arms (fun j _ => μ j) k := by
  have hc : ((Finset.univ.filter (fun j => k ∈ arms j)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 hk.card_pos.ne'
  unfold armBasedMean
  rw [Finset.sum_congr rfl fun j hj => hy j k (Finset.mem_filter.1 hj).2,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

/-- **The exact bias of arm based pooling.** With arms `μ_j + d_k` (the same relative effects in
every study), the arm based contrast of `t` against `s` is `(d_t - d_s) + (μ̄_t - μ̄_s)`, where
`μ̄_k` is the average baseline of the studies including `k`. -/
theorem armBasedMean_sub {arms : J → Finset K} {y : J → K → ℝ} {μ : J → ℝ} {d : K → ℝ}
    (hy : ∀ j k, k ∈ arms j → y j k = μ j + d k) {s t : K}
    (hs : (Finset.univ.filter (fun j => s ∈ arms j)).Nonempty)
    (ht : (Finset.univ.filter (fun j => t ∈ arms j)).Nonempty) :
    armBasedMean arms y t - armBasedMean arms y s = (d t - d s) +
      (armBasedMean arms (fun j _ => μ j) t - armBasedMean arms (fun j _ => μ j) s) := by
  rw [armBasedMean_eq hy hs, armBasedMean_eq hy ht]
  ring

/-- **Arm based pooling is unbiased exactly when the average baselines agree.** -/
theorem armBasedMean_sub_eq_iff {arms : J → Finset K} {y : J → K → ℝ} {μ : J → ℝ} {d : K → ℝ}
    (hy : ∀ j k, k ∈ arms j → y j k = μ j + d k) {s t : K}
    (hs : (Finset.univ.filter (fun j => s ∈ arms j)).Nonempty)
    (ht : (Finset.univ.filter (fun j => t ∈ arms j)).Nonempty) :
    armBasedMean arms y t - armBasedMean arms y s = d t - d s ↔
      armBasedMean arms (fun j _ => μ j) t = armBasedMean arms (fun j _ => μ j) s := by
  rw [armBasedMean_sub hy hs ht]
  constructor <;> intro h <;> linarith

/-- **The contrast based estimate is exact.** With arms `μ_j + d_k` and at least one study including
both `s` and `t`, the average within study difference is `d_t - d_s`, whatever the baselines. -/
theorem withinStudyContrast_eq {arms : J → Finset K} {y : J → K → ℝ} {μ : J → ℝ} {d : K → ℝ}
    (hy : ∀ j k, k ∈ arms j → y j k = μ j + d k) {s t : K}
    (hst : (Finset.univ.filter (fun j => s ∈ arms j ∧ t ∈ arms j)).Nonempty) :
    withinStudyContrast arms y s t = d t - d s := by
  have hc : ((Finset.univ.filter (fun j => s ∈ arms j ∧ t ∈ arms j)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 hst.card_pos.ne'
  unfold withinStudyContrast
  rw [Finset.sum_congr rfl fun j hj => by
    rw [hy j t (Finset.mem_filter.1 hj).2.2, hy j s (Finset.mem_filter.1 hj).2.1]]
  simp only [add_sub_add_left_eq_sub, Finset.sum_const, nsmul_eq_mul]
  field_simp

end NetworkMetaAnalysis

end CausalInference
