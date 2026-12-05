/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.SampleEstimators

/-!
# Exact matching with replacement

Each treated observation is compared with the mean of all controls sharing its covariate.
Grouping the contrasts by covariate yields subclassification weighted by the treated counts.

## Main definitions and results

* `exactMatchAtt`: the mean of the individual matched contrasts.
* `subclassAtt`: the mean of the cell contrasts weighted by treated counts.
* `exactMatchAtt_eq_subclassAtt`: their equality when every treated observation has a match.

## References

* P. Ding (2024), *A First Course in Causal Inference*, Chapman and Hall/CRC.
-/

@[expose] public section

namespace CausalInference.PointTreatment

open Finset

variable {ι 𝒲 : Type*} [DecidableEq 𝒲]

/-- The sample indices in arm `a`. -/
def matchArm (s : Finset ι) (O : ι → 𝒲 × Bool × ℝ) (a : Bool) : Finset ι :=
  s.filter fun i => (O i).2.1 = a

/-- The sample indices in arm `a` with covariate `x`. -/
def matchCell (s : Finset ι) (O : ι → 𝒲 × Bool × ℝ) (a : Bool) (x : 𝒲) : Finset ι :=
  (matchArm s O a).filter fun i => (O i).1 = x

/-- The observed sample mean within a covariate and treatment cell. -/
noncomputable def matchCellMean (s : Finset ι) (O : ι → 𝒲 × Bool × ℝ) (a : Bool) (x : 𝒲) :
    ℝ :=
  (∑ i ∈ matchCell s O a x, (O i).2.2) / (matchCell s O a x).card

/-- With all exact matches available, average each treated outcome minus the mean of its
matching controls. The value is set to zero when a treated observation has no match. -/
noncomputable def exactMatchAtt (s : Finset ι) (O : ι → 𝒲 × Bool × ℝ) : ℝ := by
  classical
  exact if ∀ i ∈ matchArm s O true, (matchCell s O false (O i).1).Nonempty then
    (∑ i ∈ matchArm s O true, ((O i).2.2 - matchCellMean s O false (O i).1)) /
      (matchArm s O true).card
  else 0

/-- Subclassification for the treated weights each cell contrast by its share of treated units.
Cells with no treated units contribute zero. -/
noncomputable def subclassAtt [Fintype 𝒲] (s : Finset ι) (O : ι → 𝒲 × Bool × ℝ) : ℝ :=
  ∑ x, ((matchCell s O true x).card : ℝ) / (matchArm s O true).card *
    (matchCellMean s O true x - matchCellMean s O false x)

/-- If there are treated observations and each has a matching control, the individual matching
estimator equals the subclassification estimator. -/
theorem exactMatchAtt_eq_subclassAtt [Fintype 𝒲] (s : Finset ι) (O : ι → 𝒲 × Bool × ℝ)
    (ht : (matchArm s O true).Nonempty)
    (hm : ∀ i ∈ matchArm s O true, (matchCell s O false (O i).1).Nonempty) :
    exactMatchAtt s O = subclassAtt s O := by
  classical
  rw [exactMatchAtt, ite_eq_left hm, subclassAtt,
    ← sum_fiberwise_of_maps_to (t := (univ : Finset 𝒲)) (g := fun i => (O i).1)
      (fun _ _ => mem_univ _) (fun i => (O i).2.2 - matchCellMean s O false (O i).1),
    sum_div]
  refine sum_congr rfl fun x _ => ?_
  change (∑ i ∈ matchCell s O true x, ((O i).2.2 - matchCellMean s O false (O i).1)) / _ = _
  have he : ∀ i ∈ matchCell s O true x, (O i).1 = x :=
    fun i hi => (mem_filter.mp hi).2
  rw [sum_congr rfl (fun i hi => by rw [he i hi]), sum_sub_distrib, sum_const, nsmul_eq_mul]
  by_cases hn : (matchCell s O true x).Nonempty
  · have h1 : ((matchCell s O true x).card : ℝ) ≠ 0 := by exact_mod_cast hn.card_ne_zero
    have h2 : ((matchArm s O true).card : ℝ) ≠ 0 := by exact_mod_cast ht.card_ne_zero
    unfold matchCellMean
    field_simp
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simp

end CausalInference.PointTreatment
