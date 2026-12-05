/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.GaussMarkov
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Multivariate random effects likelihood and its GLS profile

For independent vector observations with common mean and marginal covariance `Vᵢ + T`,
the mean that maximizes the log likelihood at fixed `T` solves the GLS normal equations.

## Main definitions

* `mvMlLogLik`, `mvMlMean`, `mvMlProfile`, `mvMlDomain`.

## Main results

* `isMaxOn_mvMlLogLik_mean_iff`.

## References

* E. Demidenko, *Mixed Models: Theory and Applications*, Wiley (2004), pp. 278 to 283.
-/

@[expose] public section

namespace CausalInference
namespace MetaAnalysis

open Matrix Set

variable {ι p : Type*} [Fintype ι] [Fintype p] [DecidableEq p]

/-- The Gaussian log likelihood up to the additive normalizing constant, with the same
mean and a separate marginal covariance `Vᵢ + T` in each study. -/
noncomputable def mvMlLogLik (V : ι → Matrix p p ℝ) (y : ι → p → ℝ)
    (β : p → ℝ) (T : Matrix p p ℝ) : ℝ :=
  -(1 / 2) * ∑ i, (Real.log (V i + T).det +
    NetworkMetaAnalysis.glsObjective (1 : Matrix p p ℝ) (V i + T) (y i) β)

/-- The pooled multivariate mean: the inverse sum of precisions applied to the sum of
precision weighted observations. -/
noncomputable def mvMlMean (V : ι → Matrix p p ℝ) (y : ι → p → ℝ) (T : Matrix p p ℝ) :
    p → ℝ :=
  (∑ i, (V i + T)⁻¹)⁻¹ *ᵥ (∑ i, (V i + T)⁻¹ *ᵥ y i)

/-- The multivariate likelihood profiled over the common mean. -/
noncomputable def mvMlProfile (V : ι → Matrix p p ℝ) (y : ι → p → ℝ)
    (T : Matrix p p ℝ) : ℝ :=
  mvMlLogLik V y (mvMlMean V y T) T

/-- The parameter domain, with no mean restriction and a positive semidefinite
heterogeneity covariance. -/
def mvMlDomain (p : Type*) : Set ((p → ℝ) × Matrix p p ℝ) :=
  {q | q.2.PosSemidef}

omit [DecidableEq p] in
private theorem symmetric_dot {A : Matrix p p ℝ} (hA : A.PosDef) (u v : p → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  conv_rhs => rw [← NetworkMetaAnalysis.transpose_eq_of_posDef hA, dotProduct_transpose_mulVec]

private theorem mvMlLogLik_decompose [Nonempty ι] {V : ι → Matrix p p ℝ}
    (hV : ∀ i, (V i).PosDef) (y : ι → p → ℝ) {T : Matrix p p ℝ}
    (hT : T.PosSemidef) (β : p → ℝ) :
    mvMlLogLik V y β T = mvMlProfile V y T -
      1 / 2 * ((mvMlMean V y T - β) ⬝ᵥ
        ((∑ i, (V i + T)⁻¹) *ᵥ (mvMlMean V y T - β))) := by
  let A : ι → Matrix p p ℝ := fun i => (V i + T)⁻¹
  let M : Matrix p p ℝ := ∑ i, A i
  let b := mvMlMean V y T
  let d := b - β
  have hA (i : ι) : (A i).PosDef := ((hV i).add_posSemidef hT).inv
  have hM : M.PosDef := Matrix.posDef_sum Finset.univ_nonempty fun i _ => hA i
  have hb : M *ᵥ b = ∑ i, A i *ᵥ y i := by
    change M *ᵥ (M⁻¹ *ᵥ _) = _
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hM.isUnit), one_mulVec]
  have hc : ∑ i, A i *ᵥ (y i - b) = 0 := by
    simp only [mulVec_sub, Finset.sum_sub_distrib, ← sum_mulVec, ← hb, M, sub_self]
  have he (i : ι) : (y i - β) ⬝ᵥ (A i *ᵥ (y i - β)) =
      (y i - b) ⬝ᵥ (A i *ᵥ (y i - b)) +
        d ⬝ᵥ (A i *ᵥ d) + 2 * (d ⬝ᵥ (A i *ᵥ (y i - b))) := by
    have hh : y i - β = (y i - b) + d := by
      dsimp [d]
      abel
    rw [hh, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, symmetric_dot (hA i)
      (y i - b) d]
    ring
  simp only [mvMlLogLik, mvMlProfile, NetworkMetaAnalysis.glsObjective, one_mulVec]
  change -(1 / 2) * (∑ i, (Real.log (V i + T).det + (y i - β) ⬝ᵥ (A i *ᵥ (y i - β)))) =
    -(1 / 2) * (∑ i, (Real.log (V i + T).det + (y i - b) ⬝ᵥ (A i *ᵥ (y i - b)))) -
      1 / 2 * (d ⬝ᵥ (M *ᵥ d))
  have hz : (∑ i, d ⬝ᵥ (A i *ᵥ (y i - b))) = 0 := by
    rw [← dotProduct_sum, hc, dotProduct_zero]
  have hd : (∑ i, d ⬝ᵥ (A i *ᵥ d)) = d ⬝ᵥ (M *ᵥ d) := by
    rw [← dotProduct_sum, ← sum_mulVec]
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero, hd]
  ring

/-- At fixed feasible heterogeneity, the pooled generalized least squares mean is
the unique maximizer over all means. At least one study is required. -/
theorem isMaxOn_mvMlLogLik_mean_iff [Nonempty ι] {V : ι → Matrix p p ℝ}
    (hV : ∀ i, (V i).PosDef) (y : ι → p → ℝ) {T : Matrix p p ℝ}
    (hT : T.PosSemidef) (β : p → ℝ) :
    IsMaxOn (fun b => mvMlLogLik V y b T) univ β ↔ β = mvMlMean V y T := by
  let M : Matrix p p ℝ := ∑ i, (V i + T)⁻¹
  have hM : M.PosDef := Matrix.posDef_sum Finset.univ_nonempty fun i _ =>
    ((hV i).add_posSemidef hT).inv
  constructor
  · intro h
    by_contra hne
    have hp := hM.dotProduct_mulVec_pos
      (sub_ne_zero.2 (Ne.symm hne) : mvMlMean V y T - β ≠ 0)
    rw [star_trivial] at hp
    have hle := isMaxOn_iff.1 h (mvMlMean V y T) (mem_univ _)
    change mvMlProfile V y T ≤ mvMlLogLik V y β T at hle
    rw [mvMlLogLik_decompose hV y hT β] at hle
    dsimp only [M] at hp
    linarith
  · rintro rfl b -
    change mvMlLogLik V y b T ≤ mvMlProfile V y T
    rw [mvMlLogLik_decompose hV y hT b]
    have hp := hM.posSemidef.dotProduct_mulVec_nonneg (mvMlMean V y T - b)
    rw [star_trivial] at hp
    dsimp only [M] at hp
    linarith

end MetaAnalysis
end CausalInference
