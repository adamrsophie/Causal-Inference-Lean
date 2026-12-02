/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedMomentOrderBoundaryVariance

/-!
# The norm moment and the directional moment

The consistency of the weighted arm mean under one sided moments
(`sampleBalancedArmMean_isConsistent_trial_of_isMinOn_oneSided`) assumes

* (a) the directional moment `E[exp(2 (1 + ε) β*ᵀ(X - t))] < ∞` for some `ε > 0`, and
* (b) a norm moment `E[exp(s ‖X - t‖)] < ∞` of some order `s > 0`.

**Dimension one.** For a scalar feature with `β* ≠ 0`, (a) alone gives finite moment generating
function on the ball of radius `|β*| / 2` around `β*` (`integrable_exp_of_directional_line`), and
the weighted arm mean of the coin trial with an affine outcome is consistent under (a) alone
(`momentOrderInst_consistent_of_directional_line`).

**When the moment generating function near `β*` gives (b).** If `E[exp(βᵀ(X - t))] < ∞` for all
`‖β - β*‖ ≤ r` and `‖β*‖ + s ≤ r`, then `E[exp(s ‖X - t‖)] < ∞`
(`integrable_exp_norm_of_mgf`), that is, whenever the ball contains the ball of radius `s`
around the origin.

**Balance gives the minimizer.** A tilt `β*` with `E[(X - t)ₖ exp(β*ᵀ(X - t))] = 0` for every
coordinate minimizes `β ↦ E[exp(βᵀ(X - t))]` (`isMinOn_sharpDualObjective_of_balance`); this
identifies `β*` for laws without closed form moment generating function.

## Main results

* `momentOrderInst_consistent_of_directional_line`, `isMinOn_sharpDualObjective_of_balance`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

namespace CausalInference

namespace PopulationAdjustment

open PointTreatment IndirectComparison EffectMeasure

/-- **Consistency in the coin trial on the line under the directional moment alone.** For a
feature law `lam` on the line with `t` in the interior of the closed convex hull of its support,
a minimizer `β* ≠ 0` of `E[exp(β (y - t))]`, the directional moment
`E[exp(2 (1 + ε) β* (X - t))] < ∞` for some `ε > 0`, measurable outcome functions and the outcome
of arm `a` affine in the feature, the weighted arm mean at targets `tₙ → t` is consistent for
`c + dᵀt`. No norm moment `E[exp(s |X - t|)] < ∞` is assumed. -/
theorem momentOrderInst_consistent_of_directional_line {lam : Measure (Fin 1 → ℝ)}
    [IsProbabilityMeasure lam] {f : Bool → (Fin 1 → ℝ) → ℝ} (hf : ∀ a, Measurable (f a))
    {t : Fin 1 → ℝ} (hint : t ∈ interior (closedConvexHull ℝ lam.support))
    {βs : Fin 1 → ℝ} (hmin : IsMinOn (sharpDualObjective lam id t) Set.univ βs) (hβs : βs ≠ 0)
    {ε : ℝ} (hε : 0 < ε)
    (hdir : Integrable (fun y => Real.exp (2 * (1 + ε) * (βs ⬝ᵥ (y - t)))) lam)
    {tn : ℕ → Fin 1 → ℝ} (htn : Tendsto tn atTop (𝓝 t)) (a : Bool) {c : ℝ} {d : Fin 1 → ℝ}
    (haff : ∀ x, f a x = c + d ⬝ᵥ x) :
    IsConsistent (fun n ω => sampleBalancedArmMean id (tn n) (sharpInstSample lam f) a n ω)
      (c + d ⬝ᵥ t) (sharpInstLaw lam f) :=
  momentOrderInst_consistent_of_mgf hf hint hmin (half_pos (norm_pos_iff.2 hβs))
    (fun β hβ => integrable_exp_of_directional_line (f := id) measurable_id hε hdir β hβ) htn a
    haff

/-- **A balanced tilt minimizes the dual objective.** If `exp(β*ᵀ(f - t))` and
`(f - t)ₖ exp(β*ᵀ(f - t))` are integrable and `E[(f - t)ₖ exp(β*ᵀ(f - t))] = 0` for every
coordinate `k`, then `β*` minimizes `β ↦ E[exp(βᵀ(f - t))]`. -/
theorem isMinOn_sharpDualObjective_of_balance {𝒪 : Type*} [MeasurableSpace 𝒪] {ν : Measure 𝒪}
    {p : ℕ} {f : 𝒪 → Fin p → ℝ} (hf : Measurable f) {t βs : Fin p → ℝ}
    (hw : Integrable (fun z => Real.exp (βs ⬝ᵥ (f z - t))) ν)
    (hk : ∀ k, Integrable (fun z => (f z - t) k * Real.exp (βs ⬝ᵥ (f z - t))) ν)
    (hbal : ∀ k, ∫ z, (f z - t) k * Real.exp (βs ⬝ᵥ (f z - t)) ∂ν = 0) :
    IsMinOn (sharpDualObjective ν f t) Set.univ βs := by
  intro β _
  change sharpDualObjective ν f t βs ≤ sharpDualObjective ν f t β
  have hβm : Measurable fun z => Real.exp (β ⬝ᵥ (f z - t)) :=
    measurable_exp_dotProduct_sub hf t β
  have hs : sharpDualObjective ν f t βs = ENNReal.ofReal (∫ z, Real.exp (βs ⬝ᵥ (f z - t)) ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hw (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
  by_cases hβ : Integrable (fun z => Real.exp (β ⬝ᵥ (f z - t))) ν
  · have hb : sharpDualObjective ν f t β = ENNReal.ofReal (∫ z, Real.exp (β ⬝ᵥ (f z - t)) ∂ν) :=
      (ofReal_integral_eq_lintegral_ofReal hβ (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
    rw [hs, hb]
    refine ENNReal.ofReal_le_ofReal ?_
    set F : 𝒪 → ℝ := fun z => Real.exp (βs ⬝ᵥ (f z - t)) +
      ∑ k, (β - βs) k * ((f z - t) k * Real.exp (βs ⬝ᵥ (f z - t))) with hF
    have hFi : Integrable F ν := hw.add (integrable_finsetSum _ fun k _ => (hk k).const_mul _)
    have hFint : ∫ z, F z ∂ν = ∫ z, Real.exp (βs ⬝ᵥ (f z - t)) ∂ν := by
      rw [hF, integral_add hw (integrable_finsetSum _ fun k _ => (hk k).const_mul _),
        integral_finsetSum _ fun k _ => (hk k).const_mul _]
      simp only [integral_const_mul, hbal, mul_zero, Finset.sum_const_zero, add_zero]
    rw [← hFint]
    refine integral_mono hFi hβ fun z => ?_
    have he := Real.add_one_le_exp (β ⬝ᵥ (f z - t) - βs ⬝ᵥ (f z - t))
    have hsum : ∑ k, (β - βs) k * ((f z - t) k * Real.exp (βs ⬝ᵥ (f z - t))) =
        Real.exp (βs ⬝ᵥ (f z - t)) * (β ⬝ᵥ (f z - t) - βs ⬝ᵥ (f z - t)) := by
      rw [← sub_dotProduct]
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    change Real.exp (βs ⬝ᵥ (f z - t)) +
      ∑ k, (β - βs) k * ((f z - t) k * Real.exp (βs ⬝ᵥ (f z - t))) ≤
        Real.exp (β ⬝ᵥ (f z - t))
    rw [hsum]
    have hsplit : Real.exp (β ⬝ᵥ (f z - t)) = Real.exp (βs ⬝ᵥ (f z - t)) *
        Real.exp (β ⬝ᵥ (f z - t) - βs ⬝ᵥ (f z - t)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left he (Real.exp_pos (βs ⬝ᵥ (f z - t))).le
    linarith
  · have hinf : sharpDualObjective ν f t β = ⊤ := by
      by_contra h
      exact hβ ⟨hβm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (ae_of_all _ fun z => (Real.exp_pos _).le)).2 (lt_top_iff_ne_top.2 h)⟩
    rw [hinf]; exact le_top

end PopulationAdjustment

end CausalInference
