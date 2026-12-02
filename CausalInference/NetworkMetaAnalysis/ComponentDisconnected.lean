/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ComponentIdentification

/-!
# Component network meta-analysis: disconnected networks

**The standard model.** The standard model is the component model in which every treatment is
its own component, `C = 1` (`componentDesign_one`, `treatmentContrast_one`). Its relative effect
of `b` against `a` is estimable exactly when `a` and `b` lie in the same connected component of
the comparison graph (`isEstimable_incidenceMatrix_iff_reachable`): a contrast across
subnetworks is not estimable, as `not_exists_unbiased_of_not_reachable` of `NetworkModel.lean`
states for the reduced design.

**The additive model.** Under additivity the relative effect `θ_b - θ_a = (C_b - C_a) · γ` is
identified, that is equal for all component effects with the same mean vector, exactly when
`C_b - C_a` lies in the row space of `B C` (`relativeEffect_identified_iff`), and exactly when
some linear function of the observations is unbiased for it in a linear model
(`IsLinearModel.exists_unbiased_relativeEffect_iff`). This can hold across subnetworks, so
common components can reconnect a network; examples that reconnect and examples that do not are
in `ComponentExamples.lean`.

**Testing additivity.** A level vector `θ` is additive when its relative effects are those of
`C γ` for some `γ` (`IsAdditive`). The data of a network determine only `B θ`. Every level
vector whose contrasts lie in the column space of `B C` is additive exactly when every level
vector in the kernel of `B` is additive (`forall_isAdditive_iff`). In a connected network this
holds (`isAdditive_of_mulVec_eq_of_connected`), so a departure from additivity changes the mean
vector of the data. In a disconnected network a level vector constant on each subnetwork is in
the kernel of `B`, and when it is not additive the departure from additivity it describes
leaves the mean vector of the data unchanged.

## Main definitions

* `IsAdditive`: the relative effects of `θ` are additive in the components.

## Main results

* `componentDesign_one`, `treatmentContrast_one`, `isEstimable_incidenceMatrix_iff_reachable`.
* `relativeEffect_identified_iff`, `IsLinearModel.exists_unbiased_relativeEffect_iff`.
* `forall_isAdditive_iff`, `isAdditive_of_mulVec_eq_of_connected`.

## References

* G. Rücker, M. Petropoulou and G. Schwarzer, *Network meta-analysis of multicomponent
  interventions*, Biometrical Journal 62 (2020).
* G. Rücker, S. Schmitz and G. Schwarzer, *Component network meta-analysis compared to a
  matching method in a disconnected network: a case study*, Biometrical Journal 63 (2021).
* A. A. Veroniki, D. M. Wolfe, B. Hutton, G. Schwarzer, D. I. McIsaac, S. E. Straus, D. Jackson
  and A. C. Tricco, *Analysing complex interventions using component network meta-analysis*,
  BMJ 393 (2026).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory BiasAnalysis.MeasurementError

variable {E K Comp : Type*} [Fintype K] [DecidableEq K]

/-! ### The standard model -/

/-- The standard model is the component model with one component per treatment. -/
theorem componentDesign_one (tail head : E → K) :
    componentDesign tail head (1 : Matrix K K ℝ) = incidenceMatrix tail head := by
  rw [componentDesign, Matrix.mul_one]

omit [Fintype K] in
theorem treatmentContrast_one (a b : K) :
    treatmentContrast (1 : Matrix K K ℝ) a b = Pi.single b 1 - Pi.single a 1 := by
  funext c
  simp [treatmentContrast, Matrix.one_apply, Pi.single_apply, eq_comm]

omit [Fintype K] in
/-- **The standard model identifies exactly the contrasts within subnetworks**: the relative
effect `θ_b - θ_a` is estimable in the standard model exactly when `a` and `b` are joined by a
path of comparisons. -/
theorem isEstimable_incidenceMatrix_iff_reachable [Finite K] [Fintype E] (tail head : E → K)
    (a b : K) :
    IsLinearEstimable (incidenceMatrix tail head) (Pi.single b 1 - Pi.single a 1) ↔
      (comparisonGraph tail head).Reachable a b := by
  classical
  have := Fintype.ofFinite K
  constructor
  · intro h
    by_contra hab
    rw [isEstimable_iff_forall_mulVec_eq_zero] at h
    let θ : K → ℝ := fun k => if (comparisonGraph tail head).Reachable a k then 1 else 0
    have hθ : incidenceMatrix tail head *ᵥ θ = 0 := by
      rw [incidenceMatrix_mulVec_eq_zero_iff_reachable]
      intro x y hxy
      simp only [θ]
      by_cases hx : (comparisonGraph tail head).Reachable a x
      · simp [hx, hx.trans hxy]
      · have hy : ¬ (comparisonGraph tail head).Reachable a y := fun hy => hx (hy.trans hxy.symm)
        simp [hx, hy]
    have := h θ hθ
    rw [sub_dotProduct, single_dotProduct, single_dotProduct] at this
    simp [θ, hab] at this
  · intro hab
    have := isEstimable_treatmentContrast_of_reachable (1 : Matrix K K ℝ) hab
    rwa [componentDesign_one, treatmentContrast_one] at this

/-! ### Identification of relative effects under additivity -/

section Additive

variable [Fintype Comp]

/-- **Identification of a relative effect under additivity**: `θ_b - θ_a` takes the same value
for all component effects with the same mean vector exactly when `C_b - C_a` lies in the row
space of `B C`. -/
theorem relativeEffect_identified_iff [Fintype E] (tail head : E → K) (C : Matrix K Comp ℝ)
    (a b : K) :
    (∀ γ γ', componentDesign tail head C *ᵥ γ = componentDesign tail head C *ᵥ γ' →
        (C *ᵥ γ) b - (C *ᵥ γ) a = (C *ᵥ γ') b - (C *ᵥ γ') a) ↔
      IsLinearEstimable (componentDesign tail head C) (treatmentContrast C a b) := by
  rw [isEstimable_iff_identified]
  simp only [treatmentContrast_dotProduct]

/-- In a linear model with the additive design, **a relative effect has a linear unbiased
estimator exactly when `C_b - C_a` lies in the row space of `B C`**. -/
theorem IsLinearModel.exists_unbiased_relativeEffect_iff [Fintype E] {Ω : Type*}
    [MeasurableSpace Ω] {P : (Comp → ℝ) → Measure Ω}
    {Y : E → Ω → ℝ} {tail head : E → K} {C : Matrix K Comp ℝ} {V : Matrix E E ℝ}
    (h : IsLinearModel E P Y (componentDesign tail head C) V) (a b : K) :
    (∃ w : E → ℝ, ∀ γ, ∫ ω, w ⬝ᵥ (fun i => Y i ω) ∂P γ = (C *ᵥ γ) b - (C *ᵥ γ) a) ↔
      IsLinearEstimable (componentDesign tail head C) (treatmentContrast C a b) := by
  classical
  rw [← h.exists_unbiased_iff_isEstimable]
  simp only [treatmentContrast_dotProduct]

end Additive

/-! ### Testing additivity -/

/-- The level vector `θ` is **additive** in the components of `C`: its relative effects are those
of `C γ` for some component effects `γ`, that is `θ = C γ + t` for a constant `t`. -/
def IsAdditive [Fintype Comp] (C : Matrix K Comp ℝ) (θ : K → ℝ) : Prop :=
  ∃ (γ : Comp → ℝ) (t : ℝ), θ = fun k => (C *ᵥ γ) k + t

variable [Fintype Comp]

/-- **When the column space of the additive model detects all departures from additivity**:
every level vector whose contrasts lie in the column space of `B C` is additive exactly when
every level vector in the kernel of `B` is additive. -/
theorem forall_isAdditive_iff (tail head : E → K) (C : Matrix K Comp ℝ) :
    (∀ θ γ, incidenceMatrix tail head *ᵥ θ = componentDesign tail head C *ᵥ γ →
        IsAdditive C θ) ↔
      ∀ κ, incidenceMatrix tail head *ᵥ κ = 0 → IsAdditive C κ := by
  constructor
  · intro h κ hκ
    exact h κ 0 (by rw [hκ, mulVec_zero])
  · intro h θ γ hθ
    have hκ : incidenceMatrix tail head *ᵥ (θ - C *ᵥ γ) = 0 := by
      rw [mulVec_sub, hθ, componentDesign_mulVec, sub_self]
    obtain ⟨γ', t, hγ'⟩ := h _ hκ
    refine ⟨γ + γ', t, funext fun k => ?_⟩
    have := congrFun hγ' k
    simp only [Pi.sub_apply] at this
    rw [mulVec_add, Pi.add_apply]
    linarith

/-- **In a connected network additivity is testable**: a level vector whose contrasts lie in the
column space of `B C` is additive. -/
theorem isAdditive_of_mulVec_eq_of_connected {tail head : E → K} {C : Matrix K Comp ℝ}
    (hG : (comparisonGraph tail head).Connected) {θ : K → ℝ} {γ : Comp → ℝ}
    (h : incidenceMatrix tail head *ᵥ θ = componentDesign tail head C *ᵥ γ) :
    IsAdditive C θ := by
  refine (forall_isAdditive_iff tail head C).2 (fun κ hκ => ?_) θ γ h
  obtain ⟨r⟩ := hG.nonempty
  refine ⟨0, κ r, funext fun k => ?_⟩
  rw [mulVec_zero, Pi.zero_apply, zero_add]
  exact (incidenceMatrix_mulVec_eq_zero_iff_reachable tail head κ).1 hκ k r
    (hG.preconnected k r)

end NetworkMetaAnalysis

end CausalInference
