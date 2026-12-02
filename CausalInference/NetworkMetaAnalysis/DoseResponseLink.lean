/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.DoseResponseModel
public import CausalInference.NetworkMetaAnalysis.MetaRegressionIdentification

/-!
# Dose-response models link disconnected networks

A network of studies `j` with arm sets `arms j` containing their baselines `base j`. Each node `k`
is an agent `agent k` at a dose `dose k`. With fixed baselines the arm `(j, k)` has mean
`a_j + e_θ(k)`, where `e_θ(k)` is the effect of node `k` against placebo under the dose-response
parameter `θ`; a dose-response family satisfies `e_θ(k) = 0` whenever `dose k = 0`, so all dose
zero nodes are one placebo (Pedder et al. 2021; Petropoulou et al. 2026).

* **Arm additive means determine differences along the network**
  (`armAdditive_sub_eq_of_reachable`): if two parameters give the same arm means, the effect
  differences agree between any two nodes joined in the comparison graph of the studies.
* **Dose zero links subnetworks** (`doseResponse_eq_of_reachable_zero`,
  `doseResponse_crossContrast_eq`): every node reachable from a dose zero node has an identified
  effect, so the contrast between nodes of two components is identified as soon as each
  component contains a dose zero node.
* **Shared agents link subnetworks** (`agentDose_param_eq_of_anchored`,
  `agentDose_eq_of_anchored`): for effects `θ_{agent k} h(dose k)` with `h(0) = 0`, the parameter
  of an agent is identified once the agent appears at a dose with `h ≠ 0` in a component holding
  a dose zero node; then every node reachable from any node of that agent has an identified
  effect, even in a component without placebo (the example of Petropoulou et al. 2026).
* **Nesting** (`saturatedDose_eq_iff`, `agentDose_range_eq_saturated`): the model with one free
  effect per nonzero dose node (each dose its own treatment, with a common placebo) has exactly
  the effect vectors vanishing at dose zero; when every agent is observed at a single nonzero dose
  the agent model `θ_{agent k} h(dose k)` has the same effect vectors, so it fits exactly the
  same arm means as the standard model.
* **Misspecification bias** (`linkedLinear_bias`, `linkedLinear_bias_emax`): in a network where
  agent `A` at dose `x₂` against placebo lies in one component and `A` at dose `x₁` against `B`
  at dose `y` in another, the linear dose-response fit of the comparison means gives `B` at `y`
  against placebo with bias `f_A(x₂) x₁ / x₂ - f_A(x₁)`; for a true Emax curve the bias is
  `E x₁ (x₁ - x₂) / ((D + x₁)(D + x₂))`, nonzero whenever `E ≠ 0` and `x₁ ≠ x₂`.

## Main definitions

* `agentDoseEffect`, `saturatedDoseEffect`.

## Main results

* `armAdditive_sub_eq_of_reachable`, `doseResponse_eq_of_reachable_zero`,
  `doseResponse_crossContrast_eq`.
* `agentDose_param_eq_of_anchored`, `agentDose_eq_of_anchored`.
* `saturatedDose_eq_iff`, `agentDose_range_eq_saturated`.
* `linkedLinear_bias`, `linkedLinear_bias_emax`, `linkedLinear_bias_emax_ne_zero`.

## References

* H. Pedder, S. Dias, M. Bennetts, M. Boucher and N. J. Welton, *Joining the Dots: Linking
  Disconnected Networks of Evidence Using Dose-Response Model-Based Network Meta-Analysis*,
  Medical Decision Making 41 (2021).
* M. Petropoulou, G. Rücker and G. Schwarzer, *Network meta-analysis with dose-response
  relationships*, BMC Medical Research Methodology 26 (2026).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix

variable {J K : Type*}
  {arms : J → Finset K} {base : J → K}

/-- **Equal arm additive means fix the effect differences along the network.** If every study
contains its baseline and `a_j + f_k = a'_j + f'_k` on every arm, then
`f_t - f_s = f'_t - f'_s` whenever `s` and `t` are joined in the comparison graph of the
studies. -/
theorem armAdditive_sub_eq_of_reachable (hbase : ∀ j, base j ∈ arms j) {a a' : J → ℝ}
    {f f' : K → ℝ} (h : ∀ x : ArmIndex arms, a x.1.1 + f x.1.2 = a' x.1.1 + f' x.1.2) {s t : K}
    (hst : (armContrastGraph arms base).Reachable s t) : f t - f s = f' t - f' s := by
  have hedge : ∀ e : ArmContrast arms base,
      f e.1.1.2 - f (base e.1.1.1) = f' e.1.1.2 - f' (base e.1.1.1) := fun e => by
    have h1 := h e.1
    have h2 := h ⟨(e.1.1.1, base e.1.1.1), hbase _⟩
    linarith
  obtain ⟨w⟩ := hst
  induction w with
  | nil => simp
  | cons hadj _ ih =>
    rw [armContrastGraph, comparisonGraph_adj] at hadj
    obtain ⟨-, ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩⟩ := hadj
    · have := hedge e
      rw [h1, h2] at this
      linarith
    · have := hedge e
      rw [h1, h2] at this
      linarith

/-- **A node reachable from a dose zero node has an identified effect.** Let `e` be a
dose-response family, `e θ k = 0` whenever `dose k = 0`. If `(a, θ)` and `(a', θ')` give the same
arm means and `t` is joined to a node `z` of dose zero, then `e θ t = e θ' t`. -/
theorem doseResponse_eq_of_reachable_zero {Θ : Type*} (hbase : ∀ j, base j ∈ arms j)
    {dose : K → ℝ} {e : Θ → K → ℝ} (hzero : ∀ θ k, dose k = 0 → e θ k = 0) {a a' : J → ℝ}
    {θ θ' : Θ} (h : ∀ x : ArmIndex arms, a x.1.1 + e θ x.1.2 = a' x.1.1 + e θ' x.1.2)
    {z t : K} (hz : dose z = 0) (hzt : (armContrastGraph arms base).Reachable z t) :
    e θ t = e θ' t := by
  have := armAdditive_sub_eq_of_reachable hbase h hzt
  rw [hzero θ z hz, hzero θ' z hz] at this
  linarith

/-- **Dose zero links subnetworks.** In a dose-response family, if `s` is joined to a dose zero
node `z₁` and `t` to a dose zero node `z₂`, possibly in another component of the comparison graph,
then the contrast `e θ t - e θ s` is determined by the arm means. -/
theorem doseResponse_crossContrast_eq {Θ : Type*} (hbase : ∀ j, base j ∈ arms j)
    {dose : K → ℝ} {e : Θ → K → ℝ} (hzero : ∀ θ k, dose k = 0 → e θ k = 0) {a a' : J → ℝ}
    {θ θ' : Θ} (h : ∀ x : ArmIndex arms, a x.1.1 + e θ x.1.2 = a' x.1.1 + e θ' x.1.2)
    {z₁ z₂ s t : K} (hz₁ : dose z₁ = 0) (hz₂ : dose z₂ = 0)
    (hs : (armContrastGraph arms base).Reachable z₁ s)
    (ht : (armContrastGraph arms base).Reachable z₂ t) :
    e θ t - e θ s = e θ' t - e θ' s := by
  rw [doseResponse_eq_of_reachable_zero hbase hzero h hz₁ hs,
    doseResponse_eq_of_reachable_zero hbase hzero h hz₂ ht]

/-- The **agent dose-response effect** `θ_{agent k} h(dose k)` of node `k`, linear in the agent
parameters, for a dose transformation `h` (`h(x) = x` for the linear model, `1 - e^{-λ x}` for
the exponential model with a known rate). -/
def agentDoseEffect {A : Type*} (agent : K → A) (dose : K → ℝ) (h : ℝ → ℝ) (θ : A → ℝ)
    (k : K) : ℝ :=
  θ (agent k) * h (dose k)

/-- **An agent observed at a dose with `h ≠ 0` in a component holding a dose zero node has an
identified parameter.** -/
theorem agentDose_param_eq_of_anchored {A : Type*} (hbase : ∀ j, base j ∈ arms j)
    {agent : K → A} {dose : K → ℝ} {h : ℝ → ℝ} (hh : h 0 = 0) {a a' : J → ℝ} {θ θ' : A → ℝ}
    (hm : ∀ x : ArmIndex arms, a x.1.1 + agentDoseEffect agent dose h θ x.1.2 =
      a' x.1.1 + agentDoseEffect agent dose h θ' x.1.2)
    {z u : K} (hz : dose z = 0) (hzu : (armContrastGraph arms base).Reachable z u)
    (hu : h (dose u) ≠ 0) : θ (agent u) = θ' (agent u) := by
  have hzero : ∀ (θ : A → ℝ) k, dose k = 0 → agentDoseEffect agent dose h θ k = 0 :=
    fun θ k hk => by simp [agentDoseEffect, hk, hh]
  have := doseResponse_eq_of_reachable_zero hbase hzero hm hz hzu
  exact mul_right_cancel₀ hu this

/-- **Shared agents link subnetworks.** For the agent dose-response effect with `h(0) = 0`: if
agent `agent u = agent v` is observed at node `u`, with `h(dose u) ≠ 0`, in the component of a
dose zero node, then every node `t` joined to `v` has an identified effect, even when the
component of `v` and `t` holds no dose zero node. -/
theorem agentDose_eq_of_anchored {A : Type*} (hbase : ∀ j, base j ∈ arms j)
    {agent : K → A} {dose : K → ℝ} {h : ℝ → ℝ} (hh : h 0 = 0) {a a' : J → ℝ} {θ θ' : A → ℝ}
    (hm : ∀ x : ArmIndex arms, a x.1.1 + agentDoseEffect agent dose h θ x.1.2 =
      a' x.1.1 + agentDoseEffect agent dose h θ' x.1.2)
    {z u v t : K} (hz : dose z = 0) (hzu : (armContrastGraph arms base).Reachable z u)
    (hu : h (dose u) ≠ 0) (huv : agent u = agent v)
    (hvt : (armContrastGraph arms base).Reachable v t) :
    agentDoseEffect agent dose h θ t = agentDoseEffect agent dose h θ' t := by
  have hp := agentDose_param_eq_of_anchored hbase hh hm hz hzu hu
  have hv : agentDoseEffect agent dose h θ v = agentDoseEffect agent dose h θ' v := by
    simp only [agentDoseEffect, ← huv, hp]
  have := armAdditive_sub_eq_of_reachable hbase hm hvt
  linarith

/-- The **saturated dose effect**: one free effect `θ_k` per node of nonzero dose and effect zero
at dose zero (each dose its own treatment, with a common placebo). -/
noncomputable def saturatedDoseEffect (dose : K → ℝ) (θ : K → ℝ) (k : K) : ℝ :=
  if dose k = 0 then 0 else θ k

/-- **The saturated model is the standard model with a common placebo**: an effect vector is a
saturated dose effect exactly when it vanishes at every node of dose zero. -/
theorem saturatedDose_eq_iff (dose : K → ℝ) (e : K → ℝ) :
    (∃ θ, saturatedDoseEffect dose θ = e) ↔ ∀ k, dose k = 0 → e k = 0 := by
  constructor
  · rintro ⟨θ, rfl⟩ k hk
    simp [saturatedDoseEffect, hk]
  · intro he
    refine ⟨e, funext fun k => ?_⟩
    by_cases hk : dose k = 0
    · simp [saturatedDoseEffect, hk, he k hk]
    · simp [saturatedDoseEffect, hk]

/-- **One nonzero dose per agent: the agent model equals the standard model.** Let `h(0) = 0` and
`h(x) ≠ 0` for `x ≠ 0`, and let every agent have at most one node of nonzero dose. Then the
effect vectors `θ_{agent k} h(dose k)` are exactly the saturated dose effects, so both models
fit the same arm means. -/
theorem agentDose_range_eq_saturated {A : Type*} (agent : K → A) (dose : K → ℝ) {h : ℝ → ℝ}
    (hh : h 0 = 0) (hne : ∀ x, x ≠ 0 → h x ≠ 0)
    (huniq : ∀ k k', agent k = agent k' → dose k ≠ 0 → dose k' ≠ 0 → k = k') :
    Set.range (agentDoseEffect agent dose h) = Set.range (saturatedDoseEffect dose) := by
  classical
  ext e
  simp only [Set.mem_range]
  rw [saturatedDose_eq_iff]
  constructor
  · rintro ⟨θ, rfl⟩ k hk
    simp [agentDoseEffect, hk, hh]
  · intro he
    let θ : A → ℝ := fun α =>
      if hα : ∃ k, agent k = α ∧ dose k ≠ 0 then e hα.choose / h (dose hα.choose) else 0
    refine ⟨θ, funext fun k => ?_⟩
    by_cases hk : dose k = 0
    · simp [agentDoseEffect, hk, hh, he k hk]
    · simp only [agentDoseEffect, θ]
      split_ifs with hα
      · have hc : hα.choose = k := huniq _ _ hα.choose_spec.1 hα.choose_spec.2 hk
        rw [hc]
        exact div_mul_cancel₀ _ (hne _ hk)
      · exact absurd ⟨k, rfl, hk⟩ hα

/-- **Bias of a linear dose-response fit linking two components.** One component holds a study of
agent `A` at dose `x₂ ≠ 0` against placebo, with mean comparison `m₁ = f_A(x₂)`; the other holds
a study of `A` at dose `x₁` against `B` at dose `y`, with mean comparison `m₂ = f_A(x₁) - f_B(y)`.
The linear dose-response parameters `(β_A, β_B)` that reproduce both comparisons satisfy
`β_B y - f_B(y) = f_A(x₂) x₁ / x₂ - f_A(x₁)`: the estimate of `B` at `y` against placebo is
biased unless `f_A(x₁)/x₁ = f_A(x₂)/x₂`. -/
theorem linkedLinear_bias {fA : ℝ → ℝ} {fB : ℝ → ℝ} {x₁ x₂ y βA βB : ℝ} (hx₂ : x₂ ≠ 0)
    (h₁ : linearDoseResponse βA x₂ = fA x₂)
    (h₂ : linearDoseResponse βA x₁ - linearDoseResponse βB y = fA x₁ - fB y) :
    linearDoseResponse βB y - fB y = fA x₂ * x₁ / x₂ - fA x₁ := by
  unfold linearDoseResponse at h₁ h₂ ⊢
  have hA : βA = fA x₂ / x₂ := by field_simp; linarith
  rw [hA] at h₂
  field_simp at h₂ ⊢
  linarith

/-- **Linked linear fit of a true Emax curve.** If agent `A` follows the Emax curve with `E` and
`D > 0`, at positive doses `x₁, x₂`, then the bias of the linked linear estimate of `B` at `y`
against placebo is `E x₁ (x₁ - x₂) / ((D + x₁)(D + x₂))`. -/
theorem linkedLinear_bias_emax {fB : ℝ → ℝ} {E D x₁ x₂ y βA βB : ℝ} (hD : 0 < D) (hx₁ : 0 < x₁)
    (hx₂ : 0 < x₂) (h₁ : linearDoseResponse βA x₂ = emaxDoseResponse E D x₂)
    (h₂ : linearDoseResponse βA x₁ - linearDoseResponse βB y =
      emaxDoseResponse E D x₁ - fB y) :
    linearDoseResponse βB y - fB y = E * x₁ * (x₁ - x₂) / ((D + x₁) * (D + x₂)) := by
  rw [linkedLinear_bias hx₂.ne' h₁ h₂]
  unfold emaxDoseResponse
  have h1 : D + x₁ ≠ 0 := by positivity
  have h2 : D + x₂ ≠ 0 := by positivity
  field_simp
  ring

/-- **The linked linear fit of a true Emax curve is biased** whenever `E ≠ 0` and the two doses of
`A` differ. -/
theorem linkedLinear_bias_emax_ne_zero {fB : ℝ → ℝ} {E D x₁ x₂ y βA βB : ℝ} (hE : E ≠ 0)
    (hD : 0 < D) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (h12 : x₁ ≠ x₂)
    (h₁ : linearDoseResponse βA x₂ = emaxDoseResponse E D x₂)
    (h₂ : linearDoseResponse βA x₁ - linearDoseResponse βB y =
      emaxDoseResponse E D x₁ - fB y) :
    linearDoseResponse βB y - fB y ≠ 0 := by
  rw [linkedLinear_bias_emax hD hx₁ hx₂ h₁ h₂]
  have : (D + x₁) * (D + x₂) ≠ 0 := by positivity
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hE hx₁.ne') (sub_ne_zero.2 h12)) this

end NetworkMetaAnalysis

end CausalInference
