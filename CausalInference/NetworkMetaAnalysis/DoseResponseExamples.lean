/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.DoseResponseLink

/-!
# Worked examples of dose-response identification and linking

* **The disconnected example of Petropoulou et al. (2026)** (`petroNet`): nodes `A₁, A₂, B₂, C₁,
  C₁.₅, P` (agent and dose), studies `A₁` against `B₂`, `A₁` against `C₁.₅`, `B₂` against
  `C₁.₅`, `C₁` against `P` and `A₂` against `P`. The comparison graph has two components
  (`petroNet_not_reachable`), so the standard model does not identify `A₁` against `P`
  (`petroNet_standard_not_ident`); under the linear dose-response model all three agent
  parameters are identified (`petroNet_linear_param_eq`), and the linear design of the five
  comparisons in the agents `A, B, C` has trivial kernel (`petroNet_doseDesign_injective`), the
  rank three stated in the paper.
* **Separate placebo nodes** (`twoPlaceboNet`): `A₁` against `A₀` and `B₁` against `B₀`, with
  `A₀` and `B₀` of dose zero. The nodes `A₁` and `B₁` are in different components
  (`twoPlaceboNet_not_reachable`), yet every dose-response family identifies the contrast of
  `B₁` against `A₁` (`twoPlaceboNet_crossContrast_eq`).
* **Emax with one observed dose** (`emaxNet_same_means`): one study of `A` at dose `1` against
  placebo. The Emax parameters `(2, 1)` and `(3, 2)` give the same arm means, with the same
  contrast `1` at the observed dose and different values `4/3` and `3/2` at dose `2`; so the
  observed contrast is identified while the parameters and the contrast at an unobserved dose are
  not. With `E = 0` the parameters `(0, 1)` and `(0, 2)` agree at every dose
  (`emax_zero_not_ident`), so two positive doses do not identify `D` then.
* **Nesting with one dose per agent** (`oneDoseNet_range_eq`): agents `A` and `B` each at dose `1`
  and a placebo; the linear agent model and the standard model have the same effect vectors.
* **Linked linear fit of an Emax curve** (`linkedLinear_emax_example`): `E = 2`, `D = 1`, doses
  `x₁ = 1`, `x₂ = 2`, `f_B(1) = 1/2`; the linear fit gives `β_A = 2/3`, `β_B = 1/6`, and the bias
  of `B` at dose `1` against placebo is `-1/3`.

## Main results

* `armContrast_label_eq_of_reachable`.
* `petroNet_not_reachable`, `petroNet_standard_not_ident`, `petroNet_linear_param_eq`,
  `petroNet_doseDesign_injective`.
* `twoPlaceboNet_not_reachable`, `twoPlaceboNet_crossContrast_eq`.
* `emaxNet_same_means`, `emax_zero_not_ident`, `emax_one_dose_example`,
  `emax_two_doses_example`, `emax_unobserved_example`, `linear_exponential_one_dose_example`.
* `oneDoseNet_range_eq`, `linkedLinear_emax_example`, `linkedLinear_emax_example_ne`.
* Further instances (`doseResponse_zero_example`, `emax_eq_iff_example`,
  `emax_two_doses_iff_example`, `emax_exists_one_dose_example`,
  `twoPlaceboNet_withinContrast_eq`, `twoPlaceboNet_effect_eq`, `oneDoseNet_saturated_example`,
  `linkedLinear_bias_example`): one numeric instance for each general theorem not used above.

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

/-- **A labeling constant on every within-study contrast is constant on components.** If
`c (base j) = c k` for every arm `(j, k)`, then `c s = c t` whenever `s` and `t` are joined in the
comparison graph of the studies. -/
theorem armContrast_label_eq_of_reachable {J K L : Type*}
    {arms : J → Finset K} {base : J → K} (c : K → L)
    (hc : ∀ e : ArmContrast arms base, c (base e.1.1.1) = c e.1.1.2) {s t : K}
    (hst : (armContrastGraph arms base).Reachable s t) : c s = c t := by
  obtain ⟨w⟩ := hst
  induction w with
  | nil => rfl
  | cons h _ ih =>
    rw [← ih]
    rw [armContrastGraph, comparisonGraph_adj] at h
    obtain ⟨-, ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩⟩ := h
    · rw [← h1, ← h2]; exact hc e
    · rw [← h1, ← h2]; exact (hc e).symm

/-- Adjacency in the comparison graph from one arm of a study. -/
theorem armContrastGraph_reachable_of_arm {J K : Type*}
    {arms : J → Finset K} {base : J → K} (j : J) (k : K) (hk : k ∈ arms j)
    (hne : k ≠ base j) : (armContrastGraph arms base).Reachable (base j) k := by
  refine SimpleGraph.Adj.reachable ?_
  rw [armContrastGraph, comparisonGraph_adj]
  exact ⟨hne.symm, Or.inl ⟨⟨⟨(j, k), hk⟩, hne⟩, rfl, rfl⟩⟩

/-! ### The disconnected example of Petropoulou et al. -/

/-- Arms of the disconnected example, nodes `0 = A₁, 1 = A₂, 2 = B₂, 3 = C₁, 4 = C₁.₅, 5 = P`:
studies `A₁B₂`, `A₁C₁.₅`, `B₂C₁.₅`, `C₁P`, `A₂P`. -/
def petroNetArms : Fin 5 → Finset (Fin 6) := ![{0, 2}, {0, 4}, {2, 4}, {3, 5}, {1, 5}]

/-- Baselines of the disconnected example: the first arm of each study. -/
def petroNetBase : Fin 5 → Fin 6 := ![0, 0, 2, 3, 1]

/-- Agents of the nodes: `0 = A, 1 = B, 2 = C, 3 = P`. -/
def petroNetAgent : Fin 6 → Fin 4 := ![0, 0, 1, 2, 2, 3]

/-- Doses of the nodes. -/
noncomputable def petroNetDose : Fin 6 → ℝ := ![1, 2, 2, 1, 3 / 2, 0]

theorem petroNetBase_mem : ∀ j, petroNetBase j ∈ petroNetArms j := by decide

/-- The disconnected example has two components: `A₁` is not joined to `P`. -/
theorem petroNet_not_reachable :
    ¬(armContrastGraph petroNetArms petroNetBase).Reachable 0 5 := by
  intro h
  have := armContrast_label_eq_of_reachable (fun k : Fin 6 => decide (k = 1 ∨ k = 3 ∨ k = 5))
    (by decide) h
  exact absurd this (by decide)

/-- **The standard model does not identify `A₁` against `P` in the disconnected example**, even
with the normalization `f_P = 0`. -/
theorem petroNet_standard_not_ident (a : Fin 5 → ℝ) {f : Fin 6 → ℝ} (hf : f 5 = 0) :
    ∃ (a' : Fin 5 → ℝ) (f' : Fin 6 → ℝ), f' 5 = 0 ∧
      (∀ x : ArmIndex petroNetArms, a' x.1.1 + f' x.1.2 = a x.1.1 + f x.1.2) ∧
      f' 5 - f' 0 ≠ f 5 - f 0 :=
  armAdditive_not_ident_of_not_reachable 5 petroNet_not_reachable a hf

/-- **The linear dose-response model identifies all agent parameters in the disconnected
example.** If `(a, θ)` and `(a', θ')` give the same arm means under the effects `θ_{agent k} x_k`,
then `θ_A = θ'_A`, `θ_B = θ'_B` and `θ_C = θ'_C`. -/
theorem petroNet_linear_param_eq {a a' : Fin 5 → ℝ} {θ θ' : Fin 4 → ℝ}
    (hm : ∀ x : ArmIndex petroNetArms,
      a x.1.1 + agentDoseEffect petroNetAgent petroNetDose id θ x.1.2 =
        a' x.1.1 + agentDoseEffect petroNetAgent petroNetDose id θ' x.1.2) :
    θ 0 = θ' 0 ∧ θ 1 = θ' 1 ∧ θ 2 = θ' 2 := by
  have hz : petroNetDose 5 = 0 := by simp [petroNetDose]
  have r51 : (armContrastGraph petroNetArms petroNetBase).Reachable 5 1 :=
    (armContrastGraph_reachable_of_arm (base := petroNetBase) 4 5 (by decide) (by decide)).symm
  have r53 : (armContrastGraph petroNetArms petroNetBase).Reachable 5 3 :=
    (armContrastGraph_reachable_of_arm (base := petroNetBase) 3 5 (by decide) (by decide)).symm
  have r02 : (armContrastGraph petroNetArms petroNetBase).Reachable 0 2 :=
    armContrastGraph_reachable_of_arm (base := petroNetBase) 0 2 (by decide) (by decide)
  have hA := agentDose_param_eq_of_anchored petroNetBase_mem rfl hm hz r51
    (by simp [petroNetDose])
  have hC := agentDose_param_eq_of_anchored petroNetBase_mem rfl hm hz r53
    (by simp [petroNetDose])
  have hB := agentDose_eq_of_anchored petroNetBase_mem (h := id) rfl hm hz r51
    (by simp [petroNetDose]) (u := 1) (v := 0) rfl r02
  simp only [agentDoseEffect, petroNetAgent, petroNetDose] at hA hB hC
  norm_num at hA hB hC
  exact ⟨hA, hB, hC⟩

/-- The linear dose-response design of the five comparisons of the disconnected example in the
agents `A, B, C` (the placebo column is zero). -/
noncomputable def petroNetDoseDesign : Matrix (Fin 5) (Fin 3) ℝ :=
  !![1, -2, 0; 1, 0, -3 / 2; 0, 2, -3 / 2; 0, 0, 1; 2, 0, 0]

/-- **The linear dose-response design of the disconnected example has trivial kernel**, so its
rank is three. -/
theorem petroNet_doseDesign_injective : Function.Injective petroNetDoseDesign.mulVec := by
  intro v w h
  have e : ∀ i, (petroNetDoseDesign *ᵥ v) i = (petroNetDoseDesign *ᵥ w) i := fun i => by rw [h]
  have e0 : v 0 + -(2 * v 1) = w 0 + -(2 * w 1) := by
    simpa [petroNetDoseDesign, mulVec, dotProduct, Fin.sum_univ_succ] using e 0
  have e3 : v 2 = w 2 := by
    simpa [petroNetDoseDesign, mulVec, dotProduct, Fin.sum_univ_succ] using e 3
  have e4 : v 0 = w 0 := by
    simpa [petroNetDoseDesign, mulVec, dotProduct, Fin.sum_univ_succ] using e 4
  funext i
  fin_cases i
  · exact e4
  · change v 1 = w 1
    linarith
  · exact e3

/-! ### Separate placebo nodes -/

/-- Arms of two studies `A₁A₀` and `B₁B₀`: nodes `0 = A₁, 1 = A₀, 2 = B₁, 3 = B₀`. -/
def twoPlaceboArms : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]

/-- Baselines: the dose zero arm of each study. -/
def twoPlaceboBase : Fin 2 → Fin 4 := ![1, 3]

/-- Doses: `A₁` and `B₁` at dose `1`, `A₀` and `B₀` at dose `0`. -/
noncomputable def twoPlaceboDose : Fin 4 → ℝ := ![1, 0, 1, 0]

theorem twoPlaceboBase_mem : ∀ j, twoPlaceboBase j ∈ twoPlaceboArms j := by decide

/-- `A₁` and `B₁` lie in different components of the comparison graph. -/
theorem twoPlaceboNet_not_reachable :
    ¬(armContrastGraph twoPlaceboArms twoPlaceboBase).Reachable 0 2 := by
  intro h
  have := armContrast_label_eq_of_reachable (fun k : Fin 4 => decide (k = 0 ∨ k = 1))
    (by decide) h
  exact absurd this (by decide)

/-- **Dose zero links the two studies**: under every dose-response family the contrast of `B₁`
against `A₁` is determined by the arm means. -/
theorem twoPlaceboNet_crossContrast_eq {Θ : Type*} {e : Θ → Fin 4 → ℝ}
    (hzero : ∀ θ k, twoPlaceboDose k = 0 → e θ k = 0) {a a' : Fin 2 → ℝ} {θ θ' : Θ}
    (h : ∀ x : ArmIndex twoPlaceboArms, a x.1.1 + e θ x.1.2 = a' x.1.1 + e θ' x.1.2) :
    e θ 2 - e θ 0 = e θ' 2 - e θ' 0 :=
  doseResponse_crossContrast_eq twoPlaceboBase_mem hzero h (z₁ := 1) (z₂ := 3)
    (by simp [twoPlaceboDose]) (by simp [twoPlaceboDose])
    (armContrastGraph_reachable_of_arm (base := twoPlaceboBase) 0 0 (by decide) (by decide))
    (armContrastGraph_reachable_of_arm (base := twoPlaceboBase) 1 2 (by decide) (by decide))

/-! ### Emax with one observed dose -/

/-- **One observed Emax dose: the parameters are not identified, the observed contrast is.** In
one study of `A` at dose `1` against placebo, the Emax parameters `(2, 1)` and `(3, 2)` give the
same arm means for every intercept; the contrast at dose `1` is `1` under both, and the values at
the unobserved dose `2` are `4/3` and `3/2`. -/
theorem emaxNet_same_means (a : ℝ) :
    (∀ k : Fin 2, a + emaxDoseResponse 2 1 (![1, 0] k) = a + emaxDoseResponse 3 2 (![1, 0] k)) ∧
      emaxDoseResponse 2 1 1 = 1 ∧ emaxDoseResponse 3 2 1 = 1 ∧
      emaxDoseResponse 2 1 2 = 4 / 3 ∧ emaxDoseResponse 3 2 2 = 3 / 2 := by
  refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩ <;> try fin_cases k
  all_goals norm_num [emaxDoseResponse]

/-- **With `E = 0` two positive doses do not identify `D`**: `(0, 1)` and `(0, 2)` agree at every
dose. -/
theorem emax_zero_not_ident :
    ∀ x : ℝ, emaxDoseResponse 0 1 x = emaxDoseResponse 0 2 x := fun x => by
  rw [emaxDoseResponse_zero_emax, emaxDoseResponse_zero_emax]

/-- The rescaled curve at dose `1`: from `(2, 1)` and `D' = 2` the rescaling gives `E' = 3`. -/
theorem emax_one_dose_example :
    emaxDoseResponse (2 * (2 + 1) / (1 + 1)) 2 1 = emaxDoseResponse 2 1 1 ∧
      (2 * (2 + 1) / (1 + 1) : ℝ) = 3 :=
  ⟨emaxDoseResponse_rescale 2 one_pos two_pos one_pos, by norm_num⟩

/-- **Two doses identify `(E, D)` when `E ≠ 0`**: values `1` at dose `1` and `4/3` at dose `2`
force `(E', D') = (2, 1)` among `D' > 0`. -/
theorem emax_two_doses_example {E' D' : ℝ} (hD' : 0 < D') (h₁ : emaxDoseResponse E' D' 1 = 1)
    (h₂ : emaxDoseResponse E' D' 2 = 4 / 3) : E' = 2 ∧ D' = 1 := by
  have e1 : emaxDoseResponse 2 1 1 = 1 := by norm_num [emaxDoseResponse]
  have e2 : emaxDoseResponse 2 1 2 = 4 / 3 := by norm_num [emaxDoseResponse]
  obtain ⟨hE, hD⟩ := emaxDoseResponse_ident_two_doses (by norm_num : (2 : ℝ) ≠ 0) one_pos hD'
    one_pos two_pos (by norm_num) (e1.trans h₁.symm) (e2.trans h₂.symm)
  exact ⟨hE.symm, hD.symm⟩

/-- **One positive dose leaves the value at dose `2` open**: the rescaled parameters `(3, 2)` of
`(2, 1)` at dose `1` differ from `(2, 1)` at dose `2`. -/
theorem emax_unobserved_example : emaxDoseResponse (2 * (2 + 1) / (1 + 1)) 2 2 ≠
    emaxDoseResponse 2 1 2 :=
  emaxDoseResponse_unobserved_ne (by norm_num) one_pos two_pos (by norm_num) one_pos two_pos
    (by norm_num)

/-- One dose identifies the linear and the exponential models: at dose `2`, `β = 3` is the only
linear slope with value `6`, and the only exponential coefficient with value `3 (1 - e^{-2})` at
rate `1`. -/
theorem linear_exponential_one_dose_example {β : ℝ} :
    (linearDoseResponse β 2 = 6 ↔ β = 3) ∧
      (exponentialDoseResponse 1 β 2 = exponentialDoseResponse 1 3 2 ↔ β = 3) := by
  refine ⟨?_, exponentialDoseResponse_inj_iff one_ne_zero two_ne_zero β 3⟩
  rw [show (6 : ℝ) = linearDoseResponse 3 2 by norm_num [linearDoseResponse]]
  exact linearDoseResponse_inj_iff two_ne_zero β 3

/-! ### Nesting with one dose per agent -/

/-- Agents of the nodes `0 = A₁, 1 = B₁, 2 = P`: `A`, `B`, and `A` at dose zero. -/
def oneDoseAgent : Fin 3 → Fin 2 := ![0, 1, 0]

/-- Doses of the nodes `A₁, B₁, P`. -/
noncomputable def oneDoseDose : Fin 3 → ℝ := ![1, 1, 0]

/-- **One dose per agent: the linear agent model is the standard model.** -/
theorem oneDoseNet_range_eq :
    Set.range (agentDoseEffect oneDoseAgent oneDoseDose id) =
      Set.range (saturatedDoseEffect oneDoseDose) :=
  agentDose_range_eq_saturated oneDoseAgent oneDoseDose rfl (fun _ h => h)
    (by
      intro k k' hk hdk hdk'
      fin_cases k <;> fin_cases k' <;> simp_all [oneDoseAgent, oneDoseDose])

/-! ### Linked linear fit of an Emax curve -/

/-- **The linked linear fit of an Emax curve is biased.** With `E = 2`, `D = 1`, doses `1` and `2`
of `A` and `f_B(1) = 1/2`, the linear parameters reproducing the comparisons are `β_A = 2/3` and
`β_B = 1/6`, and the bias of `B` at dose `1` against placebo is `-1/3`, as given by
`E x₁ (x₁ - x₂)/((D + x₁)(D + x₂))`. -/
theorem linkedLinear_emax_example :
    linearDoseResponse (2 / 3) 2 = emaxDoseResponse 2 1 2 ∧
      linearDoseResponse (2 / 3) 1 - linearDoseResponse (1 / 6) 1 =
        emaxDoseResponse 2 1 1 - 1 / 2 ∧
      linearDoseResponse (1 / 6) 1 - 1 / 2 = -1 / 3 ∧
      (2 * 1 * (1 - 2) / ((1 + 1) * (1 + 2)) : ℝ) = -1 / 3 := by
  have h1 : linearDoseResponse (2 / 3) 2 = emaxDoseResponse 2 1 2 := by
    norm_num [linearDoseResponse, emaxDoseResponse]
  have h2 : linearDoseResponse (2 / 3) 1 - linearDoseResponse (1 / 6) 1 =
      emaxDoseResponse 2 1 1 - (fun _ : ℝ => (1 / 2 : ℝ)) 1 := by
    norm_num [linearDoseResponse, emaxDoseResponse]
  have hb := linkedLinear_bias_emax (fB := fun _ : ℝ => (1 / 2 : ℝ)) (y := 1) (βB := 1 / 6)
    one_pos one_pos two_pos h1 h2
  refine ⟨h1, h2, ?_, by norm_num⟩
  rw [show (1 / 2 : ℝ) = (fun _ : ℝ => (1 / 2 : ℝ)) 1 from rfl, hb]
  norm_num

/-- The linked linear fit of the Emax example is biased, as the general criterion says. -/
theorem linkedLinear_emax_example_ne :
    linearDoseResponse (1 / 6) 1 - (fun _ : ℝ => (1 / 2 : ℝ)) 1 ≠ 0 :=
  linkedLinear_bias_emax_ne_zero (fB := fun _ : ℝ => (1 / 2 : ℝ)) (E := 2) (D := 1) (x₁ := 1)
    (x₂ := 2) (y := 1) (βA := 2 / 3) (by norm_num) one_pos one_pos two_pos (by norm_num)
    (by norm_num [linearDoseResponse, emaxDoseResponse])
    (by norm_num [linearDoseResponse, emaxDoseResponse])

/-! ### Further instances -/

/-- **Every model is zero at dose zero**: the linear, exponential and Emax curves with parameters
`2`, `(1, 2)` and `(2, 1)` vanish at dose `0`. -/
theorem doseResponse_zero_example :
    linearDoseResponse 2 0 = 0 ∧ exponentialDoseResponse 1 2 0 = 0 ∧
      emaxDoseResponse 2 1 0 = 0 :=
  ⟨linearDoseResponse_zero 2, exponentialDoseResponse_zero 1 2, emaxDoseResponse_zero 2 1⟩

/-- **The Emax equation at one dose with numbers**: `(2, 1)` and `(3, 2)` agree at dose `1`
because `2 (2 + 1) = 3 (1 + 1)`. -/
theorem emax_eq_iff_example : emaxDoseResponse 2 1 1 = emaxDoseResponse 3 2 1 :=
  (emaxDoseResponse_eq_iff one_pos two_pos one_pos).2 (by norm_num)

/-- **The two dose criterion with numbers**: `(2, 1)` and `(3, 2)` do not agree at both doses
`1` and `2`, since neither `E = E' = 0` nor `(E, D) = (E', D')`. -/
theorem emax_two_doses_iff_example :
    ¬(emaxDoseResponse 2 1 1 = emaxDoseResponse 3 2 1 ∧
      emaxDoseResponse 2 1 2 = emaxDoseResponse 3 2 2) := fun h => by
  rcases (emaxDoseResponse_two_doses_iff one_pos two_pos one_pos two_pos (by norm_num)).1 h with
    h | h <;> norm_num at h

/-- **One dose leaves a second Emax parameter**: at dose `1` some `(E', D') ≠ (2, 1)` with
`D' > 0` has the value of `(2, 1)`. -/
theorem emax_exists_one_dose_example :
    ∃ E' D' : ℝ, 0 < D' ∧ (E', D') ≠ (2, 1) ∧ emaxDoseResponse E' D' 1 = emaxDoseResponse 2 1 1 :=
  exists_emaxDoseResponse_ne_eq_one_dose 2 one_pos one_pos

/-- **Equal arm means fix the contrasts within a component**: in the separate placebo network
the contrast of `A₁` against `A₀` is determined by the arm means. -/
theorem twoPlaceboNet_withinContrast_eq {a a' : Fin 2 → ℝ} {f f' : Fin 4 → ℝ}
    (h : ∀ x : ArmIndex twoPlaceboArms, a x.1.1 + f x.1.2 = a' x.1.1 + f' x.1.2) :
    f 0 - f 1 = f' 0 - f' 1 :=
  armAdditive_sub_eq_of_reachable twoPlaceboBase_mem h
    (armContrastGraph_reachable_of_arm (base := twoPlaceboBase) 0 0 (by decide) (by decide))

/-- **A node joined to a dose zero node has an identified effect**: in the separate placebo
network the effect of `A₁` is determined by the arm means under every dose-response family. -/
theorem twoPlaceboNet_effect_eq {Θ : Type*} {e : Θ → Fin 4 → ℝ}
    (hzero : ∀ θ k, twoPlaceboDose k = 0 → e θ k = 0) {a a' : Fin 2 → ℝ} {θ θ' : Θ}
    (h : ∀ x : ArmIndex twoPlaceboArms, a x.1.1 + e θ x.1.2 = a' x.1.1 + e θ' x.1.2) :
    e θ 0 = e θ' 0 :=
  doseResponse_eq_of_reachable_zero twoPlaceboBase_mem hzero h (z := 1)
    (by simp [twoPlaceboDose])
    (armContrastGraph_reachable_of_arm (base := twoPlaceboBase) 0 0 (by decide) (by decide))

/-- **The range of the standard model**: with doses `(1, 1, 0)`, the effect vector `(1, 2, 0)` is
attained and `(1, 2, 5)` is not, since the dose zero node has effect `0`. -/
theorem oneDoseNet_saturated_example :
    (∃ θ, saturatedDoseEffect oneDoseDose θ = ![1, 2, 0]) ∧
      ¬∃ θ, saturatedDoseEffect oneDoseDose θ = ![1, 2, 5] := by
  refine ⟨(saturatedDose_eq_iff _ _).2 fun k hk => ?_, fun h => ?_⟩
  · fin_cases k <;> simp_all [oneDoseDose]
  · have := (saturatedDose_eq_iff _ _).1 h 2 (by simp [oneDoseDose])
    norm_num at this

/-- **The general bias of the linked linear fit with numbers**: for the Emax curve `(2, 1)`, doses
`x₁ = 1`, `x₂ = 2` and `f_B(1) = 1/2`, the bias is `f_A(2) · 1/2 - f_A(1) = 2/3 - 1 = -1/3`. -/
theorem linkedLinear_bias_example :
    linearDoseResponse (1 / 6) 1 - (fun _ : ℝ => (1 / 2 : ℝ)) 1 = -1 / 3 := by
  rw [linkedLinear_bias (fA := emaxDoseResponse 2 1) (fB := fun _ : ℝ => (1 / 2 : ℝ))
    (x₁ := 1) (x₂ := 2) (y := 1) (βA := 2 / 3) (βB := 1 / 6) two_ne_zero
    (by norm_num [linearDoseResponse, emaxDoseResponse])
    (by norm_num [linearDoseResponse, emaxDoseResponse])]
  norm_num [emaxDoseResponse]

end NetworkMetaAnalysis

end CausalInference
