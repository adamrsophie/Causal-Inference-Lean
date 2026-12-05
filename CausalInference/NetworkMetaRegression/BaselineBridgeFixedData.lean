/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.BaselineBridgeFixed
public import CausalInference.NetworkMetaRegression.UnanchoredIdentification

/-!
# Data scenarios for a fixed baseline bridge

The cell intercept and cell slope separate what each arm observes from what the bridge supplies.

## Main results

* `MultilevelModel.baseline_bridge_two_arm_slopes`: the two cell slopes and their difference
  from two full rank arms without a baseline bridge.
* `MultilevelModel.baseline_bridge_single_arm_slope`: the cell parameters, but not their
  slope decomposition, from individual data on a single non-reference arm.
* `MultilevelModel.baseline_bridge_single_arm_of_shared`: the single arm effect from a
  bridge and individual data under shared effect modifiers.
* `MultilevelModel.baseline_bridge_aggregate_effect_eq_calibrated`: the aggregate study
  effect is the calibrated shift minus the bridged baseline.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
* C. O. Chandler and K. J. Ishak (2026),
  *Anchors away: navigating single-arm indirect comparisons with multilevel unanchored
  meta-regression*, arXiv:2606.20341.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory NetworkMetaAnalysis

namespace MultilevelModel

variable {J K : Type*} {p : ℕ} {ginv : ℝ → ℝ} {M N : MultilevelModel J K p}

/-- Individual data from two arms of the same study with full affine rank determine both cell
slopes, the within-study interaction contrast, and the treatment intercept contrast.
No baseline equality is required. -/
theorem baseline_bridge_two_arm_slopes {j : J} {a b : K}
    {Fa Fb : Measure (Fin p → ℝ)} (hmono : StrictMono ginv)
    (hra : AffineRank Fa) (hrb : AffineRank Fb)
    (ha : M.surface ginv (M.μ j) a =ᵐ[Fa] N.surface ginv (N.μ j) a)
    (hb : M.surface ginv (M.μ j) b =ᵐ[Fb] N.surface ginv (N.μ j) b) :
    M.cellSlope a = N.cellSlope a ∧ M.cellSlope b = N.cellSlope b ∧
      M.β₂ b - M.β₂ a = N.β₂ b - N.β₂ a ∧ M.γ b - M.γ a = N.γ b - N.γ a := by
  obtain ⟨hca, hsa⟩ := cell_eq_of_ae_surface_eq hmono hra ha
  obtain ⟨hcb, hsb⟩ := cell_eq_of_ae_surface_eq hmono hrb hb
  refine ⟨hsa, hsb, funext fun k => ?_, by linarith⟩
  have ea := congrFun hsa k
  have eb := congrFun hsb k
  simp only [Pi.add_apply, Pi.sub_apply] at ea eb ⊢
  linarith

/-- Full rank individual data determine the cell intercept and cell slope. For a single
non-reference arm with at least one covariate, the same surface is compatible with a
different prognostic vector and a different modifier vector, even with fixed study baselines. -/
theorem baseline_bridge_single_arm_slope {j : J} {r k : K} {F : Measure (Fin p → ℝ)}
    (M : MultilevelModel J K p) (hmono : StrictMono ginv) (hrank : AffineRank F)
    (hM : M.IsAnchoredAt r) (hk : k ≠ r) (hp : 0 < p) :
    (∀ P : MultilevelModel J K p,
      P.surface ginv (P.μ j) k =ᵐ[F] M.surface ginv (M.μ j) k →
      P.cellIntercept j k = M.cellIntercept j k ∧ P.cellSlope k = M.cellSlope k) ∧
      ∃ P : MultilevelModel J K p, P.IsAnchoredAt r ∧ P.μ = M.μ ∧
        P.β₁ ≠ M.β₁ ∧ P.β₂ k ≠ M.β₂ k ∧
        ∀ g : ℝ → ℝ, P.surface g (P.μ j) k = M.surface g (M.μ j) k := by
  classical
  let v : Fin p → ℝ := fun _ => 1
  let P : MultilevelModel J K p := { M with
    β₁ := M.β₁ + v
    β₂ := Function.update M.β₂ k (M.β₂ k - v) }
  refine ⟨fun _ => cell_eq_of_ae_surface_eq hmono hrank,
    ⟨P, ⟨hM.1, ?_⟩, rfl, ?_, ?_, fun g => ?_⟩⟩
  · simp [P, Function.update_of_ne hk.symm, hM.2]
  · intro h
    have e := congrFun h ⟨0, hp⟩
    simp [P, v] at e
  · intro h
    have e := congrFun h ⟨0, hp⟩
    simp [P, v] at e
  · rw [surface_eq_cell, surface_eq_cell]
    have h : P.cellSlope k = M.cellSlope k := by
      simp only [P, v, cellSlope, Function.update_self]
      abel
    rw [h]
    rfl

/-- Individual data in a reference arm and a bridged single arm identify the shared
modifier vector of the active treatments, the prognostic vector, the bridged baseline,
and the effect of the single arm. -/
theorem baseline_bridge_single_arm_of_shared {arms : J → Finset K} {B : BaselineBridges J}
    {F : ArmIndex arms → Measure (Fin p → ℝ)} (xr xk : ArmIndex arms)
    (hpair : (xr.1.1, xk.1.1) ∈ B) (hk : xk.1.2 ≠ xr.1.2) (hmono : StrictMono ginv)
    (hM : M.IsAnchoredAt xr.1.2) (hN : N.IsAnchoredAt xr.1.2)
    (hMb : M.SatisfiesBaselineBridges B) (hNb : N.SatisfiesBaselineBridges B)
    (hMs : M.SharedEffectModifiers {k | k ≠ xr.1.2})
    (hNs : N.SharedEffectModifiers {k | k ≠ xr.1.2})
    (hrr : AffineRank (F xr)) (hrk : AffineRank (F xk))
    (hr : M.surface ginv (M.μ xr.1.1) xr.1.2 =ᵐ[F xr]
      N.surface ginv (N.μ xr.1.1) xr.1.2)
    (ha : M.surface ginv (M.μ xk.1.1) xk.1.2 =ᵐ[F xk]
      N.surface ginv (N.μ xk.1.1) xk.1.2) :
    M.μ xk.1.1 = N.μ xk.1.1 ∧ M.γ xk.1.2 = N.γ xk.1.2 ∧
      M.β₁ = N.β₁ ∧ M.β₂ = N.β₂ := by
  have hcls (P : MultilevelModel J K p)
      (h : P.SharedEffectModifiers {k | k ≠ xr.1.2}) :
      P.ClassEffectModifiers xr.1.2 (fun _ => ()) := fun _ a ha b hb => h a ha.1 b hb.1
  have hs := network_slopes_of_class (cls := fun _ => ()) hmono hM hN
    (hcls M hMs) (hcls N hNs) xr rfl hrr hr (fun _ _ => xk)
    (fun _ _ => ⟨hk, rfl⟩) (fun _ _ => hrk) (fun _ _ => ha)
  have hrμ := (cell_eq_of_ae_surface_eq hmono hrr hr).1
  simp only [hM.1, hN.1, add_zero] at hrμ
  have hμ : M.μ xk.1.1 = N.μ xk.1.1 := (hMb hpair).symm.trans (hrμ.trans (hNb hpair))
  have hc := (cell_eq_of_ae_surface_eq hmono hrk ha).1
  exact ⟨hμ, by linarith, hs⟩

/-- A single aggregate arm supplies one shift-mean equation. With its cell slope known,
the unique shift solving it is the arm's cell intercept, so its effect is that shift
minus the baseline of the study supplying the bridge. -/
theorem baseline_bridge_aggregate_effect_eq_calibrated {B : BaselineBridges J} {i j : J} {k : K}
    {F : Measure (Fin p → ℝ)} [IsProbabilityMeasure F] (hmono : StrictMono ginv)
    (hM : M.SatisfiesBaselineBridges B) (hij : (i, j) ∈ B)
    (hint : ∀ s, Integrable (fun x => ginv (s + x ⬝ᵥ M.cellSlope k)) F) :
    M.γ k = calibratedShift F ginv (M.cellSlope k) (M.armMean ginv (M.μ j) F k) - M.μ i := by
  rw [armMean_eq_cell, calibratedShift_eq hmono hint, cellIntercept, hM hij]
  ring

end MultilevelModel

end CausalInference.NetworkMetaRegression
