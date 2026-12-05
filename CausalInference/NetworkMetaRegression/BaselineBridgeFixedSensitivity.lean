/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.BaselineBridgeFixed
public import CausalInference.NetworkMetaRegression.UnanchoredModel

/-!
# Baseline differences between disconnected network components

Shifting a component's intercepts and treatment effects in opposite directions preserves its
observed predictors. A fixed baseline equality selects the amount of the shift.

## Main definitions

* `MultilevelModel.baselineBridgeAdjusted`: opposing shifts of baselines and effects.

## Main results

* `MultilevelModel.exists_baseline_difference_of_disconnected`: the unbridged data are
  compatible with every difference between the two anchor baselines.
* `MultilevelModel.baseline_bridge_adjustment`,
  `MultilevelModel.existsUnique_baseline_bridge_fit`: the shifts and the unique bridged fit.
* `MultilevelModel.baseline_bridge_marginal_bias_identity`,
  `MultilevelModel.baseline_bridge_marginal_bias_order`: bias at a common target baseline.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory NetworkMetaAnalysis EffectMeasure

namespace MultilevelModel

variable {J K : Type*} {p : ℕ} {arms : J → Finset K} {base : J → K}

/-- If the two anchor studies are in different components, every baseline difference is
compatible with the observed surfaces, with the same reference normalization and slopes. -/
theorem exists_baseline_difference_of_disconnected [Finite J] [Finite K]
    (hbase : ∀ j, base j ∈ arms j) {r : K} {i j : J}
    (hij : ¬(armContrastGraph arms base).Reachable (base i) (base j))
    (M : MultilevelModel J K p) (hM : M.IsAnchoredAt r) (d : ℝ) :
    ∃ N : MultilevelModel J K p, N.IsAnchoredAt r ∧ N.β₁ = M.β₁ ∧ N.β₂ = M.β₂ ∧
      N.μ j - N.μ i = d ∧ ∀ (ginv : ℝ → ℝ) (x : ArmIndex arms),
        N.surface ginv (N.μ x.1.1) x.1.2 = M.surface ginv (M.μ x.1.1) x.1.2 := by
  obtain ⟨P, h₁, h₂, hr, hdata, hne⟩ :=
    network_not_identifiable_of_not_reachable r hij M hM.1
  have hcell (x : ArmIndex arms) :
      P.μ x.1.1 + P.γ x.1.2 = M.μ x.1.1 + M.γ x.1.2 := by
    simpa [armMean, surface, eta_eq_affine] using hdata id (fun _ => Measure.dirac 0) x
  have hi := hcell ⟨(i, base i), hbase i⟩
  have hj := hcell ⟨(j, base j), hbase j⟩
  have hgap : (P.μ j - P.μ i) - (M.μ j - M.μ i) ≠ 0 := fun he => hne (by
    dsimp at hi hj
    linarith)
  let c := (d - (M.μ j - M.μ i)) / ((P.μ j - P.μ i) - (M.μ j - M.μ i))
  let N : MultilevelModel J K p := { M with
    μ := fun l => M.μ l + c * (P.μ l - M.μ l)
    γ := fun k => M.γ k + c * (P.γ k - M.γ k) }
  refine ⟨N, ⟨by simp [N, hM.1, hr], hM.2⟩, rfl, rfl, ?_, fun ginv x => ?_⟩
  · change M.μ j + c * (P.μ j - M.μ j) - (M.μ i + c * (P.μ i - M.μ i)) = d
    calc
      _ = (M.μ j - M.μ i) + c * ((P.μ j - P.μ i) - (M.μ j - M.μ i)) := by ring
      _ = d := by dsimp only [c]; rw [div_mul_cancel₀ _ hgap]; ring
  · rw [surface_eq_cell, surface_eq_cell]
    have he : N.cellIntercept x.1.1 x.1.2 = M.cellIntercept x.1.1 x.1.2 := by
      have hz : (P.μ x.1.1 - M.μ x.1.1) + (P.γ x.1.2 - M.γ x.1.2) = 0 := by
        linarith [hcell x]
      simp only [N, cellIntercept]
      linear_combination c * hz
    rw [he]
    rfl

/-- Add `d` to the effects in the component of `base j` and subtract `d` from the baselines
of studies in that component. -/
noncomputable def baselineBridgeAdjusted (M : MultilevelModel J K p)
    (arms : J → Finset K) (base : J → K) (j : J) (d : ℝ) : MultilevelModel J K p := by
  classical
  let shift (k : K) : ℝ := if (armContrastGraph arms base).Reachable (base j) k then d else 0
  exact { M with μ := fun l => M.μ l - shift (base l), γ := fun k => M.γ k + shift k }

private theorem bridge_reachable_arm {j : J} {k : K} (hk : k ∈ arms j) :
    (armContrastGraph arms base).Reachable (base j) k := by
  by_cases h : k = base j
  · rw [h]
  · exact (comparisonGraph_adj_of_ne
      (tail := fun e : ArmContrast arms base => base e.1.1.1) (head := fun e => e.1.1.2)
      ⟨⟨(j, k), hk⟩, h⟩ (Ne.symm h)).reachable

/-- A baseline difference `d = μ_j - μ_i` becomes a positive shift `d` of the effects in the
component of `j` and a negative shift of its study intercepts. The reference component is
unchanged. Both within-component contrasts and all observed arm surfaces are preserved. -/
theorem baseline_bridge_adjustment {r : K} {i j : J} {M : MultilevelModel J K p} {d : ℝ}
    (hM : M.IsAnchoredAt r) (hi : (armContrastGraph arms base).Reachable r (base i))
    (hj : ¬(armContrastGraph arms base).Reachable r (base j))
    (hd : M.μ j - M.μ i = d) :
    let N := M.baselineBridgeAdjusted arms base j d
    N.IsAnchoredAt r ∧ N.SatisfiesBaselineBridges ({(i, j)} : BaselineBridges J) ∧
      (∀ (ginv : ℝ → ℝ) (x : ArmIndex arms),
        N.surface ginv (N.μ x.1.1) x.1.2 = M.surface ginv (M.μ x.1.1) x.1.2) ∧
      (∀ k, (armContrastGraph arms base).Reachable r k → N.γ k = M.γ k) ∧
      (∀ k, (armContrastGraph arms base).Reachable (base j) k → N.γ k = M.γ k + d) ∧
      (∀ l, (armContrastGraph arms base).Reachable r (base l) → N.μ l = M.μ l) ∧
      (∀ l, (armContrastGraph arms base).Reachable (base j) (base l) → N.μ l = M.μ l - d) ∧
      (∀ k l, (armContrastGraph arms base).Reachable (base j) k →
        (armContrastGraph arms base).Reachable (base j) l →
        N.γ k - N.γ l = M.γ k - M.γ l) ∧
      ∀ k l, (armContrastGraph arms base).Reachable (base j) k →
        (armContrastGraph arms base).Reachable r l →
        (N.γ k - N.γ l) - (M.γ k - M.γ l) = d := by
  classical
  intro N
  have sep {k} (hk : (armContrastGraph arms base).Reachable r k) :
      ¬(armContrastGraph arms base).Reachable (base j) k := fun h => hj (hk.trans h.symm)
  have gr k (hk : (armContrastGraph arms base).Reachable r k) : N.γ k = M.γ k := by
    simp [N, baselineBridgeAdjusted, sep hk]
  have gj k (hk : (armContrastGraph arms base).Reachable (base j) k) : N.γ k = M.γ k + d := by
    simp [N, baselineBridgeAdjusted, hk]
  have mr l (hl : (armContrastGraph arms base).Reachable r (base l)) : N.μ l = M.μ l := by
    simp [N, baselineBridgeAdjusted, sep hl]
  have mj l (hl : (armContrastGraph arms base).Reachable (base j) (base l)) :
      N.μ l = M.μ l - d := by
    simp [N, baselineBridgeAdjusted, hl]
  refine ⟨⟨(gr r (SimpleGraph.Reachable.refl _)).trans hM.1, hM.2⟩, ?_, ?_,
    gr, gj, mr, mj, fun k l hk hl => ?_, fun k l hk hl => ?_⟩
  · intro u v huv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp huv)
    rw [mr _ hi, mj _ (SimpleGraph.Reachable.refl _)]
    linarith
  · intro ginv x
    rw [surface_eq_cell, surface_eq_cell]
    have he := bridge_reachable_arm (base := base) x.2
    have iffReach : (armContrastGraph arms base).Reachable (base j) x.1.2 ↔
        (armContrastGraph arms base).Reachable (base j) (base x.1.1) :=
      ⟨fun h => h.trans he.symm, fun h => h.trans he⟩
    have hs : N.cellIntercept x.1.1 x.1.2 = M.cellIntercept x.1.1 x.1.2 := by
      simp only [N, cellIntercept, baselineBridgeAdjusted, iffReach]
      ring
    rw [hs]
    rfl
  · rw [gj _ hk, gj _ hl]
    ring
  · rw [gj _ hk, gr _ hl]
    ring

/-- In a two-component network the shifted model is the unique reference-normalized model
with the given slopes and aggregate means that satisfies the single baseline bridge. -/
theorem existsUnique_baseline_bridge_fit [Finite J] [Finite K] {r : K} {i j : J}
    {M : MultilevelModel J K p} (hbase : ∀ l, base l ∈ arms l)
    (hM : M.IsAnchoredAt r) (hi : (armContrastGraph arms base).Reachable r (base i))
    (hj : ¬(armContrastGraph arms base).Reachable r (base j))
    (hcover : ∀ k, (armContrastGraph arms base).Reachable r k ∨
      (armContrastGraph arms base).Reachable (base j) k)
    {ginv : ℝ → ℝ} (hmono : StrictMono ginv)
    {F : ArmIndex arms → Measure (Fin p → ℝ)} [∀ x, IsProbabilityMeasure (F x)]
    (hint : ∀ x : ArmIndex arms, ∀ s,
      Integrable (fun y => ginv (s + y ⬝ᵥ M.cellSlope x.1.2)) (F x)) :
    ∃! N : MultilevelModel J K p, N.IsAnchoredAt r ∧
      N.SatisfiesBaselineBridges ({(i, j)} : BaselineBridges J) ∧
      (∀ k, N.cellSlope k = M.cellSlope k) ∧
      ∀ x : ArmIndex arms,
        N.armMean ginv (N.μ x.1.1) (F x) x.1.2 = M.armMean ginv (M.μ x.1.1) (F x) x.1.2 := by
  let N := M.baselineBridgeAdjusted arms base j (M.μ j - M.μ i)
  obtain ⟨hn, hb, hs, -⟩ := baseline_bridge_adjustment hM hi hj rfl
  have hdata (x : ArmIndex arms) :
      N.armMean ginv (N.μ x.1.1) (F x) x.1.2 = M.armMean ginv (M.μ x.1.1) (F x) x.1.2 := by
    rw [armMean, armMean, hs ginv x]
  refine ⟨N, ⟨hn, hb, fun _ => rfl, hdata⟩, fun P ⟨hp, hpb, hps, hpd⟩ => ?_⟩
  have hcon := BaselineBridges.connected_of_pair hbase
    (Set.mem_singleton (i, j)) fun k => (hcover k).imp hi.symm.trans id
  obtain ⟨hμ, hγ⟩ := network_identifiable_of_baseline_bridges hbase r hcon hmono
    hn.1 hp.1 hb hpb (fun k => (hps k).symm) hint fun x => (hdata x).trans (hpd x).symm
  have h₁ : P.β₁ = M.β₁ := by
    simpa only [cellSlope, hp.2, hM.2, add_zero] using hps r
  have h₂ : P.β₂ = M.β₂ := funext fun k => by
    have e := hps k
    rw [cellSlope, cellSlope, h₁] at e
    exact add_left_cancel e
  exact MultilevelModel.ext hμ.symm h₁ hγ.symm h₂

private theorem eta_baselineBridgeAdjusted_of_not_reachable
    (M : MultilevelModel J K p) {j : J} {a : K} {d : ℝ}
    (ha : ¬(armContrastGraph arms base).Reachable (base j) a) (α : ℝ) (x : Fin p → ℝ) :
    (M.baselineBridgeAdjusted arms base j d).eta α a x = M.eta α a x := by
  classical
  simp [eta_eq_affine, baselineBridgeAdjusted, ha]

/-- At the same target baseline before and after bridging, the population average effect
on the identity scale shifts by exactly `d` for a treatment inside the shifted component
compared to a treatment outside it. -/
theorem baseline_bridge_marginal_bias_identity
    (M : MultilevelModel J K p) {j : J} {a b : K} (d α : ℝ)
    (ha : ¬(armContrastGraph arms base).Reachable (base j) a)
    (hb : (armContrastGraph arms base).Reachable (base j) b)
    (F : Measure (Fin p → ℝ)) [IsProbabilityMeasure F]
    (hF : ∀ i, Integrable (fun x : Fin p → ℝ => x i) F) :
    let N := M.baselineBridgeAdjusted arms base j d
    linkMarginal id F (N.surface id α a) (N.surface id α b) -
      linkMarginal id F (M.surface id α a) (M.surface id α b) = d := by
  classical
  intro N
  have ea : N.surface id α a = M.surface id α a :=
    funext fun x => eta_baselineBridgeAdjusted_of_not_reachable M ha α x
  have eb : N.surface id α b = fun x => M.eta α b x + d := funext fun x => by
    simp only [N, surface, id_eq, eta_eq_affine, baselineBridgeAdjusted, ite_eq_left hb]
    ring
  rw [linkMarginal, linkMarginal, ea, eb,
    integral_add (M.integrable_eta hF α b) (integrable_const d)]
  simp only [surface, id_eq, integral_const, probReal_univ, one_smul]
  ring

/-- At a common target baseline, the marginal effect on a strictly increasing link scale
moves in the direction of the baseline error. The link need only be strictly increasing
on a set containing the two marginal means of the shifted treatment. -/
theorem baseline_bridge_marginal_bias_order
    (M : MultilevelModel J K p) {j : J} {a b : K} (d α : ℝ)
    (ha : ¬(armContrastGraph arms base).Reachable (base j) a)
    (hb : (armContrastGraph arms base).Reachable (base j) b)
    (F : Measure (Fin p → ℝ)) [IsProbabilityMeasure F] {g ginv : ℝ → ℝ}
    (hmono : StrictMono ginv) {S : Set ℝ} (hg : StrictMonoOn g S)
    (_hia : Integrable (M.surface ginv α a) F)
    (hib : ∀ s, Integrable (fun x => ginv (s + x ⬝ᵥ M.cellSlope b)) F)
    (hm : M.armMean ginv α F b ∈ S)
    (hn : (M.baselineBridgeAdjusted arms base j d).armMean ginv α F b ∈ S) :
    let N := M.baselineBridgeAdjusted arms base j d
    let Δ (P : MultilevelModel J K p) :=
      linkMarginal g F (P.surface ginv α a) (P.surface ginv α b)
    (Δ M < Δ N ↔ 0 < d) ∧ (Δ N < Δ M ↔ d < 0) ∧ (Δ N = Δ M ↔ d = 0) := by
  classical
  intro N Δ
  have ea : N.surface ginv α a = M.surface ginv α a := funext fun x =>
    congrArg ginv (eta_baselineBridgeAdjusted_of_not_reachable M ha α x)
  have hl (P : MultilevelModel J K p) :
      Δ P = g (P.armMean ginv α F b) - g (∫ x, P.surface ginv α a x ∂F) := rfl
  have ms : StrictMono (shiftMean F ginv (fun x => x ⬝ᵥ M.cellSlope b)) :=
    shiftMean_strictMono hmono hib
  have em : M.armMean ginv α F b =
      shiftMean F ginv (fun x => x ⬝ᵥ M.cellSlope b) (α + M.γ b) :=
    M.armMean_eq_shiftMean ginv α F b
  have en : N.armMean ginv α F b =
      shiftMean F ginv (fun x => x ⬝ᵥ M.cellSlope b) (α + (M.γ b + d)) := by
    rw [armMean_eq_shiftMean]
    simp only [N, baselineBridgeAdjusted, ite_eq_left hb, cellSlope]
  rw [hl M, hl N, ea, sub_lt_sub_iff_right, sub_lt_sub_iff_right, sub_left_inj,
    hg.lt_iff_lt hm hn, hg.lt_iff_lt hn hm, hg.eq_iff_eq hn hm,
    em, en, ms.lt_iff_lt, ms.lt_iff_lt, ms.injective.eq_iff]
  constructor
  · constructor <;> intro h <;> linarith
  · constructor <;> constructor <;> intro h <;> linarith

end MultilevelModel

end CausalInference.NetworkMetaRegression
