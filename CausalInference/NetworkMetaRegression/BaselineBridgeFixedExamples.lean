/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.BaselineBridgeFixedData
public import CausalInference.NetworkMetaRegression.BaselineBridgeFixedSensitivity
public import CausalInference.NetworkMetaRegression.IdentifiabilityFailures

/-!
# Fixed baseline bridges in a two-study network

Study zero compares treatments zero and two, and study one observes only treatment one.

## Main definitions

* `fixedExampleTruth`, `fixedExampleFit`: the data-producing and bridge-constrained models.
* `fixedExampleBridges`, `fixedExampleLaw`: the bridge family and the arm covariate law.

## Main results

* `baseline_bridge_fixed_identified_example`: the mean of the single arm is `19/2`
  and the fixed bridge identifies its effect as `6`.
* `baseline_bridge_fixed_sensitivity_example`: the baseline difference of one shifts the
  effect of the single arm and its target marginal effect by one.
* `baseline_bridge_fixed_zero_data_example`: the zero-mean disconnected data give a bridged
  effect of zero when the data-producing effect is negative one.
* `baseline_bridge_fixed_unique_example`, `baseline_bridge_fixed_log_link_example`: a unique
  bridged fit and a strict increase in the target marginal contrast on the log scale.
* `baseline_bridge_fixed_two_arm_example`, `baseline_bridge_fixed_single_arm_example`,
  `baseline_bridge_fixed_shared_example`, `baseline_bridge_fixed_calibration_example`:
  the cell parameters identified by individual or aggregate data.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory NetworkMetaAnalysis EffectMeasure MultilevelModel

/-- The two studies share a baseline under the fixed bridge. -/
def fixedExampleBridges : BaselineBridges (Fin 2) := {(0, 1)}

/-- True baselines are two and three, and effects of the active treatments are four and five. -/
def fixedExampleTruth : MultilevelModel (Fin 2) (Fin 3) 1 :=
  triangleModel 2 3 1 4 5 2 2

/-- The fit uses baseline two in both studies, with effect six for the disconnected treatment. -/
def fixedExampleFit : MultilevelModel (Fin 2) (Fin 3) 1 :=
  triangleModel 2 2 1 4 6 2 2

/-- Each arm has the two-point covariate law with equal weights. -/
noncomputable def fixedExampleLaw (_ : ArmIndex disconnectedArms) : Measure (Fin 1 → ℝ) :=
  binaryLaw (1 / 2)

private noncomputable instance (x : ArmIndex disconnectedArms) :
    IsProbabilityMeasure (fixedExampleLaw x) :=
  isProbabilityMeasure_binaryLaw_half

private theorem fixedExample_bridge_mem : ((0, 1) : Fin 2 × Fin 2) ∈ fixedExampleBridges :=
  Set.mem_singleton _

private theorem fixedExample_fit_bridged : fixedExampleFit.SatisfiesBaselineBridges
    fixedExampleBridges := by
  intro i j h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
  rfl

private theorem fixedExample_c_reaches_a :
    (armContrastGraph disconnectedArms disconnectedBase).Reachable 2 0 :=
  (comparisonGraph_adj_of_ne
    (tail := fun e : ArmContrast disconnectedArms disconnectedBase => disconnectedBase e.1.1.1)
    (head := fun e => e.1.1.2) ⟨⟨(0, 0), by decide⟩, by decide⟩
    (by decide)).reachable

private theorem fixedExample_cover (k : Fin 3) :
    (armContrastGraph disconnectedArms disconnectedBase).Reachable 2 k ∨
      (armContrastGraph disconnectedArms disconnectedBase).Reachable 1 k := by
  fin_cases k
  · exact Or.inl fixedExample_c_reaches_a
  · exact Or.inr (SimpleGraph.Reachable.refl _)
  · exact Or.inl (SimpleGraph.Reachable.refl _)

private theorem fixedExample_connected :
    (fixedExampleBridges.bridgedGraph disconnectedArms disconnectedBase).Connected :=
  BaselineBridges.connected_of_pair disconnectedBase_mem fixedExample_bridge_mem fixedExample_cover

private theorem fixedExample_gap : fixedExampleTruth.μ 1 - fixedExampleTruth.μ 0 = 1 := by
  norm_num [fixedExampleTruth, triangleModel]

private theorem fixedExample_c_reaches_base₀ :
    (armContrastGraph disconnectedArms disconnectedBase).Reachable 2 (disconnectedBase 0) :=
  SimpleGraph.Reachable.refl _

private theorem fixedExample_c_not_reaches_base₁ :
    ¬(armContrastGraph disconnectedArms disconnectedBase).Reachable 2 (disconnectedBase 1) :=
  fun h => not_reachable_disconnected h.symm

private theorem fixedExample_adjusted :
    fixedExampleTruth.baselineBridgeAdjusted disconnectedArms disconnectedBase 1 1 =
      fixedExampleFit := by
  obtain ⟨-, -, -, gr, gj, mr, mj, -, -⟩ :=
    baseline_bridge_adjustment (M := fixedExampleTruth) (arms := disconnectedArms)
      (triangleModel_anchored 2 3 1 4 5 2 2) fixedExample_c_reaches_base₀
      fixedExample_c_not_reaches_base₁ fixedExample_gap
  refine MultilevelModel.ext (funext fun j => ?_) rfl (funext fun k => ?_) rfl
  · fin_cases j
    · exact mr 0 fixedExample_c_reaches_base₀
    · change (_ : MultilevelModel (Fin 2) (Fin 3) 1).μ 1 = fixedExampleFit.μ 1
      rw [mj 1 (SimpleGraph.Reachable.refl _)]
      norm_num [fixedExampleTruth, fixedExampleFit, triangleModel]
  · fin_cases k
    · exact gr 0 fixedExample_c_reaches_a
    · change (_ : MultilevelModel (Fin 2) (Fin 3) 1).γ 1 = fixedExampleFit.γ 1
      rw [gj 1 (SimpleGraph.Reachable.refl _)]
      norm_num [fixedExampleTruth, fixedExampleFit, triangleModel]
    · exact gr 2 (SimpleGraph.Reachable.refl _)

private theorem fixedExample_fit_surface (g : ℝ → ℝ) (x : ArmIndex disconnectedArms) :
    fixedExampleFit.surface g (fixedExampleFit.μ x.1.1) x.1.2 =
      fixedExampleTruth.surface g (fixedExampleTruth.μ x.1.1) x.1.2 := by
  have h := (baseline_bridge_adjustment (M := fixedExampleTruth) (arms := disconnectedArms)
    (triangleModel_anchored 2 3 1 4 5 2 2) fixedExample_c_reaches_base₀
    fixedExample_c_not_reaches_base₁ fixedExample_gap).2.2.1
  rw [fixedExample_adjusted] at h
  exact h g x

/-- With the identity link and fixed slopes, fitting the observed data at the shared baseline
identifies the effect of treatment `1` as six. Its observed aggregate mean is nineteen halves. -/
theorem baseline_bridge_fixed_identified_example :
    fixedExampleTruth.armMean id (fixedExampleTruth.μ 1) (binaryLaw (1 / 2)) 1 = 19 / 2 ∧
    ∀ N : MultilevelModel (Fin 2) (Fin 3) 1,
      N.IsAnchoredAt 2 → N.SatisfiesBaselineBridges fixedExampleBridges →
      (∀ k, N.cellSlope k = fixedExampleTruth.cellSlope k) →
      (∀ x : ArmIndex disconnectedArms,
        N.armMean id (N.μ x.1.1) (fixedExampleLaw x) x.1.2 =
          fixedExampleTruth.armMean id (fixedExampleTruth.μ x.1.1) (fixedExampleLaw x) x.1.2) →
      N.γ 1 = 6 := by
  constructor
  · have hI : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    unfold fixedExampleTruth
    rw [armMean_triangleModel_b hI]
    norm_num [triangleModel]
  · intro N hn hb hsl hdata
    have same (x : ArmIndex disconnectedArms) :
        N.armMean id (N.μ x.1.1) (fixedExampleLaw x) x.1.2 =
          fixedExampleFit.armMean id (fixedExampleFit.μ x.1.1) (fixedExampleLaw x) x.1.2 := by
      rw [armMean, armMean, fixedExample_fit_surface]
      exact hdata x
    obtain ⟨-, hγ⟩ := network_identifiable_of_baseline_bridges (F := fixedExampleLaw)
      disconnectedBase_mem 2
      fixedExample_connected strictMono_id hn.1 (by rfl) hb fixedExample_fit_bridged hsl
      (fun _ _ => integrable_binaryLaw _ _) same
    have e := congrFun hγ (1 : Fin 3)
    exact e

/-- The data are compatible with a baseline difference of seventeen when there is no bridge. -/
theorem baseline_bridge_fixed_unbridged_example :
    ∃ P : MultilevelModel (Fin 2) (Fin 3) 1, P.IsAnchoredAt 2 ∧
      P.β₁ = fixedExampleTruth.β₁ ∧ P.β₂ = fixedExampleTruth.β₂ ∧ P.μ 1 - P.μ 0 = 17 ∧
      ∀ (g : ℝ → ℝ) (x : ArmIndex disconnectedArms),
        P.surface g (P.μ x.1.1) x.1.2 =
          fixedExampleTruth.surface g (fixedExampleTruth.μ x.1.1) x.1.2 :=
  exists_baseline_difference_of_disconnected (i := 0) (j := 1) disconnectedBase_mem
    (fun h => not_reachable_disconnected h.symm) fixedExampleTruth
    (triangleModel_anchored 2 3 1 4 5 2 2) 17

/-- The merged arm set is `{0, 1, 2}`. Its arm of treatment one uses the same conditional mean
as that treatment's single-arm study at the bridged baseline. -/
theorem baseline_bridge_fixed_merged_example :
    fixedExampleBridges.mergedArms disconnectedArms (fixedExampleBridges.studyClass 0) =
        ({0, 1, 2} : Finset (Fin 3)) ∧
    (fixedExampleFit.mergedBaselineModel fixedExampleBridges).surface id
      ((fixedExampleFit.mergedBaselineModel fixedExampleBridges).μ
        (fixedExampleBridges.studyClass 0)) 1 =
      fixedExampleFit.surface id (fixedExampleFit.μ 1) 1 := by
  constructor
  · rw [fixedExampleBridges, BaselineBridges.mergedArms_pair]
    decide
  · have h : fixedExampleBridges.studyClass 0 = fixedExampleBridges.studyClass 1 :=
      Quotient.sound (Relation.EqvGen.rel _ _ fixedExample_bridge_mem)
    rw [h]
    exact mergedBaselineModel_surface_eq fixedExample_fit_bridged id
      (⟨(1, 1), by decide⟩ : ArmIndex disconnectedArms)

/-- For the true gap of one, the fit changes the effect of treatment one by one and its
target marginal effect against treatment zero by one, with the identity link. -/
theorem baseline_bridge_fixed_sensitivity_example :
    fixedExampleTruth.μ 1 - fixedExampleTruth.μ 0 = 1 ∧
    fixedExampleFit.γ 1 - fixedExampleTruth.γ 1 = 1 ∧
    linkMarginal id (binaryLaw (1 / 2)) (fixedExampleFit.surface id 2 0)
        (fixedExampleFit.surface id 2 1) -
      linkMarginal id (binaryLaw (1 / 2)) (fixedExampleTruth.surface id 2 0)
        (fixedExampleTruth.surface id 2 1) = 1 := by
  have hn : ¬(armContrastGraph disconnectedArms disconnectedBase).Reachable 1 0 :=
    fun h => not_reachable_disconnected (h.trans fixedExample_c_reaches_a.symm)
  have h : IsProbabilityMeasure (binaryLaw (1 / 2)) := isProbabilityMeasure_binaryLaw_half
  have hm := baseline_bridge_marginal_bias_identity (j := 1) (b := 1) fixedExampleTruth 1 2 hn
    (SimpleGraph.Reachable.refl _) (binaryLaw (1 / 2)) (fun _ => integrable_binaryLaw _ _)
  rw [fixedExample_adjusted] at hm
  exact ⟨fixedExample_gap, by norm_num [fixedExampleFit, fixedExampleTruth, triangleModel], hm⟩

/-- The numerical disconnected network has exactly one bridged fit with the given slopes. -/
theorem baseline_bridge_fixed_unique_example :
    ∃! N : MultilevelModel (Fin 2) (Fin 3) 1, N.IsAnchoredAt 2 ∧
      N.SatisfiesBaselineBridges fixedExampleBridges ∧
      (∀ k, N.cellSlope k = fixedExampleTruth.cellSlope k) ∧
      ∀ x : ArmIndex disconnectedArms,
        N.armMean id (N.μ x.1.1) (fixedExampleLaw x) x.1.2 =
          fixedExampleTruth.armMean id (fixedExampleTruth.μ x.1.1) (fixedExampleLaw x) x.1.2 :=
  existsUnique_baseline_bridge_fit (M := fixedExampleTruth) (F := fixedExampleLaw)
    (i := 0) (j := 1) disconnectedBase_mem (triangleModel_anchored 2 3 1 4 5 2 2)
    fixedExample_c_reaches_base₀ fixedExample_c_not_reaches_base₁ fixedExample_cover
    strictMono_id (fun _ _ => integrable_binaryLaw _ _)

/-- With a log link, a population concentrated at zero, and common target baseline two,
the marginal log effect increases from one to two. -/
theorem baseline_bridge_fixed_log_link_example :
    let F := Measure.dirac (0 : Fin 1 → ℝ)
    let before := linkMarginal Real.log F (fixedExampleTruth.surface Real.exp 2 0)
      (fixedExampleTruth.surface Real.exp 2 1)
    let after := linkMarginal Real.log F (fixedExampleFit.surface Real.exp 2 0)
      (fixedExampleFit.surface Real.exp 2 1)
    before < after ∧ before = 1 ∧ after = 2 := by
  intro F before after
  have : IsProbabilityMeasure F := by dsimp [F]; infer_instance
  have hn : ¬(armContrastGraph disconnectedArms disconnectedBase).Reachable 1 0 :=
    fun h => not_reachable_disconnected (h.trans fixedExample_c_reaches_a.symm)
  have pos (M : MultilevelModel (Fin 2) (Fin 3) 1) :
      M.armMean Real.exp 2 F 1 ∈ Set.Ioi (0 : ℝ) := by
    simp [F, armMean, surface, Real.exp_pos]
  have hp : armMean Real.exp
      (fixedExampleTruth.baselineBridgeAdjusted disconnectedArms disconnectedBase 1 1)
      2 F 1 ∈ Set.Ioi (0 : ℝ) := pos _
  have h := (baseline_bridge_marginal_bias_order (j := 1) (b := 1) fixedExampleTruth 1 2 hn
    (SimpleGraph.Reachable.refl _) F Real.exp_strictMono Real.strictMonoOn_log
    (integrable_dirac (by simp)) (fun _ => integrable_dirac (by simp)) (pos _) hp).1.2 one_pos
  rw [fixedExample_adjusted] at h
  refine ⟨h, ?_, ?_⟩ <;>
    norm_num [before, after, F, linkMarginal, surface, eta_eq_affine, fixedExampleTruth,
      fixedExampleFit, triangleModel]

/-- Comparing the two surfaces at their separate study baselines instead of a common
target baseline can leave the target contrast unchanged despite a gap of one. -/
theorem baseline_bridge_fixed_separate_baselines_example :
    fixedExampleTruth.μ 1 - fixedExampleTruth.μ 0 = 1 ∧
    linkMarginal id (binaryLaw (1 / 2)) (fixedExampleFit.surface id (fixedExampleFit.μ 0) 0)
        (fixedExampleFit.surface id (fixedExampleFit.μ 1) 1) =
      linkMarginal id (binaryLaw (1 / 2))
        (fixedExampleTruth.surface id (fixedExampleTruth.μ 0) 0)
        (fixedExampleTruth.surface id (fixedExampleTruth.μ 1) 1) := by
  refine ⟨fixedExample_gap, ?_⟩
  rw [fixedExample_fit_surface id (⟨(0, 0), by decide⟩ : ArmIndex disconnectedArms),
    fixedExample_fit_surface id (⟨(1, 1), by decide⟩ : ArmIndex disconnectedArms)]

/-- Two full rank arms with no reference arm determine their slopes of three and interaction
contrast of zero. Two anchored models for those arms have different prognostic coefficients. -/
theorem baseline_bridge_fixed_two_arm_example :
    let P := triangleModel 2 3 2 4 5 1 1
    P.IsAnchoredAt 2 ∧ fixedExampleTruth.IsAnchoredAt 2 ∧
    (∀ g : ℝ → ℝ, P.surface g (P.μ 1) 0 =
      fixedExampleTruth.surface g (fixedExampleTruth.μ 1) 0 ∧
      P.surface g (P.μ 1) 1 = fixedExampleTruth.surface g (fixedExampleTruth.μ 1) 1) ∧
    P.cellSlope 0 0 = 3 ∧ P.cellSlope 1 0 = 3 ∧
    (P.β₂ 1 - P.β₂ 0) 0 = 0 ∧ P.γ 1 - P.γ 0 = 1 ∧ P.β₁ 0 ≠ fixedExampleTruth.β₁ 0 := by
  intro P
  have hs (g : ℝ → ℝ) : P.surface g (P.μ 1) 0 =
      fixedExampleTruth.surface g (fixedExampleTruth.μ 1) 0 ∧
      P.surface g (P.μ 1) 1 = fixedExampleTruth.surface g (fixedExampleTruth.μ 1) 1 := by
    constructor <;> funext x <;>
      norm_num [surface, eta_eq_affine, P, fixedExampleTruth, triangleModel, add_comm]
  obtain ⟨ha, hb, hβ, hγ⟩ := baseline_bridge_two_arm_slopes (j := 1) strictMono_id
    affineRank_binaryLaw_half affineRank_binaryLaw_half
    (ae_of_all _ (congrFun (hs id).1)) (ae_of_all _ (congrFun (hs id).2))
  refine ⟨triangleModel_anchored _ _ _ _ _ _ _, triangleModel_anchored _ _ _ _ _ _ _,
    hs, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha]; norm_num [fixedExampleTruth, cellSlope, triangleModel]
  · rw [hb]; norm_num [fixedExampleTruth, cellSlope, triangleModel]
  · rw [hβ]; norm_num [fixedExampleTruth, triangleModel]
  · rw [hγ]; norm_num [fixedExampleTruth, triangleModel]
  · norm_num [P, fixedExampleTruth, triangleModel]

/-- The individual data for treatment one identify cell intercept eight and slope three,
but are compatible with another decomposition with a different modifier. -/
theorem baseline_bridge_fixed_single_arm_example :
    (∀ P : MultilevelModel (Fin 2) (Fin 3) 1,
      P.surface id (P.μ 1) 1 =ᵐ[binaryLaw (1 / 2)]
        fixedExampleFit.surface id (fixedExampleFit.μ 1) 1 →
      P.cellIntercept 1 1 = 8 ∧ P.cellSlope 1 0 = 3) ∧
    ∃ P : MultilevelModel (Fin 2) (Fin 3) 1, P.IsAnchoredAt 2 ∧
      P.μ = fixedExampleFit.μ ∧ P.β₂ 1 ≠ fixedExampleFit.β₂ 1 ∧
      ∀ g : ℝ → ℝ, P.surface g (P.μ 1) 1 = fixedExampleFit.surface g (fixedExampleFit.μ 1) 1 := by
  obtain ⟨h, ⟨P, hP, hμ, -, hβ, hs⟩⟩ :=
    baseline_bridge_single_arm_slope (j := 1) (k := 1) fixedExampleFit strictMono_id
      affineRank_binaryLaw_half (triangleModel_anchored 2 2 1 4 6 2 2) (by decide) one_pos
  refine ⟨fun Q hQ => ?_, ⟨P, hP, hμ, hβ, hs⟩⟩
  obtain ⟨hc, hb⟩ := h Q hQ
  rw [hc, hb]
  norm_num [fixedExampleFit, cellIntercept, cellSlope, triangleModel]

/-- With shared effect modifiers and the bridge, the two individual data arms identify the
effect six and the common bridged baseline two. -/
theorem baseline_bridge_fixed_shared_example
    (P : MultilevelModel (Fin 2) (Fin 3) 1) (hP : P.IsAnchoredAt 2)
    (hB : P.SatisfiesBaselineBridges fixedExampleBridges) (hS : P.SharedEffectModifiers {k | k ≠ 2})
    (hr : P.surface id (P.μ 0) 2 =ᵐ[binaryLaw (1 / 2)]
      fixedExampleFit.surface id (fixedExampleFit.μ 0) 2)
    (hb : P.surface id (P.μ 1) 1 =ᵐ[binaryLaw (1 / 2)]
      fixedExampleFit.surface id (fixedExampleFit.μ 1) 1) :
    P.μ 1 = 2 ∧ P.γ 1 = 6 := by
  let xr : ArmIndex disconnectedArms := ⟨(0, 2), by decide⟩
  let xk : ArmIndex disconnectedArms := ⟨(1, 1), by decide⟩
  obtain ⟨hμ, hγ, -, -⟩ := baseline_bridge_single_arm_of_shared (F := fixedExampleLaw) xr xk
    fixedExample_bridge_mem (by decide) strictMono_id hP (triangleModel_anchored 2 2 1 4 6 2 2)
    hB fixedExample_fit_bridged hS (triangleModel_shared_active 2 2 1 4 6 2)
    affineRank_binaryLaw_half affineRank_binaryLaw_half hr hb
  exact ⟨hμ, hγ⟩

example : fixedExampleFit.μ 1 = 2 ∧ fixedExampleFit.γ 1 = 6 :=
  baseline_bridge_fixed_shared_example fixedExampleFit (triangleModel_anchored 2 2 1 4 6 2 2)
    fixedExample_fit_bridged (triangleModel_shared_active 2 2 1 4 6 2)
    (Filter.EventuallyEq.rfl) (Filter.EventuallyEq.rfl)

example : fixedExampleFit.γ 1 = 6 :=
  baseline_bridge_fixed_identified_example.2 fixedExampleFit (triangleModel_anchored 2 2 1 4 6 2 2)
    fixedExample_fit_bridged (fun _ => rfl) (fun x => by
      simp only [armMean, fixedExample_fit_surface id x])

/-- The aggregate calibration gives shift eight and hence effect six after subtracting two. -/
theorem baseline_bridge_fixed_calibration_example :
    calibratedShift (binaryLaw (1 / 2)) id (fixedExampleFit.cellSlope 1)
      (fixedExampleFit.armMean id (fixedExampleFit.μ 1) (binaryLaw (1 / 2)) 1) = 8 := by
  have : IsProbabilityMeasure (binaryLaw (1 / 2)) := isProbabilityMeasure_binaryLaw_half
  have h := baseline_bridge_aggregate_effect_eq_calibrated
    (M := fixedExampleFit) (F := binaryLaw (1 / 2)) (k := 1)
    strictMono_id fixedExample_fit_bridged fixedExample_bridge_mem
    (fun _ => integrable_binaryLaw _ _)
  change 6 = _ - 2 at h
  linarith

/-- The bridge alone does not identify an unrestricted single aggregate arm slope:
two slopes, three and one, produce the same mean by changing the arm effect. -/
theorem baseline_bridge_fixed_aggregate_slope_counterexample :
    let P := triangleModel 2 2 1 4 7 2 0
    P.IsAnchoredAt 2 ∧ P.SatisfiesBaselineBridges fixedExampleBridges ∧
    P.armMean id (P.μ 1) (binaryLaw (1 / 2)) 1 =
      fixedExampleFit.armMean id (fixedExampleFit.μ 1) (binaryLaw (1 / 2)) 1 ∧
    P.cellSlope 1 0 = 1 ∧ fixedExampleFit.cellSlope 1 0 = 3 := by
  intro P
  refine ⟨triangleModel_anchored _ _ _ _ _ _ _, ?_, ?_, ?_, ?_⟩
  · intro i j h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
    rfl
  · have hI : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    dsimp only [P, fixedExampleFit]
    rw [armMean_triangleModel_b hI, armMean_triangleModel_b hI]
    norm_num [triangleModel]
  · norm_num [P, cellSlope, triangleModel]
  · norm_num [fixedExampleFit, cellSlope, triangleModel]

/-- For the disconnected data with mean zero in all arms, forcing the gap of one to zero
identifies effect zero for treatment one instead of the data-producing effect negative one. -/
theorem baseline_bridge_fixed_zero_data_example :
    let M := triangleModel 0 1 0 0 (-1) 0 0
    M.μ 1 - M.μ 0 = 1 ∧ M.γ 1 = -1 ∧
    ∀ N : MultilevelModel (Fin 2) (Fin 3) 1,
      N.IsAnchoredAt 2 → N.SatisfiesBaselineBridges fixedExampleBridges →
      (∀ k, N.cellSlope k = M.cellSlope k) →
      (∀ x : ArmIndex disconnectedArms,
        N.armMean id (N.μ x.1.1) (fixedExampleLaw x) x.1.2 =
          M.armMean id (M.μ x.1.1) (fixedExampleLaw x) x.1.2) →
      N.γ 1 = 0 := by
  intro M
  let P := triangleModel 0 0 0 0 0 0 0
  obtain ⟨-, hp, -, -, -, hs, -, -⟩ := disconnected_failure
  refine ⟨by norm_num [M, triangleModel], rfl, fun N hn hb hsl hdata => ?_⟩
  have hpb : P.SatisfiesBaselineBridges fixedExampleBridges := by
    intro i j h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
    rfl
  have hpdata (x : ArmIndex disconnectedArms) :
      M.armMean id (M.μ x.1.1) (fixedExampleLaw x) x.1.2 =
        P.armMean id (P.μ x.1.1) (fixedExampleLaw x) x.1.2 := by
    unfold armMean
    exact integral_congr_ae (ae_of_all _ (congrFun (hs id x)))
  have hslope : ∀ k, N.cellSlope k = P.cellSlope k := hsl
  obtain ⟨-, hγ⟩ := network_identifiable_of_baseline_bridges (F := fixedExampleLaw)
    disconnectedBase_mem 2 fixedExample_connected strictMono_id hn.1 hp.1 hb hpb hslope
    (fun _ _ => integrable_binaryLaw _ _) (fun x => (hdata x).trans (hpdata x))
  have e := congrFun hγ (1 : Fin 3)
  exact e

end CausalInference.NetworkMetaRegression
