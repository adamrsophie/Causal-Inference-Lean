/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.IndirectComparison.ComparisonGraphBias

/-!
# Numerical examples of bias in indirect and mixed comparisons

The fictional examples of Jansen, Schmid and Salanti (2012), with treatments `a = 0`, `b = 1`,
`c = 2` on the log odds ratio scale.

## Main results

* `comparisonGraph_severity_balanced`: severity modifies the effects (log odds ratios `0.5`,
  `0.6` of `b` and `0.5`, `0.8` of `c` against `a`, for nonsevere and severe), but it is balanced
  across comparisons: the indirect estimate is the target `0.10`.
* `comparisonGraph_severity_confounded`: one study comparing `a` with `b` and three comparing `a`
  with `c` in nonsevere patients, three and one in severe patients: the indirect estimate is `0`, a
  bias of `-0.10`, as the linear bias formula gives; stratifying by severity recovers `0.10`.
* `comparisonGraph_mixed`: nonsevere studies comparing `a` with `b` and `a` with `c`, severe studies
  comparing `b` with `c`: indirect `0`, direct `0.2`, inconsistency `-0.2`; the indirect estimate of
  `c` against `a` through `b` is `0.7` against the direct `0.5`; any combination lies in `[0, 0.2]`.
* `comparisonGraph_history`: twelve studies comparing `a` with `b` and twelve comparing `a` with
  `c`, classified by marker status, severity and treatment history. The marker, the only modifier,
  is balanced, so the unadjusted indirect estimate is the target `0.10`
  (`indirectContrast_eq_target_of_map_fst_eq`); stratifying by severity, by the marker, or by the
  marker and history gives `0.10`; stratifying by history alone, a collider, gives `0.165` among
  treated studies and `0.12375` overall.
* `comparisonGraph_collider_trial`: a single trial in which treatment and marker are independent
  but dependent among patients with an adverse event (ratio `0.625`) and without one (`2.5`).

## References

* J. P. Jansen, C. H. Schmid and G. Salanti, Directed acyclic graphs can help understand bias in
  indirect and mixed treatment comparisons, *Journal of Clinical Epidemiology* 65 (2012) 798 to
  807, Tables 1 to 5.
-/

@[expose] public section

namespace CausalInference

namespace ComparisonGraph

/-- The law on `Bool` with mass `r` at `true`. -/
noncomputable def boolLaw (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : FiniteDist Bool where
  mass x := if x then r else 1 - r
  nonneg x := by cases x <;> simp [h0, h1]
  sum_eq_one := by simp

/-! ### Severity as an effect modifier -/

/-- Conditional log odds of response: `a = 0` is the reference; at severity `x` (`true` for
severe) `b = 1` has log odds ratio `0.5` or `0.6` against `a` and `c = 2` has `0.5` or `0.8`. -/
noncomputable def severityModel (t : Fin 3) (x : Bool) : ℝ :=
  ![0, if x then 0.6 else 0.5, if x then 0.8 else 0.5] t

/-- **Balanced severity**: half of each set of studies in severe patients; the indirect estimate
and the target in the half severe population are both `0.10`. -/
theorem comparisonGraph_severity_balanced :
    indirectContrast severityModel (boolLaw (1 / 2) (by norm_num) (by norm_num))
        (boolLaw (1 / 2) (by norm_num) (by norm_num)) 0 1 2 = 0.1 ∧
      pooledContrast severityModel (boolLaw (1 / 2) (by norm_num) (by norm_num)) 1 2 = 0.1 := by
  constructor <;>
    norm_num [indirectContrast, pooledContrast_eq_sum, boolLaw, severityModel]

/-- **Imbalanced severity biases**: with severe fractions `3/4` among the studies comparing `a` with
`b` and `1/4` among those comparing `a` with `c`, the indirect estimate is `0`; the linear bias
formula with interactions `0.1` and `0.3` gives the bias `-0.1`; stratification by severity with the
target weights recovers `0.1`. -/
theorem comparisonGraph_severity_confounded :
    indirectContrast severityModel (boolLaw (3 / 4) (by norm_num) (by norm_num))
        (boolLaw (1 / 4) (by norm_num) (by norm_num)) 0 1 2 = 0 ∧
      indirectContrast severityModel (boolLaw (3 / 4) (by norm_num) (by norm_num))
          (boolLaw (1 / 4) (by norm_num) (by norm_num)) 0 1 2 -
        pooledContrast severityModel (boolLaw (1 / 2) (by norm_num) (by norm_num)) 1 2 =
        (0.3 - 0) * (1 / 4 - 1 / 2) - (0.1 - 0) * (3 / 4 - 1 / 2) ∧
      stratifiedContrast severityModel (boolLaw (3 / 4) (by norm_num) (by norm_num))
          (boolLaw (1 / 4) (by norm_num) (by norm_num)) id
          (stratumMass (boolLaw (1 / 2) (by norm_num) (by norm_num)) id) 0 1 2 = 0.1 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [indirectContrast, pooledContrast_eq_sum, boolLaw, severityModel]
  · have e : severityModel = fun t x => ![0, 0.5, 0.5] t + ![0, 0.1, 0.3] t *
        (if x then 1 else 0) + 0 := by
      funext t x
      fin_cases t <;> cases x <;> norm_num [severityModel]
    rw [e, indirectContrast_sub_target_linear]
    norm_num [FiniteDist.expect, boolLaw]
  · rw [stratifiedContrast_eq_target (τb := fun x => if x then 0.6 else 0.5)
      (τc := fun x => if x then 0.8 else 0.5)]
    · norm_num [pooledContrast_eq_sum, boolLaw, severityModel]
    · intro x; simp [severityModel]
    · intro x; simp [severityModel]
    · intro s₀ _
      cases s₀ <;> norm_num [stratumMass, boolLaw]

/-- **Inconsistency in a loop**: the studies comparing `a` with `b` and `a` with `c` enroll
nonsevere patients, those comparing `b` with `c` severe ones. The indirect estimate is `0`, the
direct one `0.2`, and the inconsistency `-0.2`; through `b`, the indirect estimate of `c` against
`a` is `0.7` while the direct one is `0.5`; any combination of direct and indirect lies in
`[0, 0.2]`. -/
theorem comparisonGraph_mixed :
    indirectContrast severityModel (boolLaw 0 le_rfl zero_le_one)
        (boolLaw 0 le_rfl zero_le_one) 0 1 2 = 0 ∧
      pooledContrast severityModel (boolLaw 1 zero_le_one le_rfl) 1 2 = 0.2 ∧
      inconsistency severityModel (boolLaw 0 le_rfl zero_le_one) (boolLaw 0 le_rfl zero_le_one)
        (boolLaw 1 zero_le_one le_rfl) 0 1 2 = -0.2 ∧
      indirectContrast severityModel (boolLaw 0 le_rfl zero_le_one)
        (boolLaw 1 zero_le_one le_rfl) 1 0 2 = 0.7 ∧
      pooledContrast severityModel (boolLaw 0 le_rfl zero_le_one) 0 2 = 0.5 ∧
      ∀ l, 0 ≤ l → l ≤ 1 → mixedContrast l severityModel (boolLaw 0 le_rfl zero_le_one)
        (boolLaw 0 le_rfl zero_le_one) (boolLaw 1 zero_le_one le_rfl) 0 1 2 ∈
          Set.Icc (0 : ℝ) 0.2 := by
  have h1 : indirectContrast severityModel (boolLaw 0 le_rfl zero_le_one)
      (boolLaw 0 le_rfl zero_le_one) 0 1 2 = 0 := by
    norm_num [indirectContrast, pooledContrast_eq_sum, boolLaw, severityModel]
  have h2 : pooledContrast severityModel (boolLaw 1 zero_le_one le_rfl) 1 2 = 0.2 := by
    norm_num [pooledContrast_eq_sum, boolLaw, severityModel]
  refine ⟨h1, h2, ?_, ?_, ?_, fun l h0 hl => ?_⟩
  · rw [inconsistency, h1, h2]; norm_num
  · norm_num [indirectContrast, pooledContrast_eq_sum, boolLaw, severityModel]
  · norm_num [pooledContrast_eq_sum, boolLaw, severityModel]
  · have := mixedContrast_mem_Icc h0 hl severityModel (boolLaw 0 le_rfl zero_le_one)
      (boolLaw 0 le_rfl zero_le_one) (boolLaw 1 zero_le_one le_rfl) 0 1 2
    rwa [h1, h2, min_eq_right (by norm_num), max_eq_left (by norm_num)] at this

/-! ### Treatment history as a collider -/

/-- Number of studies comparing `a` with `b`, by marker status, severity and treatment history
(twelve in all). -/
def historyCountAB : Bool → Bool → Bool → ℝ
  | false, false, false => 2
  | true, false, true => 2
  | false, true, true => 4
  | true, true, true => 4
  | _, _, _ => 0

/-- Number of studies comparing `a` with `c`, by marker status, severity and treatment history
(twelve in all). -/
def historyCountAC : Bool → Bool → Bool → ℝ
  | false, false, false => 4
  | true, false, true => 4
  | false, true, true => 2
  | true, true, true => 2
  | _, _, _ => 0

theorem historyCountAB_nonneg (m s h : Bool) : 0 ≤ historyCountAB m s h := by
  cases m <;> cases s <;> cases h <;> norm_num [historyCountAB]

theorem historyCountAC_nonneg (m s h : Bool) : 0 ≤ historyCountAC m s h := by
  cases m <;> cases s <;> cases h <;> norm_num [historyCountAC]

/-- The covariate law of the studies comparing `a` with `b`, on (marker, (severity, history)). -/
noncomputable def historyLawAB : FiniteDist (Bool × Bool × Bool) where
  mass x := historyCountAB x.1 x.2.1 x.2.2 / 12
  nonneg x := div_nonneg (historyCountAB_nonneg _ _ _) (by norm_num)
  sum_eq_one := by simp [Fintype.sum_prod_type, historyCountAB]; norm_num

/-- The covariate law of the studies comparing `a` with `c`. -/
noncomputable def historyLawAC : FiniteDist (Bool × Bool × Bool) where
  mass x := historyCountAC x.1 x.2.1 x.2.2 / 12
  nonneg x := div_nonneg (historyCountAC_nonneg _ _ _) (by norm_num)
  sum_eq_one := by simp [Fintype.sum_prod_type, historyCountAC]; norm_num

/-- The target: the covariate law of all twenty four studies. -/
noncomputable def historyLawAll : FiniteDist (Bool × Bool × Bool) where
  mass x := (historyCountAB x.1 x.2.1 x.2.2 + historyCountAC x.1 x.2.1 x.2.2) / 24
  nonneg x := div_nonneg (add_nonneg (historyCountAB_nonneg _ _ _)
    (historyCountAC_nonneg _ _ _)) (by norm_num)
  sum_eq_one := by simp [Fintype.sum_prod_type, historyCountAB, historyCountAC]; norm_num

/-- Only the marker modifies the effects: log odds ratios `0.5`, `0.6` of `b` and `0.5`, `0.8`
of `c` against `a`, for marker absent and present. -/
noncomputable def markerModel (t : Fin 3) (x : Bool × Bool × Bool) : ℝ := severityModel t x.1

theorem markerModel_b (x : Bool) (w : Bool × Bool) :
    markerModel 1 (x, w) - markerModel 0 (x, w) = if x then 0.6 else 0.5 := by
  simp [markerModel, severityModel]

theorem markerModel_c (x : Bool) (w : Bool × Bool) :
    markerModel 2 (x, w) - markerModel 0 (x, w) = if x then 0.8 else 0.5 := by
  simp [markerModel, severityModel]

/-- **Adjusting for a collider biases.** The marker is balanced, so the unadjusted indirect
estimate is the target `0.10`; stratifying by severity, by the marker, or by the marker with
history keeps `0.10`; within the treated studies the indirect estimate is `0.165`, and
stratifying by history alone gives `0.12375`. -/
theorem comparisonGraph_history :
    pooledContrast markerModel historyLawAll 1 2 = 0.1 ∧
      indirectContrast markerModel historyLawAB historyLawAC 0 1 2 = 0.1 ∧
      stratifiedContrast markerModel historyLawAB historyLawAC (fun x => x.2.1)
        (stratumMass historyLawAll fun x => x.2.1) 0 1 2 = 0.1 ∧
      stratifiedContrast markerModel historyLawAB historyLawAC Prod.fst
        (stratumMass historyLawAll Prod.fst) 0 1 2 = 0.1 ∧
      stratifiedContrast markerModel historyLawAB historyLawAC (fun x => (x.1, x.2.2))
        (stratumMass historyLawAll fun x => (x.1, x.2.2)) 0 1 2 = 0.1 ∧
      stratumContrast markerModel historyLawAC (fun x => x.2.2) true 0 2 -
          stratumContrast markerModel historyLawAB (fun x => x.2.2) true 0 1 = 0.165 ∧
      stratifiedContrast markerModel historyLawAB historyLawAC (fun x => x.2.2)
        (stratumMass historyLawAll fun x => x.2.2) 0 1 2 = 0.12375 := by
  have hT : pooledContrast markerModel historyLawAll 1 2 = 0.1 := by
    simp [pooledContrast_eq_sum, Fintype.sum_prod_type, historyLawAll, historyCountAB,
      historyCountAC, markerModel, severityModel]
    norm_num
  have hm : ∀ q : FiniteDist (Bool × Bool × Bool), ∀ b, q.map Prod.fst b =
      ∑ w : Bool × Bool, q (b, w) := fun q b => by
    rw [FiniteDist.map_apply, Finset.sum_filter, Fintype.sum_prod_type]
    cases b <;> simp
  have hb : ∀ b, historyLawAB.map Prod.fst b = historyLawAll.map Prod.fst b := by
    intro b; rw [hm, hm]
    cases b <;> simp [Fintype.sum_prod_type, historyLawAB, historyLawAll, historyCountAB,
      historyCountAC] <;> norm_num
  have hc : ∀ b, historyLawAC.map Prod.fst b = historyLawAll.map Prod.fst b := by
    intro b; rw [hm, hm]
    cases b <;> simp [Fintype.sum_prod_type, historyLawAC, historyLawAll, historyCountAB,
      historyCountAC] <;> norm_num
  refine ⟨hT, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [indirectContrast_eq_target_of_map_fst_eq markerModel 0 1 2 markerModel_b markerModel_c
      (FiniteDist.ext hb) (FiniteDist.ext hc), hT]
  · simp [stratifiedContrast, stratumContrast, stratumMass, Fintype.sum_prod_type,
      historyLawAB, historyLawAC, historyLawAll, historyCountAB, historyCountAC, markerModel,
      severityModel]
    norm_num
  · rw [stratifiedContrast_eq_target markerModel historyLawAB historyLawAC historyLawAll
      Prod.fst 0 1 2 (τb := fun x => if x then 0.6 else 0.5)
      (τc := fun x => if x then 0.8 else 0.5) (fun x => markerModel_b x.1 x.2)
      (fun x => markerModel_c x.1 x.2), hT]
    intro s₀ _
    cases s₀ <;> norm_num [stratumMass, Fintype.sum_prod_type, historyLawAB, historyLawAC,
      historyCountAB, historyCountAC]
  · rw [stratifiedContrast_eq_target markerModel historyLawAB historyLawAC historyLawAll
      (fun x => (x.1, x.2.2)) 0 1 2 (τb := fun x => if x.1 then 0.6 else 0.5)
      (τc := fun x => if x.1 then 0.8 else 0.5) (fun x => markerModel_b x.1 x.2)
      (fun x => markerModel_c x.1 x.2), hT]
    rintro ⟨m, h⟩ hne
    cases m <;> cases h <;>
      first
      | (norm_num [stratumMass, Fintype.sum_prod_type, historyLawAll, historyCountAB,
          historyCountAC] at hne; done)
      | norm_num [stratumMass, Fintype.sum_prod_type, historyLawAB, historyLawAC,
          historyCountAB, historyCountAC]
  · simp [stratumContrast, stratumMass, Fintype.sum_prod_type, historyLawAB, historyLawAC,
      historyCountAB, historyCountAC, markerModel, severityModel]
    norm_num
  · simp [stratifiedContrast, stratumContrast, stratumMass, Fintype.sum_prod_type,
      historyLawAB, historyLawAC, historyLawAll, historyCountAB, historyCountAC, markerModel,
      severityModel]
    norm_num

/-! ### Conditioning on a common effect within a trial -/

/-- Number of patients by treatment (`true` for `B`), adverse event and marker status, two
hundred in all. -/
def colliderCount : Bool → Bool → Bool → ℝ
  | false, true, true => 10
  | false, false, true => 40
  | true, true, true => 40
  | true, false, true => 10
  | false, true, false => 10
  | false, false, false => 40
  | true, true, false => 10
  | true, false, false => 40

/-- The law of (treatment, (adverse event, marker)). -/
noncomputable def colliderLaw : FiniteDist (Bool × Bool × Bool) where
  mass x := colliderCount x.1 x.2.1 x.2.2 / 200
  nonneg x := by
    rcases x with ⟨t, e, m⟩
    cases t <;> cases e <;> cases m <;> norm_num [colliderCount]
  sum_eq_one := by simp [Fintype.sum_prod_type, colliderCount]; norm_num

/-- **A collider creates an association.** Treatment and marker are independent; among patients
with an adverse event the probability of the marker is `1/2` under `A` and `4/5` under `B`
(ratio `0.625`), among patients without one it is `1/2` and `1/5` (ratio `2.5`), so treatment
and marker are not independent given adverse events. -/
theorem comparisonGraph_collider_trial :
    colliderLaw.CondIndepFun Prod.fst (fun x => x.2.2) (fun _ => ()) ∧
      ¬ colliderLaw.CondIndepFun Prod.fst (fun x => x.2.2) (fun x => x.2.1) ∧
      colliderLaw.probOf (fun x => x.1 = false ∧ x.2.1 = true ∧ x.2.2 = true) /
          colliderLaw.probOf (fun x => x.1 = false ∧ x.2.1 = true) /
        (colliderLaw.probOf (fun x => x.1 = true ∧ x.2.1 = true ∧ x.2.2 = true) /
          colliderLaw.probOf (fun x => x.1 = true ∧ x.2.1 = true)) = 0.625 ∧
      colliderLaw.probOf (fun x => x.1 = false ∧ x.2.1 = false ∧ x.2.2 = true) /
          colliderLaw.probOf (fun x => x.1 = false ∧ x.2.1 = false) /
        (colliderLaw.probOf (fun x => x.1 = true ∧ x.2.1 = false ∧ x.2.2 = true) /
          colliderLaw.probOf (fun x => x.1 = true ∧ x.2.1 = false)) = 2.5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t m u
    cases t <;> cases m <;>
      simp [FiniteDist.probOf, FiniteDist.prob, Finset.sum_filter, Fintype.sum_prod_type,
        colliderLaw, colliderCount] <;> norm_num
  · intro h
    have := h false true true
    simp [FiniteDist.probOf, FiniteDist.prob, Finset.sum_filter, Fintype.sum_prod_type,
      colliderLaw, colliderCount] at this
    norm_num at this
  · simp [FiniteDist.probOf, FiniteDist.prob, Finset.sum_filter, Fintype.sum_prod_type,
      colliderLaw, colliderCount]
    norm_num
  · simp [FiniteDist.probOf, FiniteDist.prob, Finset.sum_filter, Fintype.sum_prod_type,
      colliderLaw, colliderCount]
    norm_num

end ComparisonGraph

end CausalInference
