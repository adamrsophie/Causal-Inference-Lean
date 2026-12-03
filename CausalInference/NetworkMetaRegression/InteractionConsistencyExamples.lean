/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.InteractionConsistency
public import CausalInference.NetworkMetaRegression.InteractionConsistencyAggregate

/-!
# Treatment by covariate interactions: instances

Numerical instances of `NetworkMetaRegression.InteractionConsistency` and
`NetworkMetaRegression.InteractionConsistencyAggregate`.

## Main definitions

* `loopMain`, `loopInteraction`, `threeCovariates`, `unitVar`, `unitSlopeVar`.

## Main results

* `consistentSet_triangle_example`: a loop with `Δd = 1` and `Δβ = 1/2` is consistent only at
  the covariate value `x* = -2`.
* `isConsistent_effectAt_example`: level contrasts in main effects and interactions are
  consistent at every covariate value.
* `finrank_consistent_prod_add_example`: with four treatments, consistency at every covariate
  value is `6` independent equations.
* `variance_aggregateDesign_example`, `variance_mixedDesign_example`: three trials with mean
  covariates `0, 1, 2` and unit variances give the interaction variance `1/2` from aggregate data
  and `1/3` after adding one within trial slope of variance `1`.
* `not_injective_aggregateDesign_example`: equal mean covariates do not identify the
  interaction from aggregate data.
* `subsingleton_consistentSet_example`, `consistentSet_eq_empty_example`,
  `covariateSpread_pos_example`, `injective_mixedDesign_example`, `mean_splitPredictor_example`.

## References

* S. Donegan, N. J. Welton, C. Tudur Smith, U. D'Alessandro and S. Dias, *Network meta-analysis
  including treatment by covariate interactions: consistency can vary across covariate values*,
  Research Synthesis Methods 8 (2017) 485 to 495.
* S. Donegan, P. Williamson, U. D'Alessandro, P. Garner and C. Tudur Smith, *Combining
  individual patient data and aggregate data in mixed treatment comparison meta-analysis:
  individual patient data may be beneficial if only for a subset of trials*, Statistics in
  Medicine 32 (2013), 914 to 930.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaRegression

open Matrix MeasureTheory ProbabilityTheory NetworkMetaAnalysis BiasAnalysis.MeasurementError

/-- Main effects on three treatments: `d₀₁ = d₁₂ = d₀₂ = 1`, so `Δd = 1`. -/
def loopMain : Fin 3 → Fin 3 → ℝ := ![![0, 1, 1], ![-1, 0, 1], ![-1, -1, 0]]

/-- Interactions on three treatments: `β₁₂ = 1/2` and `β₀₁ = β₀₂ = 0`, so `Δβ = 1/2`. -/
noncomputable def loopInteraction : Fin 3 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![0, 0, 1 / 2], ![0, -1 / 2, 0]]

theorem loopMain_mem : loopMain ∈ antisymmetricContrasts (Fin 3) :=
  mem_antisymmetricContrasts.2 fun a b => by
    fin_cases a <;> fin_cases b <;> simp [loopMain]

theorem loopInteraction_mem : loopInteraction ∈ antisymmetricContrasts (Fin 3) :=
  mem_antisymmetricContrasts.2 fun a b => by
    fin_cases a <;> fin_cases b <;> norm_num [loopInteraction]

/-- **One loop**: with `Δd = 1` and `Δβ = 1/2` the network is consistent exactly at `x = -2`. -/
theorem consistentSet_triangle_example :
    {x : ℝ | NetworkMetaAnalysis.IsConsistent (effectAt (K := Fin 3) loopMain loopInteraction x)} =
      {-2} := by
  have hd : loopInconsistency loopMain = 1 := by norm_num [loopInconsistency, loopMain]
  have hβ : loopInconsistency loopInteraction = 1 / 2 := by
    norm_num [loopInconsistency, loopInteraction]
  rw [consistentSet_triangle loopMain_mem loopInteraction_mem (by rw [hβ]; norm_num), hd, hβ]
  norm_num

/-- **Consistent main effects and interactions**: the level contrasts of `θ = (0, 1, 3)` and
`φ = (0, 2, -1)` are consistent at every covariate value, and the effect of `2` against `0` at
`x` is `3 - x`. -/
theorem isConsistent_effectAt_example (x : ℝ) :
    NetworkMetaAnalysis.IsConsistent
      (effectAt (fun (a b : Fin 3) => ![0, 1, 3] b - ![0, 1, 3] a)
      (fun (a b : Fin 3) => ![0, 2, -1] b - ![0, 2, -1] a) x) ∧
      effectAt (fun (a b : Fin 3) => ![0, 1, 3] b - ![0, 1, 3] a)
        (fun (a b : Fin 3) => ![0, 2, -1] b - ![0, 2, -1] a) x 0 2 = 3 - x :=
  ⟨isConsistent_effectAt_iff.2 ⟨isConsistent_sub _, isConsistent_sub _⟩ x,
    by simp [effectAt]; ring⟩

/-- **Four treatments**: `2 C(3, 2) = 6` independent equations. -/
theorem finrank_consistent_prod_add_example :
    Module.finrank ℝ (consistentContrasts (Fin 4) × consistentContrasts (Fin 4)) + 6 =
      Module.finrank ℝ (antisymmetricContrasts (Fin 4) × antisymmetricContrasts (Fin 4)) := by
  have := finrank_consistent_prod_add (K := Fin 4) 0
  simpa using this

/-- Mean covariates `0, 1, 2` of three trials. -/
noncomputable def threeCovariates : Fin 3 → ℝ := ![0, 1, 2]

/-- Unit variances. -/
def unitVar : Fin 3 → ℝ := fun _ => 1

/-- Unit variance of the within trial slope. -/
def unitSlopeVar : Fin 1 → ℝ := fun _ => 1

theorem precisionSum_unitVar : precisionSum unitVar = 3 := by
  simp [precisionSum, unitVar]

theorem covariateSpread_threeCovariates : covariateSpread threeCovariates unitVar = 6 := by
  simp [covariateSpread, precisionSum, precisionFirst, precisionSecond, unitVar,
    threeCovariates, Fin.sum_univ_three]
  norm_num

/-- **Aggregate data**: the interaction has variance `3 / 6 = 1/2` under independent Gaussian
estimates. -/
theorem variance_aggregateDesign_example (β : Fin 2 → ℝ) :
    covMatrix ((fun β => Measure.pi fun i =>
        gaussianReal ((aggregateDesign threeCovariates *ᵥ β) i) (unitVar i).toNNReal) β)
      (fun k ω => glsEstimate (aggregateDesign threeCovariates) (diagonal unitVar)
        (fun i => (fun i x => x i) i ω) k) 1 1 = 1 / 2 := by
  have hv : ∀ i, 0 < unitVar i := fun _ => one_pos
  rw [variance_aggregateDesign hv (isLinearModel_pi_gaussian _ hv)
    ⟨0, 1, by norm_num [threeCovariates]⟩, precisionSum_unitVar,
    covariateSpread_threeCovariates]
  norm_num

/-- **Adding one within trial slope** of variance `1` gives the variance
`3 / (6 + 3 · 1) = 1/3`. -/
theorem variance_mixedDesign_example (β : Fin 2 → ℝ) :
    covMatrix ((fun β => Measure.pi fun i =>
        gaussianReal ((mixedDesign (κ := Fin 1) threeCovariates *ᵥ β) i)
          (Sum.elim unitVar unitSlopeVar i).toNNReal) β)
      (fun k ω => glsEstimate (mixedDesign threeCovariates)
        (diagonal (Sum.elim unitVar unitSlopeVar)) (fun i => (fun i x => x i) i ω) k) 1 1 =
      1 / 3 := by
  have hv : ∀ i, 0 < unitVar i := fun _ => one_pos
  have hw : ∀ k, 0 < unitSlopeVar k := fun _ => one_pos
  have hvw : ∀ i, 0 < Sum.elim unitVar unitSlopeVar i := fun i => by
    cases i <;> simp [unitVar, unitSlopeVar]
  rw [variance_mixedDesign hv hw (isLinearModel_pi_gaussian _ hvw), precisionSum_unitVar,
    covariateSpread_threeCovariates]
  simp [precisionSum, unitSlopeVar]
  norm_num

/-- **The strict reduction**: `1/3 < 1/2`. -/
theorem variance_mixedDesign_lt_example :
    precisionSum unitVar /
        (covariateSpread threeCovariates unitVar + precisionSum unitVar * precisionSum unitSlopeVar)
      = 1 / 3 ∧ precisionSum unitVar / covariateSpread threeCovariates unitVar = 1 / 2 ∧
    precisionSum unitVar /
        (covariateSpread threeCovariates unitVar + precisionSum unitVar * precisionSum unitSlopeVar)
      < precisionSum unitVar / covariateSpread threeCovariates unitVar := by
  have hw : precisionSum unitSlopeVar = 1 := by simp [precisionSum, unitSlopeVar]
  refine ⟨?_, ?_, variance_mixedDesign_lt (fun _ => one_pos) (fun _ => one_pos)
    ⟨0, 1, by norm_num [threeCovariates]⟩⟩
  · rw [precisionSum_unitVar, covariateSpread_threeCovariates, hw]
    norm_num
  · rw [precisionSum_unitVar, covariateSpread_threeCovariates]
    norm_num

/-- **Equal mean covariates**: with all mean covariates `1` the aggregate design is not of full
column rank, and the parameter vectors `(1, 0)` and `(0, 1)` give the same aggregate means. -/
theorem not_injective_aggregateDesign_example :
    ¬ Function.Injective (aggregateDesign (fun _ : Fin 3 => (1 : ℝ))).mulVec ∧
      (aggregateDesign (fun _ : Fin 3 => (1 : ℝ))).mulVec ![1, 0] =
        (aggregateDesign (fun _ : Fin 3 => (1 : ℝ))).mulVec ![0, 1] := by
  refine ⟨fun h => ?_, (aggregateDesign_mulVec_eq_iff (fun _ => rfl) _ _).2 (by norm_num)⟩
  obtain ⟨j, k, hjk⟩ := (injective_aggregateDesign_iff _).1 h
  exact hjk rfl

/-- **Inconsistent interactions**: `Δβ = 1/2 ≠ 0`, so the interactions are not consistent and the
effects are consistent at one covariate value at most. -/
theorem subsingleton_consistentSet_example :
    loopInconsistency loopInteraction = 1 / 2 ∧
    ¬ NetworkMetaAnalysis.IsConsistent loopInteraction ∧
      {x : ℝ | NetworkMetaAnalysis.IsConsistent
        (effectAt (K := Fin 3) loopMain loopInteraction x)}.Subsingleton := by
  have hβ : ¬ NetworkMetaAnalysis.IsConsistent loopInteraction := fun h => by
    have := (isConsistent_iff_loopInconsistency loopInteraction_mem).1 h
    norm_num [loopInconsistency, loopInteraction] at this
  exact ⟨by norm_num [loopInconsistency, loopInteraction], hβ, subsingleton_consistentSet hβ⟩

/-- **Consistent interactions, inconsistent main effects**: with the consistent interactions of
`φ = (0, 2, -1)` and the main effects `loopMain` with `Δd = 1`, no covariate value gives
consistent effects. -/
theorem consistentSet_eq_empty_example :
    {x : ℝ | NetworkMetaAnalysis.IsConsistent
      (effectAt loopMain (fun (a b : Fin 3) => ![0, 2, -1] b - ![0, 2, -1] a) x)} = ∅ := by
  refine (consistentSet_eq_univ_or_eq_empty (isConsistent_sub _)).resolve_left fun h => ?_
  have h0 : (0 : ℝ) ∈ {x : ℝ | NetworkMetaAnalysis.IsConsistent
      (effectAt loopMain (fun (a b : Fin 3) => ![0, 2, -1] b - ![0, 2, -1] a) x)} := by
    rw [h]; trivial
  have := h0 1 2 0
  norm_num [effectAt, loopMain] at this

/-- **Distinct mean covariates** `0, 1, 2` give the positive spread `6`. -/
theorem covariateSpread_pos_example :
    covariateSpread threeCovariates unitVar = 6 ∧ 0 < covariateSpread threeCovariates unitVar :=
  ⟨covariateSpread_threeCovariates,
    (covariateSpread_pos_iff (fun _ => one_pos) _).2 ⟨0, 1, by norm_num [threeCovariates]⟩⟩

/-- **One within trial slope** identifies both coefficients even when all mean covariates are
equal: the slope row gives `0` at `(1, 0)` and `1` at `(0, 1)`, two vectors with the same
aggregate means (`not_injective_aggregateDesign_example`). -/
theorem injective_mixedDesign_example :
    Function.Injective (mixedDesign (κ := Fin 1) (fun _ : Fin 3 => (1 : ℝ))).mulVec ∧
      (mixedDesign (κ := Fin 1) (fun _ : Fin 3 => (1 : ℝ)) *ᵥ ![1, 0]) (Sum.inr 0) = 0 ∧
      (mixedDesign (κ := Fin 1) (fun _ : Fin 3 => (1 : ℝ)) *ᵥ ![0, 1]) (Sum.inr 0) = 1 :=
  ⟨injective_mixedDesign _, by simp [mulVec, dotProduct, Fin.sum_univ_two],
    by simp [mulVec, dotProduct, Fin.sum_univ_two]⟩

/-- **Two individuals** with covariates `0` and `2`, mean `1`: the mean predictor
`δ + β_a · 1` does not involve `β_w`. -/
theorem mean_splitPredictor_example (δ βw βa : ℝ) :
    (∑ i, splitPredictor δ βw βa ((∑ i, (![0, 2] : Fin 2 → ℝ) i) / 2) (![0, 2] i)) / 2 =
      δ + βa := by
  have h := mean_splitPredictor (n := 2) two_pos ![0, 2] δ βw βa
  norm_num [Fin.sum_univ_two] at h ⊢
  linarith

end NetworkMetaRegression

end CausalInference
