/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ComponentCompletionQLaw
public import CausalInference.NetworkMetaAnalysis.ComponentCompletionRanking
public import CausalInference.NetworkMetaAnalysis.ComponentExamples
public import CausalInference.NetworkMetaAnalysis.ComponentEstimation
public import CausalInference.NetworkMetaAnalysis.ComponentInteraction
public import CausalInference.NetworkMetaAnalysis.ComponentPatientData

/-!
# Component network meta-analysis: numeric instances

Small networks on which every hypothesis of the component results is discharged and the numbers
are recomputed.

* **Precision of the additive estimates.** In the network of `A`, `B` and `A + B` against `P`
  with unit variances, the network is connected, the additive design has full column rank, and
  the covariance of the standard estimates of `A`, `B`, `A + B` against `P` minus that of the
  additive estimates is `w wᵀ / 3` with `w = (1, 1, -1)` (`bias_covMatrix_standard_sub_additive`).
* **The full interaction model.** On the same network the design `B [C 1]` has the column space
  of `B` and both have rank `3` (`bias_rank_componentDesign_fromCols_one`).
* **A component model that refits the standard model.** On the triangle of `P`, `A`, `B` with
  components `A` and `B` and data `(1, 2, 4)`, the additive and the standard Q statistics agree
  and equal `3` (`triangleFit_networkQ`).
* **Arm-level identification.** Two single-arm studies identify no relative effect; one study with
  both arms identifies it (`singleArms_not_identified`, `singleArms_not_isEstimable`,
  `twoArms_identified`).
* **Individual and aggregate data.** With the covariate fixed at `5`, `C = 1`, `d = (1, 2)` and
  `Γ = (3, 4)ᵀ`, the aggregate contrast is `6 = δ + β x̄` with `δ = 1`, `β = 1`; it is not `δ`
  (`patientData_armMean_sub`).
* **A rank deficient Q statistic.** In the network of `A + B` against `A` and `C + B` against `C`
  the additive design has rank `1` and the incidence matrix rank `2`; under the additive model
  `(Q_a - Q_s, Q_s) ~ χ²₁ ⊗ χ²₀` (`noReconnect_qLaw`). At `y = (1, 3)`, `Q_a = 2` and `Q_s = 0`,
  while `networkQ` of the additive design is `10 = yᵀ y` (`noReconnect_glsPinvQ`). The effect
  `γ_B` takes one value at all solutions of the normal equations of the additive design, the
  effect `γ_A` does not (`noReconnect_isEstimable`).
* **A P-score.** For two treatments with `θ = (1, 0)` and `V = 1`, the P-score of the first
  treatment is `Φ(1 / √2)`, the probability that it beats the second (`pScore_two_unit`).

## Main results

* `bias_covMatrix_standard_sub_additive`, `bias_rank_componentDesign_fromCols_one`.
* `triangleFit_networkQ`, `singleArms_not_identified`, `singleArms_not_isEstimable`,
  `twoArms_identified`,
  `patientData_armMean_sub`.
* `noReconnect_qLaw`, `noReconnect_glsPinvQ`, `noReconnect_isEstimable`, `pScore_two_unit`.

## References

* G. Rücker, M. Petropoulou and G. Schwarzer, *Network meta-analysis of multicomponent
  interventions*, Biometrical Journal 62 (2020).
* G. Rücker and G. Schwarzer, *Ranking treatments in frequentist network meta-analysis works
  without resampling methods*, BMC Medical Research Methodology 15 (2015).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory BiasAnalysis.Distributions BiasAnalysis.MeasurementError
  NetworkMetaRegression IndirectComparison

/-! ### Precision of the additive estimates -/

/-- **The network of `A`, `B` and `A + B` against `P` is connected**: the reduced design with
reference `P` has full column rank. -/
theorem bias_reducedDesign_injective :
    Function.Injective (reducedDesign biasTail biasHead 0).mulVec := by
  refine injective_mulVec_of_eq_zero fun v hv => ?_
  have h : ∀ e, (reducedDesign biasTail biasHead 0 *ᵥ v) e = 0 := fun e => congrFun hv e
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [reducedDesign_mulVec_apply, biasTail, biasHead] at h0 h1 h2
  funext ⟨k, hk⟩
  fin_cases k
  · exact absurd rfl hk
  · simpa [padReference] using h0
  · simpa [padReference] using h1
  · simpa [padReference] using h2

theorem bias_connected : (comparisonGraph biasTail biasHead).Connected :=
  (reducedDesign_injective_iff biasTail biasHead 0).1 bias_reducedDesign_injective

theorem bias_componentDesign_injective :
    Function.Injective (componentDesign biasTail biasHead biasComb).mulVec := by
  refine injective_mulVec_of_eq_zero fun v hv => ?_
  rw [bias_design] at hv
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  funext c
  fin_cases c <;> simp [h0, h1]

/-- The Gaussian linear model of the additive design with unit variances. -/
theorem bias_isLinearModel :
    IsLinearModel (Fin 3) (fun γ => Measure.pi fun i =>
        gaussianReal ((componentDesign biasTail biasHead biasComb *ᵥ γ) i) (1 : ℝ).toNNReal)
      (fun i x => x i) (componentDesign biasTail biasHead biasComb) 1 := by
  have h := isLinearModel_pi_gaussian (componentDesign biasTail biasHead biasComb)
    (v := fun _ => 1) (fun _ => one_pos)
  rwa [diagonal_one] at h

/-- The reduced design of the network with reference `P` is the identity. -/
theorem bias_reducedDesign_gram :
    (reducedDesign biasTail biasHead 0)ᵀ * (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ *
      reducedDesign biasTail biasHead 0 = 1 := by
  rw [inv_one, Matrix.mul_one]
  ext ⟨k, hk⟩ ⟨l, hl⟩
  rw [Matrix.mul_apply]
  fin_cases k <;> fin_cases l
  all_goals first
    | exact absurd rfl hk
    | exact absurd rfl hl
    | simp [reducedDesign, incidenceMatrix, biasTail, biasHead, Fin.sum_univ_three]

/-- **The precision gain of the additive estimates on numbers**: in the network of `A`, `B` and
`A + B` against `P` with unit variances, the hypotheses of the comparison of the standard and the
additive estimates hold, and the difference of their covariances is `w wᵀ / 3` with
`w = (1, 1, -1)` on `A`, `B`, `A + B`. -/
theorem bias_covMatrix_standard_sub_additive (γ : Fin 2 → ℝ) :
    (covMatrix (Measure.pi fun i =>
        gaussianReal ((componentDesign biasTail biasHead biasComb *ᵥ γ) i) (1 : ℝ).toNNReal)
        (fun k x => glsEstimate (reducedDesign biasTail biasHead 0) 1 (fun i => x i) k) -
      covMatrix (Measure.pi fun i =>
        gaussianReal ((componentDesign biasTail biasHead biasComb *ᵥ γ) i) (1 : ℝ).toNNReal)
        (fun k x => (componentShift 0 biasComb *ᵥ
          glsEstimate (componentDesign biasTail biasHead biasComb) 1 (fun i => x i)) k)
      ).PosSemidef ∧
    covMatrix (Measure.pi fun i =>
        gaussianReal ((componentDesign biasTail biasHead biasComb *ᵥ γ) i) (1 : ℝ).toNNReal)
        (fun k x => glsEstimate (reducedDesign biasTail biasHead 0) 1 (fun i => x i) k) -
      covMatrix (Measure.pi fun i =>
        gaussianReal ((componentDesign biasTail biasHead biasComb *ᵥ γ) i) (1 : ℝ).toNNReal)
        (fun k x => (componentShift 0 biasComb *ᵥ
          glsEstimate (componentDesign biasTail biasHead biasComb) 1 (fun i => x i)) k) =
      Matrix.of fun k l : {k : Fin 4 // k ≠ 0} =>
        (![0, 1, 1, -1] : Fin 4 → ℝ) k.1 * (![0, 1, 1, -1] : Fin 4 → ℝ) l.1 / 3 := by
  have h := bias_isLinearModel
  have hV : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef := PosDef.one
  refine ⟨h.posSemidef_covMatrix_standard_sub_additive hV bias_connected
    bias_componentDesign_injective γ, ?_⟩
  have hXr := bias_reducedDesign_injective
  have hcov₁ := h.covMatrix_mulVec (glsMatrix (reducedDesign biasTail biasHead 0) 1) γ
  rw [glsMatrix_mul_mul_transpose hV hXr, bias_reducedDesign_gram, inv_one] at hcov₁
  have hcov₂ := h.covMatrix_mulVec
    (componentShift 0 biasComb * glsMatrix (componentDesign biasTail biasHead biasComb) 1) γ
  rw [mul_glsMatrix_mul_mul_transpose hV bias_componentDesign_injective, bias_gram,
    bias_gram_inv] at hcov₂
  have e₁ : (fun k x => glsEstimate (reducedDesign biasTail biasHead 0) 1
      (fun i => (x : Fin 3 → ℝ) i) k) =
      fun k x => (glsMatrix (reducedDesign biasTail biasHead 0) 1 *ᵥ fun i => x i) k := rfl
  have e₂ : (fun k x => (componentShift 0 biasComb *ᵥ
      glsEstimate (componentDesign biasTail biasHead biasComb) 1 (fun i => (x : Fin 3 → ℝ) i)) k) =
      fun k x => ((componentShift 0 biasComb *
        glsMatrix (componentDesign biasTail biasHead biasComb) 1) *ᵥ fun i => x i) k := by
    simp only [IsLinearModel.treatmentEstimate_eq]
  rw [e₁, e₂, hcov₁, hcov₂]
  ext ⟨k, hk⟩ ⟨l, hl⟩
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    componentShift, transpose_apply]
  fin_cases k <;> fin_cases l
  all_goals first
    | exact absurd rfl hk
    | exact absurd rfl hl
    | (simp [biasComb]; norm_num)

/-! ### The full interaction model -/

/-- **The full interaction model on numbers**: on the network of `A`, `B` and `A + B` against `P`,
the design `B [C 1]` has the column space of `B`, and both have rank `3`. -/
theorem bias_rank_componentDesign_fromCols_one :
    LinearMap.range (componentDesign biasTail biasHead
        (fromCols biasComb (1 : Matrix (Fin 4) (Fin 4) ℝ))).mulVecLin =
      LinearMap.range (incidenceMatrix biasTail biasHead).mulVecLin ∧
    (componentDesign biasTail biasHead (fromCols biasComb (1 : Matrix (Fin 4) (Fin 4) ℝ))).rank =
      3 ∧ (incidenceMatrix biasTail biasHead).rank = 3 := by
  have hrange := range_componentDesign_fromCols_one biasTail biasHead biasComb
  have hB : (incidenceMatrix biasTail biasHead).rank = 3 := by
    have := (rank_incidenceMatrix_add_one_iff biasTail biasHead).2 bias_connected
    simp at this
    omega
  refine ⟨hrange, ?_, hB⟩
  rw [Matrix.rank, hrange]
  exact hB

/-! ### A component model that refits the standard model -/

/-- The tails of the comparisons `P` against `A`, `P` against `B` and `A` against `B`, over the
treatments `P, A, B`. -/
def triangleFitTail : Fin 3 → Fin 3 := ![0, 0, 1]

/-- The heads of the three comparisons. -/
def triangleFitHead : Fin 3 → Fin 3 := ![1, 2, 2]

/-- The combination matrix of `P, A, B` over the components `A, B`. -/
def triangleFitComb : Matrix (Fin 3) (Fin 2) ℝ := !![0, 0; 1, 0; 0, 1]

/-- The observed relative effects. -/
def triangleFitData : Fin 3 → ℝ := ![1, 2, 4]

theorem triangleFit_design :
    componentDesign triangleFitTail triangleFitHead triangleFitComb = !![1, 0; 0, 1; -1, 1] := by
  ext e c
  rw [componentDesign, Matrix.mul_apply]
  fin_cases e <;> fin_cases c <;>
    simp [incidenceMatrix, triangleFitTail, triangleFitHead, triangleFitComb, Fin.sum_univ_three]

theorem triangleFit_injective : Function.Injective
    (componentDesign triangleFitTail triangleFitHead triangleFitComb).mulVec := by
  refine injective_mulVec_of_eq_zero fun v hv => ?_
  rw [triangleFit_design] at hv
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  funext c
  fin_cases c <;> simp [h0, h1]

theorem triangleFit_connected : (comparisonGraph triangleFitTail triangleFitHead).Connected := by
  refine (reducedDesign_injective_iff triangleFitTail triangleFitHead 0).1 ?_
  refine injective_mulVec_of_eq_zero fun v hv => ?_
  have h : ∀ e, (reducedDesign triangleFitTail triangleFitHead 0 *ᵥ v) e = 0 :=
    fun e => congrFun hv e
  have h0 := h 0
  have h1 := h 1
  simp only [reducedDesign_mulVec_apply, triangleFitTail, triangleFitHead] at h0 h1
  funext ⟨k, hk⟩
  fin_cases k
  · exact absurd rfl hk
  · simpa [padReference] using h0
  · simpa [padReference] using h1

/-- The component shift with reference `P` has a right inverse. -/
theorem triangleFit_shift_mul :
    componentShift 0 triangleFitComb * (componentShift 0 triangleFitComb)ᵀ = 1 := by
  ext ⟨k, hk⟩ ⟨l, hl⟩
  rw [Matrix.mul_apply]
  fin_cases k <;> fin_cases l
  all_goals first
    | exact absurd rfl hk
    | exact absurd rfl hl
    | simp [componentShift, triangleFitComb, Fin.sum_univ_two]

/-- **A component model that reparametrizes the standard model on numbers**: on the triangle of
`P`, `A`, `B` with components `A` and `B`, unit variances and data `(1, 2, 4)`, every hypothesis
holds, the additive fit is `(0, 3)`, and both Q statistics are `3`. -/
theorem triangleFit_networkQ :
    networkQ (componentDesign triangleFitTail triangleFitHead triangleFitComb) 1 triangleFitData =
        networkQ (reducedDesign triangleFitTail triangleFitHead 0) 1 triangleFitData ∧
      glsEstimate (componentDesign triangleFitTail triangleFitHead triangleFitComb) 1
        triangleFitData = ![0, 3] ∧
      networkQ (componentDesign triangleFitTail triangleFitHead triangleFitComb) 1
        triangleFitData = 3 := by
  have hgram : (componentDesign triangleFitTail triangleFitHead triangleFitComb)ᵀ *
      (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ *
        componentDesign triangleFitTail triangleFitHead triangleFitComb = !![2, -1; -1, 2] := by
    rw [triangleFit_design, inv_one, Matrix.mul_one]
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num
  have hfit : glsEstimate (componentDesign triangleFitTail triangleFitHead triangleFitComb) 1
      triangleFitData = ![0, 3] := by
    refine glsEstimate_eq_of_normal ?_ ?_
    · rw [hgram, isUnit_iff_isUnit_det, det_fin_two_of, isUnit_iff_ne_zero]
      norm_num
    · rw [hgram, triangleFit_design, inv_one, one_mulVec]
      funext i
      fin_cases i <;>
        simp [triangleFitData, mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two] <;>
        norm_num
  refine ⟨networkQ_componentDesign_eq_reducedDesign PosDef.one triangleFit_connected 0
    triangleFit_injective triangleFit_shift_mul triangleFitData, hfit, ?_⟩
  rw [networkQ, hfit, glsObjective, inv_one, one_mulVec, triangleFit_design]
  simp [triangleFitData, dotProduct, Fin.sum_univ_three]
  norm_num

/-! ### Arm-level identification -/

/-- **Two single-arm studies identify no relative effect**: with arms of `A` and `B` in two
different studies and the components `A` and `B`, the effect `γ_B - γ_A` is not identified. -/
theorem singleArms_not_identified :
    ¬ ∀ α γ α' γ', armMean twoStudiesStudy ![0, 1] (1 : Matrix (Fin 2) (Fin 2) ℝ) α γ =
        armMean twoStudiesStudy ![0, 1] (1 : Matrix (Fin 2) (Fin 2) ℝ) α' γ' →
        (![-1, 1] : Fin 2 → ℝ) ⬝ᵥ γ = ![-1, 1] ⬝ᵥ γ' := by
  intro h
  have := h (fun s => if s = 0 then 0 else -1) 0 0 ![0, -1] (by
    funext j
    fin_cases j <;> simp [armMean, twoStudiesStudy, one_mulVec])
  simp [dotProduct, Fin.sum_univ_two] at this

/-- **Two single-arm studies: the contrast design estimates nothing of `γ_B - γ_A`**: through the
identification criterion, `(-1, 1)` is not in the row space of the contrast design of the pairs
of arms of the same study. -/
theorem singleArms_not_isEstimable :
    ¬ IsLinearEstimable (componentDesign (armTail twoStudiesStudy ![0, 1])
      (armHead twoStudiesStudy ![0, 1]) (1 : Matrix (Fin 2) (Fin 2) ℝ)) ![-1, 1] := by
  rw [← armMean_identified_iff]
  exact singleArms_not_identified

/-- **One study with both arms identifies the relative effect**. -/
theorem twoArms_identified :
    ∀ α γ α' γ', armMean (fun _ : Fin 2 => (0 : Fin 1)) ![0, 1]
        (1 : Matrix (Fin 2) (Fin 2) ℝ) α γ =
        armMean (fun _ : Fin 2 => (0 : Fin 1)) ![0, 1] (1 : Matrix (Fin 2) (Fin 2) ℝ) α' γ' →
        (![-1, 1] : Fin 2 → ℝ) ⬝ᵥ γ = ![-1, 1] ⬝ᵥ γ' := by
  rw [armMean_identified_iff]
  refine ⟨fun x => if x.1 = (0, 1) then 1 else 0, ?_⟩
  funext c
  simp only [mulVec, dotProduct, transpose_apply]
  rw [Fintype.sum_eq_single ⟨(0, 1), rfl⟩]
  · fin_cases c <;>
      simp [componentDesign, incidenceMatrix, armTail, armHead, Matrix.mul_apply,
        Fin.sum_univ_two]
  · rintro ⟨⟨a, b⟩, hab⟩ hne
    have : (a, b) ≠ (0, 1) := fun h => hne (Subtype.ext h)
    simp [this]

/-! ### Individual and aggregate data -/

/-- The combination matrix `C = 1` of two treatments. -/
abbrev patientDataComb : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- The component by covariate interactions `Γ = (3, 4)ᵀ`. -/
abbrev patientDataInteraction : Matrix (Fin 2) (Fin 1) ℝ := !![3; 4]

/-- **The two likelihood parts on numbers**: covariate fixed at `5`, `C = 1`, component effects
`d = (1, 2)` and interactions `Γ = (3, 4)ᵀ`. The aggregate contrast of treatment `1` against `0`
is `6`: it is the conditional contrast `(C_b - C_a) · (d + Γ x̄)` at `x̄ = 5`, and it is
`δ + β x̄` with `δ = 1` and `β = 1`. It is not `δ`, since `(C_b - C_a) · Γ x̄ = 5 ≠ 0`. -/
theorem patientData_armMean_sub (μ : Fin 1 → ℝ) (β₁ : Fin 1 → ℝ) (α : ℝ) :
    (componentMultilevelModel μ β₁ patientDataComb ![1, 2] patientDataInteraction).armMean id α
          (Measure.dirac ![5]) 1 -
        (componentMultilevelModel μ β₁ patientDataComb ![1, 2] patientDataInteraction).armMean
          id α (Measure.dirac ![5]) 0 = 6 ∧
      (![-1, 1] : Fin 2 → ℝ) ⬝ᵥ (![1, 2] + patientDataInteraction *ᵥ ![5]) = 6 ∧
      treatmentContrast patientDataComb 0 1 ⬝ᵥ ![1, 2] = 1 ∧
      patientDataInteractionᵀ *ᵥ treatmentContrast patientDataComb 0 1 = ![1] ∧
      treatmentContrast patientDataComb 0 1 ⬝ᵥ
        (patientDataInteraction *ᵥ covMean (Measure.dirac ![(5 : ℝ)])) = 5 ∧
      (componentMultilevelModel μ β₁ patientDataComb ![1, 2] patientDataInteraction).armMean id α
          (Measure.dirac ![5]) 1 -
        (componentMultilevelModel μ β₁ patientDataComb ![1, 2] patientDataInteraction).armMean
          id α (Measure.dirac ![5]) 0 ≠ treatmentContrast patientDataComb 0 1 ⬝ᵥ ![1, 2] := by
  have hF : ∀ i, Integrable (fun x : Fin 1 → ℝ => x i) (Measure.dirac ![5]) :=
    fun i => integrable_dirac (by simp)
  have hmean : covMean (Measure.dirac ![(5 : ℝ)]) = ![5] := by
    funext l
    simp [covMean]
  have hc : treatmentContrast patientDataComb 0 1 = ![-1, 1] := by
    funext c
    fin_cases c <;> simp [treatmentContrast]
  have hβ : patientDataInteractionᵀ *ᵥ treatmentContrast patientDataComb 0 1 = ![1] := by
    rw [hc]
    funext i
    fin_cases i
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hδ : treatmentContrast patientDataComb 0 1 ⬝ᵥ ![1, 2] = 1 := by
    rw [hc]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  have hreg := armMean_sub_armMean_eq_regression μ β₁ patientDataComb ![1, 2]
    patientDataInteraction hF α 0 1
  rw [hδ, hβ, hmean] at hreg
  have h6 : (componentMultilevelModel μ β₁ patientDataComb ![1, 2]
      patientDataInteraction).armMean id α (Measure.dirac ![5]) 1 -
      (componentMultilevelModel μ β₁ patientDataComb ![1, 2] patientDataInteraction).armMean id α
        (Measure.dirac ![5]) 0 = 6 := by
    rw [hreg]
    simp [dotProduct]
    norm_num
  have hfull := armMean_sub_armMean_componentMultilevelModel μ β₁ patientDataComb ![1, 2]
    patientDataInteraction hF α 0 1
  rw [h6, hc, hmean] at hfull
  have hint : treatmentContrast patientDataComb 0 1 ⬝ᵥ
      (patientDataInteraction *ᵥ covMean (Measure.dirac ![(5 : ℝ)])) = 5 := by
    rw [hc, hmean]
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  refine ⟨h6, hfull.symm, hδ, hβ, hint, ?_⟩
  rw [Ne, armMean_sub_armMean_eq_iff μ β₁ patientDataComb ![1, 2] patientDataInteraction hF α
    0 1, hint]
  norm_num

/-! ### A rank deficient Q statistic -/

theorem noReconnect_design :
    componentDesign noReconnectTail noReconnectHead noReconnectComb = !![0, 1, 0; 0, 1, 0] := by
  ext e c
  rw [componentDesign, Matrix.mul_apply]
  fin_cases e <;> fin_cases c <;>
    simp [incidenceMatrix, noReconnectTail, noReconnectHead, noReconnectComb, Fin.sum_univ_four]

/-- **The additive design of the network that does not reconnect has rank `1`.** -/
theorem noReconnect_rank :
    (componentDesign noReconnectTail noReconnectHead noReconnectComb).rank = 1 := by
  rw [← rank_transpose, noReconnect_design]
  have hker : ∀ v : Fin 2 → ℝ, (!![0, 1, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ)ᵀ *ᵥ v = 0 ↔
      ∃ t : ℝ, v = t • ![1, -1] := by
    intro v
    constructor
    · intro hv
      have h1 := congrFun hv 1
      simp [mulVec, dotProduct, Fin.sum_univ_two] at h1
      refine ⟨v 0, funext fun c => ?_⟩
      fin_cases c
      · simp
      · simp
        linarith
    · rintro ⟨t, rfl⟩
      funext e
      fin_cases e <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have := rank_add_one_of_ker (k := ![1, -1]) (by simp [funext_iff, Fin.forall_fin_succ]) hker
  rw [Fintype.card_fin] at this
  omega

/-- **The incidence matrix of the network that does not reconnect has rank `2`**, and the network
has two connected components. -/
theorem noReconnect_rank_incidenceMatrix :
    (incidenceMatrix noReconnectTail noReconnectHead).rank = 2 ∧
      Nat.card (comparisonGraph noReconnectTail noReconnectHead).ConnectedComponent = 2 := by
  have hinj : Function.Injective (incidenceMatrix noReconnectTail noReconnectHead)ᵀ.mulVec := by
    refine injective_mulVec_of_eq_zero fun v hv => ?_
    have h0 := congrFun hv 1
    have h2 := congrFun hv 3
    simp [mulVec, dotProduct, Fin.sum_univ_two, incidenceMatrix, noReconnectTail,
      noReconnectHead] at h0 h2
    funext c
    fin_cases c <;> simp [h0, h2]
  have hr : (incidenceMatrix noReconnectTail noReconnectHead).rank = 2 := by
    rw [← rank_transpose, (rank_eq_card_iff_injective_mulVec _).2 hinj, Fintype.card_fin]
  have := rank_incidenceMatrix_add_card noReconnectTail noReconnectHead
  rw [hr, Fintype.card_fin] at this
  exact ⟨hr, by omega⟩

/-- **The laws of the Q statistics in a disconnected network with a rank deficient additive
design**: under `y ~ N(X_a γ, I)`, `(Q_a - Q_s, Q_s) ~ χ²₁ ⊗ χ²₀`. -/
theorem noReconnect_qLaw (γ : Fin 3 → ℝ) :
    (multivariateGaussian
        (WithLp.toLp 2 (componentDesign noReconnectTail noReconnectHead noReconnectComb *ᵥ γ))
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
      (fun y => (glsPinvQ (componentDesign noReconnectTail noReconnectHead noReconnectComb) 1
            (WithLp.ofLp y) - glsPinvQ (incidenceMatrix noReconnectTail noReconnectHead) 1
            (WithLp.ofLp y),
          glsPinvQ (incidenceMatrix noReconnectTail noReconnectHead) 1 (WithLp.ofLp y))) =
      (chiSquared 1).prod (chiSquared 0) := by
  rw [multivariateGaussian_map_glsPinvQ_componentDesign_sub_prod PosDef.one, noReconnect_rank,
    noReconnect_rank_incidenceMatrix.2]
  simp

/-- **The Q statistics on numbers**: at `y = (1, 3)` the additive Q statistic is `2` (attained at
`γ = (0, 2, 0)`), the standard one is `0`, and `networkQ` of the rank deficient additive design is
`yᵀ y = 10`. -/
theorem noReconnect_glsPinvQ :
    glsPinvQ (componentDesign noReconnectTail noReconnectHead noReconnectComb) 1 ![1, 3] = 2 ∧
      glsPinvQ (incidenceMatrix noReconnectTail noReconnectHead) 1 ![1, 3] = 0 ∧
      networkQ (componentDesign noReconnectTail noReconnectHead noReconnectComb) 1 ![1, 3] =
        10 := by
  have hV : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := PosDef.one
  refine ⟨?_, ?_, ?_⟩
  · rw [glsPinvQ_eq_glsObjective hV (b := ![0, 2, 0])]
    · rw [glsObjective, noReconnect_design, inv_one, one_mulVec]
      simp [dotProduct, Fin.sum_univ_two]
      norm_num
    · rw [noReconnect_design, inv_one, Matrix.mul_one, one_mulVec]
      funext i
      fin_cases i
      · simp [mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
      · simp [mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.mul_apply]
        norm_num
      · simp [mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  · have hfit : incidenceMatrix noReconnectTail noReconnectHead *ᵥ ![0, 1, 0, 3] = ![1, 3] := by
      funext e
      fin_cases e <;>
        simp [mulVec, dotProduct, Fin.sum_univ_four, incidenceMatrix, noReconnectTail,
          noReconnectHead]
    rw [glsPinvQ_eq_glsObjective hV (b := ![0, 1, 0, 3])]
    · rw [glsObjective, hfit, sub_self, dotProduct_mulVec, zero_vecMul, dotProduct_zero]
    · rw [inv_one, Matrix.mul_one, one_mulVec, ← mulVec_mulVec, hfit]
  · have hX : ¬ Function.Injective
        (componentDesign noReconnectTail noReconnectHead noReconnectComb).mulVec := by
      intro h
      have := @h ![1, 0, 0] 0 (by
        rw [noReconnect_design, mulVec_zero]
        funext e
        fin_cases e <;> simp [mulVec, dotProduct, Fin.sum_univ_three])
      simpa using congrFun this 0
    rw [networkQ_of_not_injective hV hX, inv_one, one_mulVec]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num

/-- **Estimability on the rank deficient additive design**: for the design
`!![0, 1, 0; 0, 1, 0]`, the effect `γ_B` (`c = (0, 1, 0) = Xᵀ (1, 0)`) takes one value at all
solutions of the normal equations, and the effect `γ_A` (`c = (1, 0, 0)`) does not. -/
theorem noReconnect_isEstimable :
    IsEstimable (componentDesign noReconnectTail noReconnectHead noReconnectComb) ![0, 1, 0] ∧
      ¬ IsEstimable (componentDesign noReconnectTail noReconnectHead noReconnectComb)
        ![1, 0, 0] := by
  rw [isEstimable_iff_isLinearEstimable, isEstimable_iff_isLinearEstimable, noReconnect_design]
  refine ⟨⟨![1, 0], ?_⟩, ?_⟩
  · funext c
    fin_cases c <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · rintro ⟨a, ha⟩
    have := congrFun ha 0
    simp [mulVec, dotProduct, Fin.sum_univ_two] at this

/-! ### A P-score -/

/-- **A P-score as a probability**: for two treatments with `θ = (1, 0)` and `V = 1`,
`σ = √2 > 0`, and the P-score of the first treatment is `Φ(1 / √2)`, the probability that it beats
the second under `x ~ N(θ, 1)`. -/
theorem pScore_two_unit :
    pairwiseSE (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = Real.sqrt 2 ∧
      pScore ![1, 0] (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 =
        (multivariateGaussian (WithLp.toLp 2 ![(1 : ℝ), 0]) (1 : Matrix (Fin 2) (Fin 2) ℝ)).real
          {x | x 1 < x 0} ∧
      pScore ![1, 0] (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 =
        cdf (gaussianReal 0 1) (1 / Real.sqrt 2) := by
  have hσ : pairwiseSE (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = Real.sqrt 2 := by
    simp [pairwiseSE]
    norm_num
  have hpos : ∀ j, j ≠ (0 : Fin 2) → 0 < pairwiseSE (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 j := by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · change 0 < pairwiseSE (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      rw [hσ]
      positivity
  have hsum := (pScore_eq_sum_measureReal PosSemidef.one ![(1 : ℝ), 0] hpos (by simp)).2
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [herase, Finset.sum_singleton] at hsum
  norm_num at hsum
  refine ⟨hσ, hsum, ?_⟩
  rw [hsum, measureReal_lt_multivariateGaussian PosSemidef.one _ (hpos 1 (by decide)), hσ]
  simp

end NetworkMetaAnalysis

end CausalInference
