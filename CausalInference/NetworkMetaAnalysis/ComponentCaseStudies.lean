/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ComponentExamples
public import CausalInference.NetworkMetaAnalysis.ComponentHierarchy
public import CausalInference.NetworkMetaAnalysis.ComponentPatientData

/-!
# Component network meta-analysis: designs from the literature

* **Five components.** The design with rows `(1, -1, -1, 0, 0)`, `(0, -1, -1, 1, 0)`,
  `(-1, -1, 0, 1, 0)` and `(1, 0, 0, 0, -1)` over the components `A, B, C, D, E + F` has kernel
  spanned by `(1, 0, 1, 1, 1)` (`fiveComponent_ker`) and rank `4` (`fiveComponent_rank`). The
  relative effect of `A` against `D` is estimable (`fiveComponent_isEstimable_A_D`); that of
  `A + C` against `D` is not (`fiveComponent_not_isEstimable_AC_D`).
* **Twelve treatments of eight components.** The design `M` of ten comparisons over the
  components `Ben, Duv, Ibr, Ide, Ofa, Rit, Ubl, Ven` has kernel spanned by `e_Ben + e_Ven`
  (`cll_ker`) and rank `7` (`cll_rank`); a row `c` is estimable exactly when
  `c_Ben + c_Ven = 0` (`cll_isEstimable_iff`). So the components `Ben` and `Ven` are not
  estimable and the other six are (`cll_isEstimable_single_iff`). The relative effects against
  `Ben + Rit` are estimable exactly for `Ide + Ben + Rit`, `Ven + Rit`, `Ibr + Ben + Rit` and
  `Ben + Rit` itself (`cll_isEstimable_reference_iff`): three of the eleven relative effects
  against `Ben + Rit` are estimable, so the statement that none of them is estimable does not
  hold.
* **Four components and three studies.** For `c₁ + c₂` against `c₂`, `c₃ + c₄` against `c₄` and
  `c₁ + c₂` against `c₃ + c₄`, the kernel is spanned by `(0, 1, 0, 1)` (`fourComponent_ker`):
  `d₁`, `d₃` and `d₂ - d₄` are estimable and `d₂` is not (`fourComponent_isEstimable`). No
  treatment contains `c₂` and `c₃`, so their interaction is not estimable
  (`fourComponent_not_isEstimable_interaction`); every treatment containing `c₁` contains `c₂`, so
  the effect of `c₁` and the interaction of `c₁` and `c₂` are not separately identified
  (`fourComponent_exists_ne_interaction`).
* **Three components and four studies.** For `c₁` against `c₂`, `c₁` against `c₃`, `c₁ + c₂`
  against `c₃` and `c₁ + c₂ + c₃` against `c₃`, the additive design has full column rank
  (`threeComponent_rank`), but with all two-way interactions the interactions of `c₁, c₃` and of
  `c₂, c₃` have equal columns and the interaction model is not identified
  (`threeComponent_not_injective_interaction`).
* **Hierarchies.** For the levels `(0, 1, 2)` the ranks are `(3, 2, 1)`
  (`hierarchyRank_example`), whose sum is `6` (`sum_hierarchyRank_example`), and the P-scores sum to
  `3/2` (`sum_pScore_example`).
* **Aggregation bias.** For the predictor `η(x) = x` and the law with atoms `0` and `2` of mass
  `1/2`, the exponential inverse link has aggregation bias `(1 - e)² / 2 > 0`
  (`aggBias_exp_example`).

## Main results

* `fiveComponent_ker`, `fiveComponent_rank`, `fiveComponent_isEstimable_A_D`,
  `fiveComponent_not_isEstimable_AC_D`.
* `cll_ker`, `cll_rank`, `cll_isEstimable_iff`, `cll_isEstimable_single_iff`,
  `cll_isEstimable_reference_iff`.
* `fourComponent_ker`, `fourComponent_isEstimable`, `fourComponent_not_isEstimable_interaction`,
  `fourComponent_exists_ne_interaction`.
* `threeComponent_rank`, `threeComponent_not_injective_interaction`.
* `hierarchyRank_example`, `sum_hierarchyRank_example`, `sum_pScore_example`,
  `aggBias_exp_example`.

## References

* A. Wigle, A. Béliveau, A. Nikolakopoulou and L. Lin, *Creating treatment and component
  hierarchies in component network meta-analysis*, arXiv 2605.15142 (2026).
* O. Efthimiou, M. Seo, E. Karyotaki, P. Cuijpers, T. A. Furukawa, G. Schwarzer, G. Rücker and
  D. Mavridis, *Bayesian models for aggregate and individual patient data component network
  meta-analysis*, Statistics in Medicine 41 (2022).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory NetworkMetaRegression

/-! ### Five components -/

/-- The design over the components `A, B, C, D, E + F`. -/
def fiveComponentDesign : Matrix (Fin 4) (Fin 5) ℝ :=
  !![1, -1, -1, 0, 0; 0, -1, -1, 1, 0; -1, -1, 0, 1, 0; 1, 0, 0, 0, -1]

/-- The kernel of the five component design is spanned by `(1, 0, 1, 1, 1)`. -/
theorem fiveComponent_ker (v : Fin 5 → ℝ) :
    fiveComponentDesign *ᵥ v = 0 ↔ ∃ t : ℝ, v = t • ![1, 0, 1, 1, 1] := by
  constructor
  · intro hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    have h3 := congrFun hv 3
    simp [fiveComponentDesign, mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3
    refine ⟨v 0, funext fun c => ?_⟩
    fin_cases c <;> simp <;> linarith
  · rintro ⟨t, rfl⟩
    funext e
    fin_cases e <;> simp [fiveComponentDesign, mulVec, dotProduct, Fin.sum_univ_succ]

/-- **The five component design has rank `4`.** -/
theorem fiveComponent_rank : fiveComponentDesign.rank = 4 := by
  have := rank_add_one_of_ker (k := ![1, 0, 1, 1, 1]) (by simp [funext_iff, Fin.forall_fin_succ])
    fiveComponent_ker
  simp at this
  omega

/-- **The relative effect of `A` against `D` is estimable.** -/
theorem fiveComponent_isEstimable_A_D :
    IsLinearEstimable fiveComponentDesign ![1, 0, 0, -1, 0] := by
  rw [isEstimable_iff_of_ker fiveComponent_ker]
  simp [dotProduct, Fin.sum_univ_succ]

/-- **The relative effect of `A + C` against `D` is not estimable.** -/
theorem fiveComponent_not_isEstimable_AC_D :
    ¬ IsLinearEstimable fiveComponentDesign ![1, 0, 1, -1, 0] := by
  rw [isEstimable_iff_of_ker fiveComponent_ker]
  simp [dotProduct, Fin.sum_univ_succ]

/-! ### Twelve treatments of eight components -/

/-- The design of ten comparisons over the components `Ben, Duv, Ibr, Ide, Ofa, Rit, Ubl, Ven`. -/
def cllDesign : Matrix (Fin 10) (Fin 8) ℝ :=
  !![0, 0, 1, 0, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -1, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 1, 0, 0, -1, 0, 0, 0;
     0, 0, -1, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, -1;
     0, 0, 0, -1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, -1, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 0, 0]

/-- The kernel vector `e_Ben + e_Ven`. -/
def cllKernel : Fin 8 → ℝ := ![1, 0, 0, 0, 0, 0, 0, 1]

/-- The kernel of the design is spanned by `e_Ben + e_Ven`. -/
theorem cll_ker (v : Fin 8 → ℝ) : cllDesign *ᵥ v = 0 ↔ ∃ t : ℝ, v = t • cllKernel := by
  constructor
  · intro hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    have h3 := congrFun hv 3
    have h4 := congrFun hv 4
    have h5 := congrFun hv 5
    have h6 := congrFun hv 6
    have h7 := congrFun hv 7
    have h9 := congrFun hv 9
    simp [cllDesign, mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6 h7 h9
    refine ⟨v 0, funext fun c => ?_⟩
    fin_cases c <;> simp [cllKernel] <;> linarith
  · rintro ⟨t, rfl⟩
    funext e
    fin_cases e <;> simp [cllDesign, cllKernel, mulVec, dotProduct, Fin.sum_univ_succ]

/-- **The design has rank `7`.** -/
theorem cll_rank : cllDesign.rank = 7 := by
  have := rank_add_one_of_ker (k := cllKernel) (fun h => by simpa [cllKernel] using congrFun h 0)
    cll_ker
  simp at this
  omega

/-- **The estimable rows**: `c · γ` is estimable exactly when `c_Ben + c_Ven = 0`. -/
theorem cll_isEstimable_iff (c : Fin 8 → ℝ) : IsLinearEstimable cllDesign c ↔ c 0 + c 7 = 0 := by
  rw [isEstimable_iff_of_ker cll_ker]
  simp [cllKernel, dotProduct, Fin.sum_univ_succ]

/-- **The components `Ben` and `Ven` are not estimable; the other six are.** -/
theorem cll_isEstimable_single_iff (c : Fin 8) :
    IsLinearEstimable cllDesign (Pi.single c 1) ↔ c ≠ 0 ∧ c ≠ 7 := by
  rw [cll_isEstimable_iff]
  fin_cases c <;> simp

/-- The combination matrix of the twelve treatments `Ide + Ben + Rit`, `Ven + Rit`,
`Ibr + Ben + Rit`, `Ben + Rit`, `Duv`, `Ibr`, `Ubl + Ibr`, `Ide + Ofa`, `Rit`, `Ide + Rit`,
`Ibr + Rit`, `Ofa`. -/
def cllComb : Matrix (Fin 12) (Fin 8) ℝ :=
  !![1, 0, 0, 1, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 1;
     1, 0, 1, 0, 0, 1, 0, 0;
     1, 0, 0, 0, 0, 1, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 1, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0]

/-- **The relative effects against `Ben + Rit`**: the relative effect of treatment `X` against
`Ben + Rit` (treatment `3`) is estimable exactly for `Ide + Ben + Rit`, `Ven + Rit`,
`Ibr + Ben + Rit` and `Ben + Rit` itself. -/
theorem cll_isEstimable_reference_iff (X : Fin 12) :
    IsLinearEstimable cllDesign (treatmentContrast cllComb 3 X) ↔
      X ∈ ({0, 1, 2, 3} : Finset (Fin 12)) := by
  rw [cll_isEstimable_iff]
  fin_cases X <;> simp [treatmentContrast, cllComb]

/-! ### Four components and three studies -/

/-- The tails of the studies over the treatments `c₁ + c₂, c₂, c₃ + c₄, c₄`. -/
def fourComponentTail : Fin 3 → Fin 4 := ![1, 3, 2]

/-- The heads: `c₁ + c₂` against `c₂`, `c₃ + c₄` against `c₄`, `c₁ + c₂` against `c₃ + c₄`. -/
def fourComponentHead : Fin 3 → Fin 4 := ![0, 2, 0]

/-- The combination matrix of `c₁ + c₂, c₂, c₃ + c₄, c₄`. -/
def fourComponentComb : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 1; 0, 0, 0, 1]

theorem fourComponent_design :
    componentDesign fourComponentTail fourComponentHead fourComponentComb =
      !![1, 0, 0, 0; 0, 0, 1, 0; 1, 1, -1, -1] := by
  ext e c
  rw [componentDesign, Matrix.mul_apply]
  fin_cases e <;> fin_cases c <;>
    simp [incidenceMatrix, fourComponentTail, fourComponentHead, fourComponentComb,
      Fin.sum_univ_four]

/-- The kernel of the four component design is spanned by `(0, 1, 0, 1)`. -/
theorem fourComponent_ker (v : Fin 4 → ℝ) :
    componentDesign fourComponentTail fourComponentHead fourComponentComb *ᵥ v = 0 ↔
      ∃ t : ℝ, v = t • ![0, 1, 0, 1] := by
  rw [fourComponent_design]
  constructor
  · intro hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    simp [mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2
    refine ⟨v 1, funext fun c => ?_⟩
    fin_cases c <;> simp <;> linarith
  · rintro ⟨t, rfl⟩
    funext e
    fin_cases e <;> simp [mulVec, dotProduct, Fin.sum_univ_four]

/-- **`d₁`, `d₃` and `d₂ - d₄` are estimable; `d₂` is not.** -/
theorem fourComponent_isEstimable :
    IsLinearEstimable (componentDesign fourComponentTail fourComponentHead fourComponentComb)
        ![1, 0, 0, 0] ∧
      IsLinearEstimable (componentDesign fourComponentTail fourComponentHead fourComponentComb)
        ![0, 0, 1, 0] ∧
      IsLinearEstimable (componentDesign fourComponentTail fourComponentHead fourComponentComb)
        ![0, 1, 0, -1] ∧
      ¬ IsLinearEstimable (componentDesign fourComponentTail fourComponentHead fourComponentComb)
        ![0, 1, 0, 0] := by
  simp only [isEstimable_iff_of_ker fourComponent_ker]
  simp [dotProduct, Fin.sum_univ_four]

/-- **The interaction of `c₂` and `c₃` is not estimable**: no treatment contains both. -/
theorem fourComponent_not_isEstimable_interaction :
    ¬ IsLinearEstimable (componentDesign fourComponentTail fourComponentHead
        (fromCols fourComponentComb
          (Matrix.of fun k (_ : Unit) => interactionColumn fourComponentComb 1 2 k)))
      (Pi.single (Sum.inr ()) 1) :=
  not_isEstimable_interaction _ _ _ fun e => by
    fin_cases e <;>
      simp [interactionColumn, fourComponentComb, fourComponentTail, fourComponentHead]

/-- **The effect of `c₁` and the interaction of `c₂` and `c₁` are not separately identified**:
every treatment containing `c₁` contains `c₂`. -/
theorem fourComponent_exists_ne_interaction (γ : Fin 4 ⊕ Unit → ℝ) :
    ∃ γ', componentDesign fourComponentTail fourComponentHead
        (fromCols fourComponentComb
          (Matrix.of fun k (_ : Unit) => interactionColumn fourComponentComb 1 0 k)) *ᵥ γ' =
        componentDesign fourComponentTail fourComponentHead
          (fromCols fourComponentComb
            (Matrix.of fun k (_ : Unit) => interactionColumn fourComponentComb 1 0 k)) *ᵥ γ ∧
      γ' (Sum.inl 0) ≠ γ (Sum.inl 0) :=
  exists_ne_interaction_of_imp _ _ (fun k hk => by
    fin_cases k <;> simp_all [fourComponentComb]) γ

/-! ### Three components and four studies -/

/-- The tails of the studies over the treatments `c₁, c₂, c₃, c₁ + c₂, c₁ + c₂ + c₃`. -/
def threeComponentTail : Fin 4 → Fin 5 := ![1, 2, 2, 2]

/-- The heads: `c₁` against `c₂` and `c₃`, `c₁ + c₂` and `c₁ + c₂ + c₃` against `c₃`. -/
def threeComponentHead : Fin 4 → Fin 5 := ![0, 0, 3, 4]

/-- The combination matrix of `c₁, c₂, c₃, c₁ + c₂, c₁ + c₂ + c₃`. -/
def threeComponentComb : Matrix (Fin 5) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, 1; 1, 1, 0; 1, 1, 1]

/-- The interaction columns of `c₁, c₂`, of `c₁, c₃` and of `c₂, c₃`. -/
def threeComponentInteraction : Matrix (Fin 5) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, 0; 0, 0, 0; 1, 0, 0; 1, 1, 1]

theorem threeComponent_design :
    componentDesign threeComponentTail threeComponentHead threeComponentComb =
      !![1, -1, 0; 1, 0, -1; 1, 1, -1; 1, 1, 0] := by
  ext e c
  rw [componentDesign, Matrix.mul_apply]
  fin_cases e <;> fin_cases c <;>
    simp [incidenceMatrix, threeComponentTail, threeComponentHead, threeComponentComb,
      Fin.sum_univ_five]

/-- **The additive model identifies the three components**: rank `3`. -/
theorem threeComponent_rank :
    (componentDesign threeComponentTail threeComponentHead threeComponentComb).rank = 3 := by
  have hinj : Function.Injective
      (componentDesign threeComponentTail threeComponentHead threeComponentComb).mulVec := by
    refine injective_mulVec_of_eq_zero fun v hv => ?_
    rw [threeComponent_design] at hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h3 := congrFun hv 3
    simp [mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h3
    funext c
    fin_cases c <;> simp <;> linarith
  simpa using (rank_eq_card_iff_injective_mulVec _).2 hinj

/-- **The model with all two-way interactions is not identified**: the interaction columns of
`c₁, c₃` and of `c₂, c₃` are equal. -/
theorem threeComponent_not_injective_interaction :
    ¬ Function.Injective (componentDesign threeComponentTail threeComponentHead
      (fromCols threeComponentComb threeComponentInteraction)).mulVec :=
  not_injective_of_col_eq _ _ (c := Sum.inr 1) (c' := Sum.inr 2) (by simp) fun k => by
    fin_cases k <;> simp [threeComponentInteraction]

/-! ### Hierarchies -/

/-- **The ranks of the levels `(0, 1, 2)`** are `(3, 2, 1)`. -/
theorem hierarchyRank_example :
    hierarchyRank ![(0 : ℝ), 1, 2] 0 = 3 ∧ hierarchyRank ![(0 : ℝ), 1, 2] 1 = 2 ∧
      hierarchyRank ![(0 : ℝ), 1, 2] 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [hierarchyRank, Finset.natCast_card_filter, Fin.sum_univ_three]
    norm_num

/-- The ranks of `(0, 1, 2)` sum to `6`. -/
theorem sum_hierarchyRank_example : ∑ i, hierarchyRank ![(0 : ℝ), 1, 2] i = 6 := by
  rw [sum_hierarchyRank (fun i j h => by fin_cases i <;> fin_cases j <;> simp_all)]
  norm_num

/-- The P-scores of three treatments sum to `3/2`. -/
theorem sum_pScore_example (V : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ i, pScore ![(0 : ℝ), 1, 2] V i = 3 / 2 := by
  rw [sum_pScore _ _ (by simp)]
  norm_num

/-! ### Aggregation bias -/

/-- The multilevel model with one covariate, `η(x) = x`. -/
def identityPredictorModel : MultilevelModel Unit Unit 1 :=
  ⟨fun _ => 0, ![1], fun _ => 0, fun _ => 0⟩

/-- **The aggregation bias of the exponential inverse link**: for `η(x) = x` and the law with
atoms `0` and `2` of mass `1/2`, the bias is `(1 - e)² / 2 > 0`. -/
theorem aggBias_exp_example :
    identityPredictorModel.aggBias Real.exp 0 (twoAtomLaw ![0] ![2] (1 / 2)) () =
        (1 - Real.exp 1) ^ 2 / 2 ∧
      0 < identityPredictorModel.aggBias Real.exp 0 (twoAtomLaw ![0] ![2] (1 / 2)) () := by
  have h1 : identityPredictorModel.eta 0 () ![0] = 0 := by
    simp [identityPredictorModel, MultilevelModel.eta, metaRegressionPredictor]
  have h2 : identityPredictorModel.eta 0 () ![2] = 2 := by
    simp [identityPredictorModel, MultilevelModel.eta, metaRegressionPredictor]
  refine ⟨?_, aggBias_exp_twoAtomLaw_pos _ _ _ (by rw [h1, h2]; norm_num)⟩
  rw [aggBias_exp_twoAtomLaw, h1, h2]
  norm_num

end NetworkMetaAnalysis

end CausalInference
