/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ComponentUnanchored
public import CausalInference.NetworkMetaAnalysis.Pooling

/-!
# Component network meta-analysis: worked examples

Numerical instances of the identification, disconnected network, estimation and additivity test
results. Designs are computed entry by entry; ranks and estimability follow from explicit kernels
(`isEstimable_iff_of_ker`, `rank_add_one_of_ker`).

* **A network that reconnects.** Three two-arm studies, `A` against `B + C`, `B` against
  `A + C` and `A + B` against `C`, form three subnetworks. The additive design has determinant
  `4` (`reconnect_det`) and rank `3` (`reconnect_rank`), so every component is identified; the
  standard model does not identify `C` against `A` (`reconnect_not_isEstimable_standard`), while
  the additive model does (`reconnect_isEstimable_additive`). The level vector that is `1` on the
  subnetwork of `C` and `A + B` and `0` elsewhere gives the data of an additive model but is not
  additive (`reconnect_not_isAdditive`), so additivity cannot be tested here
  (`reconnect_not_forall_isAdditive`). The unanchored fit is at least as good as the fit anchored at
  `C` (`reconnect_networkQ_le_anchored`).
* **Studies one and three.** With the studies `A` against `B + C` and `A + B` against `C` the
  additive design has rank `2` with kernel spanned by `(1, 0, 1)` (`twoStudy_rank`). The relative
  effect of `C` against `A` is estimable (`twoStudy_isEstimable_A_C`), but the component contrast
  `γ_B - γ_C` is not (`twoStudy_not_isEstimable_B_C`). Dropping the column of `C`, that is
  imposing `γ_C = 0`, gives an invertible design (`twoStudy_restricted_det`), so the estimate of
  `B` against `C` of this design is the estimate of `γ_B` under that restriction.
* **A network that does not reconnect.** The studies `A + B` against `A` and `C + B` against `C`
  share the component `B`, yet `C` against `A` is not estimable (`noReconnect_not_isEstimable`).
* **Bias of the additive model.** For the network of `A`, `B` and `A + B` against `P` with unit
  covariance, if the data have mean `(a, b, a + b + ι)`, the additive estimates are
  `(a + ι/3, b + ι/3)` (`bias_glsEstimate`) and the treatment estimates have bias
  `(0, ι/3, ι/3, -ι/3)` (`bias_treatmentEstimate`). The additive variances are `2/3`
  (`bias_gram_inv`, `bias_variance`).
* **The Q decomposition on numbers.** For comparisons `A` against `P` with `y = 1` and `y = 3`,
  `B` against `P` with `y = 2` and `A + B` against `P` with `y = 7`, the standard fit gives
  `Q = 2` (`qExample_networkQ_standard`), the additive fit `(13/5, 16/5)` gives `Q = 28/5`
  (`qExample_networkQ_additive`), and the difference `18/5` is the quadratic form of the
  difference of the fits (`qExample_qDiff`). Under the additive model the difference has the
  chi-square law with one degree of freedom (`qExample_law`).

## Main results

* `isEstimable_iff_of_ker`, `rank_add_one_of_ker`.
* `reconnect_det`, `reconnect_rank`, `reconnect_not_isEstimable_standard`,
  `reconnect_isEstimable_additive`, `reconnect_not_isAdditive`,
  `reconnect_not_forall_isAdditive`, `reconnect_networkQ_le_anchored`.
* `twoStudy_rank`, `twoStudy_isEstimable_A_C`, `twoStudy_not_isEstimable_B_C`,
  `twoStudy_restricted_det`, `noReconnect_not_isEstimable`.
* `bias_glsEstimate`, `bias_treatmentEstimate`, `bias_gram_inv`, `bias_variance`.
* `qExample_networkQ_standard`, `qExample_networkQ_additive`, `qExample_qDiff`, `qExample_law`.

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

open Matrix MeasureTheory ProbabilityTheory

/-! ### Kernels, estimability and rank -/

section Kernel

variable {n p : Type*} [Fintype n] [Fintype p]

/-- **Estimability from a one-dimensional kernel**: if the kernel of `X` is spanned by `k`, then
`c · γ` is estimable exactly when `c · k = 0`. -/
theorem isEstimable_iff_of_ker {X : Matrix n p ℝ} {k : p → ℝ}
    (h : ∀ v, X *ᵥ v = 0 ↔ ∃ t : ℝ, v = t • k) (c : p → ℝ) :
    IsLinearEstimable X c ↔ c ⬝ᵥ k = 0 := by
  rw [isEstimable_iff_forall_mulVec_eq_zero]
  constructor
  · intro hc
    exact hc k ((h k).2 ⟨1, (one_smul ℝ k).symm⟩)
  · intro hc v hv
    obtain ⟨t, rfl⟩ := (h v).1 hv
    rw [dotProduct_smul, hc, smul_zero]

omit [Fintype n] in
/-- **The rank from a one-dimensional kernel**: if the kernel of `X` is spanned by `k ≠ 0`, then
`rank X + 1` is the number of columns. -/
theorem rank_add_one_of_ker {X : Matrix n p ℝ} {k : p → ℝ} (hk : k ≠ 0)
    (h : ∀ v, X *ᵥ v = 0 ↔ ∃ t : ℝ, v = t • k) : X.rank + 1 = Fintype.card p := by
  have hker : LinearMap.ker X.mulVecLin = Submodule.span ℝ {k} := by
    ext v
    rw [LinearMap.mem_ker, mulVecLin_apply, h, Submodule.mem_span_singleton]
    exact ⟨fun ⟨t, ht⟩ => ⟨t, ht.symm⟩, fun ⟨t, ht⟩ => ⟨t, ht.symm⟩⟩
  have := rank_add_finrank_ker_mulVecLin X
  rwa [hker, finrank_span_singleton hk] at this

omit [Fintype n] in
/-- A design whose kernel is zero has injective mean map. -/
theorem injective_mulVec_of_eq_zero {X : Matrix n p ℝ} (h : ∀ v, X *ᵥ v = 0 → v = 0) :
    Function.Injective X.mulVec :=
  fun v w hvw => sub_eq_zero.1 (h _ (by rw [mulVec_sub, hvw, sub_self]))

end Kernel

/-! ### A network that reconnects -/

/-- The tails of the three studies over the treatments `A, B, C, B + C, A + C, A + B`. -/
def reconnectTail : Fin 3 → Fin 6 := ![3, 4, 2]

/-- The heads of the three studies: `A` against `B + C`, `B` against `A + C`, `A + B` against
`C`. -/
def reconnectHead : Fin 3 → Fin 6 := ![0, 1, 5]

/-- The combination matrix of `A, B, C, B + C, A + C, A + B` over the components `A, B, C`. -/
def reconnectComb : Matrix (Fin 6) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 1, 1; 1, 0, 1; 1, 1, 0]

theorem reconnect_design : componentDesign reconnectTail reconnectHead reconnectComb =
    !![1, -1, -1; -1, 1, -1; 1, 1, -1] := by
  ext e c
  rw [componentDesign, Matrix.mul_apply]
  fin_cases e <;> fin_cases c <;>
    simp [incidenceMatrix, reconnectTail, reconnectHead, reconnectComb, Fin.sum_univ_succ]

/-- The additive design of the reconnecting network has determinant `4`. -/
theorem reconnect_det :
    (componentDesign reconnectTail reconnectHead reconnectComb).det = 4 := by
  rw [reconnect_design, det_fin_three]
  simp
  norm_num

theorem reconnect_injective :
    Function.Injective (componentDesign reconnectTail reconnectHead reconnectComb).mulVec := by
  refine injective_mulVec_of_eq_zero fun v hv => ?_
  rw [reconnect_design] at hv
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  simp [mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2
  funext c
  fin_cases c <;> simp <;> linarith

/-- **The reconnecting network identifies all components**: the additive design has rank `3`. -/
theorem reconnect_rank :
    (componentDesign reconnectTail reconnectHead reconnectComb).rank = 3 := by
  have := (rank_eq_card_iff_injective_mulVec _).2 reconnect_injective
  simpa using this

/-- The level vector that is `1` on the subnetwork of `C` and `A + B`. -/
def reconnectKappa : Fin 6 → ℝ := ![0, 0, 1, 0, 0, 1]

theorem reconnect_incidence_kappa :
    incidenceMatrix reconnectTail reconnectHead *ᵥ reconnectKappa = 0 := by
  funext e
  rw [incidenceMatrix_mulVec]
  fin_cases e <;> simp [reconnectTail, reconnectHead, reconnectKappa]

/-- **The standard model does not identify `C` against `A`**: the two treatments lie in different
subnetworks. -/
theorem reconnect_not_isEstimable_standard :
    ¬ IsLinearEstimable (incidenceMatrix reconnectTail reconnectHead)
      (Pi.single 2 1 - Pi.single 0 1) := by
  rw [isEstimable_iff_forall_mulVec_eq_zero]
  intro h
  have := h _ reconnect_incidence_kappa
  simp [reconnectKappa, dotProduct, Fin.sum_univ_succ] at this

/-- **The additive model identifies `C` against `A`** across the subnetworks. -/
theorem reconnect_isEstimable_additive :
    IsLinearEstimable (componentDesign reconnectTail reconnectHead reconnectComb)
      (treatmentContrast reconnectComb 0 2) :=
  (forall_isEstimable_iff_injective _).2 reconnect_injective _

/-- The level vector `κ` is not additive. -/
theorem reconnect_not_isAdditive : ¬ IsAdditive reconnectComb reconnectKappa := by
  rintro ⟨γ, t, h⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h5 := congrFun h 5
  simp [reconnectKappa, reconnectComb, mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3 h5
  linarith

/-- **Additivity cannot be tested in the reconnecting network**: some level vector whose contrasts
are those of an additive model is not additive. -/
theorem reconnect_not_forall_isAdditive :
    ¬ ∀ θ γ, incidenceMatrix reconnectTail reconnectHead *ᵥ θ =
        componentDesign reconnectTail reconnectHead reconnectComb *ᵥ γ →
        IsAdditive reconnectComb θ := by
  rw [forall_isAdditive_iff]
  exact fun h => reconnect_not_isAdditive (h _ reconnect_incidence_kappa)

/-! ### Studies one and three -/

/-- The tails of the studies `A` against `B + C` and `A + B` against `C`, over the treatments
`A, C, B + C, A + B`. -/
def twoStudyTail : Fin 2 → Fin 4 := ![2, 1]

/-- The heads of the two studies. -/
def twoStudyHead : Fin 2 → Fin 4 := ![0, 3]

/-- The combination matrix of `A, C, B + C, A + B` over the components `A, B, C`. -/
def twoStudyComb : Matrix (Fin 4) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, 1, 1; 1, 1, 0]

theorem twoStudy_design : componentDesign twoStudyTail twoStudyHead twoStudyComb =
    !![1, -1, -1; 1, 1, -1] := by
  ext e c
  rw [componentDesign, Matrix.mul_apply]
  fin_cases e <;> fin_cases c <;>
    simp [incidenceMatrix, twoStudyTail, twoStudyHead, twoStudyComb, Fin.sum_univ_four]

/-- The kernel of the two study design is spanned by `(1, 0, 1)`. -/
theorem twoStudy_ker (v : Fin 3 → ℝ) :
    componentDesign twoStudyTail twoStudyHead twoStudyComb *ᵥ v = 0 ↔
      ∃ t : ℝ, v = t • ![1, 0, 1] := by
  rw [twoStudy_design]
  constructor
  · intro hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp [mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1
    refine ⟨v 0, funext fun c => ?_⟩
    fin_cases c <;> simp <;> linarith
  · rintro ⟨t, rfl⟩
    funext e
    fin_cases e <;> simp [mulVec, dotProduct, Fin.sum_univ_succ]

/-- **The two study design has rank `2`.** -/
theorem twoStudy_rank : (componentDesign twoStudyTail twoStudyHead twoStudyComb).rank = 2 := by
  have := rank_add_one_of_ker (k := ![1, 0, 1]) (by simp [funext_iff, Fin.forall_fin_succ])
    twoStudy_ker
  simp at this
  omega

/-- **The relative effect of `C` against `A` is estimable from studies one and three.** -/
theorem twoStudy_isEstimable_A_C :
    IsLinearEstimable (componentDesign twoStudyTail twoStudyHead twoStudyComb)
      (treatmentContrast twoStudyComb 0 1) := by
  rw [isEstimable_iff_of_ker twoStudy_ker]
  simp [treatmentContrast, twoStudyComb, dotProduct, Fin.sum_univ_succ]

/-- **The component contrast `γ_B - γ_C` is not estimable from studies one and three** without a
restriction on the component effects. -/
theorem twoStudy_not_isEstimable_B_C :
    ¬ IsLinearEstimable (componentDesign twoStudyTail twoStudyHead twoStudyComb) ![0, 1, -1] := by
  rw [isEstimable_iff_of_ker twoStudy_ker]
  simp [dotProduct, Fin.sum_univ_succ]

/-- The combination matrix with the column of `C` dropped, that is with `γ_C = 0`. -/
def twoStudyRestricted : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 0; 0, 1; 1, 1]

/-- **The restricted design is invertible**: its determinant is `2`. -/
theorem twoStudy_restricted_det :
    (componentDesign twoStudyTail twoStudyHead twoStudyRestricted).det = 2 := by
  have h : componentDesign twoStudyTail twoStudyHead twoStudyRestricted = !![1, -1; 1, 1] := by
    ext e c
    rw [componentDesign, Matrix.mul_apply]
    fin_cases e <;> fin_cases c <;>
      simp [incidenceMatrix, twoStudyTail, twoStudyHead, twoStudyRestricted, Fin.sum_univ_four]
  rw [h, det_fin_two_of]
  norm_num

/-! ### A network that does not reconnect -/

/-- The tails of the studies `A + B` against `A` and `C + B` against `C`, over the treatments
`A, A + B, C, C + B`. -/
def noReconnectTail : Fin 2 → Fin 4 := ![0, 2]

/-- The heads of the two studies. -/
def noReconnectHead : Fin 2 → Fin 4 := ![1, 3]

/-- The combination matrix of `A, A + B, C, C + B` over the components `A, B, C`. -/
def noReconnectComb : Matrix (Fin 4) (Fin 3) ℝ := !![1, 0, 0; 1, 1, 0; 0, 0, 1; 0, 1, 1]

/-- **A common component need not reconnect a network**: the subnetworks share `B`, yet `C`
against `A` is not estimable in the additive model. -/
theorem noReconnect_not_isEstimable :
    ¬ IsLinearEstimable (componentDesign noReconnectTail noReconnectHead noReconnectComb)
      (treatmentContrast noReconnectComb 0 2) := by
  rw [isEstimable_iff_forall_mulVec_eq_zero]
  intro h
  have hk : componentDesign noReconnectTail noReconnectHead noReconnectComb *ᵥ ![1, 0, 0] = 0 := by
    funext e
    rw [componentDesign_mulVec_apply]
    fin_cases e <;>
      simp [noReconnectTail, noReconnectHead, noReconnectComb, mulVec, dotProduct,
        Fin.sum_univ_succ]
  have := h _ hk
  simp [treatmentContrast, noReconnectComb, dotProduct, Fin.sum_univ_succ] at this

/-! ### Bias of the additive model -/

/-- The tails of the comparisons of `A`, `B` and `A + B` against `P`, over the treatments
`P, A, B, A + B`. -/
def biasTail : Fin 3 → Fin 4 := ![0, 0, 0]

/-- The heads of the comparisons: `A`, `B` and `A + B`. -/
def biasHead : Fin 3 → Fin 4 := ![1, 2, 3]

/-- The combination matrix of `P, A, B, A + B` over the components `A, B`. -/
def biasComb : Matrix (Fin 4) (Fin 2) ℝ := !![0, 0; 1, 0; 0, 1; 1, 1]

theorem bias_design : componentDesign biasTail biasHead biasComb = !![1, 0; 0, 1; 1, 1] := by
  ext e c
  rw [componentDesign, Matrix.mul_apply]
  fin_cases e <;> fin_cases c <;>
    simp [incidenceMatrix, biasTail, biasHead, biasComb, Fin.sum_univ_four]

theorem bias_gram :
    (componentDesign biasTail biasHead biasComb)ᵀ * (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ *
      componentDesign biasTail biasHead biasComb = !![2, 1; 1, 2] := by
  rw [bias_design, inv_one, Matrix.mul_one]
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num

/-- **The additive estimates under a departure from additivity**: if the comparisons have means
`a`, `b` and `a + b + ι`, the additive estimates are `(a + ι/3, b + ι/3)`. -/
theorem bias_glsEstimate (a b ι : ℝ) :
    glsEstimate (componentDesign biasTail biasHead biasComb) 1 ![a, b, a + b + ι] =
      ![a + ι / 3, b + ι / 3] := by
  refine glsEstimate_eq_of_normal ?_ ?_
  · rw [bias_gram, isUnit_iff_isUnit_det, det_fin_two_of, isUnit_iff_ne_zero]
    norm_num
  · rw [bias_gram, bias_design, inv_one, one_mulVec]
    funext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- **The bias of the additive treatment estimates**: `(0, ι/3, ι/3, -ι/3)` for the levels
`P, A, B, A + B`. -/
theorem bias_treatmentEstimate (a b ι : ℝ) :
    biasComb *ᵥ glsEstimate (componentDesign biasTail biasHead biasComb) 1 ![a, b, a + b + ι] -
        ![0, a, b, a + b + ι] = ![0, ι / 3, ι / 3, -(ι / 3)] := by
  rw [bias_glsEstimate]
  funext k
  fin_cases k <;> simp [biasComb]
  ring

/-- The inverse of the Gram matrix of the additive design. -/
theorem bias_gram_inv :
    (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![2 / 3, -1 / 3; -1 / 3, 2 / 3] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num

/-- **The covariance of the additive treatment estimates** `C (X_aᵀ X_a)⁻¹ Cᵀ`: the levels of
`A`, `B` and `A + B` have variance `2/3`. -/
theorem bias_variance :
    biasComb * ((componentDesign biasTail biasHead biasComb)ᵀ *
        (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ * componentDesign biasTail biasHead biasComb)⁻¹ *
        biasCombᵀ =
      !![0, 0, 0, 0; 0, 2 / 3, -1 / 3, 1 / 3; 0, -1 / 3, 2 / 3, 1 / 3; 0, 1 / 3, 1 / 3, 2 / 3] := by
  rw [bias_gram, bias_gram_inv]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [biasComb] <;> norm_num

/-! ### The Q decomposition on numbers -/

/-- The tails of the four comparisons against `P`. -/
def qTail : Fin 4 → Fin 4 := ![0, 0, 0, 0]

/-- The heads of the four comparisons: `A`, `A`, `B` and `A + B`. -/
def qHead : Fin 4 → Fin 4 := ![1, 1, 2, 3]

/-- The observed relative effects. -/
def qData : Fin 4 → ℝ := ![1, 3, 2, 7]

/-- The standard design with reference `P`, the basic parameters being `A`, `B`, `A + B`
against `P`. -/
def qStandard : Matrix (Fin 4) (Fin 3) ℝ := !![1, 0, 0; 1, 0, 0; 0, 1, 0; 0, 0, 1]

/-- The component shift of the levels `A`, `B`, `A + B` against `P`. -/
def qShift : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 1]

/-- The standard design has the columns of the incidence matrix of the treatments other than
`P`. -/
theorem qStandard_eq : qStandard = Matrix.of fun e k => incidenceMatrix qTail qHead e k.succ := by
  ext e k
  fin_cases e <;> fin_cases k <;> simp [qStandard, incidenceMatrix, qTail, qHead]

theorem q_design : componentDesign qTail qHead biasComb = !![1, 0; 1, 0; 0, 1; 1, 1] := by
  ext e c
  rw [componentDesign, Matrix.mul_apply]
  fin_cases e <;> fin_cases c <;>
    simp [incidenceMatrix, qTail, qHead, biasComb, Fin.sum_univ_four]

/-- The additive design is the standard design times the component shift. -/
theorem q_design_eq_mul : componentDesign qTail qHead biasComb = qStandard * qShift := by
  rw [q_design]
  ext e c
  rw [Matrix.mul_apply]
  fin_cases e <;> fin_cases c <;> simp [qStandard, qShift, Fin.sum_univ_three]

theorem q_injective_standard : Function.Injective qStandard.mulVec := by
  refine injective_mulVec_of_eq_zero fun v hv => ?_
  have h0 := congrFun hv 0
  have h2 := congrFun hv 2
  have h3 := congrFun hv 3
  simp [qStandard, mulVec, dotProduct, Fin.sum_univ_three] at h0 h2 h3
  funext c
  fin_cases c <;> simp [h0, h2, h3]

theorem q_injective_additive :
    Function.Injective (componentDesign qTail qHead biasComb).mulVec := by
  refine injective_mulVec_of_eq_zero fun v hv => ?_
  rw [q_design] at hv
  have h0 := congrFun hv 0
  have h2 := congrFun hv 2
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h2
  funext c
  fin_cases c <;> simp [h0, h2]

theorem q_glsEstimate_standard : glsEstimate qStandard 1 qData = ![2, 2, 7] := by
  refine glsEstimate_eq_of_normal ?_ ?_
  · have h : qStandardᵀ * (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ * qStandard =
        !![2, 0, 0; 0, 1, 0; 0, 0, 1] := by
      rw [inv_one, Matrix.mul_one]
      ext i j
      rw [Matrix.mul_apply]
      fin_cases i <;> fin_cases j <;> simp [qStandard, Fin.sum_univ_four, one_add_one_eq_two]
    rw [h, isUnit_iff_isUnit_det, det_fin_three, isUnit_iff_ne_zero]
    simp
  · rw [inv_one, one_mulVec, Matrix.mul_one]
    funext i
    fin_cases i <;>
      simp [qStandard, qData, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
        Matrix.mul_apply]
    norm_num

theorem q_glsEstimate_additive :
    glsEstimate (componentDesign qTail qHead biasComb) 1 qData = ![13 / 5, 16 / 5] := by
  refine glsEstimate_eq_of_normal ?_ ?_
  · have h : (componentDesign qTail qHead biasComb)ᵀ * (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ *
        componentDesign qTail qHead biasComb = !![3, 1; 1, 2] := by
      rw [q_design, inv_one, Matrix.mul_one]
      ext i j
      rw [Matrix.mul_apply]
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num
    rw [h, isUnit_iff_isUnit_det, det_fin_two_of, isUnit_iff_ne_zero]
    norm_num
  · rw [q_design, inv_one, one_mulVec, Matrix.mul_one]
    funext i
    fin_cases i <;>
      simp [qData, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
        Matrix.mul_apply] <;> norm_num

/-- **The Q statistic of the standard model is `2`.** -/
theorem qExample_networkQ_standard : networkQ qStandard 1 qData = 2 := by
  rw [networkQ, q_glsEstimate_standard, glsObjective, inv_one, one_mulVec]
  simp [qStandard, qData, dotProduct, Fin.sum_univ_four]
  norm_num

/-- **The Q statistic of the additive model is `28/5`.** -/
theorem qExample_networkQ_additive :
    networkQ (componentDesign qTail qHead biasComb) 1 qData = 28 / 5 := by
  rw [networkQ, q_glsEstimate_additive, glsObjective, inv_one, one_mulVec, q_design]
  simp [qData, dotProduct, Fin.sum_univ_four]
  norm_num

/-- **The decomposition on numbers**: `Q_a = Q_std + Q_diff` with `Q_diff = 18/5`, the quadratic
form of the difference of the fitted means. -/
theorem qExample_qDiff :
    networkQ (componentDesign qTail qHead biasComb) 1 qData = networkQ qStandard 1 qData +
        (qStandard *ᵥ glsEstimate qStandard 1 qData -
            componentDesign qTail qHead biasComb *ᵥ
              glsEstimate (componentDesign qTail qHead biasComb) 1 qData) ⬝ᵥ
          ((1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ *ᵥ (qStandard *ᵥ glsEstimate qStandard 1 qData -
            componentDesign qTail qHead biasComb *ᵥ
              glsEstimate (componentDesign qTail qHead biasComb) 1 qData)) ∧
      (qStandard *ᵥ glsEstimate qStandard 1 qData -
            componentDesign qTail qHead biasComb *ᵥ
              glsEstimate (componentDesign qTail qHead biasComb) 1 qData) ⬝ᵥ
          ((1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ *ᵥ (qStandard *ᵥ glsEstimate qStandard 1 qData -
            componentDesign qTail qHead biasComb *ᵥ
              glsEstimate (componentDesign qTail qHead biasComb) 1 qData)) = 18 / 5 := by
  refine ⟨networkQ_eq_add_of_mul PosDef.one q_injective_standard q_design_eq_mul qData, ?_⟩
  rw [q_glsEstimate_standard, q_glsEstimate_additive, q_design, inv_one, one_mulVec]
  simp [qStandard, dotProduct, Fin.sum_univ_four]
  norm_num

/-- **The chi-square law on the example**: if the comparisons follow the additive model with unit
covariance, `Q_a - Q_std` has the chi-square law with `3 - 2 = 1` degree of freedom. -/
theorem qExample_law (β : Fin 2 → ℝ) :
    (multivariateGaussian (WithLp.toLp 2 (componentDesign qTail qHead biasComb *ᵥ β)) 1).map
        (fun y => networkQ (componentDesign qTail qHead biasComb) 1 (WithLp.ofLp y) -
          networkQ qStandard 1 (WithLp.ofLp y)) = chiSquared 1 := by
  rw [multivariateGaussian_map_qDiff PosDef.one q_injective_additive q_injective_standard
    q_design_eq_mul β]
  simp

/-- **The unanchored fit of the reconnecting network**: the unanchored additive model of the
reconnecting network fits every data vector at least as well as the model anchored at `C`. -/
theorem reconnect_networkQ_le_anchored (y : Fin 3 → ℝ) :
    networkQ (componentDesign reconnectTail reconnectHead reconnectComb) 1 y ≤
      networkQ (componentDesign reconnectTail reconnectHead (dropColumn reconnectComb 2)) 1 y :=
  networkQ_le_dropColumn PosDef.one reconnect_injective 2 y

end NetworkMetaAnalysis

end CausalInference
