/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ComponentInteraction
public import CausalInference.NetworkMetaAnalysis.InconsistencyModel

/-!
# Inconsistency in network meta-analysis: instances

Numerical instances of the results of `NetworkMetaAnalysis.InconsistencyModel`.

## Main definitions

* `starTail`, `starHead`, `fiveUnitVar`, `triangleUnitVar`.

## Main results

* `finrank_circulationSpace_triangle`: the triangle has one independent loop, and the
  unrelated mean effects model has `3 = 2 + 1` parameters.
* `finrank_circulationSpace_star`: a three arm trial entered as its two contrasts against the
  baseline forms no loop, while its three pairwise contrasts form the triangle, which has one
  loop (`finrank_circulationSpace_triangle`).
* `inconsistencyEstimate_split_example`: the three splits of one loop.
* `covariance_inconsistencyEstimate_shared_example`: two loops sharing an edge of variance `1`
  under independent Gaussian estimates.
* `backCalc_example`, `backCalcVariance_example`: unit variances, back-calculation recovers the
  indirect estimate `2` with variance `2`; a network variance above the direct variance gives a
  negative value.
* `networkQ_reducedDesign_triangle_example`, `sub_backCalcEstimate_triangle_example`.
* `networkQ_triangle_example`: with unit variances and `y = (1, 3, 0)`, the unrelated mean
  effects model has `Q = 0` and the consistency model has `Q = 4/3`.

## References

* S. Dias, N. J. Welton, A. J. Sutton, D. M. Caldwell, G. Lu and A. E. Ades, *Evidence synthesis
  for decision making 4: inconsistency in networks of evidence based on randomized controlled
  trials*, Medical Decision Making 33 (2013) 641 to 656.
* S. Dias, N. J. Welton, D. M. Caldwell and A. E. Ades, *Checking consistency in mixed treatment
  comparison meta-analysis*, Statistics in Medicine 29 (2010) 932 to 944.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory BiasAnalysis.MeasurementError

/-- **One loop** in the triangle, and the parameter counts `3 = 2 + 1`. -/
theorem finrank_circulationSpace_triangle :
    Module.finrank ℝ (circulationSpace triangleTail triangleHead) = 1 ∧
      Fintype.card (Fin 3) = (reducedDesign triangleTail triangleHead 0).rank + 1 := by
  have h := finrank_circulationSpace_add_card triangleTail triangleHead
    comparisonGraph_triangle_connected
  simp only [Fintype.card_fin] at h
  have h1 : Module.finrank ℝ (circulationSpace triangleTail triangleHead) = 1 := by omega
  refine ⟨h1, ?_⟩
  rw [card_eq_rank_reducedDesign_add_finrank triangleTail triangleHead 0, h1]

/-- The tails of the two baseline contrasts `0 → 1`, `0 → 2` of a three arm trial. -/
def starTail : Fin 2 → Fin 3 := ![0, 0]

/-- The heads of the two baseline contrasts. -/
def starHead : Fin 2 → Fin 3 := ![1, 2]

theorem comparisonGraph_star_connected : (comparisonGraph starTail starHead).Connected := by
  have h01 : (comparisonGraph starTail starHead).Adj 0 1 :=
    comparisonGraph_adj_of_ne (tail := starTail) (head := starHead) 0 (by decide)
  have h02 : (comparisonGraph starTail starHead).Adj 0 2 :=
    comparisonGraph_adj_of_ne (tail := starTail) (head := starHead) 1 (by decide)
  have hr : ∀ k, (comparisonGraph starTail starHead).Reachable 0 k := by
    intro k
    fin_cases k
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h02.reachable
  exact ⟨fun a b => (hr a).symm.trans (hr b)⟩

/-- **A three arm trial forms no loop** when entered by its baseline contrasts. -/
theorem finrank_circulationSpace_star :
    Module.finrank ℝ (circulationSpace starTail starHead) = 0 := by
  have h := finrank_circulationSpace_add_card starTail starHead comparisonGraph_star_connected
  simp only [Fintype.card_fin] at h
  omega

/-- **The three splits of one loop** with `y_ab = 1`, `y_ac = 3`, `y_bc = 0`: the estimates
`-2`, `2` and `-2`, all of absolute value `2`. -/
theorem inconsistencyEstimate_split_example :
    inconsistencyEstimate (fun _ : Unit => (1 : ℝ)) (fun _ => 3) (fun _ => 0) () = -2 ∧
      inconsistencyEstimate (fun _ : Unit => (3 : ℝ)) (fun _ => 1) (-fun _ => 0) () = 2 ∧
      inconsistencyEstimate (fun _ : Unit => (0 : ℝ)) (fun _ => 3) (fun _ => 1) () = -2 := by
  have h0 : inconsistencyEstimate (fun _ : Unit => (1 : ℝ)) (fun _ => 3) (fun _ => 0) () = -2 := by
    simp [inconsistencyEstimate, IndirectComparison.indirectEstimate]
    norm_num
  refine ⟨h0, ?_, ?_⟩
  · rw [inconsistencyEstimate_split_ac, Pi.neg_apply, h0, neg_neg]
  · rw [inconsistencyEstimate_split_bc, h0]

/-- Unit variances on five comparisons. -/
def fiveUnitVar : Fin 5 → ℝ := fun _ => 1

/-- **Two loops sharing an edge** under independent `N(β_i, 1)` estimates: covariance `1`. -/
theorem covariance_inconsistencyEstimate_shared_example (β : Fin 5 → ℝ) :
    cov[inconsistencyEstimate (fun x : Fin 5 → ℝ => x 0) (fun x => x 1) (fun x => x 2),
      inconsistencyEstimate (fun x : Fin 5 → ℝ => x 0) (fun x => x 3) (fun x => x 4);
        Measure.pi fun i => gaussianReal (((1 : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ β) i)
          (fiveUnitVar i).toNNReal] = 1 := by
  have hv : ∀ i, 0 < fiveUnitVar i := fun _ => one_pos
  have h := isLinearModel_pi_gaussian (1 : Matrix (Fin 5) (Fin 5) ℝ) hv
  have hvar : ∀ i, Var[fun x : Fin 5 → ℝ => x i; Measure.pi fun i =>
      gaussianReal (((1 : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ β) i) (fiveUnitVar i).toNNReal] =
        fiveUnitVar i := fun i => by
    have := h.isProbabilityMeasure β
    have := congrFun (congrFun (h.covMatrix_eq β) i) i
    change cov[fun x : Fin 5 → ℝ => x i, fun x => x i; _] = _ at this
    rw [covariance_self (h.memLp β i).aemeasurable] at this
    simpa using this
  have hunc : ∀ i j, i ≠ j → cov[fun x : Fin 5 → ℝ => x i, fun x => x j; Measure.pi fun i =>
      gaussianReal (((1 : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ β) i) (fiveUnitVar i).toNNReal] = 0 :=
    fun i j hij => by
      have := congrFun (congrFun (h.covMatrix_eq β) i) j
      change cov[fun x : Fin 5 → ℝ => x i, fun x => x j; _] = _ at this
      simpa [hij] using this
  have := h.isProbabilityMeasure β
  exact (covariance_inconsistencyEstimate_shared (h.memLp β) hvar hunc one_pos).1

/-- Unit variances in the triangle. -/
def triangleUnitVar : Fin 3 → ℝ := fun _ => 1

/-- **Back-calculation with unit variances** and `y = (1, 2, 0)`: the network variance is
`2/3 < 1`, and back-calculation gives the indirect estimate `2` and the indirect variance `2`. -/
theorem backCalc_example :
    1 / (1 / triangleUnitVar 0 + 1 / (triangleUnitVar 1 + triangleUnitVar 2)) = 2 / 3 ∧
      backCalcEstimate (glsEstimate triangleDesign (diagonal triangleUnitVar) ![1, 2, 0] 0)
          (2 / 3) 1 1 = 2 ∧ backCalcVariance (2 / 3) 1 = 2 := by
  have hv : ∀ i, 0 < triangleUnitVar i := fun _ => one_pos
  have hM : 1 / (1 / triangleUnitVar 0 + 1 / (triangleUnitVar 1 + triangleUnitVar 2)) = 2 / 3 := by
    norm_num [triangleUnitVar]
  have h := backCalc_triangle hv ![1, 2, 0]
  rw [hM] at h
  refine ⟨hM, ?_, ?_⟩
  · simpa [triangleUnitVar] using h.2.1
  · have h2 := h.2.2
    simp only [triangleUnitVar] at h2
    rw [h2]
    norm_num

/-- **A network variance above the direct variance**: `v_M = 2`, `v_D = 1` give the negative
value `-2`, not a variance. -/
theorem backCalcVariance_example :
    backCalcVariance 2 1 = -2 ∧ ¬ 0 < backCalcVariance 2 1 := by
  refine ⟨by norm_num [backCalcVariance], fun h => ?_⟩
  have := (backCalcVariance_pos_iff (by norm_num) (by norm_num)).1 h
  norm_num at this

/-- **Nesting in the triangle** with unit variances and `y = (1, 3, 0)`: the residual sum of
squares of the consistency model is that of the unrelated mean effects model plus a quadratic
form in the difference of their fitted values. -/
theorem networkQ_reducedDesign_triangle_example :
    networkQ (reducedDesign triangleTail triangleHead 0) 1 ![1, 3, 0] =
      networkQ (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 ![1, 3, 0] +
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ glsEstimate 1 1 ![1, 3, 0] -
            reducedDesign triangleTail triangleHead 0 *ᵥ
              glsEstimate (reducedDesign triangleTail triangleHead 0) 1 ![1, 3, 0]) ⬝ᵥ
          ((1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ *ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            glsEstimate 1 1 ![1, 3, 0] - reducedDesign triangleTail triangleHead 0 *ᵥ
              glsEstimate (reducedDesign triangleTail triangleHead 0) 1 ![1, 3, 0])) :=
  networkQ_reducedDesign_eq_add triangleTail triangleHead 0 PosDef.one ![1, 3, 0]

/-- **The two Q statistics in the triangle** with unit variances and `y = (1, 3, 0)`: the
unrelated mean effects model fits exactly, `Q = 0`, and the consistency model, with the fitted
basic parameters `(5/3, 7/3)`, has `Q = 4/3`. The loop inconsistency is `1 + 0 - 3 = -2`, and
`4/3 = (-2)² / 3`. -/
theorem networkQ_triangle_example :
    networkQ (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 ![1, 3, 0] = 0 ∧
      networkQ (reducedDesign triangleTail triangleHead 0) 1 ![1, 3, 0] = 4 / 3 := by
  have hI : glsEstimate (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 ![1, 3, 0] = ![1, 3, 0] :=
    glsEstimate_eq_of_normal (by simp) (by simp)
  refine ⟨by rw [networkQ, hI, glsObjective]; simp, ?_⟩
  have hM : reducedDesign triangleTail triangleHead 0 = triangleDesign *
      Matrix.of fun (i : Fin 2) (k : {k : Fin 3 // k ≠ 0}) =>
        if k.1 = i.succ then (1 : ℝ) else 0 := by
    ext e ⟨k, hk⟩
    fin_cases e <;> fin_cases k <;> first | exact (hk rfl).elim | simp [reducedDesign,
      incidenceMatrix, triangleTail, triangleHead, triangleDesign, Matrix.mul_apply,
      Fin.sum_univ_two]
  have hN : triangleDesign = reducedDesign triangleTail triangleHead 0 *
      Matrix.of fun (k : {k : Fin 3 // k ≠ 0}) (i : Fin 2) =>
        if k.1 = i.succ then (1 : ℝ) else 0 := by
    ext e i
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i.succ, Fin.succ_ne_zero i⟩]
    · fin_cases e <;> fin_cases i <;> simp [reducedDesign, incidenceMatrix, triangleTail,
        triangleHead, triangleDesign]
    · intro b _ hb
      rw [of_apply]
      split_ifs with h
      · exact absurd (Subtype.ext h) hb
      · rw [mul_zero]
    · simp
  rw [networkQ_eq_of_mul_of_mul PosDef.one
    ((reducedDesign_injective_iff _ _ 0).2 comparisonGraph_triangle_connected)
    triangleDesign_injective hM hN]
  have hβ : glsEstimate triangleDesign 1 ![1, 3, 0] = ![5 / 3, 7 / 3] := by
    refine glsEstimate_eq_of_normal (isUnit_gram_inv PosDef.one triangleDesign_injective) ?_
    funext k
    fin_cases k <;> simp [triangleDesign, mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [networkQ, hβ, glsObjective]
  simp [triangleDesign, mulVec, dotProduct, Fin.sum_univ_three]
  norm_num

/-- **Direct minus back-calculated** with unit variances and `y = (1, 3, 0)`: the difference is
the loop inconsistency estimate `1 - (3 - 0) = -2`. -/
theorem sub_backCalcEstimate_triangle_example :
    ![1, 3, 0] 0 - backCalcEstimate
        (glsEstimate triangleDesign (diagonal triangleUnitVar) ![(1 : ℝ), 3, 0] 0)
        (1 / (1 / triangleUnitVar 0 + 1 / (triangleUnitVar 1 + triangleUnitVar 2)))
        (![(1 : ℝ), 3, 0] 0) (triangleUnitVar 0) = -2 := by
  rw [sub_backCalcEstimate_triangle (v := triangleUnitVar) (fun _ => one_pos) ![1, 3, 0]]
  simp [inconsistencyEstimate, IndirectComparison.indirectEstimate]
  norm_num

end NetworkMetaAnalysis

end CausalInference
