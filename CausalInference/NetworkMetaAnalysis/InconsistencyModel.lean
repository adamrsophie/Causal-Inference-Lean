/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.NodeSplitting
public import CausalInference.NetworkMetaAnalysis.ComponentAdditivity

/-!
# Inconsistency in network meta-analysis: loops, repeated tests and back-calculation

* **Independent loops.** The circulations of a network of comparisons, the flows `c` with
  `Bᵀ c = 0` for the incidence matrix `B` (`circulationSpace`), form the cycle space. Its
  dimension plus `rank B` is the number of comparisons (`finrank_circulationSpace_add_rank`); for
  a connected network on `T` treatments it is `|E| - T + 1`
  (`finrank_circulationSpace_add_card`). This is the count of independent loops, the
  inconsistency degrees of freedom when every element of `E` is a distinct comparison, and the
  difference between the number of parameters of the unrelated mean effects model, one per
  comparison, and of the consistency model, `T - 1` basic parameters
  (`card_eq_rank_reducedDesign_add_finrank`). The consistency model is nested in the unrelated
  mean effects model: its design factors through the identity design
  (`networkQ_reducedDesign_eq_add`).
* **The split edge does not matter in one loop.** In a triangle, splitting any of the three
  comparisons gives the same inconsistency estimate up to sign
  (`inconsistencyEstimate_split_ac`, `inconsistencyEstimate_split_bc`).
* **Repeated tests are dependent.** For uncorrelated estimates, linear combinations have
  covariance `∑ a_i b_i v_i` (`covariance_sum_mul_sum_of_uncorrelated`); two loop
  inconsistency estimates that share the comparison `a → b` have covariance `v_ab`, which is
  positive (`covariance_inconsistencyEstimate_shared`).
* **Back-calculation.** From the network estimate `d_M` with variance `v_M` and the direct
  estimate `d_D` with variance `v_D`, the back-calculated indirect estimate is
  `(v_D d_M - v_M d_D) / (v_D - v_M)` with variance `(1/v_M - 1/v_D)⁻¹` (`backCalcEstimate`,
  `backCalcVariance`). The variance is positive exactly when `v_M < v_D`
  (`backCalcVariance_pos_iff`). In the triangle with independent estimates, the network
  estimate of the consistency model is the inverse variance pooling of the direct and indirect
  estimates, and back-calculation from it recovers the indirect estimate `y_ac - y_bc` and its
  variance `v_ac + v_bc` exactly (`backCalc_triangle`); hence the back-calculated and the node
  split inconsistency estimates coincide (`sub_backCalcEstimate_triangle`).

## Main definitions

* `circulationSpace`, `backCalcEstimate`, `backCalcVariance`.

## Main results

* `finrank_circulationSpace_add_rank`, `finrank_circulationSpace_add_card`,
  `card_eq_rank_reducedDesign_add_finrank`, `networkQ_reducedDesign_eq_add`.
* `inconsistencyEstimate_split_ac`, `inconsistencyEstimate_split_bc`.
* `covariance_sum_mul_sum_of_uncorrelated`, `covariance_inconsistencyEstimate_shared`.
* `backCalcVariance_pos_iff`, `backCalc_triangle`, `sub_backCalcEstimate_triangle`.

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

open Matrix MeasureTheory ProbabilityTheory

/-! ### Independent loops -/

section Loops

variable {E K : Type*} [Fintype E] [Fintype K] [DecidableEq K]

/-- The **circulations** of a network: the flows `c` on the comparisons with `Bᵀ c = 0`. -/
def circulationSpace (tail head : E → K) : Submodule ℝ (E → ℝ) :=
  LinearMap.ker (incidenceMatrix tail head)ᵀ.mulVecLin

/-- **The cycle space**: its dimension plus the rank of the incidence matrix is the number of
comparisons. -/
theorem finrank_circulationSpace_add_rank (tail head : E → K) :
    Module.finrank ℝ (circulationSpace tail head) + (incidenceMatrix tail head).rank =
      Fintype.card E := by
  have h := (incidenceMatrix tail head)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at h
  have hr : Module.finrank ℝ (LinearMap.range (incidenceMatrix tail head)ᵀ.mulVecLin) =
      (incidenceMatrix tail head).rank := by
    rw [← Matrix.rank_transpose]
    rfl
  rw [circulationSpace]
  omega

/-- **Independent loops of a connected network**: `|E| - T + 1`. -/
theorem finrank_circulationSpace_add_card (tail head : E → K)
    (hc : (comparisonGraph tail head).Connected) :
    Module.finrank ℝ (circulationSpace tail head) + Fintype.card K =
      Fintype.card E + 1 := by
  obtain ⟨r⟩ := hc.nonempty
  have h1 := (rank_reducedDesign_iff tail head r).2 hc
  rw [rank_reducedDesign] at h1
  have h2 := finrank_circulationSpace_add_rank tail head
  omega

/-- **Parameter counts**: the unrelated mean effects model has one parameter per comparison,
`|E| = rank X + dim(cycle space)` with `X` the consistency design. -/
theorem card_eq_rank_reducedDesign_add_finrank (tail head : E → K) (r : K) :
    Fintype.card E =
      (reducedDesign tail head r).rank + Module.finrank ℝ (circulationSpace tail head) := by
  rw [rank_reducedDesign, ← finrank_circulationSpace_add_rank tail head]
  ring

/-- **Nested models**: the consistency design factors through the identity design of the
unrelated mean effects model, so the generalized least squares objective of the consistency
model exceeds that of the unrelated mean effects model by a nonnegative quadratic form. -/
theorem networkQ_reducedDesign_eq_add (tail head : E → K) (r : K) [DecidableEq E]
    {V : Matrix E E ℝ} (hV : V.PosDef) (y : E → ℝ) :
    networkQ (reducedDesign tail head r) V y = networkQ (1 : Matrix E E ℝ) V y +
      ((1 : Matrix E E ℝ) *ᵥ glsEstimate 1 V y -
          reducedDesign tail head r *ᵥ glsEstimate (reducedDesign tail head r) V y) ⬝ᵥ
        (V⁻¹ *ᵥ ((1 : Matrix E E ℝ) *ᵥ glsEstimate 1 V y -
          reducedDesign tail head r *ᵥ glsEstimate (reducedDesign tail head r) V y)) :=
  networkQ_eq_add_of_mul hV (fun _ _ h => by simpa using h) (Matrix.one_mul _).symm y

end Loops

/-! ### The split edge in one loop -/

section Split

variable {Ω : Type*}

/-- **Splitting `a → c`** (direct `y_ac`, indirect `y_ab + y_bc`) gives `-ω̂`. -/
theorem inconsistencyEstimate_split_ac (yab yac ybc : Ω → ℝ) :
    inconsistencyEstimate yac yab (-ybc) = -inconsistencyEstimate yab yac ybc := by
  funext ω
  simp only [inconsistencyEstimate, IndirectComparison.indirectEstimate, Pi.neg_apply]
  ring

/-- **Splitting `b → c`** (direct `y_bc`, indirect `y_ac - y_ab`) gives `ω̂`. -/
theorem inconsistencyEstimate_split_bc (yab yac ybc : Ω → ℝ) :
    inconsistencyEstimate ybc yac yab = inconsistencyEstimate yab yac ybc := by
  funext ω
  simp only [inconsistencyEstimate, IndirectComparison.indirectEstimate]
  ring

end Split

/-! ### Dependence of repeated tests -/

section Repeated

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {n : Type*}
  [Fintype n]

/-- **Covariance of linear combinations of uncorrelated estimates**:
`cov[∑ a_i Y_i, ∑ b_i Y_i] = ∑ a_i b_i v_i`. -/
theorem covariance_sum_mul_sum_of_uncorrelated {Y : n → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P)
    {v : n → ℝ} (hvar : ∀ i, Var[Y i; P] = v i) (hunc : ∀ i j, i ≠ j → cov[Y i, Y j; P] = 0)
    (a b : n → ℝ) :
    cov[fun ω => ∑ i, a i * Y i ω, fun ω => ∑ i, b i * Y i ω; P] = ∑ i, a i * b i * v i := by
  classical
  have hcv : ∀ i j, cov[Y i, Y j; P] = if i = j then v i else 0 := fun i j => by
    by_cases h : i = j
    · subst h; rw [covariance_self (hY i).aestronglyMeasurable.aemeasurable, hvar]; simp
    · rw [hunc i j h]; simp [h]
  rw [covariance_fun_sum_fun_sum (X := fun i ω => a i * Y i ω)
    (Y := fun i ω => b i * Y i ω) (fun i => (hY i).const_mul _) (fun i => (hY i).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hcv]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- **Two loops sharing an edge.** With uncorrelated estimates on the comparisons
`a → b, a → c, b → c, a → d, b → d` (indices `0, …, 4`), the inconsistency estimates of the loops
`a b c` and `a b d` have covariance `v_ab > 0`: the two tests are dependent. -/
theorem covariance_inconsistencyEstimate_shared {Y : Fin 5 → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P)
    {v : Fin 5 → ℝ} (hvar : ∀ i, Var[Y i; P] = v i) (hunc : ∀ i j, i ≠ j → cov[Y i, Y j; P] = 0)
    (hv : 0 < v 0) :
    cov[inconsistencyEstimate (Y 0) (Y 1) (Y 2), inconsistencyEstimate (Y 0) (Y 3) (Y 4); P] =
      v 0 ∧ 0 < cov[inconsistencyEstimate (Y 0) (Y 1) (Y 2),
        inconsistencyEstimate (Y 0) (Y 3) (Y 4); P] := by
  have h1 : inconsistencyEstimate (Y 0) (Y 1) (Y 2) =
      fun ω => ∑ i, ![1, -1, 1, 0, 0] i * Y i ω := by
    funext ω
    simp [inconsistencyEstimate, IndirectComparison.indirectEstimate, Fin.sum_univ_five]
    ring
  have h2 : inconsistencyEstimate (Y 0) (Y 3) (Y 4) =
      fun ω => ∑ i, ![1, 0, 0, -1, 1] i * Y i ω := by
    funext ω
    simp [inconsistencyEstimate, IndirectComparison.indirectEstimate, Fin.sum_univ_five]
    ring
  have h : cov[inconsistencyEstimate (Y 0) (Y 1) (Y 2),
      inconsistencyEstimate (Y 0) (Y 3) (Y 4); P] = v 0 := by
    rw [h1, h2, covariance_sum_mul_sum_of_uncorrelated hY hvar hunc]
    simp [Fin.sum_univ_five]
  exact ⟨h, h ▸ hv⟩

end Repeated

/-! ### Back-calculation -/

/-- The **back-calculated indirect estimate** from the network estimate `d_M` (variance `v_M`)
and the direct estimate `d_D` (variance `v_D`). -/
noncomputable def backCalcEstimate (dM vM dD vD : ℝ) : ℝ := (vD * dM - vM * dD) / (vD - vM)

/-- The **back-calculated indirect variance** `(1/v_M - 1/v_D)⁻¹`. -/
noncomputable def backCalcVariance (vM vD : ℝ) : ℝ := (vM⁻¹ - vD⁻¹)⁻¹

/-- **The back-calculated variance is positive exactly when the network variance is below the
direct variance.** -/
theorem backCalcVariance_pos_iff {vM vD : ℝ} (hM : 0 < vM) (hD : 0 < vD) :
    0 < backCalcVariance vM vD ↔ vM < vD := by
  rw [backCalcVariance, inv_pos, sub_pos, inv_lt_inv₀ hD hM]

/-- **Back-calculation in the triangle recovers the indirect evidence.** With variances
`v > 0`, `v_M = 1 / (1/v_ab + 1/(v_ac + v_bc))` satisfies `v_M < v_ab`, and back-calculation from
the network estimate of `d_ab` (generalized least squares in the consistency model) with `v_M`
and the direct estimate `y_ab` gives the indirect estimate `y_ac - y_bc` and the indirect variance
`v_ac + v_bc`. Under a linear model `v_M` is the variance of the network estimate
(`triangle_pooling`). -/
theorem backCalc_triangle {v : Fin 3 → ℝ} (hv : ∀ i, 0 < v i) (y : Fin 3 → ℝ) :
    1 / (1 / v 0 + 1 / (v 1 + v 2)) < v 0 ∧
      backCalcEstimate (glsEstimate triangleDesign (diagonal v) y 0)
          (1 / (1 / v 0 + 1 / (v 1 + v 2))) (y 0) (v 0) = y 1 - y 2 ∧
      backCalcVariance (1 / (1 / v 0 + 1 / (v 1 + v 2))) (v 0) = v 1 + v 2 := by
  have hv0 := hv 0
  have hv1 := hv 1
  have hv2 := hv 2
  have hs : 0 < v 1 + v 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    have : 0 < v 0 * (1 / (v 1 + v 2)) := by positivity
    nlinarith [show v 0 * (1 / v 0) = 1 from mul_one_div_cancel hv0.ne']
  · rw [(triangle_glsEstimate hv y).1, ivwEstimate_two hv0 hs, backCalcEstimate]
    have hden : v 0 - 1 / (1 / v 0 + 1 / (v 1 + v 2)) = v 0 ^ 2 / (v 0 + (v 1 + v 2)) := by
      field_simp
      ring
    rw [hden]
    field_simp
    ring
  · rw [backCalcVariance, one_div, inv_inv, one_div, one_div, add_sub_cancel_left, inv_inv]

/-- **Back-calculation and node splitting agree**: the direct estimate minus the back-calculated
indirect estimate is the node split inconsistency estimate `y_ab - (y_ac - y_bc)`. -/
theorem sub_backCalcEstimate_triangle {v : Fin 3 → ℝ} (hv : ∀ i, 0 < v i) (y : Fin 3 → ℝ) :
    y 0 - backCalcEstimate (glsEstimate triangleDesign (diagonal v) y 0)
        (1 / (1 / v 0 + 1 / (v 1 + v 2))) (y 0) (v 0) =
      inconsistencyEstimate (fun _ : Unit => y 0) (fun _ => y 1) (fun _ => y 2) () := by
  rw [(backCalc_triangle hv y).2.1]
  simp [inconsistencyEstimate, IndirectComparison.indirectEstimate]

end NetworkMetaAnalysis

end CausalInference
