/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ComponentHierarchy

/-!
# The P-score as a probability under a normal law

Let `x ~ N(θ, V)` on the treatments `T`, with `V` positive semidefinite, and let
`σ_ij = √(V_ii + V_jj - V_ij - V_ji)` (`pairwiseSE`).

* **The pairwise difference.** `x_i - x_j ~ N(θ_i - θ_j, σ_ij²)`
  (`multivariateGaussian_map_sub_eval`).
* **The Gaussian step.** If `σ_ij > 0`, then `P(x_j < x_i) = Φ((θ_i - θ_j) / σ_ij)`
  (`measureReal_lt_multivariateGaussian`).
* **The P-score as a mean of probabilities.** With at least two treatments and `σ_ij > 0` for
  every `j ≠ i`, the P-score of `i` is `(∑_{j ≠ i} P(x_j < x_i)) / (|T| - 1)`, the mean over the
  `|T| - 1` other treatments (`pScore_eq_sum_measureReal`, `card_sub_one_mul_pScore`), and the
  SUCRA of the expected rank of `i` under `N(θ, V)` (`pScore_eq_sucra_integral_hierarchyRank`).
* **Guarded values.** `σ_ij = 0` exactly when `V_ii + V_jj - V_ij - V_ji ≤ 0`
  (`pairwiseSE_eq_zero_iff`); the term of `j` in the P-score is then `Φ(0) = 1 / 2`
  (`cdf_div_pairwiseSE_of_eq_zero`). With one treatment the P-score and the SUCRA are `0`
  (`pScore_of_card_eq_one`, `sucra_one`).
* **The degenerate case.** If `σ_ij = 0`, the law of `x_i - x_j` has variance `0` and
  `P(x_j < x_i)` is `1` when `θ_j < θ_i` and `0` otherwise, ties included
  (`measureReal_lt_multivariateGaussian_of_pairwiseSE_eq_zero`). For `V = 0` on two treatments
  with `θ = (1, 0)` the P-score of the first is `1 / 2` while the probability is `1`
  (`pScore_ne_measureReal_of_zero`).

## Main results

* `multivariateGaussian_map_sub_eval`, `measureReal_lt_multivariateGaussian`.
* `pScore_eq_sum_measureReal`, `pScore_eq_sucra_integral_hierarchyRank`,
  `card_sub_one_mul_pScore`, `sum_cdf_eq_sum_measureReal`, `card_sub_one_ne_zero`.
* `pairwiseSE_eq_zero_iff`, `cdf_div_pairwiseSE_of_eq_zero`, `pScore_of_card_eq_one`, `sucra_one`.
* `measureReal_lt_multivariateGaussian_of_pairwiseSE_eq_zero`, `pScore_ne_measureReal_of_zero`.

## References

* G. Rücker and G. Schwarzer, *Ranking treatments in frequentist network meta-analysis works
  without resampling methods*, BMC Medical Research Methodology 15 (2015).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory BiasAnalysis.Distributions

variable {T : Type*} [Fintype T] [DecidableEq T]

/-! ### The pairwise difference of a Gaussian vector -/

/-- **The law of a pairwise difference**: if `x ~ N(θ, V)` with `V` positive semidefinite, then
`x_i - x_j ~ N(θ_i - θ_j, V_ii + V_jj - V_ij - V_ji)`. -/
theorem multivariateGaussian_map_sub_eval {V : Matrix T T ℝ} (hV : V.PosSemidef) (θ : T → ℝ)
    (i j : T) :
    (multivariateGaussian (WithLp.toLp 2 θ) V).map (fun x => x i - x j) =
      gaussianReal (θ i - θ j) (V i i + V j j - V i j - V j i).toNNReal := by
  have hsym : V j i = V i j := by
    have := congrFun (congrFun hV.isHermitian.eq i) j
    simpa [conjTranspose_apply] using this
  have hmean : ∀ k, ∫ x, x k ∂(multivariateGaussian (WithLp.toLp 2 θ) V) = θ k := fun k => by
    have h := (measurePreserving_eval_multivariateGaussian
      (μ := WithLp.toLp 2 θ) hV (i := k)).map_eq
    calc ∫ x, x k ∂(multivariateGaussian (WithLp.toLp 2 θ) V)
        = ∫ y, y ∂((multivariateGaussian (WithLp.toLp 2 θ) V).map (fun x => x k)) :=
          (integral_map (by fun_prop) aestronglyMeasurable_id).symm
      _ = θ k := by rw [h, integral_id_gaussianReal]
  have hL : (fun x : EuclideanSpace ℝ T => x i - x j) =
      ⇑(EuclideanSpace.proj i - EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ T)) := by
    ext x; simp
  have hm : ∀ k, MemLp (fun x : EuclideanSpace ℝ T => x k) 2
      (multivariateGaussian (WithLp.toLp 2 θ) V) := fun k =>
    IsGaussian.memLp_dual _ (EuclideanSpace.proj k) 2 (by simp)
  rw [hL, IsGaussian.map_eq_gaussianReal, ← hL, variance_fun_sub (hm i) (hm j),
    variance_eval_multivariateGaussian hV, variance_eval_multivariateGaussian hV,
    covariance_eval_multivariateGaussian hV,
    integral_sub ((hm i).integrable one_le_two) ((hm j).integrable one_le_two), hmean, hmean,
    hsym]
  congr 2
  ring

/-- `P(x_j < x_i)` is the probability that the difference `x_i - x_j` is positive. -/
theorem measureReal_lt_eq_map {V : Matrix T T ℝ} (θ : T → ℝ) (i j : T) :
    (multivariateGaussian (WithLp.toLp 2 θ) V).real {x | x j < x i} =
      ((multivariateGaussian (WithLp.toLp 2 θ) V).map (fun x => x i - x j)).real
        (Set.Ioi 0) := by
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  congr 1
  ext x
  simp [sub_pos]

/-- **The Gaussian step of the P-score**: if `x ~ N(θ, V)` with `V` positive semidefinite and
`σ_ij > 0`, then `P(x_j < x_i) = Φ((θ_i - θ_j) / σ_ij)`. -/
theorem measureReal_lt_multivariateGaussian {V : Matrix T T ℝ} (hV : V.PosSemidef) (θ : T → ℝ)
    {i j : T} (hσ : 0 < pairwiseSE V i j) :
    (multivariateGaussian (WithLp.toLp 2 θ) V).real {x | x j < x i} =
      cdf (gaussianReal 0 1) ((θ i - θ j) / pairwiseSE V i j) := by
  set σ := pairwiseSE V i j
  set m := θ i - θ j
  have hin : 0 < V i i + V j j - V i j - V j i := Real.sqrt_pos.1 hσ
  have hv : (((V i i + V j j - V i j - V j i).toNNReal : NNReal) : ℝ) = σ ^ 2 := by
    rw [Real.coe_toNNReal _ hin.le]
    exact (Real.sq_sqrt hin.le).symm
  have haff := cdf_gaussianReal_affine m hσ hv (-(m / σ))
  rw [show m + σ * -(m / σ) = 0 by field_simp; ring, cdf_stdNormal_neg] at haff
  rw [measureReal_lt_eq_map, multivariateGaussian_map_sub_eval hV, ← Set.compl_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, haff]
  ring

/-- **The degenerate case**: if `σ_ij = 0`, then `P(x_j < x_i)` is `1` when `θ_j < θ_i` and `0`
otherwise, ties included. -/
theorem measureReal_lt_multivariateGaussian_of_pairwiseSE_eq_zero {V : Matrix T T ℝ}
    (hV : V.PosSemidef) (θ : T → ℝ) {i j : T} (hσ : pairwiseSE V i j = 0) :
    (multivariateGaussian (WithLp.toLp 2 θ) V).real {x | x j < x i} =
      if θ j < θ i then 1 else 0 := by
  have hin : V i i + V j j - V i j - V j i ≤ 0 := Real.sqrt_eq_zero'.1 hσ
  rw [measureReal_lt_eq_map, multivariateGaussian_map_sub_eval hV, Real.toNNReal_of_nonpos hin,
    gaussianReal_zero_var]
  by_cases h : θ j < θ i
  · simp only [h, ↓reduceIte]
    rw [measureReal_def, Measure.dirac_apply_of_mem (by simpa [sub_pos] using h)]
    rfl
  · simp only [h, ↓reduceIte]
    rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi,
      Set.indicator_of_notMem (by simpa [sub_pos] using h)]
    rfl

/-! ### The P-score -/

omit [DecidableEq T] in
/-- `|T| - 1 ≠ 0` with at least two treatments. -/
theorem card_sub_one_ne_zero (hT : 2 ≤ Fintype.card T) : ((Fintype.card T : ℝ) - 1) ≠ 0 := by
  have : (2 : ℝ) ≤ Fintype.card T := by exact_mod_cast hT
  linarith

/-- The P-score terms are the probabilities when every `σ_ij` with `j ≠ i` is positive. -/
theorem sum_cdf_eq_sum_measureReal {V : Matrix T T ℝ} (hV : V.PosSemidef) (θ : T → ℝ) {i : T}
    (hσ : ∀ j, j ≠ i → 0 < pairwiseSE V i j) :
    ∑ j ∈ Finset.univ.erase i, cdf (gaussianReal 0 1) ((θ i - θ j) / pairwiseSE V i j) =
      ∑ j ∈ Finset.univ.erase i,
        (multivariateGaussian (WithLp.toLp 2 θ) V).real {x | x j < x i} :=
  Finset.sum_congr rfl fun j hj =>
    (measureReal_lt_multivariateGaussian hV θ (hσ j (Finset.ne_of_mem_erase hj))).symm

/-- **The P-score as a mean of probabilities under the normal law**: with at least two
treatments and `σ_ij > 0` for every `j ≠ i`, `|T| - 1 ≠ 0` and the P-score of `i` is
`(∑_{j ≠ i} P(x_j < x_i)) / (|T| - 1)` under `x ~ N(θ, V)`. -/
theorem pScore_eq_sum_measureReal {V : Matrix T T ℝ} (hV : V.PosSemidef) (θ : T → ℝ) {i : T}
    (hσ : ∀ j, j ≠ i → 0 < pairwiseSE V i j) (hT : 2 ≤ Fintype.card T) :
    ((Fintype.card T : ℝ) - 1) ≠ 0 ∧
      pScore θ V i = (∑ j ∈ Finset.univ.erase i,
        (multivariateGaussian (WithLp.toLp 2 θ) V).real {x | x j < x i}) /
          (Fintype.card T - 1) := by
  refine ⟨card_sub_one_ne_zero hT, ?_⟩
  rw [pScore, sum_cdf_eq_sum_measureReal hV θ hσ]

/-- **The P-score is the SUCRA of the expected rank under the normal law**: with at least two
treatments and `σ_ij > 0` for every `j ≠ i`, `|T| - 1 ≠ 0` and the P-score of `i` is
`SUCRA(E rank(i)) = (|T| - E rank(i)) / (|T| - 1)` for `x ~ N(θ, V)`. -/
theorem pScore_eq_sucra_integral_hierarchyRank {V : Matrix T T ℝ} (hV : V.PosSemidef)
    (θ : T → ℝ) {i : T} (hσ : ∀ j, j ≠ i → 0 < pairwiseSE V i j) (hT : 2 ≤ Fintype.card T) :
    ((Fintype.card T : ℝ) - 1) ≠ 0 ∧
      pScore θ V i = sucra (Fintype.card T)
        (∫ x, hierarchyRank (fun k => x k) i ∂(multivariateGaussian (WithLp.toLp 2 θ) V)) := by
  refine ⟨card_sub_one_ne_zero hT, ?_⟩
  rw [integral_hierarchyRank_eq_expectedRank _ (fun j => by fun_prop) i, sucra_expectedRank,
    (pScore_eq_sum_measureReal hV θ hσ hT).2]

/-- **The P-score is the mean over the other treatments**: with at least two treatments and
`σ_ij > 0` for every `j ≠ i`, `(|T| - 1) · P-score(i) = ∑_{j ≠ i} P(x_j < x_i)` with
`|T| - 1 ≠ 0`. -/
theorem card_sub_one_mul_pScore {V : Matrix T T ℝ} (hV : V.PosSemidef) (θ : T → ℝ) {i : T}
    (hσ : ∀ j, j ≠ i → 0 < pairwiseSE V i j) (hT : 2 ≤ Fintype.card T) :
    ((Fintype.card T : ℝ) - 1) * pScore θ V i = ∑ j ∈ Finset.univ.erase i,
      (multivariateGaussian (WithLp.toLp 2 θ) V).real {x | x j < x i} := by
  obtain ⟨hne, h⟩ := pScore_eq_sum_measureReal hV θ hσ hT
  rw [h, mul_div_cancel₀ _ hne]

/-! ### Guarded values -/

omit [Fintype T] [DecidableEq T] in
/-- `σ_ij = 0` exactly when `V_ii + V_jj - V_ij - V_ji ≤ 0`. -/
theorem pairwiseSE_eq_zero_iff (V : Matrix T T ℝ) (i j : T) :
    pairwiseSE V i j = 0 ↔ V i i + V j j - V i j - V j i ≤ 0 :=
  Real.sqrt_eq_zero'

omit [Fintype T] [DecidableEq T] in
/-- **The guarded term of the P-score**: if `σ_ij = 0`, the term of `j` is `Φ(0) = 1 / 2`. -/
theorem cdf_div_pairwiseSE_of_eq_zero (θ : T → ℝ) {V : Matrix T T ℝ} {i j : T}
    (h : pairwiseSE V i j = 0) :
    cdf (gaussianReal 0 1) ((θ i - θ j) / pairwiseSE V i j) = 1 / 2 := by
  rw [h, div_zero, cdf_stdNormal_zero]

/-- **The P-score with one treatment** is `0`. -/
theorem pScore_of_card_eq_one (θ : T → ℝ) (V : Matrix T T ℝ) (i : T)
    (hT : Fintype.card T = 1) : pScore θ V i = 0 := by
  rw [pScore, hT, Nat.cast_one, sub_self, div_zero]

/-- **The SUCRA with one treatment** is `0`. -/
theorem sucra_one (e : ℝ) : sucra 1 e = 0 := by
  rw [sucra, Nat.cast_one, sub_self, div_zero]

/-- **The guarded P-score is not the probability in the degenerate case**: for two treatments,
`V = 0` and `θ = (1, 0)`, the P-score of the first treatment is `1 / 2`, while under
`x ~ N(θ, 0)` the probability that it beats the second is `1`. -/
theorem pScore_ne_measureReal_of_zero :
    pScore ![1, 0] (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 = 1 / 2 ∧
      (multivariateGaussian (WithLp.toLp 2 ![(1 : ℝ), 0]) (0 : Matrix (Fin 2) (Fin 2) ℝ)).real
        {x | x 1 < x 0} = 1 := by
  have hσ : pairwiseSE (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by simp [pairwiseSE]
  constructor
  · have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [pScore, herase, Finset.sum_singleton, cdf_div_pairwiseSE_of_eq_zero _ hσ]
    norm_num
  · rw [measureReal_lt_multivariateGaussian_of_pairwiseSE_eq_zero PosSemidef.zero _ hσ]
    norm_num

end NetworkMetaAnalysis

end CausalInference
