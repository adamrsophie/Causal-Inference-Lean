/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.ConfidenceProfile

/-!
# The confidence profile method: instances

Numerical instances of the results of `MetaAnalysis.ConfidenceProfile`.

## Main definitions

* `profileCoef`, `profileVar`, `profileEst`, `twoPointPrior`, `twoPointLik`.

## Main results

* `dilute_example`: with `20%` dilution the observed difference is `0.8 ε`, and it identifies
  `ε`; with complete dilution it does not.
* `biasPrecision_example`, `posterior_biasedNormalLik_example`: an unbiased experiment
  `x₁ = 1/10` with variance `1/100` and an experiment diluted by `20%`, `x₂ = 1/20` with variance
  `1/50`, give the precision `132`, the combined estimate `1/11` and the posterior
  `N(1/11, 1/132)`.
* `normalizedPosterior_normalizedPosterior_example`: two updates of a prior on two points.
* `normalizedPosterior_const_example`, `map_normalizedPosterior_comp_example`,
  `chainSurvival_injective_example`.
* `normalizedPosterior_prod_example`, `biasPrecision_pos_iff_example`.

## References

* D. M. Eddy, V. Hasselblad and R. Shachter, *An introduction to a Bayesian method for
  meta-analysis: the confidence profile method*, Medical Decision Making 10 (1990) 15 to 23.
-/

@[expose] public section

namespace CausalInference

namespace MetaAnalysis

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- **Dilution by `20%`**: the observed difference is `0.8 ε`, it determines `ε`, and complete
dilution does not. -/
theorem dilute_example :
    (∀ θt θc : ℝ, dilute (1 / 5) θt θc - θc = 4 / 5 * (θt - θc)) ∧
      Function.Injective (fun θt => dilute (1 / 5) θt (1 / 2) - 1 / 2) ∧
      ¬ Function.Injective (fun θt => dilute 1 θt (1 / 2) - 1 / 2) := by
  refine ⟨fun θt θc => by rw [dilute_sub]; norm_num, (dilute_injective_iff _ _).2 (by norm_num),
    fun h => ((dilute_injective_iff _ _).1 h) rfl⟩

/-- The two experiments: an unbiased one and one diluted by `20%`. -/
noncomputable def profileCoef : Fin 2 → ℝ := ![1, 4 / 5]

/-- Their variances. -/
noncomputable def profileVar : Fin 2 → ℝ := ![1 / 100, 1 / 50]

/-- Their estimates. -/
noncomputable def profileEst : Fin 2 → ℝ := ![1 / 10, 1 / 20]

theorem profileVar_pos (k : Fin 2) : 0 < profileVar k := by
  fin_cases k <;> simp [profileVar]

/-- The precision `100 + (16/25) 50 = 132` and the combined estimate
`(10 + (4/5)(1/20) 50) / 132 = 12/132 = 1/11`. -/
theorem biasPrecision_example :
    biasPrecision profileCoef profileVar = 132 ∧
      biasMean profileCoef profileVar profileEst = 1 / 11 := by
  have hP : biasPrecision profileCoef profileVar = 132 := by
    simp [biasPrecision, profileCoef, profileVar, Fin.sum_univ_two]
    norm_num
  refine ⟨hP, ?_⟩
  rw [biasMean, hP]
  simp [profileCoef, profileVar, profileEst, Fin.sum_univ_two]
  norm_num

/-- **The combined posterior** of the two experiments under the flat prior is `N(1/11, 1/132)`. -/
theorem posterior_biasedNormalLik_example :
    normalizedPosterior volume
        (fun ε => ENNReal.ofReal (biasedNormalLik profileCoef profileVar profileEst ε)) =
      gaussianReal (1 / 11) (1 / 132 : ℝ).toNNReal := by
  have hP : 0 < biasPrecision profileCoef profileVar := by
    rw [biasPrecision_example.1]; norm_num
  rw [(posterior_biasedNormalLik profileVar_pos hP profileEst).2.2, biasPrecision_example.1,
    biasPrecision_example.2]

/-- The prior putting mass `1/2` on each of two points. -/
noncomputable def twoPointPrior : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

/-- The likelihood `2` at `true` and `1` at `false`. -/
def twoPointLik : Bool → ℝ≥0∞ := fun b => if b then 2 else 1

theorem lintegral_twoPointLik : ∫⁻ b, twoPointLik b ∂twoPointPrior = 3 / 2 := by
  rw [twoPointPrior, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac,
    lintegral_dirac]
  simp only [twoPointLik, ite_true, Bool.false_eq_true, ite_false]
  rw [show (2 : ℝ≥0∞) + 1 = 3 by norm_num, smul_eq_mul, ENNReal.div_eq_inv_mul, mul_one,
    ENNReal.div_eq_inv_mul, mul_comm]

/-- **Two updates equal one update by the product**: on a two point prior, two experiments with
the likelihood `(2, 1)` give the posterior of the likelihood `(4, 1)`, whose marginal likelihood
is `(4 + 1) / 2 = 5/2`. -/
theorem normalizedPosterior_normalizedPosterior_example :
    normalizedPosterior (normalizedPosterior twoPointPrior twoPointLik) twoPointLik =
      normalizedPosterior twoPointPrior (fun b => twoPointLik b * twoPointLik b) ∧
      ∫⁻ b, twoPointLik b * twoPointLik b ∂twoPointPrior = 5 / 2 := by
  refine ⟨?_, ?_⟩
  · refine normalizedPosterior_normalizedPosterior (measurable_of_finite _)
      (measurable_of_finite _) ?_ ?_ <;> rw [lintegral_twoPointLik]
    · norm_num
    · exact ENNReal.div_ne_top (by norm_num) (by norm_num)
  · rw [twoPointPrior, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac,
      lintegral_dirac]
    simp only [twoPointLik, ite_true, Bool.false_eq_true, ite_false]
    rw [show (2 : ℝ≥0∞) * 2 + 1 * 1 = 5 by norm_num, smul_eq_mul, ENNReal.div_eq_inv_mul,
      mul_one, ENNReal.div_eq_inv_mul, mul_comm]

/-- **Complete dilution**: a constant likelihood `2` leaves the standard normal prior unchanged. -/
theorem normalizedPosterior_const_example :
    normalizedPosterior (gaussianReal 0 1) (fun _ => (2 : ℝ≥0∞)) = gaussianReal 0 1 :=
  normalizedPosterior_const _ (by norm_num) (by norm_num)

/-- **Reparametrization by `20%` dilution**: the posterior of `0.8 ε` under a standard normal
prior on `ε` and a normal likelihood of `0.8 ε` is the image posterior, and the image prior is
`N(0, 16/25)`. -/
theorem map_normalizedPosterior_comp_example :
    (normalizedPosterior (gaussianReal 0 1)
        ((gaussianPDF (1 / 10) (1 / 100 : ℝ).toNNReal) ∘ fun ε => 4 / 5 * ε)).map
        (fun ε => 4 / 5 * ε) =
      normalizedPosterior ((gaussianReal 0 1).map fun ε => 4 / 5 * ε)
        (gaussianPDF (1 / 10) (1 / 100 : ℝ).toNNReal) ∧
      (gaussianReal 0 1).map (fun ε => 4 / 5 * ε) = gaussianReal 0 (16 / 25 : ℝ).toNNReal := by
  refine ⟨map_normalizedPosterior_comp (measurable_const.mul measurable_id)
    (measurable_gaussianPDF _ _), ?_⟩
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  norm_num

/-- **A chain identifies the intermediate probability** when survival is `0.9` with and `0.6`
without reperfusion, where the predicted survival is `0.6 + 0.3 r`, and does not when both are
`0.9`. -/
theorem chainSurvival_injective_example :
    (∀ r, NetworkMetaAnalysis.EvidenceChain.chainSurvival r (9 / 10) (6 / 10) =
      6 / 10 + 3 / 10 * r) ∧
      Function.Injective (fun r => NetworkMetaAnalysis.EvidenceChain.chainSurvival r (9 / 10)
        (6 / 10)) ∧
      ¬ Function.Injective (fun r => NetworkMetaAnalysis.EvidenceChain.chainSurvival r (9 / 10)
        (9 / 10)) :=
  ⟨fun r => by simp only [NetworkMetaAnalysis.EvidenceChain.chainSurvival]; ring,
    (chainSurvival_injective_iff _ _).2 (by norm_num),
    fun h => ((chainSurvival_injective_iff _ _).1 h) rfl⟩

/-- **Sequential updating as one product**: two experiments with the likelihood `(2, 1)` on the
two point prior, written as the recursion of `normalizedPosterior_prod` with `n = 1`; the product
likelihood is `(4, 1)`. -/
theorem normalizedPosterior_prod_example :
    (Nat.rec (normalizedPosterior twoPointPrior twoPointLik)
        (fun j ν => normalizedPosterior ν ((fun _ : ℕ => twoPointLik) (j + 1))) 1 : Measure Bool) =
      normalizedPosterior twoPointPrior (fun b =>
        ∏ k ∈ Finset.range 2, (fun _ : ℕ => twoPointLik) k b) ∧
      ∀ b, ∏ k ∈ Finset.range 2, (fun _ : ℕ => twoPointLik) k b = if b then 4 else 1 := by
  refine ⟨?_, fun b => ?_⟩
  swap
  · cases b <;> simp [twoPointLik]
    norm_num
  refine normalizedPosterior_prod (fun _ => twoPointLik) (fun _ => measurable_of_finite _) 1
    (fun j hj => ?_) (fun j hj => ?_) <;>
  · obtain rfl : j = 0 := by omega
    simp only [zero_add, Finset.prod_range_one]
    rw [lintegral_twoPointLik]
    first
    | exact ENNReal.div_ne_top (by norm_num) (by norm_num)
    | norm_num

/-- **Positive precision**: with the coefficients `(4/5, 0)` the precision is `64 > 0`, since the
first coefficient is nonzero; with `(0, 0)` it is `0`. -/
theorem biasPrecision_pos_iff_example :
    biasPrecision ![4 / 5, 0] profileVar = 64 ∧ biasPrecision ![0, 0] profileVar = 0 ∧
      0 < biasPrecision ![4 / 5, 0] profileVar ∧ ¬ 0 < biasPrecision ![0, 0] profileVar := by
  have hv : ∀ k, 0 < profileVar k := fun k => by fin_cases k <;> norm_num [profileVar]
  refine ⟨by norm_num [biasPrecision, profileVar, Fin.sum_univ_two],
    by simp [biasPrecision], (biasPrecision_pos_iff hv).2 ⟨0, by norm_num⟩, fun h => ?_⟩
  obtain ⟨k, hk⟩ := (biasPrecision_pos_iff hv).1 h
  fin_cases k <;> simp at hk

end MetaAnalysis

end CausalInference
