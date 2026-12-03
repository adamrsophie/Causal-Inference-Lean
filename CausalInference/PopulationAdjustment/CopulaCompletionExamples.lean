/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.CopulaCompletionConcordance
public import CausalInference.PopulationAdjustment.CopulaExamples

/-!
# Examples: concordance of the FGM law and reflections of copulas

Concrete instances of the results on Kendall's tau, Spearman's rho and the reflections of a
copula, all at the Farlie-Gumbel-Morgenstern parameter `θ = 1/2`.

* Kendall's tau of the FGM law is `1/9` and Spearman's rho is `1/6`, with ratio `3/2`; the
  population Kendall's tau of the law is `1/9` and the rank correlation of its coordinates is `1/6`.
* Negating the first coordinate, the second, or both gives `-1/9, -1/9, 1/9` for Kendall's tau and
  `-1/6, -1/6, 1/6` for Spearman's rho; `exp` on both coordinates leaves `1/9` and `1/6`.
* The law with standard exponential margins and the FGM copula has the same coefficients `1/9`
  and `1/6` as the FGM law with uniform margins: they share the copula.
* The survival copula of the FGM copula is the FGM copula itself, and its second reflection is the
  FGM copula with parameter `-θ`. For the law with exponential margins, the joint distribution
  function of `(X, -Y)` at `(log 2, -log 2)` is `7/32` and that of `(-X, -Y)` at
  `(-log 2, -log 2)` is `9/32`.

## References

* R. B. Nelsen (2006), *An Introduction to Copulas*, second edition, Springer.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Set Filter BiasAnalysis.Distributions
  BiasAnalysis.IndirectComparisonBias
open scoped ENNReal

/-! ### The coefficients of the FGM law -/

lemma half_mem_Icc_neg_one_one : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-- **The FGM law at `θ = 1/2`**: Kendall's tau `1/9`, Spearman's rho `1/6`, ratio `3/2`. -/
theorem fgmLaw_half_coefficients :
    kendallTau (fgmLaw (1 / 2)) = 1 / 9 ∧ spearmanRho (fgmLaw (1 / 2)) = 1 / 6 ∧
      spearmanRho (fgmLaw (1 / 2)) / kendallTau (fgmLaw (1 / 2)) = 3 / 2 := by
  refine ⟨?_, ?_, (spearmanRho_div_kendallTau_fgmLaw half_mem_Icc_neg_one_one).2 (by norm_num)⟩
  · rw [kendallTau_fgmLaw half_mem_Icc_neg_one_one]; norm_num
  · rw [spearmanRho_fgmLaw half_mem_Icc_neg_one_one]; norm_num

/-- The population coefficients of the FGM law at `θ = 1/2`: concordance minus discordance `1/9`
and rank correlation `1/6`. -/
theorem fgmLaw_half_population :
    populationKendallTau (fgmLaw (1 / 2)) = 1 / 9 ∧
      rankCorrelation Prod.fst Prod.snd (fgmLaw (1 / 2)) = 1 / 6 := by
  have hν := isCopulaLaw_fgmLaw half_mem_Icc_neg_one_one
  rw [populationKendallTau_eq_kendallTau hν, hν.rankCorrelation_eq]
  exact ⟨fgmLaw_half_coefficients.1, fgmLaw_half_coefficients.2.1⟩

lemma continuous_cdf_fgmLaw_fst {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) :
    Continuous (cdf ((fgmLaw θ).map Prod.fst)) := by
  rw [(isCopulaLaw_fgmLaw hθ).map_fst]; exact continuous_cdf_uniform

lemma continuous_cdf_fgmLaw_snd {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) :
    Continuous (cdf ((fgmLaw θ).map Prod.snd)) := by
  rw [(isCopulaLaw_fgmLaw hθ).map_snd]; exact continuous_cdf_uniform

lemma strictAnti_neg : StrictAnti fun t : ℝ => -t := fun _ _ h => neg_lt_neg h

/-- **Monotone transformations of the FGM law at `θ = 1/2`.** Negating the first coordinate, the
second, or both gives Kendall's tau `-1/9`, `-1/9`, `1/9` and Spearman's rho `-1/6`, `-1/6`,
`1/6`; applying `exp` to both coordinates leaves `1/9` and `1/6`. -/
theorem fgmLaw_half_transformations :
    populationKendallTau ((fgmLaw (1 / 2)).map (Prod.map (fun t => -t) id)) = -1 / 9 ∧
      populationKendallTau ((fgmLaw (1 / 2)).map (Prod.map id fun t => -t)) = -1 / 9 ∧
      populationKendallTau ((fgmLaw (1 / 2)).map (Prod.map (fun t => -t) fun t => -t)) = 1 / 9 ∧
      populationKendallTau ((fgmLaw (1 / 2)).map (Prod.map Real.exp Real.exp)) = 1 / 9 ∧
      rankCorrelation Prod.fst Prod.snd ((fgmLaw (1 / 2)).map (Prod.map (fun t => -t) id)) =
        -1 / 6 ∧
      rankCorrelation Prod.fst Prod.snd ((fgmLaw (1 / 2)).map (Prod.map id fun t => -t)) =
        -1 / 6 ∧
      rankCorrelation Prod.fst Prod.snd
        ((fgmLaw (1 / 2)).map (Prod.map (fun t => -t) fun t => -t)) = 1 / 6 ∧
      rankCorrelation Prod.fst Prod.snd ((fgmLaw (1 / 2)).map (Prod.map Real.exp Real.exp)) =
        1 / 6 := by
  have hν := isCopulaLaw_fgmLaw half_mem_Icc_neg_one_one
  have := hν.isProbabilityMeasure
  have hF := continuous_cdf_fgmLaw_fst half_mem_Icc_neg_one_one
  have hG := continuous_cdf_fgmLaw_snd half_mem_Icc_neg_one_one
  obtain ⟨hk, hr⟩ := fgmLaw_half_population
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [populationKendallTau_map_of_strictAnti strictAnti_neg, hk]; norm_num
  · rw [populationKendallTau_map_snd_of_strictAnti strictAnti_neg, hk]; norm_num
  · rw [populationKendallTau_map_of_strictAnti_both strictAnti_neg strictAnti_neg, hk]
  · rw [populationKendallTau_map_of_strictMono Real.exp_strictMono Real.exp_strictMono, hk]
  · rw [rankCorrelation_map_of_strictAnti strictAnti_neg hF hG, hr]; norm_num
  · rw [rankCorrelation_map_snd_of_strictAnti strictAnti_neg hF hG, hr]; norm_num
  · rw [rankCorrelation_map_of_strictAnti_both strictAnti_neg strictAnti_neg hF hG, hr]
  · rw [rankCorrelation_map_of_strictMono Real.exp_strictMono Real.exp_strictMono, hr]

/-- **Kendall's tau of the first reflection of the FGM law** at `θ = 1/2` is `-1/9`. -/
theorem kendallTau_reflectFst_fgmLaw_half : kendallTau (reflectFst (fgmLaw (1 / 2))) = -1 / 9 := by
  rw [kendallTau_reflectFst (isCopulaLaw_fgmLaw half_mem_Icc_neg_one_one),
    fgmLaw_half_coefficients.1]
  norm_num

/-! ### The FGM copula with exponential margins -/

/-- The distribution function of the uniform law on `(0, 1)` is the clamp to `[0, 1]`. -/
theorem cdf_uniform_eq_clamp (x : ℝ) :
    cdf (volume.restrict (Ioo (0 : ℝ) 1)) x = max 0 (min x 1) := by
  have hc : max 0 (min x 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  rw [cdf_eq_real, ← uniform_real_Iic hc]
  refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simp only [mem_Iic]
  exact (IsCopulaLaw.le_clamp_iff ht).symm

/-- **The FGM law factors through the FGM copula**: its joint distribution function is
`C_θ(F(x), G(y))` for all `x, y`, with `F = G` the uniform distribution function. -/
theorem jointCdf_fgmLaw_factor {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) (x y : ℝ) :
    jointCdf (fgmLaw θ) x y =
      fgmCopula θ (cdf ((fgmLaw θ).map Prod.fst) x) (cdf ((fgmLaw θ).map Prod.snd) y) := by
  have hν := isCopulaLaw_fgmLaw hθ
  have hc : ∀ w : ℝ, max 0 (min w 1) ∈ Icc (0 : ℝ) 1 := fun w =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  rw [hν.map_fst, hν.map_snd, cdf_uniform_eq_clamp, cdf_uniform_eq_clamp, hν.jointCdf_clamp,
    jointCdf_fgmLaw hθ (hc x) (hc y)]

/-- **Exponential margins with the FGM copula have the coefficients of the FGM copula**: at
`θ = 1/2`, a law with standard exponential margins and joint distribution function
`C_θ(1 - e^{-x}, 1 - e^{-y})` has Kendall's tau `1/9` and rank correlation `1/6`, the values for
uniform margins. -/
theorem fgm_exponential_coefficients : ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
    μ.map Prod.fst = expMeasure 1 ∧ μ.map Prod.snd = expMeasure 1 ∧
    populationKendallTau μ = 1 / 9 ∧ rankCorrelation Prod.fst Prod.snd μ = 1 / 6 := by
  obtain ⟨μ, hμ, h1, h2, hfac, -⟩ := exists_fgm_exponential half_mem_Icc_neg_one_one
  have hC := isCopula_fgmCopula_iff.2 half_mem_Icc_neg_one_one
  have hν := isCopulaLaw_fgmLaw half_mem_Icc_neg_one_one
  have := hν.isProbabilityMeasure
  have hF : Continuous (cdf (μ.map Prod.fst)) := by rw [h1]; exact continuous_cdf_exp_one
  have hG : Continuous (cdf (μ.map Prod.snd)) := by rw [h2]; exact continuous_cdf_exp_one
  have hfac' : ∀ x y, jointCdf μ x y = fgmCopula (1 / 2)
      (cdf (μ.map Prod.fst) x) (cdf (μ.map Prod.snd) y) := fun x y => by rw [hfac, h1, h2]
  refine ⟨μ, hμ, h1, h2, ?_, ?_⟩
  · rw [populationKendallTau_eq_of_copula hC hF hG
      (continuous_cdf_fgmLaw_fst half_mem_Icc_neg_one_one)
      (continuous_cdf_fgmLaw_snd half_mem_Icc_neg_one_one) hfac'
      (jointCdf_fgmLaw_factor half_mem_Icc_neg_one_one)]
    exact fgmLaw_half_population.1
  · rw [rankCorrelation_eq_of_copula hC hF hG (continuous_cdf_fgmLaw_fst half_mem_Icc_neg_one_one)
      (continuous_cdf_fgmLaw_snd half_mem_Icc_neg_one_one) hfac'
      (jointCdf_fgmLaw_factor half_mem_Icc_neg_one_one)]
    exact fgmLaw_half_population.2

/-! ### Reflections of the FGM copula -/

/-- **The survival copula of the FGM copula is the FGM copula**, and its second reflection is the
FGM copula with parameter `-θ`; all three reflections are copulas for `θ ∈ [-1, 1]`. -/
theorem fgmCopula_reflections {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) :
    IsCopula (fun u v => u + v - 1 + fgmCopula θ (1 - u) (1 - v)) ∧
      (fun u v => u + v - 1 + fgmCopula θ (1 - u) (1 - v)) = fgmCopula θ ∧
      IsCopula (fun u v => u - fgmCopula θ u (1 - v)) ∧
      (fun u v => u - fgmCopula θ u (1 - v)) = fgmCopula (-θ) ∧
      IsCopula (fun u v => fgmCopula θ v u) ∧ (fun u v => fgmCopula θ v u) = fgmCopula θ := by
  have hC := isCopula_fgmCopula_iff.2 hθ
  refine ⟨hC.survival, ?_, hC.reflectSnd, ?_, hC.swap, ?_⟩ <;>
    · funext u v; simp only [fgmCopula]; ring

/-- The distribution function of `-Y` for a standard exponential `Y` at `-log 2` is `1/2`. -/
lemma cdf_map_neg_exp_log_two :
    cdf ((expMeasure 1).map fun t => -t) (-Real.log 2) = 1 / 2 := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  rw [cdf_map_apply_of_strictAnti strictAnti_neg continuous_cdf_exp_one,
    cdf_exp_one _ (Real.log_nonneg one_le_two), Real.exp_neg, Real.exp_log two_pos]
  norm_num

/-- **Decreasing transformations of exponential margins with the FGM copula**: at `θ = 1/2`, the
joint distribution function of `(X, -Y)` at `(log 2, -log 2)` is `1/2 - C(1/2, 1/2) = 7/32`, and
that of `(-X, -Y)` at `(-log 2, -log 2)` is `C(1/2, 1/2) = 9/32`. -/
theorem fgm_exponential_reflected_values : ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
    μ.map Prod.fst = expMeasure 1 ∧ μ.map Prod.snd = expMeasure 1 ∧
    jointCdf (μ.map (Prod.map id fun t => -t)) (Real.log 2) (-Real.log 2) = 7 / 32 ∧
    jointCdf (μ.map (Prod.map (fun t => -t) fun t => -t)) (-Real.log 2) (-Real.log 2) =
      9 / 32 := by
  obtain ⟨μ, hμ, h1, h2, hfac, -⟩ := exists_fgm_exponential half_mem_Icc_neg_one_one
  have hC := isCopula_fgmCopula_iff.2 half_mem_Icc_neg_one_one
  have hF : Continuous (cdf (μ.map Prod.fst)) := by rw [h1]; exact continuous_cdf_exp_one
  have hG : Continuous (cdf (μ.map Prod.snd)) := by rw [h2]; exact continuous_cdf_exp_one
  have hfac' : ∀ x y, jointCdf μ x y = fgmCopula (1 / 2)
      (cdf (μ.map Prod.fst) x) (cdf (μ.map Prod.snd) y) := fun x y => by rw [hfac, h1, h2]
  have hneg : Measurable fun t : ℝ => -t := measurable_neg
  have hlog : cdf (expMeasure 1) (Real.log 2) = 1 / 2 := by
    rw [cdf_exp_one _ (Real.log_nonneg one_le_two), Real.exp_neg, Real.exp_log two_pos]
    norm_num
  refine ⟨μ, hμ, h1, h2, ?_, ?_⟩
  · rw [hC.factor_map_prodMap_id_of_strictAnti strictAnti_neg hF hG hfac',
      map_snd_map_prodMap_of_measurable measurable_id hneg, h1, h2, hlog,
      cdf_map_neg_exp_log_two, fgmCopula]
    norm_num
  · rw [hC.factor_map_prodMap_of_strictAnti_both strictAnti_neg strictAnti_neg hF hG hfac',
      map_fst_map_prodMap_of_measurable hneg hneg, map_snd_map_prodMap_of_measurable hneg hneg,
      h1, h2, cdf_map_neg_exp_log_two, fgmCopula]
    norm_num

end PopulationAdjustment

end CausalInference
