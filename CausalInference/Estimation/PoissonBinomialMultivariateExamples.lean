/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialMultivariateLikelihoodRatio
public import CausalInference.Estimation.PoissonBinomialMultivariateMoments
public import CausalInference.Estimation.PoissonBinomialMultivariateColors
public import CausalInference.Estimation.PoissonBinomialMultivariateCollisionLimit
public import CausalInference.Estimation.PoissonBinomialConstantExamples

/-!
# Count and ordered draw examples

The distance between the count laws for two draws from three equally sized color groups is
`2/15`. Three ordered draws of labels from a five-ball urn give collision distance `13/25`.

## Main results

* `ehm_three_colors_two_draws`, `ehm_three_colors_two_draws_collision`,
  `ehm_three_colors_six_draws`.
* `ehm_five_labels_three_draws`, `ehm_likelihood_ratios_three_trials`.
* `ehm_constant_poisson_sequence`, `ehm_three_trials_no_moment_match`.
* `ehm_binary_color_patterns`, `ehm_binary_color_sequence_bounds`,
  `ehm_sparse_cubic_urns`.

## References

* W. Ehm, *Binomial approximation to the Poisson binomial distribution*, Statistics and
  Probability Letters 11 (1991), 7 to 16.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal

namespace CausalInference.PoissonBinomial

open NetworkMetaRegression MetaAnalysis

private theorem three_color_support :
    urnCountSupport 3 2 =
      {(![2, 0, 0] : Fin 3 → ℕ), ![0, 2, 0], ![0, 0, 2], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]} := by
  decide

private theorem three_colors_mass_distance :
    tvDist (multivariateHypergeometricLaw (fun _ : Fin 3 => 2) 2)
      (multinomialLaw 2 (urnCategoryProb (fun _ : Fin 3 => 2))) / 2 = 2 / 15 := by
  rw [tvDist_multivariateHypergeometric_eq_sum _ (by simp) (by simp),
    three_color_support]
  have h (k : Fin 3 → ℕ) (hs : ∑ j, k j = 2) :
      |(multivariateHypergeometricLaw (fun _ : Fin 3 => 2) 2).real {k} -
        (multinomialLaw 2 (urnCategoryProb (fun _ : Fin 3 => 2))).real {k}| =
          |(∏ j, ((2 : ℕ).choose (k j) : ℝ)) / 15 -
            (2 : ℝ) / (∏ j, ((k j).factorial : ℝ)) * (1 / 9)| := by
    have hp (i : Fin 3) : urnCategoryProb (fun _ : Fin 3 => 2) i = 1 / 3 := by
      norm_num [urnCategoryProb]
    rw [measureReal_def, measureReal_def, multivariateHypergeometricLaw_singleton,
      multinomialLaw_singleton (fun i => by rw [hp]; norm_num), ite_eq_left hs, ite_eq_left hs,
      ENNReal.toReal_div, ENNReal.toReal_prod]
    have he : ∏ i, urnCategoryProb (fun _ : Fin 3 => 2) i ^ k i = 1 / 9 := by
      simp only [hp, prod_pow_eq_pow_sum, hs]
      norm_num
    rw [he, ENNReal.toReal_ofReal (by positivity)]
    norm_num [Nat.choose]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  rw [h _ (by decide), h _ (by decide), h _ (by decide), h _ (by decide),
    h _ (by decide), h _ (by decide)]
  norm_num [Fin.prod_univ_three, Nat.choose, Nat.factorial, abs_of_nonneg, abs_of_nonpos]

/-- The three-color count distance is `2/15`, below the collision bound `1/6`. -/
theorem ehm_three_colors_two_draws :
    (2 / 15 : ℝ) ≤ 1 / 6 ∧
    IsProbabilityMeasure (multivariateHypergeometricLaw (fun _ : Fin 3 => 2) 2) ∧
    tvDist (multivariateHypergeometricLaw (fun _ : Fin 3 => 2) 2)
      (multinomialLaw 2 (urnCategoryProb (fun _ : Fin 3 => 2))) / 2 = 2 / 15 := by
  let N : Fin 3 → ℕ := fun _ => 2
  have hr : 2 ≤ ∑ j, N j := by simp [N]
  have h := half_tvDist_multivariateHypergeometric_le (g := 2) (r := 2) N (by norm_num)
    (fun _ => le_rfl)
  change tvDist (multivariateHypergeometricLaw N 2) (multinomialLaw 2 (urnCategoryProb N)) / 2 ≤ _
    at h
  rw [three_colors_mass_distance] at h
  refine ⟨?_, isProbabilityMeasure_multivariateHypergeometricLaw N hr, three_colors_mass_distance⟩
  convert h using 1
  norm_num [N]

/-- The collision bound for two draws from three colors of size two is `1/6`. -/
theorem ehm_three_colors_two_draws_collision :
    tvDist (multivariateHypergeometricLaw (fun _ : Fin 3 => 2) 2)
      (multinomialLaw 2 (urnCategoryProb (fun _ : Fin 3 => 2))) / 2 ≤ 1 / 6 := by
  have h := half_tvDist_multivariateHypergeometric_le_collision (r := 2)
    (fun _ : Fin 3 => 2) (by simp) (by simp)
  convert h using 1
  norm_num

/-- For six draws from three groups of six, the category branch of the bound is `2/3`. -/
theorem ehm_three_colors_six_draws :
    tvDist (multivariateHypergeometricLaw (fun _ : Fin 3 => 6) 6)
      (multinomialLaw 6 (urnCategoryProb (fun _ : Fin 3 => 6))) / 2 ≤ 2 / 3 := by
  have h := half_tvDist_multivariateHypergeometric_le (g := 2) (r := 6)
    (fun _ => 6) (by norm_num) (fun _ => le_rfl)
  convert h using 1
  norm_num

/-- Three draws from five labels give distance `13/25` and collision upper bound `3/5`. -/
theorem ehm_five_labels_three_draws :
    tvDist (urnDrawsWithoutReplacement 5 3) (urnDrawsWithReplacement 5 3) / 2 = 13 / 25 ∧
    (13 / 25 : ℝ) ≤ 3 / 5 ∧
    (1 - ((5 : ℕ).descFactorial 3 : ℝ) / 5 ^ 3) ≤ 3 / 5 := by
  have he := half_tvDist_urnDraws_eq (n := 5) (r := 3) (by norm_num) (by norm_num)
  have hu := half_tvDist_urnDraws_le (n := 5) (r := 3) (by norm_num) (by norm_num)
  have hf := one_sub_descFactorial_div_pow_le (n := 5) (r := 3) (by norm_num) (by norm_num)
  have he' : tvDist (urnDrawsWithoutReplacement 5 3) (urnDrawsWithReplacement 5 3) / 2 =
      13 / 25 := by convert he using 1; norm_num [Nat.descFactorial]
  rw [he'] at hu
  refine ⟨he', ?_, ?_⟩
  · convert hu using 1
    norm_num
  · convert hf using 1
    norm_num

/-- The first three likelihood ratios for the three trials satisfy the adjacent inequality, and
the inner likelihood ratio is positive. -/
theorem ehm_likelihood_ratios_three_trials :
    (243 / 256 * (63 / 64) : ℝ) ≤ (135 / 128) ^ 2 ∧ (0 : ℝ) < 135 / 128 := by
  have h0 : 0 < (meanProb threeTrials : ℝ) := by rw [meanProb_threeTrials]; norm_num
  have h1 : (meanProb threeTrials : ℝ) < 1 := by rw [meanProb_threeTrials]; norm_num
  obtain ⟨hlog, hpos⟩ := poissonBinomial_likelihood_ratio_log_concave threeTrials h0 h1
  obtain ⟨a, b, c, d⟩ := threeTrials_masses
  obtain ⟨a', b', c', d'⟩ := binomial_three_masses
  have h := hlog 0 (by norm_num)
  simp only [zero_add, a, b, c, a', b', c'] at h
  have k := hpos 0 1 3 (by norm_num) (by norm_num) (by norm_num)
    (by simp only [a, a']; norm_num) (by simp only [d, d']; norm_num)
  simp only [b, b'] at k
  constructor
  · convert h using 1 <;> norm_num
  · convert k using 1; norm_num

private theorem three_trials_mean_for_ehm : ∑ i, (threeTrials i : ℝ) = 1 := by
  rw [sum_eq_mul_meanProb, meanProb_threeTrials]
  norm_num

/-- A constant sequence of the three-trial law fails the Poisson convergence criterion, since
the variance to mean ratio is `5/8`. -/
theorem ehm_constant_poisson_sequence :
    ¬ Tendsto (fun _ : ℕ => tvDist (poissonBinomial threeTrials) (poissonMeasure 1) / 2)
      atTop (𝓝 0) := by
  have h := tendsto_poisson_distance_iff (n := fun _ => 3) (fun _ => threeTrials)
    (fun _ => by rw [three_trials_mean_for_ehm]; norm_num)
  simp only [three_trials_mean_for_ehm, variance_threeTrials, div_one, Real.toNNReal_one] at h
  rw [h, tendsto_const_nhds_iff]
  norm_num

/-- The three-trial law has candidate moment-matching binomial size `8/3`, so no binomial
law matches both moments. -/
theorem ehm_three_trials_no_moment_match (m : ℕ) (p : I) :
    ¬ ((∫ k : ℕ, (k : ℝ) ∂Bin(m, p)) = (∫ k : ℕ, (k : ℝ) ∂poissonBinomial threeTrials) ∧
      variance (fun k : ℕ => (k : ℝ)) Bin(m, p) =
        variance (fun k : ℕ => (k : ℝ)) (poissonBinomial threeTrials)) := by
  have hs : ∑ i, (threeTrials i : ℝ) ^ 2 = 3 / 8 := by
    norm_num [Fin.sum_univ_three, threeTrials]
  have h := binomial_moment_matching_iff threeTrials
    (by rw [three_trials_mean_for_ehm]; norm_num) m p
  intro he
  have hm := (h.mp he).2
  rw [three_trials_mean_for_ehm, hs] at hm
  have hm' : (m : ℝ) * 3 = 8 := by norm_num at hm; linarith
  have hnat : m * 3 = 8 := by exact_mod_cast hm'
  omega

/-- The first pattern red then black has mass `1/3` without replacement and mass `1/4` with
replacement from an equally divided four-ball urn. -/
theorem ehm_binary_color_patterns :
    let z : Fin 2 → Bool := ![true, false]
    (binaryUrnWithoutReplacement 2 2 2).real {z} = 1 / 3 ∧
      (binaryUrnWithReplacement 2 halfPoint).real {z} = 1 / 4 := by
  intro z
  have hz : boolCount z = 1 := by decide
  have ha := binaryUrn_without_replacement_pattern (a := 2) (b := 2) (by norm_num) z
  have hb := binaryUrn_with_replacement_pattern halfPoint z
  rw [hz] at ha hb
  exact ⟨by convert ha using 1; norm_num [Nat.descFactorial],
    by convert hb using 1; norm_num [halfPoint]⟩

/-- Four draws from four red and four black balls have the same color-sequence and count
distance. The stronger upper bound is `9/28` and the lower bound is `3/868`. -/
theorem ehm_binary_color_sequence_bounds :
    let d := tvDist (binaryUrnWithoutReplacement 4 4 4) (binaryUrnWithReplacement 4 halfPoint) / 2
    3 / 868 ≤ d ∧ d ≤ 9 / 28 ∧ d = 39 / 280 := by
  intro d
  have h := half_tvDist_binaryUrn_bounds (a := 4) (b := 4) (r := 4)
    le_rfl le_rfl (by norm_num) halfPoint (by norm_num [halfPoint])
  have hpos : 1 ≤ (4 : ℝ) * halfPoint * (1 - halfPoint) := by norm_num [halfPoint]
  have hlo := h.2.2 hpos
  have hhi := h.1
  have he := half_tvDist_binaryUrn_eq_counts (a := 4) (b := 4) (r := 4) le_rfl le_rfl halfPoint
  rw [ehm_four_draws_lower.2] at he
  exact ⟨by convert hlo using 1; norm_num, by convert hhi using 1; norm_num [halfPoint], he⟩

/-- With populations of size `(m + 1)³` and samples of size `m + 1`, the ordered-label distance
divided by `1/(2(m + 1))` tends to one. -/
theorem ehm_sparse_cubic_urns :
    Tendsto (fun m : ℕ => (tvDist (urnDrawsWithoutReplacement ((m + 1) ^ 3) (m + 1))
      (urnDrawsWithReplacement ((m + 1) ^ 3) (m + 1)) / 2) / (1 / (2 * (m + 1)))) atTop (𝓝 1) := by
  have hn (m : ℕ) : 0 < (m + 1) ^ 3 := by positivity
  have hr (m : ℕ) : 0 < m + 1 := by omega
  have hfit (m : ℕ) : m + 1 ≤ (m + 1) ^ 3 := by
    exact le_self_pow₀ (by omega) (by norm_num)
  have hgrow : Tendsto (fun m : ℕ => m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ m + 1 by omega) tendsto_id
  have hscale (m : ℕ) : (((m + 1 : ℕ) : ℝ) ^ 2) / (2 * (((m + 1) ^ 3 : ℕ) : ℝ)) =
      1 / (2 * (m + 1)) := by
    push_cast
    have hn : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hs : Tendsto (fun m : ℕ => (1 : ℝ) / (2 * (m + 1))) atTop (𝓝 0) :=
    one_draw_collision_counterexample.1
  have h := half_tvDist_urnDraws_asymptotic (fun m => (m + 1) ^ 3) (fun m => m + 1)
    hn hr hfit hgrow (by simpa only [hscale] using hs)
  simpa only [hscale] using h

end CausalInference.PoissonBinomial
