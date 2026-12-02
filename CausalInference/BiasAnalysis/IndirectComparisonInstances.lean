/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.IndirectComparisonExamples
public import CausalInference.BiasAnalysis.IndirectComparisonAttainment
public import CausalInference.BiasAnalysis.IndirectComparisonProtective
public import CausalInference.BiasAnalysis.IndirectComparisonQuantile
public import CausalInference.BiasAnalysis.IndirectComparisonCopula

/-!
# Numerical instances for the bias analysis of indirect comparisons

Instances on concrete numbers, with every hypothesis discharged, of results of
`IndirectComparisonBound`, `IndirectComparisonEValue`, `IndirectComparisonFiniteConfounder`,
`IndirectComparisonRankCorrelation`, `IndirectComparisonAttainment`,
`IndirectComparisonProtective`, `IndirectComparisonQuantile` and `IndirectComparisonCopula`.

* `requiredStrength_properties_two`, `explainAway_set_eq_empty_two`: the required strength for
  `ρ = 2`: it is `4` at `y = 3` and `3` at `y = 4`, crossing `2 + √2` at `y = 2 + √2`; nothing
  suffices for `y = 3/2`.
* `unanchored_eValue_sqrt_le_max_instance`: an unanchored comparison with no effect in the
  target and observed ratio `13/7` needs a parameter at least `eValue √(13/7)`, and the largest
  parameter of the model is `3`.
* `isLeast_eValue_half`: the least common strength for the protective ratio `1/2` is `2 + √2`.
* `ratio_eq_one_constant_instance`: a constant response on three levels gives ratio one.
* `abs_rankCorrelation_le_one_instance`: the rank correlation of two independent standard
  normals lies in `[-1, 1]`.
* `commonTargetBound_two`, `commonTargetBound_instance`, `unanchored_indirect_bias_lt_instance`,
  `isGreatest_commonTargetBound_two`, `prevMean_div_eq_boundingFactor_two`,
  `unanchored_indirect_bias_eq_of_inert_instance`, `sourceFactor_le_boundingFactor_instance`:
  with `L_A = L_B = K₁ = K₂ = 2` and `q = 1/2`, the common target bound is `8/5`, attained by an
  explicit model, against the product of bounding factors `16/9`.
* `protective_instance`, `isLeast_eValueLimit_instance`: the interval `[1/4, 1/2]`.
* `rankCorrelation_quantile_instance`, `strictMonoOn_quantile_uniform`: uniform and normal
  margins with rank correlation `1/2`.
* `eqOn_mul_of_factor_bivariateNormal_zero`, `eqOn_Icc_instance`: factors of joint distribution
  functions with continuous margins.
-/

@[expose] public section

namespace CausalInference

namespace BiasAnalysis

namespace IndirectComparisonBias

open MeasureTheory ProbabilityTheory Set Filter BiasFormulas ExternalAdjustment Distributions

open scoped Real

/-! ### The required strength and the E-value -/

/-- `1 < √2 < 2`. -/
lemma one_lt_sqrt_two_lt_two : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 :=
  ⟨by rw [Real.lt_sqrt zero_le_one]; norm_num,
    by rw [Real.sqrt_lt' two_pos]; norm_num⟩

/-- **The required strength for `ρ = 2`.** `y ↦ 2 (y - 1)/(y - 2)` is strictly decreasing on
`(2, ∞)`, tends to `+∞` at `2` and to `2` at `∞`, equals `2 + √2` at `y = 2 + √2`, equals
`4 > 2 + √2` at `y = 3` and `3 < 2 + √2` at `y = 4`. -/
theorem requiredStrength_properties_two :
    StrictAntiOn (requiredStrength 2) (Ioi 2) ∧
      Tendsto (requiredStrength 2) (nhdsWithin 2 (Ioi 2)) atTop ∧
      Tendsto (requiredStrength 2) atTop (nhds 2) ∧
      requiredStrength 2 (2 + Real.sqrt 2) = 2 + Real.sqrt 2 ∧
      requiredStrength 2 3 = 4 ∧ 2 + Real.sqrt 2 < requiredStrength 2 3 ∧
      requiredStrength 2 4 = 3 ∧ requiredStrength 2 4 < 2 + Real.sqrt 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := requiredStrength_properties (ρ := 2) (by norm_num)
  obtain ⟨hs1, hs2⟩ := one_lt_sqrt_two_lt_two
  rw [eValue_two] at h4 h5 h6
  refine ⟨h1, h2, h3, h4, by norm_num [requiredStrength], h5 3 (by norm_num) (by linarith),
    by norm_num [requiredStrength], h6 4 (by linarith)⟩

/-- **No exposure strength suffices when `y ≤ ρ`**: for `ρ = 2` and outcome strength `3/2`, no
`x ≥ 1` has `2 ≤ boundingFactor x (3/2)`. -/
theorem explainAway_set_eq_empty_two : {x : ℝ | 1 ≤ x ∧ 2 ≤ boundingFactor x (3 / 2)} = ∅ :=
  explainAway_set_eq_empty (by norm_num) (by norm_num) (by norm_num)

/-- **A lower bound on the strength for an unanchored comparison.** Both arms have stratum risks
`0.1` (`U = 0`) and `0.3` (`U = 1`), so the target ratio is one at every prevalence; the sources
have prevalences `p₁ = 4/5` and `p₂ = 1/5` and the target `q = 1/2`. The observed ratio is `13/7`,
so a parameter of at least `eValue √(13/7)` is needed; the largest parameter of this model is `3`.
-/
theorem unanchored_eValue_sqrt_le_max_instance :
    let R : Bool → ℝ := fun u => cond u (3 / 10) (1 / 10)
    prevMean R (4 / 5) / prevMean R (1 / 5) = 13 / 7 ∧
      eValue (Real.sqrt (prevMean R (4 / 5) / prevMean R (1 / 5))) ≤
        max (max (max (R true / R false) (R false / R true))
            (max ((4 / 5) / (1 / 2)) ((1 - 4 / 5) / (1 - 1 / 2))))
          (max (max (R true / R false) (R false / R true))
            (max ((1 / 2) / (1 / 5)) ((1 - 1 / 2) / (1 - 1 / 5)))) ∧
      max (max (max (R true / R false) (R false / R true))
            (max ((4 / 5 : ℝ) / (1 / 2)) ((1 - 4 / 5) / (1 - 1 / 2))))
          (max (max (R true / R false) (R false / R true))
            (max ((1 / 2 : ℝ) / (1 / 5)) ((1 - 1 / 2) / (1 - 1 / 5)))) = 3 := by
  intro R
  have hobs : prevMean R (4 / 5) / prevMean R (1 / 5) = 13 / 7 := by
    norm_num [R, prevMean]
  refine ⟨hobs, unanchored_eValue_sqrt_le_max (by norm_num [R]) (by norm_num [R])
    (by norm_num [R]) (by norm_num [R]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [div_self (by norm_num [R, prevMean])])
    (by rw [hobs]; norm_num), ?_⟩
  norm_num [R, max_def]

/-- **The protective E-value.** For `RR = 1/2`, `2 + √2` is the least common strength `v ≥ 1`
with `2 ≤ boundingFactor v v`. -/
theorem isLeast_eValue_half :
    IsLeast {v | 1 ≤ v ∧ (1 / 2 : ℝ)⁻¹ ≤ boundingFactor v v} (2 + Real.sqrt 2) := by
  rw [← eValue_inv_two]
  exact isLeast_eValue_of_le_one (by norm_num) (by norm_num)

/-- **A constant response gives ratio one.** The response `(2, 2, 2)` has `max / min = 1`, and
its averages over `(1/2, 1/2, 0)` and `(0, 0, 1)` have ratio one. -/
theorem ratio_eq_one_constant_instance :
    outcomeStrength ![(2 : ℝ), 2, 2] = 1 ∧
      (∑ u, ![(2 : ℝ), 2, 2] u * ![1 / 2, 1 / 2, 0] u) /
        (∑ u, ![(2 : ℝ), 2, 2] u * ![0, 0, 1] u) = 1 := by
  have h1 : outcomeStrength ![(2 : ℝ), 2, 2] = 1 := by
    have hc : ![(2 : ℝ), 2, 2] = fun _ => 2 := by
      funext u; fin_cases u <;> rfl
    rw [hc, outcomeStrength, Finset.sup'_const, Finset.inf'_const, div_self two_ne_zero]
  refine ⟨h1, ratio_eq_one_of_outcomeStrength_eq_one ?_ ?_ ?_ h1⟩
  · intro u; fin_cases u <;> norm_num
  all_goals simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; norm_num

/-- **The rank correlation of two independent standard normals lies in `[-1, 1]`**: both
probability integral transforms have variance `1/12 ≠ 0`. -/
theorem abs_rankCorrelation_le_one_instance :
    |rankCorrelation (fun p : ℝ × ℝ => p.1) (fun p => p.2) stdNormalPair| ≤ 1 := by
  have hX : stdNormalPair.map (fun p : ℝ × ℝ => p.1) = gaussianReal 0 1 := by
    simp [stdNormalPair, Measure.map_fst_prod]
  have hY : stdNormalPair.map (fun p : ℝ × ℝ => p.2) = gaussianReal 0 1 := by
    simp [stdNormalPair, Measure.map_snd_prod]
  have hc := continuous_cdf_gaussianReal_zero_one
  refine abs_rankCorrelation_le_one measurable_fst measurable_snd ?_ ?_
  · rw [variance_cdf_comp measurable_fst (by rwa [hX])]; norm_num
  · rw [variance_cdf_comp measurable_snd (by rwa [hY])]; norm_num

/-! ### The unanchored bound with a common target prevalence -/

/-- `sourceFactor 2 2 (1/2) = 4/3 = boundingFactor 2 2` and `targetFactor 2 2 (1/2) = 6/5`,
so `commonTargetBound 2 2 2 2 (1/2) = 8/5`, while the product of bounding factors is `16/9`. -/
theorem commonTargetBound_two :
    sourceFactor 2 2 (1 / 2) = 4 / 3 ∧ boundingFactor 2 2 = 4 / 3 ∧
      targetFactor 2 2 (1 / 2) = 6 / 5 ∧ commonTargetBound 2 2 2 2 (1 / 2) = 8 / 5 ∧
      boundingFactor 2 2 * boundingFactor 2 2 = 16 / 9 := by
  have hs : sourceFactor 2 2 (1 / 2) = 4 / 3 := by norm_num [sourceFactor]
  have ht : targetFactor 2 2 (1 / 2) = 6 / 5 := by norm_num [targetFactor]
  have hb : boundingFactor 2 2 = 4 / 3 := by norm_num [boundingFactor]
  refine ⟨hs, hb, ht, ?_, by rw [hb]; norm_num⟩
  rw [commonTargetBound, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, max_self, max_self, hs, ht]
  norm_num

/-- **The common target bound is strictly below the product** for `L_A = K₁ = L_B = K₂ = 2`
and `q = 1/2`: `8/5 < 16/9`. -/
theorem commonTargetBound_instance :
    commonTargetBound 2 2 2 2 (1 / 2) < boundingFactor 2 2 * boundingFactor 2 2 :=
  commonTargetBound_lt_mul_boundingFactor (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- **A model attaining the common target bound `8/5`.** Arm `A` has stratum risks `(1, 2)` and
is observed at prevalence `p₁ = 1`, arm `B` has stratum risks `(1, 2)` and is observed at
prevalence `p₂ = 1/4`, the target has `q = 1/2`. The bias ratio is `(4/3)(6/5) = 8/5`, strictly
below the product `16/9` of the bounding factors of `unanchored_indirect_bias_le`. -/
theorem unanchored_indirect_bias_lt_instance :
    let R : Bool → ℝ := fun u => cond u 2 1
    (prevMean R 1 / prevMean R (1 / 4)) / (prevMean R (1 / 2) / prevMean R (1 / 2)) = 8 / 5 ∧
      boundingFactor (max (R true / R false) (R false / R true))
          (max (1 / (1 / 2)) ((1 - 1) / (1 - 1 / 2))) *
        boundingFactor (max (R true / R false) (R false / R true))
          (max ((1 / 2) / (1 / 4)) ((1 - 1 / 2) / (1 - 1 / 4))) = 16 / 9 ∧
      (prevMean R 1 / prevMean R (1 / 4)) / (prevMean R (1 / 2) / prevMean R (1 / 2)) <
        boundingFactor (max (R true / R false) (R false / R true))
            (max (1 / (1 / 2)) ((1 - 1) / (1 - 1 / 2))) *
          boundingFactor (max (R true / R false) (R false / R true))
            (max ((1 / 2) / (1 / 4)) ((1 - 1 / 2) / (1 - 1 / 4))) := by
  intro R
  refine ⟨by norm_num [R, prevMean], by norm_num [R, max_def, boundingFactor], ?_⟩
  exact unanchored_indirect_bias_lt (by norm_num [R]) (by norm_num [R]) (by norm_num [R])
    (by norm_num [R]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [R]) (by norm_num)

/-- **The greatest bias ratio for `L_A = K₁ = L_B = K₂ = 2` and `q = 1/2` is `8/5`.** -/
theorem isGreatest_commonTargetBound_two :
    IsGreatest {r | ∃ (RA RB : Bool → ℝ) (p₁ p₂ : ℝ), 0 < RA false ∧ 0 < RA true ∧
      0 < RB false ∧ 0 < RB true ∧ (RA true ≤ 2 * RA false ∧ RA false ≤ 2 * RA true) ∧
      (RB true ≤ 2 * RB false ∧ RB false ≤ 2 * RB true) ∧ 0 ≤ p₁ ∧ p₁ ≤ 1 ∧ 0 < p₂ ∧
      p₂ < 1 ∧ (p₁ ≤ 2 * (1 / 2) ∧ 1 - p₁ ≤ 2 * (1 - 1 / 2)) ∧
      (1 / 2 ≤ 2 * p₂ ∧ 1 - 1 / 2 ≤ 2 * (1 - p₂)) ∧
      r = (prevMean RA p₁ / prevMean RB p₂) / (prevMean RA (1 / 2) / prevMean RB (1 / 2))}
      (8 / 5) := by
  rw [← commonTargetBound_two.2.2.2.1]
  exact isGreatest_commonTargetBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- **One arm attains its bounding factor**: with stratum risks `(1, 2)`, source prevalence `1`
and target prevalence `1/2`, the ratio is `boundingFactor 2 2 = 4/3`. -/
theorem prevMean_div_eq_boundingFactor_two :
    prevMean (fun u => cond u (2 : ℝ) 1) 1 / prevMean (fun u => cond u (2 : ℝ) 1) 2⁻¹ = 4 / 3 := by
  rw [prevMean_div_eq_boundingFactor (by norm_num) (by norm_num)]
  norm_num [boundingFactor]

/-- **The degenerate case attains the product bound**: with `L = K = 2`, `p₂ = 1/3` and a
constant second arm, the bias ratio equals the product of bounding factors, `4/3`. -/
theorem unanchored_indirect_bias_eq_of_inert_instance :
    (prevMean (fun u => cond u (2 : ℝ) 1) 1 / prevMean (fun _ => (1 : ℝ)) (1 / 3)) /
        (prevMean (fun u => cond u (2 : ℝ) 1) 2⁻¹ / prevMean (fun _ => (1 : ℝ)) 2⁻¹) = 4 / 3 := by
  rw [(unanchored_indirect_bias_eq_of_inert (L := 2) (K := 2) (p₂ := 1 / 3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2]
  norm_num [boundingFactor]

/-- **Equality in the product bound for the degenerate model**: the model of
`unanchored_indirect_bias_eq_of_inert_instance` attains the product bound, and
`eq_or_eq_of_unanchored_bias_eq` returns its degeneracy, the constant second arm. -/
theorem eq_or_eq_of_unanchored_bias_eq_instance :
    (fun _ => (1 : ℝ)) true = (fun _ => (1 : ℝ)) false ∨ (1 / 3 : ℝ) = 2⁻¹ :=
  eq_or_eq_of_unanchored_bias_eq (RA := fun u => cond u (2 : ℝ) 1) (p₁ := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (unanchored_indirect_bias_eq_of_inert (L := 2) (K := 2) (p₂ := 1 / 3) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).1

/-- **The source factor at an interior prevalence**: `sourceFactor 3 2 (1/4) = 2/(3/2) = 4/3` is
at most `boundingFactor 3 2 = 3/2`. -/
theorem sourceFactor_le_boundingFactor_instance :
    sourceFactor 3 2 (1 / 4) = 4 / 3 ∧ boundingFactor 3 2 = 3 / 2 ∧
      sourceFactor 3 2 (1 / 4) ≤ boundingFactor 3 2 :=
  ⟨by norm_num [sourceFactor], by norm_num [boundingFactor],
    sourceFactor_le_boundingFactor (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### The protective confidence limit -/

/-- **A protective interval.** For the interval `[1/4, 1/2]` the E-value of the interval is
`eValue (1/2) = 2 + √2`; the pair `(2, 3)` has `max 2 3 = 3 < 2 + √2`, so `(1/2) B < 1` for every
bias `0 < B ≤ boundingFactor 2 3 = 3/2`; and the diagonal confounder at `2 + √2` moves the upper
limit exactly to the null. -/
theorem protective_instance {B : ℝ} (hB0 : 0 < B) (hB : B ≤ boundingFactor 2 3) :
    eValueLimit (1 / 4) (1 / 2) = 2 + Real.sqrt 2 ∧ (1 / 2) * B < 1 ∧
      (1 / 2 : ℝ) * boundingFactor (eValueLimit (1 / 4) (1 / 2))
        (eValueLimit (1 / 4) (1 / 2)) = 1 := by
  have hE : eValueLimit (1 / 4) (1 / 2) = 2 + Real.sqrt 2 := by
    rw [eValueLimit_of_lt_one (by norm_num) (by norm_num), eValue_inv_two]
  refine ⟨hE, mul_lt_one_of_max_lt_eValueLimit (lo := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ hB0 hB, mul_eq_one_of_eValueLimit (by norm_num) (by norm_num)
    (by norm_num)⟩
  rw [hE]
  have := one_lt_sqrt_two_lt_two.1
  norm_num
  linarith

/-- **The E-value of `[1/4, 1/2]` is the least common strength**: `2 + √2` is the least `v ≥ 1`
with `2 ≤ boundingFactor v v`. -/
theorem isLeast_eValueLimit_instance :
    IsLeast {v | 1 ≤ v ∧ (1 / 2 : ℝ)⁻¹ ≤ boundingFactor v v} (2 + Real.sqrt 2) := by
  have h := isLeast_eValueLimit_of_lt_one (lo := 1 / 4) (hi := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  rwa [eValueLimit_of_lt_one (by norm_num) (by norm_num), eValue_inv_two] at h

/-! ### Quantile transforms and copulas -/

/-- The uniform law on `(0, 1)` has a continuous distribution function. -/
lemma continuous_cdf_uniform : Continuous (cdf (volume.restrict (Ioo (0 : ℝ) 1))) :=
  continuous_cdf_of_measure_singleton _ fun x =>
    le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le

/-- The normal law `N(1, 4)` has a continuous distribution function. -/
lemma continuous_cdf_gaussianReal_one_four : Continuous (cdf (gaussianReal 1 4)) := by
  have : NullSingletonClass (gaussianReal 1 4) := nullSingletonClass_gaussianReal (by norm_num)
  exact continuous_cdf_of_measure_singleton _ fun x => measure_singleton x

/-- **The quantile function of the uniform law is strictly increasing on `(0, 1)`.** -/
theorem strictMonoOn_quantile_uniform :
    StrictMonoOn (quantile (volume.restrict (Ioo (0 : ℝ) 1))) (Ioo 0 1) :=
  strictMonoOn_quantile continuous_cdf_uniform

/-- **Uniform and normal margins with rank correlation `1/2`.** With `ρ = 2 sin(π/12)`, the pair
`(Q_U(Φ(V)), Q_N(Φ(ρ V + √(1 - ρ²) W)))` with a uniform margin on `(0, 1)` and a normal margin
`N(1, 4)` has rank correlation `1/2`, the same as the Gaussian pair, and margins the uniform and
the normal law. -/
theorem rankCorrelation_quantile_instance :
    let ρ := 2 * Real.sin (π * (1 / 2) / 6)
    HasLaw (fun p : ℝ × ℝ => quantile (volume.restrict (Ioo (0 : ℝ) 1))
        (cdf (gaussianReal 0 1) p.1)) (volume.restrict (Ioo (0 : ℝ) 1)) stdNormalPair ∧
      HasLaw (fun p : ℝ × ℝ => quantile (gaussianReal 1 4)
        (cdf (gaussianReal 0 1) (ρ * p.1 + √(1 - ρ ^ 2) * p.2))) (gaussianReal 1 4)
        stdNormalPair ∧
      rankCorrelation (fun p : ℝ × ℝ => quantile (volume.restrict (Ioo (0 : ℝ) 1))
          (cdf (gaussianReal 0 1) p.1))
        (fun p => quantile (gaussianReal 1 4)
          (cdf (gaussianReal 0 1) (ρ * p.1 + √(1 - ρ ^ 2) * p.2))) stdNormalPair = 1 / 2 := by
  intro ρ
  have hρ := (rankCorrelation_gaussian_pair_target (ρS := 1 / 2) ⟨by norm_num, by norm_num⟩).1
  obtain ⟨h1, h2, -⟩ := rankCorrelation_quantile_gaussian_pair hρ continuous_cdf_uniform
    continuous_cdf_gaussianReal_one_four
  exact ⟨h1, h2, rankCorrelation_quantile_gaussian_pair_target ⟨by norm_num, by norm_num⟩
    continuous_cdf_uniform continuous_cdf_gaussianReal_one_four⟩

/-- **The independence copula is the only factor for uncorrelated normal coordinates.** For
`Z` with law `bivariateNormal 0`, uniform and `N(1, 4)` targets, any `C` with
`P(Q_U(Φ(Z₁)) ≤ x, Q_N(Φ(Z₂)) ≤ y) = C(F_U(x), F_N(y))` satisfies `C(u, v) = u v` on `(0, 1)²`. -/
theorem eqOn_mul_of_factor_bivariateNormal_zero {C : ℝ → ℝ → ℝ}
    (hC : ∀ x y, (bivariateNormal 0).real {z | quantile (volume.restrict (Ioo (0 : ℝ) 1))
        (cdf (gaussianReal 0 1) (z 0)) ≤ x ∧
        quantile (gaussianReal 1 4) (cdf (gaussianReal 0 1) (z 1)) ≤ y} =
      C (cdf (volume.restrict (Ioo (0 : ℝ) 1)) x) (cdf (gaussianReal 1 4) y)) :
    ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, C u v = u * v := by
  intro u hu v hv
  have h := eqOn_gaussianCopula_of_factor (P := bivariateNormal 0) (ρ := 0) (by norm_num)
    (Z := id) HasLaw.id continuous_cdf_uniform continuous_cdf_gaussianReal_one_four hC
    (show (u, v) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 from ⟨hu, hv⟩)
  simp only [Function.uncurry_apply_pair] at h
  rw [h, gaussianCopula_zero ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩]

/-- **Uniqueness on the closed square.** For `H(x, y) = F(x) G(y)` with `F = G` the uniform
distribution function, the factors `C₁(u, v) = u v` and `C₂(u, v) = min u 1 v` are continuous
and both factor `H`, so they agree on `[0, 1]²`. -/
theorem eqOn_Icc_instance :
    EqOn (Function.uncurry fun u v : ℝ => u * v) (Function.uncurry fun u v : ℝ => min u 1 * v)
      (Icc 0 1 ×ˢ Icc 0 1) := by
  set F := cdf (volume.restrict (Ioo (0 : ℝ) 1))
  refine eqOn_Icc_of_comp_eq (F := F) (G := F) (H := fun x y => F x * F y)
    continuous_cdf_uniform (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) continuous_cdf_uniform
    (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) (fun _ _ => rfl) (fun x y => ?_)
    (by fun_prop) (by fun_prop)
  rw [min_eq_left (cdf_le_one _ _)]

end IndirectComparisonBias

end BiasAnalysis

end CausalInference
