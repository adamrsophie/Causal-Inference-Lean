/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.RandomEffects
public import CausalInference.Measures.Aggregation

/-!
# Pooling studies with unpredictable bias

Non-randomized studies estimate the treatment effect `θ` with a study-specific bias. Write the
estimate of study `i` as `Yᵢ = θ + μ + (bᵢ + βᵢ) + εᵢ`: `bᵢ` is the true between-study
variation and `εᵢ` the sampling error of the random effects model (`IsRandomEffectsModel`), `μ`
is the mean bias and `βᵢ` the centered, unpredictable part of the bias, with variance `τ_β²`,
uncorrelated with everything else (`IsUnpredictableBias`). Then `bᵢ + βᵢ` and `εᵢ` again form a
random effects model, with between-study variance `τ² + τ_β²` (`isRandomEffectsModel_add_bias`).
Every result on the random effects model applies: the pooled estimate is centered at `θ + μ`
rather than at `θ`, it concentrates there as studies accumulate, and the expected heterogeneity
statistic is inflated by the bias variance.

The bias variance does not shrink with the size of a study, while the sampling variance does, so
the factor by which a standard confidence interval must be widened grows without bound with the
study size (`ciMultiplier`).

## Main definitions

* `IsUnpredictableBias P b ε β τβ2`: the moment conditions on the centered biases.
* `ciMultiplier τβ2 v`: `√(1 + τ_β² / v)`, the ratio of the correct standard error to the
  sampling standard error `√v`.

## Main results

* `isRandomEffectsModel_add_bias`: the biased studies form a random effects model with
  between-study variance `τ² + τ_β²`.
* `integral_variance_ivwEstimate_add_bias`: the random effects pooled estimate has mean
  `θ + μ`, the effect plus the mean bias, and variance `1 / ∑ᵢ 1 / (vᵢ + τ² + τ_β²)`.
* `integral_cochranQ_add_bias`: `E[Q] = (k - 1) + (τ² + τ_β²) c`: the bias variance enters the
  expected heterogeneity exactly as true heterogeneity does.
* `measureReal_abs_ivwEstimate_sub_ge_le`, `one_div_sum_ivWeight_le`: Chebyshev bounds; with all
  `vᵢ + τ² + τ_β² ≤ V`, `P(|θ̂ - (θ + μ)| ≥ c) ≤ V / (k c²)` (`measureReal_abs_sub_ge_le_add_bias`),
  so the pooled estimate converges to the effect plus the mean bias, not to the effect.
* `sqrt_add_eq_ciMultiplier_mul`, `strictMonoOn_ciMultiplier`, `tendsto_ciMultiplier`: with
  sampling variance `K / n`, the multiplier `√(1 + τ_β² n / K)` increases strictly and without
  bound in the study size `n`.
* `nonRandomizedSynthesis_gaussian_example`: in the concrete Gaussian model with two studies of
  variances `0.1` and `0.2`, homogeneous true effects and bias variance `0.3`, the pooled
  estimate has mean `θ + μ` and variance `2/9`, and `E[Q] = 3` instead of `1`.
* `ciMultiplier_examples`: the bias variance `0.607` with sampling variances `0.233` and `0.0233`
  gives multipliers in `(1.89, 1.9)` and `(5.2, 5.21)`.
* `balancedCovariate_oddsRatio_example`: a balanced prognostic covariate with common stratum odds
  ratio `9` and the risks `0.9, 0.5` against `0.5, 0.1` gives the marginal odds ratio `49/9`,
  strictly between `1` and `9` (`oddsRatio_marginal_mem_Ioo_of_one_lt`).

## References

* J. C. Valentine and S. G. Thompson, Issues relating to confounding and meta-analysis when
  including non-randomized studies in systematic reviews on the effects of interventions,
  *Research Synthesis Methods* 4 (2013) 26 to 35.
* J. J. Deeks, J. Dinnes, R. D'Amico, A. J. Sowden, C. Sakarovitch, F. Song, M. Petticrew and
  D. G. Altman, Evaluating non-randomised intervention studies, *Health Technology Assessment* 7
  (2003), number 27.
-/

@[expose] public section

namespace CausalInference

namespace NonRandomizedSynthesis

open MeasureTheory ProbabilityTheory Finset MetaAnalysis Filter

section Model

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {b ε β : ι → Ω → ℝ}
  {τ2 τβ2 : ℝ} {v : ι → ℝ}

variable (P b ε β τβ2) in
/-- The centered biases `βᵢ` are square integrable with mean `0` and variance `τ_β² ≥ 0`,
uncorrelated across studies, with the study effects `b` and with the errors `ε`. -/
structure IsUnpredictableBias : Prop where
  /-- The biases are square integrable. -/
  memLp : ∀ i, MemLp (β i) 2 P
  /-- `E[βᵢ] = 0`. -/
  integral_eq_zero : ∀ i, ∫ ω, β i ω ∂P = 0
  /-- `Var(βᵢ) = τ_β²`. -/
  variance_eq : ∀ i, Var[β i; P] = τβ2
  /-- Biases of different studies are uncorrelated. -/
  cov_ββ : ∀ i j, i ≠ j → cov[β i, β j; P] = 0
  /-- Every study effect is uncorrelated with every bias. -/
  cov_bβ : ∀ i j, cov[b i, β j; P] = 0
  /-- Every bias is uncorrelated with every error. -/
  cov_βε : ∀ i j, cov[β i, ε j; P] = 0
  /-- `τ_β² ≥ 0`. -/
  nonneg : 0 ≤ τβ2

/-- **Unpredictable bias acts as heterogeneity.** Adding centered, uncorrelated biases of
variance `τ_β²` to the study effects of a random effects model gives a random effects model with
between-study variance `τ² + τ_β²`. -/
theorem isRandomEffectsModel_add_bias (h : IsRandomEffectsModel P b ε τ2 v)
    (hβ : IsUnpredictableBias P b ε β τβ2) :
    IsRandomEffectsModel P (fun i => b i + β i) ε (τ2 + τβ2) v := by
  have := h.isProbabilityMeasure
  refine ⟨h.isProbabilityMeasure, fun i => (h.memLp_b i).add (hβ.memLp i), h.memLp_ε,
    fun i => ?_, h.integral_ε, fun i => ?_, h.variance_ε, fun i j hij => ?_, h.cov_εε,
    fun i j => ?_, add_nonneg h.tau_nonneg hβ.nonneg, h.pos⟩
  · rw [Pi.add_def, integral_add ((h.memLp_b i).integrable one_le_two)
      ((hβ.memLp i).integrable one_le_two), h.integral_b, hβ.integral_eq_zero, add_zero]
  · rw [variance_add (h.memLp_b i) (hβ.memLp i), h.variance_b, hβ.variance_eq, hβ.cov_bβ,
      mul_zero, add_zero]
  · rw [covariance_add_left (h.memLp_b i) (hβ.memLp i) ((h.memLp_b j).add (hβ.memLp j)),
      covariance_add_right (h.memLp_b i) (h.memLp_b j) (hβ.memLp j),
      covariance_add_right (hβ.memLp i) (h.memLp_b j) (hβ.memLp j), covariance_comm (β i),
      h.cov_bb i j hij, hβ.cov_bβ, hβ.cov_bβ, hβ.cov_ββ i j hij]
    ring
  · rw [covariance_add_left (h.memLp_b i) (hβ.memLp i) (h.memLp_ε j), h.cov_bε, hβ.cov_βε,
      add_zero]

/-- A random effects model with the study effects removed: homogeneous true effects. -/
theorem isRandomEffectsModel_zero_effects (h : IsRandomEffectsModel P b ε τ2 v) :
    IsRandomEffectsModel P (fun _ _ => 0) ε 0 v := by
  have := h.isProbabilityMeasure
  refine ⟨h.isProbabilityMeasure, fun _ => memLp_const 0, h.memLp_ε, fun _ => by simp,
    h.integral_ε, fun _ => ?_, h.variance_ε, fun _ _ _ => ?_, h.cov_εε, fun _ _ => ?_, le_rfl,
    h.pos⟩
  · exact variance_zero P
  · exact covariance_const_left 0
  · exact covariance_const_left 0

variable [Fintype ι]

/-- **The pooled estimate is centered at the effect plus the mean bias.** Under unpredictable
bias with mean `μ`, the random effects pooled estimate with the inflated variances
`vᵢ + τ² + τ_β²` has mean `θ + μ` and variance `1 / ∑ᵢ 1 / (vᵢ + τ² + τ_β²)`. -/
theorem integral_variance_ivwEstimate_add_bias [Nonempty ι] (h : IsRandomEffectsModel P b ε τ2 v)
    (hβ : IsUnpredictableBias P b ε β τβ2) (θ μ : ℝ) :
    ∫ ω, ivwEstimate (fun i => v i + (τ2 + τβ2))
        (fun i => θ + μ + (b i ω + β i ω) + ε i ω) ∂P = θ + μ ∧
      Var[fun ω => ivwEstimate (fun i => v i + (τ2 + τβ2))
        (fun i => θ + μ + (b i ω + β i ω) + ε i ω); P] =
        1 / ∑ i, ivWeight (fun i => v i + (τ2 + τβ2)) i :=
  (isRandomEffectsModel_add_bias h hβ).integral_variance_ivwEstimate (θ + μ)

/-- **Bias variance inflates the heterogeneity statistic**: with the within-study weights,
`E[Q] = (k - 1) + (τ² + τ_β²) c`, `c = cochranQSlope v`. -/
theorem integral_cochranQ_add_bias [Nonempty ι] (h : IsRandomEffectsModel P b ε τ2 v)
    (hβ : IsUnpredictableBias P b ε β τβ2) (θ μ : ℝ) :
    ∫ ω, cochranQ v (fun i => θ + μ + (b i ω + β i ω) + ε i ω) ∂P =
      (Fintype.card ι - 1) + (τ2 + τβ2) * cochranQSlope v :=
  ((isRandomEffectsModel_add_bias h hβ).integral_cochranQ (θ + μ)).2

/-- **Chebyshev's bound for the random effects pooled estimate.** -/
theorem measureReal_abs_ivwEstimate_sub_ge_le [Nonempty ι] (h : IsRandomEffectsModel P b ε τ2 v)
    (θ : ℝ) {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ |ivwEstimate (fun i => v i + τ2) (fun i => θ + b i ω + ε i ω) - θ|} ≤
      (1 / ∑ i, ivWeight (fun i => v i + τ2) i) / c ^ 2 := by
  have := h.isProbabilityMeasure
  obtain ⟨hmean, hvar⟩ := h.integral_variance_ivwEstimate θ
  have hX : MemLp (fun ω => ivwEstimate (fun i => v i + τ2) fun i => θ + b i ω + ε i ω) 2 P := by
    simp only [ivwEstimate_eq_sum]
    exact memLp_finsetSum _ fun i _ => (h.memLp θ i).const_mul _
  have hC := meas_ge_le_variance_div_sq hX hc
  rw [hmean, hvar] at hC
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (hvar ▸ variance_nonneg _ _) (sq_nonneg c)) hC

/-- If every variance is at most `V`, the inverse of the total inverse variance weight is at most
`V / k`. -/
theorem one_div_sum_ivWeight_le [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) {V : ℝ}
    (hV : ∀ i, w i ≤ V) : 1 / ∑ i, ivWeight w i ≤ V / Fintype.card ι := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hV0 : 0 < V := (hw i₀).trans_le (hV i₀)
  have hk : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hS : (Fintype.card ι : ℝ) / V ≤ ∑ i, ivWeight w i := by
    have : ∀ i ∈ (univ : Finset ι), 1 / V ≤ ivWeight w i := fun i _ =>
      one_div_le_one_div_of_le (hw i) (hV i)
    have := Finset.card_nsmul_le_sum univ _ _ this
    rw [nsmul_eq_mul, Finset.card_univ] at this
    rwa [div_eq_mul_one_div]
  rw [div_le_div_iff₀ ((div_pos hk hV0).trans_le hS) hk, one_mul]
  calc (Fintype.card ι : ℝ) = Fintype.card ι / V * V := by field_simp
    _ ≤ (∑ i, ivWeight w i) * V := by gcongr
    _ = V * ∑ i, ivWeight w i := mul_comm _ _

/-- **The pooled estimate converges to the effect plus the mean bias.** If every
`vᵢ + τ² + τ_β²` is at most `V`, then `P(|θ̂ - (θ + μ)| ≥ c) ≤ V / (k c²)`, which tends to `0` as
the number `k` of studies grows. -/
theorem measureReal_abs_sub_ge_le_add_bias [Nonempty ι] (h : IsRandomEffectsModel P b ε τ2 v)
    (hβ : IsUnpredictableBias P b ε β τβ2) (θ μ : ℝ) {c V : ℝ} (hc : 0 < c)
    (hV : ∀ i, v i + (τ2 + τβ2) ≤ V) :
    P.real {ω | c ≤ |ivwEstimate (fun i => v i + (τ2 + τβ2))
        (fun i => θ + μ + (b i ω + β i ω) + ε i ω) - (θ + μ)|} ≤
      V / (Fintype.card ι * c ^ 2) := by
  have h' := isRandomEffectsModel_add_bias h hβ
  refine (measureReal_abs_ivwEstimate_sub_ge_le h' (θ + μ) hc).trans ?_
  rw [← div_div]
  exact div_le_div_of_nonneg_right (one_div_sum_ivWeight_le
    (fun i => add_pos_of_pos_of_nonneg (h'.pos i) h'.tau_nonneg) hV) (sq_nonneg c)

end Model

/-! ### The confidence interval multiplier -/

/-- The ratio `√(1 + τ_β² / v)` of the standard error `√(v + τ_β²)` that allows for a bias
variance `τ_β²` to the sampling standard error `√v`. -/
noncomputable def ciMultiplier (τβ2 v : ℝ) : ℝ := Real.sqrt (1 + τβ2 / v)

/-- The correct standard error is the sampling standard error times the multiplier. -/
theorem sqrt_add_eq_ciMultiplier_mul (τβ2 : ℝ) {v : ℝ} (hv : 0 < v) :
    Real.sqrt (v + τβ2) = ciMultiplier τβ2 v * Real.sqrt v := by
  rw [ciMultiplier, ← Real.sqrt_mul' _ hv.le]
  congr 1
  field_simp

/-- **The multiplier grows with the study size**: with sampling variance `K / n`, the multiplier
`ciMultiplier τ_β² (K / n)` is strictly increasing in `n > 0` when `τ_β² > 0`. -/
theorem strictMonoOn_ciMultiplier {τβ2 K : ℝ} (hτ : 0 < τβ2) (hK : 0 < K) :
    StrictMonoOn (fun n : ℝ => ciMultiplier τβ2 (K / n)) (Set.Ioi 0) := by
  intro m hm n hn hmn
  simp only [ciMultiplier]
  have hm0 : (0 : ℝ) < m := hm
  rw [div_div_eq_mul_div, div_div_eq_mul_div]
  apply Real.sqrt_lt_sqrt (by positivity)
  gcongr

/-- **The multiplier is unbounded in the study size.** -/
theorem tendsto_ciMultiplier {τβ2 K : ℝ} (hτ : 0 < τβ2) (hK : 0 < K) :
    Tendsto (fun n : ℕ => ciMultiplier τβ2 (K / n)) atTop atTop := by
  have h : Tendsto (fun n : ℕ => 1 + τβ2 / K * (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos hτ hK))
  refine (Real.tendsto_sqrt_atTop.comp h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, ciMultiplier]
  congr 1
  have : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

/-! ### Numerical instances -/

/-- **The Gaussian instance.** Two studies with sampling variances `0.1` and `0.2`, homogeneous
true effects, mean bias `μ` and centered Gaussian biases of variance `0.3`: the pooled estimate
has mean `θ + μ` and variance `2/9`, and `E[Q] = 3`, whereas `E[Q] = 1` without bias. -/
theorem nonRandomizedSynthesis_gaussian_example (θ μ : ℝ) :
    let P := (Measure.pi fun _ : Fin 2 => gaussianReal 0 (0.3 : ℝ).toNNReal).prod
      (Measure.pi fun i => gaussianReal 0 ((![0.1, 0.2] : Fin 2 → ℝ) i).toNNReal)
    let Y := fun (ω : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (i : Fin 2) => θ + μ + (0 + ω.1 i) + ω.2 i
    ∫ ω, ivwEstimate (fun i => ![0.1, 0.2] i + (0 + 0.3)) (Y ω) ∂P = θ + μ ∧
      Var[fun ω => ivwEstimate (fun i => ![0.1, 0.2] i + (0 + 0.3)) (Y ω); P] = 2 / 9 ∧
      ∫ ω, cochranQ ![0.1, 0.2] (Y ω) ∂P = 3 := by
  intro P Y
  have hv : ∀ i, 0 < (![0.1, 0.2] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> norm_num
  have hG := (isGaussianRandomEffectsModel_prod hv (τ2 := 0.3) (by norm_num)).isRandomEffectsModel
  have hβ : IsUnpredictableBias P (fun _ _ => 0) (fun i ω => ω.2 i) (fun i ω => ω.1 i) 0.3 := by
    have := hG.isProbabilityMeasure
    exact ⟨hG.memLp_b, hG.integral_b, hG.variance_b, hG.cov_bb,
      fun _ _ => covariance_const_left 0, hG.cov_bε, by norm_num⟩
  have h0 := isRandomEffectsModel_zero_effects hG
  obtain ⟨h1, h2⟩ := integral_variance_ivwEstimate_add_bias h0 hβ θ μ
  have h3 := integral_cochranQ_add_bias h0 hβ θ μ
  refine ⟨h1, ?_, ?_⟩
  · rw [h2]
    norm_num [ivWeight, Fin.sum_univ_two]
  · rw [h3]
    norm_num [cochranQSlope, ivWeight, Fin.sum_univ_two]

/-- **Multipliers for a bias variance of `0.607`**: sampling variances `0.233` and `0.0233` give
multipliers in `(1.89, 1.9)` and `(5.2, 5.21)`; the second is ten times the study size of the
first. -/
theorem ciMultiplier_examples :
    (1.89 < ciMultiplier 0.607 0.233 ∧ ciMultiplier 0.607 0.233 < 1.9) ∧
      (5.2 < ciMultiplier 0.607 0.0233 ∧ ciMultiplier 0.607 0.0233 < 5.21) := by
  simp only [ciMultiplier]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

open EffectMeasure in
/-- **A balanced prognostic covariate changes the odds ratio.** Two equally frequent strata with
risks `0.9` and `0.5` under treatment and `0.5` and `0.1` under control share the odds ratio `9`;
the marginal risks are `0.7` and `0.3` and the marginal odds ratio is `49/9`, in `(5.44, 5.45)`,
strictly between `1` and `9`. -/
theorem balancedCovariate_oddsRatio_example :
    (∀ v : Bool, oddsRatio (if v then 0.5 else 0.9) (if v then 0.1 else 0.5) = 9) ∧
      standardizedRisk (fun _ : Bool => 1 / 2) (fun v => if v then 0.5 else 0.9) = 0.7 ∧
      standardizedRisk (fun _ : Bool => 1 / 2) (fun v => if v then 0.1 else 0.5) = 0.3 ∧
      oddsRatio 0.7 0.3 = 49 / 9 ∧ (5.44 < (49 / 9 : ℝ) ∧ (49 / 9 : ℝ) < 5.45) ∧
      oddsRatio 0.7 0.3 ∈ Set.Ioo 1 9 := by
  have hs1 : standardizedRisk (fun _ : Bool => (1 : ℝ) / 2)
      (fun v => if v then 0.5 else 0.9) = 0.7 := by
    norm_num [standardizedRisk]
  have hs0 : standardizedRisk (fun _ : Bool => (1 : ℝ) / 2)
      (fun v => if v then 0.1 else 0.5) = 0.3 := by
    norm_num [standardizedRisk]
  have hOR : ∀ v : Bool, oddsRatio (if v then 0.5 else 0.9) (if v then 0.1 else 0.5) = 9 := by
    intro v; cases v <;> norm_num [oddsRatio, odds]
  refine ⟨hOR, hs1, hs0, by norm_num [oddsRatio, odds], by norm_num, ?_⟩
  rw [← hs1, ← hs0]
  refine oddsRatio_marginal_mem_Ioo_of_one_lt ⟨fun _ => by norm_num, by norm_num⟩
    (by norm_num) (fun v _ => by cases v <;> norm_num) (fun v _ => by cases v <;> norm_num)
    (fun v _ => by cases v <;> norm_num) (fun v _ => hOR v) ⟨true, false, ?_, ?_, ?_⟩ <;>
    norm_num

end NonRandomizedSynthesis

end CausalInference
