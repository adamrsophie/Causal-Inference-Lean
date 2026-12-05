/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.LikelihoodTestsLocal
public import CausalInference.Estimation.BernoulliLikelihoodTests
public import CausalInference.Estimation.LikelihoodInvariance

/-!
# Noncentral chi-squared and local test examples

## Main definitions

* `bernoulliLocalFamily`: the Bernoulli model in one Euclidean coordinate.
* `bernoulliLocalFit`: the Bernoulli sample proportion clipped to `[1/4, 3/4]`.

## Main results

* `noncentral_two_three_moments`: noncentrality three and two degrees of freedom give
  mean five and variance sixteen.
* `noncentral_correlated_gaussian_example`, `noncentral_projection_example`: inverse
  covariance and projection quadratic forms with nonzero means.
* `bernoulli_local_tests`: the three likelihood tests of a fair Bernoulli parameter have
  the noncentral chi-squared limit with one degree of freedom and noncentrality four
  along the unit local direction.

## References

* N. L. Johnson, S. Kotz and N. Balakrishnan (1995), Continuous Univariate Distributions,
  Volume 2, second edition, Wiley.
* A. W. van der Vaart (1998), Asymptotic Statistics, Cambridge University Press.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Matrix Metric Set
open scoped Topology NNReal ENNReal ProbabilityTheory

namespace CausalInference
namespace LikelihoodTestsLocalExamples

/-- The noncentral chi-squared law with two degrees of freedom and noncentrality three
has mean five and variance sixteen. -/
theorem noncentral_two_three_moments :
    (∫ x, x ∂noncentralChiSquared 2 3) = 5 ∧ Var[id; noncentralChiSquared 2 3] = 16 := by
  have h := (noncentralChiSquared_moments 2 3).2
  norm_num at h
  exact h

/-- A shift of length `√3` along the second axis gives the noncentral law with
two degrees of freedom and noncentrality three. -/
theorem noncentral_second_axis_example :
    (multivariateGaussian (EuclideanSpace.single (1 : Fin 2) (√(3 : ℝ))) 1).map
      (fun x ↦ ‖x‖ ^ 2) = noncentralChiSquared 2 3 := by
  rw [multivariateGaussian_map_norm_sq_noncentral]
  simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- The central law is recovered with two degrees of freedom and zero noncentrality. -/
theorem noncentral_two_zero_example : noncentralChiSquared 2 0 = chiSquared 2 :=
  noncentralChiSquared_zero 2

private theorem noncentral_example_cov_posDef :
    (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · have h : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra! h
      exact hz (funext fun i ↦ by fin_cases i <;> simp [h])
    have hpos : 0 < (z 0) ^ 2 + (z 1) ^ 2 := by
      rcases h with h | h
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val_zero,
      cons_val_one, cons_val_fin_one]
    nlinarith [sq_nonneg (z 0 + z 1)]

private theorem noncentral_example_cov_inv :
    (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      (1 / 3 : ℝ) • !![2, -1; -1, 2] := by
  apply inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- A Gaussian with mean `(1, 1)` and covariance with diagonal entries two and off-diagonal
entries one has inverse covariance quadratic form with noncentrality `2/3`. -/
theorem noncentral_correlated_gaussian_example :
    (multivariateGaussian (WithLp.toLp 2 ![1, 1]) (!![2, 1; 1, 2] :
      Matrix (Fin 2) (Fin 2) ℝ)).map (quadForm (!![2, 1; 1, 2] :
        Matrix (Fin 2) (Fin 2) ℝ)⁻¹) = noncentralChiSquared 2 (2 / 3) := by
  rw [multivariateGaussian_map_quadForm_inv_noncentral noncentral_example_cov_posDef,
    noncentral_example_cov_inv]
  congr 1
  apply NNReal.eq
  norm_num [quadForm, dotProduct, mulVec, Fin.sum_univ_two, Real.coe_toNNReal']

/-- The mean of the inverse covariance quadratic form in the two-dimensional Gaussian is
`8/3`. -/
theorem noncentral_correlated_gaussian_mean :
    (∫ z, quadForm (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ z
      ∂multivariateGaussian (WithLp.toLp 2 ![1, 1]) !![2, 1; 1, 2]) = 8 / 3 := by
  have h := (noncentralChiSquared_moments 2 (2 / 3)).2.1
  rw [← noncentral_correlated_gaussian_example,
    integral_map (continuous_quadForm _).measurable.aemeasurable (by fun_prop)] at h
  norm_num at h
  exact h

/-- Projecting the identity covariance Gaussian with mean `(3, 5)` onto the first axis
gives a squared norm with one degree of freedom and noncentrality nine. -/
theorem noncentral_projection_example :
    (multivariateGaussian (WithLp.toLp 2 ![3, 5]) (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
      (quadForm !![1, 0; 0, 0]) = noncentralChiSquared 1 9 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  have hs : Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hA : A * 1 * A = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hr : (A * 1).trace = (1 : ℝ) := by norm_num [A, Matrix.trace, Fin.sum_univ_two]
  rw [multivariateGaussian_map_quadForm_projection_noncentral Matrix.PosDef.one hs hA
    (r := 1) (by simpa only [Nat.cast_one] using hr)]
  norm_num [A, quadForm, mulVec, dotProduct, Fin.sum_univ_two]

open ParametricFamily

/-- The Bernoulli family parametrized by the only coordinate of `ℝ¹`. -/
noncomputable def bernoulliLocalFamily : ParametricFamily (Fin 1 → ℝ) Bool :=
  bernoulli.reparam (fun θ ↦ θ 0) {θ | θ 0 ∈ bernoulli.Θ} (fun _ h ↦ h)

instance : IsFiniteMeasure bernoulliLocalFamily.ν :=
  inferInstanceAs (IsFiniteMeasure bernoulli.ν)

/-- The fair Bernoulli parameter. -/
noncomputable def bernoulliLocalNull : Fin 1 → ℝ := fun _ ↦ 1 / 2

/-- The fair Bernoulli parameter belongs to the model. -/
theorem bernoulliLocalNull_mem : bernoulliLocalNull ∈ bernoulliLocalFamily.Θ := by
  change (1 / 2 : ℝ) ∈ Set.Ioo 0 1
  norm_num

private theorem bernoulliLocalTheta_open : IsOpen bernoulliLocalFamily.Θ :=
  isOpen_Ioo.preimage (continuous_apply 0)

private theorem bernoulliLocal_law (θ : Fin 1 → ℝ) :
    bernoulliLocalFamily.law θ = bernoulli.law (θ 0) := rfl

private theorem bernoulliLocal_density_smooth (x : Bool) :
    ContDiff ℝ 2 (fun θ ↦ bernoulliLocalFamily.density θ x) := by
  change ContDiff ℝ 2 (fun θ : Fin 1 → ℝ ↦ bernoulli.density (θ 0) x)
  cases x
  · exact contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)
  · exact contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0

private theorem bernoulliLocal_density_pos {θ : Fin 1 → ℝ}
    (hθ : θ ∈ bernoulliLocalFamily.Θ) (x : Bool) :
    0 < bernoulliLocalFamily.density θ x := bernoulli_density_pos hθ x

private theorem bernoulliLocal_partial (θ : Fin 1 → ℝ) (x : Bool) (j : Fin 1) :
    bernoulliLocalFamily.partialDeriv j θ x = bernoulli.densityDeriv (θ 0) x := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  change deriv (fun t ↦ bernoulli.density (Function.update θ 0 t 0) x) (θ 0) = _
  simp only [Function.update_self, densityDeriv]

private theorem bernoulliLocal_score (θ : Fin 1 → ℝ) (x : Bool) (j : Fin 1) :
    bernoulliLocalFamily.scoreVec θ x j = bernoulli.score (θ 0) x := by
  rw [scoreVec, bernoulliLocal_partial]
  rfl

private theorem bernoulliLocal_ball :
    ball bernoulliLocalNull (1 / 2) ⊆ bernoulliLocalFamily.Θ := by
  intro θ hθ
  have h := lt_of_le_of_lt (dist_le_pi_dist θ bernoulliLocalNull 0) (mem_ball.mp hθ)
  change θ 0 ∈ Set.Ioo (0 : ℝ) 1
  rw [Real.dist_eq, abs_lt] at h
  change -(1 / 2 : ℝ) < θ 0 - 1 / 2 ∧ θ 0 - 1 / 2 < 1 / 2 at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem bernoulliLocal_regular :
    bernoulliLocalFamily.IsRegularAtVec bernoulliLocalNull := by
  have := isProbabilityMeasure_law bernoulliLocalNull_mem
  refine ⟨?_, ⟨1 / 2, by norm_num, bernoulliLocal_ball,
    ae_of_all _ fun x ↦ (bernoulliLocal_density_smooth x).contDiffOn, fun _ ↦ 1, fun _ ↦ 0,
    integrable_const _, integrable_const _, ae_of_all _ fun x θ _ j k ↦ ⟨?_, ?_⟩⟩,
    fun _ ↦ MemLp.of_discrete⟩
  · filter_upwards [bernoulliLocalTheta_open.mem_nhds bernoulliLocalNull_mem] with θ hθ x
    exact iff_of_true (bernoulliLocal_density_pos hθ x)
      (bernoulliLocal_density_pos bernoulliLocalNull_mem x)
  · rw [bernoulliLocal_partial, bernoulli_densityDeriv]
    cases x <;> norm_num
  · simp only [partialDeriv2, bernoulliLocal_partial, bernoulli_densityDeriv, deriv_const,
      abs_zero, le_refl]

private theorem bernoulliLocal_scoreRegular :
    bernoulliLocalFamily.IsScoreRegularVec bernoulliLocalNull (1 / 4) := by
  have := isProbabilityMeasure_law bernoulliLocalNull_mem
  have hpos θ (hθ : θ ∈ ball bernoulliLocalNull (1 / 2)) x :=
    bernoulliLocal_density_pos (bernoulliLocal_ball hθ) x
  have hsub : closedBall bernoulliLocalNull (1 / 4) ⊆ ball bernoulliLocalNull (1 / 2) :=
    closedBall_subset_ball (by norm_num)
  have hcont x : ContinuousOn (fun θ ↦ bernoulliLocalFamily.hessianLogLik 0 0 θ x)
      (closedBall bernoulliLocalNull (1 / 4)) :=
    (continuousOn_hessianLogLik_of_contDiffOn (bernoulliLocal_density_smooth x).contDiffOn
      (fun θ hθ ↦ hpos θ hθ x) 0 0).mono hsub
  have hBound x : ∃ C : ℝ, ∀ θ ∈ closedBall bernoulliLocalNull (1 / 4),
      ‖bernoulliLocalFamily.hessianLogLik 0 0 θ x‖ ≤ C :=
    (isCompact_closedBall bernoulliLocalNull (1 / 4)).exists_bound_of_continuousOn (hcont x)
  choose C hC using hBound
  refine IsScoreRegularVec.of_contDiffOn (ε := 1 / 2) (by norm_num) (by norm_num)
    (ae_of_all _ fun x ↦ (bernoulliLocal_density_smooth x).contDiffOn)
    (ae_of_all _ fun x θ hθ ↦ hpos θ hθ x) .of_discrete (fun _ _ _ _ ↦ .of_discrete)
    (H := C) Integrable.of_finite (ae_of_all _ fun x θ hθ j k ↦ ?_)
  rw [Subsingleton.elim j 0, Subsingleton.elim k 0, ← Real.norm_eq_abs]
  exact hC x θ hθ

private theorem bernoulliLocal_information {θ : Fin 1 → ℝ} (hθ : θ ∈ bernoulliLocalFamily.Θ) :
    bernoulliLocalFamily.fisherInfoMatrix θ =
      Matrix.of (fun _ _ ↦ 1 / (θ 0 * (1 - θ 0))) := by
  ext j k
  simp only [fisherInfoMatrix, Matrix.of_apply, bernoulliLocal_score, bernoulliLocal_law]
  have h := bernoulli_fisherInfo hθ
  simpa only [fisherInfo, pow_two] using h

/-- The Fisher information at the fair Bernoulli parameter is four. -/
theorem bernoulliLocal_information_null :
    bernoulliLocalFamily.fisherInfoMatrix bernoulliLocalNull =
      (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [bernoulliLocal_information bernoulliLocalNull_mem]
  ext j k
  fin_cases j; fin_cases k; norm_num [bernoulliLocalNull]

private theorem bernoulliLocal_information_pos :
    (bernoulliLocalFamily.fisherInfoMatrix bernoulliLocalNull).PosDef := by
  have hd : (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = diagonal (fun _ ↦ 4) := by
    ext i j
    fin_cases i; fin_cases j; norm_num
  rw [bernoulliLocal_information_null, hd, posDef_diagonal_iff]
  intro i
  norm_num

/-- The Bernoulli sample mean clipped to the compact interval `[1/4, 3/4]`. -/
noncomputable def bernoulliLocalFit (n : ℕ) (x : Fin n → Bool) : Fin 1 → ℝ :=
  fun _ ↦ max (1 / 4) (min (3 / 4) (bernoulliSampleMean n x))

private theorem bernoulliLocal_fit_measurable (n : ℕ) : Measurable (bernoulliLocalFit n) :=
  Measurable.of_eval fun _ ↦ measurable_const.max
    (measurable_const.min (measurable_bernoulliSampleMean n))

private theorem bernoulliLocal_fit_observations {Ω : Type*} (O : ℕ → Ω → Bool)
    (n : ℕ) (ω : Ω) :
    bernoulliLocalFit n (fun i ↦ O i ω) =
      fun _ ↦ max (1 / 4) (min (1 - 1 / 4) (sampleMean successIndicator O n ω)) := by
  funext j
  change max (1 / 4 : ℝ) (min (3 / 4) (bernoulliSampleMean n (fun i ↦ O i ω))) = _
  norm_num [bernoulliSampleMean, sampleMean, Finset.sum_range]

private theorem bernoulliLocal_fit_mem (n : ℕ) (x : Fin n → Bool) :
    bernoulliLocalFit n x ∈ bernoulliLocalFamily.Θ := by
  change max (1 / 4 : ℝ) (min (3 / 4) (bernoulliSampleMean n x)) ∈ Set.Ioo 0 1
  refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) ?_⟩
  exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)

private theorem bernoulliLocal_fit_information_measurable (n : ℕ) :
    Measurable (fun x ↦ (bernoulliLocalFamily.fisherInfoMatrix (bernoulliLocalFit n x) :
      Fin 1 → Fin 1 → ℝ)) := by
  have hI x := bernoulliLocal_information (bernoulliLocal_fit_mem n x)
  simp only [hI]
  refine Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ ?_
  have h := (measurable_pi_apply (0 : Fin 1)).comp (bernoulliLocal_fit_measurable n)
  exact measurable_const.div (h.mul (measurable_const.sub h))

private theorem bernoulliLocal_information_continuous :
    ContinuousAt (fun θ ↦ (bernoulliLocalFamily.fisherInfoMatrix θ : Fin 1 → Fin 1 → ℝ))
      bernoulliLocalNull := by
  have hθ : Continuous (fun θ : Fin 1 → ℝ ↦ θ 0 * (1 - θ 0)) := by fun_prop
  have h0 : bernoulliLocalNull 0 * (1 - bernoulliLocalNull 0) ≠ 0 := by
    norm_num [bernoulliLocalNull]
  have hc : ContinuousAt (fun θ : Fin 1 → ℝ ↦ 1 / (θ 0 * (1 - θ 0))) bernoulliLocalNull :=
    continuousAt_const.div hθ.continuousAt h0
  have hc' : Continuous (fun y : ℝ ↦ (fun _ _ ↦ y : Fin 1 → Fin 1 → ℝ)) := by fun_prop
  refine (hc'.continuousAt.comp hc).congr_of_eventuallyEq ?_
  filter_upwards [bernoulliLocalTheta_open.mem_nhds bernoulliLocalNull_mem] with θ hθ
  exact bernoulliLocal_information hθ

private theorem bernoulliLocal_noncentrality :
    (quadForm (bernoulliLocalFamily.fisherInfoMatrix bernoulliLocalNull)
      (WithLp.toLp 2 (1 : Fin 1 → ℝ))).toNNReal = 4 := by
  rw [bernoulliLocal_information bernoulliLocalNull_mem]
  norm_num [quadForm, dotProduct, mulVec, bernoulliLocalNull, Fin.sum_univ_one]

private theorem bernoulliLocal_logLik_measurable :
    Measurable (fun p : (Fin 1 → ℝ) × Bool ↦ bernoulliLocalFamily.logLik p.1 p.2) := by
  have he : Measurable (fun p : (Fin 1 → ℝ) × Bool ↦ (p.1 0, p.2)) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
  exact measurable_bernoulli_logLik.comp he

private theorem bernoulliLocal_constraints {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {O : ℕ → Ω → Bool} (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = bernoulli.law (1 / 2)) :
    TendstoInMeasure P (fun n ω ↦ bernoulliLocalFit n fun i ↦ O i ω) atTop
      (fun _ ↦ bernoulliLocalNull) ∧
    WithProbTendingToOne P (fun n ↦ {ω | ∑ i ∈ range n,
      bernoulliLocalFamily.scoreVec (bernoulliLocalFit n fun i ↦ O i ω) (O i ω) = 0}) := by
  have hε : (0 : ℝ) < 1 / 4 := by norm_num
  have hε2 : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
  have hp₀ : (1 / 2 : ℝ) ∈ Set.Ioo (1 / 4) (1 - 1 / 4) := by norm_num
  have hθ := bernoulli_clip_isConsistent hε hε2 hO ⟨hp₀.1.le, hp₀.2.le⟩ hlaw
  refine ⟨?_, ?_⟩
  · refine tendstoInMeasure_pi
      (X := fun j n ω ↦ bernoulliLocalFit n (fun i ↦ O i ω) j) fun j ↦ ?_
    exact hθ.congr_left fun n ↦ ae_of_all _ fun ω ↦
      (congrFun (bernoulliLocal_fit_observations O n ω) j).symm
  · refine (bernoulli_clip_root hε hε2 hO hp₀ hlaw).mono fun n ω hω ↦ ?_
    change (∑ i ∈ range n, bernoulliLocalFamily.scoreVec
      (bernoulliLocalFit n fun i ↦ O i ω) (O i ω)) = 0
    funext j
    simp only [Finset.sum_apply, bernoulliLocal_score, bernoulliLocal_fit_observations,
      Pi.zero_apply]
    exact hω

/-- The score sum for a fair Bernoulli null has mean four and covariance four in the
Gaussian limit along the unit local direction. -/
theorem bernoulli_local_score_sum :
    TendstoInDistribution (bernoulliLocalFamily.scoreSumLocal bernoulliLocalNull) atTop id
      (fun n ↦ (bernoulliLocalFamily.localAlternativeSampleLaw bernoulliLocalNull_mem 1 n :
        Measure _))
      (multivariateGaussian (WithLp.toLp 2 (4 : Fin 1 → ℝ)) ((4 : ℝ) • 1)) := by
  have := isProbabilityMeasure_law bernoulliLocalNull_mem
  obtain ⟨Ω, _, P, O, hP, -, hO, hlaw⟩ :=
    exists_isIIDSample (bernoulliLocalFamily.law bernoulliLocalNull)
  have ht := scoreSumLocal_tendstoInDistribution hO (hlaw 0).map_eq bernoulliLocal_regular
    bernoulliLocal_scoreRegular bernoulliLocal_information_pos
    (lineMeasurable_of_discrete bernoulliLocalFamily bernoulliLocalNull (1 : Fin 1 → ℝ))
  rw [bernoulliLocal_information_null, smul_mulVec, one_mulVec] at ht
  have h4 : (4 : ℝ) • (1 : Fin 1 → ℝ) = (4 : Fin 1 → ℝ) := by ext i; simp
  rw [h4] at ht
  exact ht

/-- Along the positive unit direction from a fair Bernoulli null, the Wald test with
estimated information, the score test and the likelihood ratio test all converge to
the noncentral chi-squared law with one degree of freedom and noncentrality four. -/
theorem bernoulli_local_tests :
    let Q (n : ℕ) : Measure (Fin n → Bool) :=
      bernoulliLocalFamily.localAlternativeSampleLaw bernoulliLocalNull_mem 1 n
    TendstoInDistribution (fun n ↦ waldStatVec (fun _ ↦ bernoulliLocalFit n)
        bernoulliLocalNull (fun _ x ↦ bernoulliLocalFamily.fisherInfoMatrix
          (bernoulliLocalFit n x)) n) atTop id Q (noncentralChiSquared 1 4) ∧
      TendstoInDistribution (bernoulliLocalFamily.scoreStatVecLocal bernoulliLocalNull)
        atTop id Q (noncentralChiSquared 1 4) ∧
      TendstoInDistribution (bernoulliLocalFamily.lrStatVecLocal bernoulliLocalFit
        bernoulliLocalNull) atTop id Q (noncentralChiSquared 1 4) := by
  dsimp only []
  have := isProbabilityMeasure_law bernoulliLocalNull_mem
  obtain ⟨Ω, _, P, O, hP, -, hO, hlaw⟩ :=
    exists_isIIDSample (bernoulliLocalFamily.law bernoulliLocalNull)
  have h0 : P.map (O 0) = bernoulli.law (1 / 2) := (hlaw 0).map_eq
  obtain ⟨hθ, hroot⟩ := bernoulliLocal_constraints hO h0
  have hm := lineMeasurable_of_discrete bernoulliLocalFamily bernoulliLocalNull
  have hw := waldStatVec_fisherInfo_tendstoInDistribution_local hO (hlaw 0).map_eq
    bernoulliLocal_regular bernoulliLocal_scoreRegular bernoulliLocal_information_pos hm
    bernoulliLocal_fit_measurable hθ hroot 1 bernoulliLocal_fit_information_measurable
    bernoulliLocal_information_continuous
  have hs := scoreStatVec_tendstoInDistribution_local hO (hlaw 0).map_eq
    bernoulliLocal_regular bernoulliLocal_scoreRegular bernoulliLocal_information_pos hm
    bernoulliLocal_fit_measurable hθ hroot 1
  have hl := lrStatVec_tendstoInDistribution_local hO (hlaw 0).map_eq
    bernoulliLocal_regular bernoulliLocal_scoreRegular bernoulliLocal_information_pos hm
    bernoulliLocal_fit_measurable hθ hroot bernoulliLocal_logLik_measurable 1
  rw [bernoulliLocal_noncentrality] at hw hs hl
  exact ⟨hw, hs, hl⟩

/-- The common rejection probability limit for each test at a fixed critical value is
the corresponding upper tail of the noncentral law. -/
theorem bernoulli_local_power (c : ℝ) :
    let A (n : ℕ) := waldStatVec (fun _ ↦ bernoulliLocalFit n) bernoulliLocalNull
      (fun _ x ↦ bernoulliLocalFamily.fisherInfoMatrix (bernoulliLocalFit n x)) n
    let Q (n : ℕ) := (bernoulliLocalFamily.pi n).law
      (bernoulliLocalNull + (√(n : ℝ))⁻¹ • (1 : Fin 1 → ℝ))
    Tendsto (fun n ↦ Q n {x | c < A n x}) atTop (𝓝 (noncentralChiSquared 1 4 (Ioi c))) ∧
      Tendsto (fun n ↦ Q n {x | c < bernoulliLocalFamily.scoreStatVecLocal
        bernoulliLocalNull n x}) atTop (𝓝 (noncentralChiSquared 1 4 (Ioi c))) ∧
      Tendsto (fun n ↦ Q n {x | c < bernoulliLocalFamily.lrStatVecLocal bernoulliLocalFit
        bernoulliLocalNull n x}) atTop (𝓝 (noncentralChiSquared 1 4 (Ioi c))) := by
  have hΘ := bernoulliLocal_regular.mem_nhds
  obtain ⟨hw, hs, hl⟩ := bernoulli_local_tests
  have hlam := bernoulliLocal_noncentrality
  rw [← hlam] at hw hs hl
  have a := tendsto_rejectionProbability_local hΘ (1 : Fin 1 → ℝ) hw c
  have b := tendsto_rejectionProbability_local hΘ (1 : Fin 1 → ℝ) hs c
  have d := tendsto_rejectionProbability_local hΘ (1 : Fin 1 → ℝ) hl c
  rw [hlam] at a b d
  exact ⟨a, b, d⟩

/-- The limiting Bernoulli test law has mean five. -/
theorem bernoulli_local_limit_mean : (∫ x, x ∂noncentralChiSquared 1 4) = 5 := by
  have h := (noncentralChiSquared_moments 1 4).2.1
  norm_num at h
  exact h

/-- The clipped Bernoulli estimate stays consistent for the null value along the unit
local alternative. -/
theorem bernoulli_local_consistency {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (bernoulliLocalFamily.pi n).law
      (bernoulliLocalNull + (√(n : ℝ))⁻¹ • (1 : Fin 1 → ℝ))
        {x | ε ≤ |bernoulliLocalFit n x 0 - 1 / 2|}) atTop (𝓝 0) := by
  have := isProbabilityMeasure_law bernoulliLocalNull_mem
  obtain ⟨Ω, _, P, O, hP, -, hO, hlaw⟩ :=
    exists_isIIDSample (bernoulliLocalFamily.law bernoulliLocalNull)
  have h0 : P.map (O 0) = bernoulli.law (1 / 2) := (hlaw 0).map_eq
  have hθ := (bernoulliLocal_constraints hO h0).1
  have hcont : Continuous (fun θ : Fin 1 → ℝ ↦ θ 0 - 1 / 2) := by fun_prop
  have hz := hθ.comp_continuousAt hcont.continuousAt
  have hD n : Measurable (fun x ↦ bernoulliLocalFit n x 0 - 1 / 2) :=
    ((measurable_pi_apply 0).comp (bernoulliLocal_fit_measurable n)).sub_const _
  refine tendsto_measure_abs_ge_zero_local hO (hlaw 0).map_eq bernoulliLocal_regular
    bernoulliLocal_scoreRegular 1 (lineMeasurable_of_discrete _ _ _) hD ?_ hε
  change TendstoInMeasure P _ atTop (fun _ ↦ 0)
  simpa only [bernoulliLocalNull, sub_self] using hz

end LikelihoodTestsLocalExamples
end CausalInference
