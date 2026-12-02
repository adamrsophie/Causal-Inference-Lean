/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.ExponentialDispersionInstancesCount

/-!
# Worked examples for exponential dispersion families

The general results on exponential dispersion families evaluated on the Bernoulli family
(base measure `δ₀ + δ₁`, dispersion `1`) and the Poisson family.

* At `θ = 0` the Bernoulli member has mean `1/2` and variance `1/4`
  (`bernoulli_mean_zero`, `bernoulli_variance_zero`), and as a parametric family its score at
  the response `1` is `1/2` (`bernoulli_score_zero_one`) and its Fisher information is `1/4`
  (`bernoulli_fisherInfo_zero`).
* The density of the Bernoulli member at `θ = 0` is `1/2` at both support points
  (`bernoulli_density_zero`), the tilting density `e^{θ y} / M(θ)` with `M(0) = 2`.
* The logit is the canonical link of the Bernoulli family (`logit_eqOn_canonicalLink`), with
  derivative `1 / (μ (1 - μ))`, equal to `4` at `μ = 1/2` (`hasDerivAt_canonicalLink_half`).
* At `θ = 0` the Poisson member has mean `1` and variance `1` (`poisson_mean_zero`,
  `poisson_variance_zero`).
-/

@[expose] public section

namespace CausalInference

namespace ExpDispersion

open MeasureTheory ProbabilityTheory Real Set EffectMeasure

theorem mem_natParamSet_bernoulliBase (θ : ℝ) : θ ∈ natParamSet bernoulliBase 1 := by
  rw [natParamSet_bernoulliBase]; trivial

theorem mem_natParamSet_poissonBase (θ : ℝ) : θ ∈ natParamSet poissonBase 1 := by
  rw [natParamSet_poissonBase]; trivial

theorem sigmoid_zero_eq_half : sigmoid 0 = 1 / 2 := by
  rw [sigmoid_def]; norm_num

/-! ### The natural parameter set and the density -/

example : IsOpen (natParamSet bernoulliBase 1) := isOpen_natParamSet

example : Convex ℝ (natParamSet bernoulliBase 1) := convex_natParamSet

example : (0 : ℝ) ∈ natParamSet bernoulliBase 1 ↔
    (0 : ℝ) / 1 ∈ interior (integrableExpSet id bernoulliBase) :=
  mem_natParamSet_iff

example : Integrable (fun y => exp (0 / 1 * y)) bernoulliBase :=
  integrable_exp_of_mem (mem_natParamSet_bernoulliBase 0)

/-- The moment generating function of `δ₀ + δ₁` at `0` is `2 = exp (b(0))`. -/
theorem bernoulli_exp_cumulant_zero :
    exp (cumulant bernoulliBase 1 0 / 1) = 2 ∧ 0 < mgf id bernoulliBase (0 / 1) := by
  refine ⟨?_, mgf_pos_of_mem bernoulliBase_ne_zero (mem_natParamSet_bernoulliBase 0)⟩
  rw [exp_cumulant_div bernoulliBase_ne_zero one_ne_zero (mem_natParamSet_bernoulliBase 0),
    mgf_id_bernoulliBase]
  norm_num

/-- **The Bernoulli density at `θ = 0` is `1/2`** at both support points. -/
theorem bernoulli_density_zero (y : ℝ) (hy : y = 0 ∨ y = 1) :
    density bernoulliBase 1 0 y = 1 / 2 := by
  rw [density_eq_exp_div_mgf bernoulliBase_ne_zero one_ne_zero (mem_natParamSet_bernoulliBase 0),
    mgf_id_bernoulliBase]
  rcases hy with rfl | rfl <;> norm_num

example : (family bernoulliBase 1 bernoulliBase_ne_zero one_ne_zero).law 0 =
    law bernoulliBase 1 0 :=
  family_law bernoulliBase_ne_zero one_ne_zero (mem_natParamSet_bernoulliBase 0)

/-! ### Moments -/

/-- **The Bernoulli mean at `θ = 0` is `1/2`.** -/
theorem bernoulli_mean_zero : ∫ y, y ∂law bernoulliBase 1 0 = 1 / 2 := by
  rw [integral_law_id one_ne_zero (mem_natParamSet_bernoulliBase 0), cumulant_bernoulliBase,
    deriv_bernoulliCumulant, sigmoid_zero_eq_half]

/-- **The Bernoulli variance at `θ = 0` is `1/4`**, `φ V(μ)` with `V(1/2) = 1/4`. -/
theorem bernoulli_variance_zero : variance id (law bernoulliBase 1 0) = 1 / 4 := by
  rw [variance_law_eq_varianceFunction one_pos not_pointMass_bernoulliBase
    (mem_natParamSet_bernoulliBase 0), bernoulli_mean_zero, natParamSet_bernoulliBase,
    cumulant_bernoulliBase, varianceFunction_bernoulli ⟨by norm_num, by norm_num⟩]
  norm_num

example : 0 < variance id (law bernoulliBase 1 0) :=
  variance_law_pos (mem_natParamSet_bernoulliBase 0) not_pointMass_bernoulliBase

example : 0 < deriv (deriv (cumulant bernoulliBase 1)) 0 :=
  deriv_deriv_cumulant_pos one_pos (mem_natParamSet_bernoulliBase 0) not_pointMass_bernoulliBase

example : deriv (cumulant bernoulliBase 1) 0 = deriv (cgf id bernoulliBase) (0 / 1) :=
  deriv_cumulant bernoulliBase one_ne_zero 0

example : StrictConvexOn ℝ (natParamSet bernoulliBase 1) (cumulant bernoulliBase 1) :=
  strictConvexOn_cumulant one_pos not_pointMass_bernoulliBase

example : AnalyticAt ℝ (cumulant bernoulliBase 1) 0 :=
  analyticAt_cumulant (mem_natParamSet_bernoulliBase 0)

/-- **The score of the Bernoulli family at `θ = 0` and the response `1` is `1/2`.** -/
theorem bernoulli_score_zero_one :
    (family bernoulliBase 1 bernoulliBase_ne_zero one_ne_zero).score 0 1 = 1 / 2 := by
  rw [score_family bernoulliBase_ne_zero one_ne_zero (mem_natParamSet_bernoulliBase 0),
    cumulant_bernoulliBase, deriv_bernoulliCumulant, sigmoid_zero_eq_half]
  norm_num

/-- **The Fisher information of the Bernoulli family at `θ = 0` is `1/4`.** -/
theorem bernoulli_fisherInfo_zero :
    (family bernoulliBase 1 bernoulliBase_ne_zero one_ne_zero).fisherInfo 0 = 1 / 4 := by
  rw [fisherInfo_family bernoulliBase_ne_zero one_ne_zero (mem_natParamSet_bernoulliBase 0),
    cumulant_bernoulliBase, deriv_deriv_bernoulliCumulant]
  beta_reduce
  rw [sigmoid_zero_eq_half]
  norm_num

/-- **The Poisson mean at `θ = 0` is `1`.** -/
theorem poisson_mean_zero : ∫ y, y ∂law poissonBase 1 0 = 1 := by
  rw [integral_law_poissonBase, exp_zero]

/-- **The Poisson variance at `θ = 0` is `1`.** -/
theorem poisson_variance_zero : variance id (law poissonBase 1 0) = 1 := by
  rw [variance_law one_ne_zero (mem_natParamSet_poissonBase 0), cumulant_poissonBase,
    Real.deriv_exp, Real.deriv_exp, exp_zero, one_mul]

/-! ### Cumulant functions, mean spaces and canonical links -/

example : IsOpen (meanSpace bernoulliCumulant univ) := isCumulantFunction_bernoulli.isOpen_meanSpace

example : Convex ℝ (meanSpace bernoulliCumulant univ) :=
  isCumulantFunction_bernoulli.convex_meanSpace

example : StrictMonoOn (deriv bernoulliCumulant) univ :=
  isCumulantFunction_bernoulli.strictMonoOn_deriv

example : StrictMonoOn (canonicalLink bernoulliCumulant univ) (meanSpace bernoulliCumulant univ) :=
  isCumulantFunction_bernoulli.strictMonoOn_canonicalLink

example : 0 < varianceFunction bernoulliCumulant univ (1 / 2) :=
  isCumulantFunction_bernoulli.varianceFunction_pos (by rw [meanSpace_bernoulli]; norm_num)

example : varianceFunction bernoulliCumulant univ (deriv bernoulliCumulant 0) =
    deriv (deriv bernoulliCumulant) 0 :=
  isCumulantFunction_bernoulli.varianceFunction_deriv (mem_univ 0)

example : deriv bernoulliCumulant (canonicalLink bernoulliCumulant univ (1 / 2)) = 1 / 2 :=
  deriv_canonicalLink (by rw [meanSpace_bernoulli]; norm_num)

/-- **The logit is the canonical link of the Bernoulli family**, characterized by inverting the
mean map `σ`. -/
theorem logit_eqOn_canonicalLink :
    EqOn logit (canonicalLink bernoulliCumulant univ) (meanSpace bernoulliCumulant univ) := by
  refine (isCumulantFunction_bernoulli.eqOn_canonicalLink_iff logit).2 fun θ _ => ?_
  rw [deriv_bernoulliCumulant, logit_eq_log_div, sigmoid_def,
    show (1 + exp (-θ))⁻¹ / (1 - (1 + exp (-θ))⁻¹) = exp θ by
      have h : 0 < exp (-θ) := exp_pos _
      field_simp
      rw [add_sub_cancel_left, ← exp_add, neg_add_cancel, exp_zero],
    log_exp]

/-- **The derivative of the Bernoulli canonical link at `1/2` is `4`**, `1 / V(1/2)`. -/
theorem hasDerivAt_canonicalLink_half :
    HasDerivAt (canonicalLink bernoulliCumulant univ) 4 (1 / 2) := by
  have h := isCumulantFunction_bernoulli.hasDerivAt_canonicalLink
    (by rw [meanSpace_bernoulli]; norm_num : (1 / 2 : ℝ) ∈ meanSpace bernoulliCumulant univ)
  rw [varianceFunction_bernoulli ⟨by norm_num, by norm_num⟩] at h
  convert h using 1
  norm_num

end ExpDispersion

end CausalInference
