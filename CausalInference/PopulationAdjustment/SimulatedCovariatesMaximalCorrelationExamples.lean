/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.SimulatedCovariatesRankCorrelation

/-!
# Examples: Gaussian maximal correlation and attenuation

* The moments `E Z² = 1`, `E Z³ = 0`, `E Z⁴ = 3` of `Z ∼ N(0, 1)`, from the derivatives of the
  moment generating function `exp(t²/2)` at `0` (`gaussian_moments`).
* **A nonlinear pair.** Under `bivariateNormal ρ`, `Cov(Z₀², Z₁²) = 2ρ²` and
  `Var Z₀² = Var Z₁² = 2`, so the maximal correlation bound is `2|ρ|`
  (`maximalCorrelation_sq_example`); at `ρ = 1/2` the covariance is `1/2` and the bound `1`.
* **Equality.** For `f = g = id` the covariance is `ρ` and both variances are `1`: the bound holds
  with equality (`maximalCorrelation_id_example`).
* **Attenuation with a margin that is not a fair coin.** At Gaussian correlation `1/2`, a uniform
  margin on `(0, 1)` (variance `1/12`) and a fair coin margin (variance `1/4`) give simulated
  covariates with `|Corr| ≤ 1/2` (`attenuation_uniform_fairCoin_example`); two uniform margins
  give `Corr = (6/π) arcsin(1/4) ≤ 1/2` (`attenuation_uniform_example`).
* **Rank correlation.** The rank correlation of the coordinates of `bivariateNormal (1/2)` and of
  `N(0, corrMatrix (1/2))` is `(6/π) arcsin(1/4)`, at most `1/2`
  (`rankCorrelation_half_example`).
* Direct instances at `ρ = 1/2` of the general theorems: `stdNormalPair_sq_instance`,
  `hasLaw_bivariateNormal_sq_instance`, `multivariateGaussian_sq_instance`,
  `nortaLaw_uniformCoin_covariance_instance`, `nortaLaw_uniform_rank_instance`.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Set BiasAnalysis.Distributions
  BiasAnalysis.IndirectComparisonBias
open scoped Real

/-! ### Moments of the standard normal law -/

theorem hasDerivAt_mul_exp_half_sq {p : ℝ → ℝ} {p' t : ℝ} (hp : HasDerivAt p p' t) :
    HasDerivAt (fun t => p t * Real.exp (t ^ 2 / 2)) ((p' + t * p t) * Real.exp (t ^ 2 / 2))
      t := by
  have he : HasDerivAt (fun t => Real.exp (t ^ 2 / 2)) (Real.exp (t ^ 2 / 2) * t) t := by
    have := ((hasDerivAt_pow 2 t).div_const 2).exp
    convert this using 1
    ring
  convert hp.mul he using 1
  ring

/-- The moment generating function of `N(0, 1)` is `t ↦ exp(t²/2)`. -/
theorem mgf_id_stdNormal : mgf id (gaussianReal 0 1) = fun t => Real.exp (t ^ 2 / 2) := by
  rw [mgf_id_gaussianReal]
  funext t
  simp

/-- The first four derivatives of `t ↦ exp(t²/2)`. -/
theorem iteratedDeriv_exp_half_sq :
    iteratedDeriv 2 (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
        (fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2)) ∧
      iteratedDeriv 3 (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
        (fun t => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2)) ∧
      iteratedDeriv 4 (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
        (fun t => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2)) := by
  have h1 : iteratedDeriv 1 (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      fun t => t * Real.exp (t ^ 2 / 2) := by
    rw [iteratedDeriv_one]
    funext t
    have := hasDerivAt_mul_exp_half_sq (p := fun _ => (1 : ℝ)) (t := t) (hasDerivAt_const t 1)
    simp only [one_mul, mul_one, zero_add] at this
    exact this.deriv
  have h2 : iteratedDeriv 2 (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
    rw [iteratedDeriv_succ, h1]
    funext t
    rw [(hasDerivAt_mul_exp_half_sq (p := fun t => t) (hasDerivAt_id' t)).deriv]
    ring
  have h3 : iteratedDeriv 3 (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      fun t => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
    rw [iteratedDeriv_succ, h2]
    funext t
    have hp : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_add 1)
    rw [(hasDerivAt_mul_exp_half_sq hp).deriv]
    ring
  refine ⟨h2, h3, ?_⟩
  rw [iteratedDeriv_succ, h3]
  funext t
  have hp : HasDerivAt (fun t : ℝ => 3 * t + t ^ 3) (3 + 3 * t ^ 2) t := by
    have := ((hasDerivAt_id' t).const_mul (3 : ℝ)).add (hasDerivAt_pow 3 t)
    convert this using 1
    push_cast
    ring
  rw [(hasDerivAt_mul_exp_half_sq hp).deriv]
  ring

theorem zero_mem_interior_integrableExpSet_stdNormal :
    (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
  rw [integrableExpSet_id_gaussianReal, interior_univ]
  exact mem_univ _

/-- Every power of a standard normal variable is integrable. -/
theorem integrable_pow_stdNormal (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) :=
  integrable_pow_of_mem_interior_integrableExpSet zero_mem_interior_integrableExpSet_stdNormal n

/-- **Moments of `N(0, 1)`**: `E Z = 0`, `E Z² = 1`, `E Z³ = 0`, `E Z⁴ = 3`. -/
theorem gaussian_moments :
    ∫ x, x ∂gaussianReal 0 1 = 0 ∧ ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 ∧
      ∫ x, x ^ 3 ∂gaussianReal 0 1 = 0 ∧ ∫ x, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  have h := iteratedDeriv_mgf_zero zero_mem_interior_integrableExpSet_stdNormal
  rw [mgf_id_stdNormal] at h
  obtain ⟨h2, h3, h4⟩ := iteratedDeriv_exp_half_sq
  have m2 := h 2
  have m3 := h 3
  have m4 := h 4
  rw [h2] at m2
  rw [h3] at m3
  rw [h4] at m4
  simp only [Pi.pow_apply, id] at m2 m3 m4
  refine ⟨integral_id_gaussianReal, ?_, ?_, ?_⟩
  · rw [← m2]; simp
  · rw [← m3]; simp
  · rw [← m4]; simp

theorem memLp_sq_stdNormal : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  exact (integrable_pow_stdNormal 4).congr (ae_of_all _ fun x => by ring)

/-- `Var Z² = 2` for `Z ∼ N(0, 1)`. -/
theorem variance_sq_stdNormal : Var[fun x : ℝ => x ^ 2; gaussianReal 0 1] = 2 := by
  obtain ⟨-, m2, -, m4⟩ := gaussian_moments
  rw [variance_eq_sub memLp_sq_stdNormal]
  simp only [Pi.pow_apply]
  rw [m2, integral_congr_ae (ae_of_all _ fun x => show (x ^ 2) ^ 2 = x ^ 4 by ring), m4]
  norm_num

/-! ### A nonlinear pair: `f = g = x²` -/

section Square

variable {ρ : ℝ}

theorem integral_bivariateNormal_fst (hρ : ρ ^ 2 ≤ 1) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (gaussianReal 0 1)) :
    ∫ z : EuclideanSpace ℝ (Fin 2), f (z 0) ∂bivariateNormal ρ = ∫ x, f x ∂gaussianReal 0 1 := by
  have h := measurePreserving_bivariateNormal_fst hρ
  rw [← h.map_eq] at hf ⊢
  rw [integral_map h.measurable.aemeasurable hf]

theorem integral_bivariateNormal_snd (hρ : ρ ^ 2 ≤ 1) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (gaussianReal 0 1)) :
    ∫ z : EuclideanSpace ℝ (Fin 2), f (z 1) ∂bivariateNormal ρ = ∫ x, f x ∂gaussianReal 0 1 := by
  have h := measurePreserving_bivariateNormal_snd hρ
  rw [← h.map_eq] at hf ⊢
  rw [integral_map h.measurable.aemeasurable hf]

theorem integral_pow_mul_pow_stdNormalPair (a b : ℕ) :
    ∫ p : ℝ × ℝ, p.1 ^ a * p.2 ^ b ∂stdNormalPair =
      (∫ x, x ^ a ∂gaussianReal 0 1) * ∫ x, x ^ b ∂gaussianReal 0 1 :=
  integral_prod_mul (fun x : ℝ => x ^ a) (fun x : ℝ => x ^ b)

theorem integrable_pow_mul_pow_stdNormalPair (a b : ℕ) :
    Integrable (fun p : ℝ × ℝ => p.1 ^ a * p.2 ^ b) stdNormalPair :=
  (integrable_pow_stdNormal a).mul_prod (integrable_pow_stdNormal b)

/-- `E[Z₀² Z₁²] = 1 + 2ρ²` under `bivariateNormal ρ`. -/
theorem integral_sq_mul_sq_bivariateNormal (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∫ z : EuclideanSpace ℝ (Fin 2), z 0 ^ 2 * z 1 ^ 2 ∂bivariateNormal ρ = 1 + 2 * ρ ^ 2 := by
  have hρ2 := mem_Icc_sq_le_one hρ
  set s := √(1 - ρ ^ 2) with hsdef
  have hs : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  obtain ⟨m1, m2, m3, m4⟩ := gaussian_moments
  rw [bivariateNormal_eq_map hρ2, integral_map (gaussPairMap _ _).continuous.aemeasurable
    (by fun_prop)]
  have e : ∀ p : ℝ × ℝ, gaussPairMap ρ s p 0 ^ 2 * gaussPairMap ρ s p 1 ^ 2 =
      ρ ^ 2 * (p.1 ^ 4 * p.2 ^ 0) + 2 * ρ * s * (p.1 ^ 3 * p.2 ^ 1) +
        s ^ 2 * (p.1 ^ 2 * p.2 ^ 2) := fun p => by
    simp [gaussPairMap_apply]
    ring
  refine (integral_congr_ae (ae_of_all _ e)).trans ?_
  have i := integrable_pow_mul_pow_stdNormalPair
  have j1 : Integrable (fun a : ℝ × ℝ => ρ ^ 2 * (a.1 ^ 4 * a.2 ^ 0) +
      2 * ρ * s * (a.1 ^ 3 * a.2 ^ 1)) stdNormalPair :=
    ((i 4 0).const_mul _).add ((i 3 1).const_mul _)
  rw [integral_add j1 ((i 2 2).const_mul _),
    integral_add ((i 4 0).const_mul _) ((i 3 1).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_pow_mul_pow_stdNormalPair,
    integral_pow_mul_pow_stdNormalPair, integral_pow_mul_pow_stdNormalPair]
  simp only [pow_zero, pow_one, integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [m4, m3, m2, m1, hs]
  ring

/-- **The nonlinear pair `f = g = x²`.** Under `bivariateNormal ρ`, `Cov(Z₀², Z₁²) = 2ρ²`,
`Var Z₀² = Var Z₁² = 2`, the maximal correlation inequality holds, and its bound is `2|ρ|`. -/
theorem maximalCorrelation_sq_example (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    cov[fun z : EuclideanSpace ℝ (Fin 2) => z 0 ^ 2, fun z => z 1 ^ 2; bivariateNormal ρ] =
        2 * ρ ^ 2 ∧
      Var[fun z : EuclideanSpace ℝ (Fin 2) => z 0 ^ 2; bivariateNormal ρ] = 2 ∧
      Var[fun z : EuclideanSpace ℝ (Fin 2) => z 1 ^ 2; bivariateNormal ρ] = 2 ∧
      |cov[fun z : EuclideanSpace ℝ (Fin 2) => z 0 ^ 2, fun z => z 1 ^ 2; bivariateNormal ρ]| ≤
        |ρ| * √Var[fun z : EuclideanSpace ℝ (Fin 2) => z 0 ^ 2; bivariateNormal ρ] *
          √Var[fun z : EuclideanSpace ℝ (Fin 2) => z 1 ^ 2; bivariateNormal ρ] ∧
      |ρ| * √Var[fun z : EuclideanSpace ℝ (Fin 2) => z 0 ^ 2; bivariateNormal ρ] *
          √Var[fun z : EuclideanSpace ℝ (Fin 2) => z 1 ^ 2; bivariateNormal ρ] = 2 * |ρ| := by
  have hρ2 := mem_Icc_sq_le_one hρ
  have hm : AEStronglyMeasurable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by fun_prop
  have hv0 := variance_bivariateNormal_fst hρ2 hm
  have hv1 := variance_bivariateNormal_snd hρ2 hm
  rw [variance_sq_stdNormal] at hv0 hv1
  have hcov : cov[fun z : EuclideanSpace ℝ (Fin 2) => z 0 ^ 2, fun z => z 1 ^ 2;
      bivariateNormal ρ] = 2 * ρ ^ 2 := by
    rw [covariance_eq_sub (X := fun z : EuclideanSpace ℝ (Fin 2) => z 0 ^ 2)
      (Y := fun z : EuclideanSpace ℝ (Fin 2) => z 1 ^ 2)
      (memLp_sq_stdNormal.comp_measurePreserving (measurePreserving_bivariateNormal_fst hρ2))
      (memLp_sq_stdNormal.comp_measurePreserving (measurePreserving_bivariateNormal_snd hρ2))]
    simp only [Pi.mul_apply]
    rw [integral_sq_mul_sq_bivariateNormal hρ, integral_bivariateNormal_fst hρ2 hm,
      integral_bivariateNormal_snd hρ2 hm, gaussian_moments.2.1]
    ring
  refine ⟨hcov, hv0, hv1,
    abs_covariance_bivariateNormal_le hρ memLp_sq_stdNormal memLp_sq_stdNormal, ?_⟩
  rw [hv0, hv1, mul_assoc, Real.mul_self_sqrt (by norm_num)]
  ring

/-- At `ρ = 1/2`: `Cov(Z₀², Z₁²) = 1/2` and the bound is `1`. -/
theorem maximalCorrelation_sq_half :
    cov[fun z : EuclideanSpace ℝ (Fin 2) => z 0 ^ 2, fun z => z 1 ^ 2; bivariateNormal (1 / 2)] =
        1 / 2 ∧
      |(1 / 2 : ℝ)| * √Var[fun z : EuclideanSpace ℝ (Fin 2) => z 0 ^ 2; bivariateNormal (1 / 2)] *
          √Var[fun z : EuclideanSpace ℝ (Fin 2) => z 1 ^ 2; bivariateNormal (1 / 2)] = 1 := by
  obtain ⟨h1, -, -, -, h2⟩ := maximalCorrelation_sq_example (ρ := 1 / 2) ⟨by norm_num, by norm_num⟩
  refine ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩

end Square

/-! ### Equality: `f = g = id` -/

/-- **Equality in the maximal correlation inequality.** For `f = g = id` the covariance of the
coordinates of `bivariateNormal ρ` is `ρ`, both variances are `1`, and the bound of
`abs_covariance_bivariateNormal_le` is attained. -/
theorem maximalCorrelation_id_example {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    Var[fun z : EuclideanSpace ℝ (Fin 2) => z 0; bivariateNormal ρ] = 1 ∧
      Var[fun z : EuclideanSpace ℝ (Fin 2) => z 1; bivariateNormal ρ] = 1 ∧
      |cov[fun z : EuclideanSpace ℝ (Fin 2) => z 0, fun z => z 1; bivariateNormal ρ]| ≤
        |ρ| * √Var[fun z : EuclideanSpace ℝ (Fin 2) => z 0; bivariateNormal ρ] *
          √Var[fun z : EuclideanSpace ℝ (Fin 2) => z 1; bivariateNormal ρ] ∧
      |cov[fun z : EuclideanSpace ℝ (Fin 2) => z 0, fun z => z 1; bivariateNormal ρ]| =
        |ρ| * √Var[fun z : EuclideanSpace ℝ (Fin 2) => z 0; bivariateNormal ρ] *
          √Var[fun z : EuclideanSpace ℝ (Fin 2) => z 1; bivariateNormal ρ] := by
  have hρ2 := mem_Icc_sq_le_one hρ
  have hid : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hv0 := variance_bivariateNormal_fst hρ2 hid.aestronglyMeasurable
  have hv1 := variance_bivariateNormal_snd hρ2 hid.aestronglyMeasurable
  rw [variance_fun_id_gaussianReal] at hv0 hv1
  simp only [NNReal.coe_one] at hv0 hv1
  refine ⟨hv0, hv1, abs_covariance_bivariateNormal_le (f := fun x => x) (g := fun x => x) hρ hid
    hid, ?_⟩
  rw [hv0, hv1, covariance_bivariateNormal hρ2]
  simp

/-! ### Attenuation with margins that are not fair coins -/

/-- The margins `(uniform on (0, 1), fair coin)`. -/
noncomputable def uniformCoinMargins : Fin 2 → Measure ℝ :=
  ![volume.restrict (Ioo (0 : ℝ) 1), fairCoin]

instance (j : Fin 2) : IsProbabilityMeasure (uniformCoinMargins j) := by
  fin_cases j
  · change IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)); infer_instance
  · change IsProbabilityMeasure fairCoin; infer_instance

theorem memLp_id_uniform : MemLp id 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  MemLp.of_bound aestronglyMeasurable_id 1 ((ae_restrict_iff' measurableSet_Ioo).2
    (ae_of_all _ fun u hu => by
      rw [id, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hu.1, hu.2]))

/-- The fair coin has variance `1/4` and a finite second moment. -/
theorem fairCoin_moments : MemLp id 2 fairCoin ∧ Var[id; fairCoin] = 1 / 4 := by
  have hR := corrMatrix_posSemidef (ρ := 0) (by norm_num)
  have hmap := map_eval_nortaLaw (μ := fun _ => fairCoin) hR (corrMatrix_diag _) 0
  refine ⟨?_, ?_⟩
  · rw [← hmap]
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_pi_apply 0).aemeasurable).2 (memLp_eval_nortaLaw_fairCoin _ 0)
  · rw [← variance_nortaLaw_eval (μ := fun _ => fairCoin) hR (corrMatrix_diag _) 0]
    exact variance_nortaLaw_fairCoin hR (corrMatrix_diag _) 0

/-- **Attenuation with a uniform and a fair coin margin.** At Gaussian correlation `1/2`, the
simulated covariates with margins uniform on `(0, 1)` and fair coin have variances `1/12` and
`1/4`, and their Pearson correlation is at most `1/2` in absolute value. -/
theorem attenuation_uniform_fairCoin_example :
    Var[fun x => x 0; nortaLaw (corrMatrix (1 / 2)) uniformCoinMargins] = 1 / 12 ∧
      Var[fun x => x 1; nortaLaw (corrMatrix (1 / 2)) uniformCoinMargins] = 1 / 4 ∧
      |cov[fun x => x 0, fun x => x 1; nortaLaw (corrMatrix (1 / 2)) uniformCoinMargins] /
        (√Var[fun x => x 0; nortaLaw (corrMatrix (1 / 2)) uniformCoinMargins] *
          √Var[fun x => x 1; nortaLaw (corrMatrix (1 / 2)) uniformCoinMargins])| ≤ 1 / 2 := by
  have hR := corrMatrix_posSemidef (ρ := 1 / 2) (by norm_num)
  have hd := corrMatrix_diag (1 / 2 : ℝ)
  have hv0 : Var[id; uniformCoinMargins 0] = 1 / 12 := variance_id_uniform
  have hv1 : Var[id; uniformCoinMargins 1] = 1 / 4 := fairCoin_moments.2
  refine ⟨by rw [variance_nortaLaw_eval hR hd, hv0], by rw [variance_nortaLaw_eval hR hd, hv1], ?_⟩
  have h := abs_correlation_nortaLaw_le (μ := uniformCoinMargins) (j := 0) (k := 1) hR hd
    memLp_id_uniform fairCoin_moments.1 (by rw [hv0]; norm_num) (by rw [hv1]; norm_num)
  simpa [corrMatrix] using h

/-- **Two uniform margins.** At Gaussian correlation `1/2`, the simulated covariates with uniform
margins have Pearson correlation `(6/π) arcsin(1/4)`, at most `1/2`, both by the general
attenuation theorem and by the rank correlation inequality. -/
theorem attenuation_uniform_example :
    cov[fun x => x 0, fun x => x 1;
        nortaLaw (corrMatrix (1 / 2)) (fun _ => volume.restrict (Ioo (0 : ℝ) 1))] /
      (√Var[fun x => x 0; nortaLaw (corrMatrix (1 / 2))
          (fun _ => volume.restrict (Ioo (0 : ℝ) 1))] *
        √Var[fun x => x 1; nortaLaw (corrMatrix (1 / 2))
          (fun _ => volume.restrict (Ioo (0 : ℝ) 1))]) = 6 / π * Real.arcsin (1 / 4) ∧
      |6 / π * Real.arcsin (1 / 4)| ≤ 1 / 2 ∧
      |cov[fun x => x 0, fun x => x 1;
        nortaLaw (corrMatrix (1 / 2)) (fun _ => volume.restrict (Ioo (0 : ℝ) 1))] /
      (√Var[fun x => x 0; nortaLaw (corrMatrix (1 / 2))
          (fun _ => volume.restrict (Ioo (0 : ℝ) 1))] *
        √Var[fun x => x 1; nortaLaw (corrMatrix (1 / 2))
          (fun _ => volume.restrict (Ioo (0 : ℝ) 1))])| ≤ 1 / 2 := by
  have hR := corrMatrix_posSemidef (ρ := 1 / 2) (by norm_num)
  have hd := corrMatrix_diag (1 / 2 : ℝ)
  have hq : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
  have h1 := correlation_nortaLaw_uniform hR hd 0 1
  simp only [corrMatrix, gaussianRankCorrelation, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    hq] at h1
  have h2 := abs_six_div_pi_mul_arcsin_half_le (ρ := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
  have h3 := abs_correlation_nortaLaw_le (μ := fun _ => volume.restrict (Ioo (0 : ℝ) 1))
    (j := 0) (k := 1) hR hd memLp_id_uniform memLp_id_uniform
    (by rw [variance_id_uniform]; norm_num) (by rw [variance_id_uniform]; norm_num)
  refine ⟨h1, h2, by simpa [corrMatrix] using h3⟩

/-! ### Rank correlation at `ρ = 1/2` -/

/-- **Rank correlation at `ρ = 1/2`.** The coordinates of `bivariateNormal (1/2)` and the
coordinates of `N(0, corrMatrix (1/2))` have rank correlation `(6/π) arcsin(1/4)`, at most
`1/2`. -/
theorem rankCorrelation_half_example :
    rankCorrelation (fun z : EuclideanSpace ℝ (Fin 2) => z 0) (fun z => z 1)
        (bivariateNormal (1 / 2)) = 6 / π * Real.arcsin (1 / 4) ∧
      rankCorrelation (fun z : EuclideanSpace ℝ (Fin 2) => z 0) (fun z => z 1)
        (multivariateGaussian 0 (corrMatrix (1 / 2))) = 6 / π * Real.arcsin (1 / 4) ∧
      |6 / π * Real.arcsin (1 / 4)| ≤ 1 / 2 := by
  have hq : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
  have h2 := abs_six_div_pi_mul_arcsin_half_le (ρ := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
  refine ⟨?_, ?_, h2⟩
  · rw [rankCorrelation_bivariateNormal ⟨by norm_num, by norm_num⟩, gaussianRankCorrelation, hq]
  · rw [rankCorrelation_multivariateGaussian (corrMatrix_posSemidef (by norm_num))
      (corrMatrix_diag _), gaussianRankCorrelation]
    simp [corrMatrix]
    norm_num

/-! ### Direct instances of the general theorems at `ρ = 1/2` -/

/-- `abs_covariance_stdNormalPair_le` for `f = g = x²` at `ρ = 1/2`: the bound is `1`. -/
theorem stdNormalPair_sq_instance :
    |cov[fun p : ℝ × ℝ => p.1 ^ 2, fun p => (1 / 2 * p.1 + √(1 - (1 / 2) ^ 2) * p.2) ^ 2;
        stdNormalPair]| ≤
      |(1 / 2 : ℝ)| * √Var[fun x : ℝ => x ^ 2; gaussianReal 0 1] *
        √Var[fun x : ℝ => x ^ 2; gaussianReal 0 1] ∧
      |(1 / 2 : ℝ)| * √Var[fun x : ℝ => x ^ 2; gaussianReal 0 1] *
        √Var[fun x : ℝ => x ^ 2; gaussianReal 0 1] = 1 := by
  refine ⟨abs_covariance_stdNormalPair_le (f := fun x => x ^ 2) (g := fun x => x ^ 2)
    ⟨by norm_num, by norm_num⟩ memLp_sq_stdNormal memLp_sq_stdNormal, ?_⟩
  rw [variance_sq_stdNormal, mul_assoc, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- `abs_covariance_le_of_hasLaw_bivariateNormal` for `f = g = x²`, with `Z` the identity under
`bivariateNormal (1/2)`. -/
theorem hasLaw_bivariateNormal_sq_instance :
    |cov[fun z : EuclideanSpace ℝ (Fin 2) => z 0 ^ 2, fun z => z 1 ^ 2; bivariateNormal (1 / 2)]| ≤
      |(1 / 2 : ℝ)| * √Var[fun z : EuclideanSpace ℝ (Fin 2) => z 0 ^ 2; bivariateNormal (1 / 2)] *
        √Var[fun z : EuclideanSpace ℝ (Fin 2) => z 1 ^ 2; bivariateNormal (1 / 2)] :=
  abs_covariance_le_of_hasLaw_bivariateNormal (Z := id) HasLaw.id ⟨by norm_num, by norm_num⟩
    (f := fun x => x ^ 2) (g := fun x => x ^ 2) memLp_sq_stdNormal memLp_sq_stdNormal

/-- `abs_covariance_multivariateGaussian_le` for `f = g = x²` and `R = corrMatrix (1/2)`: the
covariance of `Z₀²` and `Z₁²` is at most `(1/2) √2 √2 = 1`. -/
theorem multivariateGaussian_sq_instance :
    |cov[fun z : EuclideanSpace ℝ (Fin 2) => z 0 ^ 2, fun z => z 1 ^ 2;
        multivariateGaussian 0 (corrMatrix (1 / 2))]| ≤ 1 := by
  have hR := corrMatrix_posSemidef (ρ := 1 / 2) (by norm_num)
  have hd := corrMatrix_diag (1 / 2 : ℝ)
  have h := abs_covariance_multivariateGaussian_le hR hd 0 1 (f := fun x => x ^ 2)
    (g := fun x => x ^ 2) memLp_sq_stdNormal memLp_sq_stdNormal
  have hv : ∀ i : Fin 2, Var[fun z : EuclideanSpace ℝ (Fin 2) => z i ^ 2;
      multivariateGaussian 0 (corrMatrix (1 / 2))] = 2 := fun i => by
    have hm := (hasLaw_eval_multivariateGaussian hR (hd i)).map_eq
    have hs : AEStronglyMeasurable (fun x : ℝ => x ^ 2)
        ((multivariateGaussian 0 (corrMatrix (1 / 2))).map fun z => z i) := by fun_prop
    have e : Var[fun z : EuclideanSpace ℝ (Fin 2) => z i ^ 2;
        multivariateGaussian 0 (corrMatrix (1 / 2))] =
        Var[fun x : ℝ => x ^ 2; gaussianReal 0 1] := by
      rw [← hm, variance_map hs.aemeasurable (by fun_prop)]
      rfl
    rw [e, variance_sq_stdNormal]
  have h01 : corrMatrix (1 / 2 : ℝ) 0 1 = 1 / 2 := by simp [corrMatrix]
  rw [hv, hv, mul_assoc, Real.mul_self_sqrt (by norm_num), h01] at h
  norm_num at h
  exact h

/-- `abs_covariance_nortaLaw_le` for the margins `(uniform, fair coin)` at Gaussian correlation
`1/2`: `|Cov(X₀, X₁)| ≤ (1/2) √(1/12) √(1/4)`. -/
theorem nortaLaw_uniformCoin_covariance_instance :
    |cov[fun x => x 0, fun x => x 1; nortaLaw (corrMatrix (1 / 2)) uniformCoinMargins]| ≤
      1 / 2 * √(1 / 12) * √(1 / 4) := by
  have hR := corrMatrix_posSemidef (ρ := 1 / 2) (by norm_num)
  have hd := corrMatrix_diag (1 / 2 : ℝ)
  have h := abs_covariance_nortaLaw_le (μ := uniformCoinMargins) (j := 0) (k := 1) hR hd
    memLp_id_uniform fairCoin_moments.1
  obtain ⟨h0, h1, -⟩ := attenuation_uniform_fairCoin_example
  rw [h0, h1] at h
  simpa [corrMatrix] using h

/-- `abs_correlation_nortaLaw_uniform_le` at `R = corrMatrix (1/2)`: the simulated covariates with
uniform margins have `|Corr| ≤ 1/2`. -/
theorem nortaLaw_uniform_rank_instance :
    |cov[fun x => x 0, fun x => x 1;
        nortaLaw (corrMatrix (1 / 2)) (fun _ => volume.restrict (Ioo (0 : ℝ) 1))] /
      (√Var[fun x => x 0; nortaLaw (corrMatrix (1 / 2))
          (fun _ => volume.restrict (Ioo (0 : ℝ) 1))] *
        √Var[fun x => x 1; nortaLaw (corrMatrix (1 / 2))
          (fun _ => volume.restrict (Ioo (0 : ℝ) 1))])| ≤ 1 / 2 := by
  have h := abs_correlation_nortaLaw_uniform_le (corrMatrix_posSemidef (ρ := 1 / 2) (by norm_num))
    (corrMatrix_diag _) 0 1
  simpa [corrMatrix] using h

end PopulationAdjustment

end CausalInference
