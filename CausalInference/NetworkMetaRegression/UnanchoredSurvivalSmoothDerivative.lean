/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.UnanchoredSurvivalSmooth
public import CausalInference.NetworkMetaRegression.UnanchoredSurvivalError
public import CausalInference.NetworkMetaRegression.UnanchoredSurvivalLikelihood

/-!
# The parameter derivative of the proportional hazards target functionals

**Time scale: continuous.** For the proportional hazards model with the linear predictor
`η = c + xᵀb`, `ξ = (c, b)`, a baseline hazard `h₀` with cumulative hazard `H₀` and a target
covariate law `F` with integrable coordinates, this file computes the Fréchet derivatives in `ξ`
of the target functionals of `contDiff_targetFunctionals_ph`, by differentiation under the
integral sign with the envelope `e^{-1} (1 + Σⱼ |xⱼ|)` of `phSurvivalParamDeriv`:

* the target survival `S(ξ, t) = ∫ exp(-e^η H₀(t)) F(dx)` has derivative
  `∫ phSurvivalParamDeriv h₀ ξ t x F(dx)`, whose value at a direction `v = (v₁, v₂)` is
  `-∫ S(ξ; t, x) e^η H₀(t) (v₁ + xᵀv₂) F(dx)` (`hasFDerivAt_targetSurvival`);
* the restricted mean `∫₀^τ S(ξ, s) ds` has derivative
  `∫₀^τ ∫ phSurvivalParamDeriv h₀ ξ s x F(dx) ds`, with value
  `-∫₀^τ ∫ S(ξ; s, x) e^η H₀(s) (v₁ + xᵀv₂) F(dx) ds` at `v`
  (`hasFDerivAt_restrictedMean_targetSurvival`);
* at a time `t` with `H₀(t) > 0`, the marginal hazard `∫ N / ∫ D` with the conditional density
  `N(ξ; x) = e^η h₀(t) S(ξ; t, x)` and `D(ξ; x) = S(ξ; t, x)` has the quotient rule derivative
  `(∫ D)⁻¹ ∫ N' - (∫ N / (∫ D)²) ∫ D'` (`hasFDerivAt_marginalHazard_ph`), with the envelope
  `|h₀(t)| (e^{-1} + 4 e^{-2}) / H₀(t) (1 + Σⱼ |xⱼ|)` of `N'`. Where `h₀` is continuous near
  `t > 0` this ratio is the population hazard, which therefore has the same derivative
  (`hasFDerivAt_popHazard_ph`). At positive times `N` is the event time density `phDensity`
  (`phCondDensity_eq_phDensity`).

On the unit baseline with the covariate law of mass `1/2` at `0` and at `1`, at
`ξ = (0, log 2)` and `t = τ = log 2`, the derivatives in the direction of the intercept are
`-(log 2) / 2` for the target survival, `-(7 - 6 log 2) / 16` for the restricted mean and
`4/3 - (2/9) log 2` for the population hazard (`targetSurvival_deriv_instance`).

## Main definitions

* `phCondDensity h₀ ξ t x = e^η h₀(t) exp(-e^η H₀(t))`, `phCondDensityParamDeriv`.

## Main results

* `phCondDensity_eq_phDensity`, `hasFDerivAt_phCondDensity`, `norm_phSurvivalParamDeriv_le`,
  `norm_phCondDensityParamDeriv_le`.
* `hasDerivEnvelope_phSurvival`, `hasDerivEnvelope_phCondDensity`.
* `hasFDerivAt_targetSurvival`, `hasFDerivAt_restrictedMean_targetSurvival`,
  `hasFDerivAt_marginalHazard_ph`, `hasFDerivAt_popHazard_ph`.
* `targetSurvival_deriv_instance`.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaRegression

open MeasureTheory Filter Topology Set
open Survival.ContinuousTime

variable {p : ℕ}

/-! ### The conditional density and its parameter derivative -/

/-- The **conditional density** at time `t` of the proportional hazards model,
`e^{c + xᵀb} h₀(t) exp(-e^{c + xᵀb} H₀(t))`: the relative hazard times the baseline hazard times
the conditional survival. -/
noncomputable def phCondDensity (h₀ : ℝ → ℝ) (ξ : ℝ × (Fin p → ℝ)) (t : ℝ) (x : Fin p → ℝ) :
    ℝ :=
  linearRelativeHazard ξ.1 ξ.2 x * h₀ t *
    phSurvival (cumHazard h₀) (linearRelativeHazard ξ.1 ξ.2) x t

/-- The **parameter derivative of the conditional density**:
`h₀(t) e^η exp(-e^η H₀(t)) (1 - e^η H₀(t))` times the linear predictor map. -/
noncomputable def phCondDensityParamDeriv (h₀ : ℝ → ℝ) (ξ : ℝ × (Fin p → ℝ)) (t : ℝ)
    (x : Fin p → ℝ) : (ℝ × (Fin p → ℝ)) →L[ℝ] ℝ :=
  (h₀ t * Real.exp (ξ.1 + x ⬝ᵥ ξ.2) * Real.exp (-(Real.exp (ξ.1 + x ⬝ᵥ ξ.2) * cumHazard h₀ t)) *
    (1 - Real.exp (ξ.1 + x ⬝ᵥ ξ.2) * cumHazard h₀ t)) • linearPredictorCLM x

theorem phCondDensity_eq (h₀ : ℝ → ℝ) (ξ : ℝ × (Fin p → ℝ)) (t : ℝ) (x : Fin p → ℝ) :
    phCondDensity h₀ ξ t x = Real.exp (ξ.1 + x ⬝ᵥ ξ.2) * h₀ t *
      Real.exp (-(Real.exp (ξ.1 + x ⬝ᵥ ξ.2) * cumHazard h₀ t)) := rfl

/-- At positive times the conditional density is the event time density `phDensity` of the
relative hazard `e^η`. -/
theorem phCondDensity_eq_phDensity (h₀ : ℝ → ℝ) (ξ : ℝ × (Fin p → ℝ)) {t : ℝ} (ht : 0 < t)
    (x : Fin p → ℝ) :
    phCondDensity h₀ ξ t x = phDensity h₀ (linearRelativeHazard ξ.1 ξ.2 x) t := by
  rw [phDensity, ite_eq_left ht]
  rfl

/-- The conditional density has parameter derivative `phCondDensityParamDeriv`. -/
theorem hasFDerivAt_phCondDensity (h₀ : ℝ → ℝ) (t : ℝ) (x : Fin p → ℝ)
    (ξ : ℝ × (Fin p → ℝ)) :
    HasFDerivAt (fun ξ => phCondDensity h₀ ξ t x) (phCondDensityParamDeriv h₀ ξ t x) ξ := by
  set H := cumHazard h₀ t
  have hf : (fun ξ : ℝ × (Fin p → ℝ) => phCondDensity h₀ ξ t x) =
      (fun l => Real.exp l * h₀ t * Real.exp (-(Real.exp l * H))) ∘ linearPredictorCLM x := by
    funext ξ
    simp only [Function.comp_apply, linearPredictorCLM_apply, phCondDensity_eq, H]
  have hl : HasDerivAt (fun l => Real.exp l * h₀ t * Real.exp (-(Real.exp l * H)))
      (Real.exp (linearPredictorCLM x ξ) * h₀ t * Real.exp (-(Real.exp (linearPredictorCLM x ξ) *
        H)) * (1 - Real.exp (linearPredictorCLM x ξ) * H)) (linearPredictorCLM x ξ) := by
    have h1 := ((Real.hasDerivAt_exp (linearPredictorCLM x ξ)).mul_const (h₀ t)).mul
      (((Real.hasDerivAt_exp (linearPredictorCLM x ξ)).mul_const H).neg.exp)
    simp only [Pi.neg_apply] at h1
    convert h1 using 1
    ring
  rw [hf]
  refine (hl.comp_hasFDerivAt ξ (linearPredictorCLM x).hasFDerivAt).congr_fderiv ?_
  rw [phCondDensityParamDeriv, linearPredictorCLM_apply]
  congr 1
  ring

/-- `u² e^{-u} ≤ 4 e^{-2}` for `u ≥ 0`. -/
theorem sq_mul_exp_neg_le {u : ℝ} (hu : 0 ≤ u) : u ^ 2 * Real.exp (-u) ≤ 4 * Real.exp (-2) := by
  have h := Real.mul_exp_neg_le_exp_neg_one (u / 2)
  have he : Real.exp (-(u / 2)) ^ 2 = Real.exp (-u) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have he2 : Real.exp (-1) ^ 2 = Real.exp (-2) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hsq : (u / 2 * Real.exp (-(u / 2))) ^ 2 ≤ Real.exp (-1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  calc u ^ 2 * Real.exp (-u) = 4 * (u / 2 * Real.exp (-(u / 2))) ^ 2 := by rw [← he]; ring
    _ ≤ 4 * Real.exp (-1) ^ 2 := by linarith
    _ = 4 * Real.exp (-2) := by rw [he2]


/-! ### Bounds and envelopes -/

theorem continuous_linearPredictorCLM : Continuous fun x : Fin p → ℝ => linearPredictorCLM x := by
  unfold linearPredictorCLM
  fun_prop

theorem phSurvivalParamDeriv_apply (h₀ : ℝ → ℝ) (ξ : ℝ × (Fin p → ℝ)) (t : ℝ) (x : Fin p → ℝ)
    (v : ℝ × (Fin p → ℝ)) :
    phSurvivalParamDeriv h₀ ξ t x v =
      -(phSurvival (cumHazard h₀) (linearRelativeHazard ξ.1 ξ.2) x t *
        (Real.exp (ξ.1 + x ⬝ᵥ ξ.2) * cumHazard h₀ t) * (v.1 + x ⬝ᵥ v.2)) := by
  rw [phSurvivalParamDeriv, smul_apply, linearPredictorCLM_apply, smul_eq_mul,
    phSurvival_linear_eq]
  ring

theorem phCondDensityParamDeriv_apply (h₀ : ℝ → ℝ) (ξ : ℝ × (Fin p → ℝ)) (t : ℝ)
    (x : Fin p → ℝ) (v : ℝ × (Fin p → ℝ)) :
    phCondDensityParamDeriv h₀ ξ t x v =
      phCondDensity h₀ ξ t x * (1 - Real.exp (ξ.1 + x ⬝ᵥ ξ.2) * cumHazard h₀ t) *
        (v.1 + x ⬝ᵥ v.2) := by
  rw [phCondDensityParamDeriv, smul_apply, linearPredictorCLM_apply,
    smul_eq_mul, phCondDensity_eq]
  ring

/-- **The envelope of the survival derivative**: where `H₀(t) ≥ 0`,
`‖phSurvivalParamDeriv h₀ ξ t x‖ ≤ e^{-1} (1 + Σⱼ |xⱼ|)` for every parameter. -/
theorem norm_phSurvivalParamDeriv_le {h₀ : ℝ → ℝ} {t : ℝ} (hH : 0 ≤ cumHazard h₀ t)
    (ξ : ℝ × (Fin p → ℝ)) (x : Fin p → ℝ) :
    ‖phSurvivalParamDeriv h₀ ξ t x‖ ≤ Real.exp (-1) * (1 + ∑ j, |x j|) := by
  rw [phSurvivalParamDeriv, norm_smul, Real.norm_eq_abs, abs_neg]
  have hu : 0 ≤ Real.exp (ξ.1 + x ⬝ᵥ ξ.2) * cumHazard h₀ t := mul_nonneg (Real.exp_pos _).le hH
  have habs : |Real.exp (-(Real.exp (ξ.1 + x ⬝ᵥ ξ.2) * cumHazard h₀ t)) *
      (Real.exp (ξ.1 + x ⬝ᵥ ξ.2) * cumHazard h₀ t)| ≤ Real.exp (-1) := by
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hu), mul_comm]
    exact Real.mul_exp_neg_le_exp_neg_one _
  exact mul_le_mul habs (norm_linearPredictorCLM_le x) (norm_nonneg _) (Real.exp_pos _).le

/-- **The envelope of the density derivative**: where `H₀(t) > 0`,
`‖phCondDensityParamDeriv h₀ ξ t x‖ ≤ |h₀(t)| (e^{-1} + 4 e^{-2}) / H₀(t) · (1 + Σⱼ |xⱼ|)` for
every parameter, from `u e^{-u} ≤ e^{-1}` and `u² e^{-u} ≤ 4 e^{-2}` at `u = e^η H₀(t)`. -/
theorem norm_phCondDensityParamDeriv_le {h₀ : ℝ → ℝ} {t : ℝ} (hH : 0 < cumHazard h₀ t)
    (ξ : ℝ × (Fin p → ℝ)) (x : Fin p → ℝ) :
    ‖phCondDensityParamDeriv h₀ ξ t x‖ ≤
      |h₀ t| * ((Real.exp (-1) + 4 * Real.exp (-2)) / cumHazard h₀ t) * (1 + ∑ j, |x j|) := by
  rw [phCondDensityParamDeriv, norm_smul, Real.norm_eq_abs]
  set H := cumHazard h₀ t
  set e := Real.exp (ξ.1 + x ⬝ᵥ ξ.2)
  have he : 0 < e := Real.exp_pos _
  have hu : 0 ≤ e * H := by positivity
  have h1 : |1 - e * H| ≤ 1 + e * H := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 := Real.mul_exp_neg_le_exp_neg_one (e * H)
  have h3 := sq_mul_exp_neg_le hu
  have hE := Real.exp_pos (-(e * H))
  have key : e * Real.exp (-(e * H)) * |1 - e * H| ≤
      (Real.exp (-1) + 4 * Real.exp (-2)) / H := by
    rw [le_div_iff₀ hH]
    calc e * Real.exp (-(e * H)) * |1 - e * H| * H
        = (e * H) * Real.exp (-(e * H)) * |1 - e * H| := by ring
      _ ≤ (e * H) * Real.exp (-(e * H)) * (1 + e * H) := by gcongr
      _ = (e * H) * Real.exp (-(e * H)) + (e * H) ^ 2 * Real.exp (-(e * H)) := by ring
      _ ≤ _ := add_le_add h2 h3
  have habs : |h₀ t * e * Real.exp (-(e * H)) * (1 - e * H)| =
      |h₀ t| * (e * Real.exp (-(e * H)) * |1 - e * H|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos he, abs_of_pos hE]
    ring
  rw [habs]
  exact mul_le_mul (mul_le_mul_of_nonneg_left key (abs_nonneg _)) (norm_linearPredictorCLM_le x)
    (norm_nonneg _) (by positivity)

/-- `|phCondDensity h₀ ξ t x| ≤ |h₀(t)| e^{-1} / H₀(t)` where `H₀(t) > 0`. -/
theorem abs_phCondDensity_le {h₀ : ℝ → ℝ} {t : ℝ} (hH : 0 < cumHazard h₀ t)
    (ξ : ℝ × (Fin p → ℝ)) (x : Fin p → ℝ) :
    |phCondDensity h₀ ξ t x| ≤ |h₀ t| * (Real.exp (-1) / cumHazard h₀ t) := by
  rw [phCondDensity_eq]
  set H := cumHazard h₀ t
  set e := Real.exp (ξ.1 + x ⬝ᵥ ξ.2)
  have he : 0 < e := Real.exp_pos _
  have key : e * Real.exp (-(e * H)) ≤ Real.exp (-1) / H := by
    rw [le_div_iff₀ hH]
    calc e * Real.exp (-(e * H)) * H = (e * H) * Real.exp (-(e * H)) := by ring
      _ ≤ _ := Real.mul_exp_neg_le_exp_neg_one _
  rw [show e * h₀ t * Real.exp (-(e * H)) = h₀ t * (e * Real.exp (-(e * H))) by ring, abs_mul,
    abs_of_pos (by positivity : 0 < e * Real.exp (-(e * H)))]
  exact mul_le_mul_of_nonneg_left key (abs_nonneg _)

variable (F : Measure (Fin p → ℝ))

/-- **The survival integrand has local derivative envelopes** under a finite law with
integrable coordinates, at every time with `H₀(t) ≥ 0`. -/
theorem hasDerivEnvelope_phSurvival [IsFiniteMeasure F] {h₀ : ℝ → ℝ} {t : ℝ}
    (hH : 0 ≤ cumHazard h₀ t) (hx : ∀ j, Integrable (fun x => x j) F) :
    HasDerivEnvelope F
      (fun (ξ : ℝ × (Fin p → ℝ)) x => phSurvival (cumHazard h₀) (linearRelativeHazard ξ.1 ξ.2) x t)
      (fun ξ x => phSurvivalParamDeriv h₀ ξ t x) := by
  have hcL := continuous_linearPredictorCLM (p := p)
  refine ⟨fun ξ => ?_, fun ξ => ?_, fun x ξ => hasFDerivAt_phSurvival_linear h₀ t x ξ,
    fun x => ?_, fun ξ₀ => ?_⟩
  · refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun x => ?_)
    · have := continuous_linearRelativeHazard ξ.1 ξ.2
      exact (by unfold phSurvival; fun_prop :
        Continuous fun x => phSurvival (cumHazard h₀) (linearRelativeHazard ξ.1 ξ.2) x t)
        |>.aestronglyMeasurable
    · rw [phSurvival_linear_eq, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg (Real.exp_pos _).le hH
  · refine Continuous.aestronglyMeasurable ?_
    unfold phSurvivalParamDeriv
    simp only [dotProduct]
    fun_prop
  · unfold phSurvivalParamDeriv
    simp only [dotProduct]
    fun_prop
  · exact ⟨univ, univ_mem, fun x => Real.exp (-1) * (1 + ∑ j, |x j|),
      ((integrable_const 1).add (integrable_finsetSum _ fun j _ => (hx j).abs)).const_mul _,
      ae_of_all _ fun x ξ _ => norm_phSurvivalParamDeriv_le hH ξ x⟩

/-- **The density integrand has local derivative envelopes** under a finite law with integrable
coordinates, at every time with `H₀(t) > 0`. -/
theorem hasDerivEnvelope_phCondDensity [IsFiniteMeasure F] {h₀ : ℝ → ℝ} {t : ℝ}
    (hH : 0 < cumHazard h₀ t) (hx : ∀ j, Integrable (fun x => x j) F) :
    HasDerivEnvelope F (fun (ξ : ℝ × (Fin p → ℝ)) x => phCondDensity h₀ ξ t x)
      (fun ξ x => phCondDensityParamDeriv h₀ ξ t x) := by
  have hcL := continuous_linearPredictorCLM (p := p)
  refine ⟨fun ξ => ?_, fun ξ => ?_, fun x ξ => hasFDerivAt_phCondDensity h₀ t x ξ,
    fun x => ?_, fun ξ₀ => ?_⟩
  · refine Integrable.of_bound (C := |h₀ t| * (Real.exp (-1) / cumHazard h₀ t)) ?_
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_phCondDensity_le hH ξ x)
    refine Continuous.aestronglyMeasurable ?_
    simp only [phCondDensity_eq, dotProduct]
    fun_prop
  · refine Continuous.aestronglyMeasurable ?_
    unfold phCondDensityParamDeriv
    simp only [dotProduct]
    fun_prop
  · unfold phCondDensityParamDeriv
    simp only [dotProduct]
    fun_prop
  · exact ⟨univ, univ_mem,
      fun x => |h₀ t| * ((Real.exp (-1) + 4 * Real.exp (-2)) / cumHazard h₀ t) *
        (1 + ∑ j, |x j|),
      ((integrable_const 1).add (integrable_finsetSum _ fun j _ => (hx j).abs)).const_mul _,
      ae_of_all _ fun x ξ _ => norm_phCondDensityParamDeriv_le hH ξ x⟩

/-! ### The derivatives of the target functionals -/

/-- **The derivative of the target survival.** For a baseline hazard nonnegative at nonnegative
times, a target probability law `F` with integrable coordinates and `t ≥ 0`, the target survival
`ξ ↦ S(ξ, t) = ∫ exp(-e^η H₀(t)) F(dx)` has Fréchet derivative
`∫ phSurvivalParamDeriv h₀ ξ t x F(dx)` at every `ξ`, whose value at a direction
`v = (v₁, v₂)` is `-∫ S(ξ; t, x) e^η H₀(t) (v₁ + xᵀv₂) F(dx)`. -/
theorem hasFDerivAt_targetSurvival [IsProbabilityMeasure F] {h₀ : ℝ → ℝ}
    (hnn : ∀ u, 0 ≤ u → 0 ≤ h₀ u) (hx : ∀ j, Integrable (fun x => x j) F) {t : ℝ} (ht : 0 ≤ t)
    (ξ : ℝ × (Fin p → ℝ)) :
    HasFDerivAt (fun ξ => targetSurvival h₀ F ξ t) (∫ x, phSurvivalParamDeriv h₀ ξ t x ∂F) ξ ∧
      ∀ v, (∫ x, phSurvivalParamDeriv h₀ ξ t x ∂F) v =
        -∫ x, phSurvival (cumHazard h₀) (linearRelativeHazard ξ.1 ξ.2) x t *
          (Real.exp (ξ.1 + x ⬝ᵥ ξ.2) * cumHazard h₀ t) * (v.1 + x ⬝ᵥ v.2) ∂F := by
  have hE := hasDerivEnvelope_phSurvival F (cumHazard_nonneg hnn ht) hx
  refine ⟨(contDiff_integral_of_derivEnvelope hE).1 ξ, fun v => ?_⟩
  have hint : Integrable (fun x => phSurvivalParamDeriv h₀ ξ t x) F :=
    Integrable.mono' (((integrable_const 1).add (integrable_finsetSum _ fun j _ =>
      (hx j).abs)).const_mul (Real.exp (-1))) (hE.aestronglyMeasurable_deriv ξ)
      (ae_of_all _ fun x => norm_phSurvivalParamDeriv_le (cumHazard_nonneg hnn ht) ξ x)
  rw [ContinuousLinearMap.integral_apply hint, ← integral_neg]
  simp only [phSurvivalParamDeriv_apply]

/-- **The derivative of the target restricted mean.** For a locally integrable baseline hazard
nonnegative at nonnegative times, a target probability law `F` with integrable coordinates and
`τ ≥ 0`, the restricted mean `ξ ↦ ∫₀^τ S(ξ, s) ds` has Fréchet derivative
`∫₀^τ ∫ phSurvivalParamDeriv h₀ ξ s x F(dx) ds` at every `ξ`, whose value at a direction
`v = (v₁, v₂)` is `-∫₀^τ ∫ S(ξ; s, x) e^η H₀(s) (v₁ + xᵀv₂) F(dx) ds`. -/
theorem hasFDerivAt_restrictedMean_targetSurvival [IsProbabilityMeasure F] {h₀ : ℝ → ℝ}
    (hloc : ∀ a b, IntervalIntegrable h₀ volume a b) (hnn : ∀ u, 0 ≤ u → 0 ≤ h₀ u)
    (hx : ∀ j, Integrable (fun x => x j) F) {τ : ℝ} (hτ : 0 ≤ τ) (ξ : ℝ × (Fin p → ℝ)) :
    HasFDerivAt (fun ξ => restrictedMean (targetSurvival h₀ F ξ) τ)
        (∫ s in (0 : ℝ)..τ, ∫ x, phSurvivalParamDeriv h₀ ξ s x ∂F) ξ ∧
      ∀ v, (∫ s in (0 : ℝ)..τ, ∫ x, phSurvivalParamDeriv h₀ ξ s x ∂F) v =
        -∫ s in (0 : ℝ)..τ, ∫ x, phSurvival (cumHazard h₀) (linearRelativeHazard ξ.1 ξ.2) x s *
          (Real.exp (ξ.1 + x ⬝ᵥ ξ.2) * cumHazard h₀ s) * (v.1 + x ⬝ᵥ v.2) ∂F := by
  have hcH := continuous_cumHazard hloc
  have hcL := continuous_linearPredictorCLM (p := p)
  set ν := (volume.restrict (Ioc (0 : ℝ) τ)).prod F with hν
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) τ)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hmem : ∀ᵐ q ∂ν, q.1 ∈ Ioc 0 τ :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hg : Integrable (fun x : Fin p → ℝ => Real.exp (-1) * (1 + ∑ j, |x j|)) F :=
    ((integrable_const 1).add (integrable_finsetSum _ fun j _ => (hx j).abs)).const_mul _
  have hgν : Integrable (fun q : ℝ × (Fin p → ℝ) => 1 * (Real.exp (-1) * (1 + ∑ j, |q.2 j|)))
      ν := (integrable_const (1 : ℝ)).mul_prod hg
  have hS'c : ∀ ξ : ℝ × (Fin p → ℝ),
      Continuous fun q : ℝ × (Fin p → ℝ) => phSurvivalParamDeriv h₀ ξ q.1 q.2 := fun ξ => by
    unfold phSurvivalParamDeriv
    simp only [dotProduct]
    fun_prop
  have hbd : ∀ ξ : ℝ × (Fin p → ℝ), ∀ᵐ q ∂ν, ∀ ξ' ∈ (univ : Set (ℝ × (Fin p → ℝ))),
      ‖phSurvivalParamDeriv h₀ ξ' q.1 q.2‖ ≤ 1 * (Real.exp (-1) * (1 + ∑ j, |q.2 j|)) :=
    fun _ => hmem.mono fun q hq ξ' _ => by
      rw [one_mul]; exact norm_phSurvivalParamDeriv_le (cumHazard_nonneg hnn hq.1.le) ξ' q.2
  have hint' : Integrable (fun q : ℝ × (Fin p → ℝ) => phSurvivalParamDeriv h₀ ξ q.1 q.2) ν :=
    Integrable.mono' hgν (hS'c ξ).aestronglyMeasurable
      ((hbd ξ).mono fun q hq => hq ξ (mem_univ _))
  have hint : ∀ ξ : ℝ × (Fin p → ℝ), Integrable (fun q : ℝ × (Fin p → ℝ) =>
      phSurvival (cumHazard h₀) (linearRelativeHazard ξ.1 ξ.2) q.2 q.1) ν := fun ξ => by
    refine Integrable.of_bound (C := 1) ?_ (hmem.mono fun q hq => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      simp only [phSurvival_linear_eq, dotProduct]
      fun_prop
    · rw [phSurvival_linear_eq, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg (Real.exp_pos _).le (cumHazard_nonneg hnn hq.1.le)
  have hE : HasDerivEnvelope ν
      (fun (ξ : ℝ × (Fin p → ℝ)) (q : ℝ × (Fin p → ℝ)) =>
        phSurvival (cumHazard h₀) (linearRelativeHazard ξ.1 ξ.2) q.2 q.1)
      (fun ξ q => phSurvivalParamDeriv h₀ ξ q.1 q.2) :=
    ⟨hint, fun ξ => (hS'c ξ).aestronglyMeasurable,
      fun q ξ => hasFDerivAt_phSurvival_linear h₀ q.1 q.2 ξ,
      fun q => by unfold phSurvivalParamDeriv; simp only [dotProduct]; fun_prop,
      fun ξ₀ => ⟨univ, univ_mem, _, hgν, hbd ξ₀⟩⟩
  have heq : (fun ξ => restrictedMean (targetSurvival h₀ F ξ) τ) =
      fun ξ => ∫ q, phSurvival (cumHazard h₀) (linearRelativeHazard ξ.1 ξ.2) q.2 q.1 ∂ν := by
    funext ξ
    rw [restrictedMean, intervalIntegral.integral_of_le hτ, hν, integral_prod _ (hint ξ)]
    rfl
  have hD : ∫ q, phSurvivalParamDeriv h₀ ξ q.1 q.2 ∂ν =
      ∫ s in (0 : ℝ)..τ, ∫ x, phSurvivalParamDeriv h₀ ξ s x ∂F := by
    rw [hν, integral_prod _ hint', intervalIntegral.integral_of_le hτ]
  refine ⟨?_, fun v => ?_⟩
  · rw [heq, ← hD]
    exact (contDiff_integral_of_derivEnvelope hE).1 ξ
  · have hv : Integrable (fun q : ℝ × (Fin p → ℝ) => phSurvivalParamDeriv h₀ ξ q.1 q.2 v) ν :=
      (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hint'
    rw [← hD, ContinuousLinearMap.integral_apply hint', hν]
    rw [integral_prod _ hv, intervalIntegral.integral_of_le hτ, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [phSurvivalParamDeriv_apply, integral_neg]

/-- **The derivative of the marginal hazard.** For a target probability law `F` with integrable
coordinates and a time `t` with `H₀(t) > 0`, the marginal hazard `∫ N / ∫ D` with
`N = phCondDensity h₀ ξ t x` and `D = exp(-e^η H₀(t))` has Fréchet derivative
`(∫ D)⁻¹ ∫ N' - (∫ N / (∫ D)²) ∫ D'` at every `ξ`, whose value at a direction `v = (v₁, v₂)` is
`(∫ D)⁻¹ ∫ N (1 - e^η H₀(t)) (v₁ + xᵀv₂) F(dx) +
(∫ N / (∫ D)²) ∫ D e^η H₀(t) (v₁ + xᵀv₂) F(dx)`. -/
theorem hasFDerivAt_marginalHazard_ph [IsProbabilityMeasure F] {h₀ : ℝ → ℝ}
    (hx : ∀ j, Integrable (fun x => x j) F) {t : ℝ} (hH : 0 < cumHazard h₀ t)
    (ξ : ℝ × (Fin p → ℝ)) :
    HasFDerivAt (fun ξ => (∫ x, phCondDensity h₀ ξ t x ∂F) / targetSurvival h₀ F ξ t)
        ((targetSurvival h₀ F ξ t)⁻¹ • ∫ x, phCondDensityParamDeriv h₀ ξ t x ∂F -
          ((∫ x, phCondDensity h₀ ξ t x ∂F) / targetSurvival h₀ F ξ t ^ 2) •
            ∫ x, phSurvivalParamDeriv h₀ ξ t x ∂F) ξ ∧
      ∀ v, ((targetSurvival h₀ F ξ t)⁻¹ • ∫ x, phCondDensityParamDeriv h₀ ξ t x ∂F -
          ((∫ x, phCondDensity h₀ ξ t x ∂F) / targetSurvival h₀ F ξ t ^ 2) •
            ∫ x, phSurvivalParamDeriv h₀ ξ t x ∂F) v =
        (targetSurvival h₀ F ξ t)⁻¹ * ∫ x, phCondDensity h₀ ξ t x *
            (1 - Real.exp (ξ.1 + x ⬝ᵥ ξ.2) * cumHazard h₀ t) * (v.1 + x ⬝ᵥ v.2) ∂F +
          ((∫ x, phCondDensity h₀ ξ t x ∂F) / targetSurvival h₀ F ξ t ^ 2) *
            ∫ x, phSurvival (cumHazard h₀) (linearRelativeHazard ξ.1 ξ.2) x t *
              (Real.exp (ξ.1 + x ⬝ᵥ ξ.2) * cumHazard h₀ t) * (v.1 + x ⬝ᵥ v.2) ∂F := by
  have hEN := hasDerivEnvelope_phCondDensity F hH hx
  have hED := hasDerivEnvelope_phSurvival F hH.le hx
  have hN := (contDiff_integral_of_derivEnvelope hEN).1 ξ
  have hD : HasFDerivAt (fun ξ => targetSurvival h₀ F ξ t)
      (∫ x, phSurvivalParamDeriv h₀ ξ t x ∂F) ξ := (contDiff_integral_of_derivEnvelope hED).1 ξ
  have hpos : 0 < targetSurvival h₀ F ξ t := integral_exp_pos (hED.integrable ξ)
  have hinv := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt ξ hD
  have hf : (fun ξ => (∫ x, phCondDensity h₀ ξ t x ∂F) / targetSurvival h₀ F ξ t) =
      (fun ξ => ∫ x, phCondDensity h₀ ξ t x ∂F) *
        ((fun y : ℝ => y⁻¹) ∘ fun ξ => targetSurvival h₀ F ξ t) := by
    funext ξ
    simp [div_eq_mul_inv]
  refine ⟨?_, fun v => ?_⟩
  · rw [hf]
    refine (hN.mul hinv).congr_fderiv ?_
    simp only [Function.comp_apply]
    rw [smul_smul, div_eq_mul_inv]
    module
  · have hintN : Integrable (fun x => phCondDensityParamDeriv h₀ ξ t x) F := by
      obtain ⟨U, hU, g, hg, hb⟩ := hEN.envelope ξ
      exact Integrable.mono' hg (hEN.aestronglyMeasurable_deriv ξ)
        (hb.mono fun x hx => hx ξ (mem_of_mem_nhds hU))
    have hintD : Integrable (fun x => phSurvivalParamDeriv h₀ ξ t x) F := by
      obtain ⟨U, hU, g, hg, hb⟩ := hED.envelope ξ
      exact Integrable.mono' hg (hED.aestronglyMeasurable_deriv ξ)
        (hb.mono fun x hx => hx ξ (mem_of_mem_nhds hU))
    rw [sub_apply, smul_apply,
      smul_apply, ContinuousLinearMap.integral_apply hintN,
      ContinuousLinearMap.integral_apply hintD, smul_eq_mul, smul_eq_mul]
    simp only [phCondDensityParamDeriv_apply, phSurvivalParamDeriv_apply, integral_neg]
    ring

/-- **The derivative of the population hazard.** Under the hypotheses of
`hasFDerivAt_marginalHazard_ph`, with a measurable, locally integrable baseline hazard that is
nonnegative at nonnegative times and continuous on a ball `B(t, ε₀)` with `0 < ε₀ ≤ t`, the
population hazard `ξ ↦ popHazard F S_ξ t` of the target curve is the marginal hazard `∫ N / ∫ D`
(`popHazard_phSurvival_cumHazard`), so it has the Fréchet derivative
`(∫ D)⁻¹ ∫ N' - (∫ N / (∫ D)²) ∫ D'` at every `ξ`. -/
theorem hasFDerivAt_popHazard_ph [IsProbabilityMeasure F] {h₀ : ℝ → ℝ} (hm₀ : Measurable h₀)
    (hloc : ∀ a b, IntervalIntegrable h₀ volume a b) (hnn : ∀ u, 0 ≤ u → 0 ≤ h₀ u)
    (hx : ∀ j, Integrable (fun x => x j) F) {t ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀t : ε₀ ≤ t)
    (hc₀ : ContinuousOn h₀ (Metric.ball t ε₀)) (hH : 0 < cumHazard h₀ t)
    (ξ : ℝ × (Fin p → ℝ)) :
    HasFDerivAt (fun ξ : ℝ × (Fin p → ℝ) =>
        popHazard F (phSurvival (cumHazard h₀) (linearRelativeHazard ξ.1 ξ.2)) t)
      ((targetSurvival h₀ F ξ t)⁻¹ • ∫ x, phCondDensityParamDeriv h₀ ξ t x ∂F -
        ((∫ x, phCondDensity h₀ ξ t x ∂F) / targetSurvival h₀ F ξ t ^ 2) •
          ∫ x, phSurvivalParamDeriv h₀ ξ t x ∂F) ξ := by
  have heq : (fun ξ : ℝ × (Fin p → ℝ) =>
      popHazard F (phSurvival (cumHazard h₀) (linearRelativeHazard ξ.1 ξ.2)) t) =
      fun ξ => (∫ x, phCondDensity h₀ ξ t x ∂F) / targetSurvival h₀ F ξ t := by
    funext ξ
    exact popHazard_phSurvival_cumHazard (continuous_linearRelativeHazard ξ.1 ξ.2).measurable
      (ae_of_all _ fun x => (linearRelativeHazard_pos ξ.1 ξ.2 x).le) hm₀ hnn
      (fun u _ => hloc 0 u) hε₀ hε₀t hc₀ hH
  rw [heq]
  exact (hasFDerivAt_marginalHazard_ph F hx hH ξ).1

/-! ### A numeric check -/

/-- **The derivatives on a two valued covariate.** Take the unit baseline hazard, the covariate
law of mass `1/2` at `0` and at `1`, the parameter `ξ = (0, log 2)` (relative hazards `1` and
`2`) and the direction `v = (1, 0)` of the intercept. At `t = τ = log 2` the derivative of the
target survival is `-(log 2) / 2`, that of the restricted mean is `-(7 - 6 log 2) / 16`, and that
of the population hazard (the marginal hazard `∫ N / ∫ D`) is `4/3 - (2/9) log 2`. Each
derivative is given by `hasFDerivAt_targetSurvival`, `hasFDerivAt_restrictedMean_targetSurvival`
and `hasFDerivAt_popHazard_ph` with every hypothesis discharged. -/
theorem targetSurvival_deriv_instance :
    HasFDerivAt (fun ξ => targetSurvival (fun _ => 1) (twoAtomLaw ![0] ![1] (1 / 2)) ξ
        (Real.log 2)) (∫ x, phSurvivalParamDeriv (fun _ => 1) ((0 : ℝ), ![Real.log 2])
          (Real.log 2) x ∂twoAtomLaw ![0] ![1] (1 / 2)) ((0 : ℝ), ![Real.log 2]) ∧
    (∫ x, phSurvivalParamDeriv (fun _ => 1) ((0 : ℝ), ![Real.log 2]) (Real.log 2) x
        ∂twoAtomLaw ![0] ![1] (1 / 2)) ((1 : ℝ), (0 : Fin 1 → ℝ)) = -(Real.log 2 / 2) ∧
      HasFDerivAt (fun ξ => restrictedMean (targetSurvival (fun _ => 1)
          (twoAtomLaw ![0] ![1] (1 / 2)) ξ) (Real.log 2))
        (∫ s in (0 : ℝ)..Real.log 2, ∫ x, phSurvivalParamDeriv (fun _ => 1)
          ((0 : ℝ), ![Real.log 2]) s x ∂twoAtomLaw ![0] ![1] (1 / 2)) ((0 : ℝ), ![Real.log 2]) ∧
      (∫ s in (0 : ℝ)..Real.log 2, ∫ x, phSurvivalParamDeriv (fun _ => 1)
        ((0 : ℝ), ![Real.log 2]) s x ∂twoAtomLaw ![0] ![1] (1 / 2))
          ((1 : ℝ), (0 : Fin 1 → ℝ)) = -((7 - 6 * Real.log 2) / 16) ∧
      HasFDerivAt (fun ξ : ℝ × (Fin 1 → ℝ) => popHazard (twoAtomLaw ![0] ![1] (1 / 2))
          (phSurvival (cumHazard fun _ => 1) (linearRelativeHazard ξ.1 ξ.2)) (Real.log 2))
        ((targetSurvival (fun _ => 1) (twoAtomLaw ![0] ![1] (1 / 2)) ((0 : ℝ), ![Real.log 2])
          (Real.log 2))⁻¹ • ∫ x, phCondDensityParamDeriv (fun _ => 1) ((0 : ℝ), ![Real.log 2])
            (Real.log 2) x ∂twoAtomLaw ![0] ![1] (1 / 2) -
        ((∫ x, phCondDensity (fun _ => 1) ((0 : ℝ), ![Real.log 2]) (Real.log 2) x
            ∂twoAtomLaw ![0] ![1] (1 / 2)) /
          targetSurvival (fun _ => 1) (twoAtomLaw ![0] ![1] (1 / 2)) ((0 : ℝ), ![Real.log 2])
            (Real.log 2) ^ 2) • ∫ x, phSurvivalParamDeriv (fun _ => 1) ((0 : ℝ), ![Real.log 2])
              (Real.log 2) x ∂twoAtomLaw ![0] ![1] (1 / 2)) ((0 : ℝ), ![Real.log 2]) ∧
      ((targetSurvival (fun _ => 1) (twoAtomLaw ![0] ![1] (1 / 2)) ((0 : ℝ), ![Real.log 2])
          (Real.log 2))⁻¹ • ∫ x, phCondDensityParamDeriv (fun _ => 1) ((0 : ℝ), ![Real.log 2])
            (Real.log 2) x ∂twoAtomLaw ![0] ![1] (1 / 2) -
        ((∫ x, phCondDensity (fun _ => 1) ((0 : ℝ), ![Real.log 2]) (Real.log 2) x
            ∂twoAtomLaw ![0] ![1] (1 / 2)) /
          targetSurvival (fun _ => 1) (twoAtomLaw ![0] ![1] (1 / 2)) ((0 : ℝ), ![Real.log 2])
            (Real.log 2) ^ 2) • ∫ x, phSurvivalParamDeriv (fun _ => 1) ((0 : ℝ), ![Real.log 2])
              (Real.log 2) x ∂twoAtomLaw ![0] ![1] (1 / 2)) ((1 : ℝ), (0 : Fin 1 → ℝ)) =
        4 / 3 - 2 / 9 * Real.log 2 := by
  have := isProbabilityMeasure_twoAtomLaw (x₁ := ![(0 : ℝ)]) (x₂ := ![1]) (t := 1 / 2)
    (by norm_num) (by norm_num)
  have hx : ∀ j, Integrable (fun x : Fin 1 → ℝ => x j) (twoAtomLaw ![0] ![1] (1 / 2)) :=
    fun _ => integrable_twoAtomLaw _
  have hnn : ∀ u : ℝ, 0 ≤ u → 0 ≤ (fun _ => (1 : ℝ)) u := fun _ _ => zero_le_one
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have e1 : Real.exp (Real.log 2) = 2 := Real.exp_log two_pos
  have e2 : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, e1, one_div]
  have e3 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
    rw [show 2 * Real.log 2 = Real.log 2 + Real.log 2 by ring, neg_add, Real.exp_add, e2]
    norm_num
  have c1 : ∀ t, cumHazard (fun _ => (1 : ℝ)) t = t := fun t => by simp [cumHazard]
  have hloc : ∀ a b, IntervalIntegrable (fun _ => (1 : ℝ)) volume a b :=
    fun _ _ => intervalIntegrable_const
  have hH : 0 < cumHazard (fun _ => (1 : ℝ)) (Real.log 2) := by rw [c1]; exact hL
  have s0 : ∀ t, phSurvival (cumHazard fun _ => (1 : ℝ)) (linearRelativeHazard 0 ![Real.log 2])
      ![0] t = Real.exp (-t) := fun t => by
    simp [phSurvival, linearRelativeHazard, c1, dotProduct]
  have s1 : ∀ t, phSurvival (cumHazard fun _ => (1 : ℝ)) (linearRelativeHazard 0 ![Real.log 2])
      ![1] t = Real.exp (-(2 * t)) := fun t => by
    simp [phSurvival, linearRelativeHazard, c1, dotProduct, e1]
  refine ⟨(hasFDerivAt_targetSurvival _ hnn hx hL.le _).1, ?_,
    (hasFDerivAt_restrictedMean_targetSurvival _ hloc hnn hx hL.le _).1, ?_,
    hasFDerivAt_popHazard_ph _ measurable_const hloc hnn hx hL le_rfl continuousOn_const hH _, ?_⟩
  · rw [(hasFDerivAt_targetSurvival _ hnn hx hL.le _).2, integral_twoAtomLaw (by norm_num)
      (by norm_num)]
    simp [s0, s1, c1, dotProduct, e1, e2, e3]
    ring
  · have hd : ∀ s ∈ uIcc (0 : ℝ) (Real.log 2), HasDerivAt
        (fun s => -(((s + 1) * Real.exp (-s) + (s + 1 / 2) * Real.exp (-(2 * s))) / 2))
        ((1 - 2⁻¹) * (Real.exp (-s) * s) + 2⁻¹ * (Real.exp (-(2 * s)) * (2 * s))) s := by
      intro s _
      have h1 := ((hasDerivAt_id s).add_const 1).mul (hasDerivAt_neg s).exp
      have h2 := ((hasDerivAt_id s).add_const (1 / 2)).mul
        (((hasDerivAt_id s).const_mul 2).neg.exp)
      refine (((h1.add h2).div_const 2).neg).congr_deriv ?_
      simp only [id, Pi.neg_apply]
      ring
    rw [(hasFDerivAt_restrictedMean_targetSurvival _ hloc hnn hx hL.le _).2, neg_inj]
    refine Eq.trans (intervalIntegral.integral_congr (g := fun s => (1 - 2⁻¹) *
      (Real.exp (-s) * s) + 2⁻¹ * (Real.exp (-(2 * s)) * (2 * s))) fun s _ => ?_) ?_
    · rw [integral_twoAtomLaw (by norm_num) (by norm_num)]
      simp [s0, s1, c1, dotProduct, e1]
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun s : ℝ => (1 - 2⁻¹) * (Real.exp (-s) * s) +
          2⁻¹ * (Real.exp (-(2 * s)) * (2 * s))).intervalIntegrable _ _)]
      simp only [e2, e3, neg_zero, mul_zero, Real.exp_zero]
      ring
  · have lr0 : linearRelativeHazard 0 ![Real.log 2] ![0] = 1 := by
      simp [linearRelativeHazard, dotProduct]
    have lr1 : linearRelativeHazard 0 ![Real.log 2] ![1] = 2 := by
      simp [linearRelativeHazard, dotProduct, e1]
    rw [(hasFDerivAt_marginalHazard_ph _ hx hH _).2]
    simp only [targetSurvival, popSurvival, phCondDensity,
      integral_twoAtomLaw (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    simp [s0, s1, lr0, lr1, c1, dotProduct, e1, e2, e3]
    ring

end NetworkMetaRegression

end CausalInference
