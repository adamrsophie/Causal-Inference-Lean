/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.ExponentialDispersion
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import CausalInference.Estimation.FisherInformation

/-!
# Mean, variance, variance function and canonical link of an exponential dispersion family

For the family with base measure `ν` and dispersion `φ > 0` (`ExpDispersion.law`), the
cumulant function `b(θ) = φ K(θ / φ)` is analytic on the natural parameter set, and the mean and
the variance of the member with natural parameter `θ` are derived from the derivatives of the
cumulant generating function of the base measure (Mathlib's `integral_tilted_mul_self` and
`variance_tilted_mul`): `E[Y] = b'(θ)` and `Var[Y] = φ b''(θ)`. If the base measure is not
concentrated at one point, the variance is positive, so `b'' > 0` and `b` is strictly convex.

The properties of `b` that the theory of generalized linear models uses are collected in
`IsCumulantFunction Θ b`: an open convex set `Θ` on which `b` is analytic with `b'' > 0`. For
such a `b` the mean map `b'` is a strictly increasing bijection from `Θ` onto the open interval
`meanSpace b Θ`, its inverse is the **canonical link** `θ(μ)` (`canonicalLink`), with derivative
`1 / V(μ)` where `V(μ) = b''(θ(μ))` is the **variance function** (`varianceFunction`). For the
exponential dispersion family, `Var[Y] = φ V(E[Y])`.

## Main definitions

* `ExpDispersion.IsCumulantFunction`, `ExpDispersion.meanSpace`, `ExpDispersion.canonicalLink`,
  `ExpDispersion.varianceFunction`.

## Main results

* `deriv_cumulant`, `deriv_deriv_cumulant`: the derivatives of `b` from those of the cumulant
  generating function.
* `integral_law_id`: the mean is `b'(θ)`. `variance_law`: the variance is `φ b''(θ)`.
* `variance_law_pos`, `isCumulantFunction_cumulant`, `strictConvexOn_cumulant`: if the base
  measure is not a point mass, `b'' > 0` and `b` is strictly convex.
* `IsCumulantFunction.strictMonoOn_deriv`, `IsCumulantFunction.isOpen_meanSpace`,
  `IsCumulantFunction.canonicalLink_deriv`, `IsCumulantFunction.deriv_canonicalLink`,
  `IsCumulantFunction.hasDerivAt_canonicalLink`, `IsCumulantFunction.eqOn_canonicalLink_iff`.
* `variance_law_eq_varianceFunction`: `Var[Y] = φ V(E[Y])`.

## References

* B. Jørgensen (1987), *Exponential dispersion models*, Journal of the Royal Statistical
  Society B 49.
* P. McCullagh and J. A. Nelder (1989), *Generalized Linear Models*, 2nd edition.
-/

@[expose] public section

namespace CausalInference

namespace ExpDispersion

open MeasureTheory ProbabilityTheory Real Set Filter Topology

variable {ν : Measure ℝ} {φ θ : ℝ}

/-! ### Derivatives of the cumulant function -/

theorem cumulant_eq_comp (ν : Measure ℝ) (φ : ℝ) :
    cumulant ν φ = fun θ => φ * cgf id ν (φ⁻¹ * θ) := by
  funext θ
  rw [cumulant, div_eq_inv_mul]

/-- `b'(θ) = K'(θ / φ)`. -/
theorem deriv_cumulant (ν : Measure ℝ) {φ : ℝ} (hφ : φ ≠ 0) (θ : ℝ) :
    deriv (cumulant ν φ) θ = deriv (cgf id ν) (θ / φ) := by
  rw [cumulant_eq_comp, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hφ, one_mul, div_eq_inv_mul]

/-- `b''(θ) = K''(θ / φ) / φ`. -/
theorem deriv_deriv_cumulant (ν : Measure ℝ) {φ : ℝ} (hφ : φ ≠ 0) (θ : ℝ) :
    deriv (deriv (cumulant ν φ)) θ = φ⁻¹ * iteratedDeriv 2 (cgf id ν) (θ / φ) := by
  have e : deriv (cumulant ν φ) = fun θ => deriv (cgf id ν) (φ⁻¹ * θ) := by
    funext θ
    rw [deriv_cumulant ν hφ, div_eq_inv_mul]
  rw [e, deriv_comp_mul_left, smul_eq_mul, iteratedDeriv_succ, iteratedDeriv_one,
    div_eq_inv_mul]

/-- The cumulant function is analytic on the natural parameter set. -/
theorem analyticAt_cumulant (hθ : θ ∈ natParamSet ν φ) : AnalyticAt ℝ (cumulant ν φ) θ := by
  have hK := analyticAt_cgf (X := id) (μ := ν) hθ
  have hlin : AnalyticAt ℝ (fun s : ℝ => s / φ) θ := by fun_prop
  exact analyticAt_const.mul (hK.comp (f := fun s : ℝ => s / φ) hlin)

theorem analyticOnNhd_cumulant : AnalyticOnNhd ℝ (cumulant ν φ) (natParamSet ν φ) :=
  fun _ hθ => analyticAt_cumulant hθ

/-! ### Mean and variance -/

/-- **The mean of the member is `b'(θ)`.** -/
theorem integral_law_id (hφ : φ ≠ 0) (hθ : θ ∈ natParamSet ν φ) :
    ∫ y, y ∂law ν φ θ = deriv (cumulant ν φ) θ := by
  rw [deriv_cumulant ν hφ]
  exact integral_tilted_mul_self (X := id) hθ

/-- The identity is square integrable (indeed has all moments) under each member. -/
theorem memLp_id_law (hθ : θ ∈ natParamSet ν φ) (p : NNReal) : MemLp id p (law ν φ θ) :=
  memLp_tilted_mul (X := id) hθ p

/-- **The variance of the member is `φ b''(θ)`.** -/
theorem variance_law (hφ : φ ≠ 0) (hθ : θ ∈ natParamSet ν φ) :
    variance id (law ν φ θ) = φ * deriv (deriv (cumulant ν φ)) θ := by
  rw [deriv_deriv_cumulant ν hφ, ← mul_assoc, mul_inv_cancel₀ hφ, one_mul]
  exact variance_tilted_mul (X := id) hθ

/-- **The variance is positive unless the base measure is a point mass.** If no `c` has
`y = c` for `ν`-almost every `y`, every member has positive variance. -/
theorem variance_law_pos (hθ : θ ∈ natParamSet ν φ) (hpt : ¬ ∃ c, ∀ᵐ y ∂ν, y = c) :
    0 < variance id (law ν φ θ) := by
  have hν : ν ≠ 0 := by
    rintro rfl
    exact hpt ⟨0, by simp⟩
  have := isProbabilityMeasure_law hν hθ
  refine lt_of_le_of_ne (variance_nonneg _ _) fun h => hpt ?_
  have hc := ae_eq_integral_of_variance_eq_zero (memLp_id_law hθ 2) h.symm
  exact ⟨_, absolutelyContinuous_tilted (integrable_exp_of_mem hθ) hc⟩

/-- **`b'' > 0`** on the natural parameter set when the base measure is not a point mass. -/
theorem deriv_deriv_cumulant_pos (hφ : 0 < φ) (hθ : θ ∈ natParamSet ν φ)
    (hpt : ¬ ∃ c, ∀ᵐ y ∂ν, y = c) : 0 < deriv (deriv (cumulant ν φ)) θ := by
  have h := variance_law_pos hθ hpt
  rw [variance_law hφ.ne' hθ] at h
  exact pos_of_mul_pos_right h hφ.le

/-! ### Cumulant functions -/

/-- The properties of a **cumulant function** `b` on a set `Θ` used by generalized linear
models: `Θ` is open and convex, `b` is analytic on `Θ`, and `b'' > 0` on `Θ`. The cumulant
function of an exponential dispersion family whose base measure is not a point mass has them
(`isCumulantFunction_cumulant`). -/
structure IsCumulantFunction (Θ : Set ℝ) (b : ℝ → ℝ) : Prop where
  isOpen : IsOpen Θ
  convex : Convex ℝ Θ
  analyticOnNhd : AnalyticOnNhd ℝ b Θ
  deriv_deriv_pos : ∀ θ ∈ Θ, 0 < deriv (deriv b) θ

/-- **The cumulant function of an exponential dispersion family is a cumulant function** in the
sense of `IsCumulantFunction` when the base measure is not a point mass. -/
theorem isCumulantFunction_cumulant (hφ : 0 < φ) (hpt : ¬ ∃ c, ∀ᵐ y ∂ν, y = c) :
    IsCumulantFunction (natParamSet ν φ) (cumulant ν φ) where
  isOpen := isOpen_natParamSet
  convex := convex_natParamSet
  analyticOnNhd := analyticOnNhd_cumulant
  deriv_deriv_pos _ hθ := deriv_deriv_cumulant_pos hφ hθ hpt

/-- The **mean space** `b'(Θ)`. -/
noncomputable def meanSpace (b : ℝ → ℝ) (Θ : Set ℝ) : Set ℝ := deriv b '' Θ

/-- The **canonical link** `θ(μ)`: the inverse of the mean map `b'` on `Θ`. -/
noncomputable def canonicalLink (b : ℝ → ℝ) (Θ : Set ℝ) (μ : ℝ) : ℝ :=
  Function.invFunOn (deriv b) Θ μ

/-- The **variance function** `V(μ) = b''(θ(μ))`. -/
noncomputable def varianceFunction (b : ℝ → ℝ) (Θ : Set ℝ) (μ : ℝ) : ℝ :=
  deriv (deriv b) (canonicalLink b Θ μ)

theorem canonicalLink_mem {b : ℝ → ℝ} {Θ : Set ℝ} {μ : ℝ} (hμ : μ ∈ meanSpace b Θ) :
    canonicalLink b Θ μ ∈ Θ :=
  Function.invFunOn_mem hμ

/-- The canonical link inverts the mean map on the mean space: `b'(θ(μ)) = μ`. -/
theorem deriv_canonicalLink {b : ℝ → ℝ} {Θ : Set ℝ} {μ : ℝ} (hμ : μ ∈ meanSpace b Θ) :
    deriv b (canonicalLink b Θ μ) = μ :=
  Function.invFunOn_eq hμ

theorem deriv_mem_meanSpace {b : ℝ → ℝ} {Θ : Set ℝ} (hθ : θ ∈ Θ) : deriv b θ ∈ meanSpace b Θ :=
  ⟨θ, hθ, rfl⟩

namespace IsCumulantFunction

variable {Θ : Set ℝ} {b : ℝ → ℝ} (h : IsCumulantFunction Θ b)
include h

theorem hasStrictDerivAt (hθ : θ ∈ Θ) : HasStrictDerivAt b (deriv b θ) θ :=
  (h.analyticOnNhd θ hθ).hasStrictDerivAt

theorem hasDerivAt (hθ : θ ∈ Θ) : HasDerivAt b (deriv b θ) θ :=
  (h.hasStrictDerivAt hθ).hasDerivAt

theorem analyticOnNhd_deriv : AnalyticOnNhd ℝ (deriv b) Θ := h.analyticOnNhd.deriv

theorem hasStrictDerivAt_deriv (hθ : θ ∈ Θ) :
    HasStrictDerivAt (deriv b) (deriv (deriv b) θ) θ :=
  (h.analyticOnNhd_deriv θ hθ).hasStrictDerivAt

theorem hasDerivAt_deriv (hθ : θ ∈ Θ) : HasDerivAt (deriv b) (deriv (deriv b) θ) θ :=
  (h.hasStrictDerivAt_deriv hθ).hasDerivAt

theorem continuousOn : ContinuousOn b Θ := h.analyticOnNhd.continuousOn

theorem continuousOn_deriv : ContinuousOn (deriv b) Θ := h.analyticOnNhd_deriv.continuousOn

theorem continuousOn_deriv_deriv : ContinuousOn (deriv (deriv b)) Θ :=
  h.analyticOnNhd_deriv.deriv.continuousOn

/-- **The mean map `b'` is strictly increasing on `Θ`.** -/
theorem strictMonoOn_deriv : StrictMonoOn (deriv b) Θ :=
  strictMonoOn_of_deriv_pos h.convex h.continuousOn_deriv fun x hx =>
    h.deriv_deriv_pos x (interior_subset hx)

/-- **The cumulant function is strictly convex on `Θ`.** -/
theorem strictConvexOn : StrictConvexOn ℝ Θ b := by
  refine StrictMonoOn.strictConvexOn_of_deriv h.convex h.continuousOn ?_
  rw [h.isOpen.interior_eq]
  exact h.strictMonoOn_deriv

/-- The canonical link inverts the mean map on `Θ`: `θ(b'(θ)) = θ`. -/
theorem canonicalLink_deriv (hθ : θ ∈ Θ) : canonicalLink b Θ (deriv b θ) = θ :=
  h.strictMonoOn_deriv.injOn (Function.invFunOn_mem ⟨θ, hθ, rfl⟩) hθ
    (Function.invFunOn_eq ⟨θ, hθ, rfl⟩)

/-- `V(b'(θ)) = b''(θ)`. -/
theorem varianceFunction_deriv (hθ : θ ∈ Θ) :
    varianceFunction b Θ (deriv b θ) = deriv (deriv b) θ := by
  rw [varianceFunction, h.canonicalLink_deriv hθ]

/-- **The variance function is positive** on the mean space. -/
theorem varianceFunction_pos {μ : ℝ} (hμ : μ ∈ meanSpace b Θ) : 0 < varianceFunction b Θ μ :=
  h.deriv_deriv_pos _ (canonicalLink_mem hμ)

/-- **The mean space is open.** -/
theorem isOpen_meanSpace : IsOpen (meanSpace b Θ) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨θ, hθ, rfl⟩
  rw [← (h.hasStrictDerivAt_deriv hθ).map_nhds_eq (h.deriv_deriv_pos θ hθ).ne']
  exact image_mem_map (h.isOpen.mem_nhds hθ)

/-- **The mean space is an interval.** -/
theorem convex_meanSpace : Convex ℝ (meanSpace b Θ) :=
  convex_iff_ordConnected.2 (h.convex.isPreconnected.image _ h.continuousOn_deriv).ordConnected

/-- **The canonical link is differentiable with derivative `1 / V(μ)`** on the mean space. -/
theorem hasStrictDerivAt_canonicalLink {μ : ℝ} (hμ : μ ∈ meanSpace b Θ) :
    HasStrictDerivAt (canonicalLink b Θ) (varianceFunction b Θ μ)⁻¹ μ := by
  have hm := canonicalLink_mem hμ
  have hev : ∀ᶠ x in 𝓝 (canonicalLink b Θ μ), canonicalLink b Θ (deriv b x) = x :=
    eventually_of_mem (h.isOpen.mem_nhds hm) fun x hx => h.canonicalLink_deriv hx
  have := (h.hasStrictDerivAt_deriv hm).to_local_left_inverse (h.deriv_deriv_pos _ hm).ne' hev
  rwa [deriv_canonicalLink hμ] at this

theorem hasDerivAt_canonicalLink {μ : ℝ} (hμ : μ ∈ meanSpace b Θ) :
    HasDerivAt (canonicalLink b Θ) (varianceFunction b Θ μ)⁻¹ μ :=
  (h.hasStrictDerivAt_canonicalLink hμ).hasDerivAt

/-- **The canonical link is strictly increasing** on the mean space. -/
theorem strictMonoOn_canonicalLink : StrictMonoOn (canonicalLink b Θ) (meanSpace b Θ) := by
  intro μ hμ μ' hμ' hlt
  rw [← h.strictMonoOn_deriv.lt_iff_lt (canonicalLink_mem hμ) (canonicalLink_mem hμ'),
    deriv_canonicalLink hμ, deriv_canonicalLink hμ']
  exact hlt

/-- **Characterization of the canonical link**: a function `g` agrees with the canonical link on
the mean space if and only if `g(b'(θ)) = θ` for every `θ ∈ Θ`, that is, the linear predictor
`g(μ)` is the natural parameter. -/
theorem eqOn_canonicalLink_iff (g : ℝ → ℝ) :
    EqOn g (canonicalLink b Θ) (meanSpace b Θ) ↔ ∀ θ ∈ Θ, g (deriv b θ) = θ := by
  refine ⟨fun hg θ hθ => (hg ⟨θ, hθ, rfl⟩).trans (h.canonicalLink_deriv hθ), ?_⟩
  rintro hg _ ⟨θ, hθ, rfl⟩
  rw [hg θ hθ, h.canonicalLink_deriv hθ]

end IsCumulantFunction

/-- **The variance is the dispersion times the variance function of the mean**:
`Var[Y] = φ V(E[Y])` for every member, when the base measure is not a point mass. -/
theorem variance_law_eq_varianceFunction (hφ : 0 < φ) (hpt : ¬ ∃ c, ∀ᵐ y ∂ν, y = c)
    (hθ : θ ∈ natParamSet ν φ) :
    variance id (law ν φ θ) =
      φ * varianceFunction (cumulant ν φ) (natParamSet ν φ) (∫ y, y ∂law ν φ θ) := by
  rw [integral_law_id hφ.ne' hθ,
    (isCumulantFunction_cumulant hφ hpt).varianceFunction_deriv hθ, variance_law hφ.ne' hθ]

/-- The cumulant function of an exponential dispersion family is strictly convex on the natural
parameter set when the base measure is not a point mass. -/
theorem strictConvexOn_cumulant (hφ : 0 < φ) (hpt : ¬ ∃ c, ∀ᵐ y ∂ν, y = c) :
    StrictConvexOn ℝ (natParamSet ν φ) (cumulant ν φ) :=
  (isCumulantFunction_cumulant hφ hpt).strictConvexOn

/-! ### The score and the Fisher information of the family -/

/-- **The score of the family** is `(y - b'(θ)) / φ`. -/
theorem score_family (hν : ν ≠ 0) (hφ : φ ≠ 0) (hθ : θ ∈ natParamSet ν φ) (y : ℝ) :
    (family ν φ hν hφ).score θ y = (y - deriv (cumulant ν φ) θ) / φ := by
  have hb : HasDerivAt (cumulant ν φ) (deriv (cumulant ν φ) θ) θ :=
    (analyticAt_cumulant hθ).differentiableAt.hasDerivAt
  have hd : HasDerivAt (fun u => density ν φ u y)
      (density ν φ θ y * ((y - deriv (cumulant ν φ) θ) / φ)) θ := by
    have h1 : HasDerivAt (fun u => (y * u - cumulant ν φ u) / φ)
        ((y - deriv (cumulant ν φ) θ) / φ) θ := by
      have := (((hasDerivAt_id θ).const_mul y).sub hb).div_const φ
      simpa using this
    exact h1.exp
  rw [ParametricFamily.score, ParametricFamily.densityDeriv]
  change deriv (fun u => density ν φ u y) θ / density ν φ θ y = _
  rw [hd.deriv, mul_div_cancel_left₀ _ (density_pos θ y).ne']

/-- **The Fisher information of the family** is `b''(θ) / φ`. -/
theorem fisherInfo_family (hν : ν ≠ 0) (hφ : φ ≠ 0) (hθ : θ ∈ natParamSet ν φ) :
    (family ν φ hν hφ).fisherInfo θ = deriv (deriv (cumulant ν φ)) θ / φ := by
  have hv := variance_law hφ hθ
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  simp only [id_eq] at hv
  rw [integral_law_id hφ hθ] at hv
  rw [ParametricFamily.fisherInfo, family_law hν hφ hθ]
  simp_rw [score_family hν hφ hθ, div_pow, integral_div]
  rw [hv]
  field_simp

end ExpDispersion

end CausalInference
