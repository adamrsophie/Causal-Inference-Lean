/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.ExponentialDispersionMoments
public import CausalInference.PopulationAdjustment.OutcomeModelFitLikelihood
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-!
# Generalized linear models: log likelihood, score, information and iteratively reweighted
least squares

A generalized linear model has a design `X` (rows `xᵢ`), coefficients `β`, linear predictors
`ηᵢ = xᵢ ⬝ β`, prior weights `wᵢ`, dispersion `φ` and a cumulant function `b`
(`ExpDispersion.IsCumulantFunction Θ b`). The natural parameter of observation `i` is
`θᵢ = h(ηᵢ)`; for a link `g` with inverse `m`, `h = θ ∘ m` with `θ` the canonical link, and for
the canonical link `h = id`. The log likelihood, up to a term free of `β`, is
`ℓ(β) = ∑ᵢ wᵢ (yᵢ θᵢ - b(θᵢ)) / φ` (`GLM.logLik`).

* **Score.** `∂ℓ/∂β_j = ∑ᵢ wᵢ (yᵢ - b'(θᵢ)) h'(ηᵢ) x_ij / φ` (`hasDerivAt_logLik`); for a link
  with inverse `m` and `dμ/dη = 1 / g'(μ)` it is the score `Xᵀ r` with
  `rᵢ = wᵢ (yᵢ - μᵢ) / (φ V(μᵢ) g'(μᵢ))` (`hasDerivAt_logLik_link`, `linkScore_eq_mulVec`);
  under the canonical link it reduces to `Xᵀ (w (y - μ)) / φ` (`hasDerivAt_logLik_canonical`).
* **Information.** The observed information `-∂²ℓ/∂β_j∂β_k` (`obsInfo`) is the expected
  information `Xᵀ W X` with weights `Wᵢ = wᵢ b''(θᵢ) h'(ηᵢ)² / φ` (`expInfo`) minus a term
  linear in `y - μ` (`obsInfo_eq`); its expectation under the model is `Xᵀ W X`
  (`integral_obsInfo`, `integral_obsInfo_law`), and under the canonical link it equals `Xᵀ W X`
  for every response (`obsInfo_canonical`). `Xᵀ W X` is positive definite when `X` has full
  column rank (`expInfo_posDef`).
* **Iteratively reweighted least squares.** With the working response
  `zᵢ = ηᵢ + (yᵢ - μᵢ) / (b''(θᵢ) h'(ηᵢ))`, the score is `Xᵀ W (z - X β)`
  (`score_eq_working`), the weighted least squares step `(Xᵀ W X)⁻¹ Xᵀ W z` is the Fisher scoring
  step `β + (Xᵀ W X)⁻¹ U(β)` (`irlsStep_eq_fisherScoring`), and `β` is a fixed point of the step if
  and only if it solves the score equations (`irlsStep_eq_self_iff`).
* **The library's likelihood.** For the family `ExpDispersion.density` under the canonical link,
  the logarithm of `PopulationAdjustment.glmLikelihood` is `GLM.logLik` with unit weights
  (`log_glmLikelihood_density`).

## Main definitions

* `GLM.logLik`, `GLM.score`, `GLM.linkScore`, `GLM.workWeight`, `GLM.expInfo`, `GLM.obsInfo`,
  `GLM.workResponse`, `GLM.irlsStep`.

## References

* J. A. Nelder and R. W. M. Wedderburn (1972), *Generalized linear models*, Journal of the Royal
  Statistical Society A 135.
* P. McCullagh and J. A. Nelder (1989), *Generalized Linear Models*, 2nd edition.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix ExpDispersion

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Log likelihood and score -/

/-- The **log likelihood** of a generalized linear model with cumulant function `b` and natural
parameter map `h` (`θᵢ = h(ηᵢ)`), up to the additive term free of `β`:
`ℓ(β) = ∑ᵢ wᵢ (yᵢ θᵢ - b(θᵢ)) / φ` with `ηᵢ = (X β)ᵢ`. -/
noncomputable def logLik (b h : ℝ → ℝ) (X : Matrix ι κ ℝ) (w y : ι → ℝ) (φ : ℝ)
    (β : κ → ℝ) : ℝ :=
  ∑ i, w i * (y i * h ((X *ᵥ β) i) - b (h ((X *ᵥ β) i))) / φ

/-- The **score** `∑ᵢ wᵢ (yᵢ - b'(θᵢ)) h'(ηᵢ) x_ij / φ`, with `h'` the derivative of the natural
parameter map. -/
noncomputable def score (b h h' : ℝ → ℝ) (X : Matrix ι κ ℝ) (w y : ι → ℝ) (φ : ℝ)
    (β : κ → ℝ) (j : κ) : ℝ :=
  ∑ i, w i * (y i - deriv b (h ((X *ᵥ β) i))) * h' ((X *ᵥ β) i) * X i j / φ

/-- The **score in the link form** `∑ᵢ wᵢ (yᵢ - μᵢ) / (φ V(μᵢ) g'(μᵢ)) x_ij`, with mean function
`m` (`μᵢ = m(ηᵢ)`), link derivative `g'` and variance function `V`. -/
noncomputable def linkScore (V m g' : ℝ → ℝ) (X : Matrix ι κ ℝ) (w y : ι → ℝ) (φ : ℝ)
    (β : κ → ℝ) (j : κ) : ℝ :=
  ∑ i, w i * (y i - m ((X *ᵥ β) i)) / (φ * V (m ((X *ᵥ β) i)) * g' (m ((X *ᵥ β) i))) * X i j

/-- **The link form of the score is `Xᵀ r`** with `rᵢ = wᵢ (yᵢ - μᵢ) / (φ V(μᵢ) g'(μᵢ))`. -/
theorem linkScore_eq_mulVec (V m g' : ℝ → ℝ) (X : Matrix ι κ ℝ) (w y : ι → ℝ) (φ : ℝ)
    (β : κ → ℝ) :
    linkScore V m g' X w y φ β = Xᵀ *ᵥ fun i => w i * (y i - m ((X *ᵥ β) i)) /
      (φ * V (m ((X *ᵥ β) i)) * g' (m ((X *ᵥ β) i))) := by
  funext j
  simp only [linkScore, mulVec, dotProduct, transpose_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [Fintype ι] in
/-- Moving one coefficient moves each linear predictor along its covariate. -/
theorem hasDerivAt_mulVec_update [DecidableEq κ] (X : Matrix ι κ ℝ) (β : κ → ℝ) (j : κ)
    (i : ι) (t : ℝ) : HasDerivAt (fun s => (X *ᵥ Function.update β j s) i) (X i j) t := by
  have e : (fun s => (X *ᵥ Function.update β j s) i) =
      fun s => (X *ᵥ β) i + X i j * (s - β j) := by
    funext s
    have hu : Function.update β j s = β + Pi.single j (s - β j) := by
      funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    rw [hu, mulVec_add, Pi.add_apply, mulVec_single]
    simp
  rw [e]
  simpa using ((hasDerivAt_id t).sub_const (β j)).const_mul (X i j) |>.const_add ((X *ᵥ β) i)

variable {Θ : Set ℝ} {b : ℝ → ℝ}

/-- **The score is the derivative of the log likelihood**: if every natural parameter
`θᵢ = h(ηᵢ)` lies in `Θ` and `h` has derivative `h'(ηᵢ)` at `ηᵢ`, then
`∂ℓ/∂β_j = ∑ᵢ wᵢ (yᵢ - b'(θᵢ)) h'(ηᵢ) x_ij / φ`. -/
theorem hasDerivAt_logLik [DecidableEq κ] (hb : IsCumulantFunction Θ b) {h h' : ℝ → ℝ}
    (X : Matrix ι κ ℝ) (w y : ι → ℝ) (φ : ℝ) {β : κ → ℝ}
    (hΘ : ∀ i, h ((X *ᵥ β) i) ∈ Θ) (hh : ∀ i, HasDerivAt h (h' ((X *ᵥ β) i)) ((X *ᵥ β) i))
    (j : κ) :
    HasDerivAt (fun t => logLik b h X w y φ (Function.update β j t))
      (score b h h' X w y φ β j) (β j) := by
  unfold logLik score
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hη := hasDerivAt_mulVec_update X β j i (β j)
  have hθ := (hh i).comp_of_eq (β j) hη (by simp)
  have hbθ := (hb.hasDerivAt (hΘ i)).comp_of_eq (β j) hθ (by simp)
  convert (((hθ.const_mul (y i)).sub hbθ).const_mul (w i)).div_const φ using 1
  · rfl
  · ring

/-- **The score in the link form.** For a mean function `m` with `m(ηᵢ)` in the mean space and
derivative `dμ/dη = 1 / g'(μ)` at `ηᵢ` (`g'` the derivative of the link), the log likelihood
with natural parameters `θ(m(ηᵢ))` has
`∂ℓ/∂β_j = ∑ᵢ wᵢ (yᵢ - μᵢ) / (φ V(μᵢ) g'(μᵢ)) x_ij`. -/
theorem hasDerivAt_logLik_link [DecidableEq κ] (hb : IsCumulantFunction Θ b) {m g' : ℝ → ℝ}
    (X : Matrix ι κ ℝ) (w y : ι → ℝ) (φ : ℝ) {β : κ → ℝ}
    (hm : ∀ i, m ((X *ᵥ β) i) ∈ meanSpace b Θ)
    (hmd : ∀ i, HasDerivAt m (g' (m ((X *ᵥ β) i)))⁻¹ ((X *ᵥ β) i))
    (hg' : ∀ i, g' (m ((X *ᵥ β) i)) ≠ 0) (j : κ) :
    HasDerivAt (fun t => logLik b (canonicalLink b Θ ∘ m) X w y φ (Function.update β j t))
      (linkScore (varianceFunction b Θ) m g' X w y φ β j) (β j) := by
  have hh : ∀ i, HasDerivAt (canonicalLink b Θ ∘ m)
      ((varianceFunction b Θ (m ((X *ᵥ β) i)))⁻¹ * (g' (m ((X *ᵥ β) i)))⁻¹) ((X *ᵥ β) i) :=
    fun i => (hb.hasDerivAt_canonicalLink (hm i)).comp _ (hmd i)
  convert hasDerivAt_logLik (h := canonicalLink b Θ ∘ m)
    (h' := fun η => (varianceFunction b Θ (m η))⁻¹ * (g' (m η))⁻¹) hb X w y φ
    (fun i => canonicalLink_mem (hm i)) hh j using 1
  unfold linkScore score
  refine Finset.sum_congr rfl fun i _ => ?_
  have hV := (hb.varianceFunction_pos (hm i)).ne'
  have := hg' i
  rw [Function.comp_apply, deriv_canonicalLink (hm i)]
  by_cases hφ : φ = 0
  · simp [hφ]
  · field_simp

/-- **The score under the canonical link**: with `θᵢ = ηᵢ`,
`∂ℓ/∂β_j = (Xᵀ (w (y - b'(η))))_j / φ`. -/
theorem hasDerivAt_logLik_canonical [DecidableEq κ] (hb : IsCumulantFunction Θ b)
    (X : Matrix ι κ ℝ) (w y : ι → ℝ) (φ : ℝ) {β : κ → ℝ} (hΘ : ∀ i, (X *ᵥ β) i ∈ Θ) (j : κ) :
    HasDerivAt (fun t => logLik b id X w y φ (Function.update β j t))
      ((Xᵀ *ᵥ fun i => w i * (y i - deriv b ((X *ᵥ β) i))) j / φ) (β j) := by
  convert hasDerivAt_logLik hb X w y φ (h' := fun _ => 1) hΘ (fun i => hasDerivAt_id _) j
    using 1
  simp only [score, id, mulVec, dotProduct, transpose_apply, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- With the canonical link `θ(μ)` and the mean function `b'`, the natural parameter map is the
identity on admissible coefficients, so the log likelihood is the canonical one. -/
theorem logLik_canonicalLink_deriv (hb : IsCumulantFunction Θ b) (X : Matrix ι κ ℝ)
    (w y : ι → ℝ) (φ : ℝ) {β : κ → ℝ} (hΘ : ∀ i, (X *ᵥ β) i ∈ Θ) :
    logLik b (canonicalLink b Θ ∘ deriv b) X w y φ β = logLik b id X w y φ β := by
  unfold logLik
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, hb.canonicalLink_deriv (hΘ i), id]

/-- **The link form of the score reduces under the canonical link**: with `m = b'` and
`g' = 1 / V` (the derivative of the canonical link), `φ V(μ) g'(μ) = φ` and the score is
`(Xᵀ (w (y - μ)))_j / φ`. -/
theorem linkScore_canonical (hb : IsCumulantFunction Θ b) (X : Matrix ι κ ℝ) (w y : ι → ℝ)
    (φ : ℝ) {β : κ → ℝ} (hΘ : ∀ i, (X *ᵥ β) i ∈ Θ) (j : κ) :
    linkScore (varianceFunction b Θ) (deriv b) (fun μ => (varianceFunction b Θ μ)⁻¹) X w y φ β j
      = (Xᵀ *ᵥ fun i => w i * (y i - deriv b ((X *ᵥ β) i))) j / φ := by
  rw [linkScore_eq_mulVec]
  simp only [mulVec, dotProduct, transpose_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hV := (hb.varianceFunction_pos (deriv_mem_meanSpace (b := b) (hΘ i))).ne'
  simp only [mulVec, dotProduct] at hV
  by_cases hφ : φ = 0
  · simp [hφ]
  · field_simp

/-- **An interior maximizer solves the score equations**: a local maximizer of the log likelihood
whose natural parameters lie in `Θ` has `U(β) = 0`. -/
theorem score_eq_zero_of_isLocalMax (hb : IsCumulantFunction Θ b)
    {h h' : ℝ → ℝ} (X : Matrix ι κ ℝ) (w y : ι → ℝ) (φ : ℝ) {β : κ → ℝ}
    (hΘ : ∀ i, h ((X *ᵥ β) i) ∈ Θ) (hh : ∀ i, HasDerivAt h (h' ((X *ᵥ β) i)) ((X *ᵥ β) i))
    (hmax : IsLocalMax (logLik b h X w y φ) β) (j : κ) : score b h h' X w y φ β j = 0 := by
  classical
  have hc : ContinuousAt (fun t => Function.update β j t) (β j) :=
    (continuous_const.update j continuous_id).continuousAt
  have hmax' : IsLocalMax (logLik b h X w y φ) (Function.update β j (β j)) := by
    rwa [Function.update_eq_self]
  exact (hmax'.comp_continuous hc).hasDerivAt_eq_zero (hasDerivAt_logLik hb X w y φ hΘ hh j)

/-! ### Observed and expected information -/

/-- The **working weights** `Wᵢ = wᵢ b''(θᵢ) h'(ηᵢ)² / φ`. -/
noncomputable def workWeight (b h h' : ℝ → ℝ) (X : Matrix ι κ ℝ) (w : ι → ℝ) (φ : ℝ)
    (β : κ → ℝ) (i : ι) : ℝ :=
  w i * deriv (deriv b) (h ((X *ᵥ β) i)) * h' ((X *ᵥ β) i) ^ 2 / φ

/-- The **expected information** `Xᵀ W X`. -/
noncomputable def expInfo [DecidableEq ι] (b h h' : ℝ → ℝ) (X : Matrix ι κ ℝ) (w : ι → ℝ)
    (φ : ℝ) (β : κ → ℝ) : Matrix κ κ ℝ :=
  Xᵀ * diagonal (workWeight b h h' X w φ β) * X

/-- The **observed information** `-∂²ℓ/∂β_j∂β_k`:
`∑ᵢ x_ij x_ik wᵢ (b''(θᵢ) h'(ηᵢ)² - (yᵢ - b'(θᵢ)) h''(ηᵢ)) / φ`, with `h''` the second derivative
of the natural parameter map. -/
noncomputable def obsInfo (b h h' h'' : ℝ → ℝ) (X : Matrix ι κ ℝ) (w y : ι → ℝ) (φ : ℝ)
    (β : κ → ℝ) : Matrix κ κ ℝ :=
  fun j k => ∑ i, X i j * X i k * (w i * (deriv (deriv b) (h ((X *ᵥ β) i)) *
    h' ((X *ᵥ β) i) ^ 2 - (y i - deriv b (h ((X *ᵥ β) i))) * h'' ((X *ᵥ β) i)) / φ)

theorem expInfo_apply [DecidableEq ι] (b h h' : ℝ → ℝ) (X : Matrix ι κ ℝ) (w : ι → ℝ)
    (φ : ℝ) (β : κ → ℝ) (j k : κ) :
    expInfo b h h' X w φ β j k = ∑ i, X i j * X i k * workWeight b h h' X w φ β i := by
  rw [expInfo, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, transpose_apply]
  ring

/-- **The observed information is the negative Hessian**: the derivative of the score
component `j` along coefficient `k` is minus the observed information. -/
theorem hasDerivAt_score [DecidableEq κ] (hb : IsCumulantFunction Θ b) {h h' h'' : ℝ → ℝ}
    (X : Matrix ι κ ℝ) (w y : ι → ℝ) (φ : ℝ) {β : κ → ℝ}
    (hΘ : ∀ i, h ((X *ᵥ β) i) ∈ Θ) (hh : ∀ i, HasDerivAt h (h' ((X *ᵥ β) i)) ((X *ᵥ β) i))
    (hh' : ∀ i, HasDerivAt h' (h'' ((X *ᵥ β) i)) ((X *ᵥ β) i)) (j k : κ) :
    HasDerivAt (fun t => score b h h' X w y φ (Function.update β k t) j)
      (-obsInfo b h h' h'' X w y φ β j k) (β k) := by
  unfold score obsInfo
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hη := hasDerivAt_mulVec_update X β k i (β k)
  have hθ := (hh i).comp_of_eq (β k) hη (by simp)
  have hθ' := (hh' i).comp_of_eq (β k) hη (by simp)
  have hμ := (hb.hasDerivAt_deriv (hΘ i)).comp_of_eq (β k) hθ (by simp)
  have := (((((hμ.const_sub (y i)).const_mul (w i)).mul hθ').mul_const (X i j)).div_const φ)
  convert this using 1
  · rfl
  · simp only [Function.comp_apply, Function.update_eq_self]
    ring

/-- **The observed information as expected information plus a residual term**:
`obsInfo = Xᵀ W X - ∑ᵢ x_ij x_ik wᵢ (yᵢ - μᵢ) h''(ηᵢ) / φ`. -/
theorem obsInfo_eq [DecidableEq ι] (b h h' h'' : ℝ → ℝ) (X : Matrix ι κ ℝ) (w y : ι → ℝ)
    (φ : ℝ) (β : κ → ℝ) (j k : κ) :
    obsInfo b h h' h'' X w y φ β j k = expInfo b h h' X w φ β j k -
      ∑ i, X i j * X i k * (w i * (y i - deriv b (h ((X *ᵥ β) i))) * h'' ((X *ᵥ β) i) / φ) := by
  rw [expInfo_apply, obsInfo, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold workWeight; ring

/-- **Under the canonical link the observed information is the expected information**, for
every response vector. -/
theorem obsInfo_canonical [DecidableEq ι] (b : ℝ → ℝ) (X : Matrix ι κ ℝ) (w y : ι → ℝ)
    (φ : ℝ) (β : κ → ℝ) :
    obsInfo b id (fun _ => 1) (fun _ => 0) X w y φ β = expInfo b id (fun _ => 1) X w φ β := by
  funext j k
  rw [obsInfo_eq]
  simp

/-- **The expectation of the observed information is the expected information**: if the
response `Y` has means `E Yᵢ = b'(θᵢ)`, the observed information has expectation `Xᵀ W X`. -/
theorem integral_obsInfo [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (b h h' h'' : ℝ → ℝ) (X : Matrix ι κ ℝ) (w : ι → ℝ) (φ : ℝ)
    (β : κ → ℝ) {Y : Ω → ι → ℝ} (hY : ∀ i, Integrable (fun ω => Y ω i) P)
    (hmean : ∀ i, ∫ ω, Y ω i ∂P = deriv b (h ((X *ᵥ β) i))) (j k : κ) :
    ∫ ω, obsInfo b h h' h'' X w (Y ω) φ β j k ∂P = expInfo b h h' X w φ β j k := by
  simp_rw [obsInfo_eq]
  have hint : ∀ i ∈ Finset.univ, Integrable (fun ω => X i j * X i k *
      (w i * (Y ω i - deriv b (h ((X *ᵥ β) i))) * h'' ((X *ᵥ β) i) / φ)) P := fun i _ =>
    ((((hY i).sub (integrable_const _)).const_mul (w i)).mul_const _ |>.div_const φ).const_mul _
  rw [integral_sub (integrable_const _) (integrable_finsetSum _ hint), integral_const,
    integral_finsetSum _ hint]
  simp only [probReal_univ, one_smul, sub_eq_self]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, integral_div, integral_mul_const, integral_const_mul,
    integral_sub (hY i) (integrable_const _), integral_const, hmean]
  simp

/-- **The expected information is the expectation of the observed information under the
model**: if the responses are independent, response `i` following the exponential dispersion
member `law (ν i) (ψ i) θᵢ` with natural parameter `θᵢ = h(ηᵢ)` and cumulant function `b`, then
the observed information has expectation `Xᵀ W X`. -/
theorem integral_obsInfo_law [DecidableEq ι] (b h h' h'' : ℝ → ℝ) (X : Matrix ι κ ℝ)
    (w : ι → ℝ) (φ : ℝ) (β : κ → ℝ) {ν : ι → Measure ℝ} {ψ : ι → ℝ}
    [∀ i, IsProbabilityMeasure (law (ν i) (ψ i) (h ((X *ᵥ β) i)))] (hψ : ∀ i, ψ i ≠ 0)
    (hθ : ∀ i, h ((X *ᵥ β) i) ∈ natParamSet (ν i) (ψ i)) (hcum : ∀ i, cumulant (ν i) (ψ i) = b)
    (j k : κ) :
    ∫ y, obsInfo b h h' h'' X w y φ β j k ∂Measure.pi
        (fun i => law (ν i) (ψ i) (h ((X *ᵥ β) i))) =
      expInfo b h h' X w φ β j k := by
  refine integral_obsInfo _ _ _ _ _ _ _ _ (fun i => ?_) (fun i => ?_) j k
  · exact integrable_eval ((memLp_id_law (hθ i) 1).integrable le_rfl)
  · have e := integral_comp_eval (μ := fun i => law (ν i) (ψ i) (h ((X *ᵥ β) i))) (i := i)
      (f := fun x : ℝ => x) aestronglyMeasurable_id
    rw [e, integral_law_id (hψ i) (hθ i), hcum i]

/-- **Positive definiteness of the expected information**: for a design with injective
`β ↦ X β` (full column rank) and positive working weights, `Xᵀ W X` is positive definite. -/
theorem expInfo_posDef [DecidableEq ι] (b h h' : ℝ → ℝ) {X : Matrix ι κ ℝ} (w : ι → ℝ)
    (φ : ℝ) (β : κ → ℝ) (hX : Function.Injective X.mulVec)
    (hW : ∀ i, 0 < workWeight b h h' X w φ β i) : (expInfo b h h' X w φ β).PosDef := by
  have := (PosDef.diagonal hW).conjTranspose_mul_mul_same hX
  rwa [conjTranspose_eq_transpose_of_trivial] at this

omit [Fintype ι] in
/-- The working weights are positive for positive prior weights, positive dispersion, natural
parameters in `Θ` and a natural parameter map with nonzero derivative. -/
theorem workWeight_pos (hb : IsCumulantFunction Θ b) {h h' : ℝ → ℝ} (X : Matrix ι κ ℝ)
    {w : ι → ℝ} {φ : ℝ} {β : κ → ℝ} (hw : ∀ i, 0 < w i) (hφ : 0 < φ)
    (hΘ : ∀ i, h ((X *ᵥ β) i) ∈ Θ) (hh' : ∀ i, h' ((X *ᵥ β) i) ≠ 0) (i : ι) :
    0 < workWeight b h h' X w φ β i := by
  unfold workWeight
  have h1 := hb.deriv_deriv_pos _ (hΘ i)
  have h2 : 0 < h' ((X *ᵥ β) i) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (hh' i)).symm
  exact div_pos (mul_pos (mul_pos (hw i) h1) h2) hφ

/-! ### Iteratively reweighted least squares -/

/-- The **working response** `zᵢ = ηᵢ + (yᵢ - μᵢ) / (b''(θᵢ) h'(ηᵢ))`, with `μᵢ = b'(θᵢ)`. -/
noncomputable def workResponse (b h h' : ℝ → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ)
    (i : ι) : ℝ :=
  (X *ᵥ β) i + (y i - deriv b (h ((X *ᵥ β) i))) /
    (deriv (deriv b) (h ((X *ᵥ β) i)) * h' ((X *ᵥ β) i))

/-- The **iteratively reweighted least squares step**: the weighted least squares coefficient
`(Xᵀ W X)⁻¹ Xᵀ W z` of the working response on the design, with the working weights. -/
noncomputable def irlsStep [DecidableEq ι] [DecidableEq κ] (b h h' : ℝ → ℝ) (X : Matrix ι κ ℝ)
    (w y : ι → ℝ) (φ : ℝ) (β : κ → ℝ) : κ → ℝ :=
  (expInfo b h h' X w φ β)⁻¹ *ᵥ ((Xᵀ * diagonal (workWeight b h h' X w φ β)) *ᵥ
    workResponse b h h' X y β)

/-- **The score in working form**: `U(β) = Xᵀ W (z - X β)`. -/
theorem score_eq_working [DecidableEq ι] (hb : IsCumulantFunction Θ b) {h h' : ℝ → ℝ}
    (X : Matrix ι κ ℝ) (w y : ι → ℝ) (φ : ℝ) {β : κ → ℝ}
    (hΘ : ∀ i, h ((X *ᵥ β) i) ∈ Θ) (hh' : ∀ i, h' ((X *ᵥ β) i) ≠ 0) :
    score b h h' X w y φ β = (Xᵀ * diagonal (workWeight b h h' X w φ β)) *ᵥ
      (workResponse b h h' X y β - X *ᵥ β) := by
  funext j
  simp only [score, mulVec, dotProduct, mul_diagonal, transpose_apply, Pi.sub_apply,
    workResponse, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := (hb.deriv_deriv_pos _ (hΘ i)).ne'
  have h2 := hh' i
  simp only [mulVec, dotProduct] at h1 h2
  unfold workWeight
  simp only [mulVec, dotProduct]
  by_cases hφ : φ = 0
  · simp [hφ]
  · field_simp

/-- **The iteratively reweighted least squares step is the Fisher scoring step**
`β + (Xᵀ W X)⁻¹ U(β)`, when `Xᵀ W X` is invertible. -/
theorem irlsStep_eq_fisherScoring [DecidableEq ι] [DecidableEq κ] (hb : IsCumulantFunction Θ b)
    {h h' : ℝ → ℝ} (X : Matrix ι κ ℝ) (w y : ι → ℝ) (φ : ℝ) {β : κ → ℝ}
    (hΘ : ∀ i, h ((X *ᵥ β) i) ∈ Θ) (hh' : ∀ i, h' ((X *ᵥ β) i) ≠ 0)
    (hI : IsUnit (expInfo b h h' X w φ β)) :
    irlsStep b h h' X w y φ β =
      β + (expInfo b h h' X w φ β)⁻¹ *ᵥ score b h h' X w y φ β := by
  have hd := (isUnit_iff_isUnit_det _).1 hI
  have hE : Xᵀ * diagonal (workWeight b h h' X w φ β) * X = expInfo b h h' X w φ β := rfl
  have e : (Xᵀ * diagonal (workWeight b h h' X w φ β)) *ᵥ workResponse b h h' X y β =
      (Xᵀ * diagonal (workWeight b h h' X w φ β)) *ᵥ (workResponse b h h' X y β - X *ᵥ β) +
        expInfo b h h' X w φ β *ᵥ β := by
    rw [← hE, ← mulVec_mulVec β (Xᵀ * diagonal (workWeight b h h' X w φ β)) X, ← mulVec_add,
      sub_add_cancel]
  rw [irlsStep, score_eq_working hb X w y φ hΘ hh', e, mulVec_add, mulVec_mulVec β,
    nonsing_inv_mul _ hd, one_mulVec, add_comm]

/-- **A fixed point of the iteratively reweighted least squares step solves the score
equations**, and conversely, when `Xᵀ W X` is invertible. -/
theorem irlsStep_eq_self_iff [DecidableEq ι] [DecidableEq κ] (hb : IsCumulantFunction Θ b)
    {h h' : ℝ → ℝ} (X : Matrix ι κ ℝ) (w y : ι → ℝ) (φ : ℝ) {β : κ → ℝ}
    (hΘ : ∀ i, h ((X *ᵥ β) i) ∈ Θ) (hh' : ∀ i, h' ((X *ᵥ β) i) ≠ 0)
    (hI : IsUnit (expInfo b h h' X w φ β)) :
    irlsStep b h h' X w y φ β = β ↔ score b h h' X w y φ β = 0 := by
  have hd := (isUnit_iff_isUnit_det _).1 hI
  rw [irlsStep_eq_fisherScoring hb X w y φ hΘ hh' hI, add_eq_left]
  constructor
  · intro h0
    have := congrArg (expInfo b h h' X w φ β *ᵥ ·) h0
    simpa [mulVec_mulVec, mul_nonsing_inv _ hd] using this
  · intro h0
    rw [h0, mulVec_zero]

/-- **The fixed point theorem under a full rank design**: with injective `β ↦ X β`, positive
prior weights and dispersion, natural parameters in `Θ` and a natural parameter map with
nonzero derivative, a fixed point of the iteratively reweighted least squares step solves the
score equations. -/
theorem score_eq_zero_of_irlsStep_eq [DecidableEq ι] [DecidableEq κ]
    (hb : IsCumulantFunction Θ b) {h h' : ℝ → ℝ} {X : Matrix ι κ ℝ} {w : ι → ℝ} (y : ι → ℝ)
    {φ : ℝ} {β : κ → ℝ} (hX : Function.Injective X.mulVec) (hw : ∀ i, 0 < w i) (hφ : 0 < φ)
    (hΘ : ∀ i, h ((X *ᵥ β) i) ∈ Θ) (hh' : ∀ i, h' ((X *ᵥ β) i) ≠ 0)
    (hfix : irlsStep b h h' X w y φ β = β) : score b h h' X w y φ β = 0 :=
  (irlsStep_eq_self_iff hb X w y φ hΘ hh'
    (expInfo_posDef b h h' w φ β hX (workWeight_pos hb X hw hφ hΘ hh')).isUnit).1 hfix

/-! ### The likelihood of the population adjustment layer -/

/-- **The library's likelihood is the canonical log likelihood**: for the exponential dispersion
density and records `(cᵢ, yᵢ)` with covariate rows `z(cᵢ)`, the logarithm of
`PopulationAdjustment.glmLikelihood` is `GLM.logLik` with the canonical link and unit prior
weights. -/
theorem log_glmLikelihood_density {C : Type*} [MeasurableSpace C] (ν : Measure ℝ) (φ : ℝ)
    (z : C → κ → ℝ) {n : ℕ} (x : Fin n → C × ℝ) (ξ : κ → ℝ) :
    log (PopulationAdjustment.glmLikelihood (density ν φ) z x ξ) =
      logLik (cumulant ν φ) id (Matrix.of fun i => z (x i).1) (fun _ => 1) (fun i => (x i).2)
        φ ξ := by
  rw [PopulationAdjustment.glmLikelihood, log_prod (fun i _ => (density_pos _ _).ne')]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [density, log_exp, one_mul]
  rfl

end GLM

end CausalInference
