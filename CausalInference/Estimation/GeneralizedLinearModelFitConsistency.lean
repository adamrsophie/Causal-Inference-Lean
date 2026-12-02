/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelFit
public import CausalInference.Estimation.MEstimator
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Consistency of the canonical generalized linear model fit under misspecification

Let the records `(X, Y)` have a law `ν` on `ℝ^κ × ℝ` and let `b` be a cumulant function on `Θ`.
No model for the law of `Y` given `X` is assumed. The regularity conditions
(`GLM.FitRegular ν b Θ K L`) are:

* `K` is a compact set of coefficients and `L ⊆ Θ` a compact set of natural parameters with
  `X ⬝ β ∈ L` for every `β ∈ K`, almost surely (the linear predictor stays in a compact part of
  the natural parameter set over `K`);
* the covariates are bounded and of full rank (`X ⬝ v = 0` almost surely only for `v = 0`);
* the response is integrable.

When `Θ = ℝ` (Poisson, Bernoulli, normal) the condition on `L` follows from bounded covariates
(`FitRegular.of_univ`); for the gamma family (`Θ = (-∞, 0)`) it is a genuine restriction on `K`
and on the support of the covariates.

**The pseudo true value.** At a root `β*` in `K` of the population score equation
`E[X (Y - b'(X ⬝ β*))] = 0`, the population criterion satisfies
`M(β*) - M(β) = E[D_b(X ⬝ β, X ⬝ β*)]` with the Bregman divergence `D_b`
(`popCrit_sub_popCrit`), so `β*` is the unique maximizer of `M` over `K`
(`popCrit_lt_of_popScore_eq_zero`). For convex `K` the population criterion is strictly concave
(`strictConcaveOn_popCrit`), it has a unique maximizer over `K` (`existsUnique_isMaxOn_popCrit`),
and a maximizer interior to `K` is a root of the score equation (`popScore_eq_zero_of_isMaxOn`).
If the conditional mean is correctly specified, `E[Y | X] = b'(X ⬝ β₀)`, then `β₀` is a root
(`popScore_eq_zero_of_condExp`).

**Consistency.** For an i.i.d. sample with law `ν` the fit converges in probability to the
pseudo true value (`tendstoInMeasure_canonicalFit`, `tendstoInMeasure_canonicalFit_of_isMaxOn`).

## Main definitions

* `GLM.FitRegular`.

## Main results

* `popCrit_sub_popCrit`, `popCrit_lt_of_popScore_eq_zero`, `strictConcaveOn_popCrit`,
  `existsUnique_isMaxOn_popCrit`, `popScore_eq_zero_of_isMaxOn`, `popScore_eq_zero_of_condExp`.
* `tendstoInMeasure_canonicalFit`, `tendstoInMeasure_canonicalFit_of_isMaxOn`.
* `FitRegular.of_univ`.

## References

* L. Fahrmeir and H. Kaufmann (1985), *Consistency and asymptotic normality of the maximum
  likelihood estimator in generalized linear models*, Annals of Statistics 13.
* H. White (1982), *Maximum likelihood estimation of misspecified models*, Econometrica 50.
* A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix ExpDispersion

variable {κ : Type*} [Fintype κ] {Θ L : Set ℝ} {b : ℝ → ℝ} {K : Set (κ → ℝ)}
  {ν : Measure ((κ → ℝ) × ℝ)}

/-- **Regularity of a law of records for the canonical fit over `K`**: `b` is a cumulant function
on `Θ`, `K` is compact, `L ⊆ Θ` is compact and contains the linear predictor `x ⬝ β` of almost
every covariate for every `β ∈ K`, the covariates are bounded and of full rank, and the response
is integrable. No model for the law of the response given the covariates is assumed. -/
structure FitRegular (ν : Measure ((κ → ℝ) × ℝ)) (b : ℝ → ℝ) (Θ : Set ℝ) (K : Set (κ → ℝ))
    (L : Set ℝ) : Prop where
  cumulant : IsCumulantFunction Θ b
  isCompact : IsCompact K
  isCompact_pred : IsCompact L
  pred_subset : L ⊆ Θ
  pred_mem : ∀ᵐ q ∂ν, ∀ β ∈ K, q.1 ⬝ᵥ β ∈ L
  bound : ∃ B, ∀ᵐ q ∂ν, ∀ j, |q.1 j| ≤ B
  integrable_resp : Integrable (fun q : (κ → ℝ) × ℝ => q.2) ν
  fullRank : ∀ v : κ → ℝ, (∀ᵐ q ∂ν, q.1 ⬝ᵥ v = 0) → v = 0

omit [Fintype κ] in
/-- Moving one coefficient moves the linear predictor along the covariate. -/
theorem hasDerivAt_dotProduct_update [Fintype κ] [DecidableEq κ] (x β : κ → ℝ) (j : κ)
    (t : ℝ) : HasDerivAt (fun s => x ⬝ᵥ Function.update β j s) (x j) t :=
  hasDerivAt_mulVec_update (Matrix.of fun (_ : Unit) => x) β j () t

namespace FitRegular

variable (h : FitRegular ν b Θ K L)
include h

/-- Almost every covariate is admissible for `K`. -/
theorem ae_admissible : ∀ᵐ q ∂ν, q.1 ∈ admissibleCovariates K Θ :=
  h.pred_mem.mono fun _ hq β hβ => h.pred_subset (hq β hβ)

/-- **Bounds on the compact set of natural parameters**: one constant bounds `|θ|`, `|b(θ)|`,
`|b'(θ)|` and `|b''(θ)|` on `L`. -/
theorem exists_bound : ∃ M, 0 ≤ M ∧ ∀ θ ∈ L, |θ| ≤ M ∧ |b θ| ≤ M ∧ |deriv b θ| ≤ M ∧
    |deriv (deriv b) θ| ≤ M := by
  obtain ⟨M₀, h₀⟩ := h.isCompact_pred.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨M₁, h₁⟩ := h.isCompact_pred.exists_bound_of_continuousOn
    (h.cumulant.continuousOn.mono h.pred_subset)
  obtain ⟨M₂, h₂⟩ := h.isCompact_pred.exists_bound_of_continuousOn
    (h.cumulant.continuousOn_deriv.mono h.pred_subset)
  obtain ⟨M₃, h₃⟩ := h.isCompact_pred.exists_bound_of_continuousOn
    (h.cumulant.continuousOn_deriv_deriv.mono h.pred_subset)
  refine ⟨max (max M₀ M₁) (max (max M₂ M₃) 0), by positivity, fun θ hθ => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (h₀ θ hθ).trans (by simp)
  · exact (h₁ θ hθ).trans (by simp)
  · exact (h₂ θ hθ).trans (by simp)
  · exact (h₃ θ hθ).trans (by simp)

/-- A function continuous on the records with admissible covariates is almost everywhere
strongly measurable. -/
theorem aestronglyMeasurable {f : (κ → ℝ) × ℝ → ℝ}
    (hf : ContinuousOn f (Prod.fst ⁻¹' admissibleCovariates K Θ)) : AEStronglyMeasurable f ν :=
  (measurable_indicator_fst (isOpen_admissibleCovariates h.isCompact h.cumulant.isOpen)
    hf).aestronglyMeasurable.congr
    (h.ae_admissible.mono fun _ hq =>
      indicator_of_mem (s := Prod.fst ⁻¹' admissibleCovariates K Θ) hq f)

/-- A function continuous on the records with admissible covariates and dominated by an
integrable function is integrable. -/
theorem integrable {f g : (κ → ℝ) × ℝ → ℝ}
    (hf : ContinuousOn f (Prod.fst ⁻¹' admissibleCovariates K Θ)) (hg : Integrable g ν)
    (hle : ∀ᵐ q ∂ν, |f q| ≤ g q) : Integrable f ν :=
  hg.mono' (h.aestronglyMeasurable hf) (hle.mono fun _ hq => by rwa [Real.norm_eq_abs])

/-- The integrand of the population criterion is continuous on the records with admissible
covariates. -/
theorem continuousOn_critIntegrand {β : κ → ℝ} (hβ : β ∈ K) :
    ContinuousOn (fun q : (κ → ℝ) × ℝ => q.2 * (q.1 ⬝ᵥ β) - b (q.1 ⬝ᵥ β))
      (Prod.fst ⁻¹' admissibleCovariates K Θ) :=
  ((continuous_snd.mul (continuous_fst.dotProduct continuous_const)).continuousOn).sub
    (continuousOn_comp_dotProduct h.cumulant.continuousOn hβ)

/-- The integrand of the population score is continuous on the records with admissible
covariates. -/
theorem continuousOn_scoreIntegrand {β : κ → ℝ} (hβ : β ∈ K) (j : κ) :
    ContinuousOn (fun q : (κ → ℝ) × ℝ => q.1 j * (q.2 - deriv b (q.1 ⬝ᵥ β)))
      (Prod.fst ⁻¹' admissibleCovariates K Θ) :=
  ((continuous_apply j).comp continuous_fst).continuousOn.mul
    (continuous_snd.continuousOn.sub (continuousOn_comp_dotProduct
      h.cumulant.continuousOn_deriv hβ))

variable [IsFiniteMeasure ν]

/-- **The integrand of the population criterion is integrable** at every `β ∈ K`. -/
theorem integrable_critIntegrand {β : κ → ℝ} (hβ : β ∈ K) :
    Integrable (fun q : (κ → ℝ) × ℝ => q.2 * (q.1 ⬝ᵥ β) - b (q.1 ⬝ᵥ β)) ν := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  refine h.integrable (h.continuousOn_critIntegrand hβ)
    ((h.integrable_resp.abs.const_mul M).add (integrable_const M)) ?_
  filter_upwards [h.pred_mem] with q hq
  obtain ⟨h1, h2, -, -⟩ := hM _ (hq β hβ)
  calc |q.2 * (q.1 ⬝ᵥ β) - b (q.1 ⬝ᵥ β)| ≤ |q.2| * |q.1 ⬝ᵥ β| + |b (q.1 ⬝ᵥ β)| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ M * |q.2| + M := by nlinarith [abs_nonneg q.2]

/-- **The integrand of the population score is integrable** at every `β ∈ K`. -/
theorem integrable_scoreIntegrand {β : κ → ℝ} (hβ : β ∈ K) (j : κ) :
    Integrable (fun q : (κ → ℝ) × ℝ => q.1 j * (q.2 - deriv b (q.1 ⬝ᵥ β))) ν := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  obtain ⟨B, hB⟩ := h.bound
  refine h.integrable (h.continuousOn_scoreIntegrand hβ j)
    ((h.integrable_resp.abs.const_mul (max B 0)).add (integrable_const (max B 0 * M))) ?_
  filter_upwards [h.pred_mem, hB] with q hq hqB
  obtain ⟨-, -, h3, -⟩ := hM _ (hq β hβ)
  have hx : |q.1 j| ≤ max B 0 := (hqB j).trans (le_max_left _ _)
  calc |q.1 j * (q.2 - deriv b (q.1 ⬝ᵥ β))| ≤ max B 0 * (|q.2| + M) := by
        rw [abs_mul]
        exact mul_le_mul hx ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)
          (le_max_right _ _)
    _ = max B 0 * |q.2| + max B 0 * M := by ring

/-- **The population criterion at a root of the score equation exceeds its value elsewhere by
the expected Bregman divergence**: if `β' ∈ K` solves `E[X (Y - b'(X ⬝ β'))] = 0`, then for every
`β ∈ K`, `M(β') - M(β) = E[D_b(X ⬝ β, X ⬝ β')]`. -/
theorem popCrit_sub_popCrit {β' : κ → ℝ} (hβ' : β' ∈ K) (hscore : popScore ν b β' = 0)
    {β : κ → ℝ} (hβ : β ∈ K) :
    popCrit ν b β' - popCrit ν b β = ∫ q, bregman b (q.1 ⬝ᵥ β) (q.1 ⬝ᵥ β') ∂ν := by
  have hS : ∀ j, ∫ q, q.1 j * (q.2 - deriv b (q.1 ⬝ᵥ β')) ∂ν = 0 := fun j =>
    congrFun hscore j
  have hpt : ∀ q : (κ → ℝ) × ℝ, q.2 * (q.1 ⬝ᵥ β') - b (q.1 ⬝ᵥ β') -
      (q.2 * (q.1 ⬝ᵥ β) - b (q.1 ⬝ᵥ β)) = bregman b (q.1 ⬝ᵥ β) (q.1 ⬝ᵥ β') +
        ∑ j, (β' j - β j) * (q.1 j * (q.2 - deriv b (q.1 ⬝ᵥ β'))) := by
    intro q
    have e : ∑ j, (β' j - β j) * (q.1 j * (q.2 - deriv b (q.1 ⬝ᵥ β'))) =
        (q.2 - deriv b (q.1 ⬝ᵥ β')) * (q.1 ⬝ᵥ β' - q.1 ⬝ᵥ β) := by
      simp only [dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, bregman]
    ring
  have hsum : Integrable (fun q : (κ → ℝ) × ℝ =>
      ∑ j, (β' j - β j) * (q.1 j * (q.2 - deriv b (q.1 ⬝ᵥ β')))) ν :=
    integrable_finsetSum _ fun j _ => (h.integrable_scoreIntegrand hβ' j).const_mul _
  have hbreg : Integrable (fun q : (κ → ℝ) × ℝ => bregman b (q.1 ⬝ᵥ β) (q.1 ⬝ᵥ β')) ν := by
    refine ((((h.integrable_critIntegrand hβ').sub (h.integrable_critIntegrand hβ)).sub
      hsum)).congr (ae_of_all _ fun q => ?_)
    simp only [Pi.sub_apply]
    rw [hpt q]
    ring
  rw [popCrit, popCrit, ← integral_sub (h.integrable_critIntegrand hβ')
    (h.integrable_critIntegrand hβ)]
  simp_rw [hpt]
  rw [integral_add hbreg hsum, integral_finsetSum _ fun j _ =>
    (h.integrable_scoreIntegrand hβ' j).const_mul _]
  simp [integral_const_mul, hS]

omit [IsFiniteMeasure ν] in
/-- The set of records on which the linear predictors of two distinct coefficients differ has
positive measure, by full rank. -/
theorem measure_dotProduct_ne_pos {v : κ → ℝ} (hv : v ≠ 0) :
    0 < ν {q | q.1 ⬝ᵥ v ≠ 0} := by
  refine pos_iff_ne_zero.2 fun h0 => hv (h.fullRank v ?_)
  rw [ae_iff]
  simpa using h0

omit [IsFiniteMeasure ν] in
/-- An almost everywhere nonnegative integrable function of the linear predictors that is
positive wherever they differ has positive integral. -/
theorem integral_pos_of_ne {f : (κ → ℝ) × ℝ → ℝ} (hfi : Integrable f ν) {v : κ → ℝ}
    (hv : v ≠ 0) (hpos : ∀ᵐ q ∂ν, 0 ≤ f q ∧ (q.1 ⬝ᵥ v ≠ 0 → 0 < f q)) : 0 < ∫ q, f q ∂ν := by
  rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ hq => hq.1) hfi]
  refine (h.measure_dotProduct_ne_pos hv).trans_le (measure_mono_ae ?_)
  filter_upwards [hpos] with q hq hqs
  exact (hq.2 hqs).ne'

/-- **A root of the population score equation in `K` is the unique maximizer of the population
criterion over `K`**: `M(β) < M(β')` for every `β ∈ K` other than `β'`. -/
theorem popCrit_lt_of_popScore_eq_zero {β' : κ → ℝ} (hβ' : β' ∈ K)
    (hscore : popScore ν b β' = 0) {β : κ → ℝ} (hβ : β ∈ K) (hne : β ≠ β') :
    popCrit ν b β < popCrit ν b β' := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  have hbi : Integrable (fun q : (κ → ℝ) × ℝ => bregman b (q.1 ⬝ᵥ β) (q.1 ⬝ᵥ β')) ν := by
    refine h.integrable ?_ (integrable_const (2 * M + 2 * M * M)) ?_
    · exact ((continuousOn_comp_dotProduct h.cumulant.continuousOn hβ).sub
        (continuousOn_comp_dotProduct h.cumulant.continuousOn hβ')).sub
        ((continuousOn_comp_dotProduct h.cumulant.continuousOn_deriv hβ').mul
          ((continuous_fst.dotProduct continuous_const).continuousOn.sub
            (continuous_fst.dotProduct continuous_const).continuousOn))
    · filter_upwards [h.pred_mem] with q hq
      obtain ⟨a1, a2, -, -⟩ := hM _ (hq β hβ)
      obtain ⟨c1, c2, c3, -⟩ := hM _ (hq β' hβ')
      have e3 : |deriv b (q.1 ⬝ᵥ β') * (q.1 ⬝ᵥ β - q.1 ⬝ᵥ β')| ≤ M * (M + M) := by
        rw [abs_mul]
        exact mul_le_mul c3 ((abs_sub _ _).trans (add_le_add a1 c1)) (abs_nonneg _) hM0
      unfold bregman
      calc _ ≤ |b (q.1 ⬝ᵥ β) - b (q.1 ⬝ᵥ β')| +
            |deriv b (q.1 ⬝ᵥ β') * (q.1 ⬝ᵥ β - q.1 ⬝ᵥ β')| := abs_sub _ _
        _ ≤ (M + M) + M * (M + M) := add_le_add ((abs_sub _ _).trans (add_le_add a2 c2)) e3
        _ = 2 * M + 2 * M * M := by ring
  have hpos : 0 < ∫ q, bregman b (q.1 ⬝ᵥ β) (q.1 ⬝ᵥ β') ∂ν := by
    refine h.integral_pos_of_ne hbi (sub_ne_zero.2 hne) ?_
    filter_upwards [h.ae_admissible] with q hq
    refine ⟨bregman_nonneg h.cumulant (hq β hβ) (hq β' hβ'), fun hd => ?_⟩
    refine bregman_pos h.cumulant (hq β hβ) (hq β' hβ') fun he => hd ?_
    rw [dotProduct_sub, he, sub_self]
  linarith [h.popCrit_sub_popCrit hβ' hscore hβ]

/-- **The population criterion is strictly concave** on a convex `K`. -/
theorem strictConcaveOn_popCrit (hKc : Convex ℝ K) : StrictConcaveOn ℝ K (popCrit ν b) := by
  refine ⟨hKc, fun β₁ h₁ β₂ h₂ hne a c ha hc hac => ?_⟩
  have h₃ : a • β₁ + c • β₂ ∈ K := hKc h₁ h₂ ha.le hc.le hac
  set gap : (κ → ℝ) × ℝ → ℝ := fun q => a * b (q.1 ⬝ᵥ β₁) + c * b (q.1 ⬝ᵥ β₂) -
    b (a * (q.1 ⬝ᵥ β₁) + c * (q.1 ⬝ᵥ β₂))
  have hpt : ∀ q : (κ → ℝ) × ℝ, q.2 * (q.1 ⬝ᵥ (a • β₁ + c • β₂)) -
      b (q.1 ⬝ᵥ (a • β₁ + c • β₂)) - (a * (q.2 * (q.1 ⬝ᵥ β₁) - b (q.1 ⬝ᵥ β₁)) +
        c * (q.2 * (q.1 ⬝ᵥ β₂) - b (q.1 ⬝ᵥ β₂))) = gap q := by
    intro q
    have e : q.1 ⬝ᵥ (a • β₁ + c • β₂) = a * (q.1 ⬝ᵥ β₁) + c * (q.1 ⬝ᵥ β₂) := by
      simp [dotProduct_add, dotProduct_smul]
    have := term_combo_sub b 1 q.2 1 (q.1 ⬝ᵥ β₁) (q.1 ⬝ᵥ β₂) a c
    simp only [one_mul, div_one] at this
    rw [e, this]
  have hi₁ := h.integrable_critIntegrand h₁
  have hi₂ := h.integrable_critIntegrand h₂
  have hi₃ := h.integrable_critIntegrand h₃
  have hgi : Integrable gap ν := by
    refine ((hi₃.sub ((hi₁.const_mul a).add (hi₂.const_mul c)))).congr
      (ae_of_all _ fun q => ?_)
    simp only [Pi.sub_apply, Pi.add_apply]
    exact hpt q
  have hpos : 0 < ∫ q, gap q ∂ν := by
    refine h.integral_pos_of_ne hgi (sub_ne_zero.2 hne) ?_
    filter_upwards [h.ae_admissible] with q hq
    have hc' := h.cumulant.strictConvexOn
    refine ⟨?_, fun hd => ?_⟩
    · have := hc'.convexOn.2 (hq β₁ h₁) (hq β₂ h₂) ha.le hc.le hac
      simp only [smul_eq_mul] at this
      exact sub_nonneg.2 this
    · have hne' : q.1 ⬝ᵥ β₁ ≠ q.1 ⬝ᵥ β₂ := fun he => hd (by rw [dotProduct_sub, he, sub_self])
      have := hc'.2 (hq β₁ h₁) (hq β₂ h₂) hne' ha hc hac
      simp only [smul_eq_mul] at this
      exact sub_pos.2 this
  have hi12 : Integrable (fun q : (κ → ℝ) × ℝ => a * (q.2 * (q.1 ⬝ᵥ β₁) - b (q.1 ⬝ᵥ β₁)) +
      c * (q.2 * (q.1 ⬝ᵥ β₂) - b (q.1 ⬝ᵥ β₂))) ν := (hi₁.const_mul a).add (hi₂.const_mul c)
  have key := integral_congr_ae (μ := ν) (ae_of_all _ hpt)
  rw [integral_sub hi₃ hi12, integral_add (hi₁.const_mul a) (hi₂.const_mul c),
    integral_const_mul, integral_const_mul] at key
  rw [popCrit, popCrit, popCrit]
  simp only [smul_eq_mul]
  linarith

/-- **The population criterion is continuous on `K`.** -/
theorem continuousOn_popCrit : ContinuousOn (popCrit ν b) K := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  have hc : ContinuousOn (fun β => ∫ q, fitTerm b Θ K q β ∂ν) K := by
    refine continuousOn_of_dominated (bound := fun q => M * |q.2| + M)
      (fun β hβ => (measurable_fitTerm h.cumulant h.isCompact hβ).aestronglyMeasurable)
      (fun β hβ => ?_) ((h.integrable_resp.abs.const_mul M).add (integrable_const M))
      (ae_of_all _ fun q => continuousOn_fitTerm h.cumulant K q)
    filter_upwards [h.pred_mem] with q hq
    rw [Real.norm_eq_abs, fitTerm_of_mem (fun β hβ => h.pred_subset (hq β hβ))]
    obtain ⟨h1, h2, -, -⟩ := hM _ (hq β hβ)
    calc |q.2 * (q.1 ⬝ᵥ β) - b (q.1 ⬝ᵥ β)| ≤ |q.2| * |q.1 ⬝ᵥ β| + |b (q.1 ⬝ᵥ β)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ M * |q.2| + M := by nlinarith [abs_nonneg q.2]
  exact hc.congr fun β _ => popCrit_eq_integral_fitTerm h.ae_admissible β

/-- **The population criterion has a unique maximizer over a convex nonempty `K`.** -/
theorem existsUnique_isMaxOn_popCrit (hKc : Convex ℝ K) (hne : K.Nonempty) :
    ∃! β', β' ∈ K ∧ IsMaxOn (popCrit ν b) K β' := by
  obtain ⟨β', hβ', hmax⟩ := h.isCompact.exists_isMaxOn hne h.continuousOn_popCrit
  exact ⟨β', ⟨hβ', hmax⟩, fun β hβ =>
    (h.strictConcaveOn_popCrit hKc).eq_of_isMaxOn hβ.2 hmax hβ.1 hβ'⟩

/-- A maximizer over a convex `K` is a strict maximizer. -/
theorem popCrit_lt_of_isMaxOn (hKc : Convex ℝ K) {β' : κ → ℝ} (hβ' : β' ∈ K)
    (hmax : IsMaxOn (popCrit ν b) K β') {β : κ → ℝ} (hβ : β ∈ K) (hne : β ≠ β') :
    popCrit ν b β < popCrit ν b β' := by
  have hs := (h.strictConcaveOn_popCrit hKc).2 hβ hβ' hne (one_half_pos) (one_half_pos)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • β + (1 / 2 : ℝ) • β' ∈ K :=
    hKc hβ hβ' (by norm_num) (by norm_num) (by norm_num)
  have := hmax hmid
  simp only [smul_eq_mul] at hs
  change popCrit ν b _ ≤ popCrit ν b β' at this
  linarith

/-- **A maximizer interior to `K` is a root of the population score equation.** The
derivative of `β ↦ E[Y (X ⬝ β) - b(X ⬝ β)]` along the coordinate `j` is computed under the
integral sign. -/
theorem popScore_eq_zero_of_isMaxOn {β' : κ → ℝ} (hβ' : K ∈ 𝓝 β')
    (hmax : IsMaxOn (popCrit ν b) K β') : popScore ν b β' = 0 := by
  classical
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  obtain ⟨B, hB⟩ := h.bound
  funext j
  set u : ℝ → κ → ℝ := fun t => Function.update β' j t
  have hu : Continuous u := continuous_const.update j continuous_id
  have hu0 : u (β' j) = β' := Function.update_eq_self j β'
  have hs : u ⁻¹' K ∈ 𝓝 (β' j) := hu.continuousAt.preimage_mem_nhds (by rwa [hu0])
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) hs
    (F := fun t q => q.2 * (q.1 ⬝ᵥ u t) - b (q.1 ⬝ᵥ u t))
    (F' := fun t q => q.1 j * (q.2 - deriv b (q.1 ⬝ᵥ u t)))
    (bound := fun q => max B 0 * |q.2| + max B 0 * M)
    (Filter.mem_of_superset hs fun t ht => (h.integrable_critIntegrand ht).aestronglyMeasurable)
    (by rw [hu0]; exact h.integrable_critIntegrand (mem_of_mem_nhds hβ'))
    (by rw [hu0]; exact (h.integrable_scoreIntegrand (mem_of_mem_nhds hβ') j).aestronglyMeasurable)
    ?_ ((h.integrable_resp.abs.const_mul _).add (integrable_const _)) ?_
  · have hloc : IsLocalMax (fun t => ∫ q, q.2 * (q.1 ⬝ᵥ u t) - b (q.1 ⬝ᵥ u t) ∂ν) (β' j) :=
      Filter.mem_of_superset hs fun t ht => by
        simp only [mem_ofPred_eq, hu0]
        exact hmax ht
    have := hloc.hasDerivAt_eq_zero hd.2
    rwa [hu0] at this
  · filter_upwards [h.pred_mem, hB] with q hq hqB t ht
    obtain ⟨-, -, h3, -⟩ := hM _ (hq _ ht)
    have hx : |q.1 j| ≤ max B 0 := (hqB j).trans (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_mul]
    calc |q.1 j| * |q.2 - deriv b (q.1 ⬝ᵥ u t)| ≤ max B 0 * (|q.2| + M) :=
          mul_le_mul hx ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) (le_max_right _ _)
      _ = max B 0 * |q.2| + max B 0 * M := by ring
  · filter_upwards [h.ae_admissible] with q hq t ht
    have hθ : q.1 ⬝ᵥ u t ∈ Θ := hq _ ht
    have h1 := hasDerivAt_dotProduct_update q.1 β' j t
    have h2 := (h.cumulant.hasDerivAt hθ).comp t h1
    exact ((h1.const_mul q.2).sub h2).congr_deriv (by ring)

/-- **A correctly specified conditional mean gives a root of the population score**: if
`E[Y | X] = b'(X ⬝ β₀)` almost surely, then `E[X (Y - b'(X ⬝ β₀))] = 0`. -/
theorem popScore_eq_zero_of_condExp {β₀ : κ → ℝ} (hβ₀ : β₀ ∈ K)
    (hmean : ν[fun q : (κ → ℝ) × ℝ => q.2 | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[ν]
      fun q => deriv b (q.1 ⬝ᵥ β₀)) : popScore ν b β₀ = 0 := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  obtain ⟨B, hB⟩ := h.bound
  funext j
  have hm := (measurable_fst : Measurable (Prod.fst : (κ → ℝ) × ℝ → κ → ℝ)).comap_le
  have hfm : StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
      fun q : (κ → ℝ) × ℝ => q.1 j :=
    ((measurable_pi_apply j).comp (comap_measurable (Prod.fst :
      (κ → ℝ) × ℝ → κ → ℝ))).stronglyMeasurable
  have hpull := condExp_stronglyMeasurable_mul_of_bound hm hfm h.integrable_resp B
    (hB.mono fun q hq => by rw [Real.norm_eq_abs]; exact hq j)
  have hbm : Integrable (fun q : (κ → ℝ) × ℝ => q.1 j * deriv b (q.1 ⬝ᵥ β₀)) ν := by
    refine h.integrable (((continuous_apply j).comp continuous_fst).continuousOn.mul
      (continuousOn_comp_dotProduct h.cumulant.continuousOn_deriv hβ₀))
      (integrable_const (max B 0 * M)) ?_
    filter_upwards [h.pred_mem, hB] with q hq hqB
    rw [abs_mul]
    exact mul_le_mul ((hqB j).trans (le_max_left _ _)) (hM _ (hq β₀ hβ₀)).2.2.1 (abs_nonneg _)
      (le_max_right _ _)
  have hyi : Integrable (fun q : (κ → ℝ) × ℝ => q.1 j * q.2) ν := by
    refine (h.integrable_resp.abs.const_mul (max B 0)).mono' ?_ ?_
    · exact (((measurable_pi_apply j).comp measurable_fst).mul
        measurable_snd).aestronglyMeasurable
    · filter_upwards [hB] with q hqB
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hqB j).trans (le_max_left _ _)) (abs_nonneg _)
  have e1 : ∫ q, q.1 j * q.2 ∂ν = ∫ q, q.1 j * deriv b (q.1 ⬝ᵥ β₀) ∂ν := by
    rw [← integral_condExp hm]
    refine integral_congr_ae ?_
    filter_upwards [hpull, hmean] with q h1 h2
    change ν[(fun q : (κ → ℝ) × ℝ => q.1 j) * (fun q => q.2) |
      MeasurableSpace.comap Prod.fst inferInstance] q = _
    rw [h1, Pi.mul_apply, h2]
  change ∫ q, q.1 j * (q.2 - deriv b (q.1 ⬝ᵥ β₀)) ∂ν = 0
  simp_rw [mul_sub]
  rw [integral_sub hyi hbm, e1, sub_self]

end FitRegular

/-! ### Consistency -/

section Consistency

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → (κ → ℝ) × ℝ}

/-- **Consistency of the canonical fit toward a strict maximizer of the population criterion
over `K`.** For an i.i.d. sample whose law satisfies `FitRegular` and a `β' ∈ K` with
`M(β) < M(β')` for every other `β ∈ K`, the fit converges in probability to `β'`. No model for
the law of the response given the covariates is assumed. -/
theorem tendstoInMeasure_canonicalFit_of_lt (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L) {β' : κ → ℝ} (hβ' : β' ∈ K)
    (hlt : ∀ β ∈ K, β ≠ β' → popCrit (P.map (O 0)) b β < popCrit (P.map (O 0)) b β') :
    TendstoInMeasure P (canonicalFit b Θ K O) atTop (fun _ => β') := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  have hne : K.Nonempty := ⟨β', hβ'⟩
  refine mEstimator_tendstoInMeasure hO h.isCompact (m := fitTerm b Θ K)
    (fun β hβ => measurable_fitTerm h.cumulant h.isCompact hβ)
    (ae_of_all _ fun q => continuousOn_fitTerm h.cumulant K q)
    (H := fun q => M * |q.2| + M) ((h.integrable_resp.abs.const_mul M).add (integrable_const M))
    ?_ hβ' ?_ ?_ ?_
  · filter_upwards [h.pred_mem] with q hq β hβ
    rw [fitTerm_of_mem (fun β hβ => h.pred_subset (hq β hβ))]
    obtain ⟨h1, h2, -, -⟩ := hM _ (hq β hβ)
    calc |q.2 * (q.1 ⬝ᵥ β) - b (q.1 ⬝ᵥ β)| ≤ |q.2| * |q.1 ⬝ᵥ β| + |b (q.1 ⬝ᵥ β)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ M * |q.2| + M := by nlinarith [abs_nonneg q.2]
  · intro β hβ hne'
    rw [← popCrit_eq_integral_fitTerm h.ae_admissible, ← popCrit_eq_integral_fitTerm
      h.ae_admissible]
    exact hlt β hβ hne'
  · refine withProbTendingToOne_univ.mono fun n ω _ => ?_
    exact (canonicalFit_mem_isMaxOn h.cumulant h.isCompact hne O n ω).1
  · intro δ hδ
    refine withProbTendingToOne_univ.mono fun n ω _ => ?_
    have := sampleMean_fitTerm_le h.cumulant h.isCompact hne O n ω hβ'
    simp only [mem_ofPred_eq]
    linarith

/-- **Consistency of the canonical fit toward the pseudo true value.** For an i.i.d. sample
whose law satisfies `FitRegular` and a root `β* ∈ K` of the population score equation
`E[X (Y - b'(X ⬝ β*))] = 0`, the fit converges in probability to `β*`. -/
theorem tendstoInMeasure_canonicalFit (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L) {β' : κ → ℝ} (hβ' : β' ∈ K)
    (hscore : popScore (P.map (O 0)) b β' = 0) :
    TendstoInMeasure P (canonicalFit b Θ K O) atTop (fun _ => β') :=
  have : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  tendstoInMeasure_canonicalFit_of_lt hO h hβ' fun _ hβ hne =>
    h.popCrit_lt_of_popScore_eq_zero hβ' hscore hβ hne

/-- **Consistency of the canonical fit toward the maximizer of the population criterion** over
a convex `K`. -/
theorem tendstoInMeasure_canonicalFit_of_isMaxOn (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L) (hKc : Convex ℝ K) {β' : κ → ℝ} (hβ' : β' ∈ K)
    (hmax : IsMaxOn (popCrit (P.map (O 0)) b) K β') :
    TendstoInMeasure P (canonicalFit b Θ K O) atTop (fun _ => β') :=
  have : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  tendstoInMeasure_canonicalFit_of_lt hO h hβ' fun _ hβ hne =>
    h.popCrit_lt_of_isMaxOn hKc hβ' hmax hβ hne

end Consistency

/-! ### The whole line as natural parameter set -/

/-- **With bounded covariates the linear predictor is bounded over a compact `K`.** -/
theorem exists_pred_mem_Icc (hK : IsCompact K) {B : ℝ} (hB : ∀ᵐ q ∂ν, ∀ j, |q.1 j| ≤ B) :
    ∃ R, ∀ᵐ q ∂ν, ∀ β ∈ K, q.1 ⬝ᵥ β ∈ Icc (-R) R := by
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  refine ⟨max C 0 * (Fintype.card κ * max B 0), hB.mono fun q hq β hβ => ?_⟩
  rw [mem_Icc, ← abs_le]
  refine (PopulationAdjustment.abs_dotProduct_le_norm_mul q.1 β).trans ?_
  refine mul_le_mul ((hC β hβ).trans (le_max_left _ _)) ?_
    (Finset.sum_nonneg fun j _ => abs_nonneg _) (le_max_right _ _)
  calc ∑ j, |q.1 j| ≤ ∑ _j : κ, max B 0 :=
        Finset.sum_le_sum fun j _ => (hq j).trans (le_max_left _ _)
    _ = Fintype.card κ * max B 0 := by simp

/-- **Regularity when the natural parameter set is the whole line**: a cumulant function on
`ℝ`, a compact `K`, bounded covariates of full rank and an integrable response give
`FitRegular` with `L` a closed interval. -/
theorem FitRegular.of_univ (hb : IsCumulantFunction univ b) (hK : IsCompact K) {B : ℝ}
    (hB : ∀ᵐ q ∂ν, ∀ j, |q.1 j| ≤ B) (hY : Integrable (fun q : (κ → ℝ) × ℝ => q.2) ν)
    (hfull : ∀ v : κ → ℝ, (∀ᵐ q ∂ν, q.1 ⬝ᵥ v = 0) → v = 0) :
    ∃ R, FitRegular ν b univ K (Icc (-R) R) := by
  obtain ⟨R, hR⟩ := exists_pred_mem_Icc hK hB
  exact ⟨R, hb, hK, isCompact_Icc, subset_univ _, hR, ⟨B, hB⟩, hY, hfull⟩

end GLM

end CausalInference
