/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.UnanchoredEnvelope

/-!
# Consistency of the unanchored marginal effect on the link scale

The consistency theorems for the unanchored standardized comparison
(`tendstoInMeasure_unanchored_standardized_of_lipschitzWith`,
`tendstoInMeasure_unanchored_standardized_exp`) hold for every scale `g` that is continuous at
the two standardized arm means `∫ m_A dQ` and `∫ m_B dQ`. On the **link scale** `g` inverts the
inverse link, `g(g⁻¹(s)) = s`, and this continuity follows from the model:

* the standardized mean of an integrable `g⁻¹(f)` under a probability law is a value of `g⁻¹`
  (`exists_inv_link_eq_integral`): otherwise every `g⁻¹(f(x))` lies strictly above (or below) the
  mean, and so would the mean;
* a left inverse of a continuous, strictly increasing `g⁻¹` is continuous at every value of
  `g⁻¹` (`continuousAt_link_of_leftInverse`), by the intermediate value theorem.

Hence the standardized marginal effect on the link scale
`g(∫ g⁻¹(c(β̂, θ̂) + xᵀβ̂) dQ) - g(∫ g⁻¹(α̂ + xᵀβ̂) dQ)` is consistent for
`g(∫ m_B dQ) - g(∫ m_A dQ)`:

* for a Lipschitz, strictly increasing `g⁻¹` and covariates integrable under `F_B` and `Q`
  (`tendstoInMeasure_unanchored_linkScale_of_lipschitzWith`);
* for the log link, `g⁻¹ = exp` and `g = log`, with finite exponential moments under `F_B` and
  `Q` (`tendstoInMeasure_unanchored_linkScale_exp`).

## Main results

* `exists_inv_link_eq_integral`, `continuousAt_link_of_leftInverse`,
  `continuousAt_link_integral_surface`.
* `tendstoInMeasure_unanchored_linkScale_of_lipschitzWith`,
  `tendstoInMeasure_unanchored_linkScale_exp`.

## References

* D. M. Phillippo, S. Dias, A. E. Ades, M. Belger, A. Brnabic, A. Schacht, D. Saure, Z. Kadziola
  and N. J. Welton, *Multilevel network meta-regression for population-adjusted treatment
  comparisons*, Journal of the Royal Statistical Society Series A 183 (2020).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaRegression

open MeasureTheory Filter Topology EffectMeasure

variable {p : ℕ} {ginv g : ℝ → ℝ}

/-! ### Continuity of the link at the standardized means -/

/-- **The standardized mean is a value of the inverse link.** For a continuous, strictly
increasing `g⁻¹`, a probability law `Q` and an integrable `g⁻¹(f)`, there is `s` with
`g⁻¹(s) = ∫ g⁻¹(f) dQ`. -/
theorem exists_inv_link_eq_integral {Q : Measure (Fin p → ℝ)} [IsProbabilityMeasure Q]
    (hmono : StrictMono ginv) (hcont : Continuous ginv) {f : (Fin p → ℝ) → ℝ}
    (hf : Integrable (fun x => ginv (f x)) Q) : ∃ s, ginv s = ∫ x, ginv (f x) ∂Q := by
  set m := ∫ x, ginv (f x) ∂Q with hm
  have hmean : ∀ c : ℝ, ∫ x, (ginv (f x) - c) ∂Q = m - c := fun c => by
    rw [integral_sub hf (integrable_const c), integral_const, probReal_univ, one_smul]
  have hlo : ∃ s₁, ginv s₁ < m := by
    by_contra h
    push Not at h
    have := integral_pos_of_forall_pos (hf.sub (integrable_const m))
      fun x => sub_pos.2 ((h (f x - 1)).trans_lt (hmono (by linarith)))
    simp only [Pi.sub_apply] at this
    rw [hmean, sub_self] at this
    exact lt_irrefl _ this
  have hhi : ∃ s₂, m < ginv s₂ := by
    by_contra h
    push Not at h
    have := integral_pos_of_forall_pos ((integrable_const m).sub hf)
      fun x => sub_pos.2 ((hmono (by linarith : f x < f x + 1)).trans_le (h (f x + 1)))
    simp only [Pi.sub_apply] at this
    rw [integral_sub (integrable_const m) hf, integral_const, probReal_univ, one_smul,
      ← hm, sub_self] at this
    exact lt_irrefl _ this
  obtain ⟨s₁, h₁⟩ := hlo
  obtain ⟨s₂, h₂⟩ := hhi
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (hmono.lt_iff_lt.1 (h₁.trans h₂)).le
    hcont.continuousOn ⟨h₁.le, h₂.le⟩
  exact ⟨s, hs⟩

/-- **A left inverse of a continuous, strictly increasing inverse link is continuous at its
values**: if `g(g⁻¹(t)) = t` for every `t`, then `g` is continuous at `g⁻¹(s)`. -/
theorem continuousAt_link_of_leftInverse (hmono : StrictMono ginv) (hcont : Continuous ginv)
    (hg : ∀ t, g (ginv t) = t) (s : ℝ) : ContinuousAt g (ginv s) := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Ioo_mem_nhds (hmono (by linarith : s - ε < s))
    (hmono (by linarith : s < s + ε))] with y hy
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioo (by linarith) hcont.continuousOn hy
  rw [hg, hg, Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

/-- **The link is continuous at the standardized arm means.** For a continuous, strictly
increasing `g⁻¹` with left inverse `g`, a local envelope under the probability law `Q`, and a
multilevel model `M`, the link `g` is continuous at `∫ m dQ` for the surface `m` of every arm at
every study baseline. -/
theorem continuousAt_link_integral_surface {Q : Measure (Fin p → ℝ)} [IsProbabilityMeasure Q]
    (hmono : StrictMono ginv) (hcont : Continuous ginv) (hg : ∀ t, g (ginv t) = t)
    (hEQ : LocalEnvelope Q ginv) {J K : Type*} (M : MultilevelModel J K p) (j : J) (k : K) :
    ContinuousAt g (∫ x, M.surface ginv (M.μ j) k x ∂Q) := by
  rw [MultilevelModel.surface_eq_cell]
  obtain ⟨s, hs⟩ := exists_inv_link_eq_integral hmono hcont
    (hEQ.integrable hcont (M.cellIntercept j k) (M.cellSlope k))
  rw [← hs]
  exact continuousAt_link_of_leftInverse hmono hcont hg s

/-! ### Consistency on the link scale -/

section Consistency

variable {Ω J K : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Consistency of the unanchored marginal effect on the link scale, Lipschitz inverse link.**
Let `g⁻¹` be `L`-Lipschitz and strictly increasing with left inverse `g` (the link), let the
covariates be integrable under the probability laws `F_B` (aggregate study) and `Q` (target),
and let `a` and `b` share their effect modifiers in `M`. If `α̂`, `β̂`, `θ̂` converge in
probability to the cell intercept and cell slope of `a` and the aggregate mean of `b`, the
standardized marginal effect on the link scale
`g(∫ g⁻¹(c(β̂, θ̂) + xᵀβ̂) dQ) - g(∫ g⁻¹(α̂ + xᵀβ̂) dQ)` converges in probability to
`g(∫ m_B dQ) - g(∫ m_A dQ)`. -/
theorem tendstoInMeasure_unanchored_linkScale_of_lipschitzWith {FB Q : Measure (Fin p → ℝ)}
    [IsProbabilityMeasure FB] [IsProbabilityMeasure Q] {L : NNReal} (hmono : StrictMono ginv)
    (hL : LipschitzWith L ginv) (hg : ∀ t, g (ginv t) = t)
    (hFB : ∀ i, Integrable (fun x : Fin p → ℝ => x i) FB)
    (hQ : ∀ i, Integrable (fun x : Fin p → ℝ => x i) Q)
    {M : MultilevelModel J K p} {jA jB : J} {a b : K} (hM : M.SharedEffectModifiers {a, b})
    {αhat θhat : ℕ → Ω → ℝ} {βhat : ℕ → Ω → Fin p → ℝ}
    (hα : TendstoInMeasure P αhat atTop (fun _ => M.cellIntercept jA a))
    (hβ : TendstoInMeasure P βhat atTop (fun _ => M.cellSlope a))
    (hθ : TendstoInMeasure P θhat atTop (fun _ => M.armMean ginv (M.μ jB) FB b)) :
    TendstoInMeasure P
      (fun n ω => g (shiftMean Q ginv (fun x => x ⬝ᵥ βhat n ω)
          (calibratedShift FB ginv (βhat n ω) (θhat n ω))) -
        g (shiftMean Q ginv (fun x => x ⬝ᵥ βhat n ω) (αhat n ω))) atTop
      (fun _ => linkMarginal g Q (M.surface ginv (M.μ jA) a) (M.surface ginv (M.μ jB) b)) :=
  have hEQ := localEnvelope_of_lipschitzWith hL hQ
  tendstoInMeasure_unanchored_standardized_of_lipschitzWith hmono hL hFB hQ hM
    (continuousAt_link_integral_surface hmono hL.continuous hg hEQ M jA a)
    (continuousAt_link_integral_surface hmono hL.continuous hg hEQ M jB b) hα hβ hθ

/-- **Consistency of the unanchored marginal effect on the log scale.** For the log link
(`g⁻¹ = exp`, `g = log`), finite exponential moments `∫ exp(xᵀβ) dF_B` and `∫ exp(xᵀβ) dQ` for
every `β` under the probability laws `F_B` and `Q`, and `a`, `b` sharing their effect modifiers
in `M`: if `α̂`, `β̂`, `θ̂` converge in probability to the cell intercept and cell slope of `a`
and the aggregate mean of `b`, then
`log(∫ exp(c(β̂, θ̂) + xᵀβ̂) dQ) - log(∫ exp(α̂ + xᵀβ̂) dQ)` converges in probability to the
marginal log ratio `log(∫ m_B dQ) - log(∫ m_A dQ)`. -/
theorem tendstoInMeasure_unanchored_linkScale_exp {FB Q : Measure (Fin p → ℝ)}
    [IsProbabilityMeasure FB] [IsProbabilityMeasure Q]
    (hFB : ∀ β : Fin p → ℝ, Integrable (fun x => Real.exp (x ⬝ᵥ β)) FB)
    (hQ : ∀ β : Fin p → ℝ, Integrable (fun x => Real.exp (x ⬝ᵥ β)) Q)
    {M : MultilevelModel J K p} {jA jB : J} {a b : K} (hM : M.SharedEffectModifiers {a, b})
    {αhat θhat : ℕ → Ω → ℝ} {βhat : ℕ → Ω → Fin p → ℝ}
    (hα : TendstoInMeasure P αhat atTop (fun _ => M.cellIntercept jA a))
    (hβ : TendstoInMeasure P βhat atTop (fun _ => M.cellSlope a))
    (hθ : TendstoInMeasure P θhat atTop (fun _ => M.armMean Real.exp (M.μ jB) FB b)) :
    TendstoInMeasure P
      (fun n ω => Real.log (shiftMean Q Real.exp (fun x => x ⬝ᵥ βhat n ω)
          (calibratedShift FB Real.exp (βhat n ω) (θhat n ω))) -
        Real.log (shiftMean Q Real.exp (fun x => x ⬝ᵥ βhat n ω) (αhat n ω))) atTop
      (fun _ => linkMarginal Real.log Q (M.surface Real.exp (M.μ jA) a)
        (M.surface Real.exp (M.μ jB) b)) :=
  have hEQ := localEnvelope_exp_iff.2 hQ
  tendstoInMeasure_unanchored_standardized_exp hFB hQ hM
    (continuousAt_link_integral_surface Real.exp_strictMono Real.continuous_exp Real.log_exp hEQ
      M jA a)
    (continuousAt_link_integral_surface Real.exp_strictMono Real.continuous_exp Real.log_exp hEQ
      M jB b) hα hβ hθ

end Consistency

end NetworkMetaRegression

end CausalInference
