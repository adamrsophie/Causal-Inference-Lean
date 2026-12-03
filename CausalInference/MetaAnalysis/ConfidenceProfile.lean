/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.HierarchicalPosterior
public import CausalInference.NetworkMetaAnalysis.EvidenceChain

/-!
# The confidence profile method: combining likelihoods and adjusting for bias

The confidence profile method of Eddy, Hasselblad and Shachter writes every piece of evidence as
a likelihood of the parameters of interest and combines them by Bayes' formula. The posterior is
written in the normalized form `Z⁻¹ • μ.withDensity L` of `MetaAnalysis.normalizedPosterior`.

**Independent experiments.** Updating the prior by a first experiment and then updating the
result by a second experiment gives the same posterior as one update by the product of the two
likelihoods (`normalizedPosterior_normalizedPosterior`); by induction the posterior given
independent experiments is the normalized prior times the product of their likelihoods
(`normalizedPosterior_prod`). No finiteness of the joint marginal likelihood is assumed.

**Bias adjustment as a reparametrization.** An experiment that measures a biased version
`f(ε)` of the parameter `ε` has the likelihood `ε ↦ L(f ε)`. The posterior of `f(ε)` is the image
of the posterior of `ε`, and it equals the posterior obtained from the prior of `f(ε)`
(`map_normalizedPosterior_comp`). A likelihood that does not depend on `ε` leaves the prior
unchanged (`normalizedPosterior_const`): this is complete dilution.

**Dilution.** If a fraction `α` of the treated group in fact receives the control, the observed
treated rate is `(1 - α) θₜ + α θ_c` and the observed difference is `(1 - α) ε`
(`dilute_sub`); the parameter `ε` is identified from the observed difference exactly when
`α ≠ 1` (`dilute_injective_iff`).

**Normal approximations.** Experiments `xₖ ~ N(cₖ ε, vₖ)` that each measure a known multiple
`cₖ ε` of the parameter (`cₖ = 1 - αₖ` for a diluted experiment) combine, under the flat prior,
into the normal posterior `N(m, 1 / P)` with precision `P = ∑ cₖ² / vₖ` and mean
`m = (∑ cₖ xₖ / vₖ) / P` (`posterior_biasedNormalLik`), provided `P > 0`, which holds exactly when
some `cₖ ≠ 0` (`biasPrecision_pos_iff`).

**Chains of evidence.** An intermediate outcome `r` and the outcome probabilities `a`, `b` with
and without it predict the outcome `r a + (1 - r) b` (`NetworkMetaAnalysis.EvidenceChain`). The
chain identifies `r` exactly when `a ≠ b` (`chainSurvival_injective_iff`).

## Main definitions

* `dilute`, `biasPrecision`, `biasMean`, `biasResidual`, `biasedNormalLik`.

## Main results

* `normalizedPosterior_normalizedPosterior`, `normalizedPosterior_prod`.
* `map_normalizedPosterior_comp`, `normalizedPosterior_const`.
* `dilute_sub`, `dilute_injective_iff`.
* `sum_sq_biased_eq`, `biasedNormalLik_eq`, `biasPrecision_pos_iff`,
  `posterior_biasedNormalLik`.
* `chainSurvival_injective_iff`.

## References

* D. M. Eddy, V. Hasselblad and R. Shachter, *An introduction to a Bayesian method for
  meta-analysis: the confidence profile method*, Medical Decision Making 10 (1990) 15 to 23.
-/

@[expose] public section

namespace CausalInference

namespace MetaAnalysis

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section Update

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- **Sequential updating equals joint updating**: if the first marginal likelihood
`Z₁ = ∫ L₁ dμ` is positive and finite, updating the prior `μ` by `L₁` and then by `L₂` gives the
posterior of `μ` under the product likelihood `L₁ L₂`. -/
theorem normalizedPosterior_normalizedPosterior {μ : Measure Ξ} {L₁ L₂ : Ξ → ℝ≥0∞}
    (h₁ : Measurable L₁) (h₂ : Measurable L₂) (hZ0 : ∫⁻ ξ, L₁ ξ ∂μ ≠ 0)
    (hZtop : ∫⁻ ξ, L₁ ξ ∂μ ≠ ∞) :
    normalizedPosterior (normalizedPosterior μ L₁) L₂ =
      normalizedPosterior μ fun ξ => L₁ ξ * L₂ ξ := by
  set Z₁ := ∫⁻ ξ, L₁ ξ ∂μ
  have hw : (normalizedPosterior μ L₁).withDensity L₂ =
      Z₁⁻¹ • μ.withDensity fun ξ => L₁ ξ * L₂ ξ := by
    rw [normalizedPosterior, withDensity_smul_measure, ← withDensity_mul μ h₁ h₂]
    rfl
  have hint : ∫⁻ ξ, L₂ ξ ∂normalizedPosterior μ L₁ = Z₁⁻¹ * ∫⁻ ξ, L₁ ξ * L₂ ξ ∂μ := by
    rw [normalizedPosterior, lintegral_smul_measure,
      lintegral_withDensity_eq_lintegral_mul _ h₁ h₂]
    rfl
  rw [normalizedPosterior, hw, hint, smul_smul,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 hZtop)) (Or.inl (ENNReal.inv_ne_top.2 hZ0)),
    inv_inv, mul_right_comm, ENNReal.mul_inv_cancel hZ0 hZtop, one_mul]
  rfl

/-- **The posterior given independent experiments**: if every partial marginal likelihood
`∫ L₀ ⋯ Lⱼ dμ`, `j < n`, is positive and finite, then updating by the likelihoods `L₀, …, Lₙ` one
at a time gives the posterior under the product likelihood `∏ₖ Lₖ`. -/
theorem normalizedPosterior_prod {μ : Measure Ξ} (L : ℕ → Ξ → ℝ≥0∞)
    (hL : ∀ k, Measurable (L k)) (n : ℕ)
    (hZ0 : ∀ j < n, ∫⁻ ξ, ∏ k ∈ Finset.range (j + 1), L k ξ ∂μ ≠ 0)
    (hZtop : ∀ j < n, ∫⁻ ξ, ∏ k ∈ Finset.range (j + 1), L k ξ ∂μ ≠ ∞) :
    (Nat.rec (normalizedPosterior μ (L 0))
        (fun j ν => normalizedPosterior ν (L (j + 1))) n : Measure Ξ) =
      normalizedPosterior μ fun ξ => ∏ k ∈ Finset.range (n + 1), L k ξ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun j hj => hZ0 j (by omega)) (fun j hj => hZtop j (by omega))
    simp only at ih' ⊢
    rw [ih', normalizedPosterior_normalizedPosterior
      (Finset.measurable_prod _ fun k _ => hL k) (hL _) (hZ0 n (by omega))
      (hZtop n (by omega))]
    congr 1
    funext ξ
    simp only [Finset.prod_range_succ]

/-- **Bias adjustment as a reparametrization**: an experiment that measures `f(ε)` has the
likelihood `ε ↦ L(f ε)`. For measurable `f` and `L`, the image under `f` of the posterior of `ε`
is the posterior of `f(ε)` computed from the image prior `μ.map f` and the likelihood `L`. -/
theorem map_normalizedPosterior_comp {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Ξ}
    {f : Ξ → Θ} (hf : Measurable f) {L : Θ → ℝ≥0∞} (hL : Measurable L) :
    (normalizedPosterior μ (L ∘ f)).map f = normalizedPosterior (μ.map f) L := by
  have hmap : (μ.withDensity (L ∘ f)).map f = (μ.map f).withDensity L := by
    ext s hs
    rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
      setLIntegral_map hs hL hf]
    rfl
  rw [normalizedPosterior, normalizedPosterior, Measure.map_smul, hmap, lintegral_map hL hf]
  exacts [rfl, hf.aemeasurable]

/-- **An uninformative experiment leaves the prior unchanged**: if the likelihood is a constant
`0 < c < ∞` (for example, a completely diluted comparison, `α = 1`), the posterior of a
probability measure is the prior. -/
theorem normalizedPosterior_const (μ : Measure Ξ) [IsProbabilityMeasure μ] {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    normalizedPosterior μ (fun _ => c) = μ := by
  rw [normalizedPosterior, lintegral_const, measure_univ, mul_one, withDensity_const, smul_smul,
    ENNReal.inv_mul_cancel hc0 hc, one_smul]

end Update

section Dilution

/-- The **observed treated rate under dilution**: a fraction `α` of the treated group receives
the control, so the treated arm has event rate `(1 - α) θₜ + α θ_c`. -/
def dilute (α θt θc : ℝ) : ℝ := (1 - α) * θt + α * θc

/-- **Dilution shrinks the difference**: the observed difference is `(1 - α) (θₜ - θ_c)`. -/
theorem dilute_sub (α θt θc : ℝ) : dilute α θt θc - θc = (1 - α) * (θt - θc) := by
  unfold dilute
  ring

/-- **Identification under dilution**: for a fixed control rate, the observed difference
determines the treated rate, and hence the true difference, exactly when `α ≠ 1`. -/
theorem dilute_injective_iff (α θc : ℝ) :
    Function.Injective (fun θt => dilute α θt θc - θc) ↔ α ≠ 1 := by
  constructor
  · intro h hα
    have := @h 0 1 (by simp only [dilute_sub, hα, sub_self, zero_mul])
    norm_num at this
  · intro hα a b hab
    simp only [dilute_sub] at hab
    have h1 : (1 - α) ≠ 0 := sub_ne_zero.2 (Ne.symm hα)
    have := mul_left_cancel₀ h1 hab
    linarith

end Dilution

section Normal

variable {ι : Type*} [Fintype ι]

/-- The **precision of the parameter** from experiments `xₖ ~ N(cₖ ε, vₖ)`: `P = ∑ cₖ² / vₖ`. -/
noncomputable def biasPrecision (c v : ι → ℝ) : ℝ := ∑ k, c k ^ 2 / v k

/-- The **combined estimate** `m = (∑ cₖ xₖ / vₖ) / P`. -/
noncomputable def biasMean (c v x : ι → ℝ) : ℝ := (∑ k, c k * x k / v k) / biasPrecision c v

/-- The **residual sum of squares** `R = ∑ xₖ² / vₖ - P m²`. -/
noncomputable def biasResidual (c v x : ι → ℝ) : ℝ :=
  ∑ k, x k ^ 2 / v k - biasPrecision c v * biasMean c v x ^ 2

/-- The **normal likelihood** of `ε` from independent experiments `xₖ ~ N(cₖ ε, vₖ)`. -/
noncomputable def biasedNormalLik (c v x : ι → ℝ) (ε : ℝ) : ℝ :=
  ∏ k, gaussianPDFReal (c k * ε) (v k).toNNReal (x k)

/-- **Completing the square**: if `vₖ > 0` and `P ≠ 0`, then
`∑ (xₖ - cₖ ε)² / vₖ = P (ε - m)² + R` for every `ε`. -/
theorem sum_sq_biased_eq {c v : ι → ℝ} (hv : ∀ k, 0 < v k) (hP : biasPrecision c v ≠ 0)
    (x : ι → ℝ) (ε : ℝ) :
    ∑ k, (x k - c k * ε) ^ 2 / v k =
      biasPrecision c v * (ε - biasMean c v x) ^ 2 + biasResidual c v x := by
  have hPm : biasPrecision c v * biasMean c v x = ∑ k, c k * x k / v k := by
    rw [biasMean, mul_div_cancel₀ _ hP]
  have hexp : ∑ k, (x k - c k * ε) ^ 2 / v k =
      ∑ k, x k ^ 2 / v k - 2 * ε * ∑ k, c k * x k / v k + ε ^ 2 * biasPrecision c v := by
    rw [biasPrecision, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := (hv k).ne'
    field_simp
    ring
  rw [hexp, biasResidual, ← hPm]
  ring

/-- **Positive precision**: for `vₖ > 0`, `P > 0` exactly when some experiment measures the
parameter, `cₖ ≠ 0`. -/
theorem biasPrecision_pos_iff {c v : ι → ℝ} (hv : ∀ k, 0 < v k) :
    0 < biasPrecision c v ↔ ∃ k, c k ≠ 0 := by
  constructor
  · intro h
    by_contra hc
    simp only [not_exists, not_not] at hc
    simp [biasPrecision, hc] at h
  · rintro ⟨k, hk⟩
    exact Finset.sum_pos' (fun j _ => div_nonneg (sq_nonneg _) (hv j).le)
      ⟨k, Finset.mem_univ _, div_pos ((by positivity : 0 < c k ^ 2)) (hv k)⟩

/-- **The combined likelihood is normal**: for `vₖ > 0` and `P > 0`, there is `K > 0` with
`∏ₖ φ(xₖ; cₖ ε, vₖ) = K φ(ε; m, 1 / P)` for every `ε`. -/
theorem biasedNormalLik_eq {c v : ι → ℝ} (hv : ∀ k, 0 < v k) (hP : 0 < biasPrecision c v)
    (x : ι → ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε, biasedNormalLik c v x ε =
      K * gaussianPDFReal (biasMean c v x) (1 / biasPrecision c v).toNNReal ε := by
  set P := biasPrecision c v
  set m := biasMean c v x
  set R := biasResidual c v x
  set CL := ∏ k, (√(2 * Real.pi * v k))⁻¹
  have hCL : 0 < CL := Finset.prod_pos fun k _ =>
    inv_pos.2 (Real.sqrt_pos.2 (by have := hv k; positivity))
  have hV : 0 < 1 / P := one_div_pos.2 hP
  have hsV : 0 < √(2 * Real.pi * (1 / P)) := Real.sqrt_pos.2 (by positivity)
  refine ⟨CL * Real.exp (-R / 2) * √(2 * Real.pi * (1 / P)), by positivity, fun ε => ?_⟩
  simp only [biasedNormalLik, gaussianPDFReal, Real.coe_toNNReal _ (hv _).le,
    Real.coe_toNNReal _ hV.le]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  have hsum : ∑ k, -(x k - c k * ε) ^ 2 / (2 * v k) = -(P * (ε - m) ^ 2 + R) / 2 := by
    rw [← sum_sq_biased_eq hv hP.ne' x ε, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := (hv k).ne'
    field_simp
  rw [hsum]
  have hexp : -(P * (ε - m) ^ 2 + R) / 2 = -R / 2 + -(ε - m) ^ 2 / (2 * (1 / P)) := by
    field_simp
    ring
  rw [hexp, Real.exp_add]
  have h1 : √(2 * Real.pi * (1 / P)) * (√(2 * Real.pi * (1 / P)))⁻¹ = 1 :=
    mul_inv_cancel₀ hsV.ne'
  linear_combination (-(CL * Real.exp (-R / 2) * Real.exp (-(ε - m) ^ 2 / (2 * (1 / P))))) * h1

/-- **Combining biased normal experiments**: under the flat prior (Lebesgue measure), with
`vₖ > 0` and `P > 0`, the marginal likelihood `∫ L` is positive and finite and the posterior of
`ε` is the normal law `N(m, 1 / P)`. -/
theorem posterior_biasedNormalLik {c v : ι → ℝ} (hv : ∀ k, 0 < v k)
    (hP : 0 < biasPrecision c v) (x : ι → ℝ) :
    (∫⁻ ε, ENNReal.ofReal (biasedNormalLik c v x ε)) ≠ 0 ∧
      (∫⁻ ε, ENNReal.ofReal (biasedNormalLik c v x ε)) ≠ ∞ ∧
      normalizedPosterior volume (fun ε => ENNReal.ofReal (biasedNormalLik c v x ε)) =
        gaussianReal (biasMean c v x) (1 / biasPrecision c v).toNNReal := by
  obtain ⟨K, hK, hf⟩ := biasedNormalLik_eq hv hP x
  set m := biasMean c v x
  set V := 1 / biasPrecision c v
  have hVne : V.toNNReal ≠ 0 := by simpa [V] using hP
  have hpl : (fun ε => ENNReal.ofReal (biasedNormalLik c v x ε)) =
      fun ε => ENNReal.ofReal K * gaussianPDF m V.toNNReal ε := by
    funext ε
    rw [hf ε, ENNReal.ofReal_mul hK.le, gaussianPDF]
  have hZ : ∫⁻ ε, ENNReal.ofReal (biasedNormalLik c v x ε) = ENNReal.ofReal K := by
    rw [hpl, lintegral_const_mul _ (measurable_gaussianPDF _ _),
      lintegral_gaussianPDF_eq_one _ hVne, mul_one]
  refine ⟨by rw [hZ]; exact (ENNReal.ofReal_pos.2 hK).ne', by rw [hZ]; exact ENNReal.ofReal_ne_top,
    ?_⟩
  rw [normalizedPosterior, hZ, hpl, gaussianReal_of_var_ne_zero m hVne,
    show (fun ε => ENNReal.ofReal K * gaussianPDF m V.toNNReal ε) =
      ENNReal.ofReal K • gaussianPDF m V.toNNReal from rfl,
    withDensity_smul' _ _ ENNReal.ofReal_ne_top, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hK).ne' ENNReal.ofReal_ne_top, one_smul]

end Normal

section Chain

open NetworkMetaAnalysis.EvidenceChain

/-- **Identification through a chain of evidence**: the predicted outcome `r a + (1 - r) b`
determines the intermediate probability `r` exactly when the outcome probabilities with and
without the intermediate outcome differ, `a ≠ b`. -/
theorem chainSurvival_injective_iff (a b : ℝ) :
    Function.Injective (fun r => chainSurvival r a b) ↔ a ≠ b := by
  constructor
  · intro h hab
    subst hab
    have := @h 0 1 (by simp only [chainSurvival]; ring)
    norm_num at this
  · intro hab r s hrs
    simp only [chainSurvival] at hrs
    have h1 : a - b ≠ 0 := sub_ne_zero.2 hab
    have : r * (a - b) = s * (a - b) := by linarith
    exact mul_right_cancel₀ h1 this

end Chain

end MetaAnalysis

end CausalInference
