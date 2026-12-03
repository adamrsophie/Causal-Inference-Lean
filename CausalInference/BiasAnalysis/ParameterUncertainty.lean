/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Integration

/-!
# Decisions under parameter uncertainty

A decision model gives each strategy `d` a net benefit `NB d θ` that depends on uncertain
parameters `θ` with a probability law `μ`. Probabilistic sensitivity analysis draws `θ` from `μ`
and reports the expected net benefit of each strategy, the probability that each strategy has
the highest net benefit, and the expected value of perfect information.

## Main definitions

* `bestValue NB θ`: the highest net benefit `max_d NB d θ` at the parameter value `θ`.
* `evpi μ NB = E[max_d NB d θ] - max_d E[NB d θ]`, the expected value of perfect information.
* `evppiFst`: the expected value of perfect information on the first of two independent
  parameters.

## Main results

* `evpi_nonneg`: the expected value of perfect information is nonnegative.
* `evpi_eq_zero_iff`: it is zero iff some single strategy has the highest net benefit almost
  surely.
* `evppiFst_example`, `evpi_example`: with two independent parameters, each equal to `±1` with
  probability one half, and net benefit `θ₁ θ₂` against `0`, perfect information on either
  parameter alone is worth `0` while perfect information on both is worth `1/2`.
* `probBest_example`: the strategy that most often has the highest net benefit (probability
  `9/10`) can have the lower expected net benefit (`-11/10` against `0`).
* `abs_integral_comp_sub_le`: a second order bound `|E f(θ) - f(E θ)| ≤ (M/2) Var θ` when
  `M x²/2 - f` and `f + M x²/2` are convex (for twice differentiable `f`, `|f''| ≤ M`); with
  `jensen_gap_example`: for `f(x) = x²` and a fair `±1` parameter, `E f(θ) = 1 ≠ 0 = f(E θ)`.
* `integral_bilinear_of_indepFun`: for independent parameters a net benefit of the form
  `a + b θ₁ + c θ₂ + e θ₁ θ₂` has expectation equal to its value at the means.
* `tendsto_ae_frequency_best`: the Monte Carlo frequency with which a strategy has the highest
  net benefit converges almost surely to the probability that it does.

## References

* K. Claxton, M. Sculpher, C. McCabe, A. Briggs, R. Akehurst, M. Buxton, J. Brazier and
  T. O'Hagan, *Probabilistic sensitivity analysis for NICE technology assessment: not an optional
  extra*, Health Economics 14 (2005), 339 to 347.
* P. Doubilet, C. B. Begg, M. C. Weinstein, P. Braun and B. J. McNeil, *Probabilistic
  sensitivity analysis using Monte Carlo simulation: a practical approach*, Medical Decision
  Making 5 (1985), 157 to 177.
* G. C. Critchfield and K. E. Willard, *Probabilistic analysis of decision trees using Monte
  Carlo simulation*, Medical Decision Making 6 (1986), 85 to 92.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace CausalInference

namespace ParameterUncertainty

variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
variable {D : Type*} [Fintype D] [Nonempty D]

/-! ### The expected value of perfect information -/

/-- The highest net benefit over the strategies at the parameter value `θ`. -/
noncomputable def bestValue (NB : D → Θ → ℝ) (θ : Θ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun d => NB d θ

/-- The expected value of perfect information `E[max_d NB d θ] - max_d E[NB d θ]`. -/
noncomputable def evpi (μ : Measure Θ) (NB : D → Θ → ℝ) : ℝ :=
  ∫ θ, bestValue NB θ ∂μ - Finset.univ.sup' Finset.univ_nonempty fun d => ∫ θ, NB d θ ∂μ

omit [MeasurableSpace Θ] in
lemma le_bestValue (NB : D → Θ → ℝ) (d : D) (θ : Θ) : NB d θ ≤ bestValue NB θ :=
  Finset.le_sup' (fun d => NB d θ) (Finset.mem_univ d)

lemma integrable_bestValue {NB : D → Θ → ℝ} (hNB : ∀ d, Integrable (NB d) μ) :
    Integrable (bestValue NB) μ := by
  have h : bestValue NB = Finset.univ.sup' Finset.univ_nonempty NB := by
    ext θ; simp [bestValue, Finset.sup'_apply]
  rw [h]
  exact Finset.sup'_induction (p := fun f => Integrable f μ) _ _
    (fun f hf g hg => Integrable.sup hf hg) fun d _ => hNB d

/-- **Perfect information has nonnegative value.** -/
theorem evpi_nonneg {NB : D → Θ → ℝ} (hNB : ∀ d, Integrable (NB d) μ) : 0 ≤ evpi μ NB := by
  rw [evpi, sub_nonneg]
  exact Finset.sup'_le _ _ fun d _ =>
    integral_mono (hNB d) (integrable_bestValue hNB) (le_bestValue NB d)

/-- **Perfect information is worthless iff one strategy is best almost surely.** The expected
value of perfect information is `0` iff some strategy `d` has the highest net benefit for
almost every parameter value. -/
theorem evpi_eq_zero_iff {NB : D → Θ → ℝ} (hNB : ∀ d, Integrable (NB d) μ) :
    evpi μ NB = 0 ↔ ∃ d, ∀ᵐ θ ∂μ, NB d θ = bestValue NB θ := by
  constructor
  · intro h
    obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := D))
      fun d => ∫ θ, NB d θ ∂μ
    refine ⟨d, ?_⟩
    rw [evpi, hd, sub_eq_zero, ← sub_eq_zero, ← integral_sub (integrable_bestValue hNB)
      (hNB d)] at h
    have h0 := (integral_eq_zero_iff_of_nonneg (fun θ => sub_nonneg.2 (le_bestValue NB d θ))
      ((integrable_bestValue hNB).sub (hNB d))).1 h
    filter_upwards [h0] with θ hθ
    simp only [Pi.zero_apply, sub_eq_zero] at hθ
    exact hθ.symm
  · rintro ⟨d, hd⟩
    refine le_antisymm ?_ (evpi_nonneg hNB)
    rw [evpi, sub_nonpos, integral_congr_ae (hd.mono fun θ h => h.symm)]
    exact Finset.le_sup' (fun d => ∫ θ, NB d θ ∂μ) (Finset.mem_univ d)

/-- The expected value of perfect information on the first parameter `a` of `θ = (a, b)`, for
independent parameters with laws `μa` and `μb`:
`E_a[max_d E_b NB d (a, b)] - max_d E NB d`. -/
noncomputable def evppiFst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μa : Measure α) (μb : Measure β) (NB : D → α × β → ℝ) : ℝ :=
  ∫ a, (Finset.univ.sup' Finset.univ_nonempty fun d => ∫ b, NB d (a, b) ∂μb) ∂μa -
    Finset.univ.sup' Finset.univ_nonempty fun d => ∫ θ, NB d θ ∂(μa.prod μb)

/-! ### A model with two fair signs -/

/-- The fair coin on `Bool`. -/
noncomputable def coin : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin := by
  constructor
  simp only [coin, smul_add, Bool.univ_eq, add_apply, smul_apply,
    MeasurableSpace.measurableSet_top, Measure.dirac_apply', mem_insert_iff, Bool.true_eq_false,
    mem_singleton_iff, or_true, indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one,
    Bool.false_eq_true, or_false]
  rw [← two_mul]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

lemma integral_coin (f : Bool → ℝ) : ∫ b, f b ∂coin = (f true + f false) / 2 := by
  rw [coin, integral_smul_measure, integral_add_measure (Integrable.of_finite)
    (Integrable.of_finite), integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]
  ring

lemma integral_coin_prod (f : Bool × Bool → ℝ) :
    ∫ θ, f θ ∂(coin.prod coin) = (f (true, true) + f (true, false) + f (false, true) +
      f (false, false)) / 4 := by
  rw [integral_prod f Integrable.of_finite]
  simp only [integral_coin]
  ring

/-- The sign `1` or `-1` of a coin outcome. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- Net benefit of the new strategy `true`, `θ₁ θ₂`, against `0` for the strategy `false`. -/
noncomputable def signNB (d : Bool) (θ : Bool × Bool) : ℝ := if d then sgn θ.1 * sgn θ.2 else 0

/-- **Perfect information on one parameter is worthless.** In the model `signNB`, knowing the
first parameter leaves the expected net benefit of the new strategy at `0`. -/
theorem evppiFst_example : evppiFst coin coin signNB = 0 := by
  unfold evppiFst
  simp only [integral_coin, integral_coin_prod, signNB, sgn]
  norm_num

/-- **Perfect information on both parameters is worth `1/2`.** -/
theorem evpi_example : evpi (coin.prod coin) signNB = 1 / 2 := by
  unfold evpi bestValue
  simp only [integral_coin_prod, signNB, sgn]
  norm_num

/-- **Swapping the parameters.** By symmetry the same holds for the second parameter: the model
`fun d θ => signNB d θ.swap` is `signNB`. -/
theorem signNB_swap (d : Bool) (θ : Bool × Bool) : signNB d θ.swap = signNB d θ := by
  simp [signNB, mul_comm]

/-! ### The most probable best strategy need not have the highest expectation -/

/-- A parameter equal to `1` with probability `9/10` and to `-20` with probability `1/10`. -/
noncomputable def skewLaw : Measure ℝ :=
  (9 / 10 : ℝ≥0∞) • Measure.dirac 1 + (1 / 10 : ℝ≥0∞) • Measure.dirac (-20)

/-- **Probability of being best against expected net benefit.** Let the new strategy have net
benefit `θ ∼ skewLaw` and the current one `0`. The new strategy is best with probability `9/10`,
yet its expected net benefit is `-11/10 < 0`. -/
theorem probBest_example :
    skewLaw.real {θ | 0 < θ} = 9 / 10 ∧ ∫ θ, θ ∂skewLaw = -11 / 10 := by
  constructor
  · have hs : MeasurableSet {θ : ℝ | 0 < θ} := measurableSet_lt measurable_const measurable_id
    rw [measureReal_def, skewLaw]
    simp [Measure.dirac_apply' _ hs, Set.indicator]
    norm_num
  · rw [skewLaw, integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · simp [ENNReal.toReal_div]
      norm_num
    · exact (integrable_dirac (by simp)).smul_measure
        (ENNReal.div_ne_top (by norm_num) (by norm_num))
    · exact (integrable_dirac (by simp)).smul_measure
        (ENNReal.div_ne_top (by norm_num) (by norm_num))

/-! ### Expectation of a nonlinear function of the parameters -/

/-- **Second order bound on the Jensen gap.** If `x ↦ M x²/2 - f x` and `x ↦ f x + M x²/2` are
convex (for twice differentiable `f` this is `|f''| ≤ M`), then
`|E f(θ) - f(E θ)| ≤ (M/2) Var θ`. -/
theorem abs_integral_comp_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θ : Ω → ℝ} (hθ : MemLp θ 2 P) {f : ℝ → ℝ} (hf : Continuous f)
    (hfi : Integrable (fun ω => f (θ ω)) P) {M : ℝ}
    (hup : ConvexOn ℝ univ fun x => M / 2 * x ^ 2 - f x)
    (hlo : ConvexOn ℝ univ fun x => f x + M / 2 * x ^ 2) :
    |∫ ω, f (θ ω) ∂P - f (∫ ω, θ ω ∂P)| ≤ M / 2 * Var[θ; P] := by
  have hsq : Integrable (fun ω => θ ω ^ 2) P := hθ.integrable_sq
  have hθi : Integrable θ P := hθ.integrable one_le_two
  have hvar : Var[θ; P] = ∫ ω, θ ω ^ 2 ∂P - (∫ ω, θ ω ∂P) ^ 2 := by
    rw [variance_eq_sub hθ]
    rfl
  have h1 := hup.map_integral_le (by fun_prop) isClosed_univ (ae_of_all _ fun _ => mem_univ _)
    hθi ((hsq.const_mul (M / 2)).sub hfi)
  have h2 := hlo.map_integral_le (by fun_prop) isClosed_univ (ae_of_all _ fun _ => mem_univ _)
    hθi (hfi.add (hsq.const_mul (M / 2)))
  rw [integral_sub (hsq.const_mul _) hfi, integral_const_mul] at h1
  rw [integral_add hfi (hsq.const_mul _), integral_const_mul] at h2
  rw [abs_le, hvar]
  constructor <;> nlinarith

/-- **Instance: the Jensen gap of `x²` is the variance.** For `f(x) = x²`, `M = 2`, and a fair
sign `θ = ±1`, `E f(θ) = 1` while `f(E θ) = 0`, within the bound `(M/2) Var θ`. -/
theorem jensen_gap_example :
    ∫ b, sgn b ^ 2 ∂coin = 1 ∧ (∫ b, sgn b ∂coin) ^ 2 = 0 ∧
      |∫ b, sgn b ^ 2 ∂coin - (∫ b, sgn b ∂coin) ^ 2| ≤ 2 / 2 * Var[sgn; coin] := by
  have hm : MemLp sgn 2 coin := MemLp.of_discrete
  refine ⟨by rw [integral_coin]; simp [sgn], by rw [integral_coin]; simp [sgn], ?_⟩
  refine abs_integral_comp_sub_le hm (f := fun x => x ^ 2) (by fun_prop) Integrable.of_finite
    ?_ ?_
  · convert convexOn_const (𝕜 := ℝ) (0 : ℝ) convex_univ using 1
    ext x; ring
  · convert (even_two.convexOn_pow (𝕜 := ℝ)).add (even_two.convexOn_pow (𝕜 := ℝ)) using 1
    ext x; simp only [Pi.add_apply]; ring

/-- **Expected value at the mean parameters.** For independent integrable parameters `θ₁`, `θ₂`,
a net benefit `a + b θ₁ + c θ₂ + e θ₁ θ₂`, linear in each parameter, has expectation equal to its
value at the means. -/
theorem integral_bilinear_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θ₁ θ₂ : Ω → ℝ} (h1 : Integrable θ₁ P) (h2 : Integrable θ₂ P)
    (hind : IndepFun θ₁ θ₂ P) (a b c e : ℝ) :
    ∫ ω, (a + b * θ₁ ω + c * θ₂ ω + e * (θ₁ ω * θ₂ ω)) ∂P =
      a + b * ∫ ω, θ₁ ω ∂P + c * ∫ ω, θ₂ ω ∂P + e * ((∫ ω, θ₁ ω ∂P) * ∫ ω, θ₂ ω ∂P) := by
  have h12 : Integrable (fun ω => θ₁ ω * θ₂ ω) P := hind.integrable_mul h1 h2
  have hA : Integrable (fun ω => a + b * θ₁ ω) P := (integrable_const a).add (h1.const_mul b)
  have hB : Integrable (fun ω => a + b * θ₁ ω + c * θ₂ ω) P := hA.add (h2.const_mul c)
  rw [integral_add (f := fun ω => a + b * θ₁ ω + c * θ₂ ω) hB (h12.const_mul e),
    integral_add (f := fun ω => a + b * θ₁ ω) hA (h2.const_mul c),
    integral_add (integrable_const a) (h1.const_mul b), integral_const, integral_const_mul,
    integral_const_mul, integral_const_mul,
    hind.integral_fun_mul_eq_mul_integral h1.aestronglyMeasurable h2.aestronglyMeasurable]
  simp

/-- **Instance.** Two independent fair signs: `E[1 + θ₁ + θ₂ + θ₁ θ₂] = 1`. -/
theorem integral_bilinear_example :
    ∫ θ, (1 + 1 * sgn θ.1 + 1 * sgn θ.2 + 1 * (sgn θ.1 * sgn θ.2)) ∂(coin.prod coin) = 1 := by
  rw [integral_bilinear_of_indepFun (P := coin.prod coin) (θ₁ := fun θ => sgn θ.1)
    (θ₂ := fun θ => sgn θ.2) Integrable.of_finite Integrable.of_finite
    (indepFun_prod (X := sgn) (Y := sgn) (by fun_prop) (by fun_prop))]
  simp [integral_coin_prod, sgn]

/-! ### Monte Carlo frequency of the best strategy -/

omit [Fintype D] [Nonempty D] in
/-- **Monte Carlo estimate of the probability of being best.** For i.i.d. parameter draws
`θ₀, θ₁, …`, the fraction of draws in which strategy `d` beats strategy `d'` converges almost
surely to `P(NB d θ > NB d' θ)`. -/
theorem tendsto_ae_frequency_best {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Θ} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {NB : D → Θ → ℝ}
    (hNB : ∀ d, Measurable (NB d)) (d d' : D) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n,
        {θ | NB d' θ < NB d θ}.indicator (fun _ => (1 : ℝ)) (X i ω)) / n) atTop
      (𝓝 (P.real {ω | NB d' (X 0 ω) < NB d (X 0 ω)})) := by
  set A : Set Θ := {θ | NB d' θ < NB d θ} with hA
  have hAm : MeasurableSet A := measurableSet_lt (hNB d') (hNB d)
  have hg : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hAm
  have h := strong_law_ae_real (fun i ω => A.indicator (fun _ => (1 : ℝ)) (X i ω))
    ((integrable_const (1 : ℝ)).indicator (hAm.preimage (hX 0)) |>.congr (ae_of_all _ fun ω => by
      simp [Set.indicator]))
    (fun i j hij => (hind.indepFun hij).comp hg hg) (fun i => (hident i).comp hg)
  have hmean : ∫ ω, A.indicator (fun _ => (1 : ℝ)) (X 0 ω) ∂P =
      P.real {ω | NB d' (X 0 ω) < NB d (X 0 ω)} := by
    have : (fun ω => A.indicator (fun _ => (1 : ℝ)) (X 0 ω)) = (X 0 ⁻¹' A).indicator 1 := by
      ext ω; simp [Set.indicator]
    rw [this, integral_indicator_one (hAm.preimage (hX 0))]
    rfl
  rw [hmean] at h
  exact h

end ParameterUncertainty

end CausalInference
