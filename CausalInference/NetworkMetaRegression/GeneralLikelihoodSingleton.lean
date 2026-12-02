/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.GeneralLikelihoodInstances

/-!
# The singleton formula of the event count from the Bernoulli sum law

For a measurable event probability `q(x) ∈ [0, 1]`, a covariate law `F` and `n` independent
patients with pairs of law `F ⊗ eventKernel q`, the number of events takes the value `s` with
probability `(n choose s) θ^s (1 - θ)^(n - s)`, `θ = ∫ q dF`. Here this is derived from the law
of the sum of Bernoulli outcomes (`map_sum_pi_compProd_bernoulli`): reading the binary outcome
through `true ↦ 1`, `false ↦ 0` turns `eventKernel q` into `bernoulliKernel q`
(`map_eventKernel_eq_bernoulliKernel`), the pairs into pairs of law `F ⊗ bernoulliKernel q`, and
the number of events into the sum of the outcomes, whose law is `Bin(n, θ)`.

## Main results

* `map_card_pi_compProd_eventKernel_eq_map_sum`: the number of events under
  `F ⊗ eventKernel q` has the law of the sum `∑ Yᵢ` under `F ⊗ bernoulliKernel q`.
* `map_card_pi_compProd_eventKernel_singleton`: the singleton formula, with the mass
  `binomialMass` and, equivalently, `binomialDensity`.
* `map_card_singleton_clamped`: three patients with the covariate equally likely `0` or `1` and
  event probabilities `1/4` and `3/4`: two events have probability `3/8`.

## References

* D. M. Phillippo, S. Dias, A. E. Ades, M. Belger, A. Brnabic, A. Schacht, D. Saure, Z. Kadziola
  and N. J. Welton, *Multilevel network meta-regression for population-adjusted treatment
  comparisons*, Journal of the Royal Statistical Society Series A 183 (2020).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaRegression

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The indicator `true ↦ 1`, `false ↦ 0` of an event. -/
def eventIndicator (b : Bool) : ℕ := if b then 1 else 0

/-- **The number of events is the sum of the indicators.** Under `n` independent pairs of law
`F ⊗ eventKernel q`, the number of events has the law of the sum `∑ Yᵢ` of `n` independent pairs
of law `F ⊗ bernoulliKernel q`. -/
theorem map_card_pi_compProd_eventKernel_eq_map_sum (F : Measure 𝒳) [IsProbabilityMeasure F]
    {q : 𝒳 → ℝ} (hq : Measurable q) (h01 : ∀ x, q x ∈ I) (n : ℕ) :
    haveI := isMarkovKernel_eventKernel hq (fun x => (h01 x).1) (fun x => (h01 x).2)
    (Measure.pi fun _ : Fin n => F ⊗ₘ eventKernel q).map
        (fun z => (Finset.univ.filter fun i => (z i).2 = true).card) =
      (Measure.pi fun _ : Fin n => F ⊗ₘ bernoulliKernel q hq h01).map
        (fun w => ∑ i, (w i).2) := by
  have := isMarkovKernel_eventKernel hq (fun x => (h01 x).1) (fun x => (h01 x).2)
  have hι : Measurable eventIndicator := measurable_of_countable _
  have hk : (eventKernel q).map eventIndicator = bernoulliKernel q hq h01 := by
    ext1 x
    rw [Kernel.map_apply _ hι]
    exact map_eventKernel_eq_bernoulliKernel hq h01 x
  have hcomp : F ⊗ₘ bernoulliKernel q hq h01 =
      (F ⊗ₘ eventKernel q).map (Prod.map id eventIndicator) := by
    rw [← hk, Measure.compProd_map hι]
  have hpi : (Measure.pi fun _ : Fin n => F ⊗ₘ eventKernel q).map
      (fun z i => Prod.map id eventIndicator (z i)) =
      Measure.pi fun _ : Fin n => F ⊗ₘ bernoulliKernel q hq h01 := by
    rw [Measure.pi_map_pi (fun _ => (measurable_id.prodMap hι).aemeasurable)]
    exact congrArg Measure.pi (funext fun _ => hcomp.symm)
  have hcount : (fun z : Fin n → 𝒳 × Bool =>
      (Finset.univ.filter fun i => (z i).2 = true).card) =
      (fun w : Fin n → 𝒳 × ℕ => ∑ i, (w i).2) ∘
        (fun z i => Prod.map id eventIndicator (z i)) := by
    funext z
    rw [Finset.card_filter]
    rfl
  have hmeas : Measurable fun (z : Fin n → 𝒳 × Bool) i => Prod.map id eventIndicator (z i) :=
    measurable_pi_iff.2 fun i => (measurable_id.prodMap hι).comp (measurable_pi_apply i)
  rw [hcount, ← Measure.map_map (by fun_prop) hmeas, hpi]

/-- **The singleton formula from the Bernoulli sum law.** For a measurable event probability
`q(x) ∈ [0, 1]` and `n` independent pairs of law `F ⊗ eventKernel q`, the number of events
equals `s` with probability `(n choose s) θ^s (1 - θ)^(n - s)` (`binomialMass`, equal to
`binomialDensity` at natural counts), `θ = ∫ q dF`. -/
theorem map_card_pi_compProd_eventKernel_singleton (F : Measure 𝒳) [IsProbabilityMeasure F]
    {q : 𝒳 → ℝ} (hq : Measurable q) (h01 : ∀ x, q x ∈ I) (n s : ℕ) :
    haveI := isMarkovKernel_eventKernel hq (fun x => (h01 x).1) (fun x => (h01 x).2)
    (Measure.pi fun _ : Fin n => F ⊗ₘ eventKernel q).map
        (fun z => (Finset.univ.filter fun i => (z i).2 = true).card) {s} =
      ENNReal.ofReal (binomialMass n (∫ x, q x ∂F) s) ∧
    (Measure.pi fun _ : Fin n => F ⊗ₘ eventKernel q).map
        (fun z => (Finset.univ.filter fun i => (z i).2 = true).card) {s} =
      ENNReal.ofReal (binomialDensity n (∫ x, q x ∂F) s) := by
  have := isMarkovKernel_eventKernel hq (fun x => (h01 x).1) (fun x => (h01 x).2)
  have h : (Measure.pi fun _ : Fin n => F ⊗ₘ eventKernel q).map
      (fun z => (Finset.univ.filter fun i => (z i).2 = true).card) {s} =
      ENNReal.ofReal (binomialMass n (∫ x, q x ∂F) s) := by
    rw [map_card_pi_compProd_eventKernel_eq_map_sum F hq h01 n,
      (map_sum_pi_compProd_bernoulli F hq h01 n).2, binomial_singleton, binomialMass]
  exact ⟨h, by rw [h, binomialMass_eq_binomialDensity]⟩

/-! ### A numeric instance -/

/-- The event probability `(1 + 2 clamp(x, 0, 1)) / 4`: `1/4` at the covariate `0` and `3/4` at
the covariate `1`. -/
noncomputable def clampedEventProb (x : Fin 1 → ℝ) : ℝ := (1 + 2 * max 0 (min (x 0) 1)) / 4

theorem measurable_clampedEventProb : Measurable clampedEventProb := by
  unfold clampedEventProb
  fun_prop

theorem clampedEventProb_mem (x : Fin 1 → ℝ) : clampedEventProb x ∈ I := by
  unfold clampedEventProb
  have h0 : 0 ≤ max 0 (min (x 0) 1) := le_max_left _ _
  have h1 : max 0 (min (x 0) 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  constructor <;> linarith

/-- **Two events among three patients.** With the covariate equally likely `0` or `1`
(`halfLaw`) and the event probabilities `1/4` and `3/4`, the integrated event probability is
`1/2`, and the number of events among three independent patients equals `2` with probability
`3 (1/2)² (1/2) = 3/8`. -/
theorem map_card_singleton_clamped :
    haveI := isMarkovKernel_eventKernel measurable_clampedEventProb
      (fun x => (clampedEventProb_mem x).1) (fun x => (clampedEventProb_mem x).2)
    (Measure.pi fun _ : Fin 3 => halfLaw ⊗ₘ eventKernel clampedEventProb).map
        (fun z => (Finset.univ.filter fun i => (z i).2 = true).card) {2} =
      ENNReal.ofReal (3 / 8) := by
  rw [(map_card_pi_compProd_eventKernel_singleton halfLaw measurable_clampedEventProb
    clampedEventProb_mem 3 2).1, halfLaw, integral_twoAtomLaw (by norm_num) (by norm_num)]
  norm_num [clampedEventProb, binomialMass, Nat.choose]

end NetworkMetaRegression

end CausalInference
