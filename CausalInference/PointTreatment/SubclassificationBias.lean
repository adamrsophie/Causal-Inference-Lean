/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Measures.EffectMeasures
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Adjustment by subclassification

Two populations are compared on a response `y` whose regression on a covariate `x` is
`yⱼ = αⱼ + u(x) + e`. The range of `x` is split into subclasses `i`; within subclass `i` the
mean of `u(x)` is `ū₁ᵢ` in population 1 and `ū₂ᵢ` in population 2. Averaging the subclass
differences of the response means with weights `wᵢ` estimates `α₂ - α₁` with the remaining bias
`∑ wᵢ (ū₂ᵢ - ū₁ᵢ)` (Cochran, 1968, equation (3.3)); the proportion of the initial bias
`ū₂ - ū₁` removed is `1 - ∑ wᵢ (ū₂ᵢ - ū₁ᵢ) / (ū₂ - ū₁)` (equation (3.4)). Averaging with
weights summing to one is standardization (`EffectMeasure.standardizedRisk`).

## Main definitions

* `remainingBias w u₁ u₂`: `∑ wᵢ (u₂ᵢ - u₁ᵢ)`.
* `biasReduction w u₁ u₂ U₁ U₂`: `1 - remainingBias w u₁ u₂ / (U₂ - U₁)`.
* `betweenMoment P A`: `∑ Aᵢ² / Pᵢ`, the second moment of the subclass means `Mᵢ = Aᵢ / Pᵢ`
  weighted by the subclass proportions `Pᵢ`, from the first moments `Aᵢ = Pᵢ Mᵢ`.
* `uniformMean a b`: the mean of the uniform law on `[a, b]`, as an integral.
* `uniformStratumMean k c j`: the mean of `x` in the subclass `j` of `k` equal subclasses of
  `[0, 1]` (the outer two extended to infinity) when `x` is uniform on `[c, c + 1]`.

## Main results

* `sum_mul_adjusted_sub`: the adjusted difference of means is `(α₂ - α₁)` plus the remaining
  bias; `remainingBias_eq_sub_standardizedRisk`, `abs_remainingBias_le`: it is a difference of
  standardized means, bounded by the largest subclass difference.
* `biasReduction_affine`: with a linear regression the proportion of bias removed in `y` equals
  the proportion removed in `x`.
* `sum_within_add_between`, `one_sub_within_eq`: the decomposition of the variance into the
  within and between subclass parts (equation (6.4)).
* `betweenMoment_le_of_refines`: refining the subclasses can only increase the between subclass
  part, so it can only decrease the within subclass variance.
* `uniform_remainingBias`, `uniform_biasReduction`: for `x` uniform on `[0, 1]` against
  `[θ, 1 + θ]` with `0 < θ < 1 / k` and `k` equal subclasses, the remaining bias is exactly
  `θ / k`, so the proportion removed is `1 - 1 / k`.
* `uniform_within_variance`, `uniform_varianceReduction`: the proportion of the variance of `x`
  removed by the same subclasses is `1 - 1 / k²`, which tends to `1`.
* `uniform_biasReduction_lt_varianceReduction`: for `k ≥ 2` the two proportions differ, so the
  equality of the reductions in bias and in variance found for the normal law does not extend to
  the uniform law.

## References

* W. G. Cochran, The effectiveness of adjustment by subclassification in removing bias in
  observational studies, *Biometrics* 24 (1968) 295 to 313.
-/

@[expose] public section

namespace CausalInference

namespace Subclassification

open Finset EffectMeasure

variable {I : Type*} [Fintype I]

/-- The bias remaining after adjustment by subclassification: `∑ wᵢ (u₂ᵢ - u₁ᵢ)`. -/
def remainingBias (w u₁ u₂ : I → ℝ) : ℝ := ∑ i, w i * (u₂ i - u₁ i)

/-- The proportion of the initial bias `U₂ - U₁` removed by the adjustment. -/
noncomputable def biasReduction (w u₁ u₂ : I → ℝ) (U₁ U₂ : ℝ) : ℝ :=
  1 - remainingBias w u₁ u₂ / (U₂ - U₁)

/-- **The adjusted difference.** With subclass response means `αⱼ + ūⱼᵢ` and weights summing to
one, the weighted difference of the subclass means is `α₂ - α₁` plus the remaining bias. -/
theorem sum_mul_adjusted_sub {w : I → ℝ} (hw : ∑ i, w i = 1) (α₁ α₂ : ℝ) (u₁ u₂ : I → ℝ) :
    ∑ i, w i * ((α₂ + u₂ i) - (α₁ + u₁ i)) = (α₂ - α₁) + remainingBias w u₁ u₂ := by
  have h : ∑ i, w i * (α₂ - α₁) = α₂ - α₁ := by rw [← Finset.sum_mul, hw, one_mul]
  rw [remainingBias, ← h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Subclassification is standardization**: the remaining bias is the difference of the two
populations' subclass means standardized to the weights `w`. -/
theorem remainingBias_eq_sub_standardizedRisk (w u₁ u₂ : I → ℝ) :
    remainingBias w u₁ u₂ = standardizedRisk w u₂ - standardizedRisk w u₁ := by
  simp only [remainingBias, standardizedRisk, ← Finset.sum_sub_distrib, mul_sub]

/-- With weights forming a probability vector, the remaining bias is at most the largest
subclass difference in absolute value. -/
theorem abs_remainingBias_le {w u₁ u₂ : I → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    {δ : ℝ} (hδ : ∀ i, |u₂ i - u₁ i| ≤ δ) : |remainingBias w u₁ u₂| ≤ δ := by
  have h := standardizedRisk_mem_Icc (r := fun i => u₂ i - u₁ i) (m := -δ) (M := δ) hw0 hw
    fun i => abs_le.1 (hδ i)
  rw [abs_le]
  exact h

/-- **With a linear regression the reductions in `y` and in `x` agree.** If the subclass and
overall means of `u` are `a + b` times those of `x`, with `b ≠ 0`, the proportion of the
initial bias removed is the same for `u` (hence for `y`) and for `x`. -/
theorem biasReduction_affine (w M₁ M₂ : I → ℝ) (X₁ X₂ a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    biasReduction w (fun i => a + b * M₁ i) (fun i => a + b * M₂ i) (a + b * X₁) (a + b * X₂) =
      biasReduction w M₁ M₂ X₁ X₂ := by
  have e : remainingBias w (fun i => a + b * M₁ i) (fun i => a + b * M₂ i) =
      b * remainingBias w M₁ M₂ := by
    simp only [remainingBias, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [biasReduction, biasReduction, e, show a + b * X₂ - (a + b * X₁) = b * (X₂ - X₁) by ring,
    mul_div_mul_left _ _ hb]

/-! ### Variance within and between subclasses -/

/-- The second moment of the subclass means: `∑ Aᵢ² / Pᵢ = ∑ Pᵢ Mᵢ²` with `Mᵢ = Aᵢ / Pᵢ`. -/
noncomputable def betweenMoment (P A : I → ℝ) : ℝ := ∑ i, A i ^ 2 / P i

/-- **Within plus between.** With subclass proportions `Pᵢ ≠ 0`, first moments `Aᵢ = Pᵢ Mᵢ`
and second moments `Sᵢ`, the within subclass variances `σᵢ² = Sᵢ / Pᵢ - Mᵢ²` satisfy
`∑ Pᵢ σᵢ² + ∑ Pᵢ Mᵢ² = ∑ Sᵢ`. -/
theorem sum_within_add_between {P A S : I → ℝ} (hP : ∀ i, P i ≠ 0) :
    ∑ i, P i * (S i / P i - (A i / P i) ^ 2) + betweenMoment P A = ∑ i, S i := by
  rw [betweenMoment, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp [hP i]
  ring

/-- **The proportion of the variance removed** (equation (6.4)): if the subclass second moments
add up to `σ² + μ²` and the first moments to `μ`, with `σ² ≠ 0`, then
`1 - ∑ Pᵢ σᵢ² / σ² = (∑ Pᵢ Mᵢ² - μ²) / σ²`. -/
theorem one_sub_within_eq {P A S : I → ℝ} (hP : ∀ i, P i ≠ 0) {μ σ2 : ℝ} (hσ : σ2 ≠ 0)
    (hS : ∑ i, S i = σ2 + μ ^ 2) :
    1 - (∑ i, P i * (S i / P i - (A i / P i) ^ 2)) / σ2 = (betweenMoment P A - μ ^ 2) / σ2 := by
  have h := sum_within_add_between (A := A) (S := S) hP
  rw [hS] at h
  rw [show ∑ i, P i * (S i / P i - (A i / P i) ^ 2) = σ2 + μ ^ 2 - betweenMoment P A by
    linarith]
  field_simp
  ring

/-- **Refinement can only help.** If the subclasses `j` of a coarser classification are unions
of the finer subclasses `i` (through `r : I → J`), with proportions and first moments added up,
the between subclass moment of the coarser classification is at most that of the finer. -/
theorem betweenMoment_le_of_refines {J : Type*} [Fintype J] [DecidableEq J] (r : I → J)
    {P A : I → ℝ} (hP : ∀ i, 0 < P i) :
    betweenMoment (fun j => ∑ i with r i = j, P i) (fun j => ∑ i with r i = j, A i) ≤
      betweenMoment P A := by
  rw [betweenMoment, betweenMoment, ← Finset.sum_fiberwise_of_maps_to (g := r)
    (fun i _ => Finset.mem_univ (r i))]
  refine Finset.sum_le_sum fun j _ => ?_
  exact Finset.sq_sum_div_le_sum_sq_div _ _ fun i _ => hP i

/-! ### The uniform law -/

/-- The mean of the uniform law on `[a, b]`. -/
noncomputable def uniformMean (a b : ℝ) : ℝ := (∫ x in a..b, x) / (b - a)

theorem uniformMean_eq {a b : ℝ} (h : a < b) : uniformMean a b = (a + b) / 2 := by
  rw [uniformMean, integral_id]
  field_simp [sub_ne_zero.2 h.ne']
  ring

/-- The variance of the uniform law on `[a, b]`, as an integral. -/
noncomputable def uniformVariance (a b : ℝ) : ℝ :=
  (∫ x in a..b, x ^ 2) / (b - a) - uniformMean a b ^ 2

theorem uniformVariance_eq {a b : ℝ} (h : a < b) : uniformVariance a b = (b - a) ^ 2 / 12 := by
  rw [uniformVariance, uniformMean_eq h, integral_pow]
  field_simp [sub_ne_zero.2 h.ne']
  ring

/-- The lower end of the part of subclass `j` (of `k` equal subclasses of `[0, 1]`, the first
extended to `-∞`) inside `[c, c + 1]`. -/
noncomputable def uniformStratumLo (k : ℕ) (c : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then c else max (j / k) c

/-- The upper end of the part of subclass `j` (the last extended to `∞`) inside `[c, c + 1]`. -/
noncomputable def uniformStratumHi (k : ℕ) (c : ℝ) (j : ℕ) : ℝ :=
  if j = k - 1 then c + 1 else min ((j + 1) / k) (c + 1)

/-- The mean of `x` in subclass `j` when `x` is uniform on `[c, c + 1]`. -/
noncomputable def uniformStratumMean (k : ℕ) (c : ℝ) (j : ℕ) : ℝ :=
  uniformMean (uniformStratumLo k c j) (uniformStratumHi k c j)

/-- Population 1 (uniform on `[0, 1]`) fills subclass `j` with `[j / k, (j + 1) / k]`. -/
theorem uniformStratum_zero {k j : ℕ} (hj : j < k) :
    uniformStratumLo k 0 j = j / k ∧ uniformStratumHi k 0 j = (j + 1) / k := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt hj)
  have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
  constructor
  · unfold uniformStratumLo
    split_ifs with h
    · simp [h]
    · exact max_eq_left (by positivity)
  · unfold uniformStratumHi
    split_ifs with h
    · have : (j : ℝ) + 1 = k := by
        have := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1
          (Nat.zero_lt_of_lt hj)))
        rw [← h] at this; exact_mod_cast this
      rw [this, div_self hk.ne']; ring
    · exact min_eq_left (by rw [div_le_iff₀ hk]; linarith)

/-- **The subclass mean differences under a small shift.** For `k ≥ 2` and `0 < θ < 1 / k`, the
subclass means of `x` uniform on `[θ, 1 + θ]` and on `[0, 1]` differ by `θ / 2` in the first and
the last subclass and agree in the others. -/
theorem uniformStratumMean_sub {k : ℕ} (hk : 2 ≤ k) {θ : ℝ} (hθ : 0 < θ) (hθk : θ < 1 / k)
    {j : ℕ} (hj : j < k) :
    uniformStratumMean k θ j - uniformStratumMean k 0 j =
      (if j = 0 then θ / 2 else 0) + (if j = k - 1 then θ / 2 else 0) := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨h0lo, h0hi⟩ := uniformStratum_zero hj
  have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
  have hθ1 : θ * k ≤ 1 := by rw [lt_div_iff₀ hk0] at hθk; exact hθk.le
  have hlo : uniformStratumLo k θ j = if j = 0 then θ else j / k := by
    unfold uniformStratumLo
    split_ifs with h
    · rfl
    · refine max_eq_left ?_
      have : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      rw [le_div_iff₀ hk0]; nlinarith
  have hhi : uniformStratumHi k θ j = if j = k - 1 then θ + 1 else (j + 1) / k := by
    unfold uniformStratumHi
    split_ifs with h
    · rfl
    · refine min_eq_left ?_
      have : (j : ℝ) + 2 ≤ k := by
        have : j + 2 ≤ k := by omega
        exact_mod_cast this
      rw [div_le_iff₀ hk0]; nlinarith
  have hne : j = 0 → j ≠ k - 1 := by omega
  unfold uniformStratumMean
  rw [hlo, hhi, h0lo, h0hi]
  have hpos : (j : ℝ) / k < (j + 1) / k := by gcongr; linarith
  split_ifs with ha hb hb
  · exact absurd hb (hne ha)
  · subst ha
    simp only [Nat.cast_zero, zero_div, zero_add]
    rw [uniformMean_eq hθk, uniformMean_eq (by positivity)]
    ring
  · rw [uniformMean_eq (by rw [div_lt_iff₀ hk0]; nlinarith), uniformMean_eq hpos]
    have : (j : ℝ) + 1 = k := by
      have := Nat.sub_add_cancel (show 1 ≤ k by omega)
      rw [← hb] at this; exact_mod_cast this
    rw [this, div_self hk0.ne']
    ring
  · rw [uniformMean_eq hpos]
    ring

/-- **The uniform law: remaining bias.** With `k ≥ 2` equal subclasses of `[0, 1]`, equal
weights `1 / k` and a shift `0 < θ < 1 / k`, the remaining bias is exactly `θ / k`. -/
theorem uniform_remainingBias {k : ℕ} (hk : 2 ≤ k) {θ : ℝ} (hθ : 0 < θ) (hθk : θ < 1 / k) :
    remainingBias (fun _ : Fin k => (1 : ℝ) / k) (fun j => uniformStratumMean k 0 j)
      (fun j => uniformStratumMean k θ j) = θ / k := by
  rw [remainingBias]
  simp_rw [uniformStratumMean_sub hk hθ hθk (Fin.is_lt _), mul_add, Finset.sum_add_distrib]
  have h0 : ∑ j : Fin k, 1 / (k : ℝ) * (if (j : ℕ) = 0 then θ / 2 else 0) = 1 / k * (θ / 2) := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
      simp [this]
    · simp
  have h1 : ∑ j : Fin k, 1 / (k : ℝ) * (if (j : ℕ) = k - 1 then θ / 2 else 0) =
      1 / k * (θ / 2) := by
    rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ k - 1 := fun h => hb (Fin.ext h)
      simp [this]
    · simp
  rw [h0, h1]
  ring

/-- **The uniform law: proportion of bias removed.** The initial bias is `θ`, so the proportion
removed is `1 - 1 / k`. -/
theorem uniform_biasReduction {k : ℕ} (hk : 2 ≤ k) {θ : ℝ} (hθ : 0 < θ) (hθk : θ < 1 / k) :
    biasReduction (fun _ : Fin k => (1 : ℝ) / k) (fun j => uniformStratumMean k 0 j)
      (fun j => uniformStratumMean k θ j) (uniformMean 0 1) (uniformMean θ (1 + θ)) =
      1 - 1 / k := by
  rw [biasReduction, uniform_remainingBias hk hθ hθk, uniformMean_eq one_pos,
    uniformMean_eq (by linarith)]
  rw [show (θ + (1 + θ)) / 2 - (0 + 1) / 2 = θ by ring, div_right_comm, div_self hθ.ne']

/-- **The uniform law: within subclass variance.** Each of the `k` equal subclasses of `[0, 1]`
has within subclass variance `1 / (12 k²)`, against the total `1 / 12`. -/
theorem uniform_within_variance {k : ℕ} (hk : 0 < k) (j : ℕ) :
    uniformVariance (j / k) ((j + 1) / k) = 1 / (12 * k ^ 2) ∧ uniformVariance 0 1 = 1 / 12 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  constructor
  · rw [uniformVariance_eq (by gcongr; linarith)]
    field_simp
    ring
  · rw [uniformVariance_eq one_pos]
    norm_num

/-- **The uniform law: proportion of variance removed.** With proportions `1 / k`, the within
subclass variance is `1 / k²` of the total, so the proportion removed is `1 - 1 / k²`; it
increases to `1`. -/
theorem uniform_varianceReduction {k : ℕ} (hk : 0 < k) :
    1 - (∑ j : Fin k, 1 / (k : ℝ) * uniformVariance (j / k) ((j + 1) / k)) /
        uniformVariance 0 1 = 1 - 1 / k ^ 2 ∧
      Filter.Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1) ^ 2) Filter.atTop (nhds 1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  constructor
  · simp_rw [fun j : Fin k => (uniform_within_variance hk j).1, (uniform_within_variance hk 0).2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · have h : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) Filter.atTop (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      simpa [one_div, inv_pow, zero_pow two_ne_zero] using this
    simpa using h.const_sub 1

/-- **Bias and variance reductions differ for the uniform law**: `1 - 1 / k < 1 - 1 / k²` for
`k ≥ 2`. -/
theorem uniform_biasReduction_lt_varianceReduction {k : ℕ} (hk : 2 ≤ k) :
    1 - 1 / (k : ℝ) < 1 - 1 / k ^ 2 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have : 1 / (k : ℝ) ^ 2 < 1 / k := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

end Subclassification

end CausalInference
