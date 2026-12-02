/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.RestrictedLikelihoodUnimodal
public import CausalInference.MetaAnalysis.RestrictedLikelihoodTieBounds

/-!
# The derivative of the restricted score and its bounds

For within study variances `vᵢ` and the between study variance `t`, write `wᵢ = 1 / (vᵢ + t)`,
`θ̂` the inverse variance weighted estimate with these weights and `rᵢ = yᵢ - θ̂`. The restricted
score is `ℓ_R'(t) = ½ (R - c)` (`restrictedScore_eq_residualSqSum`) with

* `R = ∑ wᵢ² rᵢ²` (`residualSqSum`),
* `c = ∑ wᵢ - ∑ wᵢ² / ∑ wᵢ` (`cochranQSlope`).

**Derivatives.** With `dwᵢ/dt = -wᵢ²` (`hasDerivAt_ivWeight_add`,
`hasDerivAt_sum_ivWeight_pow_mul`):

* `R' = -2 C`, `C = ∑ wᵢ³ rᵢ² - (∑ wᵢ² rᵢ)² / ∑ wᵢ` (`residualCubeForm`,
  `hasDerivAt_residualSqSum`);
* `c' = -T`, `T = ∑ wᵢ² - 2 ∑ wᵢ³ / ∑ wᵢ + (∑ wᵢ²)² / (∑ wᵢ)²` (`slopeTraceSq`,
  `hasDerivAt_cochranQSlope`);
* hence `ℓ_R''(t) = ½ T - C` (`hasDerivAt_restrictedScore`).

**Bounds at fixed variances `sᵢ ∈ [s₋, s₊]`, `s₋ > 0`.**

* `R ≤ s₊ C` (`residualSqSum_le_mul_residualCubeForm`): `eᵢ = wᵢ rᵢ` has `∑ eᵢ = 0`, so
  `∑ wᵢ eᵢ = ∑ (wᵢ - 1/s₊) eᵢ`, and Cauchy and Schwarz give `(∑ wᵢ eᵢ)² ≤ ∑ wᵢ · ∑ (wᵢ - 1/s₊) eᵢ²`.
* `s₋ T ≤ c` (`mul_slopeTraceSq_le`): `T = ∑ wᵢ² βᵢ` and `c = ∑ wᵢ βᵢ` with
  `βᵢ = 1 - 2 wᵢ / ∑ wⱼ + ∑ wⱼ² / (∑ wⱼ)² ≥ (1 - wᵢ / ∑ wⱼ)² ≥ 0`.
* `k - 1 ≤ s₊ c` (`card_sub_one_le_mul_cochranQSlope`), `C ≥ 0`, `T ≥ 0`.
* **The key bound** (`scaledRestrictedScore_deriv_bound`):
  `s₋ (2 s₊ · ½ (R - c) + s₊² (½ T - C)) ≤ s₊ c (s₊ / 2 - s₋)`. At `s = v + t` the left side is
  `s₋` times the derivative of `(v₊ + t)² ℓ_R'(t)`; it is negative when `s₊ < 2 s₋`.

**Monotonicity.** `R` and `c` are nonincreasing in `t ≥ 0` (`antitoneOn_residualSqSum`,
`antitoneOn_cochranQSlope`), and `R` is quadratic in the data (`residualSqSum_smul`).

## Main definitions

* `residualSqSum`, `residualCubeForm`, `slopeTraceSq`.

## Main results

* `hasDerivAt_residualSqSum`, `hasDerivAt_cochranQSlope`, `hasDerivAt_restrictedScore`.
* `residualSqSum_le_mul_residualCubeForm`, `mul_slopeTraceSq_le`,
  `card_sub_one_le_mul_cochranQSlope`, `scaledRestrictedScore_deriv_bound`.
* `antitoneOn_residualSqSum`, `antitoneOn_cochranQSlope`.

## References

* H. D. Patterson and R. Thompson, *Recovery of inter-block information when block sizes are
  unequal*, Biometrika 58 (1971).
-/

@[expose] public section

namespace CausalInference

namespace MetaAnalysis

open Finset PopulationAdjustment

variable {ι : Type*} [Fintype ι]

/-! ### The three sums -/

/-- The weighted sum of squared residuals `R = ∑ wᵢ² (yᵢ - θ̂)²`, `wᵢ = 1 / sᵢ`, `θ̂` the inverse
variance weighted estimate. The restricted score is `½ (R - c)` at the shifted variances. -/
noncomputable def residualSqSum (s y : ι → ℝ) : ℝ :=
  ∑ i, ivWeight s i ^ 2 * (y i - ivwEstimate s y) ^ 2

/-- The form `∑ wᵢ³ rᵢ² - (∑ wᵢ² rᵢ)² / ∑ wᵢ`, `rᵢ = yᵢ - θ̂`, `wᵢ = 1 / sᵢ`: the weighted sum of
squares of `eᵢ = wᵢ rᵢ` about their `w`-weighted mean. -/
noncomputable def residualCubeForm (s y : ι → ℝ) : ℝ :=
  ∑ i, ivWeight s i ^ 3 * (y i - ivwEstimate s y) ^ 2 -
    (∑ i, ivWeight s i ^ 2 * (y i - ivwEstimate s y)) ^ 2 / ∑ i, ivWeight s i

/-- The sum `∑ wᵢ² - 2 ∑ wᵢ³ / ∑ wᵢ + (∑ wᵢ²)² / (∑ wᵢ)²`, `wᵢ = 1 / sᵢ`: minus the derivative of
the slope `c = ∑ wᵢ - ∑ wᵢ² / ∑ wᵢ` in the between study variance. -/
noncomputable def slopeTraceSq (s : ι → ℝ) : ℝ :=
  ∑ i, ivWeight s i ^ 2 - 2 * (∑ i, ivWeight s i ^ 3) / ∑ i, ivWeight s i +
    (∑ i, ivWeight s i ^ 2) ^ 2 / (∑ i, ivWeight s i) ^ 2

/-- The restricted score is `½ (R - c)` at the shifted variances. -/
theorem restrictedScore_eq_residualSqSum (v y : ι → ℝ) (t : ℝ) :
    restrictedScore v y t =
      1 / 2 * (residualSqSum (fun i => v i + t) y - cochranQSlope fun i => v i + t) := rfl

/-- `R` is quadratic in the data: `R(s; c y) = c² R(s; y)`. -/
theorem residualSqSum_smul (s y : ι → ℝ) (c : ℝ) :
    residualSqSum s (c • y) = c ^ 2 * residualSqSum s y := by
  rw [residualSqSum, residualSqSum, ivwEstimate_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-! ### Derivatives in the between study variance -/

omit [Fintype ι] in
/-- `d/dt (1 / (vᵢ + t)) = -(1 / (vᵢ + t))²`. -/
theorem hasDerivAt_ivWeight_add {v : ι → ℝ} {t : ℝ} (ht : ∀ i, 0 < v i + t) (i : ι) :
    HasDerivAt (fun u => ivWeight (fun i => v i + u) i)
      (-(ivWeight (fun i => v i + t) i ^ 2)) t := by
  have := ((hasDerivAt_id t).const_add (v i)).inv (ht i).ne'
  have he : (fun u => ivWeight (fun i => v i + u) i) = fun u => (v i + id u)⁻¹ := by
    funext u; simp [ivWeight]
  rw [he]
  convert this using 1
  simp only [ivWeight, id]
  field_simp

/-- **Power sums of the weights**: `d/dt ∑ wᵢ(t)ᵖ cᵢ = -p ∑ wᵢ(t)ᵖ⁺¹ cᵢ`. -/
theorem hasDerivAt_sum_ivWeight_pow_mul {v : ι → ℝ} {t : ℝ} (ht : ∀ i, 0 < v i + t) (p : ℕ)
    (c : ι → ℝ) :
    HasDerivAt (fun u => ∑ i, ivWeight (fun i => v i + u) i ^ p * c i)
      (-(p : ℝ) * ∑ i, ivWeight (fun i => v i + t) i ^ (p + 1) * c i) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((hasDerivAt_ivWeight_add ht i).pow p).mul_const (c i)
  convert h using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases p with _ | p
  · simp
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

/-- **The derivative of `R`**: wherever all `vᵢ + t > 0`,
`d/dt ∑ wᵢ² (yᵢ - θ̂)² = -2 (∑ wᵢ³ rᵢ² - (∑ wᵢ² rᵢ)² / ∑ wᵢ)`. -/
theorem hasDerivAt_residualSqSum [Nonempty ι] {v : ι → ℝ} (y : ι → ℝ) {t : ℝ}
    (ht : ∀ i, 0 < v i + t) :
    HasDerivAt (fun u => residualSqSum (fun i => v i + u) y)
      (-2 * residualCubeForm (fun i => v i + t) y) t := by
  have hA1 := hasDerivAt_sum_ivWeight_pow_mul ht 1 fun _ => 1
  have hA2 := hasDerivAt_sum_ivWeight_pow_mul ht 2 fun _ => 1
  have hN1 := hasDerivAt_sum_ivWeight_pow_mul ht 1 y
  have hN2 := hasDerivAt_sum_ivWeight_pow_mul ht 2 y
  have hM2 := hasDerivAt_sum_ivWeight_pow_mul ht 2 fun i => y i ^ 2
  have hpos : (∑ i, ivWeight (fun i => v i + t) i ^ 1 * 1) ≠ 0 := by
    simpa using (sum_ivWeight_pos ht).ne'
  have hθ := hN1.div hA1 hpos
  have hfun : (fun u => residualSqSum (fun i => v i + u) y) = fun u =>
      (∑ i, ivWeight (fun i => v i + u) i ^ 2 * y i ^ 2) -
        2 * ((∑ i, ivWeight (fun i => v i + u) i ^ 1 * y i) /
          ∑ i, ivWeight (fun i => v i + u) i ^ 1 * 1) *
          (∑ i, ivWeight (fun i => v i + u) i ^ 2 * y i) +
        ((∑ i, ivWeight (fun i => v i + u) i ^ 1 * y i) /
          ∑ i, ivWeight (fun i => v i + u) i ^ 1 * 1) ^ 2 *
          ∑ i, ivWeight (fun i => v i + u) i ^ 2 * 1 := by
    funext u
    simp only [residualSqSum, ivwEstimate, weightedMean, pow_one, mul_one]
    set θ := (∑ i, ivWeight (fun i => v i + u) i * y i) / ∑ i, ivWeight (fun i => v i + u) i
    have hexp : ∀ i, ivWeight (fun i => v i + u) i ^ 2 * (y i - θ) ^ 2 =
        ivWeight (fun i => v i + u) i ^ 2 * y i ^ 2 -
          2 * θ * (ivWeight (fun i => v i + u) i ^ 2 * y i) +
          θ ^ 2 * ivWeight (fun i => v i + u) i ^ 2 := fun i => by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hfun]
  have hd := (hM2.sub ((hθ.const_mul 2).mul hN2)).add ((hθ.pow 2).mul hA2)
  convert hd using 1
  set a : ι → ℝ := fun i => ivWeight (fun i => v i + t) i with ha_def
  have hai : ∀ i, ivWeight (fun i => v i + t) i = a i := fun i => rfl
  have hA : (∑ i, a i) ≠ 0 := (sum_ivWeight_pos ht).ne'
  simp only [residualCubeForm, ivwEstimate, weightedMean, hai, Pi.div_apply, Pi.pow_apply,
    Nat.reduceAdd, Nat.reduceSub, pow_one, mul_one, Nat.cast_ofNat, Nat.cast_one]
  set N := ∑ i, a i * y i
  set A := ∑ i, a i
  have e3 : ∀ i, a i ^ 3 * (y i - N / A) ^ 2 = a i ^ 3 * y i ^ 2 -
      2 * (N / A) * (a i ^ 3 * y i) + (N / A) ^ 2 * a i ^ 3 := fun i => by ring
  have e2 : ∀ i, a i ^ 2 * (y i - N / A) = a i ^ 2 * y i - (N / A) * a i ^ 2 := fun i => by
    ring
  simp only [e3, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp
  ring

/-- **The derivative of the slope**: wherever all `vᵢ + t > 0`,
`d/dt (∑ wᵢ - ∑ wᵢ² / ∑ wᵢ) = -(∑ wᵢ² - 2 ∑ wᵢ³ / ∑ wᵢ + (∑ wᵢ²)² / (∑ wᵢ)²)`. -/
theorem hasDerivAt_cochranQSlope [Nonempty ι] {v : ι → ℝ} {t : ℝ} (ht : ∀ i, 0 < v i + t) :
    HasDerivAt (fun u => cochranQSlope fun i => v i + u)
      (-slopeTraceSq fun i => v i + t) t := by
  have hA1 := hasDerivAt_sum_ivWeight_pow_mul ht 1 fun _ => 1
  have hA2 := hasDerivAt_sum_ivWeight_pow_mul ht 2 fun _ => 1
  have hpos : (∑ i, ivWeight (fun i => v i + t) i ^ 1 * 1) ≠ 0 := by
    simpa using (sum_ivWeight_pos ht).ne'
  have hfun : (fun u => cochranQSlope fun i => v i + u) = fun u =>
      (∑ i, ivWeight (fun i => v i + u) i ^ 1 * 1) -
        (∑ i, ivWeight (fun i => v i + u) i ^ 2 * 1) /
          ∑ i, ivWeight (fun i => v i + u) i ^ 1 * 1 := by
    funext u
    simp [cochranQSlope]
  rw [hfun]
  convert hA1.sub (hA2.div hA1 hpos) using 1
  have hA : (∑ i, ivWeight (fun i => v i + t) i) ≠ 0 := (sum_ivWeight_pos ht).ne'
  simp only [slopeTraceSq, Nat.reduceAdd, pow_one, mul_one, Nat.cast_ofNat, Nat.cast_one]
  field_simp
  ring

/-- **The derivative of the restricted score**: wherever all `vᵢ + t > 0`, the restricted score
has derivative
`½ (∑ wᵢ² - 2 ∑ wᵢ³ / ∑ wᵢ + (∑ wᵢ²)² / (∑ wᵢ)²) - (∑ wᵢ³ rᵢ² - (∑ wᵢ² rᵢ)² / ∑ wᵢ)`,
with `wᵢ = 1 / (vᵢ + t)` and `rᵢ = yᵢ - θ̂(t)`. -/
theorem hasDerivAt_restrictedScore [Nonempty ι] {v : ι → ℝ} (y : ι → ℝ) {t : ℝ}
    (ht : ∀ i, 0 < v i + t) :
    HasDerivAt (restrictedScore v y)
      (1 / 2 * slopeTraceSq (fun i => v i + t) - residualCubeForm (fun i => v i + t) y) t := by
  have h := ((hasDerivAt_residualSqSum y ht).sub (hasDerivAt_cochranQSlope ht)).const_mul (1 / 2)
  have hfun : restrictedScore v y = fun u =>
      1 / 2 * (residualSqSum (fun i => v i + u) y - cochranQSlope fun i => v i + u) := rfl
  rw [hfun]
  convert h using 1
  ring

/-! ### Bounds at fixed positive variances -/

section Bounds

variable [Nonempty ι] {s : ι → ℝ}

/-- **`R` is at most `s₊` times the cube form**: for `sᵢ ∈ (0, s₊]`,
`∑ wᵢ² rᵢ² ≤ s₊ (∑ wᵢ³ rᵢ² - (∑ wᵢ² rᵢ)² / ∑ wᵢ)`. Proof: `eᵢ = wᵢ rᵢ` has `∑ eᵢ = 0`, so
`∑ wᵢ eᵢ = ∑ (wᵢ - 1/s₊) eᵢ`, and by Cauchy and Schwarz
`(∑ wᵢ eᵢ)² ≤ (∑ wᵢ) ∑ (wᵢ - 1/s₊) eᵢ²`. -/
theorem residualSqSum_le_mul_residualCubeForm (hs : ∀ i, 0 < s i) {smax : ℝ}
    (hmax : ∀ i, s i ≤ smax) (y : ι → ℝ) :
    residualSqSum s y ≤ smax * residualCubeForm s y := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hsmax : 0 < smax := (hs i0).trans_le (hmax i0)
  set w := ivWeight s
  set θ := ivwEstimate s y
  set m := 1 / smax
  have hm : 0 < m := one_div_pos.2 hsmax
  have hwm : ∀ i, m ≤ w i := fun i => one_div_le_one_div_of_le (hs i) (hmax i)
  have hW : 0 < ∑ i, w i := sum_ivWeight_pos hs
  set e : ι → ℝ := fun i => w i * (y i - θ)
  have he0 : ∑ i, e i = 0 := by
    simp only [e, w, θ, sum_ivWeight_mul_sub hs y, sub_self, mul_zero]
  have hB : ∑ i, w i ^ 2 * (y i - θ) = ∑ i, (w i - m) * e i := by
    have : ∑ i, (w i - m) * e i = ∑ i, w i * e i - m * ∑ i, e i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, he0, mul_zero, sub_zero]
    exact Finset.sum_congr rfl fun i _ => by simp only [e]; ring
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i => (w i - m) * e i) (f := fun i => w i - m) (g := fun i => (w i - m) * e i ^ 2)
    (fun i _ => sub_nonneg.2 (hwm i)) (fun i _ => mul_nonneg (sub_nonneg.2 (hwm i)) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))
  have hf : ∑ i, (w i - m) ≤ ∑ i, w i :=
    Finset.sum_le_sum fun i _ => by linarith
  have hg : 0 ≤ ∑ i, (w i - m) * e i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.2 (hwm i)) (sq_nonneg _)
  have hG : ∑ i, (w i - m) * e i ^ 2 =
      ∑ i, w i ^ 3 * (y i - θ) ^ 2 - m * residualSqSum s y := by
    rw [residualSqSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [e, w, θ]; ring
  have hsq : (∑ i, w i ^ 2 * (y i - θ)) ^ 2 ≤ (∑ i, w i) * ∑ i, (w i - m) * e i ^ 2 := by
    rw [hB]
    exact hCS.trans (mul_le_mul_of_nonneg_right hf hg)
  have hdiv : (∑ i, w i ^ 2 * (y i - θ)) ^ 2 / ∑ i, w i ≤ ∑ i, (w i - m) * e i ^ 2 := by
    rw [div_le_iff₀ hW]; linarith
  have hcube : m * residualSqSum s y ≤ residualCubeForm s y := by
    rw [residualCubeForm]
    linarith
  have := mul_le_mul_of_nonneg_left hcube hsmax.le
  rwa [← mul_assoc, show smax * m = 1 by simp only [m]; field_simp, one_mul] at this

omit [Nonempty ι] in
/-- `∑ wᵢ² (yᵢ - θ̂)² ≥ 0`. -/
theorem residualSqSum_nonneg (s y : ι → ℝ) : 0 ≤ residualSqSum s y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The cube form is nonnegative for positive variances. -/
theorem residualCubeForm_nonneg (hs : ∀ i, 0 < s i) (y : ι → ℝ) : 0 ≤ residualCubeForm s y := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hR := residualSqSum_le_mul_residualCubeForm hs (smax := ∑ i, s i)
    (fun i => Finset.single_le_sum (fun j _ => (hs j).le) (Finset.mem_univ i)) y
  have hpos : 0 < ∑ i, s i := Finset.sum_pos (fun i _ => hs i) Finset.univ_nonempty
  by_contra hneg
  have : (∑ i, s i) * residualCubeForm s y < 0 := mul_neg_of_pos_of_neg hpos (not_le.1 hneg)
  linarith [residualSqSum_nonneg s y]

/-- The trace sum as a weighted sum: `∑ wᵢ² βᵢ` with
`βᵢ = 1 - 2 wᵢ / ∑ wⱼ + ∑ wⱼ² / (∑ wⱼ)² ≥ 0`, and the slope is `∑ wᵢ βᵢ`. -/
theorem slopeTraceSq_eq_and_cochranQSlope_eq (hs : ∀ i, 0 < s i) :
    slopeTraceSq s = ∑ i, ivWeight s i ^ 2 * (1 - 2 * ivWeight s i / ∑ j, ivWeight s j +
        (∑ j, ivWeight s j ^ 2) / (∑ j, ivWeight s j) ^ 2) ∧
      cochranQSlope s = ∑ i, ivWeight s i * (1 - 2 * ivWeight s i / ∑ j, ivWeight s j +
        (∑ j, ivWeight s j ^ 2) / (∑ j, ivWeight s j) ^ 2) := by
  have hW : (∑ j, ivWeight s j) ≠ 0 := (sum_ivWeight_pos hs).ne'
  constructor
  · rw [slopeTraceSq]
    set W := ∑ j, ivWeight s j
    set W2 := ∑ j, ivWeight s j ^ 2
    have e : ∀ i, ivWeight s i ^ 2 * (1 - 2 * ivWeight s i / W + W2 / W ^ 2) =
        ivWeight s i ^ 2 - 2 / W * ivWeight s i ^ 3 + W2 / W ^ 2 * ivWeight s i ^ 2 :=
      fun i => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
    ring
  · rw [cochranQSlope]
    set W := ∑ j, ivWeight s j
    set W2 := ∑ j, ivWeight s j ^ 2
    have e : ∀ i, ivWeight s i * (1 - 2 * ivWeight s i / W + W2 / W ^ 2) =
        ivWeight s i - 2 / W * ivWeight s i ^ 2 + W2 / W ^ 2 * ivWeight s i :=
      fun i => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
    ring

/-- `βᵢ = 1 - 2 wᵢ / ∑ wⱼ + ∑ wⱼ² / (∑ wⱼ)² ≥ 0`: it is at least `(1 - wᵢ / ∑ wⱼ)²`. -/
theorem slopeTraceSq_coeff_nonneg (hs : ∀ i, 0 < s i) (i : ι) :
    0 ≤ 1 - 2 * ivWeight s i / ∑ j, ivWeight s j +
      (∑ j, ivWeight s j ^ 2) / (∑ j, ivWeight s j) ^ 2 := by
  have hW := sum_ivWeight_pos hs
  have hle : ivWeight s i ^ 2 ≤ ∑ j, ivWeight s j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (ivWeight s j)) (Finset.mem_univ i)
  have h1 : (ivWeight s i / ∑ j, ivWeight s j) ^ 2 ≤
      (∑ j, ivWeight s j ^ 2) / (∑ j, ivWeight s j) ^ 2 := by
    rw [div_pow]; exact div_le_div_of_nonneg_right hle (by positivity)
  have h2 : 0 ≤ (1 - ivWeight s i / ∑ j, ivWeight s j) ^ 2 := sq_nonneg _
  have h3 : 2 * ivWeight s i / ∑ j, ivWeight s j = 2 * (ivWeight s i / ∑ j, ivWeight s j) := by
    ring
  rw [h3]
  nlinarith

/-- **The trace sum is at most the slope over `s₋`**: for `sᵢ ≥ s₋ > 0`,
`s₋ (∑ wᵢ² - 2 ∑ wᵢ³ / ∑ wᵢ + (∑ wᵢ²)² / (∑ wᵢ)²) ≤ ∑ wᵢ - ∑ wᵢ² / ∑ wᵢ`. -/
theorem mul_slopeTraceSq_le (hs : ∀ i, 0 < s i) {smin : ℝ} (hmin : ∀ i, smin ≤ s i) :
    smin * slopeTraceSq s ≤ cochranQSlope s := by
  obtain ⟨h1, h2⟩ := slopeTraceSq_eq_and_cochranQSlope_eq hs
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hb := slopeTraceSq_coeff_nonneg hs i
  have hw : smin * ivWeight s i ≤ 1 := by
    rw [ivWeight, mul_one_div, div_le_one (hs i)]; exact hmin i
  have hw0 : 0 ≤ ivWeight s i := (ivWeight_pos hs i).le
  have : smin * ivWeight s i ^ 2 ≤ ivWeight s i := by nlinarith
  nlinarith

/-- The trace sum is nonnegative. -/
theorem slopeTraceSq_nonneg (hs : ∀ i, 0 < s i) : 0 ≤ slopeTraceSq s := by
  rw [(slopeTraceSq_eq_and_cochranQSlope_eq hs).1]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (slopeTraceSq_coeff_nonneg hs i)

/-- **The slope is at least `(k - 1) / s₊`**: for `0 < sᵢ ≤ s₊`,
`k - 1 ≤ s₊ (∑ wᵢ - ∑ wᵢ² / ∑ wᵢ)`. -/
theorem card_sub_one_le_mul_cochranQSlope (hs : ∀ i, 0 < s i) {smax : ℝ}
    (hmax : ∀ i, s i ≤ smax) : (Fintype.card ι : ℝ) - 1 ≤ smax * cochranQSlope s := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hsmax : 0 < smax := (hs i0).trans_le (hmax i0)
  set w := ivWeight s
  have hW : 0 < ∑ i, w i := sum_ivWeight_pos hs
  have hwm : ∀ i, 1 ≤ smax * w i := fun i => by
    simp only [w, ivWeight, mul_one_div]; rw [le_div_iff₀ (hs i)]; linarith [hmax i]
  -- `∑ wᵢ (∑ⱼ wⱼ - wᵢ) ≥ (k - 1) / s₊ ∑ wᵢ`
  have hrest : ∀ i, (Fintype.card ι - 1 : ℝ) ≤ smax * (∑ j, w j - w i) := by
    intro i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right, Finset.mul_sum]
    calc (Fintype.card ι - 1 : ℝ) = ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos]; simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => hwm j
  have hc : cochranQSlope s = (∑ i, w i * (∑ j, w j - w i)) / ∑ i, w i := by
    have hW' : (∑ i, ivWeight s i) ≠ 0 := hW.ne'
    rw [eq_div_iff hW.ne']
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w, cochranQSlope]
    field_simp
  rw [hc, mul_div_assoc', le_div_iff₀ hW, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := mul_le_mul_of_nonneg_left (hrest i) (ivWeight_pos hs i).le
  simp only [w] at this ⊢
  nlinarith

/-- **The key bound**: for `sᵢ ∈ [s₋, s₊]`, `s₋ > 0`, with `R`, `c`, the cube form `C` and the
trace sum `T` at `s`,
`s₋ (2 s₊ · ½ (R - c) + s₊² (½ T - C)) ≤ s₊ c (s₊ / 2 - s₋)`.
The left side is `s₋` times the derivative of `(v₊ + t)² ℓ_R'(t)` when `s = v + t`. Proof:
`s₋ T ≤ c` and `R ≤ s₊ C`. -/
theorem scaledRestrictedScore_deriv_bound (hs : ∀ i, 0 < s i) {smin smax : ℝ} (hsmin0 : 0 < smin)
    (hmin : ∀ i, smin ≤ s i) (hmax : ∀ i, s i ≤ smax) (y : ι → ℝ) :
    smin * (2 * smax * (1 / 2 * (residualSqSum s y - cochranQSlope s)) +
        smax ^ 2 * (1 / 2 * slopeTraceSq s - residualCubeForm s y)) ≤
      smax * cochranQSlope s * (smax / 2 - smin) := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hsmax : 0 < smax := (hs i0).trans_le (hmax i0)
  have h1 := mul_slopeTraceSq_le hs hmin
  have h2 := residualSqSum_le_mul_residualCubeForm hs hmax y
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg smax),
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hsmax.le hsmin0.le)]

end Bounds

/-! ### Monotonicity of `R` and of the slope -/

/-- **`R` is nonincreasing in the between study variance** on `[0, ∞)`, for positive
variances. -/
theorem antitoneOn_residualSqSum [Nonempty ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i) (y : ι → ℝ) :
    AntitoneOn (fun t => residualSqSum (fun i => v i + t) y) (Set.Ici 0) := by
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun u => residualSqSum (fun i => v i + u) y)
      (-2 * residualCubeForm (fun i => v i + t) y) t := fun t ht =>
    hasDerivAt_residualSqSum y fun i => add_pos_of_pos_of_nonneg (hv i) ht
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht => ?_
  rw [(hd t (interior_subset ht)).deriv]
  have := residualCubeForm_nonneg (fun i => add_pos_of_pos_of_nonneg (hv i)
    (interior_subset ht : t ∈ Set.Ici (0 : ℝ))) y
  linarith

/-- **The slope `c` is nonincreasing in the between study variance** on `[0, ∞)`, for positive
variances. -/
theorem antitoneOn_cochranQSlope [Nonempty ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    AntitoneOn (fun t => cochranQSlope fun i => v i + t) (Set.Ici 0) := by
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun u => cochranQSlope fun i => v i + u)
      (-slopeTraceSq fun i => v i + t) t := fun t ht =>
    hasDerivAt_cochranQSlope fun i => add_pos_of_pos_of_nonneg (hv i) ht
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht => ?_
  rw [(hd t (interior_subset ht)).deriv]
  have := slopeTraceSq_nonneg (fun i => add_pos_of_pos_of_nonneg (hv i)
    (interior_subset ht : t ∈ Set.Ici (0 : ℝ)))
  linarith

end MetaAnalysis

end CausalInference
