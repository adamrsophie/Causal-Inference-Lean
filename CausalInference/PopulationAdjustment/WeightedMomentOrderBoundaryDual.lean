/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedMomentOrderOneSidedLine

/-!
# The sample dual minimizer under a moment generating function finite near `β*`

The consistency of the sample dual minimizer under an integrable envelope of the tilts on a ball
around the population dual minimizer `β*` (`tendstoInMeasure_dualMinimizer_of_envelope`) needs
no second moment. This file produces such an envelope from first moments only: the moment
generating function `β ↦ E[exp(βᵀ(f - t))]` finite on a closed ball (in the sup norm) of radius
`r > 0` around `β*`.

**The box corners.** The `2^p` corners `β* + (±r, …, ±r)` of the ball dominate every tilt inside
it: `exp(cᵀv + r ∑ₖ |vₖ|) ≤ ∑_σ exp(c_σᵀv)` (`exp_add_sum_abs_le_sum_boxCorner`), since
`exp(r |vₖ|) ≤ exp(r vₖ) + exp(-r vₖ)` and the product of these sums expands into the sum over
the corners. On the ball of half the radius, `(1 + ‖v‖) exp(βᵀv)` is at most `(1 + 2/r)` times
the corner sum (`one_add_norm_mul_exp_le_sum_boxCorner`), so a weight `G ≥ 0` with
`G exp(βᵀ(f - t))` integrable at every point of the ball has the integrable envelope
`(1 + 2/r) ∑_σ G exp(c_σᵀ(f - t))` of `G (1 + ‖f - t‖) exp(βᵀ(f - t))` on the half ball
(`exists_envelope_of_mgf`).

**Consequences.**

* The sample dual minimizer converges in probability to `β*` under the margin condition and the
  moment generating function finite near `β*` (`tendstoInMeasure_dualMinimizer_of_mgf`). No norm
  moment and no second moment of the weights is assumed.
* When the ball contains the origin, `‖β*‖ + s ≤ r` with `s > 0`, the norm moment
  `E[exp(s ‖f - t‖)] < ∞` follows (`integrable_exp_norm_of_mgf`).
* For a scalar feature and `β* ≠ 0`, the directional moment `E[exp(2 (1 + ε) β* (f - t))] < ∞`
  alone gives the moment generating function on the ball of radius `|β*| / 2`
  (`integrable_exp_of_directional_line`).

## Main definitions

* `boxCorner`: the corner of the box of half width `r` around `c` with a sign pattern.

## Main results

* `exp_add_sum_abs_le_sum_boxCorner`, `one_add_norm_mul_exp_le_sum_boxCorner`,
  `exists_envelope_of_mgf`.
* `tendstoInMeasure_dualMinimizer_of_mgf`, `integrable_exp_norm_of_mgf`,
  `integrable_exp_of_directional_line`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

namespace CausalInference

namespace PopulationAdjustment

open PointTreatment IndirectComparison

/-! ### The corners of a box -/

section Box

variable {p : ℕ}

/-- The corner of the box of half width `r` around `c` with sign pattern `σ`:
`c + (±r, …, ±r)`, with `+r` in the coordinates where `σ` is `true`. -/
def boxCorner (c : Fin p → ℝ) (r : ℝ) (σ : Fin p → Bool) : Fin p → ℝ :=
  fun k => c k + if σ k then r else -r

/-- Every corner of the box of half width `r ≥ 0` is within `r` of the center. -/
theorem norm_boxCorner_sub_le (c : Fin p → ℝ) {r : ℝ} (hr : 0 ≤ r) (σ : Fin p → Bool) :
    ‖boxCorner c r σ - c‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).2 fun k => ?_
  simp only [boxCorner, Pi.sub_apply, add_sub_cancel_left, Real.norm_eq_abs]
  split_ifs <;> simp [abs_of_nonneg hr]

/-- **The corners dominate the box.** `exp(cᵀv + r ∑ₖ |vₖ|) ≤ ∑_σ exp(c_σᵀv)` over the corners
`c_σ` of the box of half width `r` around `c`. -/
theorem exp_add_sum_abs_le_sum_boxCorner (c v : Fin p → ℝ) (r : ℝ) :
    Real.exp (c ⬝ᵥ v + r * ∑ k, |v k|) ≤
      ∑ σ : Fin p → Bool, Real.exp (boxCorner c r σ ⬝ᵥ v) := by
  have key : ∀ σ : Fin p → Bool, Real.exp (boxCorner c r σ ⬝ᵥ v) =
      Real.exp (c ⬝ᵥ v) * ∏ k, Real.exp ((if σ k then r else -r) * v k) := fun σ => by
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    simp only [boxCorner, dotProduct, add_mul, Finset.sum_add_distrib]
  simp_rw [key, ← Finset.mul_sum]
  rw [Real.exp_add, Finset.mul_sum, Real.exp_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← Fintype.prod_sum (fun k (b : Bool) => Real.exp ((if b then r else -r) * v k))]
  refine Finset.prod_le_prod₀ (fun k _ => (Real.exp_pos _).le) fun k _ => ?_
  rw [Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rcases abs_cases (v k) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]; linarith [Real.exp_pos (-r * v k)]
  · rw [h, mul_neg, ← neg_mul]; linarith [Real.exp_pos (r * v k)]

/-- The sup norm is at most the sum of the absolute coordinates. -/
theorem pi_norm_le_sum_abs (v : Fin p → ℝ) : ‖v‖ ≤ ∑ k, |v k| :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)).2 fun k => by
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun k => |v k|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ k)

/-- **The corner bound on the half ball.** For `r > 0` and `‖β - c‖ ≤ r / 2`,
`(1 + ‖v‖) exp(βᵀv) ≤ (1 + 2/r) ∑_σ exp(c_σᵀv)` over the corners of the box of half width `r`
around `c`. -/
theorem one_add_norm_mul_exp_le_sum_boxCorner {c β : Fin p → ℝ} {r : ℝ} (hr : 0 < r)
    (hβ : ‖β - c‖ ≤ r / 2) (v : Fin p → ℝ) :
    (1 + ‖v‖) * Real.exp (β ⬝ᵥ v) ≤
      (1 + 2 / r) * ∑ σ : Fin p → Bool, Real.exp (boxCorner c r σ ⬝ᵥ v) := by
  set S := ∑ k, |v k| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hvS : ‖v‖ ≤ S := pi_norm_le_sum_abs v
  have hdot : (β - c) ⬝ᵥ v ≤ r / 2 * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk : |(β - c) k| ≤ r / 2 := (norm_le_pi_norm (β - c) k).trans hβ
    calc (β - c) k * v k ≤ |(β - c) k * v k| := le_abs_self _
      _ = |(β - c) k| * |v k| := abs_mul _ _
      _ ≤ r / 2 * |v k| := mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  have hlin : 1 + S ≤ (1 + 2 / r) * Real.exp (r / 2 * S) := by
    have h1 := Real.add_one_le_exp (r / 2 * S)
    have h2 : S ≤ 2 / r * Real.exp (r / 2 * S) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]; nlinarith [Real.exp_pos (r / 2 * S)]
    have h3 : 1 ≤ Real.exp (r / 2 * S) := Real.one_le_exp (by positivity)
    nlinarith
  have hsplit : β ⬝ᵥ v = c ⬝ᵥ v + (β - c) ⬝ᵥ v := by rw [sub_dotProduct]; ring
  calc (1 + ‖v‖) * Real.exp (β ⬝ᵥ v)
      ≤ (1 + S) * Real.exp (c ⬝ᵥ v + r / 2 * S) := by
        refine mul_le_mul (by linarith) (Real.exp_le_exp.2 (by rw [hsplit]; linarith))
          (Real.exp_pos _).le (by linarith)
    _ ≤ (1 + 2 / r) * Real.exp (r / 2 * S) * Real.exp (c ⬝ᵥ v + r / 2 * S) := by
        gcongr
    _ = (1 + 2 / r) * Real.exp (c ⬝ᵥ v + r * S) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (1 + 2 / r) * ∑ σ : Fin p → Bool, Real.exp (boxCorner c r σ ⬝ᵥ v) := by
        gcongr
        exact exp_add_sum_abs_le_sum_boxCorner c v r

end Box

/-! ### An envelope from the moment generating function -/

section Envelope

variable {𝒪 : Type*} [MeasurableSpace 𝒪] {p : ℕ} {ν : Measure 𝒪} {f : 𝒪 → Fin p → ℝ}
  {t : Fin p → ℝ}

/-- **An integrable envelope from the moment generating function near `β*`.** Let `G ≥ 0` and
`G exp(βᵀ(f - t))` integrable for every `β` with `‖β - β*‖ ≤ r`, `r > 0`. Then an
integrable `H` dominates `G (1 + ‖f - t‖) exp(βᵀ(f - t))` for every `β` with
`‖β - β*‖ ≤ r / 2`. -/
theorem exists_envelope_of_mgf {G : 𝒪 → ℝ} (hG0 : ∀ z, 0 ≤ G z) {βs : Fin p → ℝ} {r : ℝ}
    (hr : 0 < r)
    (hmgf : ∀ β : Fin p → ℝ, ‖β - βs‖ ≤ r →
      Integrable (fun z => G z * Real.exp (β ⬝ᵥ (f z - t))) ν) :
    ∃ H : 𝒪 → ℝ, Integrable H ν ∧ ∀ β : Fin p → ℝ, ‖β - βs‖ ≤ r / 2 → ∀ z,
      G z * (1 + ‖f z - t‖) * Real.exp (β ⬝ᵥ (f z - t)) ≤ H z := by
  refine ⟨fun z => (1 + 2 / r) * ∑ σ : Fin p → Bool,
    G z * Real.exp (boxCorner βs r σ ⬝ᵥ (f z - t)), ?_, fun β hβ z => ?_⟩
  · exact (integrable_finsetSum _ fun σ _ =>
      hmgf _ (norm_boxCorner_sub_le βs hr.le σ)).const_mul _
  · change _ ≤ (1 + 2 / r) * ∑ σ : Fin p → Bool, G z * Real.exp (boxCorner βs r σ ⬝ᵥ (f z - t))
    rw [← Finset.mul_sum, mul_left_comm (1 + 2 / r), mul_assoc]
    exact mul_le_mul_of_nonneg_left (one_add_norm_mul_exp_le_sum_boxCorner hr hβ _) (hG0 z)

/-- **The norm moment from the moment generating function on a ball containing the origin.** If
`E[exp(βᵀ(f - t))] < ∞` for every `β` with `‖β - β*‖ ≤ r` and `‖β*‖ + s ≤ r` with `s ≥ 0`, then
`E[exp(s ‖f - t‖)] < ∞`. -/
theorem integrable_exp_norm_of_mgf (hf : Measurable f) {βs : Fin p → ℝ} {r s : ℝ}
    (hs : 0 ≤ s) (hsr : ‖βs‖ + s ≤ r)
    (hmgf : ∀ β : Fin p → ℝ, ‖β - βs‖ ≤ r → Integrable (fun z => Real.exp (β ⬝ᵥ (f z - t))) ν) :
    Integrable (fun z => Real.exp (s * ‖f z - t‖)) ν := by
  refine (integrable_finsetSum (Finset.univ : Finset (Fin p → Bool)) fun σ _ =>
    hmgf (boxCorner 0 s σ) ?_).mono'
    (Real.measurable_exp.comp (measurable_const.mul (hf.sub_const t).norm)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  · calc ‖boxCorner 0 s σ - βs‖ ≤ ‖boxCorner 0 s σ - 0‖ + ‖βs‖ := by
          rw [sub_zero]; exact norm_sub_le _ _
      _ ≤ s + ‖βs‖ := by gcongr; exact norm_boxCorner_sub_le 0 hs σ
      _ ≤ r := by linarith
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine le_trans ?_ (exp_add_sum_abs_le_sum_boxCorner 0 (f z - t) s)
    rw [zero_dotProduct, zero_add]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (pi_norm_le_sum_abs _) hs)

/-- **For a scalar feature the directional moment gives the moment generating function near
`β* ≠ 0`.** If `E[exp(2 (1 + ε) β*ᵀ(f - t))] < ∞` for some `ε > 0`, then
`E[exp(βᵀ(f - t))] < ∞` for every `β` with `‖β - β*‖ ≤ ‖β*‖ / 2`, by convexity between `0` and
`2 (1 + ε) β*`. -/
theorem integrable_exp_of_directional_line [IsFiniteMeasure ν] {f : 𝒪 → Fin 1 → ℝ}
    (hf : Measurable f) {t : Fin 1 → ℝ} {βs : Fin 1 → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hdir : Integrable (fun z => Real.exp (2 * (1 + ε) * (βs ⬝ᵥ (f z - t)))) ν)
    (β : Fin 1 → ℝ) (hβ : ‖β - βs‖ ≤ ‖βs‖ / 2) :
    Integrable (fun z => Real.exp (β ⬝ᵥ (f z - t))) ν := by
  have hd : ∀ (γ : Fin 1 → ℝ) z, γ ⬝ᵥ (f z - t) = γ 0 * (f z - t) 0 := fun γ z => by
    simp [dotProduct]
  have hg : Measurable fun z => (f z - t) 0 := (measurable_pi_apply 0).comp (hf.sub_const t)
  have hnb : ‖βs‖ = |βs 0| := by
    rw [show βs = fun _ : Fin 1 => βs 0 from funext fun i => by fin_cases i; rfl, pi_norm_const,
      Real.norm_eq_abs]
  have hb : |β 0 - βs 0| ≤ |βs 0| / 2 := by
    rw [← hnb]; exact (norm_le_pi_norm (β - βs) 0).trans hβ
  simp only [hd] at hdir ⊢
  have h0 : Integrable (fun z => Real.exp (0 * (f z - t) 0)) ν := by
    simp only [zero_mul, Real.exp_zero]; exact integrable_const _
  have h1 : Integrable (fun z => Real.exp ((2 * (1 + ε) * βs 0) * (f z - t) 0)) ν := by
    simpa only [mul_assoc] using hdir
  rcases le_or_gt 0 (βs 0) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hb
    have := abs_le.1 hb
    exact integrable_exp_mul_of_mem_Icc hg (by linarith) (by nlinarith) h0 h1
  · rw [abs_of_neg hneg] at hb
    have := abs_le.1 hb
    exact integrable_exp_mul_of_mem_Icc hg (by nlinarith) (by linarith) h1 h0

end Envelope

/-! ### The sample dual minimizer -/

section Sample

variable {𝒪 Ω : Type*} [MeasurableSpace 𝒪] [MeasurableSpace Ω] {p : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {O : ℕ → Ω → 𝒪} {f : 𝒪 → Fin p → ℝ} {t : Fin p → ℝ}

/-- **Consistency of the sample dual minimizer under a moment generating function finite near
`β*`.** Under the margin condition at `t`, let `β*` minimize the population dual objective and
`E[exp(βᵀ(f - t))] < ∞` for every `β` with `‖β - β*‖ ≤ r`, `r > 0`. For reported targets
`tₙ → t` in probability, the entropy balancing weights at `tₙ` are feasible with probability
tending to one and the sample dual minimizer converges in probability to `β*`. -/
theorem tendstoInMeasure_dualMinimizer_of_mgf (hO : IsIIDSample O P) (hf : Measurable f)
    {δ : ℝ} (hδ : 0 < δ)
    (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 → δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (f z - t)})
    {tm : ℕ → Ω → Fin p → ℝ} (htm : TendstoInMeasure P tm atTop (fun _ => t))
    {βs : Fin p → ℝ} (hmin : IsMinOn (sharpDualObjective (P.map (O 0)) f t) Set.univ βs)
    {r : ℝ} (hr : 0 < r)
    (hmgf : ∀ β : Fin p → ℝ, ‖β - βs‖ ≤ r →
      Integrable (fun z => Real.exp (β ⬝ᵥ (f z - t))) (P.map (O 0))) :
    WithProbTendingToOne P (balancingFeasibleEvent f O tm) ∧
      TendstoInMeasure P (fun n ω => dualMinimizer fun i : Fin n => f (O i ω) - tm n ω) atTop
        (fun _ => βs) := by
  obtain ⟨H, hH, henv⟩ := exists_envelope_of_mgf (G := fun _ => (1 : ℝ))
    (fun _ => zero_le_one) hr (fun β hβ => by simpa only [one_mul] using hmgf β hβ)
  refine tendstoInMeasure_dualMinimizer_of_envelope hO hf hδ hmargin htm hmin hH (half_pos hr)
    fun β hβ z => le_trans ?_ (henv β hβ z)
  rw [one_mul]
  exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [norm_nonneg (f z - t)])

end Sample

end PopulationAdjustment

end CausalInference
