/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedMomentOrderBoundaryOutcome
public import CausalInference.PopulationAdjustment.WeightedMomentOrderBoundaryExamples

/-!
# Divergence of the weighted arm mean beyond the moment boundary

In the coin trial over the standard exponential feature law at a target `t > 0`, the population
weight is `w*(y) = exp(β*(y - t))` with `β* = 1 - 1/t`, and the weighted arm mean of an outcome
`f a` converges in probability to `E[f a w*] / E[w*]` when `|f a x| ≤ C exp(κ |x|)` with
`κ < 1/t` (`momentOrderExpLaw_tendstoInMeasure_of_growth`). This file treats the other side of
the boundary.

* **Divergence** (`momentOrderExpLaw_tendsto_measure_sampleBalancedArmMean_le`): for a
  nonnegative measurable outcome with `E[w* f a] = ∞` (that is, `w* f a` not integrable), the
  weighted arm mean exceeds every level `K` with probability tending to one. The proof truncates
  the outcome at a level `N`, applies the theorem for bounded outcomes to `min (f a) N`, and uses
  that the weighted arm mean is monotone in the outcome (the balancing weights are nonnegative,
  `weightedArmMean_le_of_le`). By monotone convergence the limit `E[w* min (f a) N] / E[w*]` of
  the truncated mean exceeds every level for `N` large (`exists_lt_integral_mul_min`).
* **The growth condition** (`not_integrable_tilt_mul_of_growth`): `c exp(x / t) ≤ f a x` for
  every `x`, with `c > 0`, gives `E[w* f a] = ∞`, since `w*(y) exp(y / t) = e exp(y - t)`.
* **The boundary for exponential outcomes** (`momentOrderExpLaw_exp_outcome_tendstoInMeasure`,
  `momentOrderExpLaw_exp_outcome_diverges`): for `Y = exp(κ X)` with `κ ≥ 0`, the weighted arm
  mean converges in probability to `1 / (1 - κ t)` when `κ < 1/t` and diverges to `+∞` in
  probability when `κ ≥ 1/t`.

## Main results

* `weightedArmMean_le_of_le`, `sampleBalancedArmMean_le_of_outcome_le`.
* `exists_lt_integral_mul_min`.
* `momentOrderExpLaw_tendsto_measure_sampleBalancedArmMean_le`.
* `not_integrable_tilt_mul_of_growth`,
  `momentOrderExpLaw_tendsto_measure_sampleBalancedArmMean_le_of_growth`.
* `momentOrderExpLaw_exp_outcome_tendstoInMeasure`, `momentOrderExpLaw_exp_outcome_diverges`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

namespace CausalInference

namespace PopulationAdjustment

open PointTreatment IndirectComparison

/-! ### Monotonicity of the weighted arm mean in the outcome -/

/-- **The weighted arm mean is monotone in the outcome** for nonnegative weights: if `yᵢ ≤ y'ᵢ`
for every unit of arm `a`, the weighted arm mean of `y` is at most that of `y'`. -/
theorem weightedArmMean_le_of_le {ι' : Type*} [DecidableEq ι'] {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (A : Fin n → ι') {y y' : Fin n → ℝ} (a : ι') (h : ∀ i, A i = a → y i ≤ y' i) :
    weightedArmMean w A y a ≤ weightedArmMean w A y' a := by
  unfold weightedArmMean weightedMean armWeights
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_)
    (Finset.sum_nonneg fun i _ => ?_)
  · split_ifs with hi
    · exact mul_le_mul_of_nonneg_left (h i hi) (hw i)
    · simp
  · split_ifs
    · exact hw i
    · exact le_rfl

variable {p : ℕ}

/-- **Monotonicity in the coin trial.** The samples of the coin trial with outcomes `f` and `f'`
share features and arms; if `f a ≤ f' a` everywhere, the weighted arm mean of arm `a` with the
outcome `f` is at most that with `f'`, at every sample. -/
theorem sampleBalancedArmMean_le_of_outcome_le {lam : Measure (Fin p → ℝ)}
    {f f' : Bool → (Fin p → ℝ) → ℝ} (a : Bool) (h : ∀ x, f a x ≤ f' a x)
    (s : Fin p → ℝ) (n : ℕ) (ω : ℕ → (Fin p → ℝ) × Bool) :
    sampleBalancedArmMean id s (sharpInstSample lam f) a n ω ≤
      sampleBalancedArmMean id s (sharpInstSample lam f') a n ω := by
  unfold sampleBalancedArmMean
  refine weightedArmMean_le_of_le (fun i => balancingWeights_nonneg _ i) _ a fun i hi => ?_
  simp only [sharpInstSample, sharpInstRecord, Trial.obsOutcome, sharpInstTrial] at hi ⊢
  rw [hi]
  exact h _

/-! ### Truncation and monotone convergence -/

/-- **Truncated weighted means exceed every level.** For a finite measure `ν`, a nonnegative
integrable weight `w` and a nonnegative measurable `F` with `w F` not integrable, for every `K`
there is `N` with `K < ∫ w min(F, N) dν`. -/
theorem exists_lt_integral_mul_min {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {w F : X → ℝ} (hw : Measurable w) (hw0 : ∀ y, 0 ≤ w y) (hwi : Integrable w ν)
    (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y) (hni : ¬ Integrable (fun y => w y * F y) ν)
    (K : ℝ) : ∃ N : ℕ, K < ∫ y, w y * min (F y) N ∂ν := by
  set g : ℕ → X → ℝ≥0∞ := fun n y => ENNReal.ofReal (w y * min (F y) n) with hg
  have hgm : ∀ n, Measurable (g n) := fun n =>
    ENNReal.measurable_ofReal.comp (hw.mul (hF.min measurable_const))
  have hmono : Monotone g := fun m n hmn y => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (min_le_min_left _ (by exact_mod_cast hmn)) (hw0 y))
  have hsup : ∀ y, ⨆ n, g n y = ENNReal.ofReal (w y * F y) := fun y => by
    refine iSup_eq_of_tendsto (fun m n hmn => hmono hmn y) (tendsto_const_nhds.congr' ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge (F y)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hg]
    simp only
    rw [min_eq_left (hN.trans (by exact_mod_cast hn))]
  have htop : ∫⁻ y, ENNReal.ofReal (w y * F y) ∂ν = ⊤ := by
    by_contra hne
    refine hni ⟨(hw.mul hF).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => mul_nonneg (hw0 y) (hF0 y))]
    exact lt_top_iff_ne_top.2 hne
  have hlint : ⨆ n, ∫⁻ y, g n y ∂ν = ⊤ := by
    rw [← lintegral_iSup hgm hmono]
    simp only [hsup]
    exact htop
  have hlt : ENNReal.ofReal (max K 0) < ⨆ n, ∫⁻ y, g n y ∂ν := by
    rw [hlint]; exact ENNReal.ofReal_lt_top
  obtain ⟨N, hN⟩ := lt_iSup_iff.1 hlt
  refine ⟨N, ?_⟩
  have hint : Integrable (fun y => w y * min (F y) N) ν :=
    (hwi.const_mul (N : ℝ)).mono' (hw.mul (hF.min measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 y) (le_min (hF0 y) (by positivity))),
          mul_comm]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hw0 y))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y =>
    mul_nonneg (hw0 y) (le_min (hF0 y) (by positivity))) hint.aestronglyMeasurable]
  have hne : ∫⁻ y, g N y ∂ν ≠ ⊤ := by
    have := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y =>
      mul_nonneg (hw0 y) (le_min (hF0 y) (by positivity)))] at this
    exact this.ne
  exact (le_max_left K 0).trans_lt ((ENNReal.ofReal_lt_iff_lt_toReal (le_max_right K 0) hne).1 hN)

/-! ### Divergence on the exponential law -/

/-- The population weight `w*(y) = exp(β*(y - t))`, `β* = 1 - 1/t`, of the exponential feature
law is integrable for `t > 0`. -/
theorem integrable_tilt_momentOrderExpLaw {t : ℝ} (ht : 0 < t) :
    Integrable (fun y => Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t)))
      momentOrderExpLaw :=
  integrable_exp_momentOrderExpLaw_of_le t (by
    change 1 - 1 / t < 1
    linarith [one_div_pos.2 ht])

/-- **Divergence of the weighted arm mean.** In the coin trial over the standard exponential law
at targets `tₙ → t`, `t > 0`, let the outcome of arm `a` be measurable and nonnegative with
`E[w* f a] = ∞`, `w* = exp(β*(X - t))`, `β* = 1 - 1/t` (that is, `w* f a` is not integrable).
Then for every `K` the probability that the weighted arm mean of arm `a` is at most `K` tends to
zero: the weighted arm mean diverges to `+∞` in probability. -/
theorem momentOrderExpLaw_tendsto_measure_sampleBalancedArmMean_le
    {f : Bool → (Fin 1 → ℝ) → ℝ} (hf : ∀ b, Measurable (f b)) {t : ℝ} (ht : 0 < t)
    {tn : ℕ → Fin 1 → ℝ} (htn : Tendsto tn atTop (𝓝 (featureLineVec t))) (a : Bool)
    (h0 : ∀ x, 0 ≤ f a x)
    (hni : ¬ Integrable (fun y => Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ
      (y - featureLineVec t)) * f a y) momentOrderExpLaw) (K : ℝ) :
    Tendsto (fun n => sharpInstLaw momentOrderExpLaw f
      {ω | sampleBalancedArmMean id (tn n) (sharpInstSample momentOrderExpLaw f) a n ω ≤ K})
      atTop (𝓝 0) := by
  set w : (Fin 1 → ℝ) → ℝ := fun y =>
    Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t)) with hw
  have hwm : Measurable w := measurable_exp_dotProduct_sub measurable_id _ _
  have hwi : Integrable w momentOrderExpLaw := integrable_tilt_momentOrderExpLaw ht
  have hW : 0 < ∫ y, w y ∂momentOrderExpLaw := integral_exp_pos hwi
  obtain ⟨N, hN⟩ := exists_lt_integral_mul_min hwm (fun y => (Real.exp_pos _).le) hwi (hf a) h0
    hni ((K + 1) * ∫ y, w y ∂momentOrderExpLaw)
  set fN : Bool → (Fin 1 → ℝ) → ℝ := fun b x => min (f b x) N with hfN
  have hfNm : ∀ b, Measurable (fN b) := fun b => (hf b).min measurable_const
  have hbd : ∀ x, |fN a x| ≤ N := fun x => by
    rw [abs_of_nonneg (le_min (h0 x) (by positivity))]
    exact min_le_right _ _
  have hlim := momentOrderExpLaw_tendstoInMeasure_of_bounded hfNm ht htn a hbd
  set L := (∫ y, w y * fN a y ∂momentOrderExpLaw) / ∫ y, w y ∂momentOrderExpLaw with hL
  have hKL : K + 1 < L := by
    rw [hL, lt_div_iff₀ hW]
    exact hN
  have h1 := (tendstoInMeasure_iff_dist.1 hlim) 1 one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => zero_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hle := sampleBalancedArmMean_le_of_outcome_le (lam := momentOrderExpLaw) (f := fN)
    (f' := f) a (fun x => min_le_left _ _) (tn n) n ω
  rw [Real.dist_eq, abs_sub_comm]
  refine le_trans ?_ (le_abs_self _)
  change 1 ≤ L - sampleBalancedArmMean id (tn n) (sharpInstSample momentOrderExpLaw fN) a n ω
  linarith

/-- The product of the population weight with `exp(y / t)` is `e exp(1 (y - t))`. -/
theorem tilt_mul_exp_div (t : ℝ) (ht : t ≠ 0) (y : Fin 1 → ℝ) :
    Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t)) * Real.exp (y 0 / t) =
      Real.exp 1 * Real.exp (1 * (featureLineVec 1 ⬝ᵥ (y - featureLineVec t))) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [dotProduct, featureLineVec, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Pi.sub_apply]
  field_simp
  ring

/-- **The growth condition.** If `c exp(x / t) ≤ F x` for every `x`, with `c > 0` and `t > 0`,
then `w* F` is not integrable under the exponential law: `E[w* F] = ∞`. -/
theorem not_integrable_tilt_mul_of_growth {t : ℝ} (ht : 0 < t) {F : (Fin 1 → ℝ) → ℝ} {c : ℝ}
    (hc : 0 < c) (hg : ∀ x, c * Real.exp (x 0 / t) ≤ F x) :
    ¬ Integrable (fun y => Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ
      (y - featureLineVec t)) * F y) momentOrderExpLaw := by
  intro hi
  have hm : Measurable fun y : Fin 1 → ℝ =>
      Real.exp (1 * (featureLineVec 1 ⬝ᵥ (y - featureLineVec t))) := by fun_prop
  have h2 : Integrable (fun y : Fin 1 → ℝ =>
      (c * Real.exp 1) * Real.exp (1 * (featureLineVec 1 ⬝ᵥ (y - featureLineVec t))))
      momentOrderExpLaw :=
    hi.mono' (hm.const_mul _).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc, ← tilt_mul_exp_div t
        ht.ne' y, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hg y) (Real.exp_pos _).le)
  have h3 := h2.const_mul (c * Real.exp 1)⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ (by positivity : c * Real.exp 1 ≠ 0), one_mul] at h3
  have := (integrable_exp_directional_momentOrderExpLaw_iff t 1 (featureLineVec 1)).1
    (by simpa only [one_mul] using h3)
  exact absurd this (by simp [featureLineVec])

/-- **Divergence under the growth condition.** In the coin trial over the standard exponential
law at targets `tₙ → t`, `t > 0`, let the outcome of arm `a` be measurable with
`c exp(x / t) ≤ f a x` for every `x`, `c > 0` (for example `f a x = exp(x / t)`). Then for every
`K` the probability that the weighted arm mean of arm `a` is at most `K` tends to zero. -/
theorem momentOrderExpLaw_tendsto_measure_sampleBalancedArmMean_le_of_growth
    {f : Bool → (Fin 1 → ℝ) → ℝ} (hf : ∀ b, Measurable (f b)) {t : ℝ} (ht : 0 < t)
    {tn : ℕ → Fin 1 → ℝ} (htn : Tendsto tn atTop (𝓝 (featureLineVec t))) (a : Bool) {c : ℝ}
    (hc : 0 < c) (hg : ∀ x, c * Real.exp (x 0 / t) ≤ f a x) (K : ℝ) :
    Tendsto (fun n => sharpInstLaw momentOrderExpLaw f
      {ω | sampleBalancedArmMean id (tn n) (sharpInstSample momentOrderExpLaw f) a n ω ≤ K})
      atTop (𝓝 0) :=
  momentOrderExpLaw_tendsto_measure_sampleBalancedArmMean_le hf ht htn a
    (fun x => (mul_pos hc (Real.exp_pos _)).le.trans (hg x))
    (not_integrable_tilt_mul_of_growth ht hc hg) K

/-! ### The boundary for exponential outcomes -/

/-- The outcome `exp(κ x)` in both arms. -/
noncomputable def expOutcome (κ : ℝ) (_ : Bool) (x : Fin 1 → ℝ) : ℝ := Real.exp (κ * x 0)

theorem measurable_expOutcome (κ : ℝ) (b : Bool) : Measurable (expOutcome κ b) := by
  unfold expOutcome; fun_prop

/-- The product of the population weight with `exp(κ y)` is `exp((1 - 1/t + κ) y + u)` with
`u = -(1 - 1/t) t`. -/
theorem tilt_mul_expOutcome (t κ : ℝ) (b : Bool) (y : Fin 1 → ℝ) :
    Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t)) * expOutcome κ b y =
      Real.exp ((1 - 1 / t + κ) * y 0 + -((1 - 1 / t) * t)) := by
  rw [expOutcome, ← Real.exp_add]
  congr 1
  simp only [dotProduct, featureLineVec, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Pi.sub_apply]
  ring

/-- **Convergence below the boundary.** In the coin trial over the standard exponential law at
targets `tₙ → t`, `t > 0`, with the outcome `Y = exp(κ X)`, `0 ≤ κ < 1/t`, the weighted arm mean
of either arm converges in probability to `1 / (1 - κ t)`. -/
theorem momentOrderExpLaw_exp_outcome_tendstoInMeasure {t : ℝ} (ht : 0 < t) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ : κ < 1 / t) {tn : ℕ → Fin 1 → ℝ}
    (htn : Tendsto tn atTop (𝓝 (featureLineVec t))) (a : Bool) :
    TendstoInMeasure (sharpInstLaw momentOrderExpLaw (expOutcome κ))
      (fun n ω => sampleBalancedArmMean id (tn n) (sharpInstSample momentOrderExpLaw
        (expOutcome κ)) a n ω) atTop (fun _ => 1 / (1 - κ * t)) := by
  have h := momentOrderExpLaw_tendstoInMeasure_of_growth (measurable_expOutcome κ) ht htn a hκ0
    hκ (C := 1) fun x => by
      rw [expOutcome, abs_of_pos (Real.exp_pos _), one_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_abs_self _) hκ0)
  have hnum : ∫ y, Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t)) *
      expOutcome κ a y ∂momentOrderExpLaw =
      Real.exp (-((1 - 1 / t) * t)) / (1 - (1 - 1 / t + κ)) := by
    simp only [tilt_mul_expOutcome]
    exact integral_exp_affine_momentOrderExpLaw (by linarith) _
  have hden : ∫ y, Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t))
      ∂momentOrderExpLaw = Real.exp (-((1 - 1 / t) * t)) / (1 - (1 - 1 / t + 0)) := by
    have e : ∀ y : Fin 1 → ℝ, Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t)) =
        Real.exp ((1 - 1 / t + 0) * y 0 + -((1 - 1 / t) * t)) := fun y => by
      have := tilt_mul_expOutcome t 0 a y
      rwa [expOutcome, zero_mul, Real.exp_zero, mul_one] at this
    simp only [e]
    exact integral_exp_affine_momentOrderExpLaw (by linarith [one_div_pos.2 ht]) _
  have hv : (∫ y, Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t)) *
      expOutcome κ a y ∂momentOrderExpLaw) /
      (∫ y, Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t))
        ∂momentOrderExpLaw) = 1 / (1 - κ * t) := by
    rw [hnum, hden]
    have h1 : (1 : ℝ) - (1 - 1 / t + κ) ≠ 0 := by linarith
    have h2 : 1 - κ * t ≠ 0 := by
      have : κ * t < 1 := by rwa [lt_div_iff₀ ht] at hκ
      linarith
    field_simp
    ring
  rwa [hv] at h

/-- **Divergence at and beyond the boundary.** In the coin trial over the standard exponential
law at targets `tₙ → t`, `t > 0`, with the outcome `Y = exp(κ X)`, `κ ≥ 1/t`, `E[w* Y] = ∞` and
for every `K` the probability that the weighted arm mean of either arm is at most `K` tends to
zero. -/
theorem momentOrderExpLaw_exp_outcome_diverges {t : ℝ} (ht : 0 < t) {κ : ℝ} (hκ : 1 / t ≤ κ)
    {tn : ℕ → Fin 1 → ℝ} (htn : Tendsto tn atTop (𝓝 (featureLineVec t))) (a : Bool) (K : ℝ) :
    ¬ Integrable (fun y => Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ
        (y - featureLineVec t)) * expOutcome κ a y) momentOrderExpLaw ∧
      Tendsto (fun n => sharpInstLaw momentOrderExpLaw (expOutcome κ)
        {ω | sampleBalancedArmMean id (tn n) (sharpInstSample momentOrderExpLaw (expOutcome κ))
          a n ω ≤ K}) atTop (𝓝 0) := by
  have hni : ¬ Integrable (fun y => Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ
      (y - featureLineVec t)) * expOutcome κ a y) momentOrderExpLaw := by
    intro hi
    set c := 1 - 1 / t + κ with hc
    have e : ∀ y : Fin 1 → ℝ, Real.exp (featureLineVec (1 - 1 / t) ⬝ᵥ (y - featureLineVec t)) *
        expOutcome κ a y = Real.exp (c * t + -((1 - 1 / t) * t)) *
          Real.exp (c * (featureLineVec 1 ⬝ᵥ (y - featureLineVec t))) := fun y => by
      rw [tilt_mul_expOutcome, ← Real.exp_add]
      congr 1
      simp only [dotProduct, featureLineVec, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Pi.sub_apply]
      ring
    simp only [e] at hi
    have h3 := hi.const_mul (Real.exp (c * t + -((1 - 1 / t) * t)))⁻¹
    simp only [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul] at h3
    have := (integrable_exp_directional_momentOrderExpLaw_iff t c (featureLineVec 1)).1 h3
    have h1 : featureLineVec 1 0 = 1 := rfl
    rw [h1, mul_one] at this
    linarith
  exact ⟨hni, momentOrderExpLaw_tendsto_measure_sampleBalancedArmMean_le
    (measurable_expOutcome κ) ht htn a (fun x => (Real.exp_pos _).le) hni K⟩

end PopulationAdjustment

end CausalInference
