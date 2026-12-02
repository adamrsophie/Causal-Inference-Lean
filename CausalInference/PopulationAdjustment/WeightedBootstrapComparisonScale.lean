/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedBootstrapScale

/-!
# Bootstrap coverage of the comparisons on a scale

Let `g` be a link with a strict derivative at the limit points. On the scale `g`:

* the **unanchored comparison** of the weighted arm `a` with a comparator whose mean `c` is
  reported in aggregate is `g(c) - g(m_a)`; its bootstrap statistic is `g(c) - g(m*_a)`, the
  comparator mean held fixed under resampling;
* the **anchored comparison** is the difference of two within trial contrasts on the scale `g`:
  `(g(m_false) - g(m_true)) - d`, where `d` is the contrast reported in aggregate by the other
  trial (held fixed under resampling); its bootstrap statistic is
  `(g(m*_false) - g(m*_true)) - d`.

Under the model primitives of the asymptotic normality theorem and a positive limit variance, the
bootstrap percentile and basic intervals of both comparisons cover the target with probability
tending to `1 - α` (`tendsto_bootstrapUnanchored_comp_coverage`,
`tendsto_bootstrapAnchored_comp_coverage`). The proofs combine bootstrap linearity of the arm
means (`isBootstrapLinear_bootstrapArmMean`), the delta method for bootstrap linearity
(`IsBootstrapLinear.comp_hasStrictDerivAt`) and linearity of differences.

The log scale (`m > 0`) and the logit scale `x ↦ log (x / (1 - x))` (`0 < m < 1`) are
corollaries. The limit variances are `g'(m_a)² σ_a²` for the unanchored comparison and
`E[(g'(m_false) IF_false - g'(m_true) IF_true)²]` for the anchored comparison.

## Main results

* `isBootstrapLinear_comp_bootstrapArmMean`: bootstrap and asymptotic linearity of `g(m*_a)`.
* `tendsto_bootstrapUnanchored_comp_coverage`, `tendsto_bootstrapUnanchored_log_coverage`,
  `tendsto_bootstrapUnanchored_logit_coverage`.
* `tendsto_bootstrapAnchored_comp_coverage`, `tendsto_bootstrapAnchored_log_coverage`,
  `tendsto_bootstrapAnchored_logit_coverage`.

## References

* B. Efron (1979), *Bootstrap methods: another look at the jackknife*, Annals of Statistics 7.
* J. E. Signorovitch and coauthors, PharmacoEconomics 28 (2010).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Matrix Set
open scoped Topology ENNReal

namespace CausalInference

namespace PopulationAdjustment

open PointTreatment Bootstrap

variable {𝒳 : Type*} {p : ℕ} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {O : ℕ → Ω → 𝒳 × Bool × ℝ}

/-- **The weighted arm mean on the scale `g`.** Under the hypotheses of the asymptotic normality
theorem and a link `g` with strict derivative `g'` at `m₀`, the statistic `g(m*)` is bootstrap
linear with influence function `g' IF`, and the data estimate `g(m̂ₙ)` is asymptotically linear
at `g(m₀)` with the same influence function. -/
theorem isBootstrapLinear_comp_bootstrapArmMean [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)}) (a : Bool)
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0)))
    {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasStrictDerivAt g g' (tiltArmMean (P.map (O 0)) φ t a
      (tiltMinimizer (P.map (O 0)) φ t))) :
    IsBootstrapLinear P O (fun n y => g (bootstrapArmMean φ t a n y))
        (fun z => g' * weightedArmInfluence (P.map (O 0)) φ t a z) ∧
      IsAsymptoticallyLinear (fun n ω => g (sampleBalancedArmMean φ t O a n ω))
        (g (tiltArmMean (P.map (O 0)) φ t a (tiltMinimizer (P.map (O 0)) φ t)))
        (fun z => g' * weightedArmInfluence (P.map (O 0)) φ t a z) O P := by
  have hAL := sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin a hq hy
  have hlin := isBootstrapLinear_bootstrapArmMean hO hφ hB hδ hmargin a hq hy
  have hψ2 : MemLp (weightedArmInfluence (P.map (O 0)) φ t a) 2 (P.map (O 0)) :=
    (memLp_map_measure_iff hAL.measurable.aestronglyMeasurable (hO.aemeasurable 0)).2
      hAL.memLp
  exact ⟨hlin.comp_hasStrictDerivAt hO hAL.measurable hψ2
    (tendstoInMeasure_of_isAsymptoticallyLinear hO hAL) hg, hAL.comp_hasDerivAt hO hg.hasDerivAt⟩

/-! ### The unanchored comparison -/

/-- **Bootstrap coverage of the unanchored comparison on the scale `g`.** Under the hypotheses of
the asymptotic normality theorem of the weighted arm mean of arm `a`, a measurable `g` with
strict derivative `g' ≠ 0` at `m₀` and `σ² > 0`, for a comparator mean `c` reported in aggregate
and held fixed under resampling, the bootstrap percentile and basic intervals of
`g(c) - g(m*)` cover `g(c) - g(m₀)` with probability tending to `1 - α`. -/
theorem tendsto_bootstrapUnanchored_comp_coverage [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)}) (a : Bool)
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0))) (c : ℝ)
    {g : ℝ → ℝ} (hgm : Measurable g) {g' : ℝ}
    (hg : HasStrictDerivAt g g' (tiltArmMean (P.map (O 0)) φ t a
      (tiltMinimizer (P.map (O 0)) φ t))) (hg' : g' ≠ 0)
    (hσ : 0 < weightedArmVariance (P.map (O 0)) φ t a) {α z : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun n => P.real {ω | g c - g (tiltArmMean (P.map (O 0)) φ t a
        (tiltMinimizer (P.map (O 0)) φ t)) ∈
          percentileInterval (bootstrapLaw (fun n y => g c - g (bootstrapArmMean φ t a n y))
            O n ω) α}) atTop (𝓝 (1 - α)) ∧
      Tendsto (fun n => P.real {ω | g c - g (tiltArmMean (P.map (O 0)) φ t a
        (tiltMinimizer (P.map (O 0)) φ t)) ∈
          basicInterval (bootstrapLaw (fun n y => g c - g (bootstrapArmMean φ t a n y)) O n ω)
            (g c - g (sampleBalancedArmMean φ t O a n ω)) α}) atTop (𝓝 (1 - α)) := by
  obtain ⟨hlin, hAL⟩ := isBootstrapLinear_comp_bootstrapArmMean hO hφ hB hδ hmargin a hq hy hg
  have hIF := (sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin a hq hy).measurable
  have hL := (IsBootstrapLinear.const P O (g c)).sub hlin
  have hA := (IsAsymptoticallyLinear.const P O (g c)).sub hAL
  refine hL.tendsto_coverage hO
    (fun n => (hgm.comp (measurable_bootstrapArmMean hφ t a n)).const_sub _) hA ?_ hα hz
  rw [integral_sq_comp_eq hO (f := fun z => 0 - g' * weightedArmInfluence (P.map (O 0)) φ t a z)
    (measurable_const.sub (hIF.const_mul g'))]
  simp only [zero_sub, neg_sq, mul_pow]
  rw [integral_const_mul]
  exact mul_pos (pow_pos (abs_pos.2 hg') 2 |>.trans_eq (sq_abs g')) hσ

/-- **The unanchored comparison on the log scale**: for `m₀ > 0` and `σ² > 0`, the bootstrap
intervals of `log c - log m*` cover `log c - log m₀` with probability tending to `1 - α`. -/
theorem tendsto_bootstrapUnanchored_log_coverage [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)}) (a : Bool)
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0))) (c : ℝ)
    (hm : 0 < tiltArmMean (P.map (O 0)) φ t a (tiltMinimizer (P.map (O 0)) φ t))
    (hσ : 0 < weightedArmVariance (P.map (O 0)) φ t a) {α z : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun n => P.real {ω | Real.log c - Real.log (tiltArmMean (P.map (O 0)) φ t a
        (tiltMinimizer (P.map (O 0)) φ t)) ∈ percentileInterval (bootstrapLaw
          (fun n y => Real.log c - Real.log (bootstrapArmMean φ t a n y)) O n ω) α}) atTop
        (𝓝 (1 - α)) ∧
      Tendsto (fun n => P.real {ω | Real.log c - Real.log (tiltArmMean (P.map (O 0)) φ t a
        (tiltMinimizer (P.map (O 0)) φ t)) ∈ basicInterval (bootstrapLaw
          (fun n y => Real.log c - Real.log (bootstrapArmMean φ t a n y)) O n ω)
            (Real.log c - Real.log (sampleBalancedArmMean φ t O a n ω)) α}) atTop
        (𝓝 (1 - α)) :=
  tendsto_bootstrapUnanchored_comp_coverage hO hφ hB hδ hmargin a hq hy c Real.measurable_log
    (Real.hasStrictDerivAt_log hm.ne') (inv_ne_zero hm.ne') hσ hα hz

/-- The logit `x ↦ log (x / (1 - x))` is measurable. -/
theorem measurable_logitMap : Measurable fun x : ℝ => Real.log (x / (1 - x)) :=
  Real.measurable_log.comp (measurable_id.div (measurable_const.sub measurable_id))

/-- **The unanchored comparison on the logit scale**: for `0 < m₀ < 1` and `σ² > 0`, the
bootstrap intervals of `logit c - logit m*` cover `logit c - logit m₀` with probability tending
to `1 - α`, where `logit x = log (x / (1 - x))`. -/
theorem tendsto_bootstrapUnanchored_logit_coverage [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)}) (a : Bool)
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0))) (c : ℝ)
    (hm0 : 0 < tiltArmMean (P.map (O 0)) φ t a (tiltMinimizer (P.map (O 0)) φ t))
    (hm1 : tiltArmMean (P.map (O 0)) φ t a (tiltMinimizer (P.map (O 0)) φ t) < 1)
    (hσ : 0 < weightedArmVariance (P.map (O 0)) φ t a) {α z : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun n => P.real {ω | Real.log (c / (1 - c)) -
        Real.log (tiltArmMean (P.map (O 0)) φ t a (tiltMinimizer (P.map (O 0)) φ t) /
          (1 - tiltArmMean (P.map (O 0)) φ t a (tiltMinimizer (P.map (O 0)) φ t))) ∈
        percentileInterval (bootstrapLaw (fun n y => Real.log (c / (1 - c)) -
          Real.log (bootstrapArmMean φ t a n y / (1 - bootstrapArmMean φ t a n y))) O n ω) α})
        atTop (𝓝 (1 - α)) ∧
      Tendsto (fun n => P.real {ω | Real.log (c / (1 - c)) -
        Real.log (tiltArmMean (P.map (O 0)) φ t a (tiltMinimizer (P.map (O 0)) φ t) /
          (1 - tiltArmMean (P.map (O 0)) φ t a (tiltMinimizer (P.map (O 0)) φ t))) ∈
        basicInterval (bootstrapLaw (fun n y => Real.log (c / (1 - c)) -
          Real.log (bootstrapArmMean φ t a n y / (1 - bootstrapArmMean φ t a n y))) O n ω)
          (Real.log (c / (1 - c)) - Real.log (sampleBalancedArmMean φ t O a n ω /
            (1 - sampleBalancedArmMean φ t O a n ω))) α}) atTop (𝓝 (1 - α)) :=
  tendsto_bootstrapUnanchored_comp_coverage hO hφ hB hδ hmargin a hq hy c measurable_logitMap
    (hasStrictDerivAt_logit hm0 hm1) (one_div_ne_zero (mul_ne_zero hm0.ne' (by linarith))) hσ
    hα hz

/-! ### The anchored comparison -/

/-- **Bootstrap coverage of the anchored comparison on the scale `g`.** Under the hypotheses of
the asymptotic normality theorem for both arms, a measurable `g` with strict derivatives `g'_f`
at `m₀_false` and `g'_t` at `m₀_true`, and a positive limit variance
`E[(g'_f IF_false - g'_t IF_true)²] > 0`, for a contrast `d` reported in aggregate and held fixed
under resampling, the bootstrap percentile and basic intervals of
`(g(m*_false) - g(m*_true)) - d` cover `(g(m₀_false) - g(m₀_true)) - d` with probability tending
to `1 - α`. -/
theorem tendsto_bootstrapAnchored_comp_coverage [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)})
    (hq : ∀ a, 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0))) (d : ℝ)
    {g : ℝ → ℝ} (hgm : Measurable g) {gf gt : ℝ}
    (hgf : HasStrictDerivAt g gf (tiltArmMean (P.map (O 0)) φ t false
      (tiltMinimizer (P.map (O 0)) φ t)))
    (hgt : HasStrictDerivAt g gt (tiltArmMean (P.map (O 0)) φ t true
      (tiltMinimizer (P.map (O 0)) φ t)))
    (hσ : 0 < ∫ z, (gf * weightedArmInfluence (P.map (O 0)) φ t false z -
      gt * weightedArmInfluence (P.map (O 0)) φ t true z) ^ 2 ∂(P.map (O 0))) {α z : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun n => P.real {ω |
        g (tiltArmMean (P.map (O 0)) φ t false (tiltMinimizer (P.map (O 0)) φ t)) -
          g (tiltArmMean (P.map (O 0)) φ t true (tiltMinimizer (P.map (O 0)) φ t)) - d ∈
        percentileInterval (bootstrapLaw (fun n y => g (bootstrapArmMean φ t false n y) -
          g (bootstrapArmMean φ t true n y) - d) O n ω) α}) atTop (𝓝 (1 - α)) ∧
      Tendsto (fun n => P.real {ω |
        g (tiltArmMean (P.map (O 0)) φ t false (tiltMinimizer (P.map (O 0)) φ t)) -
          g (tiltArmMean (P.map (O 0)) φ t true (tiltMinimizer (P.map (O 0)) φ t)) - d ∈
        basicInterval (bootstrapLaw (fun n y => g (bootstrapArmMean φ t false n y) -
          g (bootstrapArmMean φ t true n y) - d) O n ω)
          (g (sampleBalancedArmMean φ t O false n ω) -
            g (sampleBalancedArmMean φ t O true n ω) - d) α}) atTop (𝓝 (1 - α)) := by
  obtain ⟨hlinF, hALF⟩ :=
    isBootstrapLinear_comp_bootstrapArmMean hO hφ hB hδ hmargin false (hq false) hy hgf
  obtain ⟨hlinT, hALT⟩ :=
    isBootstrapLinear_comp_bootstrapArmMean hO hφ hB hδ hmargin true (hq true) hy hgt
  have hL := (hlinF.sub hlinT).sub (IsBootstrapLinear.const P O d)
  have hA := (hALF.sub hALT).sub (IsAsymptoticallyLinear.const P O d)
  have hm : Measurable fun z => gf * weightedArmInfluence (P.map (O 0)) φ t false z -
      gt * weightedArmInfluence (P.map (O 0)) φ t true z - 0 :=
    (hALF.measurable.sub hALT.measurable).sub measurable_const
  refine hL.tendsto_coverage hO
    (fun n => ((hgm.comp (measurable_bootstrapArmMean hφ t false n)).sub
      (hgm.comp (measurable_bootstrapArmMean hφ t true n))).sub_const d) hA ?_ hα hz
  rw [integral_sq_comp_eq hO hm]
  simpa only [sub_zero] using hσ

/-- **The anchored comparison on the log scale**: for `m₀_false > 0`, `m₀_true > 0` and
`E[(IF_false / m₀_false - IF_true / m₀_true)²] > 0`, the bootstrap intervals of
`(log m*_false - log m*_true) - d` cover `(log m₀_false - log m₀_true) - d` with probability
tending to `1 - α`. -/
theorem tendsto_bootstrapAnchored_log_coverage [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)})
    (hq : ∀ a, 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0))) (d : ℝ)
    (hmf : 0 < tiltArmMean (P.map (O 0)) φ t false (tiltMinimizer (P.map (O 0)) φ t))
    (hmt : 0 < tiltArmMean (P.map (O 0)) φ t true (tiltMinimizer (P.map (O 0)) φ t))
    (hσ : 0 < ∫ z, ((tiltArmMean (P.map (O 0)) φ t false (tiltMinimizer (P.map (O 0)) φ t))⁻¹ *
      weightedArmInfluence (P.map (O 0)) φ t false z -
      (tiltArmMean (P.map (O 0)) φ t true (tiltMinimizer (P.map (O 0)) φ t))⁻¹ *
        weightedArmInfluence (P.map (O 0)) φ t true z) ^ 2 ∂(P.map (O 0))) {α z : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun n => P.real {ω |
        Real.log (tiltArmMean (P.map (O 0)) φ t false (tiltMinimizer (P.map (O 0)) φ t)) -
          Real.log (tiltArmMean (P.map (O 0)) φ t true (tiltMinimizer (P.map (O 0)) φ t)) - d ∈
        percentileInterval (bootstrapLaw (fun n y => Real.log (bootstrapArmMean φ t false n y) -
          Real.log (bootstrapArmMean φ t true n y) - d) O n ω) α}) atTop (𝓝 (1 - α)) ∧
      Tendsto (fun n => P.real {ω |
        Real.log (tiltArmMean (P.map (O 0)) φ t false (tiltMinimizer (P.map (O 0)) φ t)) -
          Real.log (tiltArmMean (P.map (O 0)) φ t true (tiltMinimizer (P.map (O 0)) φ t)) - d ∈
        basicInterval (bootstrapLaw (fun n y => Real.log (bootstrapArmMean φ t false n y) -
          Real.log (bootstrapArmMean φ t true n y) - d) O n ω)
          (Real.log (sampleBalancedArmMean φ t O false n ω) -
            Real.log (sampleBalancedArmMean φ t O true n ω) - d) α}) atTop (𝓝 (1 - α)) :=
  tendsto_bootstrapAnchored_comp_coverage hO hφ hB hδ hmargin hq hy d Real.measurable_log
    (Real.hasStrictDerivAt_log hmf.ne') (Real.hasStrictDerivAt_log hmt.ne') hσ hα hz

/-- **The anchored comparison on the logit scale**: for `m₀_false, m₀_true ∈ (0, 1)` and
`E[(g'_f IF_false - g'_t IF_true)²] > 0` with `g'(m) = 1 / (m (1 - m))`, the bootstrap intervals
of `(logit m*_false - logit m*_true) - d` cover `(logit m₀_false - logit m₀_true) - d` with
probability tending to `1 - α`. -/
theorem tendsto_bootstrapAnchored_logit_coverage [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ} (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)})
    (hq : ∀ a, 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0))) (d : ℝ)
    (hmf0 : 0 < tiltArmMean (P.map (O 0)) φ t false (tiltMinimizer (P.map (O 0)) φ t))
    (hmf1 : tiltArmMean (P.map (O 0)) φ t false (tiltMinimizer (P.map (O 0)) φ t) < 1)
    (hmt0 : 0 < tiltArmMean (P.map (O 0)) φ t true (tiltMinimizer (P.map (O 0)) φ t))
    (hmt1 : tiltArmMean (P.map (O 0)) φ t true (tiltMinimizer (P.map (O 0)) φ t) < 1)
    (hσ : 0 < ∫ z, (1 / (tiltArmMean (P.map (O 0)) φ t false (tiltMinimizer (P.map (O 0)) φ t) *
        (1 - tiltArmMean (P.map (O 0)) φ t false (tiltMinimizer (P.map (O 0)) φ t))) *
      weightedArmInfluence (P.map (O 0)) φ t false z -
      1 / (tiltArmMean (P.map (O 0)) φ t true (tiltMinimizer (P.map (O 0)) φ t) *
        (1 - tiltArmMean (P.map (O 0)) φ t true (tiltMinimizer (P.map (O 0)) φ t))) *
        weightedArmInfluence (P.map (O 0)) φ t true z) ^ 2 ∂(P.map (O 0))) {α z : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun n => P.real {ω |
        (fun x => Real.log (x / (1 - x)))
            (tiltArmMean (P.map (O 0)) φ t false (tiltMinimizer (P.map (O 0)) φ t)) -
          (fun x => Real.log (x / (1 - x)))
            (tiltArmMean (P.map (O 0)) φ t true (tiltMinimizer (P.map (O 0)) φ t)) - d ∈
        percentileInterval (bootstrapLaw (fun n y =>
          (fun x => Real.log (x / (1 - x))) (bootstrapArmMean φ t false n y) -
          (fun x => Real.log (x / (1 - x))) (bootstrapArmMean φ t true n y) - d) O n ω) α})
        atTop (𝓝 (1 - α)) ∧
      Tendsto (fun n => P.real {ω |
        (fun x => Real.log (x / (1 - x)))
            (tiltArmMean (P.map (O 0)) φ t false (tiltMinimizer (P.map (O 0)) φ t)) -
          (fun x => Real.log (x / (1 - x)))
            (tiltArmMean (P.map (O 0)) φ t true (tiltMinimizer (P.map (O 0)) φ t)) - d ∈
        basicInterval (bootstrapLaw (fun n y =>
          (fun x => Real.log (x / (1 - x))) (bootstrapArmMean φ t false n y) -
          (fun x => Real.log (x / (1 - x))) (bootstrapArmMean φ t true n y) - d) O n ω)
          ((fun x => Real.log (x / (1 - x))) (sampleBalancedArmMean φ t O false n ω) -
            (fun x => Real.log (x / (1 - x))) (sampleBalancedArmMean φ t O true n ω) - d) α})
        atTop (𝓝 (1 - α)) :=
  tendsto_bootstrapAnchored_comp_coverage hO hφ hB hδ hmargin hq hy d measurable_logitMap
    (hasStrictDerivAt_logit hmf0 hmf1) (hasStrictDerivAt_logit hmt0 hmt1) hσ hα hz

end PopulationAdjustment

end CausalInference
