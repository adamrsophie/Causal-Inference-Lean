/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import CausalInference.NetworkMetaAnalysis.ProbitAggregation
public import CausalInference.Estimation.PosteriorLimitCoverage

/-!
# Counting significant studies against pooling them

A forest plot shows several studies of the same comparison. Counting how many of them are
statistically significant ("vote counting") is a poor summary when each study has low power,
while a pooled test of the same studies gains power as studies accrue.

## Main definitions

* `voteFraction Z c k`: the fraction of the first `k` studies whose test statistic exceeds `c`.

## Main results

* `measure_biInter_significant`: with independent test statistics and a common power `p`, all
  studies of a set `s` are significant with probability `p ^ #s`.
  `measure_both_significant_example`: two independent studies with power `0.4` are both
  significant with probability `0.16`.
* `tendsto_measure_voteFraction_ge`: if each study is significant with probability `p < θ`,
  the probability that at least a fraction `θ` of `k` independent studies is significant tends
  to `0` as `k → ∞` (strong law of large numbers).
* `measureReal_gt_of_hasLaw_gaussian`: `P(Z > c) = 1 - Φ(c - m)` for `Z ∼ N(m, 1)`.
* `studyPower_lt_half_iff`: a one sided test at critical value `c` of a study whose statistic
  is `N(δ, 1)` has power below one half iff `δ < c`.
* `tendsto_measureReal_pooled_gt`: if the pooled statistic of `k` studies is
  `N(√k δ, 1)` with `δ > 0`, the power of the pooled test tends to `1`.
* `voteFraction_majority_example`: in a model with independent studies of power `0.4`, the
  probability that at least half of `k` studies are significant tends to `0`.

## References

* J. P. A. Ioannidis, N. A. Patsopoulos and H. R. Rothstein, *Reasons or excuses for avoiding
  meta-analysis in forest plots*, BMJ 336 (2008), 1413 to 1415.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped Topology ENNReal NNReal

namespace CausalInference

namespace SignificanceSelection

open BiasAnalysis.Distributions NetworkMetaAnalysis PosteriorLimit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The significance indicator `1{c < x}` of a test statistic `x`. -/
noncomputable def signif (c x : ℝ) : ℝ := (Ioi c).indicator (fun _ => (1 : ℝ)) x

lemma measurable_signif (c : ℝ) : Measurable (signif c) :=
  measurable_const.indicator measurableSet_Ioi

/-- The fraction of the first `k` studies whose test statistic exceeds `c`. -/
noncomputable def voteFraction (Z : ℕ → Ω → ℝ) (c : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range k, signif c (Z i ω)) / k

/-- **All studies significant.** For independent test statistics `Z i` with common power
`p = P(Z i > c)`, the probability that every study of `s` is significant is `p ^ #s`. -/
theorem measure_biInter_significant {ι : Type*} {Z : ι → Ω → ℝ} (hind : iIndepFun Z μ)
    {c : ℝ} {p : ℝ≥0∞} (hp : ∀ i, μ {ω | c < Z i ω} = p) (s : Finset ι) :
    μ (⋂ i ∈ s, {ω | c < Z i ω}) = p ^ s.card := by
  rw [hind.meas_biInter (S := s) (s := fun i => {ω | c < Z i ω})
    (fun i _ => ⟨Ioi c, measurableSet_Ioi, rfl⟩)]
  simp [hp]

lemma integral_signif [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) (c : ℝ) :
    ∫ ω, signif c (Y ω) ∂μ = μ.real {ω | c < Y ω} := by
  have h : (fun ω => signif c (Y ω)) = (Y ⁻¹' Ioi c).indicator 1 := by
    ext ω; simp [signif, Set.indicator]
  rw [h, integral_indicator_one (hY measurableSet_Ioi)]
  rfl

/-- **Vote counting fails with low power.** Let the test statistics `Z i` be independent and
identically distributed, each study significant with probability `p = P(Z 0 > c)`. If
`p < θ`, the probability that at least a fraction `θ` of the first `k` studies is significant
tends to `0`. With `θ = 1/2` and power below one half, a majority of significant studies becomes
ever less likely as studies accrue, even though every study estimates a real effect. -/
theorem tendsto_measure_voteFraction_ge [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ}
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) {c θ : ℝ}
    (hθ : μ.real {ω | c < Z 0 ω} < θ) :
    Tendsto (fun k => μ {ω | θ ≤ voteFraction Z c k ω}) atTop (𝓝 0) := by
  set X : ℕ → Ω → ℝ := fun i ω => signif c (Z i ω) with hX
  have hXm : ∀ i, Measurable (X i) := fun i => (measurable_signif c).comp (hZ i)
  have hint : Integrable (X 0) μ := by
    refine Integrable.of_bound (C := 1) (hXm 0).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    simp only [hX, signif, Set.indicator]
    split_ifs <;> simp
  have hpair : Pairwise ((· ⟂ᵢ[μ] ·) on X) := fun i j hij =>
    (hind.indepFun hij).comp (measurable_signif c) (measurable_signif c)
  have hid : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i => (hident i).comp (measurable_signif c)
  have hlaw := strong_law_ae_real X hint hpair hid
  have hmean : μ[X 0] = μ.real {ω | c < Z 0 ω} := integral_signif (hZ 0) c
  rw [hmean] at hlaw
  have hmeas : TendstoInMeasure μ (fun k ω => (∑ i ∈ Finset.range k, X i ω) / k) atTop
      (fun _ => μ.real {ω | c < Z 0 ω}) := by
    refine tendstoInMeasure_of_tendsto_ae (fun k => ?_) hlaw
    exact (Finset.measurable_sum _ fun i _ => hXm i).div_const _ |>.aestronglyMeasurable
  have h := hmeas (ENNReal.ofReal (θ - μ.real {ω | c < Z 0 ω}))
    (ENNReal.ofReal_pos.2 (by linarith))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun k => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, voteFraction] at hω ⊢
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (le_trans (by linarith) (le_abs_self _))

/-- `P(Z > c) = 1 - Φ(c - m)` for a statistic `Z ∼ N(m, 1)`. -/
theorem measureReal_gt_of_hasLaw_gaussian {Z : Ω → ℝ} {m : ℝ}
    (hZ : HasLaw Z (gaussianReal m 1) μ) (c : ℝ) :
    μ.real {ω | c < Z ω} = 1 - cdf (gaussianReal 0 1) (c - m) := by
  have hpre : μ.real {ω | c < Z ω} = (gaussianReal m 1).real (Ioi c) := by
    rw [← hZ.map_eq, map_measureReal_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ioi]
    rfl
  have hcdf := cdf_gaussianReal_affine m one_pos (v := 1) (by simp) (c - m)
  rw [show m + 1 * (c - m) = c by ring] at hcdf
  rw [hpre, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, hcdf]

/-- **Low power of a single study.** A one sided test at critical value `c` of a study whose
statistic is `N(δ, 1)` has power `1 - Φ(c - δ)`, which is below one half iff `δ < c`. -/
theorem studyPower_lt_half_iff {δ c : ℝ} :
    1 - cdf (gaussianReal 0 1) (c - δ) < 1 / 2 ↔ δ < c := by
  have h0 : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
    have := cdf_gaussianReal_zero_one_neg 0
    rw [neg_zero] at this
    linarith
  rw [show (1 : ℝ) - cdf (gaussianReal 0 1) (c - δ) < 1 / 2 ↔
      cdf (gaussianReal 0 1) 0 < cdf (gaussianReal 0 1) (c - δ) by
    constructor <;> intro h <;> linarith, strictMono_cdf_gaussianReal.lt_iff_lt]
  constructor <;> intro h <;> linarith

/-- **Pooling gains power.** If the pooled statistic of `k` studies has law `N(√k δ, 1)` with
`δ > 0` (for instance the scaled sum `(Z₀ + ⋯ + Z_{k-1}) / √k` of independent `N(δ, 1)` study
statistics), the power `P(T_k > c) = 1 - Φ(c - √k δ)` of the pooled test tends to `1`. -/
theorem tendsto_measureReal_pooled_gt {T : ℕ → Ω → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hT : ∀ k : ℕ, HasLaw (T k) (gaussianReal (√k * δ) 1) μ) (c : ℝ) :
    Tendsto (fun k => μ.real {ω | c < T k ω}) atTop (𝓝 1) := by
  simp_rw [fun k => measureReal_gt_of_hasLaw_gaussian (hT k) c]
  have hs : Tendsto (fun k : ℕ => c - √k * δ) atTop atBot := by
    have h1 : Tendsto (fun k : ℕ => √(k : ℝ) * δ) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hδ
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left _ c (tendsto_neg_atTop_atBot.comp h1)
  have h := (tendsto_cdf_atBot (μ := gaussianReal 0 1)).comp hs
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-! ### A model of independent studies -/

/-- Independent uniform draws `U₀, U₁, …` on `[0, 1]`. -/
noncomputable def uniformSeqLaw : Measure (ℕ → unitInterval) :=
  Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)

instance : IsProbabilityMeasure uniformSeqLaw := by
  unfold uniformSeqLaw; infer_instance

/-- Study statistics with power `p`: `Zᵢ = 1` if `Uᵢ < p` and `0` otherwise, tested at the
critical value `1/2`. -/
noncomputable def powerSeq (p : ℝ) (i : ℕ) (ω : ℕ → unitInterval) : ℝ :=
  if (ω i : ℝ) < p then 1 else 0

lemma measurable_powerSeq (p : ℝ) (i : ℕ) : Measurable (powerSeq p i) := by
  unfold powerSeq
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt (by fun_prop) measurable_const

lemma iIndepFun_powerSeq (p : ℝ) : iIndepFun (powerSeq p) uniformSeqLaw := by
  have h := iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure unitInterval))
    (X := fun _ (u : unitInterval) => if (u : ℝ) < p then (1 : ℝ) else 0)
    (fun _ => Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const)
  exact h

lemma measure_powerSeq_gt {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (i : ℕ) :
    uniformSeqLaw {ω | (1 / 2 : ℝ) < powerSeq p i ω} = ENNReal.ofReal p := by
  have hset : {ω : ℕ → unitInterval | (1 / 2 : ℝ) < powerSeq p i ω} =
      (fun ω : ℕ → unitInterval => ω i) ⁻¹' Iio ⟨p, hp⟩ := by
    ext ω
    simp only [powerSeq, Set.mem_ofPred_eq, mem_preimage, mem_Iio]
    split_ifs with h
    · simp only [show (1 / 2 : ℝ) < 1 by norm_num, true_iff]
      exact h
    · simp only [show ¬ ((1 / 2 : ℝ) < 0) by norm_num, false_iff]
      exact h
  rw [hset, ← Measure.map_apply (by fun_prop) measurableSet_Iio, uniformSeqLaw,
    Measure.infinitePi_map_eval, unitInterval.volume_Iio]

lemma identDistrib_powerSeq (p : ℝ) (i : ℕ) :
    IdentDistrib (powerSeq p i) (powerSeq p 0) uniformSeqLaw uniformSeqLaw := by
  have hmap : ∀ j, uniformSeqLaw.map (powerSeq p j) =
      (volume : Measure unitInterval).map (fun u : unitInterval =>
        if (u : ℝ) < p then (1 : ℝ) else 0) := by
    intro j
    have hm : Measurable fun u : unitInterval => if (u : ℝ) < p then (1 : ℝ) else 0 :=
      Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const
        measurable_const
    rw [show powerSeq p j = (fun u : unitInterval => if (u : ℝ) < p then (1 : ℝ) else 0) ∘
        (fun ω : ℕ → unitInterval => ω j) from rfl,
      ← Measure.map_map hm (by fun_prop), uniformSeqLaw, Measure.infinitePi_map_eval]
  exact ⟨(measurable_powerSeq p i).aemeasurable, (measurable_powerSeq p 0).aemeasurable,
    by rw [hmap, hmap]⟩

/-- **Two studies with power `0.4`.** Both are significant with probability `0.4² = 0.16`. -/
theorem measure_both_significant_example :
    uniformSeqLaw (⋂ i ∈ ({0, 1} : Finset ℕ), {ω | (1 / 2 : ℝ) < powerSeq (2 / 5) i ω}) =
      ENNReal.ofReal (4 / 25) := by
  have hp : (2 / 5 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [measure_biInter_significant (iIndepFun_powerSeq _) (measure_powerSeq_gt hp),
    Finset.card_pair zero_ne_one, ← ENNReal.ofReal_pow (by norm_num)]
  norm_num

/-- **Majority vote with power `0.4`.** With independent studies of power `0.4`, the
probability that at least half of the first `k` studies is significant tends to `0`. -/
theorem voteFraction_majority_example :
    Tendsto (fun k =>
      uniformSeqLaw {ω | (1 / 2 : ℝ) ≤ voteFraction (powerSeq (2 / 5)) (1 / 2) k ω}) atTop
      (𝓝 0) := by
  have hp : (2 / 5 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine tendsto_measure_voteFraction_ge (measurable_powerSeq _) (iIndepFun_powerSeq _)
    (identDistrib_powerSeq _) ?_
  rw [measureReal_def, measure_powerSeq_gt hp, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- **Pooled power with standardized effect `1/2` at `c = 1.96`.** For the statistic
`T_k = U + √k / 2` with `U ∼ N(0, 1)`, the power `P(T_k > 1.96)` tends to `1`. -/
theorem pooledPower_example :
    Tendsto (fun k : ℕ => (gaussianReal 0 1).real {x | 1.96 < x + √k * (1 / 2)}) atTop
      (𝓝 1) := by
  refine tendsto_measureReal_pooled_gt (δ := 1 / 2) (by norm_num)
    (fun k => ⟨by fun_prop, ?_⟩) 1.96
  rw [gaussianReal_map_add_const, zero_add]

end SignificanceSelection

end CausalInference
