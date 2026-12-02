/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.EmpiricalLawMonteCarlo
public import CausalInference.BiasAnalysis.Distributions

/-!
# Probabilistic bias analysis by Monte Carlo simulation

A probabilistic bias analysis draws bias parameters `B₁, B₂, …` i.i.d. from a prior `π`, computes
the bias adjusted estimate `adj x Bᵢ` for the conventional estimate `x`, and summarizes the draws
by their empirical distribution: the median and the `α/2` and `1 - α/2` quantiles (the simulation
interval) and the mean. With random error, each draw also adds `s Zᵢ`, `Zᵢ ~ N(0, 1)`, `s` the
conventional standard error on the log scale.

## Main results

* `tendstoUniformly_ae_cdf_empiricalMeasure`: **the Glivenko-Cantelli theorem.** For an i.i.d.
  real sample, almost surely the empirical cdf converges to the cdf uniformly on `ℝ`. The proof
  brackets every point between quantiles at the levels `j / k` and applies the strong law at these
  countably many points, both to `Iic` and to `Iio`.
* `continuousAt_quantile_of_strictMono`: a strictly increasing cdf, such as a normal one, has a
  quantile function continuous on `(0, 1)`.
* `strict_crossing_of_continuousAt_quantile`: if the quantile function is continuous at
  `p ∈ (0, 1)`, the cdf crosses `p` strictly at `quantile μ p`; so
  `tendsto_ae_quantile_of_continuousAt` gives almost sure convergence of the empirical quantile,
  and `tendsto_ae_simulationInterval` that of the simulation interval.
* `hasLaw_adjusted`, `tendstoUniformly_ae_cdf_adjusted`, `tendsto_ae_quantile_adjusted`,
  `tendsto_ae_mean_adjusted`: the adjusted draws are i.i.d. with law the push forward `π.map
  (adj x)`, and the three limits hold for them.
* `map_adjusted_add_eq_conv`: with random error, the law of a draw is the convolution
  `π.map (adj x) ∗ N(0, s²)`; `tendstoUniformly_ae_cdf_randomError`,
  `tendsto_ae_quantile_randomError` and `tendsto_ae_mean_randomError` give the limits.

## References

* M. P. Fox, R. F. MacLehose and T. L. Lash (2021), *Applying Quantitative Bias Analysis to
  Epidemiologic Data*, second edition, Springer.
* A. W. van der Vaart (1998), *Asymptotic Statistics*, chapter 19 (the Glivenko-Cantelli theorem)
  and chapter 21 (quantiles).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace CausalInference

namespace BiasAnalysis

namespace ProbabilisticMonteCarlo

open Distributions EmpiricalLaw

/-! ### Bracketing by quantiles -/

/-- At a level `u ∈ (0, 1)`, the cdf at the quantile is at least `u`. -/
lemma le_measureReal_Iic_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : u ≤ μ.real (Iic (quantile μ u)) := by
  rw [← cdf_eq_real]
  exact (quantile_le_iff hu _).1 le_rfl

/-- At a level `u ∈ (0, 1)`, the mass strictly below the quantile is at most `u`. -/
lemma measureReal_Iio_quantile_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : μ.real (Iio (quantile μ u)) ≤ u := by
  set q := quantile μ u
  have hU : Iio q = ⋃ m : ℕ, Iic (q - 1 / ((m : ℝ) + 1)) := by
    ext x
    simp only [mem_Iio, mem_iUnion, mem_Iic]
    constructor
    · intro hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
      exact ⟨m, by linarith⟩
    · rintro ⟨m, hm⟩
      have : 0 < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  have hle : ∀ m : ℕ, μ (Iic (q - 1 / ((m : ℝ) + 1))) ≤ ENNReal.ofReal u := by
    intro m
    have hlt : cdf μ (q - 1 / ((m : ℝ) + 1)) < u := by
      by_contra h
      have := (quantile_le_iff hu _).2 (not_lt.1 h)
      have : 0 < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    rw [cdf_eq_real] at hlt
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hlt.le
  have hmono : Monotone fun m : ℕ ↦ Iic (q - 1 / ((m : ℝ) + 1)) := by
    intro i j hij x hx
    simp only [mem_Iic] at hx ⊢
    refine hx.trans (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) ?_) q)
    exact_mod_cast Nat.add_le_add_right hij 1
  have hμ : μ (Iio q) ≤ ENNReal.ofReal u := by
    rw [hU, hmono.measure_iUnion]
    exact iSup_le hle
  exact ENNReal.toReal_le_of_le_ofReal (hu.1.le) hμ

/-- **The bracketing bound.** Let `μ` and `ν` be probability measures on `ℝ`, `k ≥ 1` and
`δ ≥ 0`. If at every quantile `q_j = quantile μ (j / k)`, `0 < j < k`, both `ν(-∞, q_j]` and
`ν(-∞, q_j)` are within `δ` of the corresponding `μ` masses, then the cdfs are within
`1 / k + δ` everywhere. -/
theorem abs_measureReal_Iic_sub_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ)
    (hIic : ∀ j ∈ Finset.Ioo 0 k, |ν.real (Iic (quantile μ (j / k))) -
      μ.real (Iic (quantile μ (j / k)))| ≤ δ)
    (hIio : ∀ j ∈ Finset.Ioo 0 k, |ν.real (Iio (quantile μ (j / k))) -
      μ.real (Iio (quantile μ (j / k)))| ≤ δ) (t : ℝ) :
    |ν.real (Iic t) - μ.real (Iic t)| ≤ 1 / k + δ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set c := μ.real (Iic t) with hc
  have hc0 : 0 ≤ c := measureReal_nonneg
  have hc1 : c ≤ 1 := measureReal_le_one
  have hν0 : 0 ≤ ν.real (Iic t) := measureReal_nonneg
  have hν1 : ν.real (Iic t) ≤ 1 := measureReal_le_one
  have hcdf : cdf μ t = c := cdf_eq_real μ t
  have hlev : ∀ j : ℕ, 0 < j → j < k → (j : ℝ) / k ∈ Ioo (0 : ℝ) 1 := by
    intro j hj hjk
    refine ⟨by positivity, (div_lt_one hk').2 (by exact_mod_cast hjk)⟩
  rw [abs_le]
  constructor
  · -- lower bound on `ν`
    set j := min ⌊k * c⌋₊ (k - 1) with hj
    have hjc : (j : ℝ) ≤ k * c :=
      (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (by positivity))
    have hjc' : k * c - 1 ≤ j := by
      rcases le_total ⌊k * c⌋₊ (k - 1) with h | h
      · rw [hj, min_eq_left h]
        linarith [Nat.lt_floor_add_one (k * c)]
      · rw [hj, min_eq_right h, Nat.cast_sub hk]
        push_cast
        nlinarith
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0] at hjc'
      push_cast at hjc'
      have : c ≤ 1 / k := by rw [le_div_iff₀ hk']; linarith
      linarith
    · have hjk : j < k := lt_of_le_of_lt (min_le_right _ _) (by omega)
      have hu := hlev j hpos hjk
      have hq : quantile μ (j / k) ≤ t :=
        (quantile_le_iff hu t).2 (by rw [hcdf, div_le_iff₀ hk']; linarith)
      have h1 := le_measureReal_Iic_quantile μ hu
      have h2 := (abs_le.1 (hIic j (Finset.mem_Ioo.2 ⟨hpos, hjk⟩))).1
      have h3 : ν.real (Iic (quantile μ (j / k))) ≤ ν.real (Iic t) :=
        measureReal_mono (Iic_subset_Iic.2 hq)
      have h4 : c - 1 / k ≤ (j : ℝ) / k := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hk']
        linarith
      linarith
  · -- upper bound on `ν`
    set j := ⌊k * c⌋₊ + 1 with hj
    have hjc : k * c < j := by rw [hj]; push_cast; exact Nat.lt_floor_add_one _
    have hjc' : (j : ℝ) ≤ k * c + 1 := by
      rw [hj]; push_cast; linarith [Nat.floor_le (show 0 ≤ k * c by positivity)]
    rcases lt_or_ge j k with hjk | hjk
    · have hu := hlev j (by omega) hjk
      have hlt : t < quantile μ (j / k) := by
        by_contra h
        have := (quantile_le_iff hu t).1 (not_lt.1 h)
        rw [hcdf, div_le_iff₀ hk'] at this
        linarith
      have h1 := measureReal_Iio_quantile_le μ hu
      have h2 := (abs_le.1 (hIio j (Finset.mem_Ioo.2 ⟨by omega, hjk⟩))).2
      have h3 : ν.real (Iic t) ≤ ν.real (Iio (quantile μ (j / k))) :=
        measureReal_mono (Iic_subset_Iio.2 hlt)
      have h4 : (j : ℝ) / k ≤ c + 1 / k := by
        rw [div_le_iff₀ hk', add_mul, one_div_mul_cancel hk'.ne']
        linarith
      linarith
    · have : (k : ℝ) ≤ j := by exact_mod_cast hjk
      have : 1 - c ≤ 1 / k := by
        rw [le_div_iff₀ hk']
        nlinarith
      linarith

/-! ### The Glivenko-Cantelli theorem -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The Glivenko-Cantelli theorem.** For an i.i.d. real sample `D` under a probability measure,
almost surely the empirical cdf `t ↦ n⁻¹ #{i < n | Dᵢ ≤ t}` converges to the cdf of `D₀`
uniformly in `t ∈ ℝ`. -/
theorem tendstoUniformly_ae_cdf_empiricalMeasure [IsProbabilityMeasure P] {D : ℕ → Ω → ℝ}
    (hD : IsIIDSample D P) :
    ∀ᵐ ω ∂P, TendstoUniformly (fun n t ↦ cdf (empiricalMeasure D n ω) t)
      (cdf (P.map (D 0))) atTop := by
  set μ := P.map (D 0)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hD.aemeasurable 0)).2 inferInstance
  have hall : ∀ᵐ ω ∂P, ∀ k j : ℕ,
      Tendsto (fun n ↦ (empiricalMeasure D n ω).real (Iic (quantile μ (j / k)))) atTop
        (𝓝 (μ.real (Iic (quantile μ (j / k))))) ∧
      Tendsto (fun n ↦ (empiricalMeasure D n ω).real (Iio (quantile μ (j / k)))) atTop
        (𝓝 (μ.real (Iio (quantile μ (j / k))))) :=
    ae_all_iff.2 fun k ↦ ae_all_iff.2 fun j ↦
      (tendsto_ae_empiricalMeasure_real hD measurableSet_Iic).and
        (tendsto_ae_empiricalMeasure_real hD measurableSet_Iio)
  filter_upwards [hall] with ω hω
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  have hev : ∀ᶠ n in atTop, ∀ j ∈ Finset.Ioo 0 (k + 1),
      |(empiricalMeasure D n ω).real (Iic (quantile μ (j / ((k + 1 : ℕ) : ℝ)))) -
          μ.real (Iic (quantile μ (j / ((k + 1 : ℕ) : ℝ))))| ≤ ε / 2 ∧
        |(empiricalMeasure D n ω).real (Iio (quantile μ (j / ((k + 1 : ℕ) : ℝ)))) -
          μ.real (Iio (quantile μ (j / ((k + 1 : ℕ) : ℝ))))| ≤ ε / 2 := by
    rw [eventually_all_finset]
    intro j _
    obtain ⟨h1, h2⟩ := hω (k + 1) j
    filter_upwards [Metric.tendsto_nhds.1 h1 (ε / 2) (half_pos hε),
      Metric.tendsto_nhds.1 h2 (ε / 2) (half_pos hε)] with n hn1 hn2
    exact ⟨(Real.dist_eq _ _ ▸ hn1).le, (Real.dist_eq _ _ ▸ hn2).le⟩
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1 t
  have : NeZero n := ⟨by omega⟩
  have hb := abs_measureReal_Iic_sub_le μ (empiricalMeasure D n ω) (k := k + 1) (by omega)
    (half_pos hε).le (fun j hj ↦ (hn j hj).1) (fun j hj ↦ (hn j hj).2) t
  rw [cdf_eq_real, cdf_eq_real, Real.dist_eq, abs_sub_comm]
  push_cast at hb
  linarith

/-! ### Empirical quantiles and the simulation interval -/

/-- **Continuity of the quantile function gives a strict crossing.** If `p ∈ (0, 1)` and the
quantile function of a probability measure `μ` is continuous at `p`, then for every `ε > 0`,
`F(q - ε) < p < F(q + ε)` at `q = quantile μ p`. -/
theorem strict_crossing_of_continuousAt_quantile (μ : Measure ℝ) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hc : ContinuousAt (quantile μ) p) {ε : ℝ} (hε : 0 < ε) :
    cdf μ (quantile μ p - ε) < p ∧ p < cdf μ (quantile μ p + ε) := by
  constructor
  · by_contra h
    have := (quantile_le_iff hp _).2 (not_lt.1 h)
    linarith
  · by_contra h
    push Not at h
    have hev : ∀ᶠ u in 𝓝[>] p, quantile μ u < quantile μ p + ε ∧ u ∈ Ioo p 1 := by
      refine ((hc.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (lt_add_of_pos_right _ hε))).and ?_
      exact Ioo_mem_nhdsGT hp.2
    obtain ⟨u, hu1, hu2⟩ := hev.exists
    have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨hp.1.trans hu2.1, hu2.2⟩
    have : ¬ quantile μ u ≤ quantile μ p + ε := by
      rw [quantile_le_iff hu]
      linarith [hu2.1]
    exact this hu1.le

/-- **A strictly increasing cdf has a continuous quantile function** on `(0, 1)`. -/
theorem continuousAt_quantile_of_strictMono (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmono : StrictMono (cdf μ)) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (quantile μ) p := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set q := quantile μ p
  have hlo : cdf μ (q - ε / 2) < p := by
    by_contra h
    have := (quantile_le_iff hp _).2 (not_lt.1 h)
    linarith
  have hhi : p < cdf μ (q + ε / 2) :=
    lt_of_le_of_lt ((quantile_le_iff hp q).1 le_rfl) (hmono (by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    ((isOpen_Ioo (a := cdf μ (q - ε / 2)) (b := cdf μ (q + ε / 2))).inter isOpen_Ioo)
    p ⟨⟨hlo, hhi⟩, hp⟩
  refine ⟨δ, hδ, fun u hu ↦ ?_⟩
  obtain ⟨⟨h1, h2⟩, hu01⟩ := hball hu
  have hup : quantile μ u ≤ q + ε / 2 := (quantile_le_iff hu01 _).2 h2.le
  have hdown : q - ε / 2 < quantile μ u := by
    by_contra h
    have := (quantile_le_iff hu01 _).1 (not_lt.1 h)
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Convergence of the empirical quantile.** For an i.i.d. real sample and a level
`p ∈ (0, 1)` at which the quantile function of the law of `D₀` is continuous, almost surely the
empirical `p` quantile converges to the `p` quantile. -/
theorem tendsto_ae_quantile_of_continuousAt [IsProbabilityMeasure P] {D : ℕ → Ω → ℝ}
    (hD : IsIIDSample D P) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hc : ContinuousAt (quantile (P.map (D 0))) p) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ quantile (empiricalMeasure D n ω) p) atTop
      (𝓝 (quantile (P.map (D 0)) p)) :=
  tendsto_ae_quantile_empiricalMeasure hD
    (fun _ hε ↦ (strict_crossing_of_continuousAt_quantile _ hp hc hε).1)
    (fun _ hε ↦ (strict_crossing_of_continuousAt_quantile _ hp hc hε).2)

/-- **Convergence of the simulation interval.** For `α ∈ (0, 1)` with the quantile function of
the law of `D₀` continuous at `α / 2` and `1 - α / 2`, almost surely both endpoints of the
empirical `1 - α` simulation interval converge. -/
theorem tendsto_ae_simulationInterval [IsProbabilityMeasure P] {D : ℕ → Ω → ℝ}
    (hD : IsIIDSample D P) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hlo : ContinuousAt (quantile (P.map (D 0))) (α / 2))
    (hhi : ContinuousAt (quantile (P.map (D 0))) (1 - α / 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (quantile (empiricalMeasure D n ω) (α / 2),
      quantile (empiricalMeasure D n ω) (1 - α / 2))) atTop
      (𝓝 (quantile (P.map (D 0)) (α / 2), quantile (P.map (D 0)) (1 - α / 2))) := by
  have h1 : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have h2 : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  filter_upwards [tendsto_ae_quantile_of_continuousAt hD h1 hlo,
    tendsto_ae_quantile_of_continuousAt hD h2 hhi] with ω ha hb
  exact ha.prodMk_nhds hb

/-! ### Bias adjusted draws -/

variable {𝓑 : Type*} [MeasurableSpace 𝓑]

/-- **The law of an adjusted draw.** If the bias parameters `Bᵢ` are i.i.d. with law `π` and the
adjustment `adj x` of the conventional estimate `x` is measurable, the adjusted draws
`adj x Bᵢ` are i.i.d. with law the push forward `π.map (adj x)`. -/
theorem hasLaw_adjusted {B : ℕ → Ω → 𝓑} (hB : IsIIDSample B P) {π : Measure 𝓑}
    (hπ : HasLaw (B 0) π P) {adj : ℝ → 𝓑 → ℝ} {x : ℝ} (hadj : Measurable (adj x)) :
    IsIIDSample (fun i ω ↦ adj x (B i ω)) P ∧
      HasLaw (fun ω ↦ adj x (B 0 ω)) (π.map (adj x)) P :=
  ⟨hB.comp hadj, HasLaw.comp ⟨hadj.aemeasurable, rfl⟩ hπ⟩

/-- **The empirical cdf of the adjusted draws converges uniformly** almost surely to the cdf of
`π.map (adj x)`. -/
theorem tendstoUniformly_ae_cdf_adjusted [IsProbabilityMeasure P] {B : ℕ → Ω → 𝓑}
    (hB : IsIIDSample B P) {π : Measure 𝓑} (hπ : HasLaw (B 0) π P) {adj : ℝ → 𝓑 → ℝ} {x : ℝ}
    (hadj : Measurable (adj x)) :
    ∀ᵐ ω ∂P, TendstoUniformly
      (fun n t ↦ cdf (empiricalMeasure (fun i ω ↦ adj x (B i ω)) n ω) t)
      (cdf (π.map (adj x))) atTop := by
  obtain ⟨hA, hlaw⟩ := hasLaw_adjusted hB hπ hadj
  have h := tendstoUniformly_ae_cdf_empiricalMeasure hA
  rwa [hlaw.map_eq] at h

/-- **The empirical quantiles of the adjusted draws converge** almost surely at every level
`p ∈ (0, 1)` where the quantile function of `π.map (adj x)` is continuous. -/
theorem tendsto_ae_quantile_adjusted [IsProbabilityMeasure P] {B : ℕ → Ω → 𝓑}
    (hB : IsIIDSample B P) {π : Measure 𝓑} (hπ : HasLaw (B 0) π P) {adj : ℝ → 𝓑 → ℝ} {x : ℝ}
    (hadj : Measurable (adj x)) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hc : ContinuousAt (quantile (π.map (adj x))) p) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ quantile (empiricalMeasure (fun i ω ↦ adj x (B i ω)) n ω) p)
      atTop (𝓝 (quantile (π.map (adj x)) p)) := by
  obtain ⟨hA, hlaw⟩ := hasLaw_adjusted hB hπ hadj
  rw [← hlaw.map_eq] at hc ⊢
  exact tendsto_ae_quantile_of_continuousAt hA hp hc

/-- **The Monte Carlo mean of the adjusted draws converges** almost surely to `∫ adj x dπ` when
`adj x` is `π` integrable. -/
theorem tendsto_ae_mean_adjusted [IsProbabilityMeasure P] {B : ℕ → Ω → 𝓑}
    (hB : IsIIDSample B P) {π : Measure 𝓑} (hπ : HasLaw (B 0) π P) {adj : ℝ → 𝓑 → ℝ} {x : ℝ}
    (hadj : Measurable (adj x)) (hint : Integrable (adj x) π) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ sampleMean (adj x) B n ω) atTop (𝓝 (∫ b, adj x b ∂π)) := by
  have hi : Integrable (fun ω ↦ adj x (B 0 ω)) P := hπ.integrable_comp hint
  have hval : P[fun ω ↦ adj x (B 0 ω)] = ∫ b, adj x b ∂π :=
    hπ.integral_comp (f := adj x) hint.aestronglyMeasurable
  filter_upwards [hB.tendsto_ae_smul_sum hadj hi] with ω hω
  rw [← hval]
  simpa only [smul_eq_mul, sampleMean] using hω

/-! ### Random error -/

/-- **The law of a draw with random error is a convolution.** If `(B, Z)` has law
`π ⊗ N(0, 1)` with `π` a probability measure, then `adj x B + s Z` has law
`π.map (adj x) ∗ N(0, s²)`. -/
theorem map_adjusted_add_eq_conv {π : Measure 𝓑} [IsProbabilityMeasure π] {adj : ℝ → 𝓑 → ℝ}
    {x : ℝ} (hadj : Measurable (adj x)) (s : ℝ) :
    (π.prod (gaussianReal 0 1)).map (fun q ↦ adj x q.1 + s * q.2) =
      (π.map (adj x)).conv (gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩) := by
  have hind : IndepFun (fun q : 𝓑 × ℝ ↦ adj x q.1) (fun q ↦ s * q.2)
      (π.prod (gaussianReal 0 1)) :=
    have hX : HasLaw (Prod.fst : 𝓑 × ℝ → 𝓑) π (π.prod (gaussianReal 0 1)) :=
      ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
    have hY : HasLaw (Prod.snd : 𝓑 × ℝ → ℝ) (gaussianReal 0 1) (π.prod (gaussianReal 0 1)) :=
      ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
    ((indepFun_iff_hasLaw_prodMk_prod hX hY).2 ⟨aemeasurable_id, Measure.map_id⟩).comp hadj
      (measurable_const_mul s)
  have h := hind.map_add_eq_map_conv_map₀ (hadj.comp measurable_fst).aemeasurable
    (measurable_snd.const_mul s).aemeasurable
  have h1 : (π.prod (gaussianReal 0 1)).map (adj x ∘ Prod.fst) = π.map (adj x) := by
    rw [← Measure.map_map hadj measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have h2 : (π.prod (gaussianReal 0 1)).map ((fun y ↦ s * y) ∘ Prod.snd) =
      gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩ := by
    rw [← Measure.map_map (measurable_const_mul s) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, gaussianReal_map_const_mul]
    congr 1
    · ring
    · exact mul_one _
  rw [← h1, ← h2]
  exact h

/-- The draws with random error: `adj x Bᵢ + s Zᵢ`. -/
noncomputable def randomErrorDraw (adj : ℝ → 𝓑 → ℝ) (x s : ℝ) (q : 𝓑 × ℝ) : ℝ :=
  adj x q.1 + s * q.2

/-- **The draws with random error are i.i.d. with the convolution law.** -/
theorem hasLaw_randomErrorDraw {W : ℕ → Ω → 𝓑 × ℝ} (hW : IsIIDSample W P) {π : Measure 𝓑}
    [IsProbabilityMeasure π] (hπ : HasLaw (W 0) (π.prod (gaussianReal 0 1)) P)
    {adj : ℝ → 𝓑 → ℝ} {x : ℝ} (hadj : Measurable (adj x)) (s : ℝ) :
    IsIIDSample (fun i ω ↦ randomErrorDraw adj x s (W i ω)) P ∧
      HasLaw (fun ω ↦ randomErrorDraw adj x s (W 0 ω))
        ((π.map (adj x)).conv (gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩)) P := by
  have hm : Measurable (randomErrorDraw adj x s) :=
    (hadj.comp measurable_fst).add (measurable_snd.const_mul s)
  refine ⟨hW.comp hm, ?_⟩
  rw [← map_adjusted_add_eq_conv hadj s]
  exact HasLaw.comp ⟨hm.aemeasurable, rfl⟩ hπ

/-- **Glivenko-Cantelli with random error**: almost surely the empirical cdf of the draws with
random error converges uniformly to the cdf of `π.map (adj x) ∗ N(0, s²)`. -/
theorem tendstoUniformly_ae_cdf_randomError [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝓑 × ℝ} (hW : IsIIDSample W P) {π : Measure 𝓑} [IsProbabilityMeasure π]
    (hπ : HasLaw (W 0) (π.prod (gaussianReal 0 1)) P) {adj : ℝ → 𝓑 → ℝ} {x : ℝ}
    (hadj : Measurable (adj x)) (s : ℝ) :
    ∀ᵐ ω ∂P, TendstoUniformly
      (fun n t ↦ cdf (empiricalMeasure (fun i ω ↦ randomErrorDraw adj x s (W i ω)) n ω) t)
      (cdf ((π.map (adj x)).conv (gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩))) atTop := by
  obtain ⟨hA, hlaw⟩ := hasLaw_randomErrorDraw hW hπ hadj s
  have h := tendstoUniformly_ae_cdf_empiricalMeasure hA
  rwa [hlaw.map_eq] at h

/-- **Empirical quantiles with random error converge** almost surely at every level
`p ∈ (0, 1)` where the quantile function of `π.map (adj x) ∗ N(0, s²)` is continuous. -/
theorem tendsto_ae_quantile_randomError [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝓑 × ℝ} (hW : IsIIDSample W P) {π : Measure 𝓑} [IsProbabilityMeasure π]
    (hπ : HasLaw (W 0) (π.prod (gaussianReal 0 1)) P) {adj : ℝ → 𝓑 → ℝ} {x : ℝ}
    (hadj : Measurable (adj x)) (s : ℝ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hc : ContinuousAt (quantile ((π.map (adj x)).conv
      (gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩))) p) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      quantile (empiricalMeasure (fun i ω ↦ randomErrorDraw adj x s (W i ω)) n ω) p) atTop
      (𝓝 (quantile ((π.map (adj x)).conv (gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩)) p)) := by
  obtain ⟨hA, hlaw⟩ := hasLaw_randomErrorDraw hW hπ hadj s
  rw [← hlaw.map_eq] at hc ⊢
  exact tendsto_ae_quantile_of_continuousAt hA hp hc

/-- **The Monte Carlo mean with random error converges** almost surely to `∫ adj x dπ`: the
random error has mean zero. -/
theorem tendsto_ae_mean_randomError [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝓑 × ℝ} (hW : IsIIDSample W P) {π : Measure 𝓑} [IsProbabilityMeasure π]
    (hπ : HasLaw (W 0) (π.prod (gaussianReal 0 1)) P) {adj : ℝ → 𝓑 → ℝ} {x : ℝ}
    (hadj : Measurable (adj x)) (hint : Integrable (adj x) π) (s : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ sampleMean (randomErrorDraw adj x s) W n ω) atTop
      (𝓝 (∫ b, adj x b ∂π)) := by
  have hm : Measurable (randomErrorDraw adj x s) :=
    (hadj.comp measurable_fst).add (measurable_snd.const_mul s)
  have hi1 : Integrable (fun q : 𝓑 × ℝ ↦ adj x q.1) (π.prod (gaussianReal 0 1)) :=
    hint.comp_fst _
  have hi2 : Integrable (fun q : 𝓑 × ℝ ↦ s * q.2) (π.prod (gaussianReal 0 1)) :=
    (((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).comp_snd π).const_mul s
  have hint' : Integrable (randomErrorDraw adj x s) (π.prod (gaussianReal 0 1)) :=
    hi1.add hi2
  have hval : ∫ q, randomErrorDraw adj x s q ∂(π.prod (gaussianReal 0 1)) =
      ∫ b, adj x b ∂π := by
    simp only [randomErrorDraw]
    rw [integral_add hi1 hi2, integral_const_mul, integral_fun_fst (f := adj x),
      integral_fun_snd (f := fun y : ℝ ↦ y), integral_id_gaussianReal]
    simp
  have hi : Integrable (fun ω ↦ randomErrorDraw adj x s (W 0 ω)) P :=
    hπ.integrable_comp hint'
  have hval' : P[fun ω ↦ randomErrorDraw adj x s (W 0 ω)] = ∫ b, adj x b ∂π := by
    rw [← hval]
    exact hπ.integral_comp (f := randomErrorDraw adj x s) hint'.aestronglyMeasurable
  filter_upwards [hW.tendsto_ae_smul_sum hm hi] with ω hω
  rw [← hval']
  simpa only [smul_eq_mul, sampleMean] using hω

end ProbabilisticMonteCarlo

end BiasAnalysis

end CausalInference
