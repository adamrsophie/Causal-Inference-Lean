/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.TriangularArrayConverse
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.TightNormed

/-!
# Two-point factors of limits

## Main definitions

* `varianceScaledBernoulli`: a centered two-point law parametrized by its signed standard
  deviation and its weight.

## Main results

* `no_standard_normal_of_two_point_factor`: an obstruction to a Gaussian limit for
  independent sums containing a two-point component of nonvanishing variance.

## References

* J. Hájek (1960), Limiting distributions in simple random sampling from a finite population,
  Publications of the Mathematical Institute of the Hungarian Academy of Sciences 5, 361 to 374.
-/

@[expose] public section

namespace CausalInference.Randomized.PopulationSequence

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

private theorem weak_subseq_of_second_moment (μ : ℕ → ProbabilityMeasure ℝ) (C : ℝ≥0∞)
    (hC : C ≠ ∞)
    (h : ∀ n, ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(μ n : Measure ℝ) ≤ C) :
    ∃ ν : ProbabilityMeasure ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ν) ∧ ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(ν : Measure ℝ) ≤ C := by
  have ht : IsTightMeasureSet {(μ n : Measure ℝ) | n} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    let R := Real.sqrt ((C / ε).toReal + 1)
    have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
    refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hεtop : ε = ∞
    · simp [hεtop]
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 2)) := by fun_prop
    have hr : ENNReal.ofReal (R ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hin : (Metric.closedBall 0 R)ᶜ ⊆ {x : ℝ | ENNReal.ofReal (R ^ 2) ≤
        ENNReal.ofReal (x ^ 2)} := by
      intro x hx
      have hx' : R < |x| := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
      exact ENNReal.ofReal_le_ofReal (by rw [← sq_abs x]; gcongr)
    have hd : C / ε < ENNReal.ofReal (R ^ 2) := by
      have ht' : C / ε ≠ ∞ := ENNReal.div_ne_top hC hε.ne'
      conv_lhs => rw [← ENNReal.ofReal_toReal ht']
      rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), show R ^ 2 = (C / ε).toReal + 1 from
        Real.sq_sqrt (by positivity)]
      linarith
    calc
      _ ≤ (μ n : Measure ℝ) {x : ℝ | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (x ^ 2)} :=
        measure_mono hin
      _ ≤ C / ENNReal.ofReal (R ^ 2) :=
        (meas_ge_le_lintegral_div hm.aemeasurable hr ENNReal.ofReal_ne_top).trans
          (ENNReal.div_le_div_right (h n) _)
      _ ≤ ε := (ENNReal.div_le_iff hr ENNReal.ofReal_ne_top).2
        (((ENNReal.div_le_iff hε.ne' hεtop).1 hd.le).trans_eq (mul_comm _ _))
  obtain ⟨ν, _, φ, hφ, hν⟩ := (isCompact_closure_of_isTightMeasureSet
    (S := Set.range μ) (by simpa using ht)).tendsto_subseq (x := μ)
      (fun n => subset_closure ⟨n, rfl⟩)
  refine ⟨ν, φ, hφ, hν, ?_⟩
  refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (f := fun x : ℝ => x ^ 2) (by fun_prop) (fun _ => sq_nonneg _)
    (fun _ hg => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hg)).trans ?_
  exact liminf_le_of_frequently_le (Frequently.of_forall fun n => h (φ n))

private theorem two_point_not_gaussian_factor (a b : ℝ) (hab : a ≠ b)
    (p : Set.Icc (0 : ℝ) 1) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ((bernoulliMeasure a b p).prod ν).map (fun z : ℝ × ℝ => z.1 + z.2) ≠ gaussianReal 0 1 := by
  intro h
  let q : ℂ := -((1 - (p : ℝ) : ℝ) : ℂ) / (p : ℝ)
  have hq0 : q ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq).ne'))
      (Complex.ofReal_ne_zero.mpr hp.ne')
  let z : ℂ := Complex.log q / (a - b)
  have hdiff : (a : ℂ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
  have he : Complex.exp (z * a) = q * Complex.exp (z * b) := by
    rw [show z * (a : ℂ) = z * (a - b) + z * b by ring, Complex.exp_add]
    rw [show z * ((a : ℂ) - b) = Complex.log q from div_mul_cancel₀ _ hdiff, Complex.exp_log hq0]
  have hz : (∫ x, Complex.exp (z * (x : ℝ)) ∂bernoulliMeasure a b p) = 0 := by
    rw [integral_bernoulliMeasure, he, Complex.real_smul, Complex.real_smul]
    push_cast
    dsimp only [q]
    simp only [Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [Complex.ofReal_ne_zero.mpr hp.ne']
    ring
  have hm : Measurable (fun x : ℝ × ℝ => x.1 + x.2) := by fun_prop
  have hg := complexMGF_id_gaussianReal (μ := 0) (v := 1) z
  rw [← h, complexMGF, integral_map hm.aemeasurable (by fun_prop)] at hg
  let f (x : ℝ) := Complex.exp (z * x)
  have hprod : (∫ x, Complex.exp (z * ((x.1 + x.2 : ℝ) : ℂ))
      ∂(bernoulliMeasure a b p).prod ν) = 0 := by
    simp only [Complex.ofReal_add, mul_add, Complex.exp_add]
    rw [integral_prod_mul f f, show (∫ x, f x ∂bernoulliMeasure a b p) = 0 from hz, zero_mul]
  simp only [id_eq] at hg
  rw [hprod] at hg
  exact Complex.exp_ne_zero _ hg.symm

private theorem charFun_two_point (a b : ℝ) (p : Set.Icc (0 : ℝ) 1) (t : ℝ) :
    charFun (bernoulliMeasure a b p) t =
      (p : ℝ) * Complex.exp ((a : ℂ) * t * Complex.I) +
        (1 - (p : ℝ)) * Complex.exp ((b : ℂ) * t * Complex.I) := by
  rw [charFun_apply_real, integral_bernoulliMeasure, Complex.real_smul, Complex.real_smul]
  push_cast
  rw [mul_comm (t : ℂ) (a : ℂ), mul_comm (t : ℂ) (b : ℂ)]


private noncomputable def scaledTrue (p u : ℝ) : ℝ :=
  u * Real.sqrt (1 - p) / Real.sqrt p

private noncomputable def scaledFalse (p u : ℝ) : ℝ :=
  -u * Real.sqrt p / Real.sqrt (1 - p)

private theorem charFun_scaled_two_point_tendsto (p : ℕ → Set.Icc (0 : ℝ) 1) (u : ℕ → ℝ)
    (c : Set.Icc (0 : ℝ) 1) (w : ℝ) (hp : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 (c : ℝ)))
    (hu : Tendsto u atTop (𝓝 w)) (t : ℝ) :
    Tendsto (fun n => charFun (bernoulliMeasure (scaledTrue (p n) (u n))
      (scaledFalse (p n) (u n)) (p n)) t) atTop
      (𝓝 (charFun (bernoulliMeasure (scaledTrue c w) (scaledFalse c w) c) t)) := by
  let f (x : ℝ) := Complex.exp ((x : ℂ) * t * Complex.I)
  have hf : Continuous f := by fun_prop
  have hf1 (x : ℝ) : ‖f x‖ = 1 := by
    dsimp only [f]
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hterm (g x : ℕ → ℝ) (r y : ℝ) (hg : Tendsto g atTop (𝓝 r))
      (hx : r ≠ 0 → Tendsto x atTop (𝓝 y)) :
      Tendsto (fun n => (g n : ℂ) * f (x n)) atTop (𝓝 ((r : ℂ) * f y)) := by
    have hg' : Tendsto (fun n => (g n : ℂ)) atTop (𝓝 (r : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hg
    by_cases hr : r = 0
    · simp only [hr, Complex.ofReal_zero, zero_mul]
      have hg0 : Tendsto (fun n => (g n : ℂ)) atTop (𝓝 0) := by simpa [hr] using hg'
      have hb : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => ‖f (x n)‖) :=
        isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (hf1 (x n)).le)
      exact hg0.zero_mul_isBoundedUnder_le hb
    · exact hg'.mul (hf.continuousAt.tendsto.comp (hx hr))
  have hq := (tendsto_const_nhds (x := (1 : ℝ))).sub hp
  have hT := hterm (fun n => (p n : ℝ)) (fun n => scaledTrue (p n) (u n)) (c : ℝ)
    (scaledTrue c w) hp (fun hc =>
      (hu.mul (Real.continuous_sqrt.tendsto _ |>.comp hq)).div
        (Real.continuous_sqrt.tendsto _ |>.comp hp)
        (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne c.2.1 hc.symm)))
  have hF := hterm (fun n => 1 - (p n : ℝ)) (fun n => scaledFalse (p n) (u n))
    (1 - (c : ℝ)) (scaledFalse c w) hq (fun hc =>
      (hu.neg.mul (Real.continuous_sqrt.tendsto _ |>.comp hp)).div
        (Real.continuous_sqrt.tendsto _ |>.comp hq)
        (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (sub_nonneg.mpr c.2.2) hc.symm)))
  simpa only [charFun_two_point, Complex.ofReal_sub, Complex.ofReal_one, f] using hT.add hF

/-- At an interior weight, the centered two-point law with variance `u ^ 2`
and sign determined by `u`. At an endpoint it is the point mass at zero. -/
noncomputable def varianceScaledBernoulli (p : Set.Icc (0 : ℝ) 1) (u : ℝ) : Measure ℝ :=
  bernoulliMeasure (u * Real.sqrt (1 - (p : ℝ)) / Real.sqrt (p : ℝ))
    (-u * Real.sqrt (p : ℝ) / Real.sqrt (1 - (p : ℝ))) p

private theorem scaled_bernoulli_endpoint (p : Set.Icc (0 : ℝ) 1) (u : ℝ)
    (hp : (p : ℝ) = 0 ∨ (p : ℝ) = 1) : varianceScaledBernoulli p u = Measure.dirac 0 := by
  rcases hp with h | h
  · have hp0 : p = 0 := Subtype.ext h
    subst p
    simp [varianceScaledBernoulli]
  · have hp1 : p = 1 := Subtype.ext h
    subst p
    simp [varianceScaledBernoulli]

/-- A nonvanishing two-point component and a remainder with uniformly smaller second moment
cannot have products of characteristic functions converging to the standard normal law. -/
theorem no_standard_normal_of_two_point_factor (p : ℕ → Set.Icc (0 : ℝ) 1) (u : ℕ → ℝ)
    (μ : ℕ → ProbabilityMeasure ℝ) (η : ℝ) (hη : 0 < η)
    (hu : ∀ n, η ≤ u n ^ 2 ∧ u n ^ 2 ≤ 1)
    (hμ : ∀ n, ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(μ n : Measure ℝ) ≤ ENNReal.ofReal (1 - η)) :
    ¬ (∀ t : ℝ, Tendsto (fun n => charFun (varianceScaledBernoulli (p n) (u n)) t *
      charFun (μ n : Measure ℝ) t) atTop (𝓝 (charFun (gaussianReal 0 1) t))) := by
  intro h
  let K := Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ∩ {x : ℝ | η ≤ x ^ 2})
  have hK : IsCompact K := isCompact_Icc.prod
    (isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop)))
  have hk (n : ℕ) : ((p n : ℝ), u n) ∈ K := by
    refine ⟨(p n).2, ⟨⟨?_, ?_⟩, (hu n).1⟩⟩ <;> nlinarith [(hu n).2]
  obtain ⟨⟨c, w⟩, hcw, ψ, hψ, hlim⟩ := hK.tendsto_subseq hk
  let q : Set.Icc (0 : ℝ) 1 := ⟨c, hcw.1⟩
  obtain ⟨ν, φ, hφ, hν, hν₂⟩ := weak_subseq_of_second_moment (μ ∘ ψ)
    (ENNReal.ofReal (1 - η)) ENNReal.ofReal_ne_top (fun n => hμ (ψ n))
  let σ := ψ ∘ φ
  have hσ := (hψ.comp hφ).tendsto_atTop
  have hp' : Tendsto (fun n => (p (σ n) : ℝ)) atTop (𝓝 (q : ℝ)) :=
    (continuous_fst.tendsto (c, w) |>.comp hlim).comp hφ.tendsto_atTop
  have hu' : Tendsto (fun n => u (σ n)) atTop (𝓝 w) :=
    (continuous_snd.tendsto (c, w) |>.comp hlim).comp hφ.tendsto_atTop
  let β := varianceScaledBernoulli q w
  have : IsProbabilityMeasure β := inferInstanceAs
    (IsProbabilityMeasure (bernoulliMeasure (scaledTrue q w) (scaledFalse q w) q))
  have hfactor : charFun (gaussianReal 0 1) = charFun β * charFun (ν : Measure ℝ) := by
    ext t
    have ht := charFun_scaled_two_point_tendsto (p ∘ σ) (u ∘ σ) q w hp' hu' t
    have hr := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hν) t
    exact tendsto_nhds_unique ((h t).comp hσ) (ht.mul hr)
  by_cases hc : c = 0 ∨ c = 1
  · have hβ : β = Measure.dirac 0 := scaled_bernoulli_endpoint q w hc
    have hνg : (ν : Measure ℝ) = gaussianReal 0 1 := by
      apply Measure.ext_of_charFun
      funext t
      have ht := congrFun hfactor t
      simpa [hβ, charFun_dirac, Pi.mul_apply] using ht.symm
    have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    rw [hνg, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg x),
      TriangularArray.integral_sq_gaussianReal_zero] at hν₂
    have hh : ENNReal.ofReal (1 - η) < ENNReal.ofReal (1 : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by linarith)
    exact (not_lt_of_ge hν₂) hh
  · obtain ⟨hc0, hc1⟩ := not_or.mp hc
    have hc0' := lt_of_le_of_ne hcw.1.1 (Ne.symm hc0)
    have hc1' := lt_of_le_of_ne hcw.1.2 hc1
    have hw : w ≠ 0 := by
      intro he
      have hw' := hcw.2.2
      change η ≤ w ^ 2 at hw'
      simp [he] at hw'
      linarith
    have hab : scaledTrue c w ≠ scaledFalse c w := by
      have hp0 := Real.sqrt_pos.mpr hc0'
      have hp1 := Real.sqrt_pos.mpr (sub_pos.mpr hc1')
      unfold scaledTrue scaledFalse
      intro he
      have he' := (div_eq_div_iff hp0.ne' hp1.ne').1 he
      rw [mul_assoc, ← sq, mul_assoc, ← sq,
        Real.sq_sqrt (sub_nonneg.mpr hc1'.le), Real.sq_sqrt hc0'.le] at he'
      exact hw (by linarith)
    apply two_point_not_gaussian_factor _ _ hab q hc0' hc1' (ν : Measure ℝ)
    apply Measure.ext_of_charFun
    change charFun ((β.prod (ν : Measure ℝ)).map (fun z : ℝ × ℝ => z.1 + z.2)) = _
    rw [charFun_map_add_prod_eq_mul]
    exact hfactor.symm

end CausalInference.Randomized.PopulationSequence
