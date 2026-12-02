/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.SimulatedCovariatesAttenuation
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Normalized Gaussian exponentials

Let `γ = N(0, 1)` and `e_t(x) = exp(t x - t²/2)`. This file collects the facts about the family
`(e_t)` used for the Gaussian maximal correlation inequality.

* `E_γ[e_s e_t] = e^{st}` and, for independent standard normals `V, W` and `ρ ∈ [-1, 1]`,
  `E[e_s(V) e_t(ρV + √(1 - ρ²) W)] = e^{ρ s t}`.
* A kernel inequality: for finite families of coefficients `a_i, b_j` and nodes `s_i, t_j`,
  `2 (∑ a_i b_j e^{ρ s_i t_j} - ∑ a_i ∑ b_j) ≤ |ρ| (Var_a + Var_b)`, where `Var_a` and `Var_b` are
  the corresponding kernel sums at `ρ = 1` minus the squared sums. The proof expands every
  exponential in its power series: the term of order `n ≥ 1` is
  `(|ρ| A_n² + |ρ| B_n² - 2 ρⁿ A_n B_n) / n!`, which is nonnegative.
* Completeness: a function of `L²(γ)` orthogonal to every `e_t` vanishes, because its positive
  and negative parts then define two finite measures with the same moment generating function,
  finite everywhere. Hence the span of the `e_t` is dense in `L²(γ)`.

## Main definitions

* `normalizedExp t x = exp(t x - t²/2)`; `normalizedExpLp t`, its class in `L²(γ)`.

## Main results

* `integral_normalizedExp`, `integral_normalizedExp_mul`, `integral_normalizedExp_pair`.
* `two_mul_expKernel_sub_le`: the kernel inequality.
* `eq_zero_of_forall_inner_normalizedExpLp`, `dense_span_normalizedExpLp`.

## References

* H. Gebelein (1941), Zeitschrift für Angewandte Mathematik und Mechanik.
* H. O. Lancaster (1957), *Some properties of the bivariate normal distribution considered in the
  form of a contingency table*, Biometrika.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Filter Topology Set BiasAnalysis.IndirectComparisonBias
open scoped ENNReal NNReal Nat

/-! ### The exponentials and their moments -/

/-- The Gaussian moment generating function: `E[e^{cX}] = e^{c²/2}` for `X ∼ N(0, 1)`. -/
theorem integral_exp_mul_stdNormal (c : ℝ) :
    ∫ x, Real.exp (c * x) ∂gaussianReal 0 1 = Real.exp (c ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) c
  simp only [mgf, id, NNReal.coe_one, zero_mul, zero_add, one_mul] at h
  exact h

/-- The normalized exponential `e_t(x) = exp(t x - t²/2)`. -/
noncomputable def normalizedExp (t x : ℝ) : ℝ := Real.exp (t * x - t ^ 2 / 2)

/-- `e_t` has mean one under `N(0, 1)`. -/
theorem integral_normalizedExp (t : ℝ) : ∫ x, normalizedExp t x ∂gaussianReal 0 1 = 1 := by
  have : (fun x => normalizedExp t x) = fun x => Real.exp (-t ^ 2 / 2) * Real.exp (t * x) := by
    funext x
    rw [normalizedExp, ← Real.exp_add]
    congr 1
    ring
  rw [this, integral_const_mul, integral_exp_mul_stdNormal, ← Real.exp_add]
  simp only [neg_div, neg_add_cancel, Real.exp_zero]

theorem continuous_normalizedExp (t : ℝ) : Continuous (normalizedExp t) := by
  unfold normalizedExp; fun_prop

/-- `e_t` is square integrable under `N(0, 1)`. -/
theorem memLp_normalizedExp (t : ℝ) : MemLp (normalizedExp t) 2 (gaussianReal 0 1) := by
  rw [memLp_two_iff_integrable_sq (continuous_normalizedExp t).aestronglyMeasurable]
  have : (fun x => normalizedExp t x ^ 2) =
      fun x => Real.exp (-t ^ 2) * Real.exp ((2 * t) * x) := by
    funext x
    simp only [normalizedExp]
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [this]
  exact (integrable_exp_mul_gaussianReal _).const_mul _

/-- `E[e_s(X) e_t(X)] = e^{st}` for `X ∼ N(0, 1)`. -/
theorem integral_normalizedExp_mul (s t : ℝ) :
    ∫ x, normalizedExp s x * normalizedExp t x ∂gaussianReal 0 1 = Real.exp (s * t) := by
  have : (fun x => normalizedExp s x * normalizedExp t x) =
      fun x => Real.exp (-(s ^ 2 + t ^ 2) / 2) * Real.exp ((s + t) * x) := by
    funext x
    simp only [normalizedExp]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [this, integral_const_mul, integral_exp_mul_stdNormal, ← Real.exp_add]
  congr 1
  ring

/-- `E[e_s(V) e_t(ρV + √(1 - ρ²) W)] = e^{ρ s t}` for independent standard normals `V, W` and
`ρ ∈ [-1, 1]`. -/
theorem integral_normalizedExp_pair {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (s t : ℝ) :
    ∫ p : ℝ × ℝ, normalizedExp s p.1 * normalizedExp t (ρ * p.1 + √(1 - ρ ^ 2) * p.2)
      ∂stdNormalPair = Real.exp (ρ * s * t) := by
  set σ := √(1 - ρ ^ 2) with hσdef
  have hσ : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])
  have : (fun p : ℝ × ℝ => normalizedExp s p.1 * normalizedExp t (ρ * p.1 + σ * p.2)) =
      fun p : ℝ × ℝ => (Real.exp (-(s ^ 2 + t ^ 2) / 2) * Real.exp ((s + ρ * t) * p.1)) *
        Real.exp ((t * σ) * p.2) := by
    funext p
    simp only [normalizedExp]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [this, stdNormalPair, integral_prod_mul (fun x => Real.exp (-(s ^ 2 + t ^ 2) / 2) *
      Real.exp ((s + ρ * t) * x)) (fun y => Real.exp ((t * σ) * y)), integral_const_mul,
    integral_exp_mul_stdNormal, integral_exp_mul_stdNormal, ← Real.exp_add, ← Real.exp_add]
  congr 1
  linear_combination (t ^ 2 / 2) * hσ

/-! ### The kernel inequality -/

/-- **The exponential kernel as a power series**: with `A_n = ∑_i a_i s_iⁿ` and
`B_n = ∑_j b_j t_jⁿ`, `∑_n ρⁿ A_n B_n / n! = ∑_{i,j} a_i b_j e^{ρ s_i t_j}`. -/
theorem hasSum_expKernel (ρ : ℝ) (I J : Finset ℝ) (a b : ℝ → ℝ) :
    HasSum (fun n => ρ ^ n * (∑ i ∈ I, a i * i ^ n) * (∑ j ∈ J, b j * j ^ n) / n !)
      (∑ i ∈ I, ∑ j ∈ J, a i * b j * Real.exp (ρ * i * j)) := by
  have h : ∀ i ∈ I, ∀ j ∈ J, HasSum (fun n => a i * b j * ((ρ * i * j) ^ n / n !))
      (a i * b j * Real.exp (ρ * i * j)) := fun i _ j _ => by
    have := NormedSpace.expSeries_div_hasSum_exp (ρ * i * j)
    rw [← Real.exp_eq_exp_ℝ] at this
    exact this.mul_left _
  have := hasSum_sum fun i hi => hasSum_sum fun j hj => h i hi j hj
  convert this using 1
  funext n
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The kernel inequality.** For `|ρ| ≤ 1`, finite node sets `I, J` and coefficients `a, b`,
`2 (∑ a_i b_j e^{ρ s_i t_j} - ∑ a_i ∑ b_j) ≤ |ρ| (V_a + V_b)` with
`V_a = ∑ a_i a_{i'} e^{s_i s_{i'}} - (∑ a_i)²` and `V_b` likewise. -/
theorem two_mul_expKernel_sub_le {ρ : ℝ} (hρ : |ρ| ≤ 1) (I J : Finset ℝ) (a b : ℝ → ℝ) :
    2 * (∑ i ∈ I, ∑ j ∈ J, a i * b j * Real.exp (ρ * i * j) - (∑ i ∈ I, a i) * ∑ j ∈ J, b j) ≤
      |ρ| * ((∑ i ∈ I, ∑ i' ∈ I, a i * a i' * Real.exp (i * i') - (∑ i ∈ I, a i) ^ 2) +
        (∑ j ∈ J, ∑ j' ∈ J, b j * b j' * Real.exp (j * j') - (∑ j ∈ J, b j) ^ 2)) := by
  have h1 := hasSum_expKernel 1 I I a a
  have h2 := hasSum_expKernel 1 J J b b
  have h3 := hasSum_expKernel ρ I J a b
  simp only [one_mul, one_pow] at h1 h2
  have hs := ((h1.add h2).mul_left |ρ|).sub (h3.mul_left 2)
  have key := sum_le_hasSum {0} (fun n hn => ?_) hs
  · simp only [Finset.sum_singleton, pow_zero, mul_one, one_mul, Nat.factorial_zero,
      Nat.cast_one, div_one] at key
    nlinarith [key]
  · have hn' : n ≠ 0 := by simpa using hn
    set A := ∑ i ∈ I, a i * i ^ n
    set B := ∑ j ∈ J, b j * j ^ n
    have hpow : |ρ ^ n| ≤ |ρ| := by
      rw [abs_pow]; exact pow_le_of_le_one (abs_nonneg _) hρ hn'
    have e1 : ρ ^ n * A * B ≤ |ρ| * (|A| * |B|) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    have e2 : 2 * (|A| * |B|) ≤ A * A + B * B := by
      nlinarith [sq_nonneg (|A| - |B|), sq_abs A, sq_abs B]
    have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    have : |ρ| * (A * A / n ! + B * B / n !) - 2 * (ρ ^ n * A * B / n !) =
        (|ρ| * (A * A + B * B) - 2 * (ρ ^ n * A * B)) / n ! := by
      field_simp
    rw [this]
    refine div_nonneg ?_ hf.le
    nlinarith [mul_le_mul_of_nonneg_left e2 (abs_nonneg ρ)]

/-! ### The exponentials in `L²(γ)` -/

/-- The class of `e_t` in `L²(γ)`, `γ = N(0, 1)`. -/
noncomputable def normalizedExpLp (t : ℝ) : Lp ℝ 2 (gaussianReal 0 1) :=
  (memLp_normalizedExp t).toLp

theorem coeFn_normalizedExpLp (t : ℝ) :
    ⇑(normalizedExpLp t) =ᵐ[gaussianReal 0 1] normalizedExp t :=
  (memLp_normalizedExp t).coeFn_toLp

/-- `⟨e_t, F⟩ = ∫ e_t F dγ`. -/
theorem inner_normalizedExpLp (t : ℝ) (F : Lp ℝ 2 (gaussianReal 0 1)) :
    inner ℝ (normalizedExpLp t) F = ∫ x, normalizedExp t x * F x ∂gaussianReal 0 1 := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_normalizedExpLp t] with x hx
  rw [Real.inner_apply, hx]

theorem integrable_normalizedExp_mul (t : ℝ) (F : Lp ℝ 2 (gaussianReal 0 1)) :
    Integrable (fun x => normalizedExp t x * F x) (gaussianReal 0 1) := by
  refine (L2.integrable_inner (𝕜 := ℝ) (normalizedExpLp t) F).congr ?_
  filter_upwards [coeFn_normalizedExpLp t] with x hx
  rw [Real.inner_apply, hx]

/-- `⟨e_s, e_t⟩ = e^{st}` in `L²(γ)`. -/
theorem inner_normalizedExpLp_normalizedExpLp (s t : ℝ) :
    inner ℝ (normalizedExpLp s) (normalizedExpLp t) = Real.exp (s * t) := by
  rw [inner_normalizedExpLp, ← integral_normalizedExp_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_normalizedExpLp t] with x hx
  rw [hx]

theorem exp_mul_eq_normalizedExp (t x : ℝ) :
    Real.exp (t * x) = Real.exp (t ^ 2 / 2) * normalizedExp t x := by
  rw [normalizedExp, ← Real.exp_add]
  congr 1
  ring

/-- **The exponentials are complete in `L²(γ)`**: if `h ∈ L²(γ)` is orthogonal to every `e_t`,
then `h = 0`. The finite measures `h⁺ γ` and `h⁻ γ` have the same moment generating function,
finite on all of `ℝ`, hence the same complex moment generating function and the same law. -/
theorem eq_zero_of_forall_inner_normalizedExpLp (h : Lp ℝ 2 (gaussianReal 0 1))
    (hh : ∀ t, inner ℝ (normalizedExpLp t) h = 0) : h = 0 := by
  have hfm : Measurable (h : ℝ → ℝ) := (Lp.stronglyMeasurable h).measurable
  have hint : ∀ t, Integrable (fun x => Real.exp (t * x) * h x) (gaussianReal 0 1) := fun t => by
    simp_rw [exp_mul_eq_normalizedExp t, mul_assoc]
    exact (integrable_normalizedExp_mul t h).const_mul _
  have hzero : ∀ t, ∫ x, Real.exp (t * x) * h x ∂(gaussianReal 0 1) = 0 := fun t => by
    simp_rw [exp_mul_eq_normalizedExp t, mul_assoc]
    rw [integral_const_mul, ← inner_normalizedExpLp, hh t, mul_zero]
  set fp : ℝ → ℝ≥0 := fun x => (h x).toNNReal with hfp
  set fn : ℝ → ℝ≥0 := fun x => (-h x).toNNReal with hfn
  have hfpm : Measurable fp := hfm.real_toNNReal
  have hfnm : Measurable fn := hfm.neg.real_toNNReal
  set μp := (gaussianReal 0 1).withDensity fun x => (fp x : ℝ≥0∞) with hμp
  set μn := (gaussianReal 0 1).withDensity fun x => (fn x : ℝ≥0∞) with hμn
  have hbd : ∀ t x, ‖(fp x : ℝ) * Real.exp (t * x)‖ ≤ ‖Real.exp (t * x) * h x‖ ∧
      ‖(fn x : ℝ) * Real.exp (t * x)‖ ≤ ‖Real.exp (t * x) * h x‖ := fun t x => by
    have he := Real.exp_pos (t * x)
    simp only [hfp, hfn, Real.coe_toNNReal', Real.norm_eq_abs, abs_mul, abs_of_pos he]
    constructor
    · rw [abs_of_nonneg (le_max_right _ _), mul_comm]
      exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) he.le
    · rw [abs_of_nonneg (le_max_right _ _), mul_comm]
      exact mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) he.le
  have hip : ∀ t, Integrable (fun x => (fp x : ℝ) * Real.exp (t * x)) (gaussianReal 0 1) :=
    fun t => (hint t).mono (by fun_prop) (ae_of_all _ fun x => (hbd t x).1)
  have hin : ∀ t, Integrable (fun x => (fn x : ℝ) * Real.exp (t * x)) (gaussianReal 0 1) :=
    fun t => (hint t).mono (by fun_prop) (ae_of_all _ fun x => (hbd t x).2)
  have hmgf : mgf id μp = mgf id μn := by
    funext t
    simp only [mgf, id, hμp, hμn]
    rw [integral_withDensity_eq_integral_smul hfpm, integral_withDensity_eq_integral_smul hfnm]
    simp only [NNReal.smul_def, smul_eq_mul]
    rw [← sub_eq_zero, ← integral_sub (hip t) (hin t)]
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (hzero t)
    simp only [hfp, hfn, Real.coe_toNNReal']
    rcases le_total 0 (h x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right hx, max_eq_left (by linarith)]
      ring
  have hfin : ∀ (f : ℝ → ℝ≥0), Measurable f →
      (∀ t, Integrable (fun x => (f x : ℝ) * Real.exp (t * x)) (gaussianReal 0 1)) →
      ∀ μ : Measure ℝ, μ = (gaussianReal 0 1).withDensity (fun x => (f x : ℝ≥0∞)) →
      IsFiniteMeasure μ ∧ integrableExpSet id μ = univ := fun f hf hi μ hμ => by
    have hset : integrableExpSet id μ = univ := by
      ext t
      simp only [integrableExpSet, id, mem_ofPred_eq, mem_univ, iff_true]
      rw [hμ, integrable_withDensity_iff_integrable_smul hf]
      simpa only [NNReal.smul_def, smul_eq_mul] using hi t
    refine ⟨?_, hset⟩
    have h0 : Integrable (fun x => Real.exp (0 * id x)) μ := by
      have : (0 : ℝ) ∈ integrableExpSet id μ := by
        rw [hset]; trivial
      exact this
    simp only [zero_mul, Real.exp_zero] at h0
    simpa using (integrable_const_iff.1 h0).resolve_left one_ne_zero
  obtain ⟨hpf, hpset⟩ := hfin fp hfpm hip μp hμp
  obtain ⟨hnf, hnset⟩ := hfin fn hfnm hin μn hμn
  have hiff : μp = 0 ↔ μn = 0 := by
    have h0 := congrFun hmgf 0
    rw [mgf_zero', mgf_zero'] at h0
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero,
      ← ENNReal.ofReal_toReal (measure_ne_top μp univ),
      ← ENNReal.ofReal_toReal (measure_ne_top μn univ)]
    simp only [measureReal_def] at h0
    rw [h0]
  have hc : complexMGF id μp = complexMGF id μn := by
    funext z
    refine eqOn_complexMGF_of_mgf' hmgf hiff ?_
    rw [hpset, interior_univ]
    exact mem_univ _
  have heq := Measure.ext_of_complexMGF_id_eq hc
  rw [hμp, hμn, withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop)] at heq
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  filter_upwards [heq] with x hx
  simp only [hfp, hfn, ENNReal.coe_inj] at hx
  simp only [Pi.zero_apply]
  rcases le_total 0 (h x) with h0 | h0
  · have : (-h x).toNNReal = 0 := Real.toNNReal_of_nonpos (by linarith)
    rw [this, Real.toNNReal_eq_zero] at hx
    linarith
  · have : (h x).toNNReal = 0 := Real.toNNReal_of_nonpos h0
    rw [this, eq_comm, Real.toNNReal_eq_zero] at hx
    linarith

/-- **The span of the exponentials is dense in `L²(γ)`**: its orthogonal complement is trivial
(`eq_zero_of_forall_inner_normalizedExpLp`). -/
theorem dense_span_normalizedExpLp :
    Dense (Submodule.span ℝ (range normalizedExpLp) : Set (Lp ℝ 2 (gaussianReal 0 1))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro h hh
  refine eq_zero_of_forall_inner_normalizedExpLp h fun t => ?_
  exact (Submodule.mem_orthogonal _ _).1 hh _ (Submodule.subset_span ⟨t, rfl⟩)

end PopulationAdjustment

end CausalInference
