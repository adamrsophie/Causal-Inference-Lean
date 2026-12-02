/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.SimulatedCovariatesMaximalCorrelationExponential

/-!
# The Gaussian maximal correlation inequality

If `(Z₁, Z₂)` is standard bivariate normal with correlation `ρ ∈ [-1, 1]` and `f`, `g` are square
integrable under the standard normal law `γ = N(0, 1)`, then

`|Cov(f(Z₁), g(Z₂))| ≤ |ρ| √Var f(Z₁) √Var g(Z₂)`.

No transformation of the coordinates of a Gaussian pair is more correlated than the coordinates
themselves; for `f = g = id` equality holds.

The proof works in `L²(γ)`. Write `V, W` for independent standard normals and
`Y = ρV + √(1 - ρ²) W`, so that `(V, Y)` has the law `bivariateNormal ρ`
(`bivariateNormal_eq_map`). The maps `F ↦ F(V)` and `G ↦ G(Y)` are linear isometries of `L²(γ)`
into `L²(γ ⊗ γ)`. On the span of the normalized exponentials `e_t(x) = exp(tx - t²/2)` the
linearized inequality `2 Cov(F(V), G(Y)) ≤ |ρ| (Var F + Var G)` is the kernel inequality
`two_mul_expKernel_sub_le`; both sides are continuous on `L² × L²` and the span is dense
(`dense_span_normalizedExpLp`), so it holds on all of `L²(γ)`. Rescaling `F` and `G` gives the
product form.

## Main definitions

* `pairFirstLp`, `pairSecondLp hρ`: the isometries `F ↦ F(V)` and `G ↦ G(ρV + √(1 - ρ²) W)`.
* `gaussianL2Mean`, `gaussianL2Var`, `gaussianPairL2Cov`: mean, variance and the covariance
  across the Gaussian pair, on `L²(γ)`.

## Main results

* `two_mul_gaussianPairL2Cov_le`: the linearized inequality on `L²(γ)`.
* `abs_gaussianPairL2Cov_le`: `|Cov| ≤ |ρ| √Var F √Var G` on `L²(γ)`.
* `abs_covariance_stdNormalPair_le`: the inequality for `f(V)` and `g(ρV + √(1 - ρ²) W)`.
* `abs_covariance_bivariateNormal_le`: the inequality for `f(Z₀)` and `g(Z₁)` under
  `bivariateNormal ρ`, with `variance_bivariateNormal_fst`, `variance_bivariateNormal_snd`.
* `abs_covariance_le_of_hasLaw_bivariateNormal`: the same for random variables `Z₀`, `Z₁` whose
  pair has the law `bivariateNormal ρ`.
* `abs_covariance_multivariateGaussian_le`: for two coordinates of `N(0, R)`, `R` positive
  semidefinite with unit diagonal, the bound with `|R_{jk}|`.

## References

* H. Gebelein (1941), Zeitschrift für Angewandte Mathematik und Mechanik.
* H. O. Lancaster (1957), *Some properties of the bivariate normal distribution considered in the
  form of a contingency table*, Biometrika.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Filter Topology Set BiasAnalysis.Distributions
  BiasAnalysis.IndirectComparisonBias
open scoped ENNReal NNReal

variable {ρ : ℝ}

/-! ### The two isometries -/

/-- The second coordinate `ρV + √(1 - ρ²) W` of the Gaussian pair is standard normal. -/
theorem measurePreserving_pairSecond (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    MeasurePreserving (fun p : ℝ × ℝ => ρ * p.1 + √(1 - ρ ^ 2) * p.2) stdNormalPair
      (gaussianReal 0 1) :=
  ⟨by fun_prop, map_pair_gaussian (Real.sq_sqrt (by nlinarith [hρ.1, hρ.2]))⟩

theorem measurePreserving_stdNormalPair_fst :
    MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) stdNormalPair (gaussianReal 0 1) :=
  measurePreserving_fst

/-- The isometry `F ↦ F(V)` from `L²(γ)` to `L²(γ ⊗ γ)`. -/
noncomputable def pairFirstLp : Lp ℝ 2 (gaussianReal 0 1) →ₗᵢ[ℝ] Lp ℝ 2 stdNormalPair :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_stdNormalPair_fst

/-- The isometry `G ↦ G(ρV + √(1 - ρ²) W)` from `L²(γ)` to `L²(γ ⊗ γ)`. -/
noncomputable def pairSecondLp (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    Lp ℝ 2 (gaussianReal 0 1) →ₗᵢ[ℝ] Lp ℝ 2 stdNormalPair :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_pairSecond hρ)

/-- The mean `E F = ⟨e_0, F⟩` of `F ∈ L²(γ)`. -/
noncomputable def gaussianL2Mean (F : Lp ℝ 2 (gaussianReal 0 1)) : ℝ :=
  inner ℝ (normalizedExpLp 0) F

/-- The variance `‖F‖² - (E F)²` of `F ∈ L²(γ)`. -/
noncomputable def gaussianL2Var (F : Lp ℝ 2 (gaussianReal 0 1)) : ℝ :=
  inner ℝ F F - gaussianL2Mean F ^ 2

/-- The covariance `E[F(V) G(Y)] - E F E G` across the Gaussian pair with correlation `ρ`. -/
noncomputable def gaussianPairL2Cov (hρ : ρ ∈ Icc (-1 : ℝ) 1) (F G : Lp ℝ 2 (gaussianReal 0 1)) :
    ℝ :=
  inner ℝ (pairFirstLp F) (pairSecondLp hρ G) - gaussianL2Mean F * gaussianL2Mean G

theorem inner_pairFirstLp_pairSecondLp (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (F G : Lp ℝ 2 (gaussianReal 0 1)) :
    inner ℝ (pairFirstLp F) (pairSecondLp hρ G) =
      ∫ p : ℝ × ℝ, F p.1 * G (ρ * p.1 + √(1 - ρ ^ 2) * p.2) ∂stdNormalPair := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving F measurePreserving_stdNormalPair_fst,
    Lp.coeFn_compMeasurePreserving G (measurePreserving_pairSecond hρ)] with p h1 h2
  rw [Real.inner_apply]
  exact congrArg₂ (· * ·) h1 h2

/-- `⟨e_s(V), e_t(Y)⟩ = e^{ρ s t}`. -/
theorem inner_pairFirstLp_pairSecondLp_normalizedExpLp (hρ : ρ ∈ Icc (-1 : ℝ) 1) (s t : ℝ) :
    inner ℝ (pairFirstLp (normalizedExpLp s)) (pairSecondLp hρ (normalizedExpLp t)) =
      Real.exp (ρ * s * t) := by
  rw [inner_pairFirstLp_pairSecondLp, ← integral_normalizedExp_pair hρ s t]
  refine integral_congr_ae ?_
  have h1 := measurePreserving_stdNormalPair_fst.quasiMeasurePreserving.ae_eq_comp
    (coeFn_normalizedExpLp s)
  have h2 := (measurePreserving_pairSecond hρ).quasiMeasurePreserving.ae_eq_comp
    (coeFn_normalizedExpLp t)
  filter_upwards [h1, h2] with p hp1 hp2
  simp only [Function.comp_apply] at hp1 hp2
  rw [hp1, hp2]

/-! ### The linearized inequality -/

/-- The linearized inequality on the span of the exponentials: the kernel inequality. -/
theorem two_mul_gaussianPairL2Cov_le_of_mem_span (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    {F G : Lp ℝ 2 (gaussianReal 0 1)} (hF : F ∈ Submodule.span ℝ (range normalizedExpLp))
    (hG : G ∈ Submodule.span ℝ (range normalizedExpLp)) :
    2 * gaussianPairL2Cov hρ F G ≤ |ρ| * (gaussianL2Var F + gaussianL2Var G) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hF
  obtain ⟨e, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hG
  have hk := two_mul_expKernel_sub_le (abs_le.2 ⟨hρ.1, hρ.2⟩) c.support e.support c e
  simp only [gaussianPairL2Cov, gaussianL2Var, gaussianL2Mean, Finsupp.sum, map_sum, map_smul,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_normalizedExpLp_normalizedExpLp, inner_pairFirstLp_pairSecondLp_normalizedExpLp,
    zero_mul, Real.exp_zero, mul_one, Finset.mul_sum, mul_assoc]
  simp only [Finset.mul_sum, mul_assoc] at hk
  have e1 : ∀ (I J : Finset ℝ) (a b : ℝ → ℝ) (r : ℝ),
      ∑ x ∈ J, ∑ y ∈ I, b x * (a y * Real.exp (r * (y * x))) =
        ∑ x ∈ I, ∑ y ∈ J, a x * (b y * Real.exp (r * (x * y))) := fun I J a b r => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∀ (I : Finset ℝ) (a : ℝ → ℝ),
      ∑ x ∈ I, ∑ y ∈ I, a x * (a y * Real.exp (y * x)) =
        ∑ x ∈ I, ∑ y ∈ I, a x * (a y * Real.exp (x * y)) := fun I a =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [mul_comm y x]
  rw [e1 c.support e.support c e ρ, e2 c.support c, e2 e.support e]
  linarith

/-- **The linearized maximal correlation inequality on `L²(γ)`**:
`2 Cov(F(V), G(Y)) ≤ |ρ| (Var F + Var G)`. Both sides are continuous on `L² × L²` and the
inequality holds on the dense set `span × span`. -/
theorem two_mul_gaussianPairL2Cov_le (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (F G : Lp ℝ 2 (gaussianReal 0 1)) :
    2 * gaussianPairL2Cov hρ F G ≤ |ρ| * (gaussianL2Var F + gaussianL2Var G) := by
  have cm : Continuous fun F : Lp ℝ 2 (gaussianReal 0 1) => inner ℝ (normalizedExpLp 0) F :=
    continuous_const.inner continuous_id
  have cn : Continuous fun F : Lp ℝ 2 (gaussianReal 0 1) => inner ℝ F F :=
    continuous_id.inner continuous_id
  have cb : Continuous fun p : Lp ℝ 2 (gaussianReal 0 1) × Lp ℝ 2 (gaussianReal 0 1) =>
      inner ℝ (pairFirstLp p.1) (pairSecondLp hρ p.2) :=
    (pairFirstLp.continuous.comp continuous_fst).inner
      ((pairSecondLp hρ).continuous.comp continuous_snd)
  have hc : IsClosed {p : Lp ℝ 2 (gaussianReal 0 1) × Lp ℝ 2 (gaussianReal 0 1) |
      2 * gaussianPairL2Cov hρ p.1 p.2 ≤ |ρ| * (gaussianL2Var p.1 + gaussianL2Var p.2)} := by
    refine isClosed_le ?_ ?_
    · simp only [gaussianPairL2Cov, gaussianL2Mean]
      exact continuous_const.mul (cb.sub ((cm.comp continuous_fst).mul (cm.comp continuous_snd)))
    · simp only [gaussianL2Var, gaussianL2Mean]
      exact continuous_const.mul
        (((cn.comp continuous_fst).sub ((cm.comp continuous_fst).pow 2)).add
          ((cn.comp continuous_snd).sub ((cm.comp continuous_snd).pow 2)))
  have hsub : (Submodule.span ℝ (range normalizedExpLp) : Set (Lp ℝ 2 (gaussianReal 0 1))) ×ˢ
      (Submodule.span ℝ (range normalizedExpLp) : Set (Lp ℝ 2 (gaussianReal 0 1))) ⊆
      {p | 2 * gaussianPairL2Cov hρ p.1 p.2 ≤ |ρ| * (gaussianL2Var p.1 + gaussianL2Var p.2)} :=
    fun p hp => two_mul_gaussianPairL2Cov_le_of_mem_span hρ hp.1 hp.2
  have h := hc.closure_subset_iff.2 hsub
  rw [(dense_span_normalizedExpLp.prod dense_span_normalizedExpLp).closure_eq] at h
  exact h (mem_univ (F, G))

theorem gaussianPairL2Cov_smul (hρ : ρ ∈ Icc (-1 : ℝ) 1) (a b : ℝ)
    (F G : Lp ℝ 2 (gaussianReal 0 1)) :
    gaussianPairL2Cov hρ (a • F) (b • G) = a * b * gaussianPairL2Cov hρ F G := by
  simp only [gaussianPairL2Cov, gaussianL2Mean, map_smul, real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem gaussianL2Var_smul (a : ℝ) (F : Lp ℝ 2 (gaussianReal 0 1)) :
    gaussianL2Var (a • F) = a ^ 2 * gaussianL2Var F := by
  simp only [gaussianL2Var, gaussianL2Mean, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The variance on `L²(γ)` is nonnegative: Cauchy and Schwarz with `‖e_0‖ = 1`. -/
theorem gaussianL2Var_nonneg (F : Lp ℝ 2 (gaussianReal 0 1)) : 0 ≤ gaussianL2Var F := by
  have h := real_inner_mul_inner_self_le (normalizedExpLp 0) F
  rw [inner_normalizedExpLp_normalizedExpLp, mul_zero, Real.exp_zero, one_mul] at h
  rw [gaussianL2Var, gaussianL2Mean, sq]
  linarith

/-- If `2|c| ≤ r u b` for every `u > 0`, then `|c| ≤ 0`. -/
theorem abs_nonpos_of_forall_pos_le {c r b : ℝ} (hr : 0 ≤ r)
    (h : ∀ u : ℝ, 0 < u → 2 * |c| ≤ r * (u * b)) : |c| ≤ 0 := by
  by_contra hc
  push Not at hc
  have hu : 0 < |c| / (r * b ^ 2 + r * |b| + 1) := by positivity
  have := h _ hu
  have hle : r * (|c| / (r * b ^ 2 + r * |b| + 1) * b) < |c| := by
    rw [show r * (|c| / (r * b ^ 2 + r * |b| + 1) * b) =
      (r * b) * |c| / (r * b ^ 2 + r * |b| + 1) by ring, div_lt_iff₀ (by positivity)]
    nlinarith [le_abs_self b, mul_nonneg hr (abs_nonneg b), mul_nonneg hr (sq_nonneg b),
      mul_le_mul_of_nonneg_left (le_abs_self b) hr]
  linarith

/-- If `2|c| ≤ r (u a² + u⁻¹ b²)` for every `u > 0`, then `|c| ≤ r a b`: take `u = b/a`. -/
theorem abs_le_mul_of_forall_pos_le {c r a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (h : ∀ u : ℝ, 0 < u → 2 * |c| ≤ r * (u * a ^ 2 + u⁻¹ * b ^ 2)) : |c| ≤ r * a * b := by
  rcases ha.lt_or_eq with ha' | ha'
  · rcases hb.lt_or_eq with hb' | hb'
    · have key : b / a * a ^ 2 + (b / a)⁻¹ * b ^ 2 = 2 * (a * b) := by
        field_simp
        ring
      have := h _ (div_pos hb' ha')
      rw [key] at this
      linarith
    · subst hb'
      have := abs_nonpos_of_forall_pos_le hr (b := a ^ 2) fun u hu => by
        simpa using h u hu
      simp only [mul_zero]
      exact this
  · subst ha'
    have := abs_nonpos_of_forall_pos_le hr (b := b ^ 2) fun u hu => by
      have := h u⁻¹ (inv_pos.2 hu)
      simpa using this
    simp only [mul_zero, zero_mul]
    exact this

/-- **The maximal correlation inequality on `L²(γ)`**:
`|Cov(F(V), G(Y))| ≤ |ρ| √Var F √Var G`, from the linearized inequality at `(√u F, ±G/√u)`. -/
theorem abs_gaussianPairL2Cov_le (hρ : ρ ∈ Icc (-1 : ℝ) 1) (F G : Lp ℝ 2 (gaussianReal 0 1)) :
    |gaussianPairL2Cov hρ F G| ≤ |ρ| * √(gaussianL2Var F) * √(gaussianL2Var G) := by
  refine abs_le_mul_of_forall_pos_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (abs_nonneg ρ)
    fun u hu => ?_
  rw [Real.sq_sqrt (gaussianL2Var_nonneg F), Real.sq_sqrt (gaussianL2Var_nonneg G)]
  have ht : 0 < √u := Real.sqrt_pos.2 hu
  have ht2 : √u ^ 2 = u := Real.sq_sqrt hu.le
  have e : √u * (√u)⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have h1 := two_mul_gaussianPairL2Cov_le hρ (√u • F) ((√u)⁻¹ • G)
  have h2 := two_mul_gaussianPairL2Cov_le hρ (√u • F) ((-(√u)⁻¹) • G)
  rw [gaussianPairL2Cov_smul, gaussianL2Var_smul, gaussianL2Var_smul, e, ht2, inv_pow, ht2]
    at h1
  rw [gaussianPairL2Cov_smul, gaussianL2Var_smul, gaussianL2Var_smul, mul_neg, e, ht2, neg_sq,
    inv_pow, ht2] at h2
  have := abs_le.2 (⟨by linarith, by linarith⟩ :
    -((|ρ| * (u * gaussianL2Var F + u⁻¹ * gaussianL2Var G)) / 2) ≤ gaussianPairL2Cov hρ F G ∧
      gaussianPairL2Cov hρ F G ≤ (|ρ| * (u * gaussianL2Var F + u⁻¹ * gaussianL2Var G)) / 2)
  linarith

/-! ### Functions of the Gaussian pair -/

theorem gaussianL2Mean_toLp {h : ℝ → ℝ} (hh : MemLp h 2 (gaussianReal 0 1)) :
    gaussianL2Mean hh.toLp = ∫ x, h x ∂gaussianReal 0 1 := by
  rw [gaussianL2Mean, inner_normalizedExpLp]
  refine integral_congr_ae ?_
  filter_upwards [hh.coeFn_toLp] with x hx
  rw [hx, normalizedExp]
  simp

theorem gaussianL2Var_toLp {h : ℝ → ℝ} (hh : MemLp h 2 (gaussianReal 0 1)) :
    gaussianL2Var hh.toLp = Var[h; gaussianReal 0 1] := by
  rw [gaussianL2Var, gaussianL2Mean_toLp, variance_eq_sub hh, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hh.coeFn_toLp] with x hx
  rw [Real.inner_apply, hx, Pi.pow_apply, sq]

theorem integral_comp_measurePreserving_stdNormalPair {T : ℝ × ℝ → ℝ}
    (hT : MeasurePreserving T stdNormalPair (gaussianReal 0 1)) {h : ℝ → ℝ}
    (hh : AEStronglyMeasurable h (gaussianReal 0 1)) :
    ∫ p, h (T p) ∂stdNormalPair = ∫ x, h x ∂gaussianReal 0 1 := by
  conv_rhs => rw [← hT.map_eq]
  rw [integral_map hT.measurable.aemeasurable (by rw [hT.map_eq]; exact hh)]

/-- **Gaussian maximal correlation for the explicit pair.** For independent standard normals
`V, W`, `ρ ∈ [-1, 1]` and `f, g` square integrable under `N(0, 1)`,
`|Cov(f(V), g(ρV + √(1 - ρ²) W))| ≤ |ρ| √Var f √Var g`, the variances under `N(0, 1)`. -/
theorem abs_covariance_stdNormalPair_le (hρ : ρ ∈ Icc (-1 : ℝ) 1) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1)) :
    |cov[fun p : ℝ × ℝ => f p.1, fun p => g (ρ * p.1 + √(1 - ρ ^ 2) * p.2); stdNormalPair]| ≤
      |ρ| * √Var[f; gaussianReal 0 1] * √Var[g; gaussianReal 0 1] := by
  have hfst := measurePreserving_stdNormalPair_fst
  have hlin := measurePreserving_pairSecond hρ
  have hcov : gaussianPairL2Cov hρ hf.toLp hg.toLp = cov[fun p : ℝ × ℝ => f p.1,
      fun p => g (ρ * p.1 + √(1 - ρ ^ 2) * p.2); stdNormalPair] := by
    rw [gaussianPairL2Cov, gaussianL2Mean_toLp, gaussianL2Mean_toLp,
      inner_pairFirstLp_pairSecondLp,
      covariance_eq_sub (X := fun p : ℝ × ℝ => f p.1)
        (Y := fun p => g (ρ * p.1 + √(1 - ρ ^ 2) * p.2))
        (hf.comp_measurePreserving hfst) (hg.comp_measurePreserving hlin),
      integral_comp_measurePreserving_stdNormalPair hfst hf.aestronglyMeasurable,
      integral_comp_measurePreserving_stdNormalPair hlin hg.aestronglyMeasurable]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hfst.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp,
      hlin.quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp] with p h1 h2
    simp only [Function.comp_apply] at h1 h2
    simp only [Pi.mul_apply, h1, h2]
  rw [← hcov, ← gaussianL2Var_toLp hf, ← gaussianL2Var_toLp hg]
  exact abs_gaussianPairL2Cov_le hρ _ _

/-! ### The standard bivariate normal law -/

theorem mem_Icc_sq_le_one {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) : ρ ^ 2 ≤ 1 := by
  nlinarith [hρ.1, hρ.2]

/-- The variance of `f(Z₀)` under `bivariateNormal ρ` is the variance of `f` under `N(0, 1)`. -/
theorem variance_bivariateNormal_fst (hρ : ρ ^ 2 ≤ 1) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (gaussianReal 0 1)) :
    Var[fun z : EuclideanSpace ℝ (Fin 2) => f (z 0); bivariateNormal ρ] =
      Var[f; gaussianReal 0 1] := by
  have h := measurePreserving_bivariateNormal_fst hρ
  rw [← h.map_eq] at hf ⊢
  rw [variance_map hf.aemeasurable h.measurable.aemeasurable]
  rfl

/-- The variance of `g(Z₁)` under `bivariateNormal ρ` is the variance of `g` under `N(0, 1)`. -/
theorem variance_bivariateNormal_snd (hρ : ρ ^ 2 ≤ 1) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (gaussianReal 0 1)) :
    Var[fun z : EuclideanSpace ℝ (Fin 2) => g (z 1); bivariateNormal ρ] =
      Var[g; gaussianReal 0 1] := by
  have h := measurePreserving_bivariateNormal_snd hρ
  rw [← h.map_eq] at hg ⊢
  rw [variance_map hg.aemeasurable h.measurable.aemeasurable]
  rfl

/-- **The Gaussian maximal correlation inequality.** If `(Z₀, Z₁)` has the standard bivariate
normal law with correlation `ρ ∈ [-1, 1]` and `f`, `g` are square integrable under `N(0, 1)`, then
`|Cov(f(Z₀), g(Z₁))| ≤ |ρ| √Var f(Z₀) √Var g(Z₁)`. -/
theorem abs_covariance_bivariateNormal_le (hρ : ρ ∈ Icc (-1 : ℝ) 1) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1)) :
    |cov[fun z : EuclideanSpace ℝ (Fin 2) => f (z 0), fun z => g (z 1); bivariateNormal ρ]| ≤
      |ρ| * √Var[fun z : EuclideanSpace ℝ (Fin 2) => f (z 0); bivariateNormal ρ] *
        √Var[fun z : EuclideanSpace ℝ (Fin 2) => g (z 1); bivariateNormal ρ] := by
  have hρ2 := mem_Icc_sq_le_one hρ
  rw [variance_bivariateNormal_fst hρ2 hf.aestronglyMeasurable,
    variance_bivariateNormal_snd hρ2 hg.aestronglyMeasurable]
  have hf' : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 2) => f (z 0))
      (bivariateNormal ρ) :=
    hf.aestronglyMeasurable.comp_measurePreserving (measurePreserving_bivariateNormal_fst hρ2)
  have hg' : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 2) => g (z 1))
      (bivariateNormal ρ) :=
    hg.aestronglyMeasurable.comp_measurePreserving (measurePreserving_bivariateNormal_snd hρ2)
  rw [bivariateNormal_eq_map hρ2] at hf' hg' ⊢
  rw [covariance_map hf' hg' (gaussPairMap _ _).continuous.aemeasurable]
  exact abs_covariance_stdNormalPair_le hρ hf hg

/-- **Gaussian maximal correlation for random variables.** If the pair `Z = (Z₀, Z₁)` has the
law `bivariateNormal ρ` under `P`, `ρ ∈ [-1, 1]`, and `f`, `g` are square integrable under
`N(0, 1)`, then `|Cov(f(Z₀), g(Z₁))| ≤ |ρ| √Var f(Z₀) √Var g(Z₁)` under `P`. -/
theorem abs_covariance_le_of_hasLaw_bivariateNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (Fin 2)} (hZ : HasLaw Z (bivariateNormal ρ) P)
    (hρ : ρ ∈ Icc (-1 : ℝ) 1) {f g : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1))
    (hg : MemLp g 2 (gaussianReal 0 1)) :
    |cov[fun ω => f (Z ω 0), fun ω => g (Z ω 1); P]| ≤
      |ρ| * √Var[fun ω => f (Z ω 0); P] * √Var[fun ω => g (Z ω 1); P] := by
  have hρ2 := mem_Icc_sq_le_one hρ
  have hf' : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 2) => f (z 0))
      (bivariateNormal ρ) :=
    hf.aestronglyMeasurable.comp_measurePreserving (measurePreserving_bivariateNormal_fst hρ2)
  have hg' : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 2) => g (z 1))
      (bivariateNormal ρ) :=
    hg.aestronglyMeasurable.comp_measurePreserving (measurePreserving_bivariateNormal_snd hρ2)
  have hc := hZ.covariance_fun_comp hf'.aemeasurable hg'.aemeasurable
  have hv1 : Var[fun ω => f (Z ω 0); P] =
      Var[fun z : EuclideanSpace ℝ (Fin 2) => f (z 0); bivariateNormal ρ] := by
    rw [← hZ.map_eq] at hf' ⊢
    rw [variance_map hf'.aemeasurable hZ.aemeasurable]
    rfl
  have hv2 : Var[fun ω => g (Z ω 1); P] =
      Var[fun z : EuclideanSpace ℝ (Fin 2) => g (z 1); bivariateNormal ρ] := by
    rw [← hZ.map_eq] at hg' ⊢
    rw [variance_map hg'.aemeasurable hZ.aemeasurable]
    rfl
  rw [hc, hv1, hv2]
  exact abs_covariance_bivariateNormal_le hρ hf hg

/-- **Gaussian maximal correlation for two coordinates of `N(0, R)`.** For `R` positive
semidefinite with unit diagonal and `f`, `g` square integrable under `N(0, 1)`,
`|Cov(f(Z_j), g(Z_k))| ≤ |R_{jk}| √Var f(Z_j) √Var g(Z_k)` under `N(0, R)`. -/
theorem abs_covariance_multivariateGaussian_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℝ} (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1) (j k : ι) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1)) :
    |cov[fun z : EuclideanSpace ℝ ι => f (z j), fun z => g (z k); multivariateGaussian 0 R]| ≤
      |R j k| * √Var[fun z : EuclideanSpace ℝ ι => f (z j); multivariateGaussian 0 R] *
        √Var[fun z : EuclideanSpace ℝ ι => g (z k); multivariateGaussian 0 R] := by
  have hρ := mem_Icc_of_posSemidef hR hdiag j k
  have hρ2 := mem_Icc_sq_le_one hρ
  have hT : Measurable fun z : EuclideanSpace ℝ ι => !₂[z j, z k] := by fun_prop
  have hmap := map_pair_multivariateGaussian (j := j) (k := k) hR hdiag
  have hf' : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 2) => f (z 0))
      ((multivariateGaussian 0 R).map fun z => !₂[z j, z k]) := by
    rw [hmap]
    exact hf.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_bivariateNormal_fst hρ2)
  have hg' : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 2) => g (z 1))
      ((multivariateGaussian 0 R).map fun z => !₂[z j, z k]) := by
    rw [hmap]
    exact hg.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_bivariateNormal_snd hρ2)
  have hc := covariance_map hf' hg' hT.aemeasurable
  have hv1 := variance_map hf'.aemeasurable hT.aemeasurable
  have hv2 := variance_map hg'.aemeasurable hT.aemeasurable
  rw [hmap] at hc hv1 hv2
  change _ = cov[fun z : EuclideanSpace ℝ ι => f (z j), fun z => g (z k); _] at hc
  change _ = Var[fun z : EuclideanSpace ℝ ι => f (z j); _] at hv1
  change _ = Var[fun z : EuclideanSpace ℝ ι => g (z k); _] at hv2
  rw [← hc, ← hv1, ← hv2]
  exact abs_covariance_bivariateNormal_le hρ hf hg

end PopulationAdjustment

end CausalInference
