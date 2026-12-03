/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.WeightedBootstrapPathMode

/-!
# The bootstrap of the weighted arm mean along almost every data path

Under the model primitives of the asymptotic normality theorem of the weighted arm mean, for
almost every data path `ω` the law of `√n (T*ₙ - m̂ₙ)` under resampling from the first `n`
observations of the path converges weakly to `N(0, σ²)`, `σ² = weightedArmVariance`; the same
holds for the unanchored comparison `c - T`.

The proof applies the path calculus of `WeightedBootstrapPathMode` (a path as a sample on the
one point space, Slutsky along a path, the expansions around a moving center). The data first
order conditions give `K̄ = 0` at the data for the centered linear term, so no term of the form
`√n (sample mean - population mean)` appears and no almost sure rate is needed: the proof uses
the strong law of large numbers for finitely many functions, the conditional Chebyshev bound
along the path and the deterministic expansions of the tilt.

## Main results

* `ae_resampleTendstoZero_pathData_sub_integral`: the strong law and the resample law of large
  numbers along almost every path.
* `tendsto_resampleMean_tiltWeight_sub`, `resampleTendstoZero_resampleMean_tiltWeight_sub`:
  transfers of the tilt.
* `isPathBootstrapLinear_bootstrapArmMean`: bootstrap linearity of the weighted arm mean along
  almost every path, from the model primitives.
* `ae_tendstoInDistribution_bootstrapArmMean`, `ae_tendstoInDistribution_bootstrapUnanchored`:
  the almost sure conditional limit laws `N(0, σ²)`.

## References

* B. Efron (1979), *Bootstrap methods: another look at the jackknife*, Annals of Statistics 7.
* P. J. Bickel and D. A. Freedman (1981), *Some asymptotic theory for the bootstrap*, Annals of
  Statistics 9.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Matrix Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace CausalInference

namespace PopulationAdjustment

open PointTreatment Bootstrap PosteriorLimit

variable {Ω 𝒪 : Type*} [MeasurableSpace 𝒪] {O : ℕ → Ω → 𝒪} {ω : Ω} [MeasurableSpace Ω]

/-! ### Laws of large numbers along a path and transfers of the tilt -/

/-- **The path law of large numbers.** For an i.i.d. sample and a measurable square integrable
`f`, almost every path has `n⁻¹ ∑ f(Oₖ) → E f` and, along it, the resample mean of `f` tends
to `E f` in conditional probability. -/
theorem ae_resampleTendstoZero_pathData_sub_integral {P : Measure Ω} [IsProbabilityMeasure P]
    (hO : IsIIDSample O P) {f : 𝒪 → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 (P.map (O 0))) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sampleMean f O n ω) atTop (𝓝 (∫ z, f z ∂(P.map (O 0)))) ∧
      ResampleTendstoZero (Measure.dirac ()) (pathData O ω) fun n _ y =>
        resampleMean f n y - ∫ z, f z ∂(P.map (O 0)) := by
  have h2 := memLp_comp_of_map hO hf hf2
  have hs1 := hO.tendsto_ae_smul_sum hf (h2.integrable one_le_two)
  have hs2 := hO.tendsto_ae_smul_sum (hf.pow_const 2) h2.integrable_sq
  filter_upwards [hs1, hs2] with ω h1 h2'
  have e1 : Tendsto (fun n => sampleMean f O n ω) atTop (𝓝 (∫ z, f z ∂(P.map (O 0)))) := by
    rw [← integral_comp_of_map hO hf]
    simpa only [sampleMean, smul_eq_mul] using h1
  refine ⟨e1, ?_⟩
  have e2 : Tendsto (fun n => sampleMean (fun z => f z ^ 2) O n ω) atTop
      (𝓝 (P[fun ω => f (O 0 ω) ^ 2])) := by
    simpa only [sampleMean, smul_eq_mul] using h2'
  have hK := e2.eventually (eventually_le_nhds (lt_add_one (P[fun ω => f (O 0 ω) ^ 2])))
  have hA := resampleTendstoZero_pathData_resampleMean_sub (g := fun _ => f) (fun _ => hf) hK
  refine (hA.add (resampleTendstoZero_of_tendsto (tendsto_sub_nhds_zero_iff.2 e1))).of_le
    (ResampleEventually.of_eventually (Eventually.of_forall fun n _ y => le_of_eq ?_))
  rw [sub_add_sub_cancel]

/-- A resample mean of a function bounded by `C` is bounded in conditional probability. -/
theorem resampleBounded_resampleMean_of_abs_le {𝒪' : Type*} [MeasurableSpace 𝒪']
    {P : Measure Ω} {O : ℕ → Ω → 𝒪'} {f : ℕ → Ω → 𝒪' → ℝ} {C : ℝ}
    (h : ∀ n ω z, |f n ω z| ≤ C) :
    ResampleBounded P O fun n ω y => resampleMean (f n ω) n y :=
  (resampleBounded_const C).of_le (ResampleEventually.of_eventually
    ((eventually_ge_atTop 1).mono fun n hn ω y => by
      have h1 := abs_resampleMean_le y (f := f n ω) (g := fun _ => C) fun i => h n ω (y i)
      rw [resampleMean_const y hn] at h1
      exact h1.trans (le_abs_self C)))

section Transfer

variable {𝒳 : Type*} {p : ℕ}

/-- **Transfer of the tilt along a sequence of samples.** If `bₙ → β₀` and the means of `|gₙ|`
over the samples `yₙ` are eventually bounded, then the means of `w_{bₙ} gₙ` and `w_{β₀} gₙ`
over `yₙ` have the same limit behavior. -/
theorem tendsto_resampleMean_tiltWeight_sub {φ : 𝒳 → Fin p → ℝ} {t : Fin p → ℝ} {B : ℝ}
    (hB : ∀ x, ‖φ x - t‖ ≤ B) (β₀ : Fin p → ℝ) {b : ℕ → Fin p → ℝ}
    (hb : Tendsto b atTop (𝓝 β₀)) (yn : (n : ℕ) → Fin n → 𝒳 × Bool × ℝ)
    {g : ℕ → 𝒳 × Bool × ℝ → ℝ} {K : ℝ}
    (hK : ∀ᶠ n in atTop, resampleMean (fun z => |g n z|) n (yn n) ≤ K) :
    Tendsto (fun n => resampleMean (fun z => tiltWeight φ t 0 (b n) z.1 * g n z) n (yn n) -
      resampleMean (fun z => tiltWeight φ t 0 β₀ z.1 * g n z) n (yn n)) atTop (𝓝 0) := by
  set B' := |B|
  have hBB' : ∀ x, ‖φ x - t‖ ≤ B' := fun x => (hB x).trans (le_abs_self B)
  set C := Real.exp (p * (‖β₀‖ * B')) * (2 * (p * B')) with hC
  have hu : Tendsto (fun n => ‖b n - β₀‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hb
  have hlim : Tendsto (fun n => C * ‖b n - β₀‖ * max K 0) atTop (𝓝 0) := by
    simpa using (hu.const_mul C).mul_const (max K 0)
  have hsmall : ∀ᶠ n in atTop, p * (‖b n - β₀‖ * B') ≤ 1 := by
    have : Tendsto (fun n => p * (‖b n - β₀‖ * B')) atTop (𝓝 0) := by
      simpa using (hu.mul_const B').const_mul (p : ℝ)
    exact this.eventually (eventually_le_nhds one_pos)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hK, hsmall] with n hn hs
  have h := abs_resampleMean_tiltWeight_sub_le hBB' β₀ (b n - β₀) (yn n) (g n) hs
  rw [add_sub_cancel] at h
  rw [Real.norm_eq_abs]
  refine h.trans ?_
  have hr : 0 ≤ resampleMean (fun z => |g n z|) n (yn n) :=
    resampleMean_nonneg _ fun i => abs_nonneg _
  calc Real.exp (p * (‖β₀‖ * B')) * (2 * (p * (‖b n - β₀‖ * B'))) *
        resampleMean (fun z => |g n z|) n (yn n)
      = C * ‖b n - β₀‖ * resampleMean (fun z => |g n z|) n (yn n) := by rw [hC]; ring
    _ ≤ C * ‖b n - β₀‖ * max K 0 := by
        gcongr
        exact hn.trans (le_max_left _ _)

/-- **Transfer of the tilt in conditional probability.** If `‖bₙ - β₀‖ → 0` and the resample
mean of `|gₙ|` is bounded, in conditional probability, then the resample means of `w_{bₙ} gₙ`
and `w_{β₀} gₙ` differ by a small term. -/
theorem resampleTendstoZero_resampleMean_tiltWeight_sub {P : Measure Ω}
    {O : ℕ → Ω → 𝒳 × Bool × ℝ} [MeasurableSpace 𝒳] {φ : 𝒳 → Fin p → ℝ} {t : Fin p → ℝ}
    {B : ℝ} (hB : ∀ x, ‖φ x - t‖ ≤ B) (β₀ : Fin p → ℝ) {b : ℕ → Ω → Fin p → ℝ}
    (hb : ResampleTendstoZero P O fun n ω _ => ‖b n ω - β₀‖)
    {g : ℕ → Ω → 𝒳 × Bool × ℝ → ℝ}
    (hg : ResampleBounded P O fun n ω y => resampleMean (fun z => |g n ω z|) n y) :
    ResampleTendstoZero P O fun n ω y =>
      resampleMean (fun z => tiltWeight φ t 0 (b n ω) z.1 * g n ω z) n y -
        resampleMean (fun z => tiltWeight φ t 0 β₀ z.1 * g n ω z) n y := by
  set B' := |B|
  have hBB' : ∀ x, ‖φ x - t‖ ≤ B' := fun x => (hB x).trans (le_abs_self B)
  set C := Real.exp (p * (‖β₀‖ * B')) * (2 * (p * B')) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ((hb.mul_bounded hg).const_mul C).of_le
    ((hb (1 / (p * B' + 1)) (by positivity)).mono fun n ω y h => ?_)
  rw [abs_norm] at h
  have hs : p * (‖b n ω - β₀‖ * B') ≤ 1 := by
    have h1 : p * (‖b n ω - β₀‖ * B') ≤ p * (1 / (p * B' + 1) * B') := by gcongr
    refine h1.trans ?_
    rw [show (p : ℝ) * (1 / (p * B' + 1) * B') = p * B' / (p * B' + 1) by ring,
      div_le_one (by positivity)]
    linarith
  have hd := abs_resampleMean_tiltWeight_sub_le hBB' β₀ (b n ω - β₀) y (g n ω) hs
  rw [add_sub_cancel] at hd
  have hr : 0 ≤ resampleMean (fun z => |g n ω z|) n y := resampleMean_nonneg _ fun i => abs_nonneg _
  have hR : 0 ≤ C * (‖b n ω - β₀‖ * resampleMean (fun z => |g n ω z|) n y) := by positivity
  rw [abs_of_nonneg hR]
  refine hd.trans (le_of_eq ?_)
  rw [hC]; ring

/-- `|c ⬝ᵥ (A *ᵥ v)| ≤ (∑ₗ ∑ⱼ |cₗ| |Aₗⱼ|) V` when every `|vⱼ| ≤ V`. -/
theorem abs_dotProduct_mulVec_le (c : Fin p → ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    {v : Fin p → ℝ} {V : ℝ} (hv : ∀ j, |v j| ≤ V) :
    |c ⬝ᵥ (A *ᵥ v)| ≤ (∑ l, ∑ j, |c l| * |A l j|) * V := by
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  calc |c l| * |∑ j, A l j * v j| ≤ |c l| * ∑ j, |A l j| * V := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = ∑ j, |c l| * |A l j| * V := by rw [Finset.mul_sum]; simp only [mul_assoc]

end Transfer

/-! ### Bootstrap linearity of the weighted arm mean along almost every path -/

section ArmMean

variable {𝒳 : Type*} {p : ℕ} [MeasurableSpace 𝒳]

/-- `|x| ≤ a |y| + b` gives `x² ≤ 2 a² y² + 2 b²`. -/
theorem sq_le_two_mul_sq_add_of_abs_le {x y a b : ℝ} (h : |x| ≤ a * |y| + b) :
    x ^ 2 ≤ 2 * a ^ 2 * y ^ 2 + 2 * b ^ 2 := by
  have h1 : x ^ 2 ≤ (a * |y| + b) ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h2 : (a * |y|) ^ 2 = a ^ 2 * y ^ 2 := by rw [mul_pow, sq_abs]
  nlinarith [sq_nonneg (a * |y| - b)]

/-- **Bootstrap linearity of the weighted arm mean along almost every path.** Under the model
primitives of the asymptotic normality theorem of the weighted arm mean (an i.i.d. sample, a
measurable feature with `‖φ(x) - t‖ ≤ B`, the margin condition, a positive probability of the
arm and a square integrable outcome), for almost every data path the bootstrap remainder of the
weighted arm mean with influence function `IF` tends to zero in conditional probability. -/
theorem isPathBootstrapLinear_bootstrapArmMean {P : Measure Ω} [IsProbabilityMeasure P]
    {O : ℕ → Ω → 𝒳 × Bool × ℝ} (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ}
    (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ} (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ}
    (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)}) (a : Bool)
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0))) :
    IsPathBootstrapLinear P O (bootstrapArmMean φ t a)
      (weightedArmInfluence (P.map (O 0)) φ t a) := by
  have hν1 : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  have hAL := sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin a hq hy
  set ν := P.map (O 0) with hν
  set β₀ := tiltMinimizer ν φ t with hβ₀
  set M := tiltedSecondMoment ν φ t β₀ with hM
  set m₀ := tiltArmMean ν φ t a β₀ with hm₀
  set qa := weightedArmMass ν φ t a with hqa
  set κ := weightedCoupling ν φ t a with hκ
  set ψ := weightedArmInfluence ν φ t a with hψ
  set B' := |B| with hB'
  have hBB' : ∀ x, ‖φ x - t‖ ≤ B' := fun x => (hB x).trans (le_abs_self B)
  have hB'0 : 0 ≤ B' := abs_nonneg B
  have hΔ : ∀ x j, |φ x j - t j| ≤ B' := fun x j => abs_apply_le_of_norm_le (hBB' x) j
  set W0 := Real.exp (p * (‖β₀‖ * B')) with hW0
  have hw0 : ∀ x, 0 < tiltWeight φ t 0 β₀ x ∧ tiltWeight φ t 0 β₀ x ≤ W0 := fun x =>
    ⟨tiltWeight_pos _ _ _ _ _, (tiltWeight_mem_Icc (hBB' x) le_rfl).2⟩
  have hW00 : 0 ≤ W0 := by positivity
  have hqa0 : 0 < qa := integral_armIndObs_mul_tiltWeight_pos hφ hB β₀ hq
  have hMu : IsUnit M.det :=
    isUnit_iff_ne_zero.2 (det_tiltedSecondMoment_ne_zero hφ hB hδ hmargin β₀)
  set lam := Real.exp (-(p * (‖β₀‖ * B))) * δ ^ 3 with hlam
  have hlam0 : 0 < lam := by positivity
  have hquad : ∀ u : Fin p → ℝ, lam * ‖u‖ ^ 2 ≤ ∑ j, ∑ k, u j * u k * M j k := fun u => by
    have h := quadratic_le_tiltedSecondMoment hφ hB hδ hmargin β₀ u
    calc lam * ‖u‖ ^ 2 = Real.exp (-(p * (‖β₀‖ * B))) * (‖u‖ * δ) ^ 2 * δ := by
          rw [hlam]; ring
      _ ≤ _ := h
  have hmw : Measurable fun z : 𝒳 × Bool × ℝ => tiltWeight φ t 0 β₀ z.1 :=
    measurable_tiltWeight_fst hφ t β₀
  have hmΔ : ∀ j, Measurable fun z : 𝒳 × Bool × ℝ => φ z.1 j - t j := fun j =>
    (measurable_feature_fst hφ j).sub_const _
  have hmA : Measurable fun z : 𝒳 × Bool × ℝ => armIndObs a z :=
    PointTreatment.measurable_armIndObs a
  have hmY : Measurable fun z : 𝒳 × Bool × ℝ => z.2.2 := measurable_snd.snd
  have hA1 : ∀ z : 𝒳 × Bool × ℝ, |armIndObs a z| ≤ 1 := fun z => by
    rcases armIndObs_eq_zero_or_one a z with h | h <;> rw [h] <;> simp
  have hlin : ∀ f : 𝒳 × Bool × ℝ → ℝ, Measurable f → ∀ A C : ℝ,
      (∀ z, |f z| ≤ A * |z.2.2| + C) → MemLp f 2 ν := fun f hf A C h =>
    MemLp.mono ((hy.norm.const_mul A).add (memLp_const C)) hf.aestronglyMeasurable
      (ae_of_all _ fun z => by
        simp only [Real.norm_eq_abs, Pi.add_apply]
        exact (h z).trans (le_abs_self _))
  -- the functions of the laws of large numbers
  have hint1 : ∀ j, ∫ z, tiltWeight φ t 0 β₀ z.1 * (φ z.1 j - t j) ∂ν = 0 :=
    integral_tiltWeight_tiltMinimizer_mul_sub hφ hB hδ hmargin
  have hint2 : ∀ j k, ∫ z, tiltWeight φ t 0 β₀ z.1 * (φ z.1 j - t j) * (φ z.1 k - t k) ∂ν =
      M j k := fun j k => by simp [hM, tiltedSecondMoment]
  have hint3 : ∫ z, tiltWeight φ t 0 β₀ z.1 * armIndObs a z ∂ν = qa := by
    rw [hqa, weightedArmMass]
    exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  have hi4 : Integrable (fun z : 𝒳 × Bool × ℝ =>
      armIndObs a z * tiltWeight φ t 0 β₀ z.1 * z.2.2) ν :=
    (hlin _ ((hmA.mul hmw).mul hmY) W0 0 fun z => by
      simp only [Pi.mul_apply]
      rw [abs_mul, abs_mul, abs_of_pos (hw0 z.1).1, add_zero]
      have h1 : |armIndObs a z| * tiltWeight φ t 0 β₀ z.1 ≤ W0 := by
        have := hA1 z
        have := hw0 z.1
        nlinarith [abs_nonneg (armIndObs a z)]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).integrable one_le_two
  have hi3 : Integrable (fun z : 𝒳 × Bool × ℝ => armIndObs a z * tiltWeight φ t 0 β₀ z.1) ν :=
    (memLp_two_of_abs_le (hmA.mul hmw) (C := W0) fun z => by
      simp only [Pi.mul_apply]
      rw [abs_mul, abs_of_pos (hw0 z.1).1]
      have := hA1 z
      have := (hw0 z.1).2
      nlinarith [abs_nonneg (armIndObs a z)]).integrable one_le_two
  have hint8 : ∫ z, armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (z.2.2 - m₀) ∂ν = 0 := by
    have hqa' : ∫ z, armIndObs a z * tiltWeight φ t 0 β₀ z.1 ∂ν = qa := rfl
    calc ∫ z, armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (z.2.2 - m₀) ∂ν
        = ∫ z, (armIndObs a z * tiltWeight φ t 0 β₀ z.1 * z.2.2 -
            m₀ * (armIndObs a z * tiltWeight φ t 0 β₀ z.1)) ∂ν :=
          integral_congr_ae (ae_of_all _ fun z => by ring)
      _ = (∫ z, armIndObs a z * tiltWeight φ t 0 β₀ z.1 * z.2.2 ∂ν) - m₀ * qa := by
          rw [integral_sub hi4 (hi3.const_mul m₀), integral_const_mul, hqa']
      _ = 0 := by
          rw [hm₀, tiltArmMean, hqa']
          field_simp
          ring
  have hb1 : ∀ (z : 𝒳 × Bool × ℝ) j, |tiltWeight φ t 0 β₀ z.1 * (φ z.1 j - t j)| ≤ W0 * B' :=
    fun z j => by
      rw [abs_mul, abs_of_pos (hw0 z.1).1]
      exact mul_le_mul (hw0 z.1).2 (hΔ _ j) (abs_nonneg _) hW00
  have hb5 : ∀ (z : 𝒳 × Bool × ℝ) k,
      |armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (φ z.1 k - t k)| ≤ W0 * B' := fun z k => by
    rw [abs_mul, abs_mul, abs_of_pos (hw0 z.1).1]
    have h1 : |armIndObs a z| * tiltWeight φ t 0 β₀ z.1 ≤ W0 := by
      have := hA1 z
      have := hw0 z.1
      nlinarith [abs_nonneg (armIndObs a z)]
    exact mul_le_mul h1 (hΔ _ k) (abs_nonneg _) hW00
  have L1 := ae_all_iff.2 fun j => ae_resampleTendstoZero_pathData_sub_integral hO
    (f := fun z => tiltWeight φ t 0 β₀ z.1 * (φ z.1 j - t j)) (hmw.mul (hmΔ j))
    (memLp_two_of_abs_le (hmw.mul (hmΔ j)) fun z => hb1 z j)
  have L2 := ae_all_iff.2 fun j => ae_all_iff.2 fun k =>
    ae_resampleTendstoZero_pathData_sub_integral hO
      (f := fun z => tiltWeight φ t 0 β₀ z.1 * (φ z.1 j - t j) * (φ z.1 k - t k))
      ((hmw.mul (hmΔ j)).mul (hmΔ k))
      (memLp_two_of_abs_le ((hmw.mul (hmΔ j)).mul (hmΔ k)) (C := W0 * B' * B') fun z => by
        rw [abs_mul]
        exact mul_le_mul (hb1 z j) (hΔ _ k) (abs_nonneg _) (by positivity))
  have L3 := ae_resampleTendstoZero_pathData_sub_integral hO
    (f := fun z => tiltWeight φ t 0 β₀ z.1 * armIndObs a z) (hmw.mul hmA)
    (memLp_two_of_abs_le (hmw.mul hmA) (C := W0) fun z => by
      rw [abs_mul, abs_of_pos (hw0 z.1).1]
      have := hA1 z
      have := hw0 z.1
      nlinarith [abs_nonneg (armIndObs a z)])
  have L5 := ae_all_iff.2 fun k => ae_resampleTendstoZero_pathData_sub_integral hO
    (f := fun z => armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (φ z.1 k - t k))
    ((hmA.mul hmw).mul (hmΔ k)) (memLp_two_of_abs_le ((hmA.mul hmw).mul (hmΔ k)) fun z => hb5 z k)
  have L7 := ae_all_iff.2 fun k => ae_resampleTendstoZero_pathData_sub_integral hO
    (f := fun z => armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (z.2.2 - m₀) * (φ z.1 k - t k))
    (((hmA.mul hmw).mul (hmY.sub_const _)).mul (hmΔ k))
    (hlin _ (((hmA.mul hmw).mul (hmY.sub_const _)).mul (hmΔ k)) (W0 * B') (W0 * B' * |m₀|)
      fun z => by
        have h := hb5 z k
        have e : armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (z.2.2 - m₀) * (φ z.1 k - t k) =
            armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (φ z.1 k - t k) * (z.2.2 - m₀) := by ring
        rw [e, abs_mul]
        calc _ ≤ W0 * B' * |z.2.2 - m₀| := mul_le_mul_of_nonneg_right h (abs_nonneg _)
          _ ≤ W0 * B' * (|z.2.2| + |m₀|) := by gcongr; exact abs_sub _ _
          _ = _ := by ring)
  have L8 := ae_resampleTendstoZero_pathData_sub_integral hO
    (f := fun z => armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (z.2.2 - m₀))
    ((hmA.mul hmw).mul (hmY.sub_const _))
    (hlin _ ((hmA.mul hmw).mul (hmY.sub_const _)) W0 (W0 * |m₀|) fun z => by
      have h1 : |armIndObs a z * tiltWeight φ t 0 β₀ z.1| ≤ W0 := by
        rw [abs_mul, abs_of_pos (hw0 z.1).1]
        have := hA1 z
        have := hw0 z.1
        nlinarith [abs_nonneg (armIndObs a z)]
      rw [abs_mul]
      calc _ ≤ W0 * |z.2.2 - m₀| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ W0 * (|z.2.2| + |m₀|) := by gcongr; exact abs_sub _ _
        _ = _ := by ring)
  have hmYa : Measurable fun z : 𝒳 × Bool × ℝ => |z.2.2| := continuous_abs.measurable.comp hmY
  have L9 := ae_resampleTendstoZero_pathData_sub_integral hO (f := fun z => |z.2.2|) hmYa
    (hlin _ hmYa 1 0 fun z => by simp)
  have hY2m := memLp_comp_of_map hO hmY hy
  have LY := hO.tendsto_ae_smul_sum (hmY.pow_const 2) hY2m.integrable_sq
  have Lψ := hO.tendsto_ae_smul_sum (hAL.measurable.pow_const 2) hAL.memLp.integrable_sq
  filter_upwards [L1, L2, L3, L5, L7, L8, L9, LY, Lψ] with ω h1 h2 h3 h5 h7 h8 h9 hY2 hψ2
  -- the data along the path
  set yn : (n : ℕ) → Fin n → 𝒳 × Bool × ℝ := fun n => dataPrefix O n ω with hyn
  have hsm : ∀ (f : 𝒳 × Bool × ℝ → ℝ) n, sampleMean f O n ω = resampleMean f n (yn n) :=
    fun f n => sampleMean_eq_resampleMean_dataPrefix f O n ω
  have hrfun : ∀ {n : ℕ} (y : Fin n → 𝒳 × Bool × ℝ) {f g : 𝒳 × Bool × ℝ → ℝ},
      (∀ z, f z = g z) → resampleMean f n y = resampleMean g n y := by
    intro n y f g h
    exact congrArg (fun f => resampleMean f n y) (funext h)
  have hs : ∀ j, Tendsto (fun n => resampleMean (fun z => tiltWeight φ t 0 β₀ z.1 *
      (φ z.1 j - t j)) n (yn n)) atTop (𝓝 0) := fun j => by
    have := (h1 j).1
    rw [hint1 j] at this
    exact this.congr fun n => hsm _ n
  have hMs : ∀ j k, Tendsto (fun n => resampleMean (fun z => tiltWeight φ t 0 β₀ z.1 *
      (φ z.1 j - t j) * (φ z.1 k - t k)) n (yn n)) atTop (𝓝 (M j k)) := fun j k => by
    have := (h2 j k).1
    rw [hint2 j k] at this
    exact this.congr fun n => hsm _ n
  have hlocd : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 0 < n ∧
      (∃ q ∈ balancingSet (fun i : Fin n => φ (yn n i).1 - t), ∀ i, 0 < q i) ∧
        ‖bootstrapTilt φ t n (yn n) - β₀‖ < ε := fun ε hε =>
    eventually_bootstrapTilt_of_moments hB β₀ M hlam0 hquad yn hs hMs hε
  set bh : ℕ → Fin p → ℝ := fun n => bootstrapTilt φ t n (yn n) with hbh
  have hbt : Tendsto bh atTop (𝓝 β₀) := Metric.tendsto_nhds.2 fun ε hε =>
    (hlocd ε hε).mono fun n h => by rw [dist_eq_norm]; exact h.2.2
  set R := ‖β₀‖ + 1 with hR
  have hRn : ∀ᶠ n in atTop, ‖bh n‖ ≤ R := (hlocd 1 one_pos).mono fun n h => by
    have := norm_sub_norm_le (bh n) β₀
    have := h.2.2
    linarith
  have hEY := h9.1
  have hK1 : ∀ᶠ n in atTop, resampleMean (fun z => |armIndObs a z|) n (yn n) ≤ 1 :=
    (eventually_ge_atTop 1).mono fun n hn =>
      (resampleMean_mono _ fun i => hA1 _).trans (resampleMean_const _ hn 1).le
  have hYn : ∀ᶠ n in atTop, resampleMean (fun z => |z.2.2|) n (yn n) ≤
      (∫ z, |z.2.2| ∂ν) + 1 := by
    have := hEY.eventually (eventually_le_nhds (lt_add_one (∫ z, |z.2.2| ∂ν)))
    exact this.mono fun n hn => (hsm _ n) ▸ hn
  have hD : Tendsto (fun n => resampleMean (fun z => armIndObs a z *
      tiltWeight φ t 0 (bh n) z.1) n (yn n)) atTop (𝓝 qa) := by
    have tr := tendsto_resampleMean_tiltWeight_sub hB β₀ hbt yn
      (g := fun _ z => armIndObs a z) hK1
    have h3' : Tendsto (fun n => resampleMean (fun z => tiltWeight φ t 0 β₀ z.1 *
        armIndObs a z) n (yn n)) atTop (𝓝 qa) := by
      have := h3.1
      rw [hint3] at this
      exact this.congr fun n => hsm _ n
    have := tr.add h3'
    rw [zero_add] at this
    refine this.congr fun n => ?_
    rw [sub_add_cancel]
    exact hrfun _ fun z => mul_comm _ _
  have hG : Tendsto (fun n => resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 *
      (armIndObs a z * (z.2.2 - m₀))) n (yn n)) atTop (𝓝 0) := by
    have hK2 : ∀ᶠ n in atTop, resampleMean (fun z => |armIndObs a z * (z.2.2 - m₀)|) n (yn n) ≤
        (∫ z, |z.2.2| ∂ν) + 1 + |m₀| := by
      filter_upwards [hYn, eventually_ge_atTop 1] with n hn hn1
      calc _ ≤ resampleMean (fun z => |z.2.2| + |m₀|) n (yn n) :=
            resampleMean_mono _ fun i => by
              rw [abs_mul]
              calc |armIndObs a (yn n i)| * |(yn n i).2.2 - m₀| ≤ 1 * |(yn n i).2.2 - m₀| :=
                    mul_le_mul_of_nonneg_right (hA1 _) (abs_nonneg _)
                _ ≤ _ := by rw [one_mul]; exact abs_sub _ _
        _ = resampleMean (fun z => |z.2.2|) n (yn n) + |m₀| := by
            rw [resampleMean_add, resampleMean_const _ hn1]
        _ ≤ _ := by linarith
    have tr := tendsto_resampleMean_tiltWeight_sub hB β₀ hbt yn
      (g := fun _ z => armIndObs a z * (z.2.2 - m₀)) hK2
    have h8' : Tendsto (fun n => resampleMean (fun z => tiltWeight φ t 0 β₀ z.1 *
        (armIndObs a z * (z.2.2 - m₀))) n (yn n)) atTop (𝓝 0) := by
      have := h8.1
      rw [hint8] at this
      refine this.congr fun n => ?_
      rw [hsm]
      exact hrfun _ fun z => by ring
    have := tr.add h8'
    rw [zero_add] at this
    exact this.congr fun n => by rw [sub_add_cancel]
  set Th : ℕ → ℝ := fun n => bootstrapArmMean φ t a n (yn n) with hTh
  have hTG : ∀ n, resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 (bh n) z.1) n (yn n) ≠
      0 → Th n - m₀ = resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 *
        (armIndObs a z * (z.2.2 - m₀))) n (yn n) /
        resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 (bh n) z.1) n (yn n) :=
    fun n hD0 => by
      have e : resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 *
          (armIndObs a z * (z.2.2 - m₀))) n (yn n) =
          resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 (bh n) z.1 * z.2.2) n (yn n) -
            m₀ * resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 (bh n) z.1) n (yn n) := by
        rw [← resampleMean_const_mul, ← resampleMean_sub]
        exact hrfun _ fun z => by ring
      have hb : bootstrapTilt φ t n (yn n) = bh n := rfl
      rw [e, hTh]
      simp only
      rw [bootstrapArmMean_eq_div, hb]
      field_simp
  have hT : Tendsto Th atTop (𝓝 m₀) := by
    have hq := hG.div hD hqa0.ne'
    rw [zero_div] at hq
    have hq' := hq.add_const m₀
    rw [zero_add] at hq'
    refine hq'.congr' ?_
    filter_upwards [hD.eventually (lt_mem_nhds (half_lt_self hqa0))] with n hn
    rw [Pi.div_apply, ← hTG n (by linarith)]
    ring
  -- conditional statements along the path
  have hThb : ∀ᶠ n in atTop, |Th n| ≤ |m₀| + 1 :=
    (hT.eventually (Metric.ball_mem_nhds m₀ one_pos)).mono fun n hn => by
      rw [Real.dist_eq] at hn
      have := abs_sub_abs_le_abs_sub (Th n) m₀
      linarith
  have hbpath : ResampleTendstoZero (Measure.dirac ()) (pathData O ω)
      fun n _ _ => ‖bh n - β₀‖ :=
    resampleTendstoZero_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.1 hbt)
  have hYb : ResampleBounded (Measure.dirac ()) (pathData O ω)
      fun n _ y => resampleMean (fun z => |z.2.2|) n y :=
    (h9.2.bounded.add (resampleBounded_const _)).of_le (ResampleEventually.of_eventually
      (Eventually.of_forall fun _ _ _ => by rw [sub_add_cancel]))
  set A0 := (B' + 1) * (|m₀| + 2) with hA0
  have hA0B : B' + 1 ≤ A0 := by
    rw [hA0]; nlinarith [abs_nonneg m₀]
  have hA0m : (B' + 1) * (|m₀| + 1) ≤ A0 := by
    rw [hA0]; nlinarith
  have hbnd : ∀ g : ℕ → 𝒳 × Bool × ℝ → ℝ,
      (∀ᶠ n in atTop, ∀ z, |g n z| ≤ A0 * |z.2.2| + A0) →
      ResampleBounded (Measure.dirac ()) (pathData O ω)
        fun n _ y => resampleMean (fun z => |g n z|) n y := fun g hg =>
    ((hYb.const_mul A0).add (resampleBounded_const A0)).of_le (ResampleEventually.of_eventually
      ((hg.and (eventually_ge_atTop 1)).mono fun n hgn _ y => by
        have h0 : 0 ≤ resampleMean (fun z => |g n z|) n y :=
          resampleMean_nonneg _ fun i => abs_nonneg _
        have h1 : resampleMean (fun z => |g n z|) n y ≤
            A0 * resampleMean (fun z => |z.2.2|) n y + A0 := by
          calc _ ≤ resampleMean (fun z => A0 * |z.2.2| + A0) n y :=
                resampleMean_mono _ fun i => hgn.1 _
            _ = _ := by rw [resampleMean_add, resampleMean_const_mul, resampleMean_const _ hgn.2]
        rw [abs_of_nonneg h0]
        exact h1.trans (le_abs_self _)))
  have hsp : ∀ j, ResampleTendstoZero (Measure.dirac ()) (pathData O ω) fun n _ y =>
      resampleMean (fun z => tiltWeight φ t 0 β₀ z.1 * (φ z.1 j - t j)) n y := fun j => by
    have := (h1 j).2
    rw [hint1 j] at this
    simpa only [sub_zero] using this
  have hMp : ∀ j k, ResampleTendstoZero (Measure.dirac ()) (pathData O ω) fun n _ y =>
      resampleMean (fun z => tiltWeight φ t 0 β₀ z.1 * (φ z.1 j - t j) * (φ z.1 k - t k)) n y -
        M j k := fun j k => by
    have := (h2 j k).2
    rwa [hint2 j k] at this
  have hloc : ∀ ε : ℝ, 0 < ε → ResampleEventually (Measure.dirac ()) (pathData O ω)
      fun n _ y => 0 < n ∧ (∃ q ∈ balancingSet (fun i : Fin n => φ (y i).1 - t), ∀ i, 0 < q i) ∧
        ‖bootstrapTilt φ t n y - bh n‖ < ε ∧ ‖bh n‖ ≤ R := fun ε hε => by
    have hA := resampleEventually_bootstrapTilt_of_moments (P := Measure.dirac ())
      (O := pathData O ω) hB β₀ M hlam0 hquad hsp hMp (half_pos hε)
    have hBd : ResampleEventually (Measure.dirac ()) (pathData O ω)
        fun n (_ : Unit) (_ : Fin n → 𝒳 × Bool × ℝ) => ‖bh n - β₀‖ < ε / 2 ∧ ‖bh n‖ ≤ R :=
      ResampleEventually.of_eventually (((hlocd (ε / 2) (half_pos hε)).and hRn).mono
        fun n h _ _ => ⟨h.1.2.2, h.2⟩)
    refine (hA.and hBd).mono fun n _ y h => ⟨h.1.1, h.1.2.1, ?_, h.2.2⟩
    calc ‖bootstrapTilt φ t n y - bh n‖ ≤ ‖bootstrapTilt φ t n y - β₀‖ + ‖β₀ - bh n‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε := by rw [norm_sub_rev β₀]; linarith [h.1.2.2, h.2.1]
  have hMT : ∀ j k, ResampleTendstoZero (Measure.dirac ()) (pathData O ω) fun n _ y =>
      resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 * (φ z.1 j - t j) *
        (φ z.1 k - t k)) n y - M j k := fun j k => by
    have tr := resampleTendstoZero_resampleMean_tiltWeight_sub (P := Measure.dirac ())
      (O := pathData O ω) hB β₀ (b := fun n _ => bh n) hbpath
      (g := fun _ _ z => (φ z.1 j - t j) * (φ z.1 k - t k))
      (resampleBounded_resampleMean_of_abs_le (C := B' * B') fun n ω z => by
        rw [abs_abs, abs_mul]
        exact mul_le_mul (hΔ _ j) (hΔ _ k) (abs_nonneg _) hB'0)
    refine (tr.add (hMp j k)).of_le (ResampleEventually.of_eventually
      (Eventually.of_forall fun n _ y => le_of_eq (congrArg abs ?_)))
    rw [hrfun y (f := fun z => tiltWeight φ t 0 (bh n) z.1 * (φ z.1 j - t j) * (φ z.1 k - t k))
      (g := fun z => tiltWeight φ t 0 (bh n) z.1 * ((φ z.1 j - t j) * (φ z.1 k - t k)))
      (fun z => mul_assoc _ _ _),
      hrfun y (f := fun z => tiltWeight φ t 0 β₀ z.1 * (φ z.1 j - t j) * (φ z.1 k - t k))
      (g := fun z => tiltWeight φ t 0 β₀ z.1 * ((φ z.1 j - t j) * (φ z.1 k - t k)))
      (fun z => mul_assoc _ _ _)]
    ring
  set WR := Real.exp (p * (R * B')) with hWR
  have hwR : ∀ n, ‖bh n‖ ≤ R → ∀ x,
      0 < tiltWeight φ t 0 (bh n) x ∧ tiltWeight φ t 0 (bh n) x ≤ WR := fun n hn x =>
    ⟨tiltWeight_pos _ _ _ _ _, (tiltWeight_mem_Icc (hBB' x) hn).2⟩
  have hsB : ∀ j, ResampleBounded (Measure.dirac ()) (pathData O ω) fun n _ y => √(n : ℝ) *
      resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 * (φ z.1 j - t j)) n y := fun j => by
    have hK : ∀ᶠ n in atTop, sampleMean (fun z => (tiltWeight φ t 0 (bh n) z.1 *
        (φ z.1 j - t j)) ^ 2) O n ω ≤ (WR * B') ^ 2 := by
      filter_upwards [hRn, eventually_ge_atTop 1] with n hn hn1
      rw [hsm]
      calc _ ≤ resampleMean (fun _ => (WR * B') ^ 2) n (yn n) := resampleMean_mono _ fun i => by
              rw [← sq_abs]
              refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
              rw [abs_mul, abs_of_pos (hwR n hn _).1]
              exact mul_le_mul (hwR n hn _).2 (hΔ _ j) (abs_nonneg _) (by positivity)
        _ = _ := resampleMean_const _ hn1 _
    have hb := resampleBounded_pathData_sqrt_mul (O := O) (ω := ω)
      (g := fun n z => tiltWeight φ t 0 (bh n) z.1 * (φ z.1 j - t j))
      (fun n => (measurable_tiltWeight_fst hφ t _).mul (hmΔ j)) hK
    refine hb.of_le (ResampleEventually.of_eventually ((hlocd 1 one_pos).mono
      fun n h _ y => le_of_eq (congrArg abs ?_)))
    have hf : resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 * (φ z.1 j - t j)) n (yn n) =
        0 := resampleMean_tiltWeight_bootstrapTilt_eq_zero φ t h.2.1 j
    rw [hsm, hf, sub_zero]
  have hgbound : ∀ k : Fin p, ∀ᶠ n in atTop, ∀ z : 𝒳 × Bool × ℝ,
      |armIndObs a z * (z.2.2 - Th n) * (φ z.1 k - t k)| ≤ A0 * |z.2.2| + A0 := fun k =>
    hThb.mono fun n hn z => by
      rw [abs_mul, abs_mul]
      have h1 : |z.2.2 - Th n| ≤ |z.2.2| + (|m₀| + 1) := (abs_sub _ _).trans (by linarith)
      have h2 : |armIndObs a z| * |z.2.2 - Th n| ≤ |z.2.2| + (|m₀| + 1) := by
        have := hA1 z
        nlinarith [abs_nonneg (armIndObs a z), abs_nonneg (z.2.2 - Th n)]
      calc |armIndObs a z| * |z.2.2 - Th n| * |φ z.1 k - t k|
          ≤ (|z.2.2| + (|m₀| + 1)) * B' :=
            mul_le_mul h2 (hΔ _ k) (abs_nonneg _) (by positivity)
        _ ≤ A0 * |z.2.2| + A0 := by
            have e1 : B' * |z.2.2| ≤ A0 * |z.2.2| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            have e2 : B' * (|m₀| + 1) ≤ A0 := by nlinarith [abs_nonneg m₀]
            linarith
  have hgbound2 : ∀ᶠ n in atTop, ∀ z : 𝒳 × Bool × ℝ,
      |armIndObs a z * (z.2.2 - Th n)| ≤ A0 * |z.2.2| + A0 :=
    hThb.mono fun n hn z => by
      rw [abs_mul]
      have h1 : |z.2.2 - Th n| ≤ |z.2.2| + (|m₀| + 1) := (abs_sub _ _).trans (by linarith)
      have h2 : |armIndObs a z| * |z.2.2 - Th n| ≤ |z.2.2| + (|m₀| + 1) := by
        have := hA1 z
        nlinarith [abs_nonneg (armIndObs a z), abs_nonneg (z.2.2 - Th n)]
      have e1 : |z.2.2| ≤ A0 * |z.2.2| := by
        have : (1 : ℝ) ≤ A0 := by linarith
        nlinarith [abs_nonneg z.2.2]
      have e2 : |m₀| + 1 ≤ A0 := by nlinarith [abs_nonneg m₀]
      linarith
  have hRk : ∀ k, ResampleTendstoZero (Measure.dirac ()) (pathData O ω) fun n _ y =>
      resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 * (armIndObs a z * (z.2.2 - Th n)) *
        (φ z.1 k - t k)) n y - κ k := fun k => by
    have tr := resampleTendstoZero_resampleMean_tiltWeight_sub (P := Measure.dirac ())
      (O := pathData O ω) hB β₀ (b := fun n _ => bh n) hbpath
      (g := fun n _ z => armIndObs a z * (z.2.2 - Th n) * (φ z.1 k - t k))
      (hbnd _ (hgbound k))
    have h7p : ResampleTendstoZero (Measure.dirac ()) (pathData O ω) fun n _ y =>
        resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (z.2.2 - m₀) *
          (φ z.1 k - t k)) n y - κ k := (h7 k).2
    have h5b : ResampleBounded (Measure.dirac ()) (pathData O ω) fun n _ y =>
        resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (φ z.1 k - t k)) n y :=
      ((h5 k).2.bounded.add (resampleBounded_const _)).of_le (ResampleEventually.of_eventually
        (Eventually.of_forall fun _ _ _ => by rw [sub_add_cancel]))
    have hdet : ResampleTendstoZero (Measure.dirac ()) (pathData O ω)
        fun n (_ : Unit) (_ : Fin n → 𝒳 × Bool × ℝ) => m₀ - Th n :=
      resampleTendstoZero_of_tendsto (by simpa using (tendsto_const_nhds (x := m₀)).sub hT)
    refine (tr.add (h7p.add (hdet.mul_bounded h5b))).of_le (ResampleEventually.of_eventually
      (Eventually.of_forall fun n _ y => le_of_eq (congrArg abs ?_)))
    have e1 := hrfun y (f := fun z => tiltWeight φ t 0 (bh n) z.1 *
      (armIndObs a z * (z.2.2 - Th n)) * (φ z.1 k - t k))
      (g := fun z => tiltWeight φ t 0 (bh n) z.1 *
        (armIndObs a z * (z.2.2 - Th n) * (φ z.1 k - t k))) (fun z => by ring)
    have e2 : resampleMean (fun z => tiltWeight φ t 0 β₀ z.1 *
        (armIndObs a z * (z.2.2 - Th n) * (φ z.1 k - t k))) n y =
        resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (z.2.2 - m₀) *
          (φ z.1 k - t k)) n y + (m₀ - Th n) *
        resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (φ z.1 k - t k)) n y := by
      rw [← resampleMean_const_mul, ← resampleMean_add]
      exact hrfun y fun z => by ring
    rw [e1, e2]
    ring
  have hDT0 : ResampleTendstoZero (Measure.dirac ()) (pathData O ω) fun n _ y =>
      resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 * armIndObs a z) n y - qa := by
    have tr := resampleTendstoZero_resampleMean_tiltWeight_sub (P := Measure.dirac ())
      (O := pathData O ω) hB β₀ (b := fun n _ => bh n) hbpath
      (g := fun _ _ z => armIndObs a z)
      (resampleBounded_resampleMean_of_abs_le (C := 1) fun _ _ z => by
        rw [abs_abs]; exact hA1 z)
    have h3p := h3.2
    rw [hint3] at h3p
    exact (tr.add h3p).of_le (ResampleEventually.of_eventually
      (Eventually.of_forall fun _ _ _ => by rw [sub_add_sub_cancel]))
  have hgB : ResampleBounded (Measure.dirac ()) (pathData O ω) fun n _ y =>
      resampleMean (fun z => |armIndObs a z * (z.2.2 - Th n)|) n y :=
    hbnd (fun n z => armIndObs a z * (z.2.2 - Th n)) hgbound2
  -- the linear term at the moving center and its distance to the influence function
  set Kf : ℕ → 𝒳 × Bool × ℝ → ℝ := fun n z => tiltWeight φ t 0 (bh n) z.1 *
    (armIndObs a z * (z.2.2 - Th n)) -
      κ ⬝ᵥ (M⁻¹ *ᵥ fun j => tiltWeight φ t 0 (bh n) z.1 * (φ z.1 j - t j)) with hKf
  set d : ℕ → 𝒳 × Bool × ℝ → ℝ := fun n z => qa⁻¹ * Kf n z - ψ z with hd
  have hKm : ∀ n, Measurable (Kf n) := fun n => by
    have hwn := measurable_tiltWeight_fst hφ t (bh n)
    have h2 : Measurable fun z : 𝒳 × Bool × ℝ =>
        κ ⬝ᵥ (M⁻¹ *ᵥ fun j => tiltWeight φ t 0 (bh n) z.1 * (φ z.1 j - t j)) := by
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.measurable_sum _ fun l _ => measurable_const.mul
        (Finset.measurable_sum _ fun j _ => measurable_const.mul (hwn.mul (hmΔ j)))
    exact (hwn.mul (hmA.mul (hmY.sub_const _))).sub h2
  have hdm : ∀ n, Measurable (d n) := fun n => (measurable_const.mul (hKm n)).sub hAL.measurable
  have hsK : ∀ᶠ n in atTop, sampleMean (Kf n) O n ω = 0 := by
    filter_upwards [hlocd 1 one_pos, hD.eventually (lt_mem_nhds (half_lt_self hqa0))]
      with n hl hDn
    have hfoc : (fun j => resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 *
        (φ z.1 j - t j)) n (yn n)) = 0 :=
      funext fun j => resampleMean_tiltWeight_bootstrapTilt_eq_zero φ t hl.2.1 j
    have hDne : resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 (bh n) z.1) n (yn n) ≠
        0 := by linarith
    have hThn : Th n = resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 (bh n) z.1 *
        z.2.2) n (yn n) / resampleMean (fun z => armIndObs a z *
          tiltWeight φ t 0 (bh n) z.1) n (yn n) := bootstrapArmMean_eq_div φ t a n (yn n)
    have hG0 : resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 *
        (armIndObs a z * (z.2.2 - Th n))) n (yn n) = 0 := by
      have e : resampleMean (fun z => tiltWeight φ t 0 (bh n) z.1 *
          (armIndObs a z * (z.2.2 - Th n))) n (yn n) =
          resampleMean (fun z => armIndObs a z * tiltWeight φ t 0 (bh n) z.1 * z.2.2) n (yn n) -
            Th n * resampleMean (fun z => armIndObs a z *
              tiltWeight φ t 0 (bh n) z.1) n (yn n) := by
        rw [← resampleMean_const_mul, ← resampleMean_sub]
        exact hrfun _ fun z => by ring
      rw [e, hThn]
      field_simp
      ring
    rw [hsm, hKf]
    simp only
    rw [resampleMean_sub, resampleMean_dotProduct_mulVec, hG0, hfoc, Matrix.mulVec_zero,
      dotProduct_zero, sub_zero]
  set Cκ := ∑ l, ∑ j, |κ l| * |M⁻¹ l j| with hCκ
  set e : ℕ → ℝ := fun n => W0 * (2 * (p * (‖bh n - β₀‖ * B'))) with he
  set an : ℕ → ℝ := fun n => qa⁻¹ * e n with han
  set bn : ℕ → ℝ := fun n => qa⁻¹ * (e n * |Th n| + W0 * |m₀ - Th n| + Cκ * (e n * B'))
    with hbn
  have hnorm : Tendsto (fun n => ‖bh n - β₀‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hbt
  have hel : Tendsto e atTop (𝓝 0) := by
    simpa using (((hnorm.mul_const B').const_mul (p : ℝ)).const_mul 2).const_mul W0
  have hThabs : Tendsto (fun n => |Th n|) atTop (𝓝 |m₀|) := hT.abs
  have hdiff : Tendsto (fun n => |m₀ - Th n|) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := m₀)).sub hT).abs
  have hanl : Tendsto an atTop (𝓝 0) := by simpa using hel.const_mul qa⁻¹
  have hbnl : Tendsto bn atTop (𝓝 0) := by
    simpa using (((hel.mul hThabs).add (hdiff.const_mul W0)).add
      ((hel.mul_const B').const_mul Cκ)).const_mul qa⁻¹
  have hY2' : Tendsto (fun n => sampleMean (fun z => z.2.2 ^ 2) O n ω) atTop
      (𝓝 (P[fun ω => (O 0 ω).2.2 ^ 2])) := by
    simpa only [sampleMean, smul_eq_mul] using hY2
  have hlim : Tendsto (fun n => 2 * an n ^ 2 * sampleMean (fun z => z.2.2 ^ 2) O n ω +
      2 * bn n ^ 2) atTop (𝓝 0) := by
    simpa using (((hanl.pow 2).const_mul 2).mul hY2').add ((hbnl.pow 2).const_mul 2)
  have hsmall : ∀ᶠ n in atTop, p * (‖bh n - β₀‖ * B') ≤ 1 := by
    have : Tendsto (fun n => p * (‖bh n - β₀‖ * B')) atTop (𝓝 0) := by
      simpa using (hnorm.mul_const B').const_mul (p : ℝ)
    exact this.eventually (eventually_le_nhds one_pos)
  have hψq : ∀ z, qa * ψ z = armIndObs a z * tiltWeight φ t 0 β₀ z.1 * (z.2.2 - m₀) -
      κ ⬝ᵥ (M⁻¹ *ᵥ fun j => tiltWeight φ t 0 β₀ z.1 * (φ z.1 j - t j)) := fun z => by
    simp only [hψ, weightedArmInfluence]
    exact mul_div_cancel₀ _ hqa0.ne'
  have hdpt : ∀ᶠ n in atTop, ∀ z, |d n z| ≤ an n * |z.2.2| + bn n := by
    filter_upwards [hsmall] with n hu z
    have hwd : ∀ x, |tiltWeight φ t 0 (bh n) x - tiltWeight φ t 0 β₀ x| ≤ e n := fun x => by
      have h := abs_tiltWeight_add_mul_sub_le' hBB' β₀ (bh n - β₀) x 1 hu
      simp only [add_sub_cancel, mul_one, abs_one] at h
      exact h
    have hsplit : Kf n z - qa * ψ z =
        (tiltWeight φ t 0 (bh n) z.1 - tiltWeight φ t 0 β₀ z.1) *
          (armIndObs a z * (z.2.2 - Th n)) +
        tiltWeight φ t 0 β₀ z.1 * armIndObs a z * (m₀ - Th n) -
        κ ⬝ᵥ (M⁻¹ *ᵥ fun j => (tiltWeight φ t 0 (bh n) z.1 - tiltWeight φ t 0 β₀ z.1) *
          (φ z.1 j - t j)) := by
      have hk : κ ⬝ᵥ (M⁻¹ *ᵥ fun j => (tiltWeight φ t 0 (bh n) z.1 -
          tiltWeight φ t 0 β₀ z.1) * (φ z.1 j - t j)) =
          κ ⬝ᵥ (M⁻¹ *ᵥ fun j => tiltWeight φ t 0 (bh n) z.1 * (φ z.1 j - t j)) -
            κ ⬝ᵥ (M⁻¹ *ᵥ fun j => tiltWeight φ t 0 β₀ z.1 * (φ z.1 j - t j)) := by
        rw [← dotProduct_sub, ← Matrix.mulVec_sub]
        congr 2
        funext j
        simp only [Pi.sub_apply]
        ring
      rw [hψq, hk]
      simp only [hKf]
      ring
    have h1 : |(tiltWeight φ t 0 (bh n) z.1 - tiltWeight φ t 0 β₀ z.1) *
        (armIndObs a z * (z.2.2 - Th n))| ≤ e n * (|z.2.2| + |Th n|) := by
      rw [abs_mul]
      refine mul_le_mul (hwd _) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hwd z.1))
      rw [abs_mul]
      calc |armIndObs a z| * |z.2.2 - Th n| ≤ 1 * |z.2.2 - Th n| :=
            mul_le_mul_of_nonneg_right (hA1 z) (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact abs_sub _ _
    have h2 : |tiltWeight φ t 0 β₀ z.1 * armIndObs a z * (m₀ - Th n)| ≤ W0 * |m₀ - Th n| := by
      rw [abs_mul, abs_mul, abs_of_pos (hw0 z.1).1]
      have h3 : tiltWeight φ t 0 β₀ z.1 * |armIndObs a z| ≤ W0 := by
        have := hA1 z
        have := hw0 z.1
        nlinarith [abs_nonneg (armIndObs a z)]
      exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    have h3 : |κ ⬝ᵥ (M⁻¹ *ᵥ fun j => (tiltWeight φ t 0 (bh n) z.1 - tiltWeight φ t 0 β₀ z.1) *
        (φ z.1 j - t j))| ≤ Cκ * (e n * B') :=
      abs_dotProduct_mulVec_le κ M⁻¹ fun j => by
        rw [abs_mul]
        exact mul_le_mul (hwd _) (hΔ _ j) (abs_nonneg _) ((abs_nonneg _).trans (hwd z.1))
    have hdz : d n z = qa⁻¹ * (Kf n z - qa * ψ z) := by
      simp only [hd]
      field_simp
    rw [hdz, hsplit, abs_mul, abs_of_pos (inv_pos.2 hqa0)]
    have hq0 : 0 ≤ qa⁻¹ := (inv_pos.2 hqa0).le
    calc qa⁻¹ * |_| ≤ qa⁻¹ * (e n * (|z.2.2| + |Th n|) + W0 * |m₀ - Th n| + Cκ * (e n * B')) :=
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
            linarith [abs_add_le ((tiltWeight φ t 0 (bh n) z.1 - tiltWeight φ t 0 β₀ z.1) *
              (armIndObs a z * (z.2.2 - Th n)))
              (tiltWeight φ t 0 β₀ z.1 * armIndObs a z * (m₀ - Th n))])) hq0
      _ = an n * |z.2.2| + bn n := by simp only [han, hbn]; ring
  have hdsq : Tendsto (fun n => sampleMean (fun z => d n z ^ 2) O n ω) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hlim
    · rw [hsm]
      exact resampleMean_nonneg _ fun i => sq_nonneg _
    · filter_upwards [hdpt, eventually_ge_atTop 1] with n hn hn1
      rw [hsm, hsm]
      calc resampleMean (fun z => d n z ^ 2) n (yn n)
          ≤ resampleMean (fun z => 2 * an n ^ 2 * z.2.2 ^ 2 + 2 * bn n ^ 2) n (yn n) :=
            resampleMean_mono _ fun i => sq_le_two_mul_sq_add_of_abs_le (hn (yn n i))
        _ = _ := by
            rw [resampleMean_add, resampleMean_const_mul, resampleMean_const _ hn1]
  -- the conclusion
  have hKψ : ∀ᶠ n in atTop, sampleMean (fun z => ψ z ^ 2) O n ω ≤
      P[fun ω => ψ (O 0 ω) ^ 2] + 1 :=
    (hψ2.eventually (eventually_le_nhds (lt_add_one _))).mono fun n hn => by
      simpa only [sampleMean, smul_eq_mul] using hn
  have S := resampleTendstoZero_pathData_sqrt_mul (O := O) (ω := ω) (g := d) hdm hdsq
  have Bψ := resampleBounded_pathData_sqrt_mul (O := O) (ω := ω) (g := fun _ => ψ)
    (fun _ => hAL.measurable) hKψ
  have e1 : ∀ n (y : Fin n → 𝒳 × Bool × ℝ),
      resampleMean (d n) n y = qa⁻¹ * resampleMean (Kf n) n y - resampleMean ψ n y :=
    fun n y => by rw [hd, resampleMean_sub, resampleMean_const_mul]
  have hV : ResampleBounded (Measure.dirac ()) (pathData O ω) fun n _ y =>
      √(n : ℝ) * resampleMean (Kf n) n y :=
    ((S.bounded.add Bψ).const_mul qa).of_le (ResampleEventually.of_eventually
      (hsK.mono fun n hn _ y => le_of_eq (congrArg abs (by
        rw [hsm] at hn
        rw [hsm, hsm, e1, e1, hn]
        field_simp
        ring))))
  have hmain := bootstrapArmMean_linear_of_center (P := Measure.dirac ()) (O := pathData O ω)
    hB a (fun n _ => bh n) (fun n _ => Th n) (R := R) M hMu hloc hMT hsB κ hqa0 hRk hDT0 hgB hV
  refine isBootstrapLinear_pathData_of_resampleTendstoZero ((hmain.add S).of_le
    (ResampleEventually.of_eventually (hsK.mono fun n hn _ y => le_of_eq (congrArg abs ?_))))
  have hThn : bootstrapArmMean φ t a n (dataPrefix O n ω) = Th n := rfl
  rw [hsm] at hn
  rw [bootstrapRemainder, hThn, hsm, hsm, e1, e1, hn]
  ring

/-- `Var IF(O_0) = σ²`: the influence function of the weighted arm mean has mean zero. -/
theorem variance_weightedArmInfluence {P : Measure Ω} [IsProbabilityMeasure P]
    {O : ℕ → Ω → 𝒳 × Bool × ℝ} (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ}
    (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ} (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ}
    (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)}) (a : Bool)
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0))) :
    Var[fun ω => weightedArmInfluence (P.map (O 0)) φ t a (O 0 ω); P] =
      weightedArmVariance (P.map (O 0)) φ t a := by
  have hAL := sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin a hq hy
  have hm : AEMeasurable (fun ω => weightedArmInfluence (P.map (O 0)) φ t a (O 0 ω)) P :=
    hAL.measurable.comp_aemeasurable (hO.aemeasurable 0)
  rw [variance_of_integral_eq_zero hm hAL.integral_eq_zero, weightedArmVariance,
    integral_map (hO.aemeasurable 0) (hAL.measurable.pow_const 2).aestronglyMeasurable]

/-- **The almost sure conditional limit law of the bootstrap weighted arm mean.** Under the
model primitives of the asymptotic normality theorem of the weighted arm mean, for almost every
data path the law of `√n (T*ₙ - m̂ₙ)` under resampling converges weakly to `N(0, σ²)`,
`σ² = weightedArmVariance`. -/
theorem ae_tendstoInDistribution_bootstrapArmMean {P : Measure Ω} [IsProbabilityMeasure P]
    {O : ℕ → Ω → 𝒳 × Bool × ℝ} (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ}
    (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ} (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ}
    (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)}) (a : Bool)
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0))) :
    ∀ᵐ ω ∂P, TendstoInDistribution (fun (n : ℕ) (y : Fin n → 𝒳 × Bool × ℝ) =>
      √(n : ℝ) * (bootstrapArmMean φ t a n y - sampleBalancedArmMean φ t O a n ω)) atTop
      (fun x => x) (fun n => resampleLaw O n ω)
      (gaussianReal 0 (weightedArmVariance (P.map (O 0)) φ t a).toNNReal) := by
  have hAL := sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin a hq hy
  have h := (isPathBootstrapLinear_bootstrapArmMean hO hφ hB hδ hmargin a hq hy
    ).ae_tendstoInDistribution hO (measurable_bootstrapArmMean hφ t a) hAL.measurable hAL.memLp
  rwa [variance_weightedArmInfluence hO hφ hB hδ hmargin a hq hy] at h

/-- **The almost sure conditional limit law of the unanchored comparison.** For a comparator
mean `c` reported in aggregate, under the model primitives of the asymptotic normality theorem
of the weighted arm mean, for almost every data path the law of
`√n ((c - T*ₙ) - (c - m̂ₙ))` under resampling converges weakly to `N(0, σ²)`. -/
theorem ae_tendstoInDistribution_bootstrapUnanchored {P : Measure Ω} [IsProbabilityMeasure P]
    {O : ℕ → Ω → 𝒳 × Bool × ℝ} (hO : IsIIDSample O P) {φ : 𝒳 → Fin p → ℝ}
    (hφ : Measurable φ) {t : Fin p → ℝ} {B : ℝ} (hB : ∀ x, ‖φ x - t‖ ≤ B) {δ : ℝ}
    (hδ : 0 < δ) (hmargin : ∀ v : Fin p → ℝ, ‖v‖ = 1 →
      δ ≤ (P.map (O 0)).real {z | δ ≤ v ⬝ᵥ (φ z.1 - t)}) (a : Bool)
    (hq : 0 < (P.map (O 0)).real {z | z.2.1 = a})
    (hy : MemLp (fun z : 𝒳 × Bool × ℝ => z.2.2) 2 (P.map (O 0))) (c : ℝ) :
    ∀ᵐ ω ∂P, TendstoInDistribution (fun (n : ℕ) (y : Fin n → 𝒳 × Bool × ℝ) =>
      √(n : ℝ) * ((c - bootstrapArmMean φ t a n y) - (c - sampleBalancedArmMean φ t O a n ω)))
      atTop (fun x => x) (fun n => resampleLaw O n ω)
      (gaussianReal 0 (weightedArmVariance (P.map (O 0)) φ t a).toNNReal) := by
  have hAL := sampleBalancedArmMean_isAsymptoticallyLinear hO hφ hB hδ hmargin a hq hy
  have h := (isPathBootstrapLinear_bootstrapArmMean hO hφ hB hδ hmargin a hq hy
    ).ae_tendstoInDistribution_const_sub hO (measurable_bootstrapArmMean hφ t a)
      hAL.measurable hAL.memLp c
  rwa [variance_weightedArmInfluence hO hφ hB hδ hmargin a hq hy] at h

end ArmMean

end PopulationAdjustment

end CausalInference
