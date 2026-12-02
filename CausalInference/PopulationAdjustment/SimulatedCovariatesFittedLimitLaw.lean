/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.OutcomeModelFitNormality
public import CausalInference.PopulationAdjustment.SimulatedCovariatesLimitLaw
public import CausalInference.PopulationAdjustment.SimulatedCovariatesConsistency

/-!
# Limit law of the simulated comparison at the fitted surface

The outcome surface of the index trial is fitted by least squares, `x ↦ u(x) ⬝ β̂_n` for a
design row `u` of the arm, and averaged over `m_n` simulated covariate vectors
`X'_i = nortaMap μ (Z_i)`, `Z_i` i.i.d. `N(0, R)`, drawn independently of the trial sample:

  `Ŝ_n = m_n⁻¹ ∑_{i < m_n} u(X'_i) ⬝ β̂_n`.

**Regime.** `m_n → ∞` and `n / m_n → ρ` with `ρ ≥ 0`: `ρ > 0` is a simulation sample of size
proportional to the trial (`m_n ≈ n / ρ`), and `ρ = 0` a simulation sample of larger order.

**Limit law** (`tendstoInDistribution_simulated_leastSquaresFit`). With `ν` the simulated law
`nortaLaw R μ`, `ζ = ∫ u dν`, `β*` the population least squares coefficient and
`τ = ∫ u ⬝ β* dν = ζ ⬝ β*`,

  `√n (Ŝ_n - τ) ⇒ N(0, ζᵀ A⁻¹ B A⁻¹ ζ + ρ Var_ν(u ⬝ β*))`:

the variance is the sum of the fit part (the sandwich of `OutcomeModelFitNormality`, seen
through the simulated design mean `ζ`) and the simulation part (the Monte Carlo variance at the
limit surface, inflated by `ρ`). The proof writes
`√n (Ŝ_n - τ) = ζ ⬝ √n (β̂_n - β*) + √n (ū_n ⬝ β* - τ) + (ū_n - ζ) ⬝ √n (β̂_n - β*)`, with
`ū_n` the simulated mean of the design row: the first term is a function of the trial sample,
the second of the draws, so they are independent and their limits add
(`tendstoInDistribution_add_of_indepFun`); the third tends to zero in probability since
`ū_n → ζ` and `√n (β̂_n - β*)` is bounded in probability.

**The unanchored comparison** (`tendstoInDistribution_simulated_leastSquaresFit_unanchored`):
against an external aggregate `m̂_b` with `√n (m̂_b - θ_b) ⇒ N(0, w)` and independent of both
samples, `√n ((m̂_b - Ŝ_n) - (θ_b - τ)) ⇒ N(0, w + v)`, `v` the variance above.

## Main results

* `sampleMean_dotProduct`: the simulated mean of a linear surface.
* `tendstoInDistribution_simulated_rescaled`: the Monte Carlo error on the trial scale.
* `tendstoInMeasure_sum_mul_of_tendstoInDistribution`: the cross term vanishes.
* `tendstoInDistribution_simulated_leastSquaresFit`,
  `tendstoInDistribution_simulated_leastSquaresFit_unanchored`.

## References

* A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Filter Topology Matrix BiasAnalysis.Distributions
open scoped NNReal

/-- **The simulated mean of a linear surface** is the dot product of the simulated mean of the
design row with the coefficient. -/
theorem sampleMean_dotProduct {κ 𝒳 Ω : Type*} [Fintype κ] (u : 𝒳 → κ → ℝ) (β : κ → ℝ)
    (X : ℕ → Ω → 𝒳) (k : ℕ) (ω : Ω) :
    sampleMean (fun x => u x ⬝ᵥ β) X k ω = (fun j => sampleMean (fun x => u x j) X k ω) ⬝ᵥ β := by
  simp only [sampleMean, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ### The simulation part on the trial scale -/

section Rescaled

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Matrix ι ι ℝ} {μ : ι → Measure ℝ}
  {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
  {Z : ℕ → Ξ → EuclideanSpace ℝ ι} {m : ℕ → ℕ}

/-- **The Monte Carlo error on the trial scale.** For i.i.d. `Z_i ∼ N(0, R)`, a measurable surface
`g` square integrable under the simulated law `ν = nortaLaw R μ`, a number of draws `m_n → ∞`
with `n / m_n → ρ`, the simulated average over `m_n` draws scaled by `√n`,
`√n (m_n⁻¹ ∑_{i < m_n} g(X'_i) - ∫ g dν)`, converges in distribution to `N(0, ρ Var_ν g)`. -/
theorem tendstoInDistribution_simulated_rescaled (hZ : IsIIDSample Z P)
    (hZ0 : P.map (Z 0) = multivariateGaussian 0 R) {g : (ι → ℝ) → ℝ} (hg : Measurable g)
    (hg2 : MemLp g 2 (nortaLaw R μ)) (hm : Tendsto m atTop atTop) {ρ : ℝ}
    (hρ : Tendsto (fun n : ℕ => (n : ℝ) / m n) atTop (𝓝 ρ)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      (sampleMean g (fun i ω => nortaMap μ (Z i ω)) (m n) ω - ∫ x, g x ∂nortaLaw R μ)) atTop id
      (fun _ => P) (gaussianReal 0 (ρ.toNNReal *
        (∫ x, (g x - ∫ y, g y ∂nortaLaw R μ) ^ 2 ∂nortaLaw R μ).toNNReal)) := by
  set v := (∫ x, (g x - ∫ y, g y ∂nortaLaw R μ) ^ 2 ∂nortaLaw R μ).toNNReal
  set τ := ∫ x, g x ∂nortaLaw R μ
  set W : ℕ → Ξ → ℝ := fun k ω =>
    √(k : ℝ) * (sampleMean g (fun i ω => nortaMap μ (Z i ω)) k ω - τ) with hW_def
  have hW : TendstoInDistribution W atTop id (fun _ => P) (gaussianReal 0 v) :=
    tendstoInDistribution_simulated_sampleMean hZ hZ0 hg hg2 HasLaw.id
  have hWm : TendstoInDistribution (fun n => W (m n)) atTop id (fun _ => P)
      (gaussianReal 0 v) :=
    { forall_aemeasurable := fun n => hW.forall_aemeasurable (m n)
      aemeasurable_limit := hW.aemeasurable_limit
      tendsto := hW.tendsto.comp hm }
  have hρ0 : 0 ≤ ρ := ge_of_tendsto' hρ fun n => div_nonneg n.cast_nonneg (m n).cast_nonneg
  have hc : TendstoInMeasure P (fun (n : ℕ) (_ : Ξ) => √((n : ℝ) / m n)) atTop
      (fun _ => √ρ) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => (Real.continuous_sqrt.tendsto ρ).comp hρ)
  have h1 := hWm.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.2 * p.1) (by fun_prop) hc (fun _ => aemeasurable_const)
  have hlaw : HasLaw (fun x : ℝ => √ρ * id x) (gaussianReal 0 (ρ.toNNReal * v))
      (gaussianReal 0 v) := by
    refine ⟨by fun_prop, ?_⟩
    rw [show (fun x : ℝ => √ρ * id x) = (√ρ * ·) from rfl, gaussianReal_map_const_mul, mul_zero]
    congr 2
    ext
    simp [Real.sq_sqrt hρ0, Real.coe_toNNReal _ hρ0]
  have h2 := h1.of_hasLaw hlaw HasLaw.id
  obtain ⟨hX, -⟩ := isIIDSample_nortaMap (μ := μ) hZ hZ0
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h2 ?_ fun n =>
    ((((isSampleMeasurable_sampleMean hg _).aemeasurable hX) (m n)).sub_const τ).const_mul _
  refine (tendstoInMeasure_const (μ := P) (0 : ℝ)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hm.eventually_ge_atTop 1] with n hn
  refine ae_of_all _ fun ω => ?_
  have hm0 : (0 : ℝ) < m n := by exact_mod_cast hn
  simp only [Pi.sub_apply, hW_def]
  rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg n.cast_nonneg hm0.le), div_mul_cancel₀ _ hm0.ne']
  ring

end Rescaled

/-! ### The cross term -/

/-- **`o_p(1)` coefficients against a sequence converging in law.** If `V_n → Y` in distribution
in `ℝ^κ` and each `a_j n → 0` in probability, then `∑_j a_j n V_n j → 0` in probability. -/
theorem tendstoInMeasure_sum_mul_of_tendstoInDistribution {Ω κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype κ] {V : ℕ → Ω → EuclideanSpace ℝ κ}
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ κ} (hV : TendstoInDistribution V atTop Y (fun _ => P) P')
    {a : κ → ℕ → Ω → ℝ} (ha : ∀ j, TendstoInMeasure P (a j) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => ∑ j, a j n ω * V n ω j) atTop (fun _ => 0) := by
  have hB := hV.boundedInProbability
  have hj : ∀ j, TendstoInMeasure P (fun n ω => a j n ω * V n ω j) atTop (fun _ => 0) := by
    intro j
    have h := ((ha j).smul_boundedInProbability hB).comp_continuousAt
      (g := fun v : EuclideanSpace ℝ κ => v j)
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt
    simpa only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] using h
  have h := tendstoInMeasure_pi_comp (θ := fun _ => (0 : ℝ)) hj
    (ρ := fun x : κ → ℝ => ∑ j, x j) (continuous_finsetSum _ fun j _ =>
      continuous_apply j).continuousAt
  simpa only [Finset.sum_const_zero] using h

/-! ### The limit law at the fitted surface -/

section Fitted

variable {ι κ 𝒪 Ξ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [MeasurableSpace 𝒪] [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
  {O : ℕ → Ξ → 𝒪} {d : 𝒪 → κ → ℝ} {r : 𝒪 → ℝ} {R : Matrix ι ι ℝ} {μ : ι → Measure ℝ}
  {Z : ℕ → Ξ → EuclideanSpace ℝ ι} {m : ℕ → ℕ} {u : (ι → ℝ) → κ → ℝ}
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

omit [DecidableEq κ] in
/-- The decomposition of the simulated mean error into the fit part, the simulation part and the
cross term: `s (ū ⬝ b - ζ ⬝ β) = s (ζ ⬝ b - ζ ⬝ β) + s (ū ⬝ β - ζ ⬝ β) + ∑ⱼ (ūⱼ - ζⱼ) s (bⱼ - βⱼ)`.
-/
theorem sum_sub_mul_eq_sub_add (ub ζ b β : κ → ℝ) (s : ℝ) :
    ∑ j, (ub j - ζ j) * (s * (b j - β j)) =
      s * (ub ⬝ᵥ b - ζ ⬝ᵥ β) - (s * (ζ ⬝ᵥ b - ζ ⬝ᵥ β) + s * (ub ⬝ᵥ β - ζ ⬝ᵥ β)) := by
  have e : ∀ j, (ub j - ζ j) * (s * (b j - β j)) =
      s * (ub j * b j) - s * (ζ j * b j) - s * (ub j * β j) + s * (ζ j * β j) := fun j => by
    ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, dotProduct]
  ring

/-- **The limit law of the simulated standardized mean at the fitted surface.** Let `O` be an
i.i.d. trial sample satisfying the hypotheses of `tendstoInDistribution_leastSquaresFit`, with
population least squares coefficient `β*` and sandwich `V`, and let `Z_i` be i.i.d. `N(0, R)`
draws, the whole sequence of draws independent of the whole trial sample. Let `u` be a
measurable design row with coordinates square integrable under the simulated law
`ν = nortaLaw R μ`, `ζ = ∫ u dν`, `τ = ∫ u ⬝ β* dν`, and let the number of draws satisfy
`m_n → ∞` and `n / m_n → ρ`. Then
`√n (m_n⁻¹ ∑_{i < m_n} u(X'_i) ⬝ β̂_n - τ)` converges in distribution to every variable with law
`N(0, ζᵀ V ζ + ρ Var_ν(u ⬝ β*))`. -/
theorem tendstoInDistribution_simulated_leastSquaresFit (hO : IsIIDSample O P)
    (hd : ∀ j, Measurable fun o => d o j) (hr : Measurable r)
    (hd2 : ∀ j, MemLp (fun o => d o j) 2 (P.map (O 0)))
    (hG : (designGram (P.map (O 0)) d).PosDef)
    (hde : ∀ j, MemLp (fun o => d o j * (r o - d o ⬝ᵥ projectionCoef (P.map (O 0)) d r)) 2
      (P.map (O 0)))
    (hZ : IsIIDSample Z P) (hZ0 : P.map (Z 0) = multivariateGaussian 0 R)
    (hind : IndepFun (fun ω i => O i ω) (fun ω i => Z i ω) P)
    (hm : Tendsto m atTop atTop) {ρ : ℝ}
    (hρ : Tendsto (fun n : ℕ => (n : ℝ) / m n) atTop (𝓝 ρ))
    (hu : ∀ j, Measurable fun x => u x j) (hu2 : ∀ j, MemLp (fun x => u x j) 2 (nortaLaw R μ))
    {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0
      (((fun j => ∫ x, u x j ∂nortaLaw R μ) ⬝ᵥ leastSquaresSandwich (P.map (O 0)) d r *ᵥ
          fun j => ∫ x, u x j ∂nortaLaw R μ).toNNReal +
        ρ.toNNReal * (∫ x, (u x ⬝ᵥ projectionCoef (P.map (O 0)) d r -
          ∫ y, u y ⬝ᵥ projectionCoef (P.map (O 0)) d r ∂nortaLaw R μ) ^ 2
            ∂nortaLaw R μ).toNNReal)) P') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      (sampleMean (fun x => u x ⬝ᵥ leastSquaresFit d r O n ω) (fun i ω => nortaMap μ (Z i ω))
        (m n) ω - ∫ x, u x ⬝ᵥ projectionCoef (P.map (O 0)) d r ∂nortaLaw R μ)) atTop Y
      (fun _ => P) P' := by
  set ν := P.map (O 0) with hν
  set β := projectionCoef ν d r with hβ
  set νs := nortaLaw R μ with hνs
  set ζ : κ → ℝ := fun j => ∫ x, u x j ∂νs with hζ
  set τ := ∫ x, u x ⬝ᵥ β ∂νs with hτ_def
  have hu1 : ∀ j, Integrable (fun x => u x j) νs := fun j => (hu2 j).integrable one_le_two
  have hτ : τ = ζ ⬝ᵥ β := integral_dotProduct_eq hu1 β
  have hdot : ∀ β' : κ → ℝ, Measurable fun x => u x ⬝ᵥ β' := fun β' => by
    simp only [dotProduct]
    exact Finset.measurable_sum _ fun k _ => (hu k).mul_const _
  have hg2 : MemLp (fun x => u x ⬝ᵥ β) 2 νs := by
    simp only [dotProduct]
    exact memLp_finsetSum _ fun k _ => (hu2 k).mul_const _
  obtain ⟨hX, hX0⟩ := isIIDSample_nortaMap (μ := μ) hZ hZ0
  set A : ℕ → Ξ → ℝ := fun n ω =>
    √(n : ℝ) * (∫ x, u x ⬝ᵥ leastSquaresFit d r O n ω ∂νs - τ) with hA_def
  have hA : TendstoInDistribution A atTop id (fun _ => P)
      (gaussianReal 0 (ζ ⬝ᵥ leastSquaresSandwich ν d r *ᵥ ζ).toNNReal) :=
    tendstoInDistribution_standardizedMean_leastSquaresFit hO hd hr hd2 hG hde hu1 HasLaw.id
  set B : ℕ → Ξ → ℝ := fun n ω => √(n : ℝ) *
    (sampleMean (fun x => u x ⬝ᵥ β) (fun i ω => nortaMap μ (Z i ω)) (m n) ω - τ) with hB_def
  have hB : TendstoInDistribution B atTop id (fun _ => P)
      (gaussianReal 0 (ρ.toNNReal * (∫ x, (u x ⬝ᵥ β - τ) ^ 2 ∂νs).toNNReal)) :=
    tendstoInDistribution_simulated_rescaled hZ hZ0 (hdot β) hg2 hm hρ
  have hFA : ∀ n : ℕ, Measurable fun s : ℕ → 𝒪 => √(n : ℝ) *
      (∫ x, u x ⬝ᵥ leastSquaresCoef d r (fun i : Fin n => s i) ∂νs - τ) := by
    intro n
    simp_rw [integral_dotProduct_eq hu1]
    exact measurable_const.mul (((continuous_const.dotProduct continuous_id).measurable.comp
      ((measurable_leastSquaresCoef hd hr n).comp
        (Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)))).sub_const τ)
  have hFB : ∀ n : ℕ, Measurable fun z : ℕ → EuclideanSpace ℝ ι => √(n : ℝ) *
      (sampleMean (fun x => u x ⬝ᵥ β) (fun i z => nortaMap μ (z i)) (m n) z - τ) := by
    intro n
    simp only [sampleMean]
    exact measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      (hdot β).comp ((measurable_nortaMap μ).comp (measurable_pi_apply i)))).sub_const τ)
  have hindAB : ∀ n, IndepFun (A n) (B n) P := fun n => hind.comp (hFA n) (hFB n)
  have hAB := tendstoInDistribution_add_of_indepFun hA hB hindAB HasLaw.id HasLaw.id hY
  have hX0' : ∀ j, P[fun ω => u (nortaMap μ (Z 0 ω)) j] = ζ j := fun j => by
    change ∫ ω, u (nortaMap μ (Z 0 ω)) j ∂P = ∫ x, u x j ∂νs
    rw [hνs, ← hX0, integral_map (f := fun x => u x j) (hX.aemeasurable 0)
      (hu j).aestronglyMeasurable]
  have ha : ∀ j, TendstoInMeasure P (fun n ω =>
      sampleMean (fun x => u x j) (fun i ω => nortaMap μ (Z i ω)) (m n) ω - ζ j) atTop
      (fun _ => 0) := by
    intro j
    have hint : Integrable (fun ω => u (nortaMap μ (Z 0 ω)) j) P := by
      rw [hνs, ← hX0] at hu1
      exact (integrable_map_measure (hu j).aestronglyMeasurable (hX.aemeasurable 0)).1 (hu1 j)
    have h := sampleMean_isConsistent hX (hu j) hint
    rw [IsConsistent, hX0' j] at h
    have hmn : TendstoInMeasure P (fun n => sampleMean (fun x => u x j)
        (fun i ω => nortaMap μ (Z i ω)) (m n)) atTop (fun _ => ζ j) := fun ε hε =>
      (h ε hε).comp hm
    have h2 := hmn.comp_continuousAt
      (g := fun t : ℝ => t - ζ j) (continuous_sub_right _).continuousAt
    simpa only [sub_self] using h2
  have hT := tendstoInDistribution_leastSquaresFit hO hd hr hd2 hG hde
    (HasLaw.id (μ := multivariateGaussian 0 (leastSquaresSandwich ν d r)))
  have hC := tendstoInMeasure_sum_mul_of_tendstoInDistribution hT ha
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hAB
    (hC.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_) EventuallyEq.rfl)
    fun n => ?_
  · simp only [Pi.sub_apply, hA_def, hB_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [sampleMean_dotProduct, sampleMean_dotProduct, integral_dotProduct_eq hu1, hτ]
    exact sum_sub_mul_eq_sub_add _ _ _ _ _
  · have hub : AEMeasurable (fun ω => fun j =>
        sampleMean (fun x => u x j) (fun i ω => nortaMap μ (Z i ω)) (m n) ω) P :=
      AEMeasurable.of_eval fun j => (isSampleMeasurable_sampleMean (hu j) _).aemeasurable hX (m n)
    have h := (continuous_fst.dotProduct continuous_snd).measurable.comp_aemeasurable
      (hub.prodMk (aemeasurable_leastSquaresFit hO hd hr n))
    simp_rw [sampleMean_dotProduct]
    exact (h.sub_const _).const_mul _

/-- **The limit law of the unanchored simulated comparison at the fitted surface.** Under the
hypotheses of `tendstoInDistribution_simulated_leastSquaresFit` with limit variance `v`, let
`m̂_b` be an external aggregate whose scaled error `√n (m̂_b - θ_b)` converges in distribution to
`N(0, w)` and which is independent of the pair of samples for every `n`. Then
`√n ((m̂_b - Ŝ_n) - (θ_b - τ))` converges in distribution to every variable with law
`N(0, w + v)`. -/
theorem tendstoInDistribution_simulated_leastSquaresFit_unanchored (hO : IsIIDSample O P)
    (hd : ∀ j, Measurable fun o => d o j) (hr : Measurable r)
    (hd2 : ∀ j, MemLp (fun o => d o j) 2 (P.map (O 0)))
    (hG : (designGram (P.map (O 0)) d).PosDef)
    (hde : ∀ j, MemLp (fun o => d o j * (r o - d o ⬝ᵥ projectionCoef (P.map (O 0)) d r)) 2
      (P.map (O 0)))
    (hZ : IsIIDSample Z P) (hZ0 : P.map (Z 0) = multivariateGaussian 0 R)
    (hind : IndepFun (fun ω i => O i ω) (fun ω i => Z i ω) P)
    (hm : Tendsto m atTop atTop) {ρ : ℝ}
    (hρ : Tendsto (fun n : ℕ => (n : ℝ) / m n) atTop (𝓝 ρ))
    (hu : ∀ j, Measurable fun x => u x j) (hu2 : ∀ j, MemLp (fun x => u x j) 2 (nortaLaw R μ))
    {v : ℝ≥0} (hv : ((fun j => ∫ x, u x j ∂nortaLaw R μ) ⬝ᵥ
        leastSquaresSandwich (P.map (O 0)) d r *ᵥ fun j => ∫ x, u x j ∂nortaLaw R μ).toNNReal +
      ρ.toNNReal * (∫ x, (u x ⬝ᵥ projectionCoef (P.map (O 0)) d r -
        ∫ y, u y ⬝ᵥ projectionCoef (P.map (O 0)) d r ∂nortaLaw R μ) ^ 2
          ∂nortaLaw R μ).toNNReal = v)
    {mb : ℕ → Ξ → ℝ} {θb : ℝ} {w : ℝ≥0} {Ω₂ : Type*} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₂] {Y₂ : Ω₂ → ℝ}
    (hW : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * (mb n ω - θb)) atTop Y₂
      (fun _ => P) P₂) (hY₂ : HasLaw Y₂ (gaussianReal 0 w) P₂)
    (hindb : ∀ n, IndepFun (mb n) (fun ω => ((fun i => O i ω), (fun i => Z i ω))) P)
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (w + v)) P') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      ((mb n ω - sampleMean (fun x => u x ⬝ᵥ leastSquaresFit d r O n ω)
        (fun i ω => nortaMap μ (Z i ω)) (m n) ω) -
        (θb - ∫ x, u x ⬝ᵥ projectionCoef (P.map (O 0)) d r ∂nortaLaw R μ))) atTop Y
      (fun _ => P) P' := by
  subst hv
  set τ := ∫ x, u x ⬝ᵥ projectionCoef (P.map (O 0)) d r ∂nortaLaw R μ
  have hT := tendstoInDistribution_simulated_leastSquaresFit hO hd hr hd2 hG hde hZ hZ0 hind hm
    hρ hu hu2 HasLaw.id
  have hTn := hT.continuous_comp continuous_neg
  have hlaw : ∀ v' : ℝ≥0, HasLaw (fun x : ℝ => -id x) (gaussianReal 0 v') (gaussianReal 0 v') :=
    fun v' => ⟨by fun_prop, by rw [show (fun x : ℝ => -id x) = Neg.neg from rfl,
      gaussianReal_map_neg, neg_zero]⟩
  have hψ : ∀ n : ℕ, Measurable fun p : (ℕ → 𝒪) × (ℕ → EuclideanSpace ℝ ι) =>
      -(√(n : ℝ) * (sampleMean (fun x => u x ⬝ᵥ leastSquaresCoef d r (fun i : Fin n => p.1 i))
        (fun i z => nortaMap μ (z i)) (m n) p.2 - τ)) := by
    intro n
    simp_rw [sampleMean_dotProduct]
    have hub : Measurable fun z : ℕ → EuclideanSpace ℝ ι => fun j =>
        sampleMean (fun x => u x j) (fun i z => nortaMap μ (z i)) (m n) z := by
      refine Measurable.of_eval fun j => ?_
      simp only [sampleMean]
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        (hu j).comp ((measurable_nortaMap μ).comp (measurable_pi_apply i)))
    have hb : Measurable fun s : ℕ → 𝒪 => leastSquaresCoef d r (fun i : Fin n => s i) :=
      (measurable_leastSquaresCoef hd hr n).comp
        (Measurable.of_eval fun i => measurable_pi_apply (i : ℕ))
    exact (measurable_const.mul (((continuous_fst.dotProduct continuous_snd).measurable.comp
      ((hub.comp measurable_snd).prodMk (hb.comp measurable_fst))).sub_const τ)).neg
  have hindn : ∀ n : ℕ, IndepFun (fun ω => √(n : ℝ) * (mb n ω - θb))
      (fun ω => -(√(n : ℝ) * (sampleMean (fun x => u x ⬝ᵥ leastSquaresFit d r O n ω)
        (fun i ω => nortaMap μ (Z i ω)) (m n) ω - τ))) P := fun n =>
    (hindb n).comp (measurable_const.mul (measurable_id.sub_const θb)) (hψ n)
  have h := tendstoInDistribution_add_of_indepFun hW hTn hindn hY₂ (hlaw _) hY
  convert h using 3 with n ω
  simp only [Function.comp_apply]
  ring

end Fitted

end PopulationAdjustment

end CausalInference
