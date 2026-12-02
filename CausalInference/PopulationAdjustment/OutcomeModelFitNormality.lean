/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.OutcomeModelFitLeastSquares
public import CausalInference.Estimation.VectorDeltaMethod
public import CausalInference.Estimation.VectorZEstimator
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import CausalInference.PopulationAdjustment.StandardizationConsistencyLeastSquares

/-!
# Asymptotic normality of the least squares fit

For an i.i.d. sample with design `d` and response `r` whose design second moment
`A = E[d dᵀ]` is positive definite, let `β* = A⁻¹ E[d r]` be the population least squares
coefficient (`projectionCoef`) and `e = r - d ⬝ β*` the population residual. No linear model is
assumed: `β*` solves the population normal equations `A β* = E[d r]`
(`designGram_mulVec_projectionCoef`), so `E[d e] = 0` (`integral_mul_residual_eq_zero`). If the
design and `d e` have finite second moments, then

  `√n (β̂_n - β*) ⇒ N(0, A⁻¹ B A⁻¹)`,  `B = E[e² d dᵀ]`

(`tendstoInDistribution_leastSquaresFit`), the sandwich covariance of least squares under
misspecification.

The fit `β̂_n = Ĝ_n⁻¹ ĉ_n` is defined on every sample, with the total matrix inverse. The proof
treats the singular sample design explicitly. On the event `det Ĝ_n ≠ 0`,
`β̂_n - β* = Ĝ_n⁻¹ (n⁻¹ ∑ d(O_i) e(O_i))` (`leastSquaresCoef_sub_eq`); off it the fit is `0`
(`leastSquaresCoef_eq_zero_of_det_eq_zero`). The event has probability tending to one
(`withProbTendingToOne_det_fitGram_ne_zero`), so the two sides differ by a sequence tending to
zero in probability. The right side converges in law by the multivariate central limit theorem
for `d e` and Slutsky's theorem for the random matrix `Ĝ_n⁻¹ → A⁻¹`.

## Main definitions

* `designGram ν d`: the design second moment `E[d dᵀ]` under `ν`.
* `projectionCoef ν d r`: the population least squares coefficient `E[d dᵀ]⁻¹ E[d r]`.
* `residualMeat ν d r β`: the matrix `E[(r - d ⬝ β)² d dᵀ]`.
* `leastSquaresSandwich ν d r`: the sandwich `A⁻¹ B A⁻¹`.

## Main results

* `measurable_leastSquaresCoef`: the fit is a measurable function of the data.
* `designGram_mulVec_projectionCoef`, `integral_mul_residual_eq_zero`: the population normal
  equations.
* `leastSquaresCoef_sub_eq`, `leastSquaresCoef_eq_zero_of_det_eq_zero`.
* `posSemidef_designGram`, `posSemidef_leastSquaresSandwich`: the sandwich is a covariance.
* `tendstoInDistribution_leastSquaresFit`: **asymptotic normality** with the sandwich covariance.
* `tendstoInDistribution_comp_leastSquaresFit`: the delta method for a functional `h`
  differentiable at `β*` with derivative `D`, limit `N(0, D A⁻¹ B A⁻¹ Dᵀ)`.
* `tendstoInDistribution_standardizedMean_leastSquaresFit`: the standardized mean
  `∫ u(x) ⬝ β̂_n dF(x)` over a fixed covariate law `F`, limit `N(0, ζᵀ A⁻¹ B A⁻¹ ζ)` with
  `ζ = ∫ u dF`.

## References

* H. White (1980), *A heteroskedasticity-consistent covariance matrix estimator and a direct test
  for heteroskedasticity*, Econometrica 48.
* A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal NNReal

open BiasAnalysis.MeasurementError (covMatrix)

/-! ### Population objects -/

section Population

variable {κ 𝒪 : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace 𝒪]

/-- The **design second moment** `E[d dᵀ]` of a design `d` under the law `ν`. -/
noncomputable def designGram (ν : Measure 𝒪) (d : 𝒪 → κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun j k => ∫ o, d o j * d o k ∂ν

/-- The **population least squares coefficient** `E[d dᵀ]⁻¹ E[d r]`. -/
noncomputable def projectionCoef (ν : Measure 𝒪) (d : 𝒪 → κ → ℝ) (r : 𝒪 → ℝ) : κ → ℝ :=
  (designGram ν d)⁻¹ *ᵥ fun j => ∫ o, d o j * r o ∂ν

/-- The **meat** `E[(r - d ⬝ β)² d dᵀ]` of least squares at the coefficient `β`. -/
noncomputable def residualMeat (ν : Measure 𝒪) (d : 𝒪 → κ → ℝ) (r : 𝒪 → ℝ) (β : κ → ℝ) :
    Matrix κ κ ℝ :=
  Matrix.of fun j k => ∫ o, (r o - d o ⬝ᵥ β) ^ 2 * (d o j * d o k) ∂ν

/-- The **sandwich covariance of least squares** `A⁻¹ B A⁻¹`, with `A = E[d dᵀ]` and
`B = E[e² d dᵀ]` at the population least squares coefficient. -/
noncomputable def leastSquaresSandwich (ν : Measure 𝒪) (d : 𝒪 → κ → ℝ) (r : 𝒪 → ℝ) :
    Matrix κ κ ℝ :=
  (designGram ν d)⁻¹ * residualMeat ν d r (projectionCoef ν d r) * (designGram ν d)⁻¹

end Population


/-! ### Measurability of the fit -/

section Measurability

variable {κ 𝒪 : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace 𝒪]

/-- Inverting a matrix (with the total inverse) and applying it to a vector is a measurable
function of the entries: `M⁻¹ v = (det M)⁻¹ (adj M) v`. -/
theorem measurable_matrixInv_mulVec :
    Measurable fun p : (κ → κ → ℝ) × (κ → ℝ) => (Matrix.of p.1)⁻¹ *ᵥ p.2 := by
  have hM : Continuous fun p : (κ → κ → ℝ) × (κ → ℝ) => Matrix.of p.1 := continuous_fst
  have h1 : Continuous fun p : (κ → κ → ℝ) × (κ → ℝ) => (Matrix.of p.1).adjugate *ᵥ p.2 :=
    hM.matrix_adjugate.matrix_mulVec continuous_snd
  have h2 : Continuous fun p : (κ → κ → ℝ) × (κ → ℝ) => (Matrix.of p.1).det := hM.matrix_det
  have e : (fun p : (κ → κ → ℝ) × (κ → ℝ) => (Matrix.of p.1)⁻¹ *ᵥ p.2) =
      fun p => (Matrix.of p.1).det⁻¹ • ((Matrix.of p.1).adjugate *ᵥ p.2) := by
    funext p
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec]
  rw [e]
  exact h2.measurable.inv.smul h1.measurable

/-- An entry of the inverse matrix is a measurable function of the entries. -/
theorem measurable_matrixInv_apply (j k : κ) :
    Measurable fun M : κ → κ → ℝ => (Matrix.of M)⁻¹ j k := by
  have hM : Continuous fun M : κ → κ → ℝ => Matrix.of M := continuous_id
  have h1 : Continuous fun M : κ → κ → ℝ => (Matrix.of M).adjugate j k :=
    (continuous_apply k).comp ((continuous_apply j).comp hM.matrix_adjugate)
  have e : (fun M : κ → κ → ℝ => (Matrix.of M)⁻¹ j k) =
      fun M => (Matrix.of M).det⁻¹ * (Matrix.of M).adjugate j k := by
    funext M
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [e]
  exact hM.matrix_det.measurable.inv.mul h1.measurable

omit [Fintype κ] [DecidableEq κ] in
/-- The entries of the sample design moment are measurable functions of the data. -/
theorem measurable_fitGram {d : 𝒪 → κ → ℝ} (hd : ∀ j, Measurable fun o => d o j) (n : ℕ) :
    Measurable fun x : Fin n → 𝒪 => (fun j k => fitGram d x j k : κ → κ → ℝ) := by
  refine Measurable.of_eval fun j => Measurable.of_eval fun k => ?_
  simp only [fitGram, Matrix.of_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    ((hd j).comp (measurable_pi_apply i)).mul ((hd k).comp (measurable_pi_apply i)))

/-- **The least squares coefficient is a measurable function of the data** when the design
coordinates and the response are measurable. -/
theorem measurable_leastSquaresCoef {d : 𝒪 → κ → ℝ} {r : 𝒪 → ℝ}
    (hd : ∀ j, Measurable fun o => d o j) (hr : Measurable r) (n : ℕ) :
    Measurable fun x : Fin n → 𝒪 => leastSquaresCoef d r x := by
  have hG := measurable_fitGram hd n
  have hc : Measurable fun x : Fin n → 𝒪 => fitCross d r x := by
    refine Measurable.of_eval fun j => ?_
    simp only [fitCross]
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      ((hd j).comp (measurable_pi_apply i)).mul (hr.comp (measurable_pi_apply i)))
  have e : (fun x : Fin n → 𝒪 => leastSquaresCoef d r x) =
      (fun p : (κ → κ → ℝ) × (κ → ℝ) => (Matrix.of p.1)⁻¹ *ᵥ p.2) ∘
        fun x => ((fun j k => fitGram d x j k : κ → κ → ℝ), fitCross d r x) := rfl
  rw [e]
  exact measurable_matrixInv_mulVec.comp (hG.prodMk hc)

end Measurability

/-! ### The population normal equations -/

section Normal

variable {κ 𝒪 : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace 𝒪] {ν : Measure 𝒪}
  {d : 𝒪 → κ → ℝ} {r : 𝒪 → ℝ}

omit [DecidableEq κ] in
/-- `E[d_j (d ⬝ β)] = (E[d dᵀ] β)_j`, for design coordinates with integrable products. -/
theorem integral_mul_dotProduct (hdd : ∀ j k, Integrable (fun o => d o j * d o k) ν)
    (β : κ → ℝ) (j : κ) : ∫ o, d o j * (d o ⬝ᵥ β) ∂ν = (designGram ν d *ᵥ β) j := by
  simp only [dotProduct, Finset.mul_sum, mulVec, designGram, Matrix.of_apply]
  rw [integral_finsetSum _ fun k _ => ((hdd j k).mul_const (β k)).congr
    (ae_of_all _ fun o => by simp only; ring)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun o => by simp only; ring)

omit [DecidableEq κ] in
/-- `d r` is integrable when the design has finite second moments and `d (r - d ⬝ β)` is
square integrable for some `β`. -/
theorem integrable_mul_response [IsFiniteMeasure ν] (hd2 : ∀ j, MemLp (fun o => d o j) 2 ν)
    {β : κ → ℝ} (hde : ∀ j, MemLp (fun o => d o j * (r o - d o ⬝ᵥ β)) 2 ν) (j : κ) :
    Integrable (fun o => d o j * r o) ν := by
  have h1 : Integrable (fun o => d o j * (r o - d o ⬝ᵥ β)) ν := (hde j).integrable one_le_two
  have h2 : Integrable (fun o => d o j * (d o ⬝ᵥ β)) ν := by
    simp only [dotProduct, Finset.mul_sum]
    exact integrable_finsetSum _ fun k _ => (((hd2 j).integrable_mul (hd2 k)).mul_const
      (β k)).congr (ae_of_all _ fun o => by simp only [Pi.mul_apply]; ring)
  exact (h1.add h2).congr (ae_of_all _ fun o => by simp only [Pi.add_apply]; ring)

/-- **The population normal equations**: `E[d dᵀ] β* = E[d r]` for an invertible design second
moment. -/
theorem designGram_mulVec_projectionCoef (hG : (designGram ν d).det ≠ 0) :
    designGram ν d *ᵥ projectionCoef ν d r = fun j => ∫ o, d o j * r o ∂ν := by
  rw [projectionCoef, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hG), one_mulVec]

/-- **The population residual is orthogonal to the design**: `E[d (r - d ⬝ β*)] = 0` at the
population least squares coefficient, with no model for the regression of `r` on `d`. -/
theorem integral_mul_residual_eq_zero [IsFiniteMeasure ν] (hG : (designGram ν d).det ≠ 0)
    (hd2 : ∀ j, MemLp (fun o => d o j) 2 ν)
    (hde : ∀ j, MemLp (fun o => d o j * (r o - d o ⬝ᵥ projectionCoef ν d r)) 2 ν) (j : κ) :
    ∫ o, d o j * (r o - d o ⬝ᵥ projectionCoef ν d r) ∂ν = 0 := by
  have hdd : ∀ j k, Integrable (fun o => d o j * d o k) ν := fun j k =>
    (hd2 j).integrable_mul (hd2 k)
  have h2 : Integrable (fun o => d o j * (d o ⬝ᵥ projectionCoef ν d r)) ν := by
    simp only [dotProduct, Finset.mul_sum]
    exact integrable_finsetSum _ fun k _ => ((hdd j k).mul_const _).congr
      (ae_of_all _ fun o => by simp only; ring)
  simp_rw [mul_sub]
  rw [integral_sub (integrable_mul_response hd2 hde j) h2, integral_mul_dotProduct hdd,
    designGram_mulVec_projectionCoef hG, sub_self]

end Normal

/-! ### The fit on the regular and on the singular sample design -/

section Identity

variable {κ 𝒪 : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- The sample design moment of the residual `r - d ⬝ β` is `ĉ - Ĝ β`. -/
theorem fitCross_residual {n : ℕ} (d : 𝒪 → κ → ℝ) (r : 𝒪 → ℝ) (x : Fin n → 𝒪) (β : κ → ℝ) :
    fitCross d (fun o => r o - d o ⬝ᵥ β) x = fitCross d r x - fitGram d x *ᵥ β := by
  funext j
  simp only [fitCross, fitGram, Pi.sub_apply, mulVec, dotProduct, Matrix.of_apply]
  have h : ∑ k, (n : ℝ)⁻¹ * (∑ i, d (x i) j * d (x i) k) * β k =
      (n : ℝ)⁻¹ * ∑ i, d (x i) j * ∑ k, d (x i) k * β k := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h, ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [mul_sub]

/-- **The fit on a regular sample design**: when `det Ĝ ≠ 0`,
`β̂ - β = Ĝ⁻¹ (n⁻¹ ∑ d(xᵢ) (r(xᵢ) - d(xᵢ) ⬝ β))` for every `β`. -/
theorem leastSquaresCoef_sub_eq {n : ℕ} {d : 𝒪 → κ → ℝ} (r : 𝒪 → ℝ) {x : Fin n → 𝒪}
    (h : (fitGram d x).det ≠ 0) (β : κ → ℝ) :
    leastSquaresCoef d r x - β = (fitGram d x)⁻¹ *ᵥ fitCross d (fun o => r o - d o ⬝ᵥ β) x := by
  rw [fitCross_residual, mulVec_sub, mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h), one_mulVec]
  rfl

/-- **The fit on a singular sample design** is `0`: the total matrix inverse of a singular
matrix is `0`. -/
theorem leastSquaresCoef_eq_zero_of_det_eq_zero {n : ℕ} {d : 𝒪 → κ → ℝ} (r : 𝒪 → ℝ)
    {x : Fin n → 𝒪} (h : (fitGram d x).det = 0) : leastSquaresCoef d r x = 0 := by
  rw [leastSquaresCoef, nonsing_inv_apply_not_isUnit _ (by rw [h]; exact not_isUnit_zero),
    zero_mulVec]

end Identity

/-! ### The sandwich is a covariance matrix -/

section Sandwich

variable {κ 𝒪 : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace 𝒪] {ν : Measure 𝒪}
  {d : 𝒪 → κ → ℝ} {r : 𝒪 → ℝ}

omit [DecidableEq κ] in
/-- The meat is the design second moment of the weighted design `d (r - d ⬝ β)`. -/
theorem residualMeat_eq_designGram (β : κ → ℝ) :
    residualMeat ν d r β = designGram ν (fun o j => d o j * (r o - d o ⬝ᵥ β)) := by
  ext j k
  simp only [residualMeat, designGram, Matrix.of_apply]
  exact integral_congr_ae (ae_of_all _ fun o => by ring)

omit [Fintype κ] [DecidableEq κ] in
/-- **A design second moment is positive semidefinite**, for design coordinates with integrable
products: `vᵀ E[d dᵀ] v = E[(d ⬝ v)²] ≥ 0`. -/
theorem posSemidef_designGram [Finite κ] (hdd : ∀ j k, Integrable (fun o => d o j * d o k) ν) :
    (designGram ν d).PosSemidef := by
  have := Fintype.ofFinite κ
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · refine IsHermitian.ext fun j k => ?_
    simp only [designGram, star_trivial, Matrix.of_apply]
    exact integral_congr_ae (Eventually.of_forall fun o => mul_comm _ _)
  · rw [designGram, dotProduct_gram_mulVec hdd]
    exact integral_nonneg fun o => sq_nonneg _

omit [Fintype κ] [DecidableEq κ] in
/-- The design second moment is symmetric. -/
theorem transpose_designGram : (designGram ν d)ᵀ = designGram ν d := by
  ext j k
  simp only [designGram, transpose_apply, Matrix.of_apply]
  exact integral_congr_ae (Eventually.of_forall fun o => mul_comm _ _)

/-- **The sandwich covariance is positive semidefinite** when the weighted design
`d (r - d ⬝ β*)` has finite second moments. -/
theorem posSemidef_leastSquaresSandwich
    (hde : ∀ j, MemLp (fun o => d o j * (r o - d o ⬝ᵥ projectionCoef ν d r)) 2 ν) :
    (leastSquaresSandwich ν d r).PosSemidef := by
  have hB : (residualMeat ν d r (projectionCoef ν d r)).PosSemidef := by
    rw [residualMeat_eq_designGram]
    exact posSemidef_designGram fun j k => (hde j).integrable_mul (hde k)
  have h := hB.mul_mul_conjTranspose_same (designGram ν d)⁻¹
  rwa [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, transpose_designGram] at h

end Sandwich

/-! ### Asymptotic normality -/

section Normality

variable {κ 𝒪 Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace 𝒪] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → 𝒪} {d : 𝒪 → κ → ℝ} {r : 𝒪 → ℝ}

omit [IsProbabilityMeasure P] in
/-- The least squares fit of an i.i.d. sample is almost everywhere measurable. -/
theorem aemeasurable_leastSquaresFit (hO : IsIIDSample O P) (hd : ∀ j, Measurable fun o => d o j)
    (hr : Measurable r) (n : ℕ) : AEMeasurable (leastSquaresFit d r O n) P :=
  (measurable_leastSquaresCoef hd hr n).comp_aemeasurable
    (AEMeasurable.of_eval fun i => hO.aemeasurable i)

/-- **Asymptotic normality of the least squares fit.** Let `O` be an i.i.d. sample with law `ν`
of one record, `d` a measurable design with finite second moments and a positive definite
second moment `A = E[d dᵀ]`, `r` a measurable response, `β*` the population least squares
coefficient (`projectionCoef`), and let `d (r - d ⬝ β*)` have finite second moments. Then
`√n (β̂_n - β*)` converges in distribution to every random vector with law
`N(0, A⁻¹ B A⁻¹)`, `B = E[(r - d ⬝ β*)² d dᵀ]` (`leastSquaresSandwich`). No linear model is
assumed. The fit is defined on every sample; the singular sample design has probability tending
to zero and is handled by `leastSquaresCoef_sub_eq` and
`withProbTendingToOne_det_fitGram_ne_zero`. -/
theorem tendstoInDistribution_leastSquaresFit (hO : IsIIDSample O P)
    (hd : ∀ j, Measurable fun o => d o j) (hr : Measurable r)
    (hd2 : ∀ j, MemLp (fun o => d o j) 2 (P.map (O 0)))
    (hG : (designGram (P.map (O 0)) d).PosDef)
    (hde : ∀ j, MemLp (fun o => d o j * (r o - d o ⬝ᵥ projectionCoef (P.map (O 0)) d r)) 2
      (P.map (O 0)))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ κ}
    (hY : HasLaw Y (multivariateGaussian 0 (leastSquaresSandwich (P.map (O 0)) d r)) P') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (WithLp.toLp 2 (leastSquaresFit d r O n ω) -
      WithLp.toLp 2 (projectionCoef (P.map (O 0)) d r) : EuclideanSpace ℝ κ))
      atTop Y (fun _ => P) P' := by
  set ν := P.map (O 0) with hν
  set β := projectionCoef ν d r with hβ
  set G := designGram ν d with hGdef
  have hdet : G.det ≠ 0 := hG.det_pos.ne'
  have hdot : Measurable fun o => d o ⬝ᵥ β := by
    simp only [dotProduct]
    exact Finset.measurable_sum _ fun k _ => (hd k).mul_const _
  set f : 𝒪 → EuclideanSpace ℝ κ :=
    fun o => WithLp.toLp 2 (fun j => d o j * (r o - d o ⬝ᵥ β)) with hf_def
  have hfm : Measurable f :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun j => (hd j).mul
      (hr.sub hdot))
  have h0 := hO.aemeasurable 0
  have hf2 : MemLp (fun ω => f (O 0 ω)) 2 P :=
    memLp_piLp_iff.2 fun j => (hde j).comp_of_map h0
  have hmean : P[fun ω => f (O 0 ω)] = 0 := by
    ext j
    rw [eval_integral_piLp (fun i => ((memLp_piLp_iff.1 hf2) i).integrable one_le_two)]
    change ∫ ω, (fun o => d o j * (r o - d o ⬝ᵥ β)) (O 0 ω) ∂P = 0
    rw [← integral_map (f := fun o => d o j * (r o - d o ⬝ᵥ β)) h0
      ((hd j).mul (hr.sub hdot)).aestronglyMeasurable]
    exact integral_mul_residual_eq_zero hdet hd2 hde j
  set S := covMatrix P (fun i ω => f (O 0 ω) i) with hS_def
  have hclt := hO.tendstoInDistribution_multivariateGaussian hfm hf2
    (HasLaw.id (μ := multivariateGaussian 0 S))
  simp only [hmean, sub_zero] at hclt
  have hinv : ContinuousAt (fun M : κ → κ → ℝ => (Matrix.of M)⁻¹) G :=
    continuousAt_matrix_inv G (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)
  have hC : ∀ k i, TendstoInMeasure P
      (fun (n : ℕ) ω => (fitGram d (fun i : Fin n => O i ω))⁻¹ k i) atTop
      (fun _ => G⁻¹ k i) := fun k i =>
    (tendstoInMeasure_fitGram hO hd hd2).comp_continuousAt
      (g := fun M : κ → κ → ℝ => (Matrix.of M)⁻¹ k i)
      (ContinuousAt.comp (g := fun M : Matrix κ κ ℝ => M k i)
        ((continuous_apply i).comp (continuous_apply k)).continuousAt hinv)
  have hCm : ∀ (n : ℕ) k i, AEMeasurable
      (fun ω => (fitGram d (fun i : Fin n => O i ω))⁻¹ k i) P := fun n k i =>
    ((measurable_matrixInv_apply k i).comp (measurable_fitGram hd n)).comp_aemeasurable
      (AEMeasurable.of_eval fun i => hO.aemeasurable i)
  have h1 := hclt.matrixCLM_tendstoInMeasure hC hCm
  have hS : S.PosSemidef :=
    posSemidef_covMatrix fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hf2
  have hSmeat : S = residualMeat ν d r β := by
    rw [hS_def, covMatrix_eq_meatMatrix (ψ := fun o (_ : EuclideanSpace ℝ κ) => f o) (θ := 0)
      hO hfm hf2 hmean]
    ext i j
    simp only [meatMatrix, residualMeat, Matrix.of_apply, hf_def]
    exact integral_congr_ae (ae_of_all _ fun o => by ring)
  have hGt : G⁻¹ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, transpose_designGram]
  have hlaw : HasLaw (fun x => matrixCLM G⁻¹ (id x))
      (multivariateGaussian 0 (leastSquaresSandwich ν d r)) (multivariateGaussian 0 S) := by
    have h := HasLaw.matrixCLM_multivariateGaussian (m := 0) hS HasLaw.id G⁻¹
    rw [map_zero, hGt] at h
    rwa [leastSquaresSandwich, ← hβ, ← hGdef, ← hSmeat]
  have hkey : ∀ (n : ℕ) ω, WithLp.ofLp ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, f (O i ω)) =
      fitCross d (fun o => r o - d o ⬝ᵥ β) (fun i : Fin n => O i ω) := fun n ω => by
    funext j
    simp [hf_def, fitCross, Finset.sum_range]
  have hdiff : TendstoInMeasure P (fun (n : ℕ) ω =>
      √(n : ℝ) • (WithLp.toLp 2 (leastSquaresFit d r O n ω) - WithLp.toLp 2 β :
        EuclideanSpace ℝ κ) -
      matrixCLM (fitGram d (fun i : Fin n => O i ω))⁻¹
        (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, f (O i ω)))) atTop (fun _ => 0) := by
    refine (tendstoInMeasure_const (μ := P) (0 : EuclideanSpace ℝ κ)).congr_withProbTendingToOne
      (withProbTendingToOne_det_fitGram_ne_zero hO hd hd2 hG) fun n ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω
    rw [eq_comm, sub_eq_zero, matrixCLM_apply, WithLp.ofLp_smul, hkey, mulVec_smul,
      ← leastSquaresCoef_sub_eq r hω β]
    rfl
  have hYm : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) •
      (WithLp.toLp 2 (leastSquaresFit d r O n ω) - WithLp.toLp 2 β : EuclideanSpace ℝ κ)) P :=
    fun n => (((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (aemeasurable_leastSquaresFit hO hd hr n)).sub_const _).fun_const_smul _
  exact (tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 hdiff hYm).of_hasLaw hlaw hY

end Normality

/-! ### The delta method -/

section Delta

variable {κ 𝒪 Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace 𝒪] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → 𝒪} {d : 𝒪 → κ → ℝ} {r : 𝒪 → ℝ}
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **The delta method for the least squares fit.** Under the hypotheses of
`tendstoInDistribution_leastSquaresFit`, for a measurable `h : ℝ^κ → ℝ^λ` differentiable at
`β*` with Jacobian matrix `D`, `√n (h(β̂_n) - h(β*))` converges in distribution to every random
vector with law `N(0, D A⁻¹ B A⁻¹ Dᵀ)`. -/
theorem tendstoInDistribution_comp_leastSquaresFit (hO : IsIIDSample O P)
    (hd : ∀ j, Measurable fun o => d o j) (hr : Measurable r)
    (hd2 : ∀ j, MemLp (fun o => d o j) 2 (P.map (O 0)))
    (hG : (designGram (P.map (O 0)) d).PosDef)
    (hde : ∀ j, MemLp (fun o => d o j * (r o - d o ⬝ᵥ projectionCoef (P.map (O 0)) d r)) 2
      (P.map (O 0)))
    {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {h : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι'}
    (hm : Measurable h) {D : Matrix ι' κ ℝ}
    (hh : HasFDerivAt h (matrixCLM D) (WithLp.toLp 2 (projectionCoef (P.map (O 0)) d r)))
    {Y : Ω' → EuclideanSpace ℝ ι'}
    (hY : HasLaw Y (multivariateGaussian 0 (D * leastSquaresSandwich (P.map (O 0)) d r * Dᵀ))
      P') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      (h (WithLp.toLp 2 (leastSquaresFit d r O n ω)) -
        h (WithLp.toLp 2 (projectionCoef (P.map (O 0)) d r)))) atTop Y (fun _ => P) P' := by
  have hT := tendstoInDistribution_leastSquaresFit hO hd hr hd2 hG hde
    (HasLaw.id (μ := multivariateGaussian 0 (leastSquaresSandwich (P.map (O 0)) d r)))
  refine hT.delta_method_multivariateGaussian (posSemidef_leastSquaresSandwich hde) HasLaw.id hh
    (fun n => ?_) hY
  exact ((hm.comp_aemeasurable ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
    (aemeasurable_leastSquaresFit hO hd hr n))).sub_const _).fun_const_smul _

/-- **The limit law of the standardized mean at the fitted surface.** Under the hypotheses of
`tendstoInDistribution_leastSquaresFit`, let `u : 𝒳 → ℝ^κ` be a design row with coordinates
integrable under a fixed target covariate law `F`, and `ζ = ∫ u dF`. The standardized mean of
the fitted surface, `∫ u(x) ⬝ β̂_n dF(x) = ζ ⬝ β̂_n` (`integral_dotProduct_eq`), satisfies
`√n (∫ u ⬝ β̂_n dF - ∫ u ⬝ β* dF) ⇒ N(0, ζᵀ A⁻¹ B A⁻¹ ζ)`. -/
theorem tendstoInDistribution_standardizedMean_leastSquaresFit (hO : IsIIDSample O P)
    (hd : ∀ j, Measurable fun o => d o j) (hr : Measurable r)
    (hd2 : ∀ j, MemLp (fun o => d o j) 2 (P.map (O 0)))
    (hG : (designGram (P.map (O 0)) d).PosDef)
    (hde : ∀ j, MemLp (fun o => d o j * (r o - d o ⬝ᵥ projectionCoef (P.map (O 0)) d r)) 2
      (P.map (O 0)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {F : Measure 𝒳} {u : 𝒳 → κ → ℝ}
    (hu : ∀ j, Integrable (fun x => u x j) F) {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 ((fun j => ∫ x, u x j ∂F) ⬝ᵥ
      leastSquaresSandwich (P.map (O 0)) d r *ᵥ fun j => ∫ x, u x j ∂F).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      (∫ x, u x ⬝ᵥ leastSquaresFit d r O n ω ∂F -
        ∫ x, u x ⬝ᵥ projectionCoef (P.map (O 0)) d r ∂F)) atTop Y (fun _ => P) P' := by
  set ζ : κ → ℝ := fun j => ∫ x, u x j ∂F
  set V := leastSquaresSandwich (P.map (O 0)) d r
  have hT := tendstoInDistribution_leastSquaresFit hO hd hr hd2 hG hde
    (HasLaw.id (μ := multivariateGaussian 0 V))
  have h1 := hT.continuous_comp (g := fun x : EuclideanSpace ℝ κ => inner ℝ x (WithLp.toLp 2 ζ))
    (continuous_id.inner continuous_const)
  have hlaw := hasLaw_inner_multivariateGaussian (posSemidef_leastSquaresSandwich hde)
    (HasLaw.id (μ := multivariateGaussian 0 V)) (WithLp.toLp 2 ζ)
  convert h1.of_hasLaw hlaw hY using 2 with n
  funext ω
  rw [integral_dotProduct_eq hu, integral_dotProduct_eq hu]
  simp only [Function.comp_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, dotProduct, ζ, ← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

end Delta

end PopulationAdjustment

end CausalInference
