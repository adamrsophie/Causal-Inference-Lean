/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.LinearModelTests
public import CausalInference.MetaAnalysis.Egger

/-!
# Meta-analysis statistics as linear model statistics

Three statistics of meta-analysis are statistics of a weighted linear model.

* **The common effect model** is the intercept only model `X = 1` with the weight
  `V = diag(v)` of the within study variances (`onesDesign`). Its estimate is the inverse
  variance weighted mean (`glsEstimate_onesDesign`), its weighted residual sum of squares is
  Cochran's `Q` (`residualSS_onesDesign`), and the `t` statistic of the intercept is the
  Hartung-Knapp statistic (`tStat_onesDesign`). The `t` law of the Hartung-Knapp statistic and
  the chi-square law of `Q` follow from `hasLaw_tStat` and `hasLaw_residualSS_div`
  (`hasLaw_hartungKnappStat_of_tStat`, `hasLaw_cochranQ_div_of_residualSS`).
* **The Egger regression** is the model `zᵢ = a + b xᵢ` with `V = I` (`lineDesign`). The
  estimate is the pair of least squares intercept and slope (`glsEstimate_lineDesign`), the
  `t` statistic of the intercept is `regInterceptStat` (`tStat_lineDesign`), and the `t` law of
  the Egger statistic follows from `hasLaw_tStat` (`hasLaw_eggerStat_of_tStat`).

## Main definitions

* `onesDesign`, `lineDesign`.

## Main results

* `glsEstimate_onesDesign`, `residualSS_onesDesign`, `tStat_onesDesign`,
  `hasLaw_hartungKnappStat_of_tStat`, `hasLaw_cochranQ_div_of_residualSS`.
* `glsEstimate_lineDesign`, `residualSS_lineDesign`, `tStat_lineDesign`,
  `hasLaw_eggerStat_of_tStat`.

## References

* W. G. Cochran, The distribution of quadratic forms in a normal system, with applications to
  the analysis of covariance, *Mathematical Proceedings of the Cambridge Philosophical Society*
  30 (1934), 178 to 191.
* G. A. F. Seber and A. J. Lee, *Linear Regression Analysis*, second edition, Wiley (2003).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory MetaAnalysis

/-! ### The intercept only model -/

section Ones

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → ℝ}

/-- The **intercept only design**: a single column of ones. -/
def onesDesign (ι : Type*) : Matrix ι Unit ℝ := of fun _ _ => 1

theorem inv_diagonal_of_pos (hv : ∀ i, 0 < v i) : (diagonal v)⁻¹ = diagonal (ivWeight v) := by
  refine inv_eq_left_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rw [ivWeight, one_div, inv_mul_cancel₀ (hv i).ne']

omit [Fintype ι] [DecidableEq ι] in
theorem onesDesign_mulVec (a : Unit → ℝ) : onesDesign ι *ᵥ a = fun _ => a () := by
  funext i
  simp [onesDesign, mulVec, dotProduct]

theorem gram_onesDesign (hv : ∀ i, 0 < v i) :
    (onesDesign ι)ᵀ * (diagonal v)⁻¹ * onesDesign ι = of fun _ _ => ∑ i, ivWeight v i := by
  rw [inv_diagonal_of_pos hv]
  ext
  simp [onesDesign, Matrix.mul_apply, diagonal]

theorem inv_gram_onesDesign [Nonempty ι] (hv : ∀ i, 0 < v i) :
    ((onesDesign ι)ᵀ * (diagonal v)⁻¹ * onesDesign ι)⁻¹ =
      of fun _ _ => (∑ i, ivWeight v i)⁻¹ := by
  rw [gram_onesDesign hv]
  refine inv_eq_left_inv ?_
  ext
  simp [Matrix.mul_apply, inv_mul_cancel₀ (sum_ivWeight_pos hv).ne']

omit [Fintype ι] [DecidableEq ι] in
theorem injective_onesDesign [Nonempty ι] : Function.Injective (onesDesign ι).mulVec := by
  intro a b h
  rw [onesDesign_mulVec, onesDesign_mulVec] at h
  funext u
  exact congrFun h (Classical.arbitrary ι)

omit [Fintype ι] in
theorem posDef_diagonal_of_pos (hv : ∀ i, 0 < v i) : (diagonal v).PosDef :=
  PosDef.diagonal fun i => hv i

/-- **The common effect estimate is the weighted least squares intercept**. -/
theorem glsEstimate_onesDesign [Nonempty ι] (hv : ∀ i, 0 < v i) (y : ι → ℝ) :
    glsEstimate (onesDesign ι) (diagonal v) y = fun _ => ivwEstimate v y := by
  funext u
  rw [glsEstimate, glsMatrix, inv_gram_onesDesign hv, inv_diagonal_of_pos hv, ivwEstimate,
    PopulationAdjustment.weightedMean]
  simp only [mulVec, dotProduct, onesDesign, transpose_of, diagonal, Matrix.mul_apply,
    Finset.univ_unique, PUnit.default_eq_unit, of_apply, mul_one, Finset.sum_const,
    Finset.card_singleton, one_smul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, div_eq_inv_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Cochran's `Q` is the weighted residual sum of squares of the intercept only model**. -/
theorem residualSS_onesDesign [Nonempty ι] (hv : ∀ i, 0 < v i) (y : ι → ℝ) :
    residualSS (onesDesign ι) (diagonal v) y = cochranQ v y := by
  rw [residualSS, glsObjective, glsEstimate_onesDesign hv, onesDesign_mulVec,
    inv_diagonal_of_pos hv, cochranQ]
  simp only [dotProduct, mulVec_diagonal, Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The Hartung-Knapp statistic is the `t` statistic of the intercept only weighted model**. -/
theorem tStat_onesDesign [Nonempty ι] (hv : ∀ i, 0 < v i) (θ : ℝ) (y : ι → ℝ) :
    tStat (onesDesign ι) (diagonal v) (fun _ => 1) θ y = hartungKnappStat v θ y := by
  rw [tStat, hartungKnappStat, hartungKnappVariance, residualMeanSquare, glsEstimate_onesDesign hv,
    residualSS_onesDesign hv, inv_gram_onesDesign hv]
  simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, one_mul, mulVec, of_apply,
    mul_one, Fintype.card_unit, Nat.cast_one]
  congr 2
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The law `N(θ 1, σ² diag(v))` of independent `Yᵢ ~ N(θ, σ² vᵢ)`. -/
theorem hasLaw_onesDesign {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : ι → Ω → ℝ} (hv : ∀ i, 0 < v i) {θ σ2 : ℝ} (hσ : 0 < σ2) (hind : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (gaussianReal θ (σ2 * v i).toNNReal) P) :
    HasLaw (fun ω => WithLp.toLp 2 fun i => Y i ω)
      (multivariateGaussian (WithLp.toLp 2 (onesDesign ι *ᵥ fun _ => θ)) (σ2 • diagonal v)) P := by
  have h := hasLaw_toLp_of_iIndepFun (μ := fun _ => θ) (fun i => mul_pos hσ (hv i)) hind hY
  rwa [onesDesign_mulVec, ← diagonal_smul]

omit [DecidableEq ι] in
/-- **The `t` law of the Hartung-Knapp statistic from the `t` law of the linear model**: with
`k = m + 1` independent studies `Yᵢ ~ N(θ, σ² vᵢ)`, `m ≥ 1`, the Hartung-Knapp statistic has
law `tₘ`, as the instance `X = 1`, `V = diag(v)`, `c = 1` of `hasLaw_tStat`. -/
theorem hasLaw_hartungKnappStat_of_tStat {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : ι → Ω → ℝ} {m : ℕ} (hcard : Fintype.card ι = m + 1) (hm : 1 ≤ m) (hv : ∀ i, 0 < v i)
    {θ σ2 : ℝ} (hσ : 0 < σ2) (hind : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (gaussianReal θ (σ2 * v i).toNNReal) P) :
    HasLaw (fun ω => hartungKnappStat v θ fun i => Y i ω) (studentT m) P := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have h := hasLaw_tStat (Y := fun ω => WithLp.toLp 2 fun i => Y i ω) (c := fun _ => 1)
    (by rw [hcard, Fintype.card_unit]; ring) (posDef_diagonal_of_pos hv) injective_onesDesign hσ
    (fun h0 => one_ne_zero (congrFun h0 ())) (hasLaw_onesDesign hv hσ hind hY)
  simp only [tStat_onesDesign hv] at h
  simpa [dotProduct] using h

omit [DecidableEq ι] in
/-- **The chi-square law of Cochran's `Q` from the residual sum of squares**: with `k = m + 1`
independent studies `Yᵢ ~ N(θ, σ² vᵢ)`, `Q / σ² ~ χ²ₘ`, as the instance `X = 1`, `V = diag(v)`
of `hasLaw_residualSS_div`. -/
theorem hasLaw_cochranQ_div_of_residualSS {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : ι → Ω → ℝ} {m : ℕ} (hcard : Fintype.card ι = m + 1) (hv : ∀ i, 0 < v i) {θ σ2 : ℝ}
    (hσ : 0 < σ2) (hind : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (gaussianReal θ (σ2 * v i).toNNReal) P) :
    HasLaw (fun ω => cochranQ v (fun i => Y i ω) / σ2) (chiSquared m) P := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have h := hasLaw_residualSS_div (Y := fun ω => WithLp.toLp 2 fun i => Y i ω)
    (by rw [hcard, Fintype.card_unit]; ring) (posDef_diagonal_of_pos hv) injective_onesDesign hσ
    (hasLaw_onesDesign hv hσ hind hY)
  simpa only [WithLp.ofLp_toLp, residualSS_onesDesign hv] using h

end Ones

/-! ### The straight line model -/

section Line

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℝ}

/-- The **straight line design** with rows `(1, xᵢ)`. -/
def lineDesign (x : ι → ℝ) : Matrix ι (Fin 2) ℝ := of fun i => ![1, x i]

omit [Fintype ι] [DecidableEq ι] in
theorem lineDesign_mulVec (x : ι → ℝ) (b : Fin 2 → ℝ) :
    lineDesign x *ᵥ b = fun i => b 0 + b 1 * x i := by
  funext i
  simp [lineDesign, mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

theorem glsObjective_lineDesign (x z : ι → ℝ) (b : Fin 2 → ℝ) :
    glsObjective (lineDesign x) 1 z b = ∑ i, (z i - b 0 - b 1 * x i) ^ 2 := by
  rw [glsObjective_one, lineDesign_mulVec]
  simp only [dotProduct, Pi.sub_apply, sq]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq ι] in
/-- A straight line design has full column rank when the regressor is not constant. -/
theorem injective_lineDesign [Nonempty ι] (hS : regSxx x ≠ 0) :
    Function.Injective (lineDesign x).mulVec := by
  have hk : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  intro b₁ b₂ h12
  rw [← sub_eq_zero]
  set b := b₁ - b₂
  have hb' : ∀ i, b 0 + b 1 * x i = 0 := fun i => by
    have h0 : lineDesign x *ᵥ b = 0 := by rw [mulVec_sub, h12, sub_self]
    have := congrFun h0 i
    rwa [lineDesign_mulVec] at this
  have hmean : b 1 * regMean x = -b 0 := by
    rw [regMean, mul_div_assoc', Finset.mul_sum]
    simp only [show ∀ i, b 1 * x i = -b 0 from fun i => by linarith [hb' i], Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
  have h1 : b 1 ^ 2 * regSxx x = 0 := by
    rw [regSxx, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : b 1 * (x i - regMean x) = 0 := by linarith [hb' i]
    rw [show b 1 ^ 2 * (x i - regMean x) ^ 2 = (b 1 * (x i - regMean x)) ^ 2 by ring, this]
    ring
  have hb1 : b 1 = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
    · exact absurd h hS
  have hb0 : b 0 = 0 := by
    have := hb' (Classical.arbitrary ι)
    rw [hb1, zero_mul, add_zero] at this
    exact this
  funext j
  fin_cases j
  · exact hb0
  · exact hb1

/-- **The least squares fit of a straight line is the intercept and slope pair**. -/
theorem glsEstimate_lineDesign [Nonempty ι] (hS : regSxx x ≠ 0) (z : ι → ℝ) :
    glsEstimate (lineDesign x) 1 z =
      ![MetaAnalysis.regIntercept x z, MetaAnalysis.regSlope x z] := by
  have hX := injective_lineDesign hS
  obtain ⟨hle, hiff⟩ := glsObjective_glsEstimate_le PosDef.one hX z ![MetaAnalysis.regIntercept x z,
    MetaAnalysis.regSlope x z]
  symm
  refine hiff.1 (le_antisymm ?_ hle)
  rw [glsObjective_lineDesign, glsObjective_lineDesign]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact regRSS_le hS z _ _

/-- **The residual sum of squares of the straight line fit is `regRSS`**. -/
theorem residualSS_lineDesign [Nonempty ι] (hS : regSxx x ≠ 0) (z : ι → ℝ) :
    residualSS (lineDesign x) 1 z = regRSS x z := by
  rw [residualSS, glsEstimate_lineDesign hS, glsObjective_lineDesign, regRSS]
  simp

/-- **The variance factor of the intercept**: `((Xᵀ X)⁻¹)₀₀ = 1 / k + x̄² / Sₓₓ`. The first row of
the least squares matrix is the coefficient vector of the intercept, `α̂ = ∑ aᵢ zᵢ`. -/
theorem intercept_variance_lineDesign [Nonempty ι] (hS : regSxx x ≠ 0) :
    ![1, 0] ⬝ᵥ (((lineDesign x)ᵀ * (1 : Matrix ι ι ℝ)⁻¹ * lineDesign x)⁻¹ *ᵥ ![1, 0]) =
      1 / Fintype.card ι + regMean x ^ 2 / regSxx x := by
  have hX := injective_lineDesign hS
  set G := glsMatrix (lineDesign x) 1
  have hrow : ∀ i, G 0 i = regInterceptCoef x i := by
    intro i
    have h := congrFun (glsEstimate_lineDesign hS (Pi.single i 1)) 0
    rw [glsEstimate, regIntercept_eq_sum] at h
    simpa [mulVec, dotProduct, Pi.single_apply] using h
  rw [inv_one, Matrix.mul_one, inv_gram_eq_glsMatrix_mul hX, ← sum_regInterceptCoef_sq hS]
  simp [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, ← hrow, sq, G]

/-- **The intercept `t` statistic of the straight line fit is the `t` statistic of the linear
model** for `c = (1, 0)` and `θ = 0`. -/
theorem tStat_lineDesign [Nonempty ι] (hS : regSxx x ≠ 0) (z : ι → ℝ) :
    tStat (lineDesign x) 1 ![1, 0] 0 z = regInterceptStat x z := by
  rw [tStat, residualMeanSquare, intercept_variance_lineDesign hS, residualSS_lineDesign hS,
    glsEstimate_lineDesign hS, regInterceptStat]
  simp [dotProduct, Fin.sum_univ_two]

/-- **The Egger statistic is the intercept `t` statistic of a linear model**: the regression of
`yᵢ / sᵢ` on `(1, 1 / sᵢ)` with `V = I`. -/
theorem eggerStat_eq_tStat [Nonempty ι] {se : ι → ℝ} (hdist : ∃ i j, se i ≠ se j)
    (y : ι → ℝ) :
    eggerStat se y = tStat (lineDesign fun i => 1 / se i) 1 ![1, 0] 0 fun i => y i / se i := by
  rw [eggerStat, tStat_lineDesign (regSxx_precision_ne_zero hdist)]

omit [DecidableEq ι] in
/-- **The `t` law of the Egger statistic from the `t` law of the linear model**: with `k = m + 2`,
`m ≥ 1`, independent studies `Yᵢ ~ N(θ, σ² sᵢ²)` and two different standard errors, the Egger
statistic has law `tₘ`, as the instance of `hasLaw_tStat` for the design `(1, 1 / sᵢ)`, `V = I`,
`β = (0, θ)` and `c = (1, 0)`. -/
theorem hasLaw_eggerStat_of_tStat {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : ι → Ω → ℝ} {θ : ℝ} {m : ℕ} (hcard : Fintype.card ι = m + 2) (hm : 1 ≤ m) {se : ι → ℝ}
    (hse : ∀ i, 0 < se i) (hdist : ∃ i j, se i ≠ se j) {σ2 : ℝ} (hσ : 0 < σ2)
    (hind : iIndepFun Y P) (hY : ∀ i, HasLaw (Y i) (gaussianReal θ (σ2 * se i ^ 2).toNNReal) P) :
    HasLaw (fun ω => eggerStat se fun i => Y i ω) (studentT m) P := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hS := regSxx_precision_ne_zero hdist
  have hs : ∀ i, 0 < σ2 * se i ^ 2 := fun i => by have := hse i; positivity
  have h0 := hasLaw_toLp_of_iIndepFun (μ := fun _ => θ) hs hind hY
  set D : Matrix ι ι ℝ := diagonal fun i => 1 / se i
  have h1 := HasLaw.matrixCLM_multivariateGaussian (PosDef.diagonal hs).posSemidef h0 D
  have hm : matrixCLM D (WithLp.toLp 2 fun _ => θ) =
      WithLp.toLp 2 (lineDesign (fun i => 1 / se i) *ᵥ ![0, θ]) := by
    rw [matrixCLM_apply, WithLp.ofLp_toLp, lineDesign_mulVec]
    congr 1
    funext i
    simp [D, mulVec_diagonal, mul_comm]
  have hc : D * diagonal (fun i => σ2 * se i ^ 2) * Dᵀ = σ2 • (1 : Matrix ι ι ℝ) := by
    rw [diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one,
      ← diagonal_smul]
    congr 1
    funext i
    have := (hse i).ne'
    field_simp
    simp
  rw [hm, hc] at h1
  have h := hasLaw_tStat (c := ![1, 0]) (by rw [hcard, Fintype.card_fin]; ring) PosDef.one
    (injective_lineDesign hS) hσ (fun h0 => one_ne_zero (congrFun h0 0)) h1
  have hfun : (fun ω => tStat (lineDesign fun i => 1 / se i) 1 ![1, 0] (![1, 0] ⬝ᵥ ![0, θ])
      (WithLp.ofLp (matrixCLM D (WithLp.toLp 2 fun i => Y i ω)))) =
      fun ω => eggerStat se fun i => Y i ω := by
    funext ω
    rw [eggerStat_eq_tStat hdist, matrixCLM_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    congr 1
    · simp [dotProduct, Fin.sum_univ_two]
    · funext i
      simp [D, mulVec_diagonal, div_eq_inv_mul]
  rwa [hfun] at h

end Line

end NetworkMetaAnalysis

end CausalInference
