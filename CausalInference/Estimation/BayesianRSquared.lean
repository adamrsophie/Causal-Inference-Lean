/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.LinearModelProjection

/-!
# The Bayesian R²

For fitted values `ŷ ∈ ℝᴺ` write `V(x) = ∑ᵢ (xᵢ - x̄)²/(N - 1)` for the sample variance
(`sampleVar`). For one posterior draw of the fitted values `ŷ` and of the residual variance
`σ²`, the **model based Bayesian R²** is `V(ŷ)/(V(ŷ) + σ²)` (`bayesRSquared`); the **residual
based** version replaces `σ²` by `V(y - ŷ)` (`residualRSquared`). Both lie in `[0, 1]`
(`bayesRSquared_mem_Icc`, `residualRSquared_mem_Icc`), unlike the classical ratio `V(ŷ)/V(y)`
(`classicalRSquared`), which can exceed `1` (see the examples file).

* **Least squares**: with an intercept in the design, the residual based version at the least
  squares fit is the classical coefficient of determination `ESS/TSS`
  (`residualRSquared_glsEstimate`).
* **The residual variance**: if the outcome errors `eᵢ = ỹᵢ - E ỹᵢ` are uncorrelated with
  variances `vᵢ`, then `E V(e) = (∑ᵢ vᵢ)/N` (`integral_sampleVar_of_uncorrelated`); with
  `vᵢ = σ²` this is `σ²`, and with `vᵢ = πᵢ (1 - πᵢ)` (binary outcomes) it is the mean of
  `πᵢ (1 - πᵢ)`, which gives the version `V(π)/(V(π) + mean πᵢ (1 - πᵢ))` for a logistic model
  (`logisticRSquared`, `logisticRSquared_eq_integral`).
* **Invariance**: both versions are unchanged when the outcome is replaced by `a + b y`, `b ≠ 0`
  (`bayesRSquared_affine`, `residualRSquared_affine`).
* **Nesting**: the classical coefficient of determination does not decrease when columns are
  added to the design (`rSquared_le_of_mul`); the model based version with the plug in
  `σ̂² = RSS/(N - k)` can decrease (see the examples file).

## References

* A. Gelman, B. Goodrich, J. Gabry and A. Vehtari, *R-squared for Bayesian regression models*,
  The American Statistician 73 (2019), 307 to 309.
-/

@[expose] public section

namespace CausalInference

namespace BayesianRSquared

open MeasureTheory Matrix NetworkMetaAnalysis

variable {n : Type*} [Fintype n]

/-! ### Definitions -/

section Definitions

/-- The **sample variance** `V(x) = ∑ᵢ (xᵢ - x̄)²/(N - 1)`. -/
noncomputable def sampleVar (x : n → ℝ) : ℝ :=
  (∑ i, (x i - MetaAnalysis.regMean x) ^ 2) / (Fintype.card n - 1)

/-- The **model based Bayesian R²** of one draw: `V(ŷ)/(V(ŷ) + σ²)`. -/
noncomputable def bayesRSquared (yhat : n → ℝ) (σ2 : ℝ) : ℝ :=
  sampleVar yhat / (sampleVar yhat + σ2)

/-- The **residual based Bayesian R²** of one draw: `V(ŷ)/(V(ŷ) + V(y - ŷ))`. -/
noncomputable def residualRSquared (y yhat : n → ℝ) : ℝ :=
  sampleVar yhat / (sampleVar yhat + sampleVar (y - yhat))

/-- The **classical ratio** `V(ŷ)/V(y)`. -/
noncomputable def classicalRSquared (y yhat : n → ℝ) : ℝ := sampleVar yhat / sampleVar y

/-- The **model based R² of a logistic model**: `V(π)/(V(π) + ∑ᵢ πᵢ (1 - πᵢ)/N)` for fitted
probabilities `π`. -/
noncomputable def logisticRSquared (π : n → ℝ) : ℝ :=
  sampleVar π / (sampleVar π + (∑ i, π i * (1 - π i)) / Fintype.card n)

theorem sampleVar_nonneg (x : n → ℝ) : 0 ≤ sampleVar x := by
  rcases isEmpty_or_nonempty n with h | h
  · simp [sampleVar]
  · have : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith)

theorem div_add_mem_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a / (a + b) ∈ Set.Icc 0 1 :=
  ⟨div_nonneg ha (add_nonneg ha hb), div_le_one_of_le₀ (by linarith) (add_nonneg ha hb)⟩

/-- **The model based Bayesian R² lies in `[0, 1]`** for every draw with `σ² ≥ 0`. -/
theorem bayesRSquared_mem_Icc (yhat : n → ℝ) {σ2 : ℝ} (hσ : 0 ≤ σ2) :
    bayesRSquared yhat σ2 ∈ Set.Icc 0 1 :=
  div_add_mem_Icc (sampleVar_nonneg yhat) hσ

/-- **The residual based Bayesian R² lies in `[0, 1]`.** -/
theorem residualRSquared_mem_Icc (y yhat : n → ℝ) : residualRSquared y yhat ∈ Set.Icc 0 1 :=
  div_add_mem_Icc (sampleVar_nonneg yhat) (sampleVar_nonneg _)

/-- **The logistic R² lies in `[0, 1]`** for probabilities `πᵢ ∈ [0, 1]`. -/
theorem logisticRSquared_mem_Icc {π : n → ℝ} (hπ : ∀ i, π i ∈ Set.Icc 0 1) :
    logisticRSquared π ∈ Set.Icc 0 1 := by
  refine div_add_mem_Icc (sampleVar_nonneg π) (div_nonneg (Finset.sum_nonneg fun i _ => ?_)
    (Nat.cast_nonneg _))
  exact mul_nonneg (hπ i).1 (by linarith [(hπ i).2])

end Definitions

/-! ### Affine changes of the outcome -/

section Affine

theorem regMean_affine [Nonempty n] (a b : ℝ) (x : n → ℝ) :
    MetaAnalysis.regMean (fun i => a + b * x i) = a + b * MetaAnalysis.regMean x := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [MetaAnalysis.regMean, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- `V(a + b x) = b² V(x)`. -/
theorem sampleVar_affine (a b : ℝ) (x : n → ℝ) :
    sampleVar (fun i => a + b * x i) = b ^ 2 * sampleVar x := by
  rcases isEmpty_or_nonempty n with h | h
  · simp [sampleVar]
  · rw [sampleVar, sampleVar, regMean_affine, mul_div_assoc', Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **The model based Bayesian R² is unchanged by an affine change `y ↦ a + b y`, `b ≠ 0`**, which
maps a draw `(ŷ, σ²)` to `(a + b ŷ, b² σ²)`. -/
theorem bayesRSquared_affine (a : ℝ) {b : ℝ} (hb : b ≠ 0) (yhat : n → ℝ) (σ2 : ℝ) :
    bayesRSquared (fun i => a + b * yhat i) (b ^ 2 * σ2) = bayesRSquared yhat σ2 := by
  rw [bayesRSquared, bayesRSquared, sampleVar_affine, ← mul_add,
    mul_div_mul_left _ _ (pow_ne_zero 2 hb)]

/-- **The residual based Bayesian R² is unchanged by affine changes `y ↦ a + b y` and
`ŷ ↦ a' + b ŷ`, `b ≠ 0`.** -/
theorem residualRSquared_affine (a a' : ℝ) {b : ℝ} (hb : b ≠ 0) (y yhat : n → ℝ) :
    residualRSquared (fun i => a + b * y i) (fun i => a' + b * yhat i) =
      residualRSquared y yhat := by
  have e : ((fun i => a + b * y i) - fun i => a' + b * yhat i) =
      fun i => (a - a') + b * (y - yhat) i := by
    funext i
    simp only [Pi.sub_apply]
    ring
  rw [residualRSquared, residualRSquared, e, sampleVar_affine, sampleVar_affine, ← mul_add,
    mul_div_mul_left _ _ (pow_ne_zero 2 hb)]

end Affine

/-! ### The residual variance -/

section ResidualVariance

variable [DecidableEq n]

omit [DecidableEq n] in
/-- `∑ᵢ (xᵢ - x̄)² = ∑ᵢ xᵢ² - (∑ᵢ xᵢ)²/N`. -/
theorem sum_sq_sub_regMean [Nonempty n] (x : n → ℝ) :
    ∑ i, (x i - MetaAnalysis.regMean x) ^ 2 = ∑ i, x i ^ 2 - (∑ i, x i) ^ 2 / Fintype.card n := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : ∀ i, (x i - MetaAnalysis.regMean x) ^ 2 = x i ^ 2 +
      (-2 * MetaAnalysis.regMean x) * x i + MetaAnalysis.regMean x ^ 2 := fun i => by ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, MetaAnalysis.regMean]
  field_simp
  ring

/-- **The expected sample variance of uncorrelated errors**: if `E[eᵢ eⱼ] = 0` for `i ≠ j` and
`E[eᵢ²] = vᵢ`, then `E V(e) = (∑ᵢ vᵢ)/N` (`N ≥ 2`). -/
theorem integral_sampleVar_of_uncorrelated {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : n → Ω → ℝ} {v : n → ℝ} (hN : 2 ≤ Fintype.card n)
    (hint : ∀ i j, Integrable (fun ω => e i ω * e j ω) P)
    (hcov : ∀ i j, ∫ ω, e i ω * e j ω ∂P = if i = j then v i else 0) :
    ∫ ω, sampleVar (fun i => e i ω) ∂P = (∑ i, v i) / Fintype.card n := by
  classical
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  have hN' : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hN
  have key : ∀ ω, sampleVar (fun i => e i ω) = (∑ i, e i ω * e i ω -
      (∑ i, ∑ j, e i ω * e j ω) / Fintype.card n) / (Fintype.card n - 1) := by
    intro ω
    rw [sampleVar, sum_sq_sub_regMean, sq, Finset.sum_mul_sum]
    simp only [sq]
  simp_rw [key]
  have hd : ∀ i, Integrable (fun ω => e i ω * e i ω) P := fun i => hint i i
  have hdd : ∀ i, Integrable (fun ω => ∑ j, e i ω * e j ω) P :=
    fun i => integrable_finsetSum _ fun j _ => hint i j
  rw [integral_div, integral_sub (integrable_finsetSum _ fun i _ => hd i)
    ((integrable_finsetSum _ fun i _ => hdd i).div_const _), integral_div,
    integral_finsetSum _ fun i _ => hd i, integral_finsetSum _ fun i _ => hdd i]
  simp_rw [integral_finsetSum _ fun j _ => hint _ j, hcov]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h1 : (Fintype.card n : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- **The logistic R² as a model based R²**: if the binary outcome errors `ỹᵢ - πᵢ` are
uncorrelated with variances `πᵢ (1 - πᵢ)`, the term `∑ᵢ πᵢ (1 - πᵢ)/N` is the expected sample
variance of the errors, so `logisticRSquared π = bayesRSquared π (E V(ỹ - π))`. -/
theorem logisticRSquared_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π : n → ℝ} {e : n → Ω → ℝ} (hN : 2 ≤ Fintype.card n)
    (hint : ∀ i j, Integrable (fun ω => e i ω * e j ω) P)
    (hcov : ∀ i j, ∫ ω, e i ω * e j ω ∂P = if i = j then π i * (1 - π i) else 0) :
    logisticRSquared π = bayesRSquared π (∫ ω, sampleVar (fun i => e i ω) ∂P) := by
  rw [integral_sampleVar_of_uncorrelated hN hint hcov, logisticRSquared, bayesRSquared]

end ResidualVariance

/-! ### Least squares -/

section LeastSquares

variable [DecidableEq n] {p : Type*} [Fintype p] [DecidableEq p] {X : Matrix n p ℝ}

/-- **At the least squares fit with an intercept, the residual based Bayesian R² is the
classical `R² = ESS/TSS`.** -/
theorem residualRSquared_glsEstimate (hX : Function.Injective X.mulVec)
    (hint : ∃ v, X *ᵥ v = fun _ => 1) (hN : 2 ≤ Fintype.card n) (y : n → ℝ) :
    residualRSquared y (X *ᵥ glsEstimate X 1 y) = rSquared X y := by
  obtain ⟨v, hv⟩ := hint
  have hN' : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hN
  have h1 : (Fintype.card n : ℝ) - 1 ≠ 0 := by linarith
  have horth := dotProduct_residual_eq_zero hX y v
  rw [hv] at horth
  set yh := X *ᵥ glsEstimate X 1 y
  have hsum : ∑ i, (y - yh) i = 0 := by
    rw [← horth]
    simp [dotProduct]
  have hmean : MetaAnalysis.regMean yh = MetaAnalysis.regMean y := by
    have : ∑ i, yh i = ∑ i, y i := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib] at hsum
      linarith
    rw [MetaAnalysis.regMean, MetaAnalysis.regMean, this]
  have hmean0 : MetaAnalysis.regMean (y - yh) = 0 := by
    rw [MetaAnalysis.regMean, hsum, zero_div]
  have hfit : sampleVar yh = explainedSS X y / (Fintype.card n - 1) := by
    rw [sampleVar, hmean, explainedSS]
  have hres : sampleVar (y - yh) = residualSS X 1 y / (Fintype.card n - 1) := by
    rw [sampleVar, hmean0, residualSS, glsObjective_one]
    simp [dotProduct, sq, yh]
  rw [residualRSquared, hfit, hres, ← add_div, div_div_div_cancel_right₀ h1, rSquared,
    totalSS_eq_add hX ⟨v, hv⟩ y]

variable {q : Type*} [Fintype q] [DecidableEq q] {X₂ : Matrix n q ℝ}

omit [DecidableEq p] in
/-- **Adding columns does not increase the residual sum of squares**: if `X = X₂ A`, then
`RSS(X₂) ≤ ‖y - X b‖²` for every `b`, in particular `RSS(X₂) ≤ RSS(X)`. -/
theorem residualSS_le_of_mul (hX₂ : Function.Injective X₂.mulVec) {A : Matrix q p ℝ}
    (hA : X₂ * A = X) (y : n → ℝ) (b : p → ℝ) :
    residualSS X₂ 1 y ≤ glsObjective X 1 y b := by
  have h := (glsObjective_glsEstimate_le PosDef.one hX₂ y (A *ᵥ b)).1
  rwa [glsObjective_one X₂ y (A *ᵥ b), mulVec_mulVec, hA, ← glsObjective_one X y b] at h

/-- **The classical `R²` does not decrease when columns are added**: if `X = X₂ A`, `X` has an
intercept and `TSS > 0`, then `R²(X) ≤ R²(X₂)`. -/
theorem rSquared_le_of_mul (hX : Function.Injective X.mulVec) (hX₂ : Function.Injective X₂.mulVec)
    (hint : ∃ v, X *ᵥ v = fun _ => 1) {A : Matrix q p ℝ} (hA : X₂ * A = X) (y : n → ℝ)
    (htss : 0 < totalSS y) : rSquared X y ≤ rSquared X₂ y := by
  have hint₂ : ∃ v, X₂ *ᵥ v = fun _ => 1 := by
    obtain ⟨v, hv⟩ := hint
    exact ⟨A *ᵥ v, by rw [mulVec_mulVec, hA, hv]⟩
  rw [rSquared_eq_one_sub hX hint y htss, rSquared_eq_one_sub hX₂ hint₂ y htss]
  have := residualSS_le_of_mul hX₂ hA y (glsEstimate X 1 y)
  rw [← residualSS] at this
  have := div_le_div_of_nonneg_right this htss.le
  linarith

end LeastSquares

end BayesianRSquared

end CausalInference
