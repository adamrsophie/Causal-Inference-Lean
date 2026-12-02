/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.LinearModelTests

/-!
# The likelihood ratio test of a general linear hypothesis

For the model `yᵢ ~ N((X b)ᵢ, v)` independent, the likelihood is the product of the Gaussian
densities (`gaussianLik`), `L(b, v) = (2πv)^{-n/2} exp(-S(b) / (2v))` with
`S(b) = ‖y - X b‖²` (`gaussianLik_eq`). For `R > 0` and `S(b) ≥ R`, `L(b, v)` is at most
`Lmax(R) = (2πR/n)^{-n/2} e^{-n/2}` (`maxLik`), attained at `S(b) = R`, `v = R / n`
(`gaussianLik_le_maxLik`, `gaussianLik_eq_maxLik`).

Under the hypothesis `C b = d` (`C` of full row rank) the least squares objective is minimized at
`b₀ = β̂ - (Xᵀ X)⁻¹ Cᵀ (C (Xᵀ X)⁻¹ Cᵀ)⁻¹ (C β̂ - d)` (`restrictedEstimate`), with
`S(b₀) = RSS + W`, `W = (C β̂ - d)ᵀ (C (Xᵀ X)⁻¹ Cᵀ)⁻¹ (C β̂ - d)` (`restrictedEstimate_spec`).

Hence the likelihood ratio `Λ = Lmax(S(b₀)) / Lmax(RSS)` of the restricted and unrestricted
maxima is `(1 + q F / m)^{-n/2}` (`maxLik_div_maxLik`), a strictly decreasing function of the
`F` statistic (`strictAntiOn_likelihoodRatio`): the likelihood ratio test and the `F` test reject
for the same samples.

## Main definitions

* `gaussianLik`, `maxLik`, `restrictedEstimate`.

## Main results

* `gaussianLik_eq`, `gaussianLik_le_maxLik`, `gaussianLik_eq_maxLik`.
* `restrictedEstimate_spec`, `maxLik_div_maxLik`, `strictAntiOn_likelihoodRatio`.

## References

* C. R. Rao, *Linear Statistical Inference and its Applications*, second edition, Wiley (1973).
* G. A. F. Seber and A. J. Lee, *Linear Regression Analysis*, second edition, Wiley (2003).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory Real

/-! ### The Gaussian likelihood and its profile maximum -/

section Likelihood

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]

/-- The **Gaussian likelihood** `L(b, v) = ∏ᵢ φ_v(yᵢ - (X b)ᵢ)` of independent observations
`yᵢ ~ N((X b)ᵢ, v)`. -/
noncomputable def gaussianLik (X : Matrix n p ℝ) (y : n → ℝ) (b : p → ℝ) (v : ℝ) : ℝ :=
  ∏ i, gaussianPDFReal ((X *ᵥ b) i) v.toNNReal (y i)

/-- The **profile maximum** `(2π R / N)^{-N/2} e^{-N/2}` of the likelihood at residual sum of
squares `R` with `N` observations. -/
noncomputable def maxLik (N : ℕ) (R : ℝ) : ℝ :=
  (√(2 * π * (R / N)))⁻¹ ^ N * Real.exp (-(N / 2 : ℝ))

/-- `L(b, v) = (2πv)^{-n/2} exp(-S(b) / (2v))` for `v > 0`. -/
theorem gaussianLik_eq (X : Matrix n p ℝ) (y : n → ℝ) (b : p → ℝ) {v : ℝ} (hv : 0 < v) :
    gaussianLik X y b v =
      (√(2 * π * v))⁻¹ ^ Fintype.card n * Real.exp (-glsObjective X 1 y b / (2 * v)) := by
  rw [gaussianLik]
  simp only [gaussianPDFReal, Real.coe_toNNReal _ hv.le]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  have e : glsObjective X 1 y b = ∑ i, (y i - (X *ᵥ b) i) ^ 2 := by
    simp only [glsObjective_one, dotProduct, Pi.sub_apply, sq]
  rw [e, ← Finset.sum_neg_distrib, Finset.sum_div]

theorem log_gaussianLik (X : Matrix n p ℝ) (y : n → ℝ) (b : p → ℝ) {v : ℝ} (hv : 0 < v) :
    Real.log (gaussianLik X y b v) =
      -(Fintype.card n / 2) * Real.log (2 * π * v) - glsObjective X 1 y b / (2 * v) := by
  have h2 : 0 < 2 * π * v := by positivity
  rw [gaussianLik_eq X y b hv, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow,
    Real.log_inv, Real.log_sqrt h2.le, Real.log_exp]
  ring

omit [DecidableEq n] in
theorem gaussianLik_pos (X : Matrix n p ℝ) (y : n → ℝ) (b : p → ℝ) {v : ℝ} (hv : 0 < v) :
    0 < gaussianLik X y b v := by
  classical
  rw [gaussianLik_eq X y b hv]
  positivity

omit [Fintype n] [DecidableEq n] in
theorem log_maxLik {N : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R) :
    Real.log (maxLik N R) = -(N / 2) * Real.log (2 * π * (R / N)) - R / (2 * (R / N)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : 0 < 2 * π * (R / N) := by positivity
  rw [maxLik, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_inv,
    Real.log_sqrt h2.le, Real.log_exp]
  field_simp
  ring

/-- **The profile inequality**: for `R > 0`, `S ≥ R` and `v > 0`,
`-(N/2) log(2πv) - S/(2v) ≤ -(N/2) log(2πR/N) - N/2`. The difference is
`(N/2)(x - 1 - log x) + (S - R)/(2v)` with `x = R/(N v)`. -/
theorem profile_le {N R S v : ℝ} (hN : 0 < N) (hR : 0 < R) (hS : R ≤ S) (hv : 0 < v) :
    -(N / 2) * Real.log (2 * π * v) - S / (2 * v) ≤
      -(N / 2) * Real.log (2 * π * (R / N)) - R / (2 * (R / N)) := by
  set x := (R / N) / v
  have hx : 0 < x := by positivity
  have hdiff : (-(N / 2) * Real.log (2 * π * (R / N)) - R / (2 * (R / N))) -
      (-(N / 2) * Real.log (2 * π * v) - S / (2 * v)) =
      N / 2 * (x - 1 - Real.log x) + (S - R) / (2 * v) := by
    have hRN : R / N ≠ 0 := by positivity
    rw [Real.log_mul (by positivity) hRN, Real.log_mul (by positivity) hv.ne',
      Real.log_div hRN hv.ne']
    simp only [x]
    field_simp
    ring
  have hlog := Real.log_le_sub_one_of_pos hx
  have hSR : 0 ≤ (S - R) / (2 * v) := div_nonneg (by linarith) (by positivity)
  have hA : 0 ≤ N / 2 * (x - 1 - Real.log x) := mul_nonneg (by positivity) (by linarith)
  linarith

/-- **The likelihood is at most its profile maximum**: if `R > 0`, `R ≤ S(b)` and `v > 0`, then
`L(b, v) ≤ Lmax(R)`. -/
theorem gaussianLik_le_maxLik [Nonempty n] {X : Matrix n p ℝ} {y : n → ℝ} {b : p → ℝ} {R v : ℝ}
    (hR : 0 < R) (hS : R ≤ glsObjective X 1 y b) (hv : 0 < v) :
    gaussianLik X y b v ≤ maxLik (Fintype.card n) R := by
  have hN := Fintype.card_pos (α := n)
  have hNr : (0 : ℝ) < Fintype.card n := by exact_mod_cast hN
  have hmax : 0 < maxLik (Fintype.card n) R := by
    rw [maxLik]
    have : 0 < 2 * π * (R / Fintype.card n) := by positivity
    positivity
  rw [← Real.log_le_log_iff (gaussianLik_pos X y b hv) hmax, log_gaussianLik X y b hv,
    log_maxLik hN hR]
  exact profile_le hNr hR hS hv

/-- **The profile maximum is attained**: `L(b, S(b) / n) = Lmax(S(b))` for `S(b) > 0`. -/
theorem gaussianLik_eq_maxLik [Nonempty n] {X : Matrix n p ℝ} {y : n → ℝ} {b : p → ℝ}
    (hR : 0 < glsObjective X 1 y b) :
    gaussianLik X y b (glsObjective X 1 y b / Fintype.card n) =
      maxLik (Fintype.card n) (glsObjective X 1 y b) := by
  have hNr : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  rw [gaussianLik_eq X y b (div_pos hR hNr), maxLik]
  congr 2
  field_simp

end Likelihood

/-! ### The restricted least squares estimate -/

section Restricted

variable {n p q : Type*} [Fintype n] [Fintype p] [Fintype q] [DecidableEq n] [DecidableEq p]
  [DecidableEq q] {X : Matrix n p ℝ} {C : Matrix q p ℝ}

/-- The **restricted least squares estimate** under `C b = d`:
`b₀ = β̂ - (Xᵀ X)⁻¹ Cᵀ (C (Xᵀ X)⁻¹ Cᵀ)⁻¹ (C β̂ - d)`. -/
noncomputable def restrictedEstimate (X : Matrix n p ℝ) (C : Matrix q p ℝ) (d : q → ℝ)
    (y : n → ℝ) : p → ℝ :=
  glsEstimate X 1 y - ((Xᵀ * X)⁻¹ * Cᵀ * (C * (Xᵀ * X)⁻¹ * Cᵀ)⁻¹) *ᵥ
    (C *ᵥ glsEstimate X 1 y - d)

/-- **The restricted least squares estimate**: if `X` has full column rank and `C` full row rank,
then `b₀` satisfies `C b₀ = d`, minimizes `S(b) = ‖y - X b‖²` over `{b | C b = d}`, and
`S(b₀) = RSS + (C β̂ - d)ᵀ (C (Xᵀ X)⁻¹ Cᵀ)⁻¹ (C β̂ - d)`. -/
theorem restrictedEstimate_spec (hX : Function.Injective X.mulVec)
    (hC : Function.Injective Cᵀ.mulVec) (d : q → ℝ) (y : n → ℝ) :
    C *ᵥ restrictedEstimate X C d y = d ∧
      glsObjective X 1 y (restrictedEstimate X C d y) = residualSS X 1 y +
        (C *ᵥ glsEstimate X 1 y - d) ⬝ᵥ
          ((C * (Xᵀ * X)⁻¹ * Cᵀ)⁻¹ *ᵥ (C *ᵥ glsEstimate X 1 y - d)) ∧
      ∀ b, C *ᵥ b = d → glsObjective X 1 y (restrictedEstimate X C d y) ≤ glsObjective X 1 y b := by
  set G := Xᵀ * X
  set C₀ := G⁻¹
  set W := C * C₀ * Cᵀ
  set e := C *ᵥ glsEstimate X 1 y - d
  set A := C₀ * Cᵀ * W⁻¹
  have hGpd : G.PosDef := by
    have h := (posDef_transpose_mul_mul_iff (PosDef.one (n := n))).2 hX
    simpa using h
  have hC₀pd : C₀.PosDef := hGpd.inv
  have hWpd : W.PosDef := by
    have h := (posDef_transpose_mul_mul_iff hC₀pd).2 hC
    simpa using h
  have hGd : IsUnit G.det := (isUnit_iff_isUnit_det _).1 hGpd.isUnit
  have hWd : IsUnit W.det := (isUnit_iff_isUnit_det _).1 hWpd.isUnit
  have hC₀T : C₀ᵀ = C₀ := transpose_eq_of_posDef hC₀pd
  have hWiT : (W⁻¹)ᵀ = W⁻¹ := transpose_eq_of_posDef hWpd.inv
  have hobj : ∀ b, glsObjective X 1 y b = residualSS X 1 y +
      (b - glsEstimate X 1 y) ⬝ᵥ (G *ᵥ (b - glsEstimate X 1 y)) := by
    intro b
    have h := glsObjective_eq_add PosDef.one hX y b
    rw [inv_one, Matrix.mul_one] at h
    exact h
  have hCA : C * A = 1 := by
    simp only [A, ← Matrix.mul_assoc]
    exact mul_nonsing_inv _ hWd
  have hb₀ : restrictedEstimate X C d y - glsEstimate X 1 y = -(A *ᵥ e) := by
    rw [restrictedEstimate, sub_sub_cancel_left]
  have hcon : C *ᵥ restrictedEstimate X C d y = d := by
    rw [restrictedEstimate, mulVec_sub, mulVec_mulVec, hCA, one_mulVec, sub_sub_cancel]
  have hAGA : Aᵀ * G * A = W⁻¹ := by
    simp only [A, transpose_mul, hC₀T, hWiT, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc C₀ G, nonsing_inv_mul _ hGd, Matrix.one_mul,
      show C * (C₀ * (Cᵀ * W⁻¹)) = W * W⁻¹ by simp only [W, Matrix.mul_assoc],
      mul_nonsing_inv _ hWd, Matrix.mul_one]
  have hval : (restrictedEstimate X C d y - glsEstimate X 1 y) ⬝ᵥ
      (G *ᵥ (restrictedEstimate X C d y - glsEstimate X 1 y)) = e ⬝ᵥ (W⁻¹ *ᵥ e) := by
    rw [hb₀, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_mulVec_conj, hAGA]
  refine ⟨hcon, by rw [hobj, hval], fun b hb => ?_⟩
  rw [hobj, hobj]
  set δ := b - glsEstimate X 1 y
  set δ₀ := restrictedEstimate X C d y - glsEstimate X 1 y
  have hCδ : C *ᵥ (δ - δ₀) = 0 := by
    simp only [δ, δ₀, mulVec_sub, hb, hcon]
    abel
  have hGA : G * A = Cᵀ * W⁻¹ := by
    simp only [A, ← Matrix.mul_assoc, C₀]
    rw [mul_nonsing_inv _ hGd, Matrix.one_mul]
  have hGδ₀ : G *ᵥ δ₀ = -(Cᵀ *ᵥ (W⁻¹ *ᵥ e)) := by
    rw [hb₀, mulVec_neg, mulVec_mulVec, hGA, ← mulVec_mulVec]
  have hcross : (δ - δ₀) ⬝ᵥ (G *ᵥ δ₀) = 0 := by
    rw [hGδ₀, dotProduct_neg, ← mulVec_dotProduct_eq, hCδ, zero_dotProduct, neg_zero]
  have hGT : Gᵀ = G := by simp [G]
  have hsym : δ₀ ⬝ᵥ (G *ᵥ (δ - δ₀)) = (δ - δ₀) ⬝ᵥ (G *ᵥ δ₀) := by
    rw [dotProduct_comm, mulVec_dotProduct_eq, hGT]
  have hnn : 0 ≤ (δ - δ₀) ⬝ᵥ (G *ᵥ (δ - δ₀)) := by
    simpa using hGpd.posSemidef.dotProduct_mulVec_nonneg (δ - δ₀)
  have hexp : δ ⬝ᵥ (G *ᵥ δ) = δ₀ ⬝ᵥ (G *ᵥ δ₀) + 2 * ((δ - δ₀) ⬝ᵥ (G *ᵥ δ₀)) +
      (δ - δ₀) ⬝ᵥ (G *ᵥ (δ - δ₀)) := by
    have : δ = δ₀ + (δ - δ₀) := by abel
    conv_lhs => rw [this]
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym]
    ring
  rw [hexp, hcross]
  linarith

end Restricted

/-! ### The likelihood ratio -/

section Ratio

variable {n p q : Type*} [Fintype n] [Fintype p] [Fintype q] [DecidableEq n] [DecidableEq p]
  [DecidableEq q] {X : Matrix n p ℝ} {C : Matrix q p ℝ}

/-- **The likelihood ratio is a decreasing function of `F`**: if `X` has full column rank,
`C` full row rank with `q ≥ 1` rows, `n = p + m` with `m ≥ 1`, and `RSS > 0`, then the
unrestricted and restricted likelihoods are bounded by `Lmax(RSS)` and `Lmax(S(b₀))`, both
attained, and `Lmax(S(b₀)) / Lmax(RSS) = (√(1 + q F / m))⁻¹ⁿ`. -/
theorem maxLik_div_maxLik {m : ℕ} (hcard : Fintype.card n = Fintype.card p + m) (hm : 1 ≤ m)
    (hq : 1 ≤ Fintype.card q) (hX : Function.Injective X.mulVec)
    (hC : Function.Injective Cᵀ.mulVec) (d : q → ℝ) {y : n → ℝ} (hR : 0 < residualSS X 1 y) :
    (∀ b v, 0 < v → gaussianLik X y b v ≤ maxLik (Fintype.card n) (residualSS X 1 y)) ∧
      gaussianLik X y (glsEstimate X 1 y) (residualSS X 1 y / Fintype.card n) =
        maxLik (Fintype.card n) (residualSS X 1 y) ∧
      (∀ b v, 0 < v → C *ᵥ b = d → gaussianLik X y b v ≤
        maxLik (Fintype.card n) (glsObjective X 1 y (restrictedEstimate X C d y))) ∧
      gaussianLik X y (restrictedEstimate X C d y)
          (glsObjective X 1 y (restrictedEstimate X C d y) / Fintype.card n) =
        maxLik (Fintype.card n) (glsObjective X 1 y (restrictedEstimate X C d y)) ∧
      maxLik (Fintype.card n) (glsObjective X 1 y (restrictedEstimate X C d y)) /
          maxLik (Fintype.card n) (residualSS X 1 y) =
        (√(1 + Fintype.card q * fStat X 1 C d y / m))⁻¹ ^ Fintype.card n := by
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨hcon, hval, hmin⟩ := restrictedEstimate_spec hX hC d y
  have hle : ∀ b, residualSS X 1 y ≤ glsObjective X 1 y b :=
    fun b => (glsObjective_glsEstimate_le PosDef.one hX y b).1
  set S₀ := glsObjective X 1 y (restrictedEstimate X C d y)
  set R := residualSS X 1 y
  have hS₀ : 0 < S₀ := lt_of_lt_of_le hR (hle _)
  refine ⟨fun b v hv => gaussianLik_le_maxLik hR (hle b) hv, gaussianLik_eq_maxLik hR,
    fun b v hv hb => gaussianLik_le_maxLik hS₀ (hmin b hb) hv, gaussianLik_eq_maxLik hS₀, ?_⟩
  have hNr : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  have hqr : (0 : ℝ) < Fintype.card q := by exact_mod_cast hq
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnm : ((Fintype.card n : ℝ) - Fintype.card p) = m := by
    rw [hcard]
    push_cast
    ring
  have hF : 1 + Fintype.card q * fStat X 1 C d y / m = S₀ / R := by
    rw [fStat, residualMeanSquare, hnm, hval, inv_one, Matrix.mul_one,
      show residualSS X 1 y = R from rfl]
    have hR0 : R ≠ 0 := hR.ne'
    field_simp
  rw [hF, maxLik, maxLik]
  have h1 : 0 < 2 * π * (S₀ / Fintype.card n) := by positivity
  have h2 : 0 < 2 * π * (R / Fintype.card n) := by positivity
  rw [mul_div_mul_right _ _ (Real.exp_pos _).ne', ← div_pow]
  congr 1
  rw [inv_div_inv, ← Real.sqrt_div h2.le, ← Real.sqrt_inv]
  congr 1
  field_simp

/-- The likelihood ratio `(√(1 + q F / m))⁻¹ⁿ` is strictly decreasing in `F ≥ 0` for `n ≥ 1`:
rejecting for small likelihood ratio is rejecting for large `F`. -/
theorem strictAntiOn_likelihoodRatio {N q m : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    StrictAntiOn (fun F : ℝ => (√(1 + q * F / m))⁻¹ ^ N) (Set.Ici 0) := by
  intro F₁ hF₁ F₂ hF₂ h12
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hF₁' : (0 : ℝ) ≤ F₁ := hF₁
  have ha : 0 < 1 + q * F₁ / m := by positivity
  have hlt : 1 + q * F₁ / m < 1 + q * F₂ / m := by
    have : q * F₁ / m < q * F₂ / m := by
      apply div_lt_div_of_pos_right _ hmr
      exact mul_lt_mul_of_pos_left h12 hqr
    linarith
  have hs : √(1 + q * F₁ / m) < √(1 + q * F₂ / m) := Real.sqrt_lt_sqrt ha.le hlt
  have hs₁ : 0 < √(1 + q * F₁ / m) := Real.sqrt_pos.2 ha
  have hinv : (√(1 + q * F₂ / m))⁻¹ < (√(1 + q * F₁ / m))⁻¹ := inv_strictAnti₀ hs₁ hs
  exact pow_lt_pow_left₀ hinv (by positivity) (by omega)

end Ratio

end NetworkMetaAnalysis

end CausalInference
