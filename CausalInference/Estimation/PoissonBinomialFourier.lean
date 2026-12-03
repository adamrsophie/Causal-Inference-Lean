/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.AggregateCountBinomial
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The discrete Fourier form of the Poisson binomial mass function

Let `K` count the successes of `n` independent trials with success probabilities `pₘ`, and let
`C = exp(2πi / (n + 1))`. The generating polynomial `∏ₘ (pₘ z + 1 - pₘ)` has degree at most `n`,
so its coefficients are recovered from its values at the powers of `C` by the orthogonality of
the roots of unity. This gives the closed form

`P(K = k) = (1 / (n + 1)) ∑_{l = 0}^{n} C^{-lk} ∏ₘ (1 + (C^l - 1) pₘ)`,

an identity in `ℂ` whose value is real. The terms of index `l` and `n + 1 - l` are complex
conjugate, which halves the sum.

## Main definitions

* `fourierRoot n`: the root of unity `exp(2πi / (n + 1))`.
* `complexGenFun q z`: the generating function `∏ₘ (1 + (z - 1) pₘ)` at a complex point.
* `fourierTerm q k l`: the term `C^{-lk} ∏ₘ (1 + (C^l - 1) pₘ)`.

## Main results

* `sum_fourierRoot_pow_mul_inv`, `coeff_eq_sum_fourierRoot`: orthogonality and the inversion of
  the discrete Fourier transform for polynomials of degree at most `n`.
* `poissonBinomial_real_singleton_eq_sum_fourierRoot`: the closed form of the mass function.
* `re_im_sum_fourierRoot`, `poissonBinomial_real_singleton_eq_sum_re`: the sum is real.
* `fourierTerm_sub`, `sum_range_eq_of_reflect`, `poissonBinomial_real_singleton_eq_half_sum`,
  `im_fourierTerm_middle`: the conjugate symmetry and the half sum form.
* `sum_range_poissonBinomial_real`, `poissonBinomial_cons_real_singleton`,
  `sum_Ico_poissonBinomial_real`: total mass, the recursion in the number of trials and the
  tail sums.

## References

* M. Fernández and S. Williams, *Closed-Form Expression for the Poisson-Binomial Probability
  Density Function*, IEEE Transactions on Aerospace and Electronic Systems 46 (2010), 803-817.
-/

@[expose] public section

open Polynomial Complex
open scoped unitInterval

namespace CausalInference

namespace PoissonBinomial

open NetworkMetaRegression

/-! ### Orthogonality of the roots of unity -/

/-- The root of unity `C = exp(2πi / (n + 1))` of the discrete Fourier transform of length
`n + 1`. -/
noncomputable def fourierRoot (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n + 1))

theorem isPrimitiveRoot_fourierRoot (n : ℕ) : IsPrimitiveRoot (fourierRoot n) (n + 1) := by
  have h := Complex.isPrimitiveRoot_exp (n + 1) n.succ_ne_zero
  simpa [fourierRoot] using h

theorem fourierRoot_ne_zero (n : ℕ) : fourierRoot n ≠ 0 := by
  unfold fourierRoot; exact Complex.exp_ne_zero _

/-- **Orthogonality of the roots of unity**: for `j, k ≤ n`,
`∑_{l ≤ n} C^{lj} C^{-lk} = (n + 1) [j = k]`. -/
theorem sum_fourierRoot_pow_mul_inv {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) :
    ∑ l ∈ Finset.range (n + 1), (fourierRoot n ^ l) ^ j * (fourierRoot n ^ (l * k))⁻¹ =
      if j = k then (n + 1 : ℂ) else 0 := by
  set ω := fourierRoot n
  have hω := isPrimitiveRoot_fourierRoot n
  have h0 := fourierRoot_ne_zero n
  set ζ := ω ^ j * (ω ^ k)⁻¹ with hζ
  have hterm : ∀ l, (ω ^ l) ^ j * (ω ^ (l * k))⁻¹ = ζ ^ l := fun l => by
    rw [hζ, mul_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm j l, mul_comm k l]
  simp only [hterm]
  split_ifs with hjk
  · subst hjk
    have : ζ = 1 := by rw [hζ]; exact mul_inv_cancel₀ (pow_ne_zero _ h0)
    simp [this]
  · have hζ1 : ζ ≠ 1 := by
      intro h
      apply hjk
      have : ω ^ j = ω ^ k := by
        rw [hζ, mul_inv_eq_one₀ (pow_ne_zero _ h0)] at h; exact h
      exact hω.pow_inj (Nat.lt_succ_of_le hj) (Nat.lt_succ_of_le hk) this
    have hpow : ζ ^ (n + 1) = 1 := by
      rw [hζ, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm j, mul_comm k, pow_mul, pow_mul,
        hω.pow_eq_one]
      simp
    have h := geom_sum_mul ζ (n + 1)
    rw [hpow, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hζ1)

/-- **Inversion of the discrete Fourier transform for a polynomial**: a complex polynomial of
degree at most `n` has `k`-th coefficient `(1 / (n + 1)) ∑_{l ≤ n} C^{-lk} f(C^l)` for every
`k ≤ n`. -/
theorem coeff_eq_sum_fourierRoot {f : ℂ[X]} {n : ℕ} (hf : f.natDegree ≤ n) {k : ℕ}
    (hk : k ≤ n) :
    f.coeff k = 1 / (n + 1) * ∑ l ∈ Finset.range (n + 1),
      (fourierRoot n ^ (l * k))⁻¹ * f.eval (fourierRoot n ^ l) := by
  have hev : ∀ l, f.eval (fourierRoot n ^ l) =
      ∑ j ∈ Finset.range (n + 1), f.coeff j * (fourierRoot n ^ l) ^ j := fun l =>
    eval_eq_sum_range' (Nat.lt_succ_of_le hf) _
  have hsum : ∑ l ∈ Finset.range (n + 1),
      (fourierRoot n ^ (l * k))⁻¹ * f.eval (fourierRoot n ^ l) = (n + 1) * f.coeff k := by
    simp only [hev, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        (fourierRoot n ^ (l * k))⁻¹ * (f.coeff j * (fourierRoot n ^ l) ^ j) =
        f.coeff j * if j = k then (n + 1 : ℂ) else 0 := fun j hj => by
      rw [← sum_fourierRoot_pow_mul_inv (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hk,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [Finset.sum_congr rfl this]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_of_le hk,
      ite_true]
    ring
  rw [hsum]
  field_simp


/-! ### The closed form of the mass function -/

variable {n : ℕ}

/-- The **generating function at a complex point**, `r(z) = ∏ₘ (1 + (z - 1) pₘ)`, the
generating polynomial `∏ₘ (pₘ z + 1 - pₘ)` of the Poisson binomial law evaluated at `z ∈ ℂ`. -/
noncomputable def complexGenFun (q : Fin n → I) (z : ℂ) : ℂ := ∏ m, (1 + (z - 1) * (q m : ℂ))

/-- The generating polynomial with complex coefficients. -/
noncomputable def complexGenPoly (q : Fin n → I) : ℂ[X] :=
  (poissonBinomialPoly q).map Complex.ofRealHom

theorem coeff_complexGenPoly (q : Fin n → I) (k : ℕ) :
    (complexGenPoly q).coeff k = ((poissonBinomialPoly q).coeff k : ℂ) := by
  simp [complexGenPoly, coeff_map]

theorem natDegree_complexGenPoly_le (q : Fin n → I) : (complexGenPoly q).natDegree ≤ n :=
  (natDegree_map_le).trans (natDegree_poissonBinomialPoly_le q)

theorem eval_complexGenPoly (q : Fin n → I) (z : ℂ) :
    (complexGenPoly q).eval z = complexGenFun q z := by
  simp only [complexGenPoly, poissonBinomialPoly, Polynomial.map_prod, eval_prod, complexGenFun,
    bernoulliGenPoly, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, eval_add, eval_mul,
    eval_C, eval_X, Complex.ofRealHom_eq_coe, Complex.ofReal_sub, Complex.ofReal_one]
  exact Finset.prod_congr rfl fun m _ => by ring

/-- **The closed form of Fernández and Williams (2010)**, their equation (5): for `k ≤ n` the
Poisson binomial law with success probabilities `p₁, …, pₙ` puts on `k` the mass
`P(K = k) = (1 / (n + 1)) ∑_{l = 0}^{n} C^{-lk} ∏_{m = 1}^{n} (1 + (C^l - 1) pₘ)`,
`C = exp(2πi / (n + 1))`. -/
theorem poissonBinomial_real_singleton_eq_sum_fourierRoot (q : Fin n → I) {k : ℕ} (hk : k ≤ n) :
    ((poissonBinomial q).real {k} : ℂ) = 1 / (n + 1) * ∑ l ∈ Finset.range (n + 1),
      (fourierRoot n ^ (l * k))⁻¹ * complexGenFun q (fourierRoot n ^ l) := by
  rw [(measureReal_poissonBinomial_singleton q k).1, ← coeff_complexGenPoly,
    coeff_eq_sum_fourierRoot (natDegree_complexGenPoly_le q) hk]
  simp only [eval_complexGenPoly]

/-- **The Fourier sum is real**: its imaginary part vanishes and its real part is the mass. -/
theorem re_im_sum_fourierRoot (q : Fin n → I) {k : ℕ} (hk : k ≤ n) :
    (1 / (n + 1) * ∑ l ∈ Finset.range (n + 1),
      (fourierRoot n ^ (l * k))⁻¹ * complexGenFun q (fourierRoot n ^ l)).re =
        (poissonBinomial q).real {k} ∧
    (1 / (n + 1) * ∑ l ∈ Finset.range (n + 1),
      (fourierRoot n ^ (l * k))⁻¹ * complexGenFun q (fourierRoot n ^ l)).im = 0 := by
  rw [← poissonBinomial_real_singleton_eq_sum_fourierRoot q hk]
  simp

/-! ### Conjugate symmetry and the real form -/

theorem conj_fourierRoot (n : ℕ) : (starRingEnd ℂ) (fourierRoot n) = (fourierRoot n)⁻¹ := by
  unfold fourierRoot
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_add,
    map_natCast, map_one]
  ring

/-- `C^{n + 1 - l}` is the complex conjugate of `C^l` for `l ≤ n + 1`. -/
theorem fourierRoot_pow_sub (n : ℕ) {l : ℕ} (hl : l ≤ n + 1) :
    fourierRoot n ^ (n + 1 - l) = (starRingEnd ℂ) (fourierRoot n ^ l) := by
  have h0 := fourierRoot_ne_zero n
  have h1 : fourierRoot n ^ (n + 1) = 1 := (isPrimitiveRoot_fourierRoot n).pow_eq_one
  rw [map_pow, conj_fourierRoot, inv_pow]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_add, Nat.sub_add_cancel hl, h1]

theorem complexGenFun_conj (q : Fin n → I) (z : ℂ) :
    complexGenFun q ((starRingEnd ℂ) z) = (starRingEnd ℂ) (complexGenFun q z) := by
  simp [complexGenFun, map_prod]

/-- **Conjugate symmetry of the transformed sequence** (Fernández and Williams 2010, Section III):
`r(n + 1 - l) = conj r(l)` for `r(l) = ∏ₘ (1 + (C^l - 1) pₘ)`; the real part is even and the
imaginary part odd, so half of the terms determine the sum. -/
theorem complexGenFun_fourierRoot_pow_sub (q : Fin n → I) {l : ℕ} (hl : l ≤ n + 1) :
    complexGenFun q (fourierRoot n ^ (n + 1 - l)) =
      (starRingEnd ℂ) (complexGenFun q (fourierRoot n ^ l)) := by
  rw [fourierRoot_pow_sub n hl, complexGenFun_conj]

/-- The `l`-th term `C^{-lk} r(l)` of the Fourier sum for the mass at `k`. -/
noncomputable def fourierTerm (q : Fin n → I) (k l : ℕ) : ℂ :=
  (fourierRoot n ^ (l * k))⁻¹ * complexGenFun q (fourierRoot n ^ l)

theorem fourierTerm_sub (q : Fin n → I) (k : ℕ) {l : ℕ} (hl : l ≤ n + 1) :
    fourierTerm q k (n + 1 - l) = (starRingEnd ℂ) (fourierTerm q k l) := by
  unfold fourierTerm
  rw [complexGenFun_fourierRoot_pow_sub q hl, pow_mul, fourierRoot_pow_sub n hl, ← map_pow,
    ← pow_mul, map_mul, map_inv₀]

theorem fourierTerm_zero (q : Fin n → I) (k : ℕ) : fourierTerm q k 0 = 1 := by
  simp [fourierTerm, complexGenFun]

/-- **The real form**: `P(K = k) = (1 / (n + 1)) ∑_{l = 0}^{n} Re(C^{-lk} r(l))`. -/
theorem poissonBinomial_real_singleton_eq_sum_re (q : Fin n → I) {k : ℕ} (hk : k ≤ n) :
    (poissonBinomial q).real {k} =
      1 / (n + 1) * ∑ l ∈ Finset.range (n + 1), (fourierTerm q k l).re := by
  have h := congrArg Complex.re (poissonBinomial_real_singleton_eq_sum_fourierRoot q hk)
  rw [Complex.ofReal_re] at h
  rw [h, ← Complex.re_sum]
  simp only [fourierTerm]
  have : (1 / ((n : ℂ) + 1)) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.re_ofReal_mul]

/-- A sum over `0, …, n` of a sequence with `g(n + 1 - l) = g(l)` for `1 ≤ l ≤ n` is the
first term plus twice the first half, plus the middle term when `n` is odd. -/
theorem sum_range_eq_of_reflect (g : ℕ → ℝ) {n : ℕ}
    (hg : ∀ l, 1 ≤ l → l ≤ n → g (n + 1 - l) = g l) :
    ∑ l ∈ Finset.range (n + 1), g l =
      g 0 + 2 * ∑ l ∈ Finset.Icc 1 (n / 2), g l + if n % 2 = 1 then g (n / 2 + 1) else 0 := by
  have hrefl : ∀ a b, n + 2 - b = a → a ≤ b → b ≤ n + 1 → 1 ≤ a →
      ∑ l ∈ Finset.Ico b (n + 1), g l = ∑ l ∈ Finset.Ico 1 a, g l := by
    intro a b hab hle hb ha
    refine Finset.sum_nbij' (fun l => n + 1 - l) (fun l => n + 1 - l) ?_ ?_ ?_ ?_ ?_
    · intro l hl; simp only [Finset.mem_Ico] at hl ⊢; omega
    · intro l hl; simp only [Finset.mem_Ico] at hl ⊢; omega
    · intro l hl; simp only [Finset.mem_Ico] at hl; omega
    · intro l hl; simp only [Finset.mem_Ico] at hl; omega
    · intro l hl
      rw [Finset.mem_Ico] at hl
      exact (hg l (by omega) (by omega)).symm
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ 2 * m + 1),
      hrefl (m + 1) (m + 1) (by omega) le_rfl (by omega) (by omega),
      show 2 * m / 2 = m by omega, ← Finset.Ico_add_one_right_eq_Icc]
    simp only [show ¬ (2 * m % 2 = 1) by omega, ↓reduceIte]
    ring
  · rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ 2 * m + 1 + 1),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : m + 1 < 2 * m + 1 + 1),
      hrefl (m + 1) (m + 2) (by omega) (by omega) (by omega) (by omega),
      show (2 * m + 1) / 2 = m by omega, ← Finset.Ico_add_one_right_eq_Icc]
    simp only [show (2 * m + 1) % 2 = 1 by omega, ↓reduceIte]
    ring


/-- **The real form with the symmetric half sum** (the computation of only half of the terms
suggested by Fernández and Williams 2010, Section III): `(n + 1) P(K = k)` is `1` plus twice the
sum of `Re(C^{-lk} r(l))` over `1 ≤ l ≤ ⌊n/2⌋`, plus the middle term `l = (n + 1)/2` when `n` is
odd. -/
theorem poissonBinomial_real_singleton_eq_half_sum (q : Fin n → I) {k : ℕ} (hk : k ≤ n) :
    (poissonBinomial q).real {k} = 1 / (n + 1) * (1 + 2 * ∑ l ∈ Finset.Icc 1 (n / 2),
      (fourierTerm q k l).re + if n % 2 = 1 then (fourierTerm q k (n / 2 + 1)).re else 0) := by
  rw [poissonBinomial_real_singleton_eq_sum_re q hk,
    sum_range_eq_of_reflect (fun l => (fourierTerm q k l).re) fun l _ hl => by
      simp only [fourierTerm_sub q k (by omega : l ≤ n + 1), Complex.conj_re],
    fourierTerm_zero, Complex.one_re]

/-- The middle term of the half sum is real. -/
theorem im_fourierTerm_middle (q : Fin n → I) (k : ℕ) (hn : n % 2 = 1) :
    (fourierTerm q k (n / 2 + 1)).im = 0 := by
  have h := fourierTerm_sub q k (by omega : n / 2 + 1 ≤ n + 1)
  rw [show n + 1 - (n / 2 + 1) = n / 2 + 1 by omega] at h
  have := congrArg Complex.im h
  rw [Complex.conj_im] at this
  linarith

/-! ### Total mass, recursion and the tail -/

/-- The masses on `0, …, n` add up to one. -/
theorem sum_range_poissonBinomial_real (q : Fin n → I) :
    ∑ k ∈ Finset.range (n + 1), (poissonBinomial q).real {k} = 1 := by
  have h := eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_poissonBinomialPoly_le q)) (1 : ℝ)
  simp only [one_pow, mul_one] at h
  rw [Finset.sum_congr rfl fun k _ => (measureReal_poissonBinomial_singleton q k).1, ← h]
  simp [poissonBinomialPoly, eval_prod, bernoulliGenPoly]

/-- **The recursion in the number of trials**: adding a trial with success probability `a` in
front, `P_{n+1}(0) = (1 - a) P_n(0)` and `P_{n+1}(k + 1) = (1 - a) P_n(k + 1) + a P_n(k)`. -/
theorem poissonBinomial_cons_real_singleton (a : I) (q : Fin n → I) (k : ℕ) :
    (poissonBinomial (Fin.cons a q : Fin (n + 1) → I)).real {0} =
        (1 - a) * (poissonBinomial q).real {0} ∧
      (poissonBinomial (Fin.cons a q : Fin (n + 1) → I)).real {k + 1} =
        (1 - a) * (poissonBinomial q).real {k + 1} + a * (poissonBinomial q).real {k} := by
  simp only [(measureReal_poissonBinomial_singleton _ _).1]
  have hpoly : poissonBinomialPoly (Fin.cons a q : Fin (n + 1) → I) =
      C (a : ℝ) * (X * poissonBinomialPoly q) + C (1 - (a : ℝ)) * poissonBinomialPoly q := by
    rw [poissonBinomialPoly, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [poissonBinomialPoly, bernoulliGenPoly]
    ring
  rw [hpoly]
  simp only [coeff_add, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero]
  constructor <;> ring

/-- **The tail and the mass** (Fernández and Williams 2010, equations (8), (9), (49) and (50)):
`Q(m) = ∑_{t = m}^{n} P(t) = 1 - ∑_{t < m} P(t)`, and `P(m) = Q(m) - Q(m + 1)`. -/
theorem sum_Ico_poissonBinomial_real (q : Fin n → I) {m : ℕ} (hm : m ≤ n + 1) :
    ∑ t ∈ Finset.Ico m (n + 1), (poissonBinomial q).real {t} =
        1 - ∑ t ∈ Finset.range m, (poissonBinomial q).real {t} ∧
      (m ≤ n → (poissonBinomial q).real {m} =
        ∑ t ∈ Finset.Ico m (n + 1), (poissonBinomial q).real {t} -
          ∑ t ∈ Finset.Ico (m + 1) (n + 1), (poissonBinomial q).real {t}) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [← sum_range_poissonBinomial_real q, Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le m) hm]
    ring
  · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    ring

end PoissonBinomial

end CausalInference
