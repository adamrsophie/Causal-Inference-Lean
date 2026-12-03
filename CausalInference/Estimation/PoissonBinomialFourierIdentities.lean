/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialFourier
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Consequences of the Fourier form of the Poisson binomial law

Identities that follow from the discrete Fourier form of the Poisson binomial mass function.

* **Tails.** `P(K ≥ m) = 1 - m / (n + 1) - (1 / (n + 1)) ∑_{l = 1}^{n} (1 - C^{-lm}) /
  (1 - C^{-l}) r(C^l)` (`sum_Ico_poissonBinomial_real_eq_fourier`).
* **Binomial coefficients and cosine powers** (`choose_eq_sum_exp`, `choose_eq_sum_cos`,
  `cos_pow_eq_sum`), and the binomial mass in Fourier form
  (`choose_mul_pow_eq_sum_fourierRoot`).
* **Moments.** With `r(x) = ∏ₘ (pₘ exp(2πix / (n + 1)) + 1 - pₘ)`, the moments are
  `E[K^L] = ((n + 1) / (2πi))^L r^{(L)}(0)` (`sum_pow_mul_poissonBinomial_real_eq`). The
  expression printed as equation (27) of Fernández and Williams (2010) carries the factor
  `(n + 1)^{L - 1}` in place of `(n + 1)^L`; it equals `E[K^L] / (n + 1)`
  (`printed_moment_eq`) and differs from `E[K^L]` whenever `n ≥ 1` and `E[K^L] ≠ 0`
  (`printed_moment_ne`). The moments through the geometric kernel `u`
  (`sum_pow_mul_poissonBinomial_real_eq_geomKernel`) and its first derivative
  (`deriv_geomKernel`).
* **The factored polynomial.** `∏ₖ (pₖ z + 1 - pₖ) = (∏ₖ pₖ) ∏ₖ (z - sₖ)` with
  `sₖ = -(1 - pₖ) / pₖ`, and `P(K = n) = ∏ₖ pₖ`.
* **Additional trials.** One or two added trials with success probability `c`, and the recovery
  of `c` from the tail probability by the quadratic formula.

## Main definitions

* `fourierFreq n`, `circleGenFun q`, `geomKernel n`.

## Main results

* `sum_Ico_poissonBinomial_real_eq_fourier`.
* `choose_eq_sum_exp`, `choose_eq_sum_cos`, `cos_pow_eq_sum`,
  `choose_mul_pow_eq_sum_fourierRoot`.
* `sum_pow_mul_poissonBinomial_real_eq`, `printed_moment_eq`, `printed_moment_ne`,
  `sum_pow_mul_poissonBinomial_real_eq_geomKernel`, `deriv_geomKernel`.
* `poissonBinomialPoly_eq_prod_X_sub`, `poissonBinomial_real_singleton_self`.
* `tail_cons`, `tail_cons_cons`, `eq_root_of_tail_cons_cons`.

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

variable {n : ℕ}

/-! ### The tail -/

theorem fourierRoot_pow_ne_one {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) : fourierRoot n ^ l ≠ 1 :=
  (isPrimitiveRoot_fourierRoot n).pow_ne_one_of_pos_of_lt (by omega) (by omega)

/-- **The tail in closed form** (Fernández and Williams 2010, equation (11)): for `m ≤ n + 1`,
`Q(m) = ∑_{t = m}^{n} P(t) = 1 - m / (n + 1) - (1 / (n + 1)) ∑_{l = 1}^{n}
((1 - C^{-lm}) / (1 - C^{-l})) r(l)`, with `r(l) = ∏ₘ (1 + (C^l - 1) pₘ)`. -/
theorem sum_Ico_poissonBinomial_real_eq_fourier (q : Fin n → I) {m : ℕ} (hm : m ≤ n + 1) :
    ((∑ t ∈ Finset.Ico m (n + 1), (poissonBinomial q).real {t} : ℝ) : ℂ) =
      1 - m / (n + 1) - 1 / (n + 1) * ∑ l ∈ Finset.Icc 1 n,
        (1 - (fourierRoot n ^ (l * m))⁻¹) / (1 - (fourierRoot n ^ l)⁻¹) *
          complexGenFun q (fourierRoot n ^ l) := by
  rw [(sum_Ico_poissonBinomial_real q hm).1]
  push_cast
  have hhead : ∑ t ∈ Finset.range m, ((poissonBinomial q).real {t} : ℂ) =
      1 / (n + 1) * ∑ l ∈ Finset.range (n + 1),
        (∑ t ∈ Finset.range m, (fourierRoot n ^ (l * t))⁻¹) *
          complexGenFun q (fourierRoot n ^ l) := by
    rw [Finset.sum_congr rfl fun t ht => poissonBinomial_real_singleton_eq_sum_fourierRoot q
      (by have := Finset.mem_range.1 ht; omega), ← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.sum_mul]
  rw [hhead, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Finset.Ico_add_one_right_eq_Icc]
  have hl : ∀ l ∈ Finset.Icc 1 n, (∑ t ∈ Finset.range m, (fourierRoot n ^ (l * t))⁻¹) =
      (1 - (fourierRoot n ^ (l * m))⁻¹) / (1 - (fourierRoot n ^ l)⁻¹) := fun l hl => by
    rw [Finset.mem_Icc] at hl
    have hx : (fourierRoot n ^ l)⁻¹ ≠ 1 := by
      rw [ne_eq, inv_eq_one]; exact fourierRoot_pow_ne_one hl.1 hl.2
    have e : ∀ t, (fourierRoot n ^ (l * t))⁻¹ = ((fourierRoot n ^ l)⁻¹) ^ t := fun t => by
      rw [pow_mul, inv_pow]
    simp only [e]
    rw [geom_sum_eq hx, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hsum : ∑ l ∈ Finset.Icc 1 n, (∑ t ∈ Finset.range m, (fourierRoot n ^ (l * t))⁻¹) *
      complexGenFun q (fourierRoot n ^ l) = ∑ l ∈ Finset.Icc 1 n,
        (1 - (fourierRoot n ^ (l * m))⁻¹) / (1 - (fourierRoot n ^ l)⁻¹) *
          complexGenFun q (fourierRoot n ^ l) :=
    Finset.sum_congr rfl fun l h => by rw [hl l h]
  have h0 : (∑ t ∈ Finset.range m, (fourierRoot n ^ (0 * t))⁻¹) *
      complexGenFun q (fourierRoot n ^ 0) = m := by
    simp [complexGenFun]
  rw [hsum, h0]
  ring

/-! ### Trigonometric identities for binomial coefficients -/

theorem fourierRoot_pow_eq_exp (N l : ℕ) :
    fourierRoot N ^ l = cexp (2 * ((Real.pi * l / (N + 1) : ℝ) : ℂ) * Complex.I) := by
  rw [fourierRoot, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem exp_two_mul_add_one (θ : ℝ) :
    cexp (2 * (θ : ℂ) * Complex.I) + 1 = 2 * (Real.cos θ : ℂ) * cexp ((θ : ℂ) * Complex.I) := by
  rw [Complex.ofReal_cos, Complex.cos, mul_div_cancel₀ _ two_ne_zero, add_mul,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  · congr 1; ring
  · rw [show -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]

/-- The `l`-th term of the Fourier sum of the binomial coefficients `(N choose m)`:
`C^{-lm} (C^l + 1)^N = 2^N cos^N(πl/(N + 1)) exp(iπl(N - 2m)/(N + 1))`. -/
theorem fourierRoot_term_binomial (N m l : ℕ) :
    (fourierRoot N ^ (l * m))⁻¹ * (fourierRoot N ^ l + 1) ^ N =
      2 ^ N * (Real.cos (Real.pi * l / (N + 1)) : ℂ) ^ N *
        cexp (((Real.pi * l * (N - 2 * m) / (N + 1) : ℝ) : ℂ) * Complex.I) := by
  set θ : ℝ := Real.pi * l / (N + 1)
  rw [mul_comm l m, pow_mul', fourierRoot_pow_eq_exp, exp_two_mul_add_one, ← Complex.exp_nat_mul,
    ← Complex.exp_neg, mul_pow, mul_pow, ← Complex.exp_nat_mul]
  have hsplit : cexp (((Real.pi * l * (N - 2 * m) / (N + 1) : ℝ) : ℂ) * Complex.I) =
      cexp (N * ((θ : ℂ) * Complex.I)) * cexp (-(m * (2 * (θ : ℂ) * Complex.I))) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [θ]
    push_cast
    ring
  rw [hsplit]
  ring

/-- **The binomial coefficient as a Fourier sum** (Fernández and Williams 2010, equation (14)):
for `m ≤ N`, `(N choose m) = (2^N / (N + 1)) ∑_{l = 0}^{N} exp(iπl(N - 2m)/(N + 1))
cos^N(πl/(N + 1))`. -/
theorem choose_eq_sum_exp {N m : ℕ} (hm : m ≤ N) :
    (N.choose m : ℂ) = 2 ^ N / (N + 1) * ∑ l ∈ Finset.range (N + 1),
      cexp (((Real.pi * l * (N - 2 * m) / (N + 1) : ℝ) : ℂ) * Complex.I) *
        (Real.cos (Real.pi * l / (N + 1)) : ℂ) ^ N := by
  have hdeg : ((X + 1 : ℂ[X]) ^ N).natDegree ≤ N := by
    refine (natDegree_pow_le).trans ?_
    have : (X + 1 : ℂ[X]).natDegree = 1 := by
      rw [← C_1]; exact natDegree_X_add_C _
    rw [this, mul_one]
  rw [← coeff_X_add_one_pow ℂ N m, coeff_eq_sum_fourierRoot hdeg hm]
  simp only [eval_pow, eval_add, eval_X, eval_one, fourierRoot_term_binomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **The real form of the Fourier sum of the binomial coefficients** (Fernández and Williams
2010, equation (16)): for `m ≤ N`, `(N choose m) = (2^N / (N + 1)) ∑_{l = 0}^{N}
cos(πl(N - 2m)/(N + 1)) cos^N(πl/(N + 1))`. -/
theorem choose_eq_sum_cos {N m : ℕ} (hm : m ≤ N) :
    (N.choose m : ℝ) = 2 ^ N / (N + 1) * ∑ l ∈ Finset.range (N + 1),
      Real.cos (Real.pi * l * (N - 2 * m) / (N + 1)) * Real.cos (Real.pi * l / (N + 1)) ^ N := by
  have h := congrArg Complex.re (choose_eq_sum_exp hm)
  rw [Complex.natCast_re] at h
  rw [h]
  have e : (2 : ℂ) ^ N / ((N : ℂ) + 1) = ((2 ^ N / (N + 1) : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- **The power of a cosine** (Fernández and Williams 2010, equation (19)):
`cos^N φ = 2^{-N} ∑_{m = 0}^{N} cos(φ(N - 2m)) (N choose m)` for every real `φ`. -/
theorem cos_pow_eq_sum (φ : ℝ) (N : ℕ) :
    Real.cos φ ^ N = 1 / 2 ^ N * ∑ m ∈ Finset.range (N + 1),
      Real.cos (φ * (N - 2 * m)) * N.choose m := by
  have h : ((2 * Real.cos φ : ℝ) : ℂ) ^ N = ∑ m ∈ Finset.range (N + 1),
      cexp (((φ * (2 * m - N) : ℝ) : ℂ) * Complex.I) * ((N.choose m : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_ofNat, Complex.cos,
      mul_div_cancel₀ _ two_ne_zero, add_pow]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, Complex.ofReal_natCast]
    congr 2
    rw [Nat.cast_sub hmN]
    push_cast
    ring
  have hre := congrArg Complex.re h
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.re_sum] at hre
  have hterm : ∀ m ∈ Finset.range (N + 1), (cexp (((φ * (2 * m - N) : ℝ) : ℂ) * Complex.I) *
      ((N.choose m : ℝ) : ℂ)).re = Real.cos (φ * (N - 2 * m)) * N.choose m := fun m _ => by
    rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, ← Real.cos_neg]
    ring_nf
  rw [Finset.sum_congr rfl hterm, mul_pow] at hre
  rw [← hre]
  field_simp

/-! ### Moments from derivatives of the transformed generating function -/

/-- The frequency `c = 2πi / (n + 1)`. -/
noncomputable def fourierFreq (n : ℕ) : ℂ := 2 * Real.pi * Complex.I / (n + 1)

theorem fourierFreq_ne_zero (n : ℕ) : fourierFreq n ≠ 0 := by
  unfold fourierFreq
  have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  simp [this, Real.pi_ne_zero]

/-- The generating function along the unit circle as a function of a complex variable,
`r(x) = ∏ₘ (pₘ exp(2πix / (n + 1)) + 1 - pₘ)`, the function whose derivatives at `0` Fernández and
Williams (2010, Section VI) use for the moments. -/
noncomputable def circleGenFun (q : Fin n → I) (x : ℂ) : ℂ :=
  complexGenFun q (cexp (fourierFreq n * x))

theorem circleGenFun_eq_sum (q : Fin n → I) (x : ℂ) :
    circleGenFun q x = ∑ k ∈ Finset.range (n + 1),
      ((poissonBinomial q).real {k} : ℂ) * cexp (fourierFreq n * k * x) := by
  rw [circleGenFun, ← eval_complexGenPoly,
    eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_complexGenPoly_le q))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_complexGenPoly, ← (measureReal_poissonBinomial_singleton q k).1,
    ← Complex.exp_nat_mul]
  ring_nf

/-- The `L`-th derivative at `x` of a finite sum of exponentials `∑ₖ aₖ exp(bₖ x)`. -/
theorem iteratedDeriv_sum_exp (s : Finset ℕ) (a b : ℕ → ℂ) (L : ℕ) (x : ℂ) :
    iteratedDeriv L (fun y => ∑ k ∈ s, a k * cexp (b k * y)) x =
      ∑ k ∈ s, a k * b k ^ L * cexp (b k * x) := by
  rw [iteratedDeriv_fun_sum fun k _ => by fun_prop]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]
  ring

/-- `r^{(L)}(0) = ∑ₖ P(K = k) (2πik / (n + 1))^L`. -/
theorem iteratedDeriv_circleGenFun_zero (q : Fin n → I) (L : ℕ) :
    iteratedDeriv L (circleGenFun q) 0 = ∑ k ∈ Finset.range (n + 1),
      ((poissonBinomial q).real {k} : ℂ) * (fourierFreq n * k) ^ L := by
  have : circleGenFun q = fun y => ∑ k ∈ Finset.range (n + 1),
      ((poissonBinomial q).real {k} : ℂ) * cexp (fourierFreq n * k * y) :=
    funext (circleGenFun_eq_sum q)
  rw [this, iteratedDeriv_sum_exp]
  simp

/-- **The moments from the derivatives at zero**, the corrected form of equations (26) and (27)
of Fernández and Williams (2010): `∑ₖ k^L P(K = k) = ((n + 1) / (2πi))^L r^{(L)}(0)`. -/
theorem sum_pow_mul_poissonBinomial_real_eq (q : Fin n → I) (L : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ L * (poissonBinomial q).real {k} : ℝ) : ℂ) =
      (1 / fourierFreq n) ^ L * iteratedDeriv L (circleGenFun q) 0 := by
  rw [iteratedDeriv_circleGenFun_zero, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : fourierFreq n ^ L ≠ 0 := pow_ne_zero L (fourierFreq_ne_zero n)
  rw [mul_pow, one_div, inv_pow]
  field_simp

/-- **The printed moment formula is off by the factor `n + 1`**: the expression
`(n + 1)^{L - 1} / (2πi)^L r^{(L)}(0)` of equation (27) of Fernández and Williams (2010) equals
`(∑ₖ k^L P(K = k)) / (n + 1)`, not the moment itself. -/
theorem printed_moment_eq (q : Fin n → I) {L : ℕ} (hL : 1 ≤ L) :
    ((n : ℂ) + 1) ^ (L - 1) / (2 * Real.pi * Complex.I) ^ L *
        iteratedDeriv L (circleGenFun q) 0 =
      ((∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ L * (poissonBinomial q).real {k} : ℝ) : ℂ) /
        (n + 1) := by
  rw [sum_pow_mul_poissonBinomial_real_eq]
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hL' : ((n : ℂ) + 1) ^ L = ((n : ℂ) + 1) ^ (L - 1) * (n + 1) := by
    rw [← pow_succ, Nat.sub_add_cancel hL]
  have hc : (1 / fourierFreq n) ^ L = ((n : ℂ) + 1) ^ L / (2 * Real.pi * Complex.I) ^ L := by
    rw [fourierFreq, one_div_div, div_pow]
  rw [hc, hL']
  field_simp

/-- **The printed moment formula fails**: with at least one trial and a nonzero moment, the
expression of equation (27) of Fernández and Williams (2010) differs from the moment. -/
theorem printed_moment_ne (q : Fin n → I) (hn : 1 ≤ n) {L : ℕ} (hL : 1 ≤ L)
    (hm : ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ L * (poissonBinomial q).real {k} ≠ 0) :
    ((n : ℂ) + 1) ^ (L - 1) / (2 * Real.pi * Complex.I) ^ L *
        iteratedDeriv L (circleGenFun q) 0 ≠
      ((∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ L * (poissonBinomial q).real {k} : ℝ) : ℂ) := by
  rw [printed_moment_eq q hL]
  intro h
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hm' : ((∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ L * (poissonBinomial q).real {k} : ℝ) : ℂ)
      ≠ 0 := by exact_mod_cast hm
  rw [div_eq_iff hn1] at h
  have : ((n : ℂ) + 1) = 1 := by
    have := mul_left_cancel₀ hm' (h.symm.trans (mul_one _).symm)
    exact this
  have : (n : ℂ) = 0 := by linear_combination this
  norm_cast at this
  omega

/-- The geometric kernel `u(x) = ∑_{m = 0}^{n} exp(-2πixm / (n + 1))`, which equals
`(1 - exp(-2πix)) / (1 - exp(-2πix / (n + 1)))` wherever the denominator does not vanish. -/
noncomputable def geomKernel (n : ℕ) (x : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), 1 * cexp (-fourierFreq n * m * x)

theorem exp_neg_fourierFreq_mul (n l m : ℕ) :
    cexp (-fourierFreq n * m * l) = (fourierRoot n ^ (l * m))⁻¹ := by
  rw [fourierRoot, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 1
  unfold fourierFreq
  push_cast
  ring

theorem iteratedDeriv_geomKernel (n L l : ℕ) :
    iteratedDeriv L (geomKernel n) l = (-fourierFreq n) ^ L *
      ∑ m ∈ Finset.range (n + 1), (m : ℂ) ^ L * (fourierRoot n ^ (l * m))⁻¹ := by
  have : geomKernel n = fun y => ∑ m ∈ Finset.range (n + 1),
      1 * cexp ((-fourierFreq n * m) * y) := funext fun y => rfl
  rw [this, iteratedDeriv_sum_exp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [exp_neg_fourierFreq_mul]
  ring

theorem sum_range_succ_eq_add_sum_Icc (f : ℕ → ℂ) (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), f l = f 0 + ∑ l ∈ Finset.Icc 1 n, f l := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Finset.Ico_add_one_right_eq_Icc]

/-- **The moments through the geometric kernel** (Fernández and Williams 2010, equation (31)):
for `L ≥ 1`, `∑ₖ k^L P(K = k) = ∑_{m = 1}^{n} m^L / (n + 1) + ((n + 1)^{L - 1} / (-2πi)^L)
∑_{l = 1}^{n} r(l) u^{(L)}(l)`, with `r(l) = ∏ₘ (1 + (C^l - 1) pₘ)` and the geometric kernel
`u`. -/
theorem sum_pow_mul_poissonBinomial_real_eq_geomKernel (q : Fin n → I) {L : ℕ} (hL : 1 ≤ L) :
    ((∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ L * (poissonBinomial q).real {k} : ℝ) : ℂ) =
      (∑ m ∈ Finset.Icc 1 n, (m : ℂ) ^ L) / (n + 1) +
        ((n : ℂ) + 1) ^ (L - 1) / (-(2 * Real.pi * Complex.I)) ^ L *
          ∑ l ∈ Finset.Icc 1 n, complexGenFun q (fourierRoot n ^ l) *
            iteratedDeriv L (geomKernel n) l := by
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hcoef : ((n : ℂ) + 1) ^ (L - 1) / (-(2 * Real.pi * Complex.I)) ^ L *
      (-fourierFreq n) ^ L = 1 / (n + 1) := by
    have hL' : ((n : ℂ) + 1) ^ L = ((n : ℂ) + 1) ^ (L - 1) * (n + 1) := by
      rw [← pow_succ, Nat.sub_add_cancel hL]
    have hpow : (-(2 * Real.pi * Complex.I : ℂ)) ^ L ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 hπ)
    rw [fourierFreq, show -(2 * (Real.pi : ℂ) * Complex.I / ((n : ℂ) + 1)) =
      (-(2 * Real.pi * Complex.I)) / ((n : ℂ) + 1) by ring, div_pow, hL']
    field_simp
  have hmass : ((∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ L * (poissonBinomial q).real {k} : ℝ) :
      ℂ) = 1 / (n + 1) * ∑ l ∈ Finset.range (n + 1), complexGenFun q (fourierRoot n ^ l) *
        ∑ m ∈ Finset.range (n + 1), (m : ℂ) ^ L * (fourierRoot n ^ (l * m))⁻¹ := by
    push_cast
    rw [Finset.sum_congr rfl fun k hk => by
      rw [poissonBinomial_real_singleton_eq_sum_fourierRoot q
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  have hR : ∑ l ∈ Finset.Icc 1 n, complexGenFun q (fourierRoot n ^ l) *
      iteratedDeriv L (geomKernel n) l = (-fourierFreq n) ^ L * ∑ l ∈ Finset.Icc 1 n,
        complexGenFun q (fourierRoot n ^ l) *
          ∑ m ∈ Finset.range (n + 1), (m : ℂ) ^ L * (fourierRoot n ^ (l * m))⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [iteratedDeriv_geomKernel]; ring
  have h0 : complexGenFun q (fourierRoot n ^ 0) * ∑ m ∈ Finset.range (n + 1),
      (m : ℂ) ^ L * (fourierRoot n ^ (0 * m))⁻¹ = ∑ m ∈ Finset.Icc 1 n, (m : ℂ) ^ L := by
    simp only [pow_zero, zero_mul, inv_one, mul_one]
    rw [show complexGenFun q 1 = 1 by simp [complexGenFun], one_mul,
      sum_range_succ_eq_add_sum_Icc]
    simp [show L ≠ 0 by omega]
  rw [hmass, sum_range_succ_eq_add_sum_Icc, h0, hR, ← mul_assoc, hcoef]
  ring

/-- `∑_{m = 0}^{N - 1} m x^m` times `x - 1` is `N x^N - x ∑_{m < N} x^m`. -/
theorem sub_one_mul_sum_mul_pow (x : ℂ) (N : ℕ) :
    (x - 1) * ∑ m ∈ Finset.range N, (m : ℂ) * x ^ m =
      N * x ^ N - x * ∑ m ∈ Finset.range N, x ^ m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- **The first derivative of the geometric kernel** (Fernández and Williams 2010, Table I, first
row): `u'(l) = 2πi / (1 - exp(-2πil / (n + 1)))` for `1 ≤ l ≤ n`. -/
theorem deriv_geomKernel {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    iteratedDeriv 1 (geomKernel n) l = 2 * Real.pi * Complex.I / (1 - (fourierRoot n ^ l)⁻¹) := by
  set x := (fourierRoot n ^ l)⁻¹ with hx
  have hx1 : x ≠ 1 := by rw [hx, ne_eq, inv_eq_one]; exact fourierRoot_pow_ne_one hl1 hln
  have hxN : x ^ (n + 1) = 1 := by
    rw [hx, inv_pow, ← pow_mul, mul_comm, pow_mul, (isPrimitiveRoot_fourierRoot n).pow_eq_one,
      one_pow, inv_one]
  have hgeom : ∑ m ∈ Finset.range (n + 1), x ^ m = 0 := by
    have h := geom_sum_mul x (n + 1)
    rw [hxN, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hx1)
  have hS : ∑ m ∈ Finset.range (n + 1), (m : ℂ) * x ^ m = (n + 1) / (x - 1) := by
    have h := sub_one_mul_sum_mul_pow x (n + 1)
    rw [hxN, hgeom] at h
    rw [eq_div_iff (sub_ne_zero.2 hx1), mul_comm, h]
    push_cast; ring
  rw [iteratedDeriv_geomKernel]
  have e : ∀ m, (fourierRoot n ^ (l * m))⁻¹ = x ^ m := fun m => by rw [hx, pow_mul, inv_pow]
  simp only [e, pow_one, hS, fourierFreq]
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h1x : (1 - x) ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  have hx1' : (x - 1) ≠ 0 := sub_ne_zero.2 hx1
  field_simp
  ring

/-! ### The factored generating polynomial -/

/-- **The factored form of the generating polynomial** (Fernández and Williams 2010, equations
(3a) to (3c)): when every `pₖ > 0`, `∏ₖ (pₖ z + 1 - pₖ) = α ∏ₖ (z - sₖ)` with `α = ∏ₖ pₖ` and
`sₖ = -(1 - pₖ) / pₖ`; and `pₖ = 1 / (1 - sₖ)` (their equation (48)). -/
theorem poissonBinomialPoly_eq_prod_X_sub (q : Fin n → I) (hq : ∀ k, 0 < (q k : ℝ)) :
    poissonBinomialPoly q = C (∏ k, (q k : ℝ)) * ∏ k, (X - C (-(1 - (q k : ℝ)) / q k)) ∧
      ∀ k, (q k : ℝ) = 1 / (1 - (-(1 - (q k : ℝ)) / q k)) := by
  refine ⟨?_, fun k => ?_⟩
  · rw [map_prod, ← Finset.prod_mul_distrib, poissonBinomialPoly]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [bernoulliGenPoly, mul_sub, ← C_mul, mul_div_cancel₀ _ (hq k).ne', C_neg, sub_neg_eq_add]
  · have h := (hq k).ne'
    field_simp
    ring

/-- **The mass at `n` is the product of the success probabilities** (the leading coefficient
`P_N = α` of Fernández and Williams 2010, Section II). -/
theorem poissonBinomial_real_singleton_self (q : Fin n → I) :
    (poissonBinomial q).real {n} = ∏ k, (q k : ℝ) := by
  rw [(measureReal_poissonBinomial_singleton q n).1, poissonBinomialPoly]
  have h := coeff_prod_of_natDegree_le (s := Finset.univ) (fun k => bernoulliGenPoly (q k)) 1
    fun k _ => by
      unfold bernoulliGenPoly
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
        (by simp))
  simp only [Finset.card_univ, Fintype.card_fin, mul_one] at h
  rw [h]
  exact Finset.prod_congr rfl fun k _ => by rw [coeff_bernoulliGenPoly]; simp

/-! ### Additional trials -/

/-- The masses vanish above the number of trials. -/
theorem poissonBinomial_real_singleton_of_lt (q : Fin n → I) {k : ℕ} (hk : n < k) :
    (poissonBinomial q).real {k} = 0 := by
  rw [(measureReal_poissonBinomial_singleton q k).1]
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_poissonBinomialPoly_le q).trans_lt hk)

/-- **One additional trial** (Fernández and Williams 2010, equation (32)): adding a trial with
success probability `c`, the probability of at least `M ≥ 1` successes is
`Pr(at least M of n) + c Pr(exactly M - 1 of n)`. -/
theorem tail_cons (c : I) (q : Fin n → I) {M : ℕ} (hM1 : 1 ≤ M) (hM : M ≤ n + 1) :
    ∑ t ∈ Finset.Ico M (n + 2), (poissonBinomial (Fin.cons c q : Fin (n + 1) → I)).real {t} =
      ∑ t ∈ Finset.Ico M (n + 1), (poissonBinomial q).real {t} +
        c * (poissonBinomial q).real {M - 1} := by
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hshift : ∀ t ∈ Finset.Ico (M + 1) (n + 2),
      (poissonBinomial (Fin.cons c q : Fin (n + 1) → I)).real {t} =
        (1 - c) * (poissonBinomial q).real {t} + c * (poissonBinomial q).real {t - 1} :=
    fun t ht => by
      obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by
        have := (Finset.mem_Ico.1 ht).1; omega⟩
      simpa using (poissonBinomial_cons_real_singleton c q t).2
  rw [Finset.sum_congr rfl hshift, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_Ico_succ_top (by omega : M + 1 ≤ n + 1),
    poissonBinomial_real_singleton_of_lt q (by omega : n < n + 1), add_zero]
  have hsh : ∑ t ∈ Finset.Ico (M + 1) (n + 2), (poissonBinomial q).real {t - 1} =
      ∑ t ∈ Finset.Ico M (n + 1), (poissonBinomial q).real {t} := by
    rw [← Finset.sum_Ico_add' (c := 1)]
    simp
  rw [hsh, Finset.sum_eq_sum_Ico_succ_bot (by omega : M < n + 1)]
  simp only [Nat.add_sub_cancel]
  ring

/-- **Two additional trials** (Fernández and Williams 2010, equations (34a) and (34b)): adding
two trials with success probability `c`, for `M ≥ 2` the probability of at least `M`
successes is `κ c² + 2c Pr(exactly M - 1 of n) + Pr(at least M of n)`, with
`κ = Pr(exactly M - 2 of n) - Pr(exactly M - 1 of n)`. -/
theorem tail_cons_cons (c : I) (q : Fin n → I) {M : ℕ} (hM2 : 2 ≤ M) (hM : M ≤ n + 1) :
    ∑ t ∈ Finset.Ico M (n + 3),
        (poissonBinomial (Fin.cons c (Fin.cons c q) : Fin (n + 2) → I)).real {t} =
      ((poissonBinomial q).real {M - 2} - (poissonBinomial q).real {M - 1}) * c ^ 2 +
        2 * c * (poissonBinomial q).real {M - 1} +
          ∑ t ∈ Finset.Ico M (n + 1), (poissonBinomial q).real {t} := by
  rw [tail_cons c (Fin.cons c q) (by omega) (by omega), tail_cons c q (by omega) hM]
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 2 := ⟨M - 2, by omega⟩
  rw [show M + 2 - 1 = M + 1 by omega, (poissonBinomial_cons_real_singleton c q M).2,
    show M + 2 - 2 = M by omega]
  ring

/-- **The success probability of the additional trials** (Fernández and Williams 2010, equation
(35)): if two additional trials with success probability `c` give probability `Pₛ` of at least
`M ≥ 2` successes, and `κ = Pr(exactly M - 2 of n) - Pr(exactly M - 1 of n) ≠ 0`, then
`c = (-P_e ± √(P_e² + (Pₛ - Pr(at least M of n)) κ)) / κ`, `P_e = Pr(exactly M - 1 of n)`. -/
theorem eq_root_of_tail_cons_cons (c : I) (q : Fin n → I) {M : ℕ} (hM2 : 2 ≤ M) (hM : M ≤ n + 1)
    (hκ : (poissonBinomial q).real {M - 2} - (poissonBinomial q).real {M - 1} ≠ 0) :
    let κ := (poissonBinomial q).real {M - 2} - (poissonBinomial q).real {M - 1}
    let Pe := (poissonBinomial q).real {M - 1}
    let T := ∑ t ∈ Finset.Ico M (n + 1), (poissonBinomial q).real {t}
    let Ps := ∑ t ∈ Finset.Ico M (n + 3),
      (poissonBinomial (Fin.cons c (Fin.cons c q) : Fin (n + 2) → I)).real {t}
    (c : ℝ) = (-Pe + Real.sqrt (Pe ^ 2 + (Ps - T) * κ)) / κ ∨
      (c : ℝ) = (-Pe - Real.sqrt (Pe ^ 2 + (Ps - T) * κ)) / κ := by
  intro κ Pe T Ps
  have hPs : Ps = κ * c ^ 2 + 2 * c * Pe + T := tail_cons_cons c q hM2 hM
  have hD : Pe ^ 2 + (Ps - T) * κ = (κ * c + Pe) ^ 2 := by rw [hPs]; ring
  rw [hD, Real.sqrt_sq_eq_abs]
  rcases le_total 0 (κ * c + Pe) with h | h
  · left; rw [abs_of_nonneg h, eq_div_iff hκ]; ring
  · right; rw [abs_of_nonpos h, eq_div_iff hκ]; ring

/-! ### The binomial law -/

/-- **The Fourier form of the binomial mass**: with every success probability equal to `θ`, the
mass at `k ≤ n` is `(n choose k) θ^k (1 - θ)^{n - k} = (1 / (n + 1)) ∑_{l = 0}^{n}
C^{-lk} (1 + (C^l - 1) θ)^n`; with `θ = 1/2` this is equation (13) of Fernández and Williams
(2010). -/
theorem choose_mul_pow_eq_sum_fourierRoot (θ : I) {k : ℕ} (hk : k ≤ n) :
    ((n.choose k * (θ : ℝ) ^ k * (1 - θ) ^ (n - k) : ℝ) : ℂ) =
      1 / (n + 1) * ∑ l ∈ Finset.range (n + 1),
        (fourierRoot n ^ (l * k))⁻¹ * (1 + (fourierRoot n ^ l - 1) * (θ : ℂ)) ^ n := by
  have h := poissonBinomial_real_singleton_eq_sum_fourierRoot (fun _ : Fin n => θ) hk
  rw [poissonBinomial_const, ProbabilityTheory.binomial_real_singleton] at h
  rw [h]
  simp [complexGenFun]

end PoissonBinomial

end CausalInference
