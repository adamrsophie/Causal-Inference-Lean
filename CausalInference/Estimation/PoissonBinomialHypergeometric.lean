/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialStein
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
public import Mathlib.Algebra.Polynomial.Splits

/-!
# The hypergeometric law is a Poisson binomial law

Draw `r` balls without replacement from an urn with `n₁` red and `n₂` black balls,
`r ≤ min(n₁, n₂)`. The number of red balls drawn has the hypergeometric law with masses
`C(n₁, k) C(n₂, r - k) / C(n₁ + n₂, r)`. Its generating polynomial
`H(z) = ∑ₖ C(n₁, k) C(n₂, r - k) z^k` has only real roots:

* **Rolle.** The derivative of a real polynomial that splits over `ℝ` splits.
* **A derivative representation.** By the Leibniz rule,
  `dʳ/dxʳ [x^{n₂} (x + 1)^{n₁}] = r! x^{n₂ - r} (x + 1)^{n₁ - r} Q(x)` with
  `Q(x) = ∑ₖ C(n₁, k) C(n₂, r - k) x^k (x + 1)^{r - k}`; the left side splits, so `Q` splits.
* **The change of variables.** `H(z) = (1 - z)^r Q(z / (1 - z))` for `z ≠ 1`, so `H` is a
  product of factors of degree at most one and splits.
* **The bridge.** A real polynomial that splits, has nonnegative coefficients and value `1` at
  `1` is the generating polynomial `∏ᵢ (qᵢ z + 1 - qᵢ)` of a Poisson binomial law with
  `natDegree` trials: its roots are `≤ 0`, and `z - ρ = (1 - ρ) (q z + 1 - q)` with
  `q = 1/(1 - ρ) ∈ (0, 1]`.

Hence the hypergeometric law is the law of a sum of `r` independent Bernoulli variables
(Ehm 1991, Theorem A, which cites Lemma 1 of Vatutin and Mikhailov 1982).

## Main definitions

* `hyperQ n₁ n₂ r`, `hyperGen n₁ n₂ r`, `hyperMass n₁ n₂ r k`, `hypergeometric n₁ n₂ r`.

## Main results

* `splits_derivative`, `splits_iterate_derivative`.
* `iterate_derivative_X_pow_mul_X_add_one_pow`, `splits_hyperQ`, `splits_hyperGen`.
* `exists_poissonBinomialPoly_eq`: the bridge.
* `exists_coeff_poissonBinomialPoly_eq_hyperMass`,
  `exists_poissonBinomial_eq_hypergeometric`: Theorem A.

## References

* W. Ehm, *Binomial approximation to the Poisson binomial distribution*, Statistics &
  Probability Letters 11 (1991), 7-16.
* V. A. Vatutin and V. G. Mikhailov, *Limit theorems for the number of empty cells in an
  equiprobable scheme for group allocation of particles*, Theory Probab. Appl. 27 (1982),
  734-743.
-/

@[expose] public section

open Polynomial Finset MeasureTheory
open scoped unitInterval

namespace CausalInference

namespace PoissonBinomial

open NetworkMetaRegression

/-! ### Rolle's theorem for split real polynomials -/

/-- **The derivative of a split real polynomial splits** (Rolle): the number of real roots of
`p'` is at least that of `p` minus one. -/
theorem splits_derivative {p : ℝ[X]} (hp : p.Splits) : (derivative p).Splits := by
  rw [splits_iff_card_roots] at hp ⊢
  have h1 := card_roots_le_derivative p
  have h2 := card_roots' (derivative p)
  have h3 := natDegree_derivative_le p
  omega

theorem splits_iterate_derivative {p : ℝ[X]} (hp : p.Splits) (k : ℕ) :
    (derivative^[k] p).Splits := by
  induction k with
  | zero => exact hp
  | succ k ih => rw [Function.iterate_succ_apply']; exact splits_derivative ih

/-! ### The derivative representation -/

/-- The polynomial `Q(x) = ∑ₖ C(n₁, k) C(n₂, r - k) x^k (x + 1)^{r - k}`. -/
noncomputable def hyperQ (n₁ n₂ r : ℕ) : ℝ[X] :=
  ∑ k ∈ range (r + 1), C ((n₁.choose k * n₂.choose (r - k) : ℕ) : ℝ) * (X ^ k * (X + C 1) ^ (r - k))

theorem choose_mul_descFactorial_mul {n₁ n₂ r k : ℕ} (hk : k ≤ r) :
    r.choose k * (n₂.descFactorial (r - k) * n₁.descFactorial k) =
      r.factorial * (n₁.choose k * n₂.choose (r - k)) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have h := Nat.choose_mul_factorial_mul_factorial hk
  calc r.choose k * ((r - k).factorial * n₂.choose (r - k) * (k.factorial * n₁.choose k))
      = (r.choose k * k.factorial * (r - k).factorial) * (n₁.choose k * n₂.choose (r - k)) := by
        ring
    _ = r.factorial * (n₁.choose k * n₂.choose (r - k)) := by rw [h]

/-- **The Leibniz representation**: for `r ≤ min(n₁, n₂)`,
`dʳ/dxʳ [x^{n₂} (x + 1)^{n₁}] = r! x^{n₂ - r} (x + 1)^{n₁ - r} Q(x)`. -/
theorem iterate_derivative_X_pow_mul_X_add_one_pow {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂) :
    derivative^[r] (X ^ n₂ * (X + C 1) ^ n₁ : ℝ[X]) =
      C (r.factorial : ℝ) * (X ^ (n₂ - r) * (X + C 1) ^ (n₁ - r)) * hyperQ n₁ n₂ r := by
  rw [iterate_derivative_mul, hyperQ, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [iterate_derivative_X_pow_eq_C_mul, iterate_derivative_X_add_pow]
  have e1 : X ^ (n₂ - (r - k)) = (X ^ (n₂ - r) * X ^ k : ℝ[X]) := by
    rw [← pow_add]; congr 1; omega
  have e2 : (X + C 1) ^ (n₁ - k) = ((X + C 1) ^ (n₁ - r) * (X + C 1) ^ (r - k) : ℝ[X]) := by
    rw [← pow_add]; congr 1; omega
  have hc := choose_mul_descFactorial_mul (n₁ := n₁) (n₂ := n₂) hkr
  have hc' : ((r.choose k : ℕ) : ℝ) * ((n₂.descFactorial (r - k) : ℝ) *
      (n₁.descFactorial k : ℝ)) =
        (r.factorial : ℝ) * ((n₁.choose k * n₂.choose (r - k) : ℕ) : ℝ) := by
    exact_mod_cast hc
  rw [e1, e2, nsmul_eq_mul, nsmul_eq_mul]
  simp only [← C_eq_natCast]
  calc C ((r.choose k : ℕ) : ℝ) * (C ((n₂.descFactorial (r - k) : ℕ) : ℝ) *
        (X ^ (n₂ - r) * X ^ k) * (C ((n₁.descFactorial k : ℕ) : ℝ) *
          ((X + C 1) ^ (n₁ - r) * (X + C 1) ^ (r - k))))
      = C (((r.choose k : ℕ) : ℝ) * (((n₂.descFactorial (r - k) : ℕ) : ℝ) *
          ((n₁.descFactorial k : ℕ) : ℝ))) * (X ^ (n₂ - r) * (X + C 1) ^ (n₁ - r)) *
            (X ^ k * (X + C 1) ^ (r - k)) := by
        simp only [C_mul]; ring
    _ = _ := by rw [hc']; simp only [C_mul]; ring

theorem eval_zero_hyperQ (n₁ n₂ r : ℕ) : (hyperQ n₁ n₂ r).eval 0 = n₂.choose r := by
  rw [hyperQ, eval_finsetSum, sum_range_succ']
  simp

theorem hyperQ_ne_zero {n₂ r : ℕ} (n₁ : ℕ) (h₂ : r ≤ n₂) : hyperQ n₁ n₂ r ≠ 0 := by
  intro h
  have := eval_zero_hyperQ n₁ n₂ r
  rw [h, eval_zero] at this
  have hpos : (0 : ℝ) < n₂.choose r := by exact_mod_cast Nat.choose_pos h₂
  linarith

/-- **`Q` has only real roots**, by Rolle's theorem applied `r` times to `x^{n₂} (x + 1)^{n₁}`. -/
theorem splits_hyperQ {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂) : (hyperQ n₁ n₂ r).Splits := by
  have hW : (X ^ n₂ * (X + C 1) ^ n₁ : ℝ[X]).Splits :=
    (Splits.X_pow _).mul ((Splits.X_add_C 1).pow _)
  have hD := splits_iterate_derivative hW r
  rw [iterate_derivative_X_pow_mul_X_add_one_pow h₁ h₂] at hD
  refine Splits.of_dvd hD ?_ (dvd_mul_left _ _)
  refine mul_ne_zero (mul_ne_zero ?_ (mul_ne_zero (pow_ne_zero _ X_ne_zero)
    (pow_ne_zero _ (X_add_C_ne_zero 1)))) (hyperQ_ne_zero n₁ h₂)
  rw [Ne, C_eq_zero]; exact_mod_cast (Nat.factorial_pos r).ne'

theorem natDegree_hyperQ_le (n₁ n₂ r : ℕ) : (hyperQ n₁ n₂ r).natDegree ≤ r := by
  rw [hyperQ]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hk)
  refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
  have h1 : (X ^ k : ℝ[X]).natDegree ≤ k := natDegree_X_pow_le k
  have h2 : ((X + C 1) ^ (r - k) : ℝ[X]).natDegree ≤ r - k :=
    (natDegree_pow_le).trans (by rw [natDegree_X_add_C, mul_one])
  omega

/-- The generating polynomial `H(z) = ∑ₖ C(n₁, k) C(n₂, r - k) z^k` of the hypergeometric
weights. -/
noncomputable def hyperGen (n₁ n₂ r : ℕ) : ℝ[X] :=
  ∑ k ∈ range (r + 1), C ((n₁.choose k * n₂.choose (r - k) : ℕ) : ℝ) * X ^ k

/-- **The change of variables**: `H(z) = (1 - z)^r Q(z / (1 - z))` for `z ≠ 1`. -/
theorem eval_hyperGen_eq {z : ℝ} (hz : z ≠ 1) (n₁ n₂ r : ℕ) :
    (hyperGen n₁ n₂ r).eval z = (1 - z) ^ r * (hyperQ n₁ n₂ r).eval (z / (1 - z)) := by
  have h1 : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  rw [hyperGen, hyperQ, eval_finsetSum, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hk)
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add]
  have e1 : (1 - z) ^ r = (1 - z) ^ k * (1 - z) ^ (r - k) := by
    rw [← pow_add]; congr 1; omega
  have e2 : (1 - z) ^ k * (z / (1 - z)) ^ k = z ^ k := by
    rw [← mul_pow, mul_div_cancel₀ _ h1]
  have e3 : (1 - z) ^ (r - k) * (z / (1 - z) + 1) ^ (r - k) = 1 := by
    rw [← mul_pow]
    have : (1 - z) * (z / (1 - z) + 1) = 1 := by field_simp; ring
    rw [this, one_pow]
  rw [e1]
  symm
  calc (1 - z) ^ k * (1 - z) ^ (r - k) * (((n₁.choose k * n₂.choose (r - k) : ℕ) : ℝ) *
        ((z / (1 - z)) ^ k * (z / (1 - z) + 1) ^ (r - k)))
      = ((n₁.choose k * n₂.choose (r - k) : ℕ) : ℝ) * (((1 - z) ^ k * (z / (1 - z)) ^ k) *
          ((1 - z) ^ (r - k) * (z / (1 - z) + 1) ^ (r - k))) := by ring
    _ = _ := by rw [e2, e3, mul_one]

/-- **The factorization of `H`**: with `Q = c ∏_ρ (x - ρ)` over its `d ≤ r` real roots,
`H = c (1 - z)^{r - d} ∏_ρ ((1 + ρ) z - ρ)`. -/
theorem hyperGen_eq_prod {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂) :
    hyperGen n₁ n₂ r = C (hyperQ n₁ n₂ r).leadingCoeff *
      (1 - X) ^ (r - Multiset.card (hyperQ n₁ n₂ r).roots) *
        ((hyperQ n₁ n₂ r).roots.map fun ρ => C (1 + ρ) * X - C ρ).prod := by
  set Q := hyperQ n₁ n₂ r
  have hQ := splits_hyperQ h₁ h₂
  have hd : Multiset.card Q.roots ≤ r := (card_roots' Q).trans (natDegree_hyperQ_le n₁ n₂ r)
  refine eq_of_infinite_eval_eq _ _ ((Set.Ioi_infinite (1 : ℝ)).mono fun z hz => ?_)
  have hz1 : z ≠ 1 := ne_of_gt hz
  have h1 : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
  simp only [Set.mem_ofPred_eq]
  rw [eval_hyperGen_eq hz1, hQ.eval_eq_prod_roots]
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X, eval_multiset_prod,
    Multiset.map_map, Function.comp_def]
  have e : (1 - z) ^ r = (1 - z) ^ (r - Multiset.card Q.roots) * (1 - z) ^ Multiset.card Q.roots :=
    by rw [← pow_add]; congr 1; omega
  have hprod : (1 - z) ^ Multiset.card Q.roots * (Q.roots.map fun ρ => z / (1 - z) - ρ).prod =
      (Q.roots.map fun ρ => (1 + ρ) * z - ρ).prod := by
    rw [← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun ρ _ => ?_
    field_simp
    ring
  rw [e, ← hprod]
  ring

/-- **`H` has only real roots.** -/
theorem splits_hyperGen {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂) : (hyperGen n₁ n₂ r).Splits := by
  rw [hyperGen_eq_prod h₁ h₂]
  refine ((Splits.C _).mul ((Splits.of_natDegree_le_one ?_).pow _)).mul
    (Splits.multisetProd fun f hf => ?_)
  · exact (natDegree_sub_le _ _).trans (by simp)
  · obtain ⟨ρ, _, rfl⟩ := Multiset.mem_map.1 hf
    exact Splits.of_natDegree_le_one ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)))

/-! ### The bridge to the Poisson binomial law -/

/-- A real polynomial with nonnegative coefficients and value `1` at `1` has no positive root. -/
theorem nonpos_of_mem_roots {P : ℝ[X]} (hc : ∀ k, 0 ≤ P.coeff k) (h1 : P.eval 1 = 1) {ρ : ℝ}
    (hρ : ρ ∈ P.roots) : ρ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hroot : P.eval ρ = 0 := (mem_roots'.1 hρ).2
  have hsum := eval_eq_sum_range (p := P) ρ
  have hsum1 := eval_eq_sum_range (p := P) (1 : ℝ)
  simp only [one_pow, mul_one] at hsum1
  obtain ⟨k, hk, hkpos⟩ : ∃ k ∈ range (P.natDegree + 1), 0 < P.coeff k := by
    by_contra h
    push Not at h
    have : ∑ i ∈ range (P.natDegree + 1), P.coeff i = 0 :=
      sum_eq_zero fun i hi => le_antisymm (h i hi) (hc i)
    rw [← hsum1, h1] at this
    exact one_ne_zero this
  have hle : P.coeff k * ρ ^ k ≤ ∑ i ∈ range (P.natDegree + 1), P.coeff i * ρ ^ i :=
    single_le_sum (f := fun i => P.coeff i * ρ ^ i)
      (fun i _ => mul_nonneg (hc i) (pow_nonneg hpos.le i)) hk
  have : 0 < P.coeff k * ρ ^ k := mul_pos hkpos (pow_pos hpos k)
  rw [← hsum, hroot] at hle
  linarith

/-- `z - ρ = (1 - ρ) ((1/(1 - ρ)) z + 1 - 1/(1 - ρ))` for `ρ ≠ 1`. -/
theorem X_sub_C_eq_C_mul_bernoulliGenPoly {ρ : ℝ} (hρ : ρ ≠ 1) :
    (X - C ρ : ℝ[X]) = C (1 - ρ) * bernoulliGenPoly (1 / (1 - ρ)) := by
  have h : 1 - ρ ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
  have e1 : (1 - ρ) * (1 / (1 - ρ)) = 1 := mul_one_div_cancel h
  have e2 : (1 - ρ) * (1 - 1 / (1 - ρ)) = -ρ := by field_simp; ring
  rw [bernoulliGenPoly, mul_add, ← mul_assoc, ← C_mul, ← C_mul, e1, e2, C_1, one_mul, C_neg]
  ring

/-- **The bridge** (the converse of `poissonBinomialPoly_eq_prod_X_sub`): a real polynomial of
degree `m` with only real roots, nonnegative coefficients and value `1` at `1` is the generating
polynomial `∏ᵢ (qᵢ z + 1 - qᵢ)` of the Poisson binomial law of `m` trials, with success
probabilities `qᵢ = 1/(1 - ρᵢ)`, `ρᵢ ≤ 0` the roots. -/
theorem exists_poissonBinomialPoly_eq {P : ℝ[X]} {m : ℕ} (hm : P.natDegree = m) (hs : P.Splits)
    (hc : ∀ k, 0 ≤ P.coeff k) (h1 : P.eval 1 = 1) : ∃ q : Fin m → I, poissonBinomialPoly q = P := by
  have hroot : ∀ ρ ∈ P.roots, ρ ≤ 0 := fun ρ hρ => nonpos_of_mem_roots hc h1 hρ
  set f : ℝ → ℝ := fun ρ => 1 / (1 - ρ)
  have hf : ∀ ρ ∈ P.roots, 0 ≤ f ρ ∧ f ρ ≤ 1 := fun ρ hρ => by
    have h := hroot ρ hρ
    simp only [f]
    refine ⟨div_nonneg zero_le_one (by linarith), ?_⟩
    rw [div_le_one (by linarith)]; linarith
  -- the product of the Bernoulli factors
  have hprod : P = (P.roots.map fun ρ => bernoulliGenPoly (f ρ)).prod := by
    have hP := hs.eq_prod_roots
    have hfac : (P.roots.map fun ρ => X - C ρ) =
        P.roots.map fun ρ => C (1 - ρ) * bernoulliGenPoly (f ρ) :=
      Multiset.map_congr rfl fun ρ hρ => X_sub_C_eq_C_mul_bernoulliGenPoly (by
        have := hroot ρ hρ; linarith)
    have hC : (P.roots.map fun ρ => C (1 - ρ)).prod = C (P.roots.map fun ρ => 1 - ρ).prod := by
      rw [map_multiset_prod C, Multiset.map_map]; rfl
    rw [hfac, Multiset.prod_map_mul, hC] at hP
    set B := (P.roots.map fun ρ => bernoulliGenPoly (f ρ)).prod
    have hB1 : B.eval 1 = 1 := by
      simp only [B, eval_multiset_prod, Multiset.map_map, Function.comp_def, bernoulliGenPoly,
        eval_add, eval_mul, eval_C, eval_X]
      simp
    have hconst : P.leadingCoeff * (P.roots.map fun ρ => 1 - ρ).prod = 1 := by
      have := congrArg (eval 1) hP
      rw [h1, ← mul_assoc, ← C_mul, eval_mul, eval_C, hB1, mul_one] at this
      exact this.symm
    rw [hP, ← mul_assoc, ← C_mul, hconst, C_1, one_mul]
  -- index the roots by `Fin m`
  set l := P.roots.toList
  have hlen : l.length = m := by
    rw [Multiset.length_toList, ← hm]; exact (splits_iff_card_roots.1 hs)
  have hmem : ∀ i : Fin l.length, 0 ≤ f l[i] ∧ f l[i] ≤ 1 := fun i =>
    hf _ (Multiset.mem_toList.1 (List.getElem_mem _))
  refine ⟨fun i => ⟨f l[i.cast hlen.symm], hmem (i.cast hlen.symm)⟩, ?_⟩
  rw [poissonBinomialPoly]
  have h := Fintype.prod_equiv (finCongr hlen.symm)
    (fun i : Fin m => bernoulliGenPoly (f l[i.cast hlen.symm]))
    (fun j : Fin l.length => bernoulliGenPoly (f l[j])) fun i => rfl
  refine h.trans ?_
  refine (Fin.prod_univ_fun_getElem l (fun ρ => bernoulliGenPoly (f ρ))).trans ?_
  conv_rhs => rw [hprod, ← Multiset.coe_toList P.roots]
  rfl

/-! ### The hypergeometric law -/

/-- The hypergeometric weights `C(n₁, k) C(n₂, r - k) / C(n₁ + n₂, r)` for `k ≤ r`, and `0` for
`k > r`. -/
noncomputable def hyperMass (n₁ n₂ r k : ℕ) : ℝ :=
  if k ≤ r then (n₁.choose k * n₂.choose (r - k) : ℕ) / ((n₁ + n₂).choose r : ℕ) else 0

/-- The **hypergeometric law** of the number of red balls among `r` balls drawn without
replacement from `n₁` red and `n₂` black balls. -/
noncomputable def hypergeometric (n₁ n₂ r : ℕ) : Measure ℕ :=
  ∑ k ∈ range (r + 1), ENNReal.ofReal (hyperMass n₁ n₂ r k) • Measure.dirac k

theorem hypergeometric_singleton (n₁ n₂ r k : ℕ) :
    hypergeometric n₁ n₂ r {k} = ENNReal.ofReal (hyperMass n₁ n₂ r k) := by
  rw [hypergeometric, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k),
    Set.indicator, Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq']
  split_ifs with hk
  · rfl
  · have : ¬ k ≤ r := fun h => hk (mem_range.2 (Nat.lt_succ_of_le h))
    simp [hyperMass, this]

theorem coeff_hyperGen (n₁ n₂ r k : ℕ) :
    (hyperGen n₁ n₂ r).coeff k =
      if k ≤ r then ((n₁.choose k * n₂.choose (r - k) : ℕ) : ℝ) else 0 := by
  rw [hyperGen, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp only [mem_range, Nat.lt_succ_iff]

/-- **Vandermonde's identity**: `H(1) = C(n₁ + n₂, r)`. -/
theorem eval_one_hyperGen (n₁ n₂ r : ℕ) :
    (hyperGen n₁ n₂ r).eval 1 = ((n₁ + n₂).choose r : ℕ) := by
  have h := Nat.add_choose_eq n₁ n₂ r
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => n₁.choose i * n₂.choose j)] at h
  rw [hyperGen, eval_finsetSum, h]
  push_cast
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]

theorem natDegree_hyperGen {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) : (hyperGen n₁ n₂ r).natDegree = r := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [hyperGen]
    exact natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (mem_range.1 hk))
  · simp only [coeff_hyperGen, le_refl, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right, mul_one]
    exact_mod_cast (Nat.choose_pos h₁).ne'

/-- **The hypergeometric generating polynomial is a Poisson binomial one**: for
`r ≤ min(n₁, n₂)` there are `q₁, …, q_r ∈ [0, 1]` whose Poisson binomial generating polynomial has
the hypergeometric weights as coefficients. -/
theorem exists_coeff_poissonBinomialPoly_eq_hyperMass {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂) :
    ∃ q : Fin r → I, ∀ k, (poissonBinomialPoly q).coeff k = hyperMass n₁ n₂ r k := by
  set N : ℝ := (((n₁ + n₂).choose r : ℕ) : ℝ)
  have hN : 0 < N := by
    simp only [N]; exact_mod_cast Nat.choose_pos (h₁.trans (Nat.le_add_right _ _))
  set P := C (1 / N) * hyperGen n₁ n₂ r
  have hdeg : P.natDegree = r := by
    rw [natDegree_C_mul (by positivity), natDegree_hyperGen h₁]
  have hs : P.Splits := (Splits.C _).mul (splits_hyperGen h₁ h₂)
  have hcoeff : ∀ k, P.coeff k = hyperMass n₁ n₂ r k := fun k => by
    simp only [P, coeff_C_mul, coeff_hyperGen, hyperMass]
    split_ifs <;> simp [N]; ring
  have hc : ∀ k, 0 ≤ P.coeff k := fun k => by
    rw [hcoeff, hyperMass]; split_ifs <;> positivity
  have h1 : P.eval 1 = 1 := by
    simp only [P, eval_mul, eval_C, eval_one_hyperGen]
    exact one_div_mul_cancel hN.ne'
  obtain ⟨q, hq⟩ := exists_poissonBinomialPoly_eq hdeg hs hc h1
  exact ⟨q, fun k => by rw [hq, hcoeff]⟩

/-- **Theorem A of Ehm (1991)** (which cites Lemma 1 of Vatutin and Mikhailov 1982): for
`r ≤ min(n₁, n₂)` the hypergeometric law is the law of a sum of `r` independent Bernoulli
variables; there are `q₁, …, q_r ∈ [0, 1]` with `P(q) = H(n₁, n₂, r)`. -/
theorem exists_poissonBinomial_eq_hypergeometric {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂) :
    ∃ q : Fin r → I, poissonBinomial q = hypergeometric n₁ n₂ r ∧
      ∀ k, (poissonBinomialPoly q).coeff k = hyperMass n₁ n₂ r k := by
  obtain ⟨q, hq⟩ := exists_coeff_poissonBinomialPoly_eq_hyperMass h₁ h₂
  refine ⟨q, Measure.ext_of_singleton fun k => ?_, hq⟩
  rw [hypergeometric_singleton, ← ofReal_measureReal,
    (measureReal_poissonBinomial_singleton q k).1, hq]

end PoissonBinomial

end CausalInference
