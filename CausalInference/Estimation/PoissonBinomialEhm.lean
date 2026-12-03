/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialStein

/-!
# The solution of the binomial Stein equation

Let `b(k)` be the mass of `Bin(n, π)` with `0 < π < 1`, `B(y) = ∑_{k ≤ y} b(k)` and
`T(y) = ∑_{y < k ≤ n} b(k)`. For a point `a ≤ n`, the function `g_a` with `g_a(0) = 0` and
`g_a(y + 1) = b(a) (1{a ≤ y} - B(y)) / (π (n - y) b(y))` (with `y` capped at `n - 1`) solves the
Stein equation `π (n - x) g(x + 1) - (1 - π) x g(x) = 1{x = a} - b(a)` on `{0, …, n}`. Its
increment `g_a(j + 2) - g_a(j + 1)` is at most `0` off the diagonal `a = j + 1`, by the monotonicity
of `B(y) / ((n - y) b(y))` and `T(y) / ((n - y) b(y))`, and at most
`(1 - π^{n + 1} - (1 - π)^{n + 1}) / ((n + 1) π (1 - π))` on it, by comparison of each binomial
term with a term of `Bin(n + 1, π)`.

## Main definitions

* `binomialMass n π k`, `lowerMass n π y`, `upperMass n π y`.
* `ehmConst n π`, `ehmTerm n π m`.
* `steinValue n π a y`, `steinSolution n π a`.

## Main results

* `binomialMass_eq_binomialDensity`: `binomialMass` is `binomialDensity` at natural counts.
* `binomialMass_succ`, `sum_binomialMass`, `lowerMass_add_upperMass`.
* `lowerMass_mul_le`, `upperMass_mul_le`.
* `sum_ehmTerm`, `ehmConst_nonneg`.
* `steinSolution_spec`: the Stein equation.
* `steinSolution_sub_le`: the bound on the increments.

## References

* W. Ehm, *Binomial approximation to the Poisson binomial distribution*, Statistics &
  Probability Letters 11 (1991), 7-16.
-/

@[expose] public section

open Finset

namespace CausalInference

namespace PoissonBinomial

/-- The binomial mass `(n choose k) π^k (1 - π)^{n - k}`. -/
noncomputable def binomialMass (n : ℕ) (π : ℝ) (k : ℕ) : ℝ :=
  n.choose k * π ^ k * (1 - π) ^ (n - k)

/-- The lower tail `B(y) = ∑_{k ≤ y} b(k)` of the binomial mass. -/
noncomputable def lowerMass (n : ℕ) (π : ℝ) (y : ℕ) : ℝ :=
  ∑ k ∈ range (y + 1), binomialMass n π k

/-- The upper tail `T(y) = ∑_{y < k ≤ n} b(k)` of the binomial mass. -/
noncomputable def upperMass (n : ℕ) (π : ℝ) (y : ℕ) : ℝ :=
  ∑ k ∈ Ico (y + 1) (n + 1), binomialMass n π k

/-- The constant `(1 - π^{n + 1} - (1 - π)^{n + 1}) / ((n + 1) π (1 - π))` of Ehm's bound. -/
noncomputable def ehmConst (n : ℕ) (π : ℝ) : ℝ :=
  (1 - π ^ (n + 1) - (1 - π) ^ (n + 1)) / ((n + 1) * π * (1 - π))

/-- The binomial mass is the binomial density `NetworkMetaRegression.binomialDensity` (which takes
a real argument) at a natural count. -/
theorem binomialMass_eq_binomialDensity (n : ℕ) (π : ℝ) (k : ℕ) :
    binomialMass n π k = NetworkMetaRegression.binomialDensity n π k := by
  rw [binomialMass, NetworkMetaRegression.binomialDensity, Nat.floor_natCast]

variable {n : ℕ} {π : ℝ}

theorem binomialMass_succ {k : ℕ} (hk : k < n) :
    (1 - π) * (k + 1) * binomialMass n π (k + 1) = π * (n - k) * binomialMass n π k := by
  unfold binomialMass
  have hc : (n.choose (k + 1) : ℝ) * (k + 1) = n.choose k * (n - k) := by
    rw [← Nat.cast_sub hk.le]; exact_mod_cast Nat.choose_succ_right_eq n k
  obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
  rw [show k + 1 + m - k = m + 1 by omega, show k + 1 + m - (k + 1) = m by omega]
  linear_combination (π ^ (k + 1) * (1 - π) ^ (m + 1)) * hc

theorem binomialMass_pos (h0 : 0 < π) (h1 : π < 1) {k : ℕ} (hk : k ≤ n) :
    0 < binomialMass n π k := by
  have : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have : 0 < 1 - π := by linarith
  unfold binomialMass; positivity

theorem binomialMass_nonneg (h0 : 0 ≤ π) (h1 : π ≤ 1) (k : ℕ) : 0 ≤ binomialMass n π k := by
  have : 0 ≤ 1 - π := by linarith
  unfold binomialMass; positivity

theorem binomialMass_of_lt {k : ℕ} (hk : n < k) : binomialMass n π k = 0 := by
  simp [binomialMass, Nat.choose_eq_zero_of_lt hk]

theorem sum_binomialMass : ∑ k ∈ range (n + 1), binomialMass n π k = 1 := by
  have h := add_pow π (1 - π) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  exact sum_congr rfl fun k _ => by unfold binomialMass; ring

theorem lowerMass_add_upperMass {y : ℕ} (hy : y ≤ n) :
    lowerMass n π y + upperMass n π y = 1 := by
  rw [lowerMass, upperMass, sum_range_add_sum_Ico _ (by omega), sum_binomialMass]

theorem lowerMass_succ (y : ℕ) :
    lowerMass n π (y + 1) = lowerMass n π y + binomialMass n π (y + 1) := by
  rw [lowerMass, lowerMass, sum_range_succ]

/-- `B(j) (n - j - 1) π ≤ B(j + 1) (1 - π) (j + 1)` for `j + 2 ≤ n`. -/
theorem lowerMass_mul_le (h0 : 0 ≤ π) (h1 : π ≤ 1) {j : ℕ} (hj : j + 2 ≤ n) :
    lowerMass n π j * (n - j - 1) * π ≤ lowerMass n π (j + 1) * (1 - π) * (j + 1) := by
  have hsucc : lowerMass n π (j + 1) =
      ∑ k ∈ range (j + 1), binomialMass n π (k + 1) + binomialMass n π 0 := by
    rw [lowerMass, sum_range_succ']
  have hterm : ∀ k ∈ range (j + 1), binomialMass n π k * (n - j - 1) * π ≤
      binomialMass n π (k + 1) * (1 - π) * (j + 1) := fun k hk => by
    have hkj : k ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have hrel := binomialMass_succ (π := π) (show k < n by omega)
    have hb := binomialMass_nonneg (n := n) h0 h1 k
    have hkj' : (k : ℝ) ≤ j := by exact_mod_cast hkj
    have hjn : (j : ℝ) + 2 ≤ n := by exact_mod_cast hj
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have key : ((k : ℝ) + 1) * (binomialMass n π (k + 1) * (1 - π) * (j + 1) -
        binomialMass n π k * (n - j - 1) * π) =
        π * binomialMass n π k * ((j + 1) * (n - k) - (k + 1) * (n - j - 1)) := by
      linear_combination (j + 1 : ℝ) * hrel
    have hpos : 0 ≤ π * binomialMass n π k * ((j + 1) * (n - k) - (k + 1) * (n - j - 1)) := by
      apply mul_nonneg (mul_nonneg h0 hb); nlinarith
    have := (mul_nonneg_iff_of_pos_left hk1).1 (key ▸ hpos)
    linarith
  have h0' : 0 ≤ binomialMass n π 0 * (1 - π) * (j + 1) := by
    have := binomialMass_nonneg (n := n) h0 h1 0
    have : 0 ≤ 1 - π := by linarith
    positivity
  rw [hsucc, lowerMass, sum_mul, sum_mul, add_mul, add_mul, sum_mul, sum_mul]
  linarith [sum_le_sum hterm]

/-- `T(j + 1) (1 - π) (j + 1) ≤ T(j) (n - j - 1) π` for `j + 2 ≤ n`. -/
theorem upperMass_mul_le (h0 : 0 ≤ π) (h1 : π ≤ 1) {j : ℕ} (hj : j + 2 ≤ n) :
    upperMass n π (j + 1) * (1 - π) * (j + 1) ≤ upperMass n π j * (n - j - 1) * π := by
  have hshift : upperMass n π (j + 1) = ∑ k ∈ Ico (j + 1) n, binomialMass n π (k + 1) := by
    rw [upperMass, sum_Ico_add' (fun k => binomialMass n π k) (j + 1) n 1]
  have hsub : ∑ k ∈ Ico (j + 1) n, binomialMass n π k ≤ upperMass n π j :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (by omega))
      fun k _ _ => binomialMass_nonneg h0 h1 k
  have hterm : ∀ k ∈ Ico (j + 1) n, binomialMass n π (k + 1) * (1 - π) * (j + 1) ≤
      binomialMass n π k * (n - j - 1) * π := fun k hk => by
    obtain ⟨hk1, hk2⟩ := mem_Ico.1 hk
    have hrel := binomialMass_succ (π := π) hk2
    have hb := binomialMass_nonneg (n := n) h0 h1 k
    have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast hk1
    have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk2
    have hk1' : (0 : ℝ) < k + 1 := by positivity
    have key : ((k : ℝ) + 1) * (binomialMass n π k * (n - j - 1) * π -
        binomialMass n π (k + 1) * (1 - π) * (j + 1)) =
        π * binomialMass n π k * ((k + 1) * (n - j - 1) - (j + 1) * (n - k)) := by
      linear_combination (-(j + 1) : ℝ) * hrel
    have hpos : 0 ≤ π * binomialMass n π k * ((k + 1) * (n - j - 1) - (j + 1) * (n - k)) := by
      apply mul_nonneg (mul_nonneg h0 hb); nlinarith
    have := (mul_nonneg_iff_of_pos_left hk1').1 (key ▸ hpos)
    linarith
  have hmul : 0 ≤ ((n : ℝ) - j - 1) * π := by
    have : (j : ℝ) + 2 ≤ n := by exact_mod_cast hj
    apply mul_nonneg <;> linarith
  rw [hshift, sum_mul, sum_mul]
  calc ∑ k ∈ Ico (j + 1) n, binomialMass n π (k + 1) * (1 - π) * (j + 1)
      ≤ ∑ k ∈ Ico (j + 1) n, binomialMass n π k * (n - j - 1) * π := sum_le_sum hterm
    _ = (∑ k ∈ Ico (j + 1) n, binomialMass n π k) * ((n - j - 1) * π) := by
      rw [sum_mul]; exact sum_congr rfl fun k _ => by ring
    _ ≤ upperMass n π j * ((n - j - 1) * π) := mul_le_mul_of_nonneg_right hsub hmul
    _ = upperMass n π j * (n - j - 1) * π := by ring

/-! ### The constant of the bound -/

/-- The terms `e(m) = ((n + 1) choose m) π^m (1 - π)^{n + 1 - m} / ((n + 1) π (1 - π))`. -/
noncomputable def ehmTerm (n : ℕ) (π : ℝ) (m : ℕ) : ℝ :=
  (n + 1).choose m * π ^ m * (1 - π) ^ (n + 1 - m) / ((n + 1) * π * (1 - π))

theorem ehmTerm_nonneg (h0 : 0 < π) (h1 : π < 1) (m : ℕ) : 0 ≤ ehmTerm n π m := by
  have : 0 < 1 - π := by linarith
  unfold ehmTerm; positivity

/-- `e(k) (n + 1 - k) π = b(k)` for `k ≤ n`. -/
theorem ehmTerm_mul_sub (h0 : 0 < π) (h1 : π < 1) {k : ℕ} (hk : k ≤ n) :
    ehmTerm n π k * (n + 1 - k) * π = binomialMass n π k := by
  have hc : (n.choose k : ℝ) * (n + 1) = (n + 1).choose k * ((n + 1 - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_mul_succ_eq n k
  have h1' : 1 - π ≠ 0 := by linarith
  have hD : ((n : ℝ) + 1) * π * (1 - π) ≠ 0 := by
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    exact mul_ne_zero (mul_ne_zero this h0.ne') h1'
  unfold ehmTerm binomialMass
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hD]
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  rw [show k + m + 1 - k = m + 1 by omega, show k + m - k = m by omega] at *
  push_cast at hc ⊢
  linear_combination (-(π ^ (k + 1) * (1 - π) ^ (m + 1))) * hc

/-- `e(k + 1) (1 - π) (k + 1) = b(k)`. -/
theorem ehmTerm_succ_mul (h0 : 0 < π) (h1 : π < 1) {k : ℕ} (hk : k ≤ n) :
    ehmTerm n π (k + 1) * (1 - π) * (k + 1) = binomialMass n π k := by
  have hc : ((n : ℝ) + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have h1' : 1 - π ≠ 0 := by linarith
  have hD : ((n : ℝ) + 1) * π * (1 - π) ≠ 0 := by
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    exact mul_ne_zero (mul_ne_zero this h0.ne') h1'
  unfold ehmTerm binomialMass
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hD]
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  rw [show k + m + 1 - (k + 1) = m by omega, show k + m - k = m by omega]
  push_cast at hc ⊢
  linear_combination (-(π ^ (k + 1) * (1 - π) ^ (m + 1))) * hc

/-- **The constant of Ehm's bound as a sum**: `∑_{m = 1}^{n} e(m) = (1 - π^{n + 1} -
(1 - π)^{n + 1}) / ((n + 1) π (1 - π))`. -/
theorem sum_ehmTerm : ∑ m ∈ Ico 1 (n + 1), ehmTerm n π m = ehmConst n π := by
  have h := add_pow π (1 - π) (n + 1)
  rw [add_sub_cancel, one_pow, sum_range_succ, range_eq_Ico,
    sum_eq_sum_Ico_succ_bot (by omega)] at h
  simp only [Nat.choose_self, Nat.choose_zero_right, pow_zero, Nat.sub_self, Nat.sub_zero,
    Nat.cast_one, mul_one, one_mul] at h
  unfold ehmTerm ehmConst
  rw [← sum_div]
  congr 1
  have : ∑ m ∈ Ico 1 (n + 1), (n + 1).choose m * π ^ m * (1 - π) ^ (n + 1 - m) =
      ∑ m ∈ Ico (0 + 1) (n + 1), π ^ m * (1 - π) ^ (n + 1 - m) * ((n + 1).choose m : ℝ) :=
    sum_congr rfl fun m _ => by ring
  rw [this]
  push_cast at h ⊢
  linarith

theorem ehmConst_nonneg (h0 : 0 < π) (h1 : π < 1) : 0 ≤ ehmConst n π := by
  rw [← sum_ehmTerm]; exact sum_nonneg fun m _ => ehmTerm_nonneg h0 h1 m

/-! ### The solution of the Stein equation -/

/-- The value `F_a(y) = b(a) (1{a ≤ y} - B(y)) / (π (n - y) b(y))` of the solution. -/
noncomputable def steinValue (n : ℕ) (π : ℝ) (a y : ℕ) : ℝ :=
  binomialMass n π a * ((if a ≤ y then 1 else 0) - lowerMass n π y) /
    (π * (n - y) * binomialMass n π y)

/-- **The solution of the binomial Stein equation for a point** (Ehm 1991, Lemma 1):
`g_a(0) = 0`, `g_a(x + 1) = F_a(min x (n - 1))`. -/
noncomputable def steinSolution (n : ℕ) (π : ℝ) (a : ℕ) : ℕ → ℝ
  | 0 => 0
  | x + 1 => steinValue n π a (min x (n - 1))

theorem mul_steinSolution_succ (h0 : 0 < π) (h1 : π < 1) {a z : ℕ} (ha : a ≤ n) (hz : z ≤ n) :
    π * (n - z) * steinSolution n π a (z + 1) = binomialMass n π a *
      ((if a ≤ z then 1 else 0) - lowerMass n π z) / binomialMass n π z := by
  have hb := (binomialMass_pos (n := n) h0 h1 hz).ne'
  rcases hz.lt_or_eq with hz | hz
  · have hmin : min z (n - 1) = z := min_eq_left (by omega)
    have hnz : (n : ℝ) - z ≠ 0 := by
      have : (z : ℝ) < n := by exact_mod_cast hz
      linarith
    simp only [steinSolution, hmin, steinValue]
    field_simp
  · have hB : lowerMass n π z = 1 := by
      have := lowerMass_add_upperMass (n := n) (π := π) (y := n) le_rfl
      simp only [upperMass, Ico_self, sum_empty, add_zero] at this
      rw [hz]; exact this
    subst hz
    simp only [hB, ha, ↓reduceIte, sub_self, mul_zero, zero_div, zero_mul]

theorem mul_steinSolution (h0 : 0 < π) (h1 : π < 1) {a y : ℕ} (hy : y < n) :
    (1 - π) * (y + 1) * steinSolution n π a (y + 1) = binomialMass n π a *
      ((if a ≤ y then 1 else 0) - lowerMass n π y) / binomialMass n π (y + 1) := by
  have hb := (binomialMass_pos (n := n) h0 h1 hy.le).ne'
  have hb1 := (binomialMass_pos (n := n) h0 h1 (Nat.succ_le_of_lt hy)).ne'
  have hrel := binomialMass_succ (π := π) hy
  have hmin : min y (n - 1) = y := min_eq_left (by omega)
  have hnz : (n : ℝ) - y ≠ 0 := by
    have : (y : ℝ) < n := by exact_mod_cast hy
    linarith
  simp only [steinSolution, hmin, steinValue]
  rw [eq_div_iff hb1]
  field_simp
  linear_combination binomialMass n π a * ((if a ≤ y then 1 else 0) - lowerMass n π y) * hrel

/-- **The Stein equation**: for `a, x ≤ n`, `π (n - x) g_a(x + 1) - (1 - π) x g_a(x) =
1{x = a} - b(a)`. -/
theorem steinSolution_spec (h0 : 0 < π) (h1 : π < 1) {a x : ℕ} (ha : a ≤ n) (hx : x ≤ n) :
    π * (n - x) * steinSolution n π a (x + 1) - (1 - π) * x * steinSolution n π a x =
      (if x = a then 1 else 0) - binomialMass n π a := by
  rw [mul_steinSolution_succ h0 h1 ha hx]
  have hb := (binomialMass_pos (n := n) h0 h1 hx).ne'
  rcases x with _ | y
  · simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, lowerMass, zero_add,
      range_one, sum_singleton]
    by_cases ha0 : a = 0
    · subst ha0; simp only [le_refl, ite_true]; field_simp
    · simp only [show ¬ a ≤ 0 by omega, ite_false, show ¬ (0 = a) by omega]
      field_simp; ring
  · push_cast
    rw [mul_steinSolution h0 h1 (by omega), lowerMass_succ]
    rw [div_sub_div_same, div_eq_iff hb]
    by_cases hay : a = y + 1
    · subst hay
      simp only [le_refl, ite_true, show ¬ (y + 1 ≤ y) by omega, ite_false]
      ring
    · by_cases hay' : a ≤ y
      · simp only [hay', show a ≤ y + 1 by omega, ite_true, show ¬ (y + 1 = a) by omega,
          ite_false]
        ring
      · simp only [hay', show ¬ (a ≤ y + 1) by omega, ite_false, show ¬ (y + 1 = a) by omega]
        ring

/-! ### Increments of the solution -/

/-- **The increments of the solution** (Ehm 1991, Lemma 1): for `a ≤ n`, the increment
`g_a(j + 2) - g_a(j + 1)` is at most `0` when `a ≠ j + 1`, and at most
`(1 - π^{n + 1} - (1 - π)^{n + 1}) / ((n + 1) π (1 - π))` when `a = j + 1`. -/
theorem steinSolution_sub_le (h0 : 0 < π) (h1 : π < 1) {a : ℕ} (ha : a ≤ n) (j : ℕ) :
    steinSolution n π a (j + 2) - steinSolution n π a (j + 1) ≤
      if a = j + 1 then ehmConst n π else 0 := by
  have hc := ehmConst_nonneg (n := n) h0 h1
  have h0' := h0.le
  have h1' := h1.le
  by_cases hj : j + 2 ≤ n
  swap
  · have e1 : min (j + 1) (n - 1) = n - 1 := min_eq_right (by omega)
    have e2 : min j (n - 1) = n - 1 := min_eq_right (by omega)
    simp only [steinSolution, e1, e2, sub_self]
    split_ifs <;> linarith
  have e1 : min (j + 1) (n - 1) = j + 1 := min_eq_left (by omega)
  have e2 : min j (n - 1) = j := min_eq_left (by omega)
  simp only [steinSolution, e1, e2, steinValue]
  have hb0 := binomialMass_pos (n := n) h0 h1 (show j ≤ n by omega)
  have hb1 := binomialMass_pos (n := n) h0 h1 (show j + 1 ≤ n by omega)
  have hba := binomialMass_pos (n := n) h0 h1 ha
  have hrel := binomialMass_succ (π := π) (show j < n by omega)
  have hjn : (j : ℝ) + 2 ≤ n := by exact_mod_cast hj
  have hq : 0 < 1 - π := by linarith
  have hd0 : 0 < π * (n - j) * binomialMass n π j := by
    apply mul_pos (mul_pos h0 (by linarith)) hb0
  have hd1 : 0 < π * (n - (j + 1 : ℕ)) * binomialMass n π (j + 1) := by
    push_cast; apply mul_pos (mul_pos h0 (by linarith)) hb1
  -- `π (n - j) b(j) = (1 - π) (j + 1) b(j + 1)`
  have hd0' : π * (n - j) * binomialMass n π j = (1 - π) * (j + 1) * binomialMass n π (j + 1) := by
    linarith
  have hB := lowerMass_add_upperMass (n := n) (π := π) (show j ≤ n by omega)
  have hB1 := lowerMass_add_upperMass (n := n) (π := π) (show j + 1 ≤ n by omega)
  push_cast at hd1 ⊢
  rcases lt_trichotomy a (j + 1) with hlt | heq | hgt
  · -- `a ≤ j`: both values use the upper tail
    have haj : a ≤ j := by omega
    simp only [haj, show a ≤ j + 1 by omega, ite_true, show a ≠ j + 1 by omega, ite_false]
    rw [show (1 : ℝ) - lowerMass n π (j + 1) = upperMass n π (j + 1) by linarith,
      show (1 : ℝ) - lowerMass n π j = upperMass n π j by linarith, sub_nonpos, hd0',
      div_le_div_iff₀ hd1 (by positivity)]
    have hT := upperMass_mul_le (n := n) h0' h1' hj
    have hT0 : 0 ≤ upperMass n π j := by
      have := lowerMass_add_upperMass (n := n) (π := π) (show j ≤ n by omega)
      exact sum_nonneg fun k _ => binomialMass_nonneg h0' h1' k
    nlinarith [mul_le_mul_of_nonneg_left hT (mul_nonneg hba.le (mul_nonneg h0' hb1.le))]
  · -- `a = j + 1`: the diagonal increment
    subst heq
    simp only [le_refl, ite_true, show ¬ (j + 1 ≤ j) by omega, ite_false]
    rw [show (1 : ℝ) - lowerMass n π (j + 1) = upperMass n π (j + 1) by linarith, hd0']
    have hn1 : (0 : ℝ) < n - (j + 1) := by linarith
    have hval1 : binomialMass n π (j + 1) * upperMass n π (j + 1) /
        (π * (n - (j + 1)) * binomialMass n π (j + 1)) =
        upperMass n π (j + 1) / (π * (n - (j + 1))) := by
      field_simp
    have hval0 : binomialMass n π (j + 1) * (0 - lowerMass n π j) /
        ((1 - π) * (j + 1) * binomialMass n π (j + 1)) =
        -(lowerMass n π j / ((1 - π) * (j + 1))) := by
      field_simp
      ring
    rw [hval1, hval0, sub_neg_eq_add]
    -- termwise comparison with `e(m)`
    have hup : upperMass n π (j + 1) / (π * (n - (j + 1))) ≤
        ∑ m ∈ Ico (j + 2) (n + 1), ehmTerm n π m := by
      rw [upperMass, sum_div]
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hk1, hk2⟩ := mem_Ico.1 hk
      have hkn : k ≤ n := by omega
      have he := ehmTerm_mul_sub h0 h1 hkn
      have hen := ehmTerm_nonneg (n := n) h0 h1 k
      have hk' : (j : ℝ) + 2 ≤ k := by exact_mod_cast hk1
      have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
      rw [← he, div_le_iff₀ (mul_pos h0 hn1)]
      nlinarith [mul_nonneg hen h0.le]
    have hlow : lowerMass n π j / ((1 - π) * (j + 1)) ≤ ∑ m ∈ Ico 1 (j + 2), ehmTerm n π m := by
      rw [show Ico 1 (j + 2) = Ico (0 + 1) (j + 1 + 1) by rfl, ← sum_Ico_add', ← range_eq_Ico,
        lowerMass, sum_div]
      refine sum_le_sum fun k hk => ?_
      have hkj : k ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hk)
      have he := ehmTerm_succ_mul h0 h1 (show k ≤ n by omega)
      have hen := ehmTerm_nonneg (n := n) h0 h1 (k + 1)
      have hk' : (k : ℝ) ≤ j := by exact_mod_cast hkj
      rw [← he, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hen hq.le]
    have hsplit := sum_Ico_consecutive (ehmTerm n π) (show 1 ≤ j + 2 by omega)
      (show j + 2 ≤ n + 1 by omega)
    rw [sum_ehmTerm] at hsplit
    linarith
  · -- `a ≥ j + 2`: both values use the lower tail
    simp only [show ¬ a ≤ j by omega, show ¬ a ≤ j + 1 by omega, ite_false,
      show a ≠ j + 1 by omega]
    rw [hd0', sub_nonpos, div_le_div_iff₀ hd1 (by positivity)]
    have hL := lowerMass_mul_le (n := n) h0' h1' hj
    have hL0 : 0 ≤ lowerMass n π j := sum_nonneg fun k _ => binomialMass_nonneg h0' h1' k
    nlinarith [mul_le_mul_of_nonneg_left hL (mul_nonneg hba.le (mul_nonneg h0' hb1.le))]

end PoissonBinomial

end CausalInference
