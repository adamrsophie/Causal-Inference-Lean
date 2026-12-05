/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Designs.Randomized.PopulationSequence

/-!
# Arm moments in finite population sequences

## Main definitions

* `PopulationSequence.armMean`: the mean of a fixed vector in the designated arm.

## Main results

* `PopulationSequence.arm_mean_consistent`: arm means concentrate around their population
  means by the Neyman variance bound.

## References

* X. Li and P. Ding (2017), General Forms of Finite Population Central Limit Theorems
  with Applications to Causal Inference, Journal of the American Statistical Association.
-/

@[expose] public section

namespace CausalInference.Randomized

open Filter Finset
open scoped Topology

namespace PopulationSequence

variable (P : PopulationSequence)

/-- The size of the designated arm, with `true` denoting treatment. -/
def armSize (z : Bool) (k : ℕ) : ℕ := if z then P.n1 k else P.n0 k

/-- The indicator of membership in the designated arm. -/
def armInd {ι : Type*} (z : Bool) (a : ι → Bool) (i : ι) : ℝ :=
  if z then treatInd a i else 1 - treatInd a i

/-- The designated arm mean of a fixed vector using the design arm size. -/
noncomputable def armMean (z : Bool) (v : ∀ k, P.Unit k → ℝ)
    (k : ℕ) (a : P.Unit k → Bool) : ℝ :=
  regressionArmMean (armInd z a) (P.armSize z k) (v k)

/-- Both complete design arm sizes are positive. -/
theorem arm_size_pos (z : Bool) (k : ℕ) : 0 < P.armSize z k := by
  cases z
  · simpa [armSize] using Nat.lt_of_lt_of_le (by decide : 0 < 2) (P.two_le_n0 k)
  · simpa [armSize] using Nat.lt_of_lt_of_le (by decide : 0 < 2) (P.two_le_n1 k)

/-- Both arm counts on the support are equal to the specified design arm sizes. -/
theorem design_counts (k : ℕ) {a : P.Unit k → Bool} (ha : a ∈ (P.design k).support) :
    numTreated a = P.n1 k ∧ Fintype.card (P.Unit k) - numTreated a = P.n0 k := by
  change a ∈ completeSupport (P.n1 k) at ha
  have h := mem_completeSupport.mp ha
  have := P.arm_sum k
  exact ⟨h, by omega⟩

/-- On the complete design support, the arm indicators sum to the specified arm size. -/
theorem sum_arm_ind (z : Bool) (k : ℕ) {a : P.Unit k → Bool}
    (ha : a ∈ (P.design k).support) : ∑ i, armInd z a i = (P.armSize z k : ℝ) := by
  obtain ⟨h, _⟩ := P.design_counts k ha
  have hs : (P.n1 k : ℝ) + (P.n0 k : ℝ) = Fintype.card (P.Unit k) := by
    exact_mod_cast P.arm_sum k
  cases z
  · simp only [armSize, armInd, Bool.false_eq_true, ↓reduceIte, sum_sub_distrib,
      ← numTreated_eq_sum, h, sum_const, card_univ, nsmul_eq_mul, mul_one]
    linarith
  · simp [armSize, armInd, ← numTreated_eq_sum, h]

/-- The variance with divisor `N - 1` is at most twice the raw second moment if `N ≥ 2`. -/
theorem pop_var_le_two_second_moment {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (hN : 1 < Fintype.card ι) : popVar v ≤ 2 * popMean (fun i => v i ^ 2) := by
  have hNr : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hN2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
  have hp : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  rw [popVar, sum_sq_sub_popMean v (by omega), popMean]
  calc
    _ ≤ ((Fintype.card ι : ℝ) - 1)⁻¹ * ∑ i, v i ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sub_le_self _ (mul_nonneg (by positivity) (sq_nonneg _))
    _ ≤ _ := by
      have h₁ : 0 < (Fintype.card ι : ℝ) - 1 := by linarith
      rw [← div_eq_inv_mul, div_le_iff₀ h₁, mul_left_comm, mul_assoc,
        ← div_eq_inv_mul, le_div_iff₀ (show 0 < (Fintype.card ι : ℝ) by linarith)]
      nlinarith only [mul_nonneg hp (sub_nonneg.mpr hN2)]

private theorem single_arm_diff (z : Bool) {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (n1 n0 : ℕ) (a : ι → Bool) :
    (PotentialOutcomes.diffInMeans
      ⟨(fun i => if z then v i else 0), (fun i => if z then 0 else v i)⟩ n1 n0 a) =
      (if z then 1 else -1) *
        regressionArmMean (armInd z a) (if z then n1 else n0) v := by
  let q : PotentialOutcomes ι := ⟨fun i => if z then v i else 0, fun i => if z then 0 else v i⟩
  have h₁ (i : ι) : treatInd a i * q.observed a i = treatInd a i * q.y1 i := by
    cases h : a i <;> simp [treatInd, PotentialOutcomes.observed, h]
  have h₀ (i : ι) : (1 - treatInd a i) * q.observed a i = (1 - treatInd a i) * q.y0 i := by
    cases h : a i <;> simp [treatInd, PotentialOutcomes.observed, h]
  change q.diffInMeans n1 n0 a = _
  unfold PotentialOutcomes.diffInMeans
  simp only [h₁, h₀]
  cases z <;> simp [q, regressionArmMean, armInd]

private theorem arm_mean_mse_le (z : Bool) (v : ∀ k, P.Unit k → ℝ) (k : ℕ) :
    (P.design k).expect (fun a => (P.armMean z v k a - popMean (v k)) ^ 2) ≤
      popVar (v k) / P.armSize z k := by
  let Q : PopulationSequence := { P with outcomes := fun j =>
    ⟨fun i => if z then v j i else 0, fun i => if z then 0 else v j i⟩ }
  let q := Q.outcomes k
  let f := q.diffInMeans (P.n1 k) (P.n0 k)
  have hN : 1 < Fintype.card (P.Unit k) := by
    have := P.arm_sum k
    have := P.two_le_n1 k
    omega
  have hQ : q.varTreated / P.n1 k + q.varControl / P.n0 k = popVar (v k) / P.armSize z k := by
    have hz := popVar_const (ι := P.Unit k) 0 (fun _ => 0) (fun _ => rfl) hN
    cases z <;> simp [q, Q, armSize, PotentialOutcomes.varTreated, PotentialOutcomes.varControl, hz]
  have hd (a : P.Unit k → Bool) : f a = (if z then 1 else -1) * P.armMean z v k a :=
    single_arm_diff z (v k) _ _ a
  have he : q.ate = (if z then 1 else -1) * popMean (v k) := by
    cases z <;> simp [q, Q, PotentialOutcomes.ate, PotentialOutcomes.unitEffect, popMean]
  have ht : 0 < P.n1 k := P.arm_size_pos true k
  have hc : 0 < P.n0 k := P.arm_size_pos false k
  calc
    _ = (P.design k).expect (fun a => (f a - q.ate) ^ 2) := by
      apply Design.expect_congr
      intro a _
      rw [hd, he]
      cases z <;> simp
      ring
    _ = (P.design k).variance f :=
      ((P.design k).variance_eq_of_expect f q.ate
        (complete_diffInMeans_unbiased q (P.arm_sum k) ht hc)).symm
    _ ≤ _ := hQ ▸ neyman_variance_le q (P.arm_sum k) ht hc

/-- Under complete randomization, the arm mean squared error vanishes for a fixed vector
with bounded population variances when the arm size diverges. -/
theorem arm_mean_mse_tendsto_zero (z : Bool) (v : ∀ k, P.Unit k → ℝ) (M : ℝ)
    (hv : ∀ k, popVar (v k) ≤ M) (hn : Tendsto (P.armSize z) atTop atTop) :
    Tendsto (fun k => (P.design k).expect (fun a => (P.armMean z v k a - popMean (v k)) ^ 2))
      atTop (𝓝 0) :=
    squeeze_zero (fun k => (P.design k).expect_nonneg fun _ _ => sq_nonneg _)
      (fun k => (P.arm_mean_mse_le z v k).trans
        (div_le_div_of_nonneg_right (hv k) (Nat.cast_nonneg _)))
      ((tendsto_const_div_atTop_nhds_zero_nat M).comp hn)

/-- Squared error decomposes into variance and squared bias under a finite design. -/
theorem design_mse_eq {ι : Type*} (d : Design ι) (f : (ι → Bool) → ℝ) (t : ℝ) :
    d.expect (fun a => (f a - t) ^ 2) = d.variance f + (d.expect f - t) ^ 2 := by
  rw [d.expect_congr (g := fun a => (f a ^ 2 - (2 * t) * f a) + t ^ 2)
    (fun _ _ => by ring), d.expect_add, d.expect_sub, d.expect_mul_left, d.expect_const,
    d.variance_eq]
  ring

/-- Vanishing mean squared error implies vanishing variance under the sequence of designs. -/
theorem variance_tendsto_of_mse {f : ∀ k, (P.Unit k → Bool) → ℝ} {t : ℕ → ℝ}
    (h : Tendsto (fun k => (P.design k).expect (fun a => (f k a - t k) ^ 2)) atTop (𝓝 0)) :
    Tendsto (fun k => (P.design k).variance (f k)) atTop (𝓝 0) := by
  refine squeeze_zero (fun k => (P.design k).variance_nonneg _) (fun k => ?_) h
  rw [design_mse_eq]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Vanishing mean squared error implies design consistency by Chebyshev and the
vanishing difference between the design mean and target. -/
theorem consistent_of_mse {f : ∀ k, (P.Unit k → Bool) → ℝ} {t : ℕ → ℝ}
    (h : Tendsto (fun k => (P.design k).expect (fun a => (f k a - t k) ^ 2)) atTop (𝓝 0)) :
    P.IsDesignConsistent f t := by
  intro ε hε
  have hδ : 0 < ε / 2 := by positivity
  have hs := h.eventually (gt_mem_nhds (pow_pos hδ 2))
  have hv := P.variance_tendsto_of_mse h
  refine squeeze_zero' (g := fun k => (P.design k).variance (f k) / (ε / 2) ^ 2)
    (Eventually.of_forall (fun k => (P.design k).prob_nonneg _)) ?_
    (by simpa only [zero_div] using hv.div_const ((ε / 2) ^ 2))
  filter_upwards [hs] with k hk
  have hb : |(P.design k).expect (f k) - t k| < ε / 2 := by
    rw [design_mse_eq] at hk
    by_contra! he
    have hp := pow_le_pow_left₀ hδ.le he 2
    rw [sq_abs] at hp
    linarith [hk, (P.design k).variance_nonneg (f k)]
  calc
    _ ≤ (P.design k).prob (fun a => ε / 2 ≤ |f k a - (P.design k).expect (f k)|) := by
      apply Design.prob_mono
      intro a _ ha
      have := abs_sub_le (f k a) ((P.design k).expect (f k)) (t k)
      linarith
    _ ≤ _ := (P.design k).prob_abs_sub_expect_le_variance_div_sq _ hδ

/-- Under complete randomization, an arm mean of a fixed vector is consistent for its population
mean if the population variances are bounded and the size of that arm diverges. -/
theorem arm_mean_consistent (z : Bool) (v : ∀ k, P.Unit k → ℝ) (M : ℝ)
    (hv : ∀ k, popVar (v k) ≤ M) (hn : Tendsto (P.armSize z) atTop atTop) :
    P.IsDesignConsistent (P.armMean z v) (fun k => popMean (v k)) :=
  P.consistent_of_mse (P.arm_mean_mse_tendsto_zero z v M hv hn)

/-- A union of two asymptotically negligible events is asymptotically negligible. -/
theorem tendsto_prob_or {A B : ∀ k, (P.Unit k → Bool) → Prop}
    [∀ k, DecidablePred (A k)] [∀ k, DecidablePred (B k)]
    (hA : Tendsto (fun k => (P.design k).prob (A k)) atTop (𝓝 0))
    (hB : Tendsto (fun k => (P.design k).prob (B k)) atTop (𝓝 0)) :
    Tendsto (fun k => (P.design k).prob (fun a => A k a ∨ B k a)) atTop (𝓝 0) := by
  refine squeeze_zero (fun k => (P.design k).prob_nonneg _)
    (g := fun k => (P.design k).prob (A k) + (P.design k).prob (B k))
    (fun k => ?_) (by simpa only [add_zero] using hA.add hB)
  rw [Design.prob, Design.prob, Design.prob, ← Design.expect_add]
  apply Design.expect_mono
  intro a _
  by_cases ha : A k a <;> by_cases hb : B k a <;> simp [ha, hb]

/-- A conclusion holds in design probability if it holds on the support whenever two
consistent inputs are sufficiently close to their targets. -/
theorem consistent_of_two {f g w : ∀ k, (P.Unit k → Bool) → ℝ} {t u v : ℕ → ℝ}
    (hf : P.IsDesignConsistent f t) (hg : P.IsDesignConsistent g u)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ k a, a ∈ (P.design k).support →
      |f k a - t k| < δ → |g k a - u k| < δ → |w k a - v k| < ε) :
    P.IsDesignConsistent w v := by
  intro ε hε
  obtain ⟨δ, hδ, himp⟩ := h ε hε
  refine squeeze_zero (fun k => (P.design k).prob_nonneg _) (fun k => ?_)
    (P.tendsto_prob_or (hf δ hδ) (hg δ hδ))
  apply Design.prob_mono
  intro a ha hw
  by_contra! hbad
  exact (not_lt_of_ge hw) (himp k a ha hbad.1 hbad.2)

/-- The difference of two consistent statistics is consistent for the difference in targets. -/
theorem consistent_sub {f g : ∀ k, (P.Unit k → Bool) → ℝ} {t u : ℕ → ℝ}
    (hf : P.IsDesignConsistent f t) (hg : P.IsDesignConsistent g u) :
    P.IsDesignConsistent (fun k a => f k a - g k a) (fun k => t k - u k) := by
  apply P.consistent_of_two hf hg
  intro ε hε
  refine ⟨ε / 2, by positivity, fun k a _ h₁ h₂ => ?_⟩
  have h := abs_sub_le (f k a - t k) 0 (g k a - u k)
  rw [sub_zero, zero_sub, abs_neg] at h
  rw [show f k a - g k a - (t k - u k) = (f k a - t k) - (g k a - u k) by ring]
  linarith

/-- The product of consistent statistics with uniformly bounded targets is consistent
for the product of the targets. -/
theorem consistent_mul {f g : ∀ k, (P.Unit k → Bool) → ℝ} {t u : ℕ → ℝ}
    (hf : P.IsDesignConsistent f t) (hg : P.IsDesignConsistent g u)
    (M : ℝ) (hM : 0 ≤ M) (ht : ∀ k, |t k| ≤ M) (hu : ∀ k, |u k| ≤ M) :
    P.IsDesignConsistent (fun k a => f k a * g k a) (fun k => t k * u k) := by
  apply P.consistent_of_two hf hg
  intro ε hε
  let δ := min 1 (ε / (2 * (2 * M + 1)))
  have hden : 0 < 2 * (2 * M + 1) := by linarith
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε hden)
  refine ⟨δ, hδ, fun k a _ h₁ h₂ => ?_⟩
  have hf' : |f k a| ≤ M + 1 := by
    have h := abs_sub_le (f k a) (t k) 0
    simp only [sub_zero] at h
    have := h₁.trans_le (min_le_left _ _)
    linarith [ht k]
  have h₁' := mul_le_mul h₁.le (hu k) (abs_nonneg _) hδ.le
  have h₂' := mul_le_mul h₂.le hf' (abs_nonneg _) hδ.le
  have hδ' : δ * (2 * (2 * M + 1)) ≤ ε :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  rw [show f k a * g k a - t k * u k =
    (f k a - t k) * u k + (g k a - u k) * f k a by ring]
  apply (abs_add_le _ _).trans_lt
  simp only [abs_mul]
  linarith

/-- Uniformly positive denominators and bounded target ratios give consistency of the
ratio, with no restriction on the sample statistic where its denominator vanishes. -/
theorem consistent_div {f g : ∀ k, (P.Unit k → Bool) → ℝ} {t u : ℕ → ℝ}
    (hf : P.IsDesignConsistent f t) (hg : P.IsDesignConsistent g u)
    (c M : ℝ) (hc : 0 < c) (hM : 0 ≤ M)
    (hu : ∀ k, c ≤ u k) (ht : ∀ k, |t k / u k| ≤ M) :
    P.IsDesignConsistent (fun k a => f k a / g k a) (fun k => t k / u k) := by
  apply P.consistent_of_two hf hg
  intro ε hε
  let δ := min (c / 2) (ε * c / (4 * (1 + M)))
  have hden : 0 < 4 * (1 + M) := by linarith
  have hδ : 0 < δ := lt_min (by positivity) (div_pos (mul_pos hε hc) hden)
  refine ⟨δ, hδ, ?_⟩
  intro k a _ h₁ h₂
  have hg' : c / 2 < g k a := by
    have h := (abs_lt.mp (h₂.trans_le (min_le_left _ _))).1
    linarith [hu k]
  have hgp : 0 < g k a := by linarith
  have hup : 0 < u k := hc.trans_le (hu k)
  have hδ' : δ * (4 * (1 + M)) ≤ ε * c :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  rw [show f k a / g k a - t k / u k =
    ((f k a - t k) + (u k - g k a) * (t k / u k)) / g k a by
      field_simp [hgp.ne', hup.ne']
      ring]
  rw [abs_div, abs_of_pos hgp, div_lt_iff₀ hgp]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_sub_comm (u k)]
  have hm := mul_le_mul h₂.le (ht k) (abs_nonneg _) hδ.le
  nlinarith only [hδ', hm, h₁.le, mul_pos hε (sub_pos.mpr hg'), mul_pos hε hc]

end PopulationSequence

end CausalInference.Randomized
