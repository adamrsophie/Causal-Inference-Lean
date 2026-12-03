/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.EntropyExistence
public import CausalInference.PopulationAdjustment.EffectiveSampleSize

/-!
# Choosing balancing weights

Weights `q` on the units of a study that sum to one and balance the centered features `Δᵢ` can
be chosen to minimize a divergence from the uniform weights or to maximize the effective sample
size `1 / ∑ᵢ qᵢ²`.

* **Entropy balancing.** The entropy balancing weights are the unique minimizer of the divergence
  `∑ᵢ qᵢ log(n qᵢ)` from the uniform weights, and they are the normalized exponential tilts
  `exp(βᵀxᵢ) / ∑ⱼ exp(βᵀxⱼ)`.
* **Largest effective sample size.** The feasible set is compact and convex, so on a nonempty
  feasible set `∑ᵢ qᵢ²` has a minimizer, unique by strict convexity (`essWeights`). Weights
  `wᵢ = α + βᵀxᵢ` affine in the features that sum to one and balance satisfy
  `∑ᵢ vᵢ² = ∑ᵢ wᵢ² + ∑ᵢ (vᵢ - wᵢ)²` for every such `v`; nonnegative affine weights are therefore
  `essWeights`. When the covariance `S` of the features is invertible the Lagrange weights
  `wᵢ = (1/n)(1 + (xᵢ - x̄)ᵀ S⁻¹ (t - x̄))` are such affine weights.
* **Comparison.** The effective sample size of entropy balancing is at most that of `essWeights`,
  with equality only when the two weights coincide.
* **Several studies.** Separately balanced weights mix to weights balancing the pooled data, so
  the weights of largest effective sample size on the pooled data have an effective sample size
  at least the sum of the separate ones; weights balancing two targets mix to weights balancing
  the mixed target; the variance of a mixture of two populations is the average of their
  variances only when the mixture is trivial or the means agree.

## Main definitions

* `sumSq q`, `klUniform q`, `essWeights Δ`.
* `featureMean x`, `featureCov x`, `lagrangeWeights x t`.

## Main results

* `balancingWeights_isMinOn_klUniform`, `entropyWeights_sub_eq_normalizedWeights`.
* `isCompact_balancingSet`, `exists_isMinOn_sumSq`, `eq_of_isMinOn_sumSq`,
  `essWeights_isMinOn`.
* `sumSq_eq_add_of_affine`, `eq_essWeights_of_affine`, `lagrangeWeights_spec`.
* `ess_balancingWeights_le`, `ess_balancingWeights_lt`.
* `sum_elim_mem_balancingSet`, `ess_add_le_ess_essWeights`, `mix_mem_balancingSet_sub`,
  `mixture_variance`.

## References

* M. Belger, A. Brnabic, Z. Kadziola, H. Petto and D. Faries, two abstracts in Value in Health 18
  (2015), A31-A32 and A33.
* J. Hainmueller, *Entropy balancing for causal effects: a multivariate reweighting method to
  produce balanced samples in observational studies*, Political Analysis 20 (2012).
-/

@[expose] public section

open Finset Matrix

namespace CausalInference

namespace PopulationAdjustment

variable {ι : Type*} [Fintype ι] {p : ℕ}

/-- The sum of squared weights `∑ᵢ qᵢ²`. -/
noncomputable def sumSq (q : ι → ℝ) : ℝ := ∑ i, q i ^ 2

theorem sumSq_nonneg (q : ι → ℝ) : 0 ≤ sumSq q := sum_nonneg fun _ _ => sq_nonneg _

theorem eq_of_sumSq_sub_eq_zero {q r : ι → ℝ} (h : sumSq (q - r) = 0) : q = r := by
  funext i
  have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ((q - r) i)).1 h i (mem_univ i)
  simpa [sub_eq_zero] using this

/-- **The effective sample size of normalized weights** is `1 / ∑ᵢ qᵢ²`. -/
theorem ess_eq_one_div_sumSq {q : ι → ℝ} (hq : ∑ i, q i = 1) : ess q = 1 / sumSq q := by
  rw [ess, hq, one_pow, sumSq]

theorem sumSq_pos {q : ι → ℝ} (hq : ∑ i, q i = 1) : 0 < sumSq q := by
  rcases (sumSq_nonneg q).lt_or_eq with h | h
  · exact h
  · have : q = 0 := eq_of_sumSq_sub_eq_zero (by simpa using h.symm)
    simp [this] at hq

/-! ### Entropy balancing and the divergence from uniform weights -/

/-- The divergence `∑ᵢ qᵢ log(n qᵢ)` of the weights `q` from the uniform weights `1 / n`. -/
noncomputable def klUniform (q : ι → ℝ) : ℝ := ∑ i, q i * Real.log (Fintype.card ι * q i)

theorem klUniform_eq [Nonempty ι] {q : ι → ℝ} (hq : ∑ i, q i = 1) :
    klUniform q = negEntropy q + Real.log (Fintype.card ι) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : ∀ i, q i * Real.log (Fintype.card ι * q i) =
      q i * Real.log (q i) + q i * Real.log (Fintype.card ι) := fun i => by
    by_cases hi : q i = 0
    · simp [hi]
    · rw [Real.log_mul hn hi]; ring
  rw [klUniform, sum_congr rfl fun i _ => h i, sum_add_distrib, ← sum_mul, hq, one_mul,
    negEntropy]

variable {Δ : ι → Fin p → ℝ}

/-- **Entropy balancing minimizes the divergence from uniform weights** (the weights of Belger,
Brnabic, Kadziola, Petto and Faries 2015 chosen by entropy balancing): with a strictly
positive feasible point, the entropy balancing weights are the unique minimizer of
`∑ᵢ qᵢ log(n qᵢ)` over the probability vectors balancing the centered features. -/
theorem balancingWeights_isMinOn_klUniform (hpos : ∃ q ∈ balancingSet Δ, ∀ i, 0 < q i) :
    IsMinOn klUniform (balancingSet Δ) (balancingWeights Δ) ∧
      ∀ v ∈ balancingSet Δ, klUniform v ≤ klUniform (balancingWeights Δ) →
        v = balancingWeights Δ := by
  obtain ⟨-, h1, h3, h4⟩ := balancingWeights_isMinOn hpos
  have : Nonempty ι := nonempty_of_sum_eq_one h1.2.1
  refine ⟨fun v hv => ?_, fun v hv hle => h4 v hv ?_⟩
  · have h := h3 hv
    change negEntropy _ ≤ negEntropy _ at h
    change klUniform _ ≤ klUniform _
    rw [klUniform_eq hv.2.1, klUniform_eq h1.2.1]
    linarith
  · rw [klUniform_eq hv.2.1, klUniform_eq h1.2.1] at hle
    linarith

/-- **The entropy balancing weights are normalized exponential tilts**: for the features
`xᵢ` centered at `t`, `exp(βᵀ(xᵢ - t)) / ∑ⱼ exp(βᵀ(xⱼ - t)) = exp(βᵀxᵢ) / ∑ⱼ exp(βᵀxⱼ)`. -/
theorem entropyWeights_sub_eq_normalizedWeights (x : ι → Fin p → ℝ) (t β : Fin p → ℝ) :
    entropyWeights (fun i => x i - t) β = normalizedWeights fun i => Real.exp (β ⬝ᵥ x i) := by
  funext i
  have h : ∀ j, Real.exp (β ⬝ᵥ (x j - t)) = Real.exp (β ⬝ᵥ x j) * Real.exp (-(β ⬝ᵥ t)) :=
    fun j => by rw [dotProduct_sub, ← Real.exp_add]; ring_nf
  simp only [entropyWeights, partitionFunction, normalizedWeights, h, ← sum_mul]
  rw [mul_div_mul_right _ _ (Real.exp_pos _).ne']

/-! ### Weights of least sum of squares -/

/-- **Existence of weights of least sum of squares**: the feasible set is compact. -/
theorem isCompact_balancingSet : IsCompact (balancingSet Δ) := by
  have hclosed : IsClosed (balancingSet Δ) := by
    have e : balancingSet Δ = {q : ι → ℝ | ∀ i, 0 ≤ q i} ∩ {q | ∑ i, q i = 1} ∩
        {q | ∑ i, q i • (Δ i - 0) = 0} := by
      ext q; simp [balancingSet, MomentBalanced, and_assoc]
    rw [e]
    refine ((?_ : IsClosed _).inter ?_).inter ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  refine (isCompact_univ_pi fun _ : ι => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    hclosed fun q hq => Set.mem_univ_pi.2 fun i => ⟨hq.1 i, ?_⟩
  rw [← hq.2.1]
  exact single_le_sum (fun j _ => hq.1 j) (mem_univ i)

theorem exists_isMinOn_sumSq (hne : (balancingSet Δ).Nonempty) :
    ∃ q ∈ balancingSet Δ, IsMinOn sumSq (balancingSet Δ) q :=
  isCompact_balancingSet.exists_isMinOn hne
    (by unfold sumSq; fun_prop : Continuous (sumSq : (ι → ℝ) → ℝ)).continuousOn

theorem midpoint_mem_balancingSet {q r : ι → ℝ} (hq : q ∈ balancingSet Δ)
    (hr : r ∈ balancingSet Δ) : (fun i => (q i + r i) / 2) ∈ balancingSet Δ := by
  refine ⟨fun i => by linarith [hq.1 i, hr.1 i], ?_, ?_⟩
  · rw [← sum_div, sum_add_distrib, hq.2.1, hr.2.1]; norm_num
  · have h1 := hq.2.2
    have h2 := hr.2.2
    unfold MomentBalanced at h1 h2 ⊢
    simp only [add_smul, sum_add_distrib, div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹,
      ← smul_smul, ← smul_sum, h1, h2, smul_zero, add_zero]

/-- **Uniqueness of the weights of least sum of squares**: two minimizers of `∑ᵢ qᵢ²` over the
feasible set coincide, by strict convexity of the sum of squares. -/
theorem eq_of_isMinOn_sumSq {q r : ι → ℝ} (hq : q ∈ balancingSet Δ)
    (hqm : IsMinOn sumSq (balancingSet Δ) q) (hr : r ∈ balancingSet Δ)
    (hrm : IsMinOn sumSq (balancingSet Δ) r) : q = r := by
  have hm := midpoint_mem_balancingSet hq hr
  have e : sumSq (fun i => (q i + r i) / 2) = (sumSq q + sumSq r) / 2 - sumSq (q - r) / 4 := by
    simp only [sumSq, Pi.sub_apply]
    rw [← sum_add_distrib, sum_div, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h1 : sumSq q ≤ _ := hqm hm
  have h2 : sumSq r ≤ _ := hrm hm
  have h3 : sumSq q ≤ sumSq r := hqm hr
  have h4 : sumSq r ≤ sumSq q := hrm hq
  rw [e] at h1
  exact eq_of_sumSq_sub_eq_zero (le_antisymm (by linarith) (sumSq_nonneg _))

open Classical in
/-- The **weights of largest effective sample size**: the minimizer of `∑ᵢ qᵢ²` over the
feasible set when the feasible set is nonempty, and `0` otherwise. -/
noncomputable def essWeights (Δ : ι → Fin p → ℝ) : ι → ℝ :=
  if h : (balancingSet Δ).Nonempty then (exists_isMinOn_sumSq h).choose else 0

/-- **Existence and uniqueness of the weights of largest effective sample size**: on a nonempty
feasible set, `essWeights Δ` is feasible and is the unique minimizer of `∑ᵢ qᵢ²`, so it has the
largest effective sample size `1 / ∑ᵢ qᵢ²` among the feasible weights. -/
theorem essWeights_isMinOn (hne : (balancingSet Δ).Nonempty) :
    essWeights Δ ∈ balancingSet Δ ∧ IsMinOn sumSq (balancingSet Δ) (essWeights Δ) ∧
      (∀ q ∈ balancingSet Δ, IsMinOn sumSq (balancingSet Δ) q → q = essWeights Δ) ∧
      ∀ q ∈ balancingSet Δ, ess q ≤ ess (essWeights Δ) := by
  have h := (exists_isMinOn_sumSq hne).choose_spec
  simp only [essWeights, hne, ↓reduceDIte]
  refine ⟨h.1, h.2, fun q hq hqm => eq_of_isMinOn_sumSq hq hqm h.1 h.2, fun q hq => ?_⟩
  rw [ess_eq_one_div_sumSq hq.2.1, ess_eq_one_div_sumSq h.1.2.1]
  exact one_div_le_one_div_of_le (sumSq_pos h.1.2.1) (h.2 hq)

/-! ### Weights affine in the features -/

/-- **Affine weights have least sum of squares**: if `w` is affine in the features,
`wᵢ = α + βᵀxᵢ`, sums to one and balances the features at `t`, then every `v` with the same two
properties (of any sign) has `∑ᵢ vᵢ² = ∑ᵢ wᵢ² + ∑ᵢ (vᵢ - wᵢ)²`. -/
theorem sumSq_eq_add_of_affine {x : ι → Fin p → ℝ} {t : Fin p → ℝ} {w v : ι → ℝ} (α : ℝ)
    (β : Fin p → ℝ) (hw : ∀ i, w i = α + β ⬝ᵥ x i) (hw1 : ∑ i, w i = 1)
    (hwt : ∑ i, w i • x i = t) (hv1 : ∑ i, v i = 1) (hvt : ∑ i, v i • x i = t) :
    sumSq v = sumSq w + sumSq (v - w) := by
  have hcross : ∑ i, w i * (v i - w i) = 0 := by
    have h1 : ∑ i, (v i - w i) * (β ⬝ᵥ x i) = β ⬝ᵥ (∑ i, v i • x i - ∑ i, w i • x i) := by
      rw [← sum_sub_distrib, dotProduct_sum]
      exact sum_congr rfl fun i _ => by rw [← sub_smul, dotProduct_smul, smul_eq_mul]
    rw [hvt, hwt, sub_self, dotProduct_zero] at h1
    have h2 : ∑ i, (v i - w i) = 0 := by rw [sum_sub_distrib, hv1, hw1, sub_self]
    calc ∑ i, w i * (v i - w i) = α * ∑ i, (v i - w i) + ∑ i, (v i - w i) * (β ⬝ᵥ x i) := by
          rw [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by rw [hw]; ring
      _ = 0 := by rw [h1, h2]; ring
  simp only [sumSq, Pi.sub_apply]
  have : ∀ i, v i ^ 2 = w i ^ 2 + (v i - w i) ^ 2 + 2 * (w i * (v i - w i)) := fun i => by ring
  rw [sum_congr rfl fun i _ => this i, sum_add_distrib, sum_add_distrib, ← mul_sum, hcross]
  ring

/-- **Nonnegative affine weights are the weights of largest effective sample size**: if
`wᵢ = α + βᵀxᵢ` is a feasible probability vector balancing the features at `t`, then
`w = essWeights`, and `w` is even the unique minimizer of `∑ᵢ vᵢ²` among the weights of any sign
that sum to one and balance the features at `t`. -/
theorem eq_essWeights_of_affine {x : ι → Fin p → ℝ} {t : Fin p → ℝ} {w : ι → ℝ} (α : ℝ)
    (β : Fin p → ℝ) (hw : ∀ i, w i = α + β ⬝ᵥ x i)
    (hwB : w ∈ balancingSet fun i => x i - t) :
    w = essWeights (fun i => x i - t) ∧
      ∀ v : ι → ℝ, ∑ i, v i = 1 → ∑ i, v i • x i = t → sumSq v ≤ sumSq w → v = w := by
  obtain ⟨-, hw1, hwt⟩ := mem_balancingSet_sub_iff.1 hwB
  have hmin : IsMinOn sumSq (balancingSet fun i => x i - t) w := fun v hv => by
    obtain ⟨-, hv1, hvt⟩ := mem_balancingSet_sub_iff.1 hv
    simp only [Set.mem_ofPred_eq]
    rw [sumSq_eq_add_of_affine α β hw hw1 hwt hv1 hvt]
    linarith [sumSq_nonneg (v - w)]
  refine ⟨(essWeights_isMinOn ⟨w, hwB⟩).2.2.1 w hwB hmin, fun v hv1 hvt hle => ?_⟩
  rw [sumSq_eq_add_of_affine α β hw hw1 hwt hv1 hvt] at hle
  exact eq_of_sumSq_sub_eq_zero (le_antisymm (by linarith) (sumSq_nonneg _))

/-! ### The Lagrange closed form -/

/-- The mean `x̄ = (1/n) ∑ᵢ xᵢ` of the features. -/
noncomputable def featureMean (x : ι → Fin p → ℝ) : Fin p → ℝ :=
  (1 / (Fintype.card ι : ℝ)) • ∑ i, x i

/-- The covariance matrix `S = (1/n) ∑ᵢ (xᵢ - x̄)(xᵢ - x̄)ᵀ` of the features. -/
noncomputable def featureCov (x : ι → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (1 / (Fintype.card ι : ℝ)) • ∑ i, Matrix.vecMulVec (x i - featureMean x) (x i - featureMean x)

/-- The **Lagrange weights** `wᵢ = (1/n) (1 + (xᵢ - x̄)ᵀ S⁻¹ (t - x̄))`. -/
noncomputable def lagrangeWeights (x : ι → Fin p → ℝ) (t : Fin p → ℝ) (i : ι) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) *
    (1 + (x i - featureMean x) ⬝ᵥ ((featureCov x)⁻¹ *ᵥ (t - featureMean x)))

theorem sum_sub_featureMean [Nonempty ι] (x : ι → Fin p → ℝ) :
    ∑ i, (x i - featureMean x) = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_sub_distrib, sum_const, card_univ, featureMean, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_one_div_cancel hn, one_smul, sub_self]

/-- **The Lagrange closed form** (the weights of least sum of squares under the two linear
constraints): when the covariance matrix `S` of the features is invertible, the Lagrange
weights `wᵢ = (1/n) (1 + (xᵢ - x̄)ᵀ S⁻¹ (t - x̄))` sum to one, balance the features at `t` and are
affine in the features. -/
theorem lagrangeWeights_spec [Nonempty ι] (x : ι → Fin p → ℝ) (t : Fin p → ℝ)
    (hS : IsUnit (featureCov x).det) :
    ∑ i, lagrangeWeights x t i = 1 ∧ ∑ i, lagrangeWeights x t i • x i = t ∧
      ∀ i, lagrangeWeights x t i = (1 / (Fintype.card ι : ℝ)) *
        (1 - featureMean x ⬝ᵥ ((featureCov x)⁻¹ *ᵥ (t - featureMean x))) +
        ((1 / (Fintype.card ι : ℝ)) • ((featureCov x)⁻¹ *ᵥ (t - featureMean x))) ⬝ᵥ x i := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set m := featureMean x
  set γ := (featureCov x)⁻¹ *ᵥ (t - m)
  set d := fun i => x i - m
  have hd0 : ∑ i, d i = 0 := sum_sub_featureMean x
  have hdot0 : ∑ i, d i ⬝ᵥ γ = 0 := by rw [← sum_dotProduct, hd0, zero_dotProduct]
  -- `S γ = t - x̄`
  have hSγ : featureCov x *ᵥ γ = t - m := by
    simp only [γ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS, Matrix.one_mulVec]
  have hSγ' : (1 / (Fintype.card ι : ℝ)) • ∑ i, (d i ⬝ᵥ γ) • d i = t - m := by
    rw [← hSγ, featureCov, Matrix.smul_mulVec, Matrix.sum_mulVec]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  refine ⟨?_, ?_, fun i => ?_⟩
  · simp only [lagrangeWeights, ← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      mul_one]
    change 1 / (Fintype.card ι : ℝ) * (Fintype.card ι + ∑ i, d i ⬝ᵥ γ) = 1
    rw [hdot0, add_zero, one_div_mul_cancel hn]
  · have hx : ∀ i, x i = d i + m := fun i => by simp [d]
    have hsum : ∑ i, (d i ⬝ᵥ γ) • x i = ∑ i, (d i ⬝ᵥ γ) • d i := by
      simp only [hx, smul_add, sum_add_distrib, ← sum_smul, hdot0, zero_smul, add_zero]
    have hxs : (1 / (Fintype.card ι : ℝ)) • ∑ i, x i = m := rfl
    simp only [lagrangeWeights, mul_add, mul_one, add_smul, sum_add_distrib, ← smul_smul,
      ← smul_sum]
    change (1 / (Fintype.card ι : ℝ)) • ∑ i, x i +
      (1 / (Fintype.card ι : ℝ)) • ∑ i, (d i ⬝ᵥ γ) • x i = t
    rw [hxs, hsum, hSγ']
    abel
  · simp only [lagrangeWeights, smul_dotProduct, smul_eq_mul, sub_dotProduct]
    rw [dotProduct_comm (x i) γ, dotProduct_comm m γ]
    ring

/-! ### Comparison with entropy balancing -/

/-- **Entropy balancing has an effective sample size at most that of the weights of least sum
of squares**, with equality only when the two weights coincide: with a strictly positive
feasible point, `ess (balancingWeights Δ) ≤ ess (essWeights Δ)`, and equality forces
`balancingWeights Δ = essWeights Δ`. -/
theorem ess_balancingWeights_le (hpos : ∃ q ∈ balancingSet Δ, ∀ i, 0 < q i) :
    ess (balancingWeights Δ) ≤ ess (essWeights Δ) ∧
      (ess (balancingWeights Δ) = ess (essWeights Δ) → balancingWeights Δ = essWeights Δ) := by
  obtain ⟨-, hB, -, -⟩ := balancingWeights_isMinOn hpos
  obtain ⟨hE, hEm, huniq, hess⟩ := essWeights_isMinOn ⟨_, hB⟩
  refine ⟨hess _ hB, fun heq => huniq _ hB fun v hv => ?_⟩
  rw [ess_eq_one_div_sumSq hB.2.1, ess_eq_one_div_sumSq hE.2.1] at heq
  have h1 := sumSq_pos hB.2.1
  have h2 := sumSq_pos hE.2.1
  have : sumSq (balancingWeights Δ) = sumSq (essWeights Δ) := by
    field_simp at heq; linarith
  simp only [Set.mem_ofPred_eq, this]
  exact hEm hv

/-- **Strict comparison**: the effective sample size of entropy balancing is strictly smaller
than that of `essWeights Δ` unless the two weights coincide. -/
theorem ess_balancingWeights_lt (hpos : ∃ q ∈ balancingSet Δ, ∀ i, 0 < q i)
    (hne : balancingWeights Δ ≠ essWeights Δ) :
    ess (balancingWeights Δ) < ess (essWeights Δ) :=
  lt_of_le_of_ne (ess_balancingWeights_le hpos).1 fun h => hne ((ess_balancingWeights_le hpos).2 h)

/-! ### Several studies -/

section Studies

variable {κ : Type*} [Fintype κ] {Δ' : κ → Fin p → ℝ}

/-- **Mixing separately balanced weights balances the pooled data**: if `q` balances the
centered features `Δ` of one study and `r` those `Δ'` of another, then for `λ ∈ [0, 1]` the
weights `λ q` and `(1 - λ) r` on the pooled data balance the pooled features. -/
theorem sum_elim_mem_balancingSet {q : ι → ℝ} {r : κ → ℝ} (hq : q ∈ balancingSet Δ)
    (hr : r ∈ balancingSet Δ') {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    Sum.elim (fun i => l * q i) (fun k => (1 - l) * r k) ∈ balancingSet (Sum.elim Δ Δ') := by
  refine ⟨fun s => ?_, ?_, ?_⟩
  · rcases s with i | k
    · exact mul_nonneg hl0 (hq.1 i)
    · exact mul_nonneg (by linarith) (hr.1 k)
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, hq.2.1, hr.2.1]
    ring
  · have h1 := hq.2.2
    have h2 := hr.2.2
    unfold MomentBalanced at h1 h2 ⊢
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← smul_smul, ← smul_sum, h1, h2, smul_zero, add_zero]

/-- **Pooling is at least as efficient as separate balancing**: the weights of largest effective
sample size on the pooled data have an effective sample size at least the sum of the effective
sample sizes of any two separately balanced weight vectors. -/
theorem ess_add_le_ess_essWeights {q : ι → ℝ} {r : κ → ℝ} (hq : q ∈ balancingSet Δ)
    (hr : r ∈ balancingSet Δ') :
    ess q + ess r ≤ ess (essWeights (Sum.elim Δ Δ')) := by
  set a := sumSq q
  set b := sumSq r
  have ha := sumSq_pos hq.2.1
  have hb := sumSq_pos hr.2.1
  set l := b / (a + b)
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hmix := sum_elim_mem_balancingSet hq hr hl0 hl1
  obtain ⟨hE, hEm, -, -⟩ := essWeights_isMinOn ⟨_, hmix⟩
  have hval : sumSq (Sum.elim (fun i => l * q i) (fun k => (1 - l) * r k)) = a * b / (a + b) := by
    simp only [sumSq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_pow, ← mul_sum]
    change l ^ 2 * a + (1 - l) ^ 2 * b = a * b / (a + b)
    have hab : a + b ≠ 0 := by positivity
    rw [show 1 - l = a / (a + b) by simp only [l]; field_simp; ring]
    simp only [l]
    field_simp
    ring
  have hle : sumSq (essWeights (Sum.elim Δ Δ')) ≤ a * b / (a + b) := hval ▸ hEm hmix
  have hpos := sumSq_pos hE.2.1
  rw [ess_eq_one_div_sumSq hq.2.1, ess_eq_one_div_sumSq hr.2.1, ess_eq_one_div_sumSq hE.2.1]
  calc 1 / a + 1 / b = 1 / (a * b / (a + b)) := by
        have : a + b ≠ 0 := by positivity
        have ha' : a ≠ 0 := ha.ne'
        have hb' : b ≠ 0 := hb.ne'
        field_simp
        ring
    _ ≤ 1 / sumSq (essWeights (Sum.elim Δ Δ')) := one_div_le_one_div_of_le hpos hle

end Studies

/-- **Mixing targets**: if `q` balances the features `x` at `t₁` and `r` balances them at `t₂`,
then `λ q + (1 - λ) r` balances them at `λ t₁ + (1 - λ) t₂` for `λ ∈ [0, 1]`. -/
theorem mix_mem_balancingSet_sub {x : ι → Fin p → ℝ} {t₁ t₂ : Fin p → ℝ} {q r : ι → ℝ}
    (hq : q ∈ balancingSet fun i => x i - t₁) (hr : r ∈ balancingSet fun i => x i - t₂)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (fun i => l * q i + (1 - l) * r i) ∈ balancingSet fun i => x i - (l • t₁ + (1 - l) • t₂) := by
  obtain ⟨hq0, hq1, hqt⟩ := mem_balancingSet_sub_iff.1 hq
  obtain ⟨hr0, hr1, hrt⟩ := mem_balancingSet_sub_iff.1 hr
  refine mem_balancingSet_sub_iff.2 ⟨fun i => ?_, ?_, ?_⟩
  · have := hq0 i; have := hr0 i
    have : 0 ≤ 1 - l := by linarith
    positivity
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hq1, hr1]; ring
  · simp only [add_smul, sum_add_distrib, ← smul_smul, ← smul_sum, hqt, hrt]

/-- **The variance of a mixture**: a mixture with weight `λ` of two populations with means
`m₁, m₂` and variances `v₁, v₂` has variance `λ v₁ + (1 - λ) v₂ + λ (1 - λ) (m₁ - m₂)²`; it is
the average `λ v₁ + (1 - λ) v₂` of the variances exactly when `λ ∈ {0, 1}` or `m₁ = m₂`. -/
theorem mixture_variance (l m₁ m₂ v₁ v₂ : ℝ) :
    l * (v₁ + m₁ ^ 2) + (1 - l) * (v₂ + m₂ ^ 2) - (l * m₁ + (1 - l) * m₂) ^ 2 =
        l * v₁ + (1 - l) * v₂ + l * (1 - l) * (m₁ - m₂) ^ 2 ∧
      (l * (v₁ + m₁ ^ 2) + (1 - l) * (v₂ + m₂ ^ 2) - (l * m₁ + (1 - l) * m₂) ^ 2 =
        l * v₁ + (1 - l) * v₂ ↔ l = 0 ∨ l = 1 ∨ m₁ = m₂) := by
  have e : l * (v₁ + m₁ ^ 2) + (1 - l) * (v₂ + m₂ ^ 2) - (l * m₁ + (1 - l) * m₂) ^ 2 =
      l * v₁ + (1 - l) * v₂ + l * (1 - l) * (m₁ - m₂) ^ 2 := by ring
  refine ⟨e, ?_⟩
  rw [e, add_eq_left, mul_eq_zero, mul_eq_zero, sub_eq_zero, pow_eq_zero_iff two_ne_zero,
    sub_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h.symm)
    · exact Or.inr h

end PopulationAdjustment

end CausalInference
