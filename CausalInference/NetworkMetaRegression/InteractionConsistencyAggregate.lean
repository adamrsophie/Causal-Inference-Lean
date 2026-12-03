/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.GaussMarkov

/-!
# Interactions from aggregate data and from individual data

Donegan, Williamson, D'Alessandro, Garner and Tudur Smith combine individual patient data and
aggregate data in a network meta-analysis with a treatment by covariate interaction. In the
linear case the aggregate data of trial `j` estimate `δ + β z_j`, with `z_j` the mean covariate of
the trial, with variance `s_j`; individual data estimate the within trial slope `β` with variance
`w_k`. With a common interaction the generalized least squares estimate of `(δ, β)` has the
covariance `(Xᵀ V⁻¹ X)⁻¹` (`NetworkMetaAnalysis.covMatrix_glsEstimate`), and its second diagonal
entry is computed here.

* **What the aggregate data identify.** The aggregate design `(1, z_j)` has full column rank
  exactly when the mean covariates are not all equal (`injective_aggregateDesign_iff`). When all
  trials have the same mean covariate `c`, the aggregate data determine only `δ + β c`
  (`aggregateDesign_mulVec_eq_iff`).
* **Across trial information.** With aggregate data only, the variance of the estimated
  interaction is `(∑ 1/s_j) / D`, with
  `D = (∑ 1/s_j)(∑ z_j²/s_j) - (∑ z_j/s_j)² = ½ ∑_j ∑_k (z_j - z_k)² / (s_j s_k)`
  the weighted spread of the trial mean covariates (`variance_aggregateDesign`,
  `two_mul_covariateSpread`).
* **Adding individual data.** With individual data on any subset of trials the design has full
  column rank whatever the mean covariates (`injective_mixedDesign`), the variance of the
  interaction is `(∑ 1/s_j) / (D + (∑ 1/s_j)(∑ 1/w_k))` (`variance_mixedDesign`), and it is
  strictly smaller than with aggregate data only (`variance_mixedDesign_lt`).
* **Within and across trial interactions.** In the model
  `δ + β_w (x - z_j) + β_a z_j`, the mean over the individuals of a trial is `δ + β_a z_j`
  (`mean_splitPredictor`): the aggregate data carry no information on the within trial
  interaction `β_w`.

## Main definitions

* `aggregateDesign`, `mixedDesign`, `precisionSum`, `precisionFirst`, `precisionSecond`,
  `covariateSpread`, `splitPredictor`.

## Main results

* `injective_aggregateDesign_iff`, `aggregateDesign_mulVec_eq_iff`, `injective_mixedDesign`.
* `two_mul_covariateSpread`, `covariateSpread_pos_iff`.
* `variance_aggregateDesign`, `variance_mixedDesign`, `variance_mixedDesign_lt`.
* `mean_splitPredictor`.

## References

* S. Donegan, P. Williamson, U. D'Alessandro, P. Garner and C. Tudur Smith, *Combining
  individual patient data and aggregate data in mixed treatment comparison meta-analysis:
  individual patient data may be beneficial if only for a subset of trials*, Statistics in
  Medicine 32 (2013), 914 to 930.
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaRegression

open Matrix MeasureTheory ProbabilityTheory NetworkMetaAnalysis BiasAnalysis.MeasurementError

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The **aggregate data design**: trial `j` estimates `δ + β z_j`. -/
def aggregateDesign (z : ι → ℝ) : Matrix ι (Fin 2) ℝ := fun j => ![1, z j]

/-- The **mixed design**: the aggregate rows `(1, z_j)` and the individual data rows `(0, 1)`,
each an estimate of the within trial slope. -/
def mixedDesign (z : ι → ℝ) : Matrix (ι ⊕ κ) (Fin 2) ℝ :=
  Matrix.of fun i => Sum.elim (fun j => ![1, z j]) (fun _ => ![0, 1]) i

omit [Fintype ι] [Fintype κ] in
@[simp] theorem mixedDesign_inl (z : ι → ℝ) (j : ι) :
    mixedDesign (κ := κ) z (Sum.inl j) = ![1, z j] := rfl

omit [Fintype ι] [Fintype κ] in
@[simp] theorem mixedDesign_inr (z : ι → ℝ) (k : κ) :
    mixedDesign (κ := κ) z (Sum.inr k) = ![0, 1] := rfl

/-- The total precision `∑ 1/s_j`. -/
noncomputable def precisionSum (s : ι → ℝ) : ℝ := ∑ j, (s j)⁻¹

/-- The precision weighted sum `∑ z_j / s_j`. -/
noncomputable def precisionFirst (z s : ι → ℝ) : ℝ := ∑ j, (s j)⁻¹ * z j

/-- The precision weighted sum of squares `∑ z_j² / s_j`. -/
noncomputable def precisionSecond (z s : ι → ℝ) : ℝ := ∑ j, (s j)⁻¹ * z j ^ 2

/-- The **weighted spread** of the mean covariates
`D = (∑ 1/s_j)(∑ z_j²/s_j) - (∑ z_j/s_j)²`. -/
noncomputable def covariateSpread (z s : ι → ℝ) : ℝ :=
  precisionSum s * precisionSecond z s - precisionFirst z s ^ 2

section Identification

omit [Fintype ι] in
/-- **The aggregate design has full column rank exactly when the mean covariates vary.** -/
theorem injective_aggregateDesign_iff (z : ι → ℝ) :
    Function.Injective (aggregateDesign z).mulVec ↔ ∃ j k, z j ≠ z k := by
  constructor
  · intro h
    by_contra hz
    simp only [not_exists, not_not] at hz
    have hc : ∃ c, ∀ j, z j = c := by
      by_cases hι : Nonempty ι
      · obtain ⟨j₀⟩ := hι
        exact ⟨z j₀, fun j => hz j j₀⟩
      · exact ⟨0, fun j => absurd ⟨j⟩ hι⟩
    obtain ⟨c, hc⟩ := hc
    have h0 : (aggregateDesign z).mulVec ![-c, 1] = (aggregateDesign z).mulVec 0 := by
      funext j
      simp [aggregateDesign, mulVec, dotProduct, Fin.sum_univ_two, hc j]
    have := congrFun (h h0) 1
    simp at this
  · rintro ⟨j, k, hjk⟩ u v huv
    have hj := congrFun huv j
    have hk := congrFun huv k
    simp only [aggregateDesign, mulVec, dotProduct, Fin.sum_univ_two] at hj hk
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hj hk
    have h1 : u 1 = v 1 := by
      have : (u 1 - v 1) * (z j - z k) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd (sub_eq_zero.1 h) hjk
    have h0 : u 0 = v 0 := by rw [h1] at hj; linarith
    funext i
    fin_cases i
    · exact h0
    · exact h1

omit [Fintype ι] in
/-- **Equal mean covariates: only `δ + β c` is identified.** If every trial has the mean
covariate `c` (and there is a trial), two parameter vectors give the same aggregate means exactly
when they give the same effect at `c`. -/
theorem aggregateDesign_mulVec_eq_iff [Nonempty ι] {z : ι → ℝ} {c : ℝ} (hz : ∀ j, z j = c)
    (p q : Fin 2 → ℝ) :
    (aggregateDesign z).mulVec p = (aggregateDesign z).mulVec q ↔
      p 0 + c * p 1 = q 0 + c * q 1 := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  constructor
  · intro h
    have := congrFun h j₀
    simpa [aggregateDesign, mulVec, dotProduct, Fin.sum_univ_two, hz j₀, mul_comm] using this
  · intro h
    funext j
    simp only [aggregateDesign, mulVec, dotProduct, Fin.sum_univ_two, hz j]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    linarith

omit [Fintype ι] [Fintype κ] in
/-- **Individual data on any subset of trials identify the interaction**: with at least one
aggregate row and one individual row the mixed design has full column rank, whatever the mean
covariates. -/
theorem injective_mixedDesign [Nonempty ι] [Nonempty κ] (z : ι → ℝ) :
    Function.Injective (mixedDesign (κ := κ) z).mulVec := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨k⟩ := ‹Nonempty κ›
  intro u v huv
  have hj : u 0 + z j * u 1 = v 0 + z j * v 1 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun huv (Sum.inl j)
  have hk : u 1 = v 1 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun huv (Sum.inr k)
  have h0 : u 0 = v 0 := by rw [hk] at hj; linarith
  funext i
  fin_cases i
  · exact h0
  · exact hk

end Identification

section Spread

/-- **The spread is a sum of squared differences**: for positive variances `s_j`,
`2 D = ∑_j ∑_k (z_j - z_k)² / (s_j s_k)`. -/
theorem two_mul_covariateSpread {s : ι → ℝ} (hs : ∀ j, 0 < s j) (z : ι → ℝ) :
    2 * covariateSpread z s = ∑ j, ∑ k, (s j)⁻¹ * (s k)⁻¹ * (z j - z k) ^ 2 := by
  have e : ∀ j k, (s j)⁻¹ * (s k)⁻¹ * (z j - z k) ^ 2 =
      (s j)⁻¹ * z j ^ 2 * (s k)⁻¹ + (s j)⁻¹ * ((s k)⁻¹ * z k ^ 2) -
        2 * ((s j)⁻¹ * z j) * ((s k)⁻¹ * z k) := fun j k => by
    have := (hs j).ne'
    have := (hs k).ne'
    field_simp
    ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, covariateSpread, precisionSum, precisionFirst, precisionSecond]
  ring

/-- **The spread is positive exactly when the mean covariates vary**, for positive variances. -/
theorem covariateSpread_pos_iff {s : ι → ℝ} (hs : ∀ j, 0 < s j) (z : ι → ℝ) :
    0 < covariateSpread z s ↔ ∃ j k, z j ≠ z k := by
  have hnn : ∀ j k, 0 ≤ (s j)⁻¹ * (s k)⁻¹ * (z j - z k) ^ 2 := fun j k => by
    have := hs j; have := hs k; positivity
  constructor
  · intro h
    by_contra hz
    simp only [not_exists, not_not] at hz
    have h2 := two_mul_covariateSpread hs z
    have h0 : ∑ j, ∑ k, (s j)⁻¹ * (s k)⁻¹ * (z j - z k) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by simp [hz j k]
    linarith
  · rintro ⟨j, k, hjk⟩
    have hpos : 0 < (s j)⁻¹ * (s k)⁻¹ * (z j - z k) ^ 2 := by
      have := hs j; have := hs k
      have : z j - z k ≠ 0 := sub_ne_zero.2 hjk
      positivity
    have hsum : 0 < ∑ j, ∑ k, (s j)⁻¹ * (s k)⁻¹ * (z j - z k) ^ 2 :=
      Finset.sum_pos' (fun j _ => Finset.sum_nonneg fun k _ => hnn j k)
        ⟨j, Finset.mem_univ _, Finset.sum_pos' (fun k _ => hnn j k)
          ⟨k, Finset.mem_univ _, hpos⟩⟩
    linarith [two_mul_covariateSpread hs z]

end Spread

section Variance

variable [DecidableEq ι] [DecidableEq κ]

/-- The inverse of a diagonal matrix with nonzero entries. -/
theorem inv_diagonal_of_ne_zero {m : Type*} [Fintype m] [DecidableEq m] {s : m → ℝ}
    (hs : ∀ i, s i ≠ 0) : (diagonal s)⁻¹ = diagonal fun i => (s i)⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [diagonal_mul_diagonal]
  convert diagonal_one with i
  exact inv_mul_cancel₀ (hs i)

/-- The weighted Gram matrix `Xᵀ diag(s)⁻¹ X` has entries `∑ⱼ X_ji X_jk / s_j`. -/
theorem gram_diagonal {m : Type*} [Fintype m] [DecidableEq m] {s : m → ℝ} (hs : ∀ i, s i ≠ 0)
    (X : Matrix m (Fin 2) ℝ) (i k : Fin 2) :
    (Xᵀ * (diagonal s)⁻¹ * X) i k = ∑ j, X j i * (s j)⁻¹ * X j k := by
  rw [inv_diagonal_of_ne_zero hs, Matrix.mul_apply]
  simp [Matrix.mul_diagonal, transpose_apply]

/-- The second diagonal entry of the inverse of a `2 × 2` matrix: `(A⁻¹)₁₁ = A₀₀ / det A`. -/
theorem inv_one_one_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A⁻¹ 1 1 = A 0 0 / (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two, Ring.inverse_eq_inv']
  simp [div_eq_inv_mul]

/-- **The variance of the interaction from aggregate data**: in a linear model with the
aggregate design, independent estimates of variances `s_j > 0` and mean covariates that vary,
the generalized least squares estimate of `β` has variance `(∑ 1/s_j) / D`. -/
theorem variance_aggregateDesign {Ω : Type*} [MeasurableSpace Ω]
    {P : (Fin 2 → ℝ) → Measure Ω} {Y : ι → Ω → ℝ} {z s : ι → ℝ} (hs : ∀ j, 0 < s j)
    (h : IsLinearModel ι P Y (aggregateDesign z) (diagonal s)) (hz : ∃ j k, z j ≠ z k)
    (β : Fin 2 → ℝ) :
    covMatrix (P β) (fun k ω => glsEstimate (aggregateDesign z) (diagonal s)
        (fun i => Y i ω) k) 1 1 = precisionSum s / covariateSpread z s := by
  have hV : (diagonal s).PosDef := posDef_diagonal_iff.2 hs
  rw [IsLinearModel.covMatrix_glsEstimate h hV ((injective_aggregateDesign_iff z).2 hz),
    inv_one_one_fin_two]
  simp only [gram_diagonal (fun i => (hs i).ne'), aggregateDesign]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_mul, covariateSpread,
    precisionSum, precisionFirst, precisionSecond]
  congr 1
  · simp only [sq, ← mul_assoc]
    ring_nf
    simp only [mul_comm, sq]

/-- **The variance of the interaction with individual data on a subset of trials**: adding
within trial slope estimates of variances `w_k > 0` gives the variance
`(∑ 1/s_j) / (D + (∑ 1/s_j)(∑ 1/w_k))`, whatever the mean covariates. -/
theorem variance_mixedDesign [Nonempty ι] [Nonempty κ] {Ω : Type*} [MeasurableSpace Ω]
    {P : (Fin 2 → ℝ) → Measure Ω} {Y : ι ⊕ κ → Ω → ℝ} {z s : ι → ℝ} {w : κ → ℝ}
    (hs : ∀ j, 0 < s j) (hw : ∀ k, 0 < w k)
    (h : IsLinearModel (ι ⊕ κ) P Y (mixedDesign z) (diagonal (Sum.elim s w)))
    (β : Fin 2 → ℝ) :
    covMatrix (P β) (fun k ω => glsEstimate (mixedDesign z) (diagonal (Sum.elim s w))
        (fun i => Y i ω) k) 1 1 =
      precisionSum s / (covariateSpread z s + precisionSum s * precisionSum w) := by
  have hpos : ∀ i, 0 < Sum.elim s w i := fun i => by cases i <;> simp [hs, hw]
  have hV : (diagonal (Sum.elim s w)).PosDef := posDef_diagonal_iff.2 hpos
  rw [IsLinearModel.covMatrix_glsEstimate h hV (injective_mixedDesign z), inv_one_one_fin_two]
  simp only [gram_diagonal (fun i => (hpos i).ne'), Fintype.sum_sum_type, mixedDesign_inl,
    mixedDesign_inr, Sum.elim_inl, Sum.elim_inr]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, covariateSpread, precisionSum, precisionFirst,
    precisionSecond]
  have e1 : ∑ x, z x ^ 2 * (s x)⁻¹ = ∑ x, (s x)⁻¹ * z x ^ 2 :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e2 : ∑ x, z x * (s x)⁻¹ = ∑ x, (s x)⁻¹ * z x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  ring_nf
  rw [e1, e2]
  ring

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Individual data strictly reduce the variance of the interaction**: when the aggregate data
alone identify the interaction, adding within trial slope estimates on a nonempty subset of
trials strictly reduces its variance. -/
theorem variance_mixedDesign_lt [Nonempty ι] [Nonempty κ] {s : ι → ℝ} {w : κ → ℝ}
    (hs : ∀ j, 0 < s j) (hw : ∀ k, 0 < w k) {z : ι → ℝ} (hz : ∃ j k, z j ≠ z k) :
    precisionSum s / (covariateSpread z s + precisionSum s * precisionSum w) <
      precisionSum s / covariateSpread z s := by
  have ha : 0 < precisionSum s :=
    Finset.sum_pos (fun j _ => inv_pos.2 (hs j)) Finset.univ_nonempty
  have hb : 0 < precisionSum w :=
    Finset.sum_pos (fun k _ => inv_pos.2 (hw k)) Finset.univ_nonempty
  have hD := (covariateSpread_pos_iff hs z).2 hz
  exact div_lt_div_of_pos_left ha hD (by nlinarith)

end Variance

section Split

/-- The **linear predictor with within and across trial interactions**:
`δ + β_w (x - z) + β_a z` for an individual with covariate `x` in a trial with mean covariate `z`.
-/
def splitPredictor (δ βw βa z x : ℝ) : ℝ := δ + βw * (x - z) + βa * z

/-- **Aggregate data carry no within trial information**: over the `n > 0` individuals of a trial,
with covariates `xᵢ` of mean `z`, the mean of the predictor is `δ + β_a z`, free of `β_w`. -/
theorem mean_splitPredictor {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (δ βw βa : ℝ) :
    (∑ i, splitPredictor δ βw βa ((∑ i, x i) / n) (x i)) / n =
      δ + βa * ((∑ i, x i) / n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [splitPredictor, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end Split

end NetworkMetaRegression

end CausalInference
