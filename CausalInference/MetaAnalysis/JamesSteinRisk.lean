/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.JamesStein

/-!
# Shrinkage toward the grand mean and the positive part estimator

Let `X ~ ⊗ᵢ N(θᵢ, σ²)` be `k` independent normal study estimates with common known variance
`σ² > 0`.

**Shrinkage toward the grand mean.** With `X̄ = (∑ᵢ Xᵢ)/k` and `S = ∑ᵢ (Xᵢ - X̄)²`, the estimator

  `δᵢ(X) = X̄ + (1 - (k - 3) σ²/S) (Xᵢ - X̄)`

satisfies, for `k ≥ 4`:

* `E[1/S] < ∞` (`integrable_inv_sumSqDev`). Proof: `S ≥ ∑ⱼ (Xⱼ - Xₖ)²/(k + 1)`, and given `Xₖ`
  the differences `Xⱼ - Xₖ`, `j < k`, are `k - 1 ≥ 3` independent normal variables, for which
  `lintegral_inv_sumSq_le` gives a bound that does not depend on their means:
  `E[1/S] ≤ (k + 1)/σ²` (`lintegral_inv_sumSqDev_le`).
* `E‖δ(X) - θ‖² = k σ² - (k - 3)² σ⁴ E[1/S] < k σ²` for every `θ` (`jamesSteinGrandMean_risk`),
  by Stein's unbiased risk identity with `gᵢ(y) = -c (yᵢ - ȳ)/S(y)`, for which
  `‖g(y)‖² = c²/S(y)` and `div g(y) = -c (k - 3)/S(y)`.

**The positive part estimator.** When `‖X‖² < (k - 2) σ²` the James-Stein factor
`1 - (k - 2) σ²/‖X‖²` is negative. The positive part estimator
`δ⁺(X) = max(1 - (k - 2) σ²/‖X‖², 0) X` truncates it at `0`; for `k ≥ 3` it has strictly smaller
risk than the James-Stein estimator, for every `θ` (`jamesSteinPlus_risk_lt`). Proof: with
`a = max((k - 2) σ²/‖X‖² - 1, 0)`, pointwise
`‖δ⁺ - θ‖² = ‖δ - θ‖² - a² ‖X‖² - 2 ∑ᵢ θᵢ a Xᵢ`. The term `a² ‖X‖²` has positive expectation,
since `0 < ‖X‖² < (k - 2) σ²` with positive probability (`sphericalNormal_sumSq_lt_pos`). Each
`θᵢ E[a Xᵢ]` is nonnegative (`mul_integral_mul_coord_nonneg`): given the other coordinates,
`a Xᵢ = Xᵢ h(Xᵢ²)` with `h ≥ 0`, and for `X ~ N(m, σ²)`,
`2 m E[X h(X²)] = ∫ h(x²) m x (φ(x) - φ(-x)) dx ≥ 0` because the density satisfies
`φ(x) ≥ φ(-x)` when `m x ≥ 0` (`gaussianPDFReal_neg_le`,
`mul_integral_mul_sq_gaussianReal_nonneg`).

## Main definitions

* `grandMean y`, `sumSqDev y`, `jamesSteinGrandMean σ2 y`, `jamesSteinPlus σ2 y`.

## Main results

* `sumSqDev_eq`, `sum_sq_sub_le_mul_sumSqDev`, `sphericalNormal_map_sub_const`,
  `lintegral_inv_sumSqDev_le`, `integrable_inv_sumSqDev`, `ae_ne_coord_sphericalNormal`,
  `ae_section_inv_sumSqDev`, `shrinkage_risk_inv_sumSqDev`, `integral_inv_sumSqDev_pos`,
  `jamesSteinGrandMean_risk`.
* `gaussianPDFReal_neg_le`, `mul_integral_mul_sq_gaussianReal_nonneg`, `sumSq_insertNth`,
  `mul_integral_mul_coord_nonneg`, `sphericalNormal_sumSq_lt_pos`, `jamesSteinPlus_risk_lt`.

## References

* B. Efron and C. Morris, *Data analysis using Stein's estimator and its generalizations*,
  Journal of the American Statistical Association 70 (1975).
-/

@[expose] public section

namespace CausalInference

namespace MetaAnalysis

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

/-- The **grand mean** `ȳ = (∑ᵢ yᵢ)/k` of a vector of study estimates. -/
noncomputable def grandMean {k : ℕ} (y : Fin k → ℝ) : ℝ := (∑ i, y i) / k

/-- The **sum of squared deviations** `∑ᵢ (yᵢ - ȳ)²` from the grand mean. -/
noncomputable def sumSqDev {k : ℕ} (y : Fin k → ℝ) : ℝ := ∑ i, (y i - grandMean y) ^ 2

/-- The **James-Stein estimator toward the grand mean**
`ȳ + (1 - (k - 3) σ²/∑ⱼ (yⱼ - ȳ)²) (yᵢ - ȳ)`. -/
noncomputable def jamesSteinGrandMean {k : ℕ} (σ2 : ℝ) (y : Fin k → ℝ) : Fin k → ℝ :=
  fun i ↦ grandMean y + (1 - ((k : ℝ) - 3) * σ2 / sumSqDev y) * (y i - grandMean y)

@[fun_prop]
theorem measurable_grandMean {k : ℕ} : Measurable (grandMean (k := k)) := by
  unfold grandMean
  fun_prop

@[fun_prop]
theorem measurable_sumSqDev {k : ℕ} : Measurable (sumSqDev (k := k)) := by
  unfold sumSqDev
  fun_prop

theorem sumSqDev_nonneg {k : ℕ} (y : Fin k → ℝ) : 0 ≤ sumSqDev y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sq_le_sumSqDev {k : ℕ} (y : Fin k → ℝ) (i : Fin k) :
    (y i - grandMean y) ^ 2 ≤ sumSqDev y :=
  Finset.single_le_sum (f := fun j ↦ (y j - grandMean y) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i)

/-- The deviations from the grand mean sum to zero (for `k ≥ 1`). -/
theorem sum_sub_grandMean {k : ℕ} (hk : 0 < k) (y : Fin k → ℝ) :
    ∑ i, (y i - grandMean y) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, grandMean]
  field_simp
  ring

/-- `∑ᵢ (yᵢ - ȳ)² = ∑ᵢ yᵢ² - (∑ᵢ yᵢ)²/k` for `k ≥ 1`. -/
theorem sumSqDev_eq {k : ℕ} (hk : 0 < k) (y : Fin k → ℝ) :
    sumSqDev y = sumSq y - (∑ i, y i) ^ 2 / k := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hsum : ∑ i, y i = k * grandMean y := by rw [grandMean]; field_simp
  have e : ∀ i, y i ^ 2 =
      (y i - grandMean y) ^ 2 + 2 * grandMean y * (y i - grandMean y) + grandMean y ^ 2 :=
    fun i ↦ by ring
  have h2 : sumSq y = sumSqDev y + k * grandMean y ^ 2 := by
    simp only [sumSq, e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sub_grandMean hk y,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sumSqDev]
    ring
  rw [h2, hsum]
  field_simp
  ring

/-- **A lower bound by differences with one coordinate**:
`∑ᵢ (yᵢ - yₗ)² ≤ (k + 1) ∑ᵢ (yᵢ - ȳ)²` for every coordinate `l`. Proof:
`∑ᵢ (yᵢ - c)² = ∑ᵢ (yᵢ - ȳ)² + k (ȳ - c)²` and `(yₗ - ȳ)² ≤ ∑ᵢ (yᵢ - ȳ)²`. -/
theorem sum_sq_sub_le_mul_sumSqDev {k : ℕ} (y : Fin k → ℝ) (l : Fin k) :
    ∑ i, (y i - y l) ^ 2 ≤ (k + 1) * sumSqDev y := by
  have hk : 0 < k := l.pos
  have e : ∀ i, (y i - y l) ^ 2 =
      (y i - grandMean y) ^ 2 + 2 * (grandMean y - y l) * (y i - grandMean y) +
        (grandMean y - y l) ^ 2 := fun i ↦ by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sub_grandMean hk y,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h := sq_le_sumSqDev y l
  have h' : (grandMean y - y l) ^ 2 = (y l - grandMean y) ^ 2 := by ring
  have hk0 : (0 : ℝ) ≤ k := by positivity
  rw [h']
  change sumSqDev y + 2 * (grandMean y - y l) * 0 + k * (y l - grandMean y) ^ 2 ≤ _
  nlinarith

/-! ### The inverse moment of the sum of squared deviations -/

/-- **Shifting all coordinates**: the image of `⊗ⱼ N(θⱼ, σ²)` under `w ↦ w - x` is
`⊗ⱼ N(θⱼ - x, σ²)`. -/
theorem sphericalNormal_map_sub_const {k : ℕ} (θ : Fin k → ℝ) (σ2 x : ℝ) :
    (sphericalNormal θ σ2).map (fun w j ↦ w j - x) = sphericalNormal (fun j ↦ θ j - x) σ2 := by
  rw [sphericalNormal, Measure.pi_map_pi (fun _ ↦ (measurable_sub_const x).aemeasurable)]
  simp only [sphericalNormal]
  congr 1
  funext j
  exact gaussianReal_map_sub_const x

/-- **The inverse moment of the sum of squared deviations is finite for `k ≥ 4`**: for
`X ~ ⊗ᵢ N(θᵢ, σ²)` with `σ² > 0`, `E[1/∑ᵢ (Xᵢ - X̄)²] ≤ (k + 1)/σ²`, for every `θ`. Proof:
`∑ᵢ (Xᵢ - X̄)² ≥ (1/(k + 1)) ∑ⱼ (Xⱼ - Xₗ)²` with `l` the last coordinate; given `Xₗ = x`, the
other coordinates shifted by `x` are `k - 1 ≥ 3` independent normal variables, and
`lintegral_inv_sumSq_le` bounds their inverse moment by `1/σ²` whatever their means. -/
theorem lintegral_inv_sumSqDev_le {k : ℕ} (hk : 4 ≤ k) (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) :
    ∫⁻ y, ENNReal.ofReal (1 / sumSqDev y) ∂sphericalNormal θ σ2 ≤
      ENNReal.ofReal ((k + 1) / σ2) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  set l := Fin.last n
  set T : (Fin (n + 1) → ℝ) → ℝ := fun y ↦ ∑ i, (y i - y l) ^ 2
  have hT : ∀ y, ENNReal.ofReal (1 / sumSqDev y) ≤ ENNReal.ofReal ((n + 1 + 1) / T y) := by
    intro y
    refine ENNReal.ofReal_le_ofReal ?_
    rcases (sumSqDev_nonneg y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]
      exact div_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hle := sum_sq_sub_le_mul_sumSqDev y l
    push_cast at hle
    rcases (Finset.sum_nonneg fun i _ ↦ sq_nonneg (y i - y l) : 0 ≤ T y).eq_or_lt with hT0 | hTp
    · -- `T y = 0` forces all coordinates equal, so the deviations vanish
      exfalso
      have hall : ∀ i, y i = y l := fun i ↦ by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (y j - y l)).1 hT0.symm i
          (Finset.mem_univ i)
        exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      have hm : grandMean y = y l := by
        rw [grandMean]
        simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      have : sumSqDev y = 0 := by simp [sumSqDev, hall, hm]
      linarith
    rw [div_le_div_iff₀ hpos hTp]
    linarith
  -- Fubini along the last coordinate
  set N := gaussianReal (θ l) σ2.toNNReal
  set θ' : Fin n → ℝ := fun j ↦ θ (l.succAbove j)
  have hmp := measurePreserving_piFinSuccAbove (fun j ↦ gaussianReal (θ j) σ2.toNNReal) l
  have hTins : ∀ x (w : Fin n → ℝ), T (Fin.insertNth l x w) = sumSq fun j ↦ w j - x := by
    intro x w
    simp [T, sumSq, Fin.sum_univ_succAbove _ l]
  have hF : Measurable fun y : Fin (n + 1) → ℝ ↦ ENNReal.ofReal ((n + 1 + 1) / T y) := by
    simp only [T]
    fun_prop
  calc ∫⁻ y, ENNReal.ofReal (1 / sumSqDev y) ∂sphericalNormal θ σ2
      ≤ ∫⁻ y, ENNReal.ofReal ((n + 1 + 1) / T y) ∂sphericalNormal θ σ2 := lintegral_mono hT
    _ = ∫⁻ p : ℝ × (Fin n → ℝ), ENNReal.ofReal ((n + 1 + 1) / T (Fin.insertNth l p.1 p.2))
          ∂N.prod (sphericalNormal θ' σ2) :=
        ((hmp.symm _).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) _).symm
    _ = ∫⁻ x, ∫⁻ w, ENNReal.ofReal ((n + 1 + 1) / sumSq fun j ↦ w j - x)
          ∂sphericalNormal θ' σ2 ∂N := by
        rw [lintegral_prod]
        · simp only [hTins]
        · exact (hF.comp
            (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) l).symm.measurable).aemeasurable
    _ ≤ ∫⁻ _x, ENNReal.ofReal ((n + 1 + 1) / σ2) ∂N := by
        refine lintegral_mono fun x ↦ ?_
        rw [← lintegral_map (f := fun u : Fin n → ℝ ↦ ENNReal.ofReal ((n + 1 + 1) / sumSq u))
          (by fun_prop) (by fun_prop), sphericalNormal_map_sub_const]
        have h3 : 3 ≤ n := by omega
        have hb := lintegral_inv_sumSq_le h3 (fun j ↦ θ' j - x) hσ
        calc ∫⁻ u, ENNReal.ofReal ((n + 1 + 1) / sumSq u) ∂sphericalNormal (fun j ↦ θ' j - x) σ2
            = ∫⁻ u, ENNReal.ofReal (n + 1 + 1) * ENNReal.ofReal (1 / sumSq u)
                ∂sphericalNormal (fun j ↦ θ' j - x) σ2 := by
              refine lintegral_congr fun u ↦ ?_
              rw [← ENNReal.ofReal_mul (by positivity), mul_one_div]
          _ = ENNReal.ofReal (n + 1 + 1) * ∫⁻ u, ENNReal.ofReal (1 / sumSq u)
                ∂sphericalNormal (fun j ↦ θ' j - x) σ2 :=
              lintegral_const_mul _ (by fun_prop)
          _ ≤ ENNReal.ofReal (n + 1 + 1) * ENNReal.ofReal (1 / σ2) := by gcongr
          _ = ENNReal.ofReal ((n + 1 + 1) / σ2) := by
              rw [← ENNReal.ofReal_mul (by positivity), mul_one_div]
    _ = ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) + 1) / σ2) := by
        rw [lintegral_const, measure_univ, mul_one]
        push_cast
        ring_nf

/-- **`1/∑ᵢ (Xᵢ - X̄)²` is integrable for `k ≥ 4`**, for every `θ` and `σ² > 0`. -/
theorem integrable_inv_sumSqDev {k : ℕ} (hk : 4 ≤ k) (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) :
    Integrable (fun y ↦ 1 / sumSqDev y) (sphericalNormal θ σ2) := by
  have hnn : 0 ≤ᵐ[sphericalNormal θ σ2] fun y ↦ 1 / sumSqDev y :=
    Eventually.of_forall fun y ↦ by have := sumSqDev_nonneg y; positivity
  refine ⟨(measurable_sumSqDev.const_div 1).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
  exact (lintegral_inv_sumSqDev_le hk θ hσ).trans_lt ENNReal.ofReal_lt_top

/-! ### Stein's identity for shrinkage toward the grand mean -/

/-- Two distinct coordinates of `⊗ⱼ N(θⱼ, σ²)` with `σ² > 0` differ almost surely. -/
theorem ae_ne_coord_sphericalNormal {k : ℕ} (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2)
    {j l : Fin k} (hjl : j ≠ l) : ∀ᵐ y ∂sphericalNormal θ σ2, y j ≠ y l := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := j.pos; omega⟩
  obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hjl.symm
  have hmp := measurePreserving_piFinSuccAbove (fun i ↦ gaussianReal (θ i) σ2.toNNReal) j
  have hprod : ∀ᵐ p ∂(gaussianReal (θ j) σ2.toNNReal).prod
      (Measure.pi fun i ↦ gaussianReal (θ (j.succAbove i)) σ2.toNNReal), p.1 ≠ p.2 l' := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rw [Measure.measure_prod_null (s := {a : ℝ × (Fin n → ℝ) | a.1 = a.2 l'})
      (measurableSet_eq_fun measurable_fst (by fun_prop))]
    filter_upwards with x
    have := ae_iff.1 (ae_ne_sphericalNormal (fun i ↦ θ (j.succAbove i)) hσ l' x)
    simpa [sphericalNormal, eq_comm] using this
  have := hmp.quasiMeasurePreserving.ae hprod
  simp only [MeasurableEquiv.piFinSuccAbove_apply] at this
  exact this

/-- `∑ⱼ (y with yᵢ := x)ⱼ = ∑ⱼ yⱼ - yᵢ + x`. -/
theorem sum_update {k : ℕ} (y : Fin k → ℝ) (i : Fin k) (x : ℝ) :
    ∑ j, Function.update y i x j = ∑ j, y j - y i + x := by
  have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ Function.update y i x j)
    (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ y (Finset.mem_univ i)
  have h3 : ∑ j ∈ Finset.univ.erase i, Function.update y i x j = ∑ j ∈ Finset.univ.erase i, y j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_self] at h1
  linarith

/-- If two coordinates other than `i` differ, the sum of squared deviations stays positive
whatever the value of the `i`th coordinate. -/
theorem sumSqDev_update_pos {k : ℕ} {y : Fin k → ℝ} {i j l : Fin k} (hji : j ≠ i)
    (hli : l ≠ i) (hy : y j ≠ y l) (x : ℝ) : 0 < sumSqDev (Function.update y i x) := by
  refine (sumSqDev_nonneg _).lt_of_ne fun h ↦ hy ?_
  have hz : ∀ m, Function.update y i x m = grandMean (Function.update y i x) := fun m ↦ by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
      sq_nonneg (Function.update y i x r - grandMean (Function.update y i x))).1 h.symm m
      (Finset.mem_univ m)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have := (hz j).trans (hz l).symm
  rwa [Function.update_of_ne hji, Function.update_of_ne hli] at this

/-- **The sections of `-c (yᵢ - ȳ)/∑ⱼ (yⱼ - ȳ)²` are absolutely continuous** for `k ≥ 3`: for
almost every `y`, the section in the `i`th coordinate is the integral of
`-c ((1 - 1/k) S - 2 (yᵢ - ȳ)²)/S²`, `S = ∑ⱼ (yⱼ - ȳ)²`. -/
theorem ae_section_inv_sumSqDev {k : ℕ} (hk : 3 ≤ k) (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2)
    (c : ℝ) (i : Fin k) :
    ∀ᵐ y ∂sphericalNormal θ σ2, ∀ x,
      -c * (Function.update y i x i - grandMean (Function.update y i x)) /
          sumSqDev (Function.update y i x) =
        -c * (Function.update y i (θ i) i - grandMean (Function.update y i (θ i))) /
          sumSqDev (Function.update y i (θ i)) +
        ∫ t in θ i..x, -c * ((1 - 1 / (k : ℝ)) * sumSqDev (Function.update y i t) -
          2 * (Function.update y i t i - grandMean (Function.update y i t)) ^ 2) /
            sumSqDev (Function.update y i t) ^ 2 := by
  have hk0 : 0 < k := by omega
  have hkR : (k : ℝ) ≠ 0 := by positivity
  -- two coordinates other than `i`
  obtain ⟨j, l, hjl, hji, hli⟩ : ∃ j l : Fin k, j ≠ l ∧ j ≠ i ∧ l ≠ i := by
    rcases Nat.lt_or_ge i.val 1 with h | h
    · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff]; omega,
        by simp [Fin.ext_iff]; omega⟩
    rcases Nat.lt_or_ge i.val 2 with h' | h'
    · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff]; omega,
        by simp [Fin.ext_iff]; omega⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff]; omega,
        by simp [Fin.ext_iff]; omega⟩
  filter_upwards [ae_ne_coord_sphericalNormal θ hσ hjl] with y hy
  set A := ∑ m, y m - y i
  set Q := sumSq y - y i ^ 2
  have hmean : ∀ x, grandMean (Function.update y i x) = (A + x) / k := fun x ↦ by
    rw [grandMean, sum_update]
  have hS : ∀ x, sumSqDev (Function.update y i x) = Q + x ^ 2 - (A + x) ^ 2 / k := fun x ↦ by
    rw [sumSqDev_eq hk0, sumSq_update, sum_update]
  have hpos : ∀ x, 0 < Q + x ^ 2 - (A + x) ^ 2 / k := fun x ↦ by
    rw [← hS]
    exact sumSqDev_update_pos hji hli hy x
  simp only [hmean, hS, Function.update_self]
  intro z
  have hderiv : ∀ x, HasDerivAt (fun x ↦ -c * (x - (A + x) / k) / (Q + x ^ 2 - (A + x) ^ 2 / k))
      (-c * ((1 - 1 / (k : ℝ)) * (Q + x ^ 2 - (A + x) ^ 2 / k) - 2 * (x - (A + x) / k) ^ 2) /
        (Q + x ^ 2 - (A + x) ^ 2 / k) ^ 2) x := fun x ↦ by
    have hnum : HasDerivAt (fun x ↦ -c * (x - (A + x) / k)) (-c * (1 - 1 / k)) x := by
      have := (((hasDerivAt_id x).sub (((hasDerivAt_id x).const_add A).div_const k))).const_mul
        (-c)
      convert this using 1
      simp
    have hden : HasDerivAt (fun x ↦ Q + x ^ 2 - (A + x) ^ 2 / k)
        (2 * x - 2 * (A + x) / k) x := by
      have := (((hasDerivAt_id x).pow 2).const_add Q).sub
        ((((hasDerivAt_id x).const_add A).pow 2).div_const k)
      convert this using 1
      · rfl
      · simp
    convert hnum.div hden (hpos x).ne' using 1
    field_simp
    ring
  have hcont : Continuous fun x : ℝ ↦
      -c * ((1 - 1 / (k : ℝ)) * (Q + x ^ 2 - (A + x) ^ 2 / k) - 2 * (x - (A + x) / k) ^ 2) /
        (Q + x ^ 2 - (A + x) ^ 2 / k) ^ 2 :=
    Continuous.div (by fun_prop) (by fun_prop) fun x ↦ (pow_pos (hpos x) 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (hcont.intervalIntegrable _ _)]
  ring

/-! ### The risk of shrinkage toward the grand mean -/

/-- **The risk of `X̄ + (1 - c/S)(X - X̄)`** with `S = ∑ᵢ (Xᵢ - X̄)²`: for `k ≥ 4` and
`σ² > 0`, the squared error is integrable and
`E‖X̄ + (1 - c/S)(X - X̄) - θ‖² = k σ² + (c² - 2 (k - 3) σ² c) E[1/S]`. Proof: Stein's unbiased
risk identity with `gᵢ(y) = -c (yᵢ - ȳ)/S(y)`, `∂ᵢgᵢ = -c ((1 - 1/k) S - 2 (yᵢ - ȳ)²)/S²`,
`‖g‖² = c²/S` and `div g = -c (k - 3)/S`. -/
theorem shrinkage_risk_inv_sumSqDev {k : ℕ} (hk : 4 ≤ k) (θ : Fin k → ℝ) {σ2 : ℝ}
    (hσ : 0 < σ2) (c : ℝ) :
    Integrable (fun y ↦ ∑ i,
      (grandMean y + (1 - c / sumSqDev y) * (y i - grandMean y) - θ i) ^ 2)
      (sphericalNormal θ σ2) ∧
    ∫ y, ∑ i, (grandMean y + (1 - c / sumSqDev y) * (y i - grandMean y) - θ i) ^ 2
        ∂sphericalNormal θ σ2 =
      k * σ2 + (c ^ 2 - 2 * ((k : ℝ) - 3) * σ2 * c) *
        ∫ y, 1 / sumSqDev y ∂sphericalNormal θ σ2 := by
  set P := sphericalNormal θ σ2
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by positivity
  have hinv := integrable_inv_sumSqDev hk θ hσ
  set g : (Fin k → ℝ) → Fin k → ℝ := fun y i ↦ -c * (y i - grandMean y) / sumSqDev y
  set D : Fin k → (Fin k → ℝ) → ℝ := fun i y ↦
    -c * ((1 - 1 / (k : ℝ)) * sumSqDev y - 2 * (y i - grandMean y) ^ 2) / sumSqDev y ^ 2
  have hsqi := integrable_sq_sub_sphericalNormal θ σ2
  have hg : ∀ i, Integrable (fun y ↦ (y i - θ i) * g y i) P := fun i ↦ by
    refine (((hsqi i).add hinv).const_mul (|c| / 2)).mono' (by fun_prop)
      (Eventually.of_forall fun y ↦ ?_)
    change _ ≤ |c| / 2 * ((y i - θ i) ^ 2 + 1 / sumSqDev y)
    have hR : 0 ≤ |c| / 2 * ((y i - θ i) ^ 2 + 1 / sumSqDev y) := by
      have := sumSqDev_nonneg y
      positivity
    rcases (sumSqDev_nonneg y).eq_or_lt with hS0 | hS
    · simpa [g, ← hS0] using hR
    set S := sumSqDev y
    set a := y i - θ i
    set d := y i - grandMean y
    have hq : (|d| / S) ^ 2 ≤ 1 / S := by
      rw [div_pow, sq_abs, div_le_div_iff₀ (by positivity) hS]
      nlinarith [sq_le_sumSqDev y i]
    have hamgm : |a| * (|d| / S) ≤ (a ^ 2 + (|d| / S) ^ 2) / 2 := by
      nlinarith [sq_nonneg (|a| - |d| / S), sq_abs a]
    calc ‖a * g y i‖ = |c| * (|a| * (|d| / S)) := by
          simp only [g]
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_neg, abs_of_pos hS]
          ring
      _ ≤ |c| * ((a ^ 2 + 1 / S) / 2) := by gcongr; linarith
      _ = |c| / 2 * (a ^ 2 + 1 / S) := by ring
  have hD : ∀ i, Integrable (D i) P := fun i ↦ by
    refine (hinv.const_mul (3 * |c|)).mono' (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
    rcases (sumSqDev_nonneg y).eq_or_lt with hS0 | hS
    · simp [D, ← hS0]
    set S := sumSqDev y
    have hb := sq_le_sumSqDev y i
    have hw0 : 0 ≤ 1 - 1 / (k : ℝ) := by
      rw [sub_nonneg, div_le_one hkR]
      exact_mod_cast hk0
    have hw1 : 1 - 1 / (k : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / (k : ℝ) := by positivity
      linarith
    have hab : |(1 - 1 / (k : ℝ)) * S - 2 * (y i - grandMean y) ^ 2| ≤ 3 * S := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (y i - grandMean y)]
    simp only [D]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos (pow_pos hS 2),
      div_le_iff₀ (pow_pos hS 2)]
    calc |c| * |(1 - 1 / (k : ℝ)) * S - 2 * (y i - grandMean y) ^ 2| ≤ |c| * (3 * S) := by
          gcongr
      _ = 3 * |c| * (1 / S) * S ^ 2 := by field_simp
  have hg2 : ∀ i, Integrable (fun y ↦ g y i ^ 2) P := fun i ↦ by
    refine (hinv.const_mul (c ^ 2)).mono' (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
    rcases (sumSqDev_nonneg y).eq_or_lt with hS0 | hS
    · simp [g, ← hS0]
    simp only [g, Real.norm_eq_abs, div_pow, mul_pow, neg_sq]
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have := sq_le_sumSqDev y i
    calc c ^ 2 * (y i - grandMean y) ^ 2 ≤ c ^ 2 * sumSqDev y := by gcongr
      _ = c ^ 2 * (1 / sumSqDev y) * sumSqDev y ^ 2 := by field_simp
  have hsure := stein_unbiased_risk θ hσ (g := g) (D := D) (fun i ↦ by fun_prop) hD hg hg2
    (fun i ↦ ae_section_inv_sumSqDev (by omega) θ hσ c i)
  have hest : ∀ y : Fin k → ℝ,
      ∑ i, (grandMean y + (1 - c / sumSqDev y) * (y i - grandMean y) - θ i) ^ 2 =
        ∑ i, (y i + g y i - θ i) ^ 2 := fun y ↦
    Finset.sum_congr rfl fun i _ ↦ by simp only [g]; ring
  have hpt : ∀ y : Fin k → ℝ, (k : ℝ) * σ2 + ∑ i, g y i ^ 2 + 2 * σ2 * ∑ i, D i y =
      k * σ2 + (c ^ 2 - 2 * ((k : ℝ) - 3) * σ2 * c) * (1 / sumSqDev y) := fun y ↦ by
    rcases (sumSqDev_nonneg y).eq_or_lt with hS0 | hS
    · simp [g, D, ← hS0]
    have h1 : ∑ i, g y i ^ 2 = c ^ 2 * (1 / sumSqDev y) := by
      simp only [g, div_pow, mul_pow, neg_sq]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      change c ^ 2 * sumSqDev y / sumSqDev y ^ 2 = _
      field_simp
    have h2 : ∑ i, D i y = -c * ((k : ℝ) - 3) * (1 / sumSqDev y) := by
      simp only [D]
      rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        ← Finset.mul_sum, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change -c * (k * ((1 - 1 / (k : ℝ)) * sumSqDev y) - 2 * sumSqDev y) / sumSqDev y ^ 2 = _
      field_simp
      ring
    rw [h1, h2]
    ring
  simp only [hest]
  refine ⟨hsure.1, ?_⟩
  rw [hsure.2]
  simp only [hpt]
  rw [integral_add (integrable_const _) (hinv.const_mul _), integral_const, integral_const_mul]
  simp [P]

/-- `E[1/∑ᵢ (Xᵢ - X̄)²] > 0` for `k ≥ 4`. -/
theorem integral_inv_sumSqDev_pos {k : ℕ} (hk : 4 ≤ k) (θ : Fin k → ℝ) {σ2 : ℝ}
    (hσ : 0 < σ2) : 0 < ∫ y, 1 / sumSqDev y ∂sphericalNormal θ σ2 := by
  have hf0 : 0 ≤ fun y : Fin k → ℝ ↦ 1 / sumSqDev y := fun y ↦ by
    have := sumSqDev_nonneg y
    change 0 ≤ 1 / sumSqDev y
    positivity
  refine (integral_pos_iff_support_of_nonneg hf0 (integrable_inv_sumSqDev hk θ hσ)).2 ?_
  have hne : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hae : ∀ᵐ y ∂sphericalNormal θ σ2, sumSqDev y ≠ 0 := by
    filter_upwards [ae_ne_coord_sphericalNormal θ hσ hne] with y hy h0
    refine hy ?_
    have hz : ∀ m, y m = grandMean y := fun m ↦ by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg (y r - grandMean y)).1 h0 m
        (Finset.mem_univ m)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    rw [hz, hz ⟨1, by omega⟩]
  have hnull : sphericalNormal θ σ2 (Function.support fun y ↦ 1 / sumSqDev y)ᶜ = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 hae)
    simp only [Set.mem_compl_iff, Function.mem_support, not_not, one_div, inv_eq_zero] at hy
    simpa using hy
  have h1 := measure_univ_le_add_compl (μ := sphericalNormal θ σ2)
    (Function.support fun y ↦ 1 / sumSqDev y)
  rw [hnull, add_zero, measure_univ] at h1
  exact lt_of_lt_of_le one_pos h1

/-- **Shrinkage toward the grand mean dominates the unbiased estimate.** For `k ≥ 4`
independent study estimates `X ~ ⊗ᵢ N(θᵢ, σ²)` with common known variance `σ² > 0`, the
estimator `δᵢ(X) = X̄ + (1 - (k - 3) σ²/S)(Xᵢ - X̄)`, `S = ∑ⱼ (Xⱼ - X̄)²`, has integrable
squared error and `E‖δ(X) - θ‖² = k σ² - (k - 3)² σ⁴ E[1/S] < k σ² = E‖X - θ‖²`, for every
`θ`. -/
theorem jamesSteinGrandMean_risk {k : ℕ} (hk : 4 ≤ k) (θ : Fin k → ℝ) {σ2 : ℝ}
    (hσ : 0 < σ2) :
    Integrable (fun y ↦ 1 / sumSqDev y) (sphericalNormal θ σ2) ∧
    Integrable (fun y ↦ ∑ i, (jamesSteinGrandMean σ2 y i - θ i) ^ 2) (sphericalNormal θ σ2) ∧
    ∫ y, ∑ i, (jamesSteinGrandMean σ2 y i - θ i) ^ 2 ∂sphericalNormal θ σ2 =
      k * σ2 - ((k : ℝ) - 3) ^ 2 * σ2 ^ 2 * ∫ y, 1 / sumSqDev y ∂sphericalNormal θ σ2 ∧
    k * σ2 - ((k : ℝ) - 3) ^ 2 * σ2 ^ 2 * ∫ y, 1 / sumSqDev y ∂sphericalNormal θ σ2 <
      ∫ y, ∑ i, (y i - θ i) ^ 2 ∂sphericalNormal θ σ2 := by
  obtain ⟨hI, hR⟩ := shrinkage_risk_inv_sumSqDev hk θ hσ (((k : ℝ) - 3) * σ2)
  have hE := integral_inv_sumSqDev_pos hk θ hσ
  have hk3 : (0 : ℝ) < (k : ℝ) - 3 := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  refine ⟨integrable_inv_sumSqDev hk θ hσ, hI, ?_, ?_⟩
  · rw [show (fun y ↦ ∑ i, (jamesSteinGrandMean σ2 y i - θ i) ^ 2) =
      fun y ↦ ∑ i, (grandMean y + (1 - ((k : ℝ) - 3) * σ2 / sumSqDev y) * (y i - grandMean y) -
        θ i) ^ 2 from rfl, hR]
    ring
  · rw [integral_sum_sq_sub_sphericalNormal θ hσ.le]
    have : 0 < ((k : ℝ) - 3) ^ 2 * σ2 ^ 2 * ∫ y, 1 / sumSqDev y ∂sphericalNormal θ σ2 := by
      positivity
    linarith

/-! ### The positive part estimator -/

/-- The **positive part James-Stein estimator** `max(1 - (k - 2) σ²/‖y‖², 0) y`. -/
noncomputable def jamesSteinPlus {k : ℕ} (σ2 : ℝ) (y : Fin k → ℝ) : Fin k → ℝ :=
  fun i ↦ max (1 - ((k : ℝ) - 2) * σ2 / sumSq y) 0 * y i

/-- **The reflected normal density**: for `σ² > 0`, `m x ≥ 0` implies `φ(-x) ≤ φ(x)` for the
density `φ` of `N(m, σ²)`. -/
theorem gaussianPDFReal_neg_le {m σ2 x : ℝ} (hσ : 0 < σ2) (hmx : 0 ≤ m * x) :
    gaussianPDFReal m σ2.toNNReal (-x) ≤ gaussianPDFReal m σ2.toNNReal x := by
  have hv : ((σ2.toNNReal : ℝ≥0) : ℝ) = σ2 := Real.coe_toNNReal _ hσ.le
  simp only [gaussianPDFReal, hv]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  rw [div_le_div_iff_of_pos_right (by positivity)]
  nlinarith

/-- **The sign of a first moment under reflection.** For `X ~ N(m, σ²)` with `σ² > 0` and
`h ≥ 0` measurable with `X h(X²)` integrable, `m E[X h(X²)] ≥ 0`. Proof: by the reflection
`x ↦ -x`, `2 m E[X h(X²)] = ∫ h(x²) m x (φ(x) - φ(-x)) dx`, and the integrand is nonnegative
(`gaussianPDFReal_neg_le`). -/
theorem mul_integral_mul_sq_gaussianReal_nonneg {m σ2 : ℝ} (hσ : 0 < σ2) {h : ℝ → ℝ}
    (h0 : ∀ u, 0 ≤ h u)
    (hint : Integrable (fun x ↦ x * h (x ^ 2)) (gaussianReal m σ2.toNNReal)) :
    0 ≤ m * ∫ x, x * h (x ^ 2) ∂gaussianReal m σ2.toNNReal := by
  have hv : σ2.toNNReal ≠ 0 := by simp [hσ]
  set φ := gaussianPDFReal m σ2.toNNReal
  set F : ℝ → ℝ := fun x ↦ φ x * (x * h (x ^ 2))
  have hF : Integrable F := (integrable_gaussianReal_iff_integrable_pdf_mul hv).1 hint
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  change 0 ≤ m * ∫ x, F x
  have hrefl : ∫ x, F x = ∫ x, F (-x) := (integral_neg_eq_self F volume).symm
  have h2 : 2 * ∫ x, F x = ∫ x, h (x ^ 2) * (x * (φ x - φ (-x))) := by
    rw [two_mul]
    nth_rewrite 2 [hrefl]
    rw [← integral_add hF hF.comp_neg]
    congr 1
    funext x
    simp only [F, neg_sq]
    ring
  have hpt : ∀ x, 0 ≤ h (x ^ 2) * (m * x * (φ x - φ (-x))) := fun x ↦ by
    refine mul_nonneg (h0 _) ?_
    rcases le_total 0 (m * x) with hmx | hmx
    · exact mul_nonneg hmx (sub_nonneg.2 (gaussianPDFReal_neg_le hσ hmx))
    · have : φ x ≤ φ (-x) := by
        have := gaussianPDFReal_neg_le (m := m) (x := -x) hσ (by nlinarith)
        simpa only [neg_neg] using this
      exact mul_nonneg_of_nonpos_of_nonpos hmx (by linarith)
  have hm2 : m * (2 * ∫ x, F x) = ∫ x, h (x ^ 2) * (m * x * (φ x - φ (-x))) := by
    rw [h2, ← integral_const_mul]
    congr 1
    funext x
    ring
  have : 0 ≤ m * (2 * ∫ x, F x) := hm2 ▸ integral_nonneg hpt
  nlinarith

/-- `‖insertNth i x w‖² = x² + ‖w‖²`. -/
theorem sumSq_insertNth {n : ℕ} (i : Fin (n + 1)) (x : ℝ) (w : Fin n → ℝ) :
    sumSq (Fin.insertNth i x w) = x ^ 2 + sumSq w := by
  simp [sumSq, Fin.sum_univ_succAbove _ i]

/-- **The sign of a coordinate moment.** For `X ~ ⊗ⱼ N(θⱼ, σ²)` with `σ² > 0`, `f ≥ 0` and
`f(‖X‖²) Xᵢ` integrable, `θᵢ E[f(‖X‖²) Xᵢ] ≥ 0`. Proof: Fubini along the `i`th
coordinate and `mul_integral_mul_sq_gaussianReal_nonneg` with `h(u) = f(u + ‖w‖²)`. -/
theorem mul_integral_mul_coord_nonneg {k : ℕ} (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2)
    {f : ℝ → ℝ} (hf0 : ∀ u, 0 ≤ f u) (i : Fin k)
    (hint : Integrable (fun y ↦ f (sumSq y) * y i) (sphericalNormal θ σ2)) :
    0 ≤ θ i * ∫ y, f (sumSq y) * y i ∂sphericalNormal θ σ2 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := i.pos; omega⟩
  have hmp := measurePreserving_piFinSuccAbove (fun j ↦ gaussianReal (θ j) σ2.toNNReal) i
  have hprod := ((hmp.symm _).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hint
  rw [integral_sphericalNormal_insertNth θ σ2 i hint, ← integral_const_mul]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hprod.prod_left_ae] with w hw
  simp only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv_apply, sumSq_insertNth, Fin.insertNth_apply_same] at hw ⊢
  have := mul_integral_mul_sq_gaussianReal_nonneg hσ (h := fun u ↦ f (u + sumSq w))
    (fun u ↦ hf0 _) (by simpa only [mul_comm] using hw)
  simp only [Pi.zero_apply]
  simpa only [mul_comm (f _)] using this

/-- A box around the origin has positive probability under `⊗ᵢ N(θᵢ, σ²)`: for `σ² > 0` and
`c > 0`, `P(‖X‖² < c) > 0`. -/
theorem sphericalNormal_sumSq_lt_pos {k : ℕ} (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) {c : ℝ}
    (hc : 0 < c) : 0 < sphericalNormal θ σ2 {y | sumSq y < c} := by
  have hv : σ2.toNNReal ≠ 0 := by simp [hσ]
  set r := √(c / (k + 1))
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hbox : (Set.univ.pi fun _ : Fin k ↦ Ioo (-r) r) ⊆ {y | sumSq y < c} := by
    intro y hy
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies] at hy
    have hsq : ∀ i, y i ^ 2 ≤ c / (k + 1) := fun i ↦ by
      have : |y i| ≤ r := abs_le.2 ⟨(hy i).1.le, (hy i).2.le⟩
      calc y i ^ 2 = |y i| ^ 2 := (sq_abs _).symm
        _ ≤ r ^ 2 := by gcongr
        _ = c / (k + 1) := Real.sq_sqrt (by positivity)
    change sumSq y < c
    calc sumSq y ≤ ∑ _i : Fin k, c / (k + 1) := Finset.sum_le_sum fun i _ ↦ hsq i
      _ = k * (c / (k + 1)) := by simp
      _ < c := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  refine lt_of_lt_of_le ?_ (measure_mono hbox)
  rw [sphericalNormal, Measure.pi_pi]
  refine CanonicallyOrderedAdd.prod_pos.2 fun i _ ↦ ?_
  refine pos_iff_ne_zero.2 fun h0 ↦ ?_
  have := gaussianReal_absolutelyContinuous' (θ i) hv h0
  rw [Real.volume_Ioo] at this
  simp at this
  linarith

/-- **The positive part estimator dominates the James-Stein estimator.** For `k ≥ 3`
independent study estimates `X ~ ⊗ᵢ N(θᵢ, σ²)` with common known variance `σ² > 0`, the positive
part estimator `δ⁺(X) = max(1 - (k - 2) σ²/‖X‖², 0) X` has integrable squared error and
`E‖δ⁺(X) - θ‖² < E‖δ(X) - θ‖²` for the James-Stein estimator `δ`, for every `θ`. -/
theorem jamesSteinPlus_risk_lt {k : ℕ} (hk : 3 ≤ k) (θ : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) :
    Integrable (fun y ↦ ∑ i, (jamesSteinPlus σ2 y i - θ i) ^ 2) (sphericalNormal θ σ2) ∧
    ∫ y, ∑ i, (jamesSteinPlus σ2 y i - θ i) ^ 2 ∂sphericalNormal θ σ2 <
      ∫ y, ∑ i, (jamesStein σ2 y i - θ i) ^ 2 ∂sphericalNormal θ σ2 := by
  set P := sphericalNormal θ σ2
  set c : ℝ := ((k : ℝ) - 2) * σ2 with hcdef
  have hc : 0 < c := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have : (0 : ℝ) < (k : ℝ) - 2 := by linarith
    positivity
  have hinv := integrable_inv_sumSq hk θ hσ
  set a : (Fin k → ℝ) → ℝ := fun y ↦ max (c / sumSq y - 1) 0
  have ha0 : ∀ y, 0 ≤ a y := fun y ↦ le_max_right _ _
  have hale : ∀ y, a y ≤ c / sumSq y := fun y ↦
    max_le (by linarith) (div_nonneg hc.le (sumSq_nonneg y))
  have ham : Measurable a := by fun_prop
  -- the pointwise decomposition of the loss
  have hat : ∀ y, a y * (1 - c / sumSq y) = -a y ^ 2 := fun y ↦ by
    simp only [a]
    rcases le_total (c / sumSq y - 1) 0 with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; ring
  have hplus : ∀ y i, jamesSteinPlus σ2 y i = (1 - c / sumSq y + a y) * y i := fun y i ↦ by
    simp only [jamesSteinPlus, a, ← hcdef]
    congr 1
    rcases le_total (c / sumSq y - 1) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hpt : ∀ y, ∑ i, (jamesSteinPlus σ2 y i - θ i) ^ 2 =
      ∑ i, (jamesStein σ2 y i - θ i) ^ 2 - a y ^ 2 * sumSq y -
        2 * ∑ i, θ i * (a y * y i) := fun y ↦ by
    rw [sumSq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hplus]
    simp only [jamesStein, ← hcdef]
    linear_combination (2 * y i ^ 2) * hat y
  -- integrability of the pieces
  have hJS : Integrable (fun y ↦ ∑ i, (jamesStein σ2 y i - θ i) ^ 2) P :=
    (shrinkage_risk_inv_sumSq (by omega) θ hσ hinv c).1
  have hA : Integrable (fun y ↦ a y ^ 2 * sumSq y) P := by
    refine (hinv.const_mul (c ^ 2)).mono' (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
    rcases (sumSq_nonneg y).eq_or_lt with hS0 | hS
    · simp [← hS0]
    rw [Real.norm_of_nonneg (by have := ha0 y; positivity)]
    have h1 : a y ^ 2 ≤ (c / sumSq y) ^ 2 := pow_le_pow_left₀ (ha0 y) (hale y) 2
    calc a y ^ 2 * sumSq y ≤ (c / sumSq y) ^ 2 * sumSq y := by gcongr
      _ = c ^ 2 * (1 / sumSq y) := by field_simp
  have hB : ∀ i, Integrable (fun y ↦ a y * y i) P := fun i ↦ by
    refine (((integrable_const 1).add hinv).const_mul (c / 2)).mono' (by fun_prop)
      (Eventually.of_forall fun y ↦ ?_)
    rcases (sumSq_nonneg y).eq_or_lt with hS0 | hS
    · have h0 : a y = 0 := by
        simp only [a, ← hS0, div_zero, zero_sub]
        norm_num
      rw [h0, zero_mul, norm_zero]
      change 0 ≤ c / 2 * (1 + 1 / sumSq y)
      rw [← hS0, div_zero, add_zero, mul_one]
      linarith
    have hyS := sq_le_sumSq y i
    have hq : |y i| / sumSq y ≤ (1 + 1 / sumSq y) / 2 := by
      have h1 : (|y i| / sumSq y) ^ 2 ≤ 1 / sumSq y := by
        rw [div_pow, sq_abs, div_le_div_iff₀ (by positivity) hS]
        nlinarith
      nlinarith [sq_nonneg (|y i| / sumSq y - 1)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 y)]
    calc a y * |y i| ≤ c / sumSq y * |y i| := by gcongr; exact hale y
      _ = c * (|y i| / sumSq y) := by ring
      _ ≤ c * ((1 + 1 / sumSq y) / 2) := by gcongr
      _ = c / 2 * (1 + 1 / sumSq y) := by ring
  have hC : Integrable (fun y ↦ ∑ i, θ i * (a y * y i)) P :=
    integrable_finsetSum _ fun i _ ↦ (hB i).const_mul _
  have hI : Integrable (fun y ↦ ∑ i, (jamesSteinPlus σ2 y i - θ i) ^ 2) P := by
    simp only [hpt]
    exact (hJS.sub hA).sub (hC.const_mul 2)
  refine ⟨hI, ?_⟩
  -- the cross terms are nonnegative
  have hcross : 0 ≤ ∫ y, ∑ i, θ i * (a y * y i) ∂P := by
    rw [integral_finsetSum _ fun i _ ↦ (hB i).const_mul _]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [integral_const_mul]
    exact mul_integral_mul_coord_nonneg θ hσ (f := fun s ↦ max (c / s - 1) 0)
      (fun _ ↦ le_max_right _ _) i (hB i)
  -- the squared term has positive expectation
  have hpos : 0 < ∫ y, a y ^ 2 * sumSq y ∂P := by
    have hf0 : 0 ≤ fun y ↦ a y ^ 2 * sumSq y := fun y ↦ by
      have := sumSq_nonneg y
      change 0 ≤ a y ^ 2 * sumSq y
      positivity
    refine (integral_pos_iff_support_of_nonneg hf0 hA).2 ?_
    have hsub : {y | sumSq y < c} \ {y | sumSq y = 0} ⊆
        Function.support fun y ↦ a y ^ 2 * sumSq y := by
      rintro y ⟨hy1, hy2⟩
      change sumSq y < c at hy1
      change ¬ sumSq y = 0 at hy2
      have hS : 0 < sumSq y := (sumSq_nonneg y).lt_of_ne (Ne.symm hy2)
      have : 0 < a y := by
        refine lt_max_of_lt_left ?_
        rw [sub_pos, one_lt_div hS]
        exact hy1
      simp only [Function.mem_support]
      positivity
    have hnull : P {y | sumSq y = 0} = 0 := by
      have := ae_iff.1 (ae_sumSq_ne_zero (by omega) θ hσ)
      simpa using this
    calc 0 < P {y | sumSq y < c} := sphericalNormal_sumSq_lt_pos θ hσ hc
      _ = P ({y | sumSq y < c} \ {y | sumSq y = 0}) := (measure_sdiff_null hnull).symm
      _ ≤ _ := measure_mono hsub
  simp only [hpt]
  rw [integral_sub (f := fun y ↦ ∑ i, (jamesStein σ2 y i - θ i) ^ 2 - a y ^ 2 * sumSq y)
    (hJS.sub hA) (hC.const_mul 2),
    integral_sub (f := fun y ↦ ∑ i, (jamesStein σ2 y i - θ i) ^ 2) hJS hA, integral_const_mul]
  linarith

end MetaAnalysis

end CausalInference
