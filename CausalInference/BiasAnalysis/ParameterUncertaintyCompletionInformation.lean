/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Entropy, mutual information and the confidence in a decision

A probabilistic analysis of a decision model draws the inputs `X` at random and records the
output `Y`, for instance the difference `ΔU` between the expected utilities of two decisions.
Two summaries of such a simulation are studied here.

* The **confidence** in the preferred one of two decisions is `P(ΔU > 0)` or `P(ΔU < 0)`,
  whichever is larger. When `P(ΔU = 0) = 0` the two probabilities add to one, so the confidence is
  at least `1/2`, with equality only when both equal `1/2`.
* The **mutual information** of a finite joint law `P` of `(X, Y)` is the Kullback-Leibler
  divergence of `P` from the product of its marginals, `I(X; Y) = KL(P ‖ P_X ⊗ P_Y)`. It equals
  `∑ P(x, y) log (P(x, y) / (P(x) P(y)))`, is nonnegative, and vanishes exactly when `X` and `Y`
  are independent. It also equals `H(Y) - H(Y | X)`, so it lies between `0` and the entropy
  `H(Y) = -∑ P(y) log P(y)`, and the **sensitivity score** `S = 100 I(X; Y) / H(Y)` lies in
  `[0, 100]`: `S = 0` exactly under independence and `S = 100` exactly when every cell of positive
  mass carries the whole mass of its row.

## Main results

* `binEntropy_div_log_two_le_one`, `binEntropy_div_log_two_eq_one_iff`: a binary variable has at
  most one bit of entropy, attained only at probability `1/2`.
* `binEntropy_one_twentieth`: a binary variable with probability `1/20` has between `0.286` and
  `0.287` bits of entropy.
* `mutualInfo_eq_sum`, `mutualInfo_nonneg`, `mutualInfo_eq_zero_iff`.
* `mutualInfo_eq_entropy_sub`, `mutualInfo_le_entropy`.
* `sensitivityScore_mem_Icc`, `sensitivityScore_eq_zero_iff`, `sensitivityScore_eq_hundred_iff`.
* `example_sensitivity`: `X` uniform on `{-1, 0, 1}` and `Y = X²` are uncorrelated, yet `S = 100`.
* `confidence_ge_half`, `confidence_of_zero`, `confidence_example`.

## References

* G. C. Critchfield and K. E. Willard, *Probabilistic analysis of decision trees using Monte
  Carlo simulation*, Medical Decision Making 6 (1986), 85 to 92.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real Finset
open scoped ENNReal

namespace CausalInference

namespace ParameterUncertaintyCompletion

/-! ### Binary entropy in bits -/

/-- A binary variable with probability `p ∈ [0, 1]` carries at most one bit of entropy. -/
theorem binEntropy_div_log_two_le_one {p : ℝ} (_hp : p ∈ Set.Icc 0 1) :
    binEntropy p / log 2 ≤ 1 := by
  rw [div_le_one (log_pos one_lt_two)]
  exact binEntropy_le_log_two

/-- One bit is attained only at probability `1/2`, for `p ∈ [0, 1]`. -/
theorem binEntropy_div_log_two_eq_one_iff {p : ℝ} (_hp : p ∈ Set.Icc 0 1) :
    binEntropy p / log 2 = 1 ↔ p = 1 / 2 := by
  rw [div_eq_one_iff_eq (log_pos one_lt_two).ne', binEntropy_eq_log_two, one_div]

/-- **Entropy at `0.05`.** A binary variable with probabilities `0.05` and `0.95` has between
`0.286` and `0.287` bits of entropy. -/
theorem binEntropy_one_twentieth :
    0.286 < binEntropy (1 / 20) / log 2 ∧ binEntropy (1 / 20) / log 2 < 0.287 := by
  have h2a := log_two_gt_d9
  have h2b := log_two_lt_d9
  have hA := abs_log_sub_add_sum_range_le (x := 1 / 5) (by norm_num [abs_of_pos]) 6
  have hB := abs_log_sub_add_sum_range_le (x := 1 / 20) (by norm_num [abs_of_pos]) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hA hB
  rw [abs_le] at hA hB
  norm_num at hA hB
  have hb : binEntropy (1 / 20) =
      (1 / 20) * (4 * log 2 - log (4 / 5)) - (19 / 20) * log (19 / 20) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog,
      show (1 : ℝ) - 1 / 20 = 19 / 20 by norm_num, show (1 : ℝ) / 20 = 4 / 5 / 2 ^ 4 by norm_num,
      log_div (by norm_num) (by norm_num), log_pow]
    push_cast
    ring
  have hl : 0 < log 2 := log_pos one_lt_two
  rw [hb, lt_div_iff₀ hl, div_lt_iff₀ hl]
  constructor <;> nlinarith [hA.1, hA.2, hB.1, hB.2]

/-! ### Mutual information of a finite joint law -/

variable {α β : Type*} [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSingletonClass α] [MeasurableSingletonClass β]

/-- The product `P_X ⊗ P_Y` of the marginals of a joint law `P` of `(X, Y)`. -/
noncomputable def marginalProduct (P : Measure (α × β)) : Measure (α × β) :=
  (P.map Prod.fst).prod (P.map Prod.snd)

/-- The mutual information `I(X; Y) = KL(P ‖ P_X ⊗ P_Y)` of a joint law, in nats. -/
noncomputable def mutualInfo (P : Measure (α × β)) : ℝ :=
  (klDiv P (marginalProduct P)).toReal

/-- The entropy `H(Y) = -∑ P(y) log P(y)` of a law on a finite set, in nats. -/
noncomputable def entropy (ν : Measure β) : ℝ := ∑ y, negMulLog (ν.real {y})

/-- The conditional entropy `H(Y | X) = -∑ P(x, y) log (P(x, y) / P(x))`. -/
noncomputable def condEntropy (P : Measure (α × β)) : ℝ :=
  ∑ z, -(P.real {z} * log (P.real {z} / (P.map Prod.fst).real {z.1}))

/-- The sensitivity score `S = 100 I(X; Y) / H(Y)`. -/
noncomputable def sensitivityScore (P : Measure (α × β)) : ℝ :=
  100 * mutualInfo P / entropy (P.map Prod.snd)

variable {P : Measure (α × β)}

omit [Fintype α] [Fintype β] [MeasurableSingletonClass β] in
lemma real_le_fst [IsFiniteMeasure P] (z : α × β) :
    P.real {z} ≤ (P.map Prod.fst).real {z.1} := by
  rw [map_measureReal_apply_of_aemeasurable measurable_fst.aemeasurable
    (measurableSet_singleton _)]
  exact measureReal_mono (fun w hw => by rw [Set.mem_singleton_iff] at hw; simp [hw])

omit [Fintype α] [Fintype β] [MeasurableSingletonClass α] in
lemma real_le_snd [IsFiniteMeasure P] (z : α × β) :
    P.real {z} ≤ (P.map Prod.snd).real {z.2} := by
  rw [map_measureReal_apply_of_aemeasurable measurable_snd.aemeasurable
    (measurableSet_singleton _)]
  exact measureReal_mono (fun w hw => by rw [Set.mem_singleton_iff] at hw; simp [hw])

omit [Fintype β] in
lemma snd_real_eq_sum [IsFiniteMeasure P] (y : β) :
    (P.map Prod.snd).real {y} = ∑ x, P.real {(x, y)} := by
  classical
  rw [map_measureReal_apply_of_aemeasurable measurable_snd.aemeasurable
    (measurableSet_singleton _)]
  have : Prod.snd ⁻¹' {y} = ((Finset.univ : Finset α).image (fun x => (x, y)) : Set (α × β)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_image, Finset.coe_univ,
      Set.image_univ, Set.mem_range, Prod.mk.injEq]
    exact ⟨fun h => ⟨a, rfl, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
  rw [this, ← sum_measureReal_singleton, Finset.sum_image (fun a _ b _ h => by simpa using h)]

omit [Fintype α] [Fintype β] [MeasurableSingletonClass α] [MeasurableSingletonClass β] in
lemma marginalProduct_singleton [IsFiniteMeasure P] (z : α × β) :
    marginalProduct P {z} = (P.map Prod.fst) {z.1} * (P.map Prod.snd) {z.2} := by
  rw [marginalProduct, ← Measure.prod_prod, Set.singleton_prod_singleton]

omit [Fintype α] [Fintype β] in
lemma absolutelyContinuous_marginalProduct [Finite α] [Finite β] [IsFiniteMeasure P] :
    P ≪ marginalProduct P := by
  intro s hs
  have h1 : ∀ z ∈ s, P {z} = 0 := by
    intro z hz
    have hz0 : marginalProduct P {z} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.2 hz) hs
    rw [marginalProduct_singleton] at hz0
    rcases mul_eq_zero.1 hz0 with h | h
    · rw [Measure.map_apply measurable_fst (measurableSet_singleton _)] at h
      exact measure_mono_null (fun w hw => by rw [Set.mem_singleton_iff] at hw; simp [hw]) h
    · rw [Measure.map_apply measurable_snd (measurableSet_singleton _)] at h
      exact measure_mono_null (fun w hw => by rw [Set.mem_singleton_iff] at hw; simp [hw]) h
  exact measure_mono_null (fun z hz => Set.mem_biUnion hz (Set.mem_singleton z))
    ((measure_biUnion_null_iff s.to_countable).2 h1)

omit [Fintype α] [Fintype β] [MeasurableSingletonClass α] [MeasurableSingletonClass β] in
lemma isProbabilityMeasure_marginalProduct [IsProbabilityMeasure P] :
    IsProbabilityMeasure (marginalProduct P) := by
  unfold marginalProduct
  infer_instance

omit [Fintype α] [Fintype β] in
lemma rnDeriv_mul_singleton {μ ν : Measure (α × β)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≪ ν) (z : α × β) : μ.rnDeriv ν z * ν {z} = μ {z} := by
  rw [← lintegral_singleton, Measure.setLIntegral_rnDeriv h]

omit [Fintype α] [Fintype β] in
lemma klDiv_marginalProduct_ne_top [Finite α] [Finite β] [IsProbabilityMeasure P] :
    klDiv P (marginalProduct P) ≠ ∞ := by
  have := isProbabilityMeasure_marginalProduct (P := P)
  exact klDiv_ne_top absolutelyContinuous_marginalProduct Integrable.of_finite

/-- **Mutual information as a sum.** `I(X; Y) = ∑ P(x, y) log (P(x, y) / (P(x) P(y)))`. -/
theorem mutualInfo_eq_sum [IsProbabilityMeasure P] :
    mutualInfo P = ∑ z, P.real {z} *
      log (P.real {z} / ((P.map Prod.fst).real {z.1} * (P.map Prod.snd).real {z.2})) := by
  have := isProbabilityMeasure_marginalProduct (P := P)
  have hac := absolutelyContinuous_marginalProduct (P := P)
  rw [mutualInfo, toReal_klDiv_of_measure_eq hac (by simp),
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [smul_eq_mul, llr]
  rcases eq_or_ne (P {z}) 0 with h0 | h0
  · simp [measureReal_def, h0]
  · have hq : marginalProduct P {z} ≠ 0 := fun h => h0 (hac h)
    have hr : P.rnDeriv (marginalProduct P) z = P {z} / marginalProduct P {z} := by
      rw [← rnDeriv_mul_singleton hac z, ENNReal.mul_div_cancel_right hq (measure_ne_top _ _)]
    rw [hr, ENNReal.toReal_div, marginalProduct_singleton, ENNReal.toReal_mul]
    rfl

omit [Fintype α] [Fintype β] [MeasurableSingletonClass α] [MeasurableSingletonClass β] in
/-- Mutual information is nonnegative. -/
theorem mutualInfo_nonneg : 0 ≤ mutualInfo P := ENNReal.toReal_nonneg

omit [Fintype α] [Fintype β] in
/-- **Mutual information vanishes exactly under independence.** -/
theorem mutualInfo_eq_zero_iff [Finite α] [Finite β] [IsProbabilityMeasure P] :
    mutualInfo P = 0 ↔ IndepFun Prod.fst Prod.snd P := by
  have := isProbabilityMeasure_marginalProduct (P := P)
  rw [mutualInfo, ENNReal.toReal_eq_zero_iff, or_iff_left klDiv_marginalProduct_ne_top,
    klDiv_eq_zero_iff, indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
  rw [show (fun ω : α × β => (ω.1, ω.2)) = id from rfl, Measure.map_id]
  rfl

omit [Fintype α] [Fintype β] [MeasurableSingletonClass β] in
lemma condEntropy_term_nonneg [IsFiniteMeasure P] (z : α × β) :
    0 ≤ -(P.real {z} * log (P.real {z} / (P.map Prod.fst).real {z.1})) := by
  rw [neg_nonneg]
  exact mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg
    (log_nonpos (div_nonneg measureReal_nonneg measureReal_nonneg)
      (div_le_one_of_le₀ (real_le_fst z) measureReal_nonneg))

omit [MeasurableSingletonClass β] in
/-- The conditional entropy is nonnegative. -/
theorem condEntropy_nonneg [IsFiniteMeasure P] : 0 ≤ condEntropy P :=
  Finset.sum_nonneg fun z _ => condEntropy_term_nonneg z

/-- **The chain rule** `I(X; Y) = H(Y) - H(Y | X)`. -/
theorem mutualInfo_eq_entropy_sub [IsProbabilityMeasure P] :
    mutualInfo P = entropy (P.map Prod.snd) - condEntropy P := by
  rw [mutualInfo_eq_sum, entropy, condEntropy, Finset.sum_neg_distrib, sub_neg_eq_add]
  have hterm : ∀ z : α × β, P.real {z} *
      log (P.real {z} / ((P.map Prod.fst).real {z.1} * (P.map Prod.snd).real {z.2})) =
      -P.real {z} * log ((P.map Prod.snd).real {z.2}) +
        P.real {z} * log (P.real {z} / (P.map Prod.fst).real {z.1}) := by
    intro z
    rcases (measureReal_nonneg (μ := P) (s := {z})).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hx := hpos.trans_le (real_le_fst z)
      have hy := hpos.trans_le (real_le_snd z)
      rw [log_div hpos.ne' (mul_pos hx hy).ne', log_mul hx.ne' hy.ne',
        log_div hpos.ne' hx.ne']
      ring
  rw [Finset.sum_congr rfl fun z _ => hterm z, Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← snd_real_eq_sum, negMulLog]

omit [Fintype α] in
/-- Mutual information is at most the entropy of the output. -/
theorem mutualInfo_le_entropy [Finite α] [IsProbabilityMeasure P] :
    mutualInfo P ≤ entropy (P.map Prod.snd) := by
  have := Fintype.ofFinite α
  rw [mutualInfo_eq_entropy_sub]
  linarith [condEntropy_nonneg (P := P)]

omit [MeasurableSingletonClass β] in
/-- The conditional entropy vanishes exactly when every cell of positive mass carries the whole
mass of its row. -/
theorem condEntropy_eq_zero_iff [IsFiniteMeasure P] :
    condEntropy P = 0 ↔ ∀ z, P.real {z} = 0 ∨ P.real {z} = (P.map Prod.fst).real {z.1} := by
  rw [condEntropy, Finset.sum_eq_zero_iff_of_nonneg fun z _ => condEntropy_term_nonneg z]
  refine forall_congr' fun z => ?_
  simp only [Finset.mem_univ, true_implies]
  have hle := real_le_fst (P := P) z
  have hp : 0 ≤ P.real {z} := measureReal_nonneg
  rw [neg_eq_zero, mul_eq_zero, log_eq_zero]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h
    · rcases div_eq_zero_iff.1 h with h | h
      · exact Or.inl h
      · exact Or.inl (le_antisymm (h ▸ hle) hp)
    · right
      have hx : (P.map Prod.fst).real {z.1} ≠ 0 := by rintro h'; simp [h'] at h
      exact (div_eq_one_iff_eq hx).1 h
    · have : 0 ≤ P.real {z} / (P.map Prod.fst).real {z.1} := div_nonneg hp measureReal_nonneg
      linarith
  · rintro (h | h)
    · exact Or.inl h
    · rcases eq_or_ne ((P.map Prod.fst).real {z.1}) 0 with hx | hx
      · exact Or.inl (h.trans hx)
      · exact Or.inr (Or.inr (Or.inl ((div_eq_one_iff_eq hx).2 h)))

omit [Fintype α] in
/-- **The sensitivity score lies in `[0, 100]`** when the output has positive entropy. -/
theorem sensitivityScore_mem_Icc [Finite α] [IsProbabilityMeasure P]
    (hH : 0 < entropy (P.map Prod.snd)) :
    sensitivityScore P ∈ Set.Icc 0 100 := by
  refine ⟨div_nonneg (mul_nonneg (by norm_num) mutualInfo_nonneg) hH.le, ?_⟩
  rw [sensitivityScore, div_le_iff₀ hH]
  nlinarith [mutualInfo_le_entropy (P := P)]

omit [Fintype α] in
/-- `S = 0` exactly under independence. -/
theorem sensitivityScore_eq_zero_iff [Finite α] [IsProbabilityMeasure P]
    (hH : 0 < entropy (P.map Prod.snd)) :
    sensitivityScore P = 0 ↔ IndepFun Prod.fst Prod.snd P := by
  rw [sensitivityScore, div_eq_zero_iff, or_iff_left hH.ne', mul_eq_zero,
    or_iff_right (by norm_num), mutualInfo_eq_zero_iff]

omit [Fintype α] in
/-- `S = 100` exactly when every cell of positive mass carries the whole mass of its row. -/
theorem sensitivityScore_eq_hundred_iff [Finite α] [IsProbabilityMeasure P]
    (hH : 0 < entropy (P.map Prod.snd)) :
    sensitivityScore P = 100 ↔
      ∀ z, P.real {z} = 0 ∨ P.real {z} = (P.map Prod.fst).real {z.1} := by
  have := Fintype.ofFinite α
  rw [← condEntropy_eq_zero_iff, sensitivityScore, div_eq_iff hH.ne', mutualInfo_eq_entropy_sub]
  constructor <;> intro h <;> linarith

/-! ### An instance: uncorrelated but fully informative -/

/-- `X` uniform on `{-1, 0, 1}` (coded `0, 1, 2`) and `Y = X²` (coded `0, 1`). -/
noncomputable def exampleLaw : Measure (Fin 3 × Fin 2) :=
  ENNReal.ofReal (1 / 3) • (Measure.dirac (0, 1) + Measure.dirac (1, 0) + Measure.dirac (2, 1))

/-- The value of `X`. -/
def exampleX : Fin 3 → ℝ := ![-1, 0, 1]

/-- The value of `Y`. -/
def exampleY : Fin 2 → ℝ := ![0, 1]

lemma exampleLaw_real (z : Fin 3 × Fin 2) :
    exampleLaw.real {z} = if z = (0, 1) ∨ z = (1, 0) ∨ z = (2, 1) then 1 / 3 else 0 := by
  obtain ⟨a, b⟩ := z
  fin_cases a <;> fin_cases b <;>
    simp [exampleLaw, measureReal_def, Measure.dirac_apply']

instance : IsProbabilityMeasure exampleLaw := by
  constructor
  simp only [exampleLaw, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 + 1 = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma exampleLaw_fst (x : Fin 3) : (exampleLaw.map Prod.fst).real {x} = 1 / 3 := by
  rw [map_measureReal_apply_of_aemeasurable measurable_fst.aemeasurable
    (measurableSet_singleton _)]
  have : Prod.fst ⁻¹' {x} =
      (↑({(x, 0), (x, 1)} : Finset (Fin 3 × Fin 2)) : Set (Fin 3 × Fin 2)) := by
    ext ⟨a, b⟩
    fin_cases b <;> simp [eq_comm]
  rw [this, ← sum_measureReal_singleton, Finset.sum_pair (by simp), exampleLaw_real,
    exampleLaw_real]
  fin_cases x <;> simp

lemma exampleLaw_snd (y : Fin 2) :
    (exampleLaw.map Prod.snd).real {y} = if y = 0 then 1 / 3 else 2 / 3 := by
  rw [snd_real_eq_sum, Fin.sum_univ_three, exampleLaw_real, exampleLaw_real, exampleLaw_real]
  fin_cases y <;> norm_num

/-- **Instance.** For `X` uniform on `{-1, 0, 1}` and `Y = X²`, the covariance of `X` and `Y` is
zero, yet each cell of positive mass carries the whole mass of its row:
the entropy of `Y` is `H(1/3) > 0`, the mutual information
equals it, `S = 100`, and `X` and `Y` are not independent. -/
theorem example_sensitivity :
    ∫ z, exampleX z.1 * exampleY z.2 ∂exampleLaw =
        (∫ z, exampleX z.1 ∂exampleLaw) * ∫ z, exampleY z.2 ∂exampleLaw ∧
      entropy (exampleLaw.map Prod.snd) = binEntropy (1 / 3) ∧
      mutualInfo exampleLaw = binEntropy (1 / 3) ∧
      sensitivityScore exampleLaw = 100 ∧ ¬ IndepFun Prod.fst Prod.snd exampleLaw := by
  have hH : entropy (exampleLaw.map Prod.snd) = binEntropy (1 / 3) := by
    rw [entropy, Fin.sum_univ_two, exampleLaw_snd, exampleLaw_snd,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    norm_num
  have hpos : 0 < entropy (exampleLaw.map Prod.snd) := by
    rw [hH]; exact binEntropy_pos (by norm_num) (by norm_num)
  have h100 : sensitivityScore exampleLaw = 100 := by
    rw [sensitivityScore_eq_hundred_iff hpos]
    intro z
    rw [exampleLaw_real, exampleLaw_fst]
    obtain ⟨a, b⟩ := z
    fin_cases a <;> fin_cases b <;> simp
  have hI : mutualInfo exampleLaw = binEntropy (1 / 3) := by
    have hc : condEntropy exampleLaw = 0 :=
      condEntropy_eq_zero_iff.2 ((sensitivityScore_eq_hundred_iff hpos).1 h100)
    rw [mutualInfo_eq_entropy_sub, hc, sub_zero, hH]
  refine ⟨?_, hH, hI, h100, fun h => ?_⟩
  · simp only [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_two, exampleLaw_real, exampleX, exampleY]
    norm_num
  · rw [← mutualInfo_eq_zero_iff, hI] at h
    exact (binEntropy_pos (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)).ne' h

/-! ### Confidence in the preferred one of two decisions -/

/-- **The confidence in the preferred decision is at least `1/2`.** If the difference `D` of the
expected utilities of two decisions vanishes with probability zero, then
`P(D > 0) + P(D < 0) = 1`, the larger of the two is at least `1/2`, and it equals `1/2` exactly
when `P(D > 0) = 1/2`. -/
theorem confidence_ge_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : Ω → ℝ} (hD : Measurable D) (h0 : μ {ω | D ω = 0} = 0) :
    μ.real {ω | 0 < D ω} + μ.real {ω | D ω < 0} = 1 ∧
      1 / 2 ≤ max (μ.real {ω | 0 < D ω}) (μ.real {ω | D ω < 0}) ∧
      (max (μ.real {ω | 0 < D ω}) (μ.real {ω | D ω < 0}) = 1 / 2 ↔
        μ.real {ω | 0 < D ω} = 1 / 2) := by
  have hu : {ω | 0 < D ω} ∪ {ω | D ω < 0} ∪ {ω | D ω = 0} = Set.univ := by
    ext ω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases lt_trichotomy (D ω) 0 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have hm1 : MeasurableSet {ω | D ω < 0} := measurableSet_lt hD measurable_const
  have hm2 : MeasurableSet {ω | D ω = 0} := measurableSet_eq_fun hD measurable_const
  have h1 : μ.real (({ω | 0 < D ω} ∪ {ω | D ω < 0}) ∪ {ω | D ω = 0}) = 1 := by
    rw [hu]; simp
  rw [measureReal_union (Set.disjoint_left.2 fun ω h1 h2 => by
      simp only [Set.mem_union, Set.mem_ofPred_eq] at h1 h2
      rcases h1 with h1 | h1 <;> linarith) hm2,
    measureReal_union (Set.disjoint_left.2 fun ω h1 h2 => by
      simp only [Set.mem_ofPred_eq] at h1 h2; linarith) hm1] at h1
  have hz : μ.real {ω | D ω = 0} = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
  rw [hz, add_zero] at h1
  refine ⟨h1, ?_, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases le_total (1 / 2) (μ.real {ω | 0 < D ω}) with h | h
    · exact h.trans (le_max_left _ _)
    · exact (by linarith : (1 : ℝ) / 2 ≤ μ.real {ω | D ω < 0}).trans (le_max_right _ _)
  · have := le_max_left (μ.real {ω | 0 < D ω}) (μ.real {ω | D ω < 0})
    have := le_max_right (μ.real {ω | 0 < D ω}) (μ.real {ω | D ω < 0})
    linarith
  · rw [h, show μ.real {ω | D ω < 0} = 1 / 2 by linarith, max_self]

/-- **Without the hypothesis the bound fails.** If `D = 0` identically, neither decision is
strictly preferred and both probabilities vanish. -/
theorem confidence_of_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    max (μ.real {_ω : Ω | 0 < (0 : ℝ)}) (μ.real {_ω : Ω | (0 : ℝ) < 0}) = 0 := by
  simp

/-- The law `P(D = 1) = 0.92`, `P(D = -1) = 0.08` on two points. -/
noncomputable def confidenceLaw : Measure (Fin 2) :=
  ENNReal.ofReal (23 / 25) • Measure.dirac 0 + ENNReal.ofReal (2 / 25) • Measure.dirac 1

/-- The difference of expected utilities on the two points. -/
def confidenceDiff : Fin 2 → ℝ := ![1, -1]

instance : IsProbabilityMeasure confidenceLaw := by
  constructor
  simp only [confidenceLaw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- **Instance of `confidence_ge_half`.** With `P(D = 1) = 0.92` and `P(D = -1) = 0.08`, the
hypothesis `P(D = 0) = 0` holds, the two probabilities add to one and the confidence is `0.92`,
above `1/2` and not equal to it. -/
theorem confidence_example :
    confidenceLaw.real {ω | 0 < confidenceDiff ω} +
        confidenceLaw.real {ω | confidenceDiff ω < 0} = 1 ∧
      max (confidenceLaw.real {ω | 0 < confidenceDiff ω})
        (confidenceLaw.real {ω | confidenceDiff ω < 0}) = 23 / 25 ∧
      max (confidenceLaw.real {ω | 0 < confidenceDiff ω})
        (confidenceLaw.real {ω | confidenceDiff ω < 0}) ≠ 1 / 2 := by
  have hp : {ω | 0 < confidenceDiff ω} = {0} := by
    ext ω; fin_cases ω <;> simp [confidenceDiff]
  have hn : {ω | confidenceDiff ω < 0} = {1} := by
    ext ω; fin_cases ω <;> simp [confidenceDiff]
  have hz : {ω | confidenceDiff ω = 0} = ∅ := by
    ext ω; fin_cases ω <;> simp [confidenceDiff]
  obtain ⟨hsum, -, hiff⟩ := confidence_ge_half (μ := confidenceLaw) (D := confidenceDiff)
    (measurable_of_countable _) (by rw [hz, measure_empty])
  have h1 : confidenceLaw.real {ω | 0 < confidenceDiff ω} = 23 / 25 := by
    rw [hp]
    simp [confidenceLaw, measureReal_def, Measure.dirac_apply']
    norm_num
  have h2 : confidenceLaw.real {ω | confidenceDiff ω < 0} = 2 / 25 := by linarith
  refine ⟨hsum, ?_, fun h => ?_⟩
  · rw [h1, h2]; norm_num
  · rw [hiff.1 h] at h1; norm_num at h1

end ParameterUncertaintyCompletion

end CausalInference
