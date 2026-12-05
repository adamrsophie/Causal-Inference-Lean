/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PointTreatment.WeightedEstimands

/-!
# The propensity trimming rule

The objective is the restricted integral of the reciprocal overlap product divided by the squared
retained probability. Its nonnegative integral allows comparison with sets of infinite loss.

## Main definitions and results

* `trimmingCost` is the reciprocal overlap product.
* `trimmingObjective` is the extended real set objective.
* `exists_trimRegion_minimizes` gives a globally minimizing cutoff satisfying the cutoff equation.
* `univ_minimizes_trimmingObjective` gives a sufficient condition for retaining the entire space.

## References

* R. K. Crump, V. J. Hotz, G. W. Imbens and O. A. Mitnik (2009),
  *Dealing with limited overlap in estimation of average treatment effects*, Biometrika 96,
  pp. 187 to 199.
-/

@[expose] public section

namespace CausalInference.PointTreatment

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {e f : X → ℝ}

/-- The reciprocal of the product of the two propensity probabilities. -/
noncomputable def trimmingCost (e : X → ℝ) (x : X) : ℝ := 1 / overlapTilt e x

/-- The restricted integral of the reciprocal overlap product divided by squared retained mass. -/
noncomputable def trimmingObjective (ν : Measure X) (e : X → ℝ) (A : Set X) : ℝ≥0∞ :=
  (∫⁻ x in A, ENNReal.ofReal (trimmingCost e x) ∂ν) / ν A ^ 2

private theorem measurable_trimmingCost (he : Measurable e) : Measurable (trimmingCost e) :=
  measurable_const.div (he.mul (measurable_const.sub he))

omit [MeasurableSpace X] in
private theorem four_le_trimmingCost (he : ∀ x, e x ∈ Ioo (0 : ℝ) 1) (x : X) :
    4 ≤ trimmingCost e x := by
  have hx := he x
  have hp : 0 < e x * (1 - e x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  apply (le_div_iff₀ hp).2
  nlinarith [sq_nonneg (e x - 1 / 2)]

private theorem integral_lower [IsFiniteMeasure ν] {A : Set X}
    (hf : ∀ x, 4 ≤ f x) (hi : IntegrableOn f A ν) :
    4 * ν.real A ≤ ∫ x in A, f x ∂ν := by
  simpa [mul_comm] using
    (integral_mono (integrable_const (4 : ℝ)) hi hf)

private theorem extended_ratio_eq [IsFiniteMeasure ν] {A : Set X} (hA : 0 < ν.real A)
    (hf : ∀ x, 0 ≤ f x) (hi : IntegrableOn f A ν) :
    (∫⁻ x in A, ENNReal.ofReal (f x) ∂ν) / ν A ^ 2 =
      ENNReal.ofReal ((∫ x in A, f x ∂ν) / ν.real A ^ 2) := by
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hA), ENNReal.ofReal_pow hA.le,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf)]
  simp [measureReal_def]

/-- With finite restricted integral and positive mass, the set objective is a real ratio. -/
theorem trimmingObjective_eq_of_integrableOn [IsFiniteMeasure ν] {A : Set X}
    (he : ∀ x, e x ∈ Ioo (0 : ℝ) 1) (hA : 0 < ν.real A)
    (hi : IntegrableOn (trimmingCost e) A ν) :
    trimmingObjective ν e A =
      ENNReal.ofReal ((∫ x in A, trimmingCost e x ∂ν) / ν.real A ^ 2) :=
  extended_ratio_eq hA (fun x => le_trans (by norm_num) (four_le_trimmingCost he x)) hi

private theorem extended_ratio_eq_top [IsFiniteMeasure ν] {A : Set X}
    (hfm : Measurable f) (hf : ∀ x, 0 ≤ f x) (hi : ¬ IntegrableOn f A ν) :
    (∫⁻ x in A, ENNReal.ofReal (f x) ∂ν) / ν A ^ 2 = ⊤ := by
  have htop : (∫⁻ x in A, ENNReal.ofReal (f x) ∂ν) = ⊤ := by
    by_contra hn
    exact hi ((lintegral_ofReal_ne_top_iff_integrable hfm.aestronglyMeasurable
      (ae_of_all _ hf)).mp hn)
  rw [htop, ENNReal.top_div, ite_eq_right (by finiteness)]

private noncomputable def trimmingPeak (ν : Measure X) (f : X → ℝ) (t : ℝ) : ℝ :=
  ∫ x, max 0 (2 * t - t ^ 2 * f x) ∂ν

private theorem integrable_peak [IsFiniteMeasure ν] (hfm : Measurable f)
    (hf : ∀ x, 4 ≤ f x) (t : ℝ) :
    Integrable (fun x => max 0 (2 * t - t ^ 2 * f x)) ν := by
  refine (integrable_const (2 * |t|)).mono' ?_ ?_
  · exact (measurable_const.max (measurable_const.sub
      (measurable_const.mul hfm))).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (by positivity) (by
      have h := mul_nonneg (sq_nonneg t) (show 0 ≤ f x by linarith [hf x])
      linarith [le_abs_self t])

private theorem peak_continuousOn [IsFiniteMeasure ν] (hfm : Measurable f)
    (hf : ∀ x, 4 ≤ f x) :
    ContinuousOn (trimmingPeak ν f) (Icc 0 (1 / 2)) := by
  refine continuousOn_of_dominated (bound := fun _ => (1 : ℝ))
    (fun t _ => (integrable_peak hfm hf t).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · intro t ht
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (by
      have h := mul_nonneg (sq_nonneg t) (show 0 ≤ f x by linarith [hf x])
      linarith [ht.2])
  · filter_upwards with x
    exact (continuous_const.max (by fun_prop)).continuousOn

private theorem integral_quadratic {A : Set X} [IsFiniteMeasure ν]
    (hi : IntegrableOn f A ν) (t : ℝ) :
    (∫ x in A, 2 * t - t ^ 2 * f x ∂ν) =
      2 * t * ν.real A - t ^ 2 * (∫ x in A, f x ∂ν) := by
  rw [integral_sub (integrable_const _) (hi.const_mul _), integral_const, integral_const_mul]
  simp [smul_eq_mul, mul_comm]

private theorem quadratic_le_peak [IsFiniteMeasure ν] {A : Set X}
    (hfm : Measurable f) (hf : ∀ x, 4 ≤ f x)
    (hA : MeasurableSet A) (hi : IntegrableOn f A ν) (t : ℝ) :
    2 * t * ν.real A - t ^ 2 * (∫ x in A, f x ∂ν) ≤ trimmingPeak ν f t := by
  rw [← integral_quadratic hi, ← integral_indicator hA]
  have hj : IntegrableOn (fun x => 2 * t - t ^ 2 * f x) A ν :=
    (integrable_const _).sub (hi.const_mul _)
  exact integral_mono ((integrable_indicator_iff hA).2 hj)
    (integrable_peak hfm hf t) (by
      intro x
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        exact le_max_right _ _
      · rw [indicator_of_notMem hx]
        exact le_max_left _ _)

private theorem integrableOn_of_upper [IsFiniteMeasure ν] {A : Set X} {c : ℝ}
    (hfm : Measurable f) (hf : ∀ x, 4 ≤ f x) (hA : MeasurableSet A)
    (hc : ∀ x ∈ A, f x ≤ c) : IntegrableOn f A ν := by
  apply Measure.integrableOn_of_bounded (measure_ne_top ν A) hfm.aestronglyMeasurable
  exact (ae_restrict_iff' hA).2 (ae_of_all _ fun x hx => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hf x])]
    exact hc x hx)

private theorem reciprocal_le_peak [IsProbabilityMeasure ν] {A : Set X} {t : ℝ}
    (hfm : Measurable f) (hf : ∀ x, 4 ≤ f x)
    (hA : MeasurableSet A) (hi : IntegrableOn f A ν) (hp : 0 < ν.real A)
    (ht : IsMaxOn (trimmingPeak ν f) (Icc 0 (1 / 2)) t) :
    ν.real A ^ 2 / (∫ x in A, f x ∂ν) ≤ trimmingPeak ν f t := by
  let p := ν.real A
  let I := ∫ x in A, f x ∂ν
  have hlo : 4 * p ≤ I := integral_lower hf hi
  have hI : 0 < I := by linarith
  have hs : p / I ∈ Icc 0 (1 / 2) :=
    ⟨div_nonneg hp.le hI.le, (div_le_iff₀ hI).2 (by linarith)⟩
  have hq := quadratic_le_peak hfm hf hA hi (p / I)
  have heq : 2 * (p / I) * p - (p / I) ^ 2 * I = p ^ 2 / I := by
    field_simp
    ring
  exact heq ▸ hq.trans (ht hs)

private theorem peak_eq_of_level [IsProbabilityMeasure ν] {A : Set X} {t : ℝ}
    (hfm : Measurable f) (hf : ∀ x, 4 ≤ f x) (hA : MeasurableSet A) (ht : 0 < t)
    (hlo : {x | f x < 2 / t} ⊆ A) (hhi : A ⊆ {x | f x ≤ 2 / t}) :
    0 < trimmingPeak ν f t →
      0 < ν.real A ∧ IntegrableOn f A ν ∧
        trimmingPeak ν f t = 2 * t * ν.real A - t ^ 2 * (∫ x in A, f x ∂ν) := by
  have hi := integrableOn_of_upper (ν := ν) hfm hf hA hhi
  have heq : trimmingPeak ν f t =
      2 * t * ν.real A - t ^ 2 * (∫ x in A, f x ∂ν) := by
    rw [← integral_quadratic hi, ← integral_indicator hA, trimmingPeak]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change max 0 (2 * t - t ^ 2 * f x) = A.indicator (fun y => 2 * t - t ^ 2 * f y) x
    by_cases hx : x ∈ A
    · have h : t * f x ≤ 2 := by
        simpa [mul_comm] using (le_div_iff₀ ht).1 (show f x ≤ 2 / t from hhi hx)
      rw [indicator_of_mem hx, max_eq_right]
      nlinarith [mul_nonneg ht.le (sub_nonneg.mpr h)]
    · have h : 2 ≤ t * f x := by
        have hx' : 2 / t ≤ f x := le_of_not_gt (fun h => hx (hlo h))
        simpa [mul_comm] using (div_le_iff₀ ht).1 hx'
      rw [indicator_of_notMem hx, max_eq_left]
      nlinarith [mul_nonneg ht.le (sub_nonneg.mpr h)]
  intro hpos
  refine ⟨?_, hi, heq⟩
  have hI := integral_lower hf hi
  by_contra! hn
  have hmass : ν.real A = 0 := le_antisymm hn measureReal_nonneg
  rw [hmass] at hI heq
  have h := mul_nonneg (sq_nonneg t) (show 0 ≤ ∫ x in A, f x ∂ν by simpa using hI)
  linarith

private theorem exists_positive_peak [IsProbabilityMeasure ν]
    (hfm : Measurable f) (hf : ∀ x, 4 ≤ f x) :
    ∃ t ∈ Icc 0 (1 / 2), 0 < t ∧ 0 < trimmingPeak ν f t ∧
      IsMaxOn (trimmingPeak ν f) (Icc 0 (1 / 2)) t := by
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (by norm_num)) (peak_continuousOn (ν := ν) hfm hf)
  let S (n : ℕ) := {x | f x ≤ n}
  have hu : (⋃ n, S n) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact exists_nat_ge (f x)
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null (μ := ν)
    (s := S) (by rw [hu, measure_univ]; norm_num)
  have hS : MeasurableSet (S n) := measurableSet_le hfm measurable_const
  have hp : 0 < ν.real (S n) :=
    ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)
  have hi := integrableOn_of_upper (ν := ν) hfm hf hS (fun _ h => h)
  have hI : 0 < ∫ x in S n, f x ∂ν := by linarith [integral_lower hf hi]
  have hp' := (div_pos (sq_pos_of_pos hp) hI).trans_le
    (reciprocal_le_peak hfm hf hS hi hp hm)
  refine ⟨t, ht, lt_of_le_of_ne ht.1 ?_, hp', hm⟩
  rintro rfl
  simp [trimmingPeak] at hp'

private theorem peak_cutoff_eq [IsProbabilityMeasure ν] {A : Set X} {t : ℝ}
    (hfm : Measurable f) (hf : ∀ x, 4 ≤ f x) (hA : MeasurableSet A) (ht : 0 < t)
    (hlo : {x | f x < 2 / t} ⊆ A) (hhi : A ⊆ {x | f x ≤ 2 / t})
    (hpos : 0 < trimmingPeak ν f t)
    (hm : IsMaxOn (trimmingPeak ν f) (Icc 0 (1 / 2)) t) :
    0 < ν.real A ∧ IntegrableOn f A ν ∧
      2 / t = 2 * (∫ x in A, f x ∂ν) / ν.real A ∧
      trimmingPeak ν f t = ν.real A ^ 2 / (∫ x in A, f x ∂ν) := by
  obtain ⟨hp, hi, heq⟩ := peak_eq_of_level hfm hf hA ht hlo hhi hpos
  let p := ν.real A
  let I := ∫ x in A, f x ∂ν
  have hI : 0 < I := by linarith [integral_lower hf hi]
  have hle : p ^ 2 / I ≤ 2 * t * p - t ^ 2 * I :=
    (reciprocal_le_peak hfm hf hA hi hp hm).trans_eq heq
  have hsq : (p - t * I) ^ 2 ≤ 0 := by
    have h := (div_le_iff₀ hI).1 hle
    nlinarith only [h]
  have hz : p - t * I = 0 := by nlinarith [sq_nonneg (p - t * I)]
  have htI : t * I = p := by linarith
  refine ⟨hp, hi, ?_, ?_⟩
  · apply (div_eq_div_iff ht.ne' hp.ne').2
    linarith only [htI]
  · apply (eq_div_iff hI.ne').2
    rw [heq]
    change (2 * t * p - t ^ 2 * I) * I = p ^ 2
    calc
      _ = 2 * (t * I) * p - (t * I) ^ 2 := by ring
      _ = _ := by rw [htI]; ring

omit [MeasurableSpace X] in
private theorem trimRegion_eq_sublevel (he : ∀ x, e x ∈ Ioo (0 : ℝ) 1)
    {α : ℝ} (hα : 0 < α) (hhalf : α ≤ 1 / 2) :
    trimRegion e α = {x | trimmingCost e x ≤ 1 / (α * (1 - α))} := by
  ext x
  change (α ≤ e x ∧ e x ≤ 1 - α) ↔ 1 / overlapTilt e x ≤ 1 / (α * (1 - α))
  have hx := he x
  have hp : 0 < overlapTilt e x := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hq : 0 < α * (1 - α) := mul_pos hα (by linarith)
  rw [div_le_div_iff₀ hp hq, one_mul, one_mul]
  have hprod : overlapTilt e x - α * (1 - α) = (e x - α) * (1 - α - e x) := by
    unfold overlapTilt
    ring
  constructor
  · rintro ⟨h₁, h₂⟩
    linarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  · intro h
    have h₂ : 0 ≤ (e x - α) * (1 - α - e x) := by linarith
    constructor
    · by_contra! h₃
      exact (not_lt_of_ge h₂) (mul_neg_of_neg_of_pos (by linarith) (by linarith))
    · by_contra! h₃
      exact (not_lt_of_ge h₂) (mul_neg_of_pos_of_neg (by linarith) (by linarith))

/-- A closed propensity interval attains the least objective among measurable sets of positive
probability. At its cutoff the equation holds with either the closed or the strict cost sublevel. -/
theorem exists_trimRegion_minimizes [IsProbabilityMeasure ν] (he : Measurable e)
    (he' : ∀ x, e x ∈ Ioo (0 : ℝ) 1) :
    ∃ α ∈ Ioc (0 : ℝ) (1 / 2),
      let c := 1 / (α * (1 - α))
      let A := trimRegion e α
      let S := {x | trimmingCost e x < c}
      0 < ν.real A ∧ IntegrableOn (trimmingCost e) A ν ∧
      c = 2 * (∫ x in A, trimmingCost e x ∂ν) / ν.real A ∧
      0 < ν.real S ∧ IntegrableOn (trimmingCost e) S ν ∧
      c = 2 * (∫ x in S, trimmingCost e x ∂ν) / ν.real S ∧
      ∀ B, MeasurableSet B → 0 < ν.real B →
        trimmingObjective ν e A ≤ trimmingObjective ν e B := by
  have hfm := measurable_trimmingCost he
  have hf := four_le_trimmingCost he'
  obtain ⟨t, ht, ht0, hpos, hmax⟩ := exists_positive_peak (ν := ν) hfm hf
  let s := Real.sqrt (1 / 4 - t / 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = 1 / 4 - t / 2 := Real.sq_sqrt (by linarith [ht.2])
  let α : ℝ := 1 / 2 - s
  have hα : 0 < α := by
    dsimp [α]
    nlinarith
  have hhalf : α ≤ 1 / 2 := by dsimp [α]; linarith
  have hprod : α * (1 - α) = t / 2 := by dsimp [α]; nlinarith only [hss]
  have hc : 1 / (α * (1 - α)) = 2 / t := by rw [hprod, div_div_eq_mul_div, one_mul]
  have hA := trimRegion_eq_sublevel he' hα hhalf
  rw [hc] at hA
  have hS : MeasurableSet {x | trimmingCost e x < 2 / t} :=
    measurableSet_lt hfm measurable_const
  have hU : MeasurableSet {x | trimmingCost e x ≤ 2 / t} :=
    measurableSet_le hfm measurable_const
  have hsub : {x | trimmingCost e x < 2 / t} ⊆ {x | trimmingCost e x ≤ 2 / t} :=
    fun x hx => show trimmingCost e x ≤ 2 / t from le_of_lt hx
  obtain ⟨hp, hi, hclosed, hpeak⟩ :=
    peak_cutoff_eq hfm hf hU ht0 hsub Subset.rfl hpos hmax
  obtain ⟨hp', hi', hopen, _⟩ :=
    peak_cutoff_eq hfm hf hS ht0 Subset.rfl hsub hpos hmax
  refine ⟨α, ⟨hα, hhalf⟩, ?_⟩
  dsimp only
  rw [hc, hA]
  refine ⟨hp, hi, hclosed, hp', hi', hopen, fun B hB hpB => ?_⟩
  let U := {x | trimmingCost e x ≤ 2 / t}
  change trimmingObjective ν e U ≤ trimmingObjective ν e B
  by_cases hiB : IntegrableOn (trimmingCost e) B ν
  · rw [trimmingObjective_eq_of_integrableOn he' hp hi,
      trimmingObjective_eq_of_integrableOn he' hpB hiB]
    have hI : 0 < ∫ x in U, trimmingCost e x ∂ν := by linarith [integral_lower hf hi]
    have hIB : 0 < ∫ x in B, trimmingCost e x ∂ν := by linarith [integral_lower hf hiB]
    have h := (reciprocal_le_peak hfm hf hB hiB hpB hmax).trans_eq hpeak
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_iff₀ (sq_pos_of_pos hp) (sq_pos_of_pos hpB)).2
    simpa only [mul_comm] using (div_le_div_iff₀ hIB hI).1 h
  · have htop := extended_ratio_eq_top hfm
      (fun x => le_trans (by norm_num) (hf x)) hiB
    change _ ≤ (∫⁻ x in B, ENNReal.ofReal (trimmingCost e x) ∂ν) / ν B ^ 2
    rw [htop]
    exact le_top

/-- Retaining the entire space minimizes the objective if the cost is bounded by its full mean
plus four. In particular, a cost everywhere at most eight meets this bound. -/
theorem univ_minimizes_trimmingObjective [IsProbabilityMeasure ν]
    (he' : ∀ x, e x ∈ Ioo (0 : ℝ) 1) (hi : Integrable (trimmingCost e) ν)
    (hbound : ∀ x, trimmingCost e x ≤ (∫ z, trimmingCost e z ∂ν) + 4)
    {B : Set X} (hB : MeasurableSet B) (hp : 0 < ν.real B) :
    trimmingObjective ν e univ ≤ trimmingObjective ν e B := by
  let f := trimmingCost e
  let J := ∫ x, f x ∂ν
  let p := ν.real B
  have h₁ : p ≤ 1 := by simp [p]
  have h₂ : 4 * p ≤ ∫ x in B, f x ∂ν := integral_lower (four_le_trimmingCost he') hi.integrableOn
  have h₃ : J ≤ (∫ x in B, f x ∂ν) + (J + 4) * (1 - p) := by
    have hc := integral_mono hi.integrableOn (integrable_const (μ := ν.restrict Bᶜ) (J + 4))
      hbound
    rw [integral_const, smul_eq_mul] at hc
    have hr : (ν.restrict Bᶜ).real univ = ν.real Bᶜ := by
      simp [measureReal_def, Measure.restrict_apply]
    rw [hr, probReal_compl_eq_one_sub hB, mul_comm] at hc
    have hadd : (∫ x in B, f x ∂ν) + (∫ x in Bᶜ, f x ∂ν) = J :=
      integral_add_compl hB hi
    change (∫ x in Bᶜ, f x ∂ν) ≤ (J + 4) * (1 - p) at hc
    linarith only [hc, hadd]
  have hgoal : J * p ^ 2 ≤ ∫ x in B, f x ∂ν := by
    by_cases h : J * p ≤ 4
    · nlinarith only [mul_le_mul_of_nonneg_right h hp.le, h₂]
    · nlinarith only [h₃, mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))
        (sub_nonneg.mpr h₁)]
  rw [trimmingObjective_eq_of_integrableOn he' (by simp) hi.integrableOn,
    trimmingObjective_eq_of_integrableOn he' hp hi.integrableOn]
  simp only [probReal_univ, one_pow, div_one, setIntegral_univ]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (sq_pos_of_pos hp)).2 hgoal)

end CausalInference.PointTreatment
