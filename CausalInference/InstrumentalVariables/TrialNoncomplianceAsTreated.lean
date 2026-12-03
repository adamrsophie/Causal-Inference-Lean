/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.InstrumentalVariables.TrialNoncompliance

/-!
# As treated and per protocol contrasts in a trial with noncompliance

In a randomized trial with noncompliance, two contrasts are often reported besides the
intention to treat effect: the as treated contrast `E[Y | D = 1] - E[Y | D = 0]`, which compares
patients by the treatment they received, and the per protocol contrast
`E[Y | Z = 1, D = 1] - E[Y | Z = 0, D = 0]`, which keeps only the patients who followed their
allocation. With a constant treatment effect `τ`, each equals `τ` plus a selection term: the
difference of the mean untreated outcomes of the two compared groups. The Wald ratio, by
contrast, recovers `τ` under the assumptions of the LATE theorem
(`TrialNoncompliance.wald_eq_of_effect_ae_eq`).

## Main definitions

* `receivedEq M d`: the event `{D = d}` of the treatment received.
* `protocolEq M z`: the event `{Z = z, D = z}` of following the allocation `z`.
* `untreatedOutcome M`: the outcome without treatment at the realized allocation,
  `Y (Z ω) false ω`.
* `asTreated M μ`, `perProtocol M μ`: the two contrasts, as differences of conditional means.

## Main results

* `asTreated_eq`, `asTreated_eq_iff`: with a constant effect `τ`, the as treated contrast is
  `τ` plus the difference of the mean untreated outcomes of the treated and the untreated; it
  equals `τ` iff that difference is `0`.
* `perProtocol_eq`, `perProtocol_eq_iff`: the same for the per protocol contrast;
  `protocolEq_false_of_oneSided`: under one sided noncompliance the per protocol control group
  is the whole control arm.
* `confoundedIV_asTreated`, `confoundedIV_perProtocol`: in `TrialNoncompliance.confoundedIV`
  both contrasts equal `0.4`, the effect recovered by the Wald ratio: there the treatment
  received is independent of the baseline level, so both selection terms vanish.
* `oneSidedIV`: a trial with one sided noncompliance in which only patients with the high
  baseline level comply. All the assumptions of the LATE theorem hold and the Wald ratio is
  `0.4` (`oneSidedIV_wald`), while the as treated contrast is `26/15` and the per protocol
  contrast is `7/5` (`oneSidedIV_asTreated`, `oneSidedIV_perProtocol`), with selection terms
  `4/3` and `1` (`oneSidedIV_asTreated_selection`, `oneSidedIV_perProtocol_selection`).

## References

* K. DiazOrdaz, A. J. Franchini and R. Grieve, *Methods for estimating complier average causal
  effects for cost-effectiveness analysis*, Journal of the Royal Statistical Society, Series A
  181 (2018), 277 to 297.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace CausalInference

namespace TrialNoncompliance

open IVModel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The event `{D = d}` that the treatment received is `d`. -/
def receivedEq (M : IVModel Ω) (d : Bool) : Set Ω := M.Dobs ⁻¹' {d}

/-- The event `{Z = z, D = z}` that a patient allocated to `z` received `z`. -/
def protocolEq (M : IVModel Ω) (z : Bool) : Set Ω := M.instrumentEq z ∩ receivedEq M z

/-- The outcome without treatment at the realized allocation, `Y (Z ω) false ω`. -/
def untreatedOutcome (M : IVModel Ω) (ω : Ω) : ℝ := M.Y (M.Z ω) false ω

/-- The as treated contrast `E[Y | D = 1] - E[Y | D = 0]`. -/
noncomputable def asTreated (M : IVModel Ω) (μ : Measure Ω) : ℝ :=
  ∫ ω, M.Yobs ω ∂μ[|receivedEq M true] - ∫ ω, M.Yobs ω ∂μ[|receivedEq M false]

/-- The per protocol contrast `E[Y | Z = 1, D = 1] - E[Y | Z = 0, D = 0]`. -/
noncomputable def perProtocol (M : IVModel Ω) (μ : Measure Ω) : ℝ :=
  ∫ ω, M.Yobs ω ∂μ[|protocolEq M true] - ∫ ω, M.Yobs ω ∂μ[|protocolEq M false]

lemma measurableSet_receivedEq (M : IVModel Ω) (d : Bool) : MeasurableSet (receivedEq M d) :=
  M.measurable_Dobs (measurableSet_singleton d)

lemma measurableSet_protocolEq (M : IVModel Ω) (z : Bool) : MeasurableSet (protocolEq M z) :=
  (M.measurableSet_instrumentEq z).inter (measurableSet_receivedEq M z)

lemma integrable_cond_of_integrable [IsFiniteMeasure μ] {s : Set Ω} {f : Ω → ℝ}
    (hf : Integrable f μ) : Integrable f μ[|s] := by
  rcases eq_or_ne (μ s) 0 with h | h
  · rw [cond_eq_zero_of_meas_eq_zero h]; exact integrable_zero_measure
  rw [ProbabilityTheory.cond]
  exact hf.restrict.smul_measure (ENNReal.inv_ne_top.2 h)

/-- On the event `{D = d}`, the observed outcome is `untreatedOutcome + τ d` with `τ d = τ` for
the treated and `0` for the untreated, almost surely, when the unit effect at the realized
allocation is `τ` almost surely. -/
lemma integral_cond_Yobs_eq {M : IVModel Ω} {τ : ℝ}
    (hτ : ∀ᵐ ω ∂μ, M.effect (M.Z ω) ω = τ) {s : Set Ω} (hs : MeasurableSet s) (d : Bool)
    (hsd : s ⊆ receivedEq M d) (hμs : μ s ≠ 0) [IsFiniteMeasure μ]
    (hu : Integrable (untreatedOutcome M) μ) :
    ∫ ω, M.Yobs ω ∂μ[|s] = ∫ ω, untreatedOutcome M ω ∂μ[|s] + (if d then τ else 0) := by
  have := cond_isProbabilityMeasure (μ := μ) hμs
  have hae : ∀ᵐ ω ∂μ[|s], M.Yobs ω = untreatedOutcome M ω + (if d then τ else 0) := by
    filter_upwards [ae_cond_mem hs, cond_absolutelyContinuous.ae_le hτ] with ω hω he
    have hD : M.Dobs ω = d := hsd hω
    simp only [Yobs, untreatedOutcome, hD]
    cases d
    · simp
    · simp only [effect] at he
      simp only [ite_true]
      linarith
  rw [integral_congr_ae hae, integral_add (integrable_cond_of_integrable hu) (integrable_const _),
    integral_const, probReal_univ, one_smul]

/-- **The as treated contrast under a constant effect.** If the unit effect
`Y z true - Y z false` equals `τ` almost surely for both allocations, both groups `{D = 1}` and
`{D = 0}` have positive mass and the untreated outcome is integrable, then
`E[Y | D = 1] - E[Y | D = 0] = τ + (E[Y⁰ | D = 1] - E[Y⁰ | D = 0])`, where `Y⁰` is the untreated
outcome `untreatedOutcome`. -/
theorem asTreated_eq [IsFiniteMeasure μ] {M : IVModel Ω} {τ : ℝ}
    (hτ : ∀ z, ∀ᵐ ω ∂μ, M.effect z ω = τ) (h₁ : μ (receivedEq M true) ≠ 0)
    (h₀ : μ (receivedEq M false) ≠ 0) (hu : Integrable (untreatedOutcome M) μ) :
    asTreated M μ = τ + (∫ ω, untreatedOutcome M ω ∂μ[|receivedEq M true] -
      ∫ ω, untreatedOutcome M ω ∂μ[|receivedEq M false]) := by
  have hτ' : ∀ᵐ ω ∂μ, M.effect (M.Z ω) ω = τ := by
    filter_upwards [hτ true, hτ false] with ω ht hf
    cases M.Z ω <;> assumption
  rw [asTreated, integral_cond_Yobs_eq hτ' (measurableSet_receivedEq M true) true subset_rfl h₁ hu,
    integral_cond_Yobs_eq hτ' (measurableSet_receivedEq M false) false subset_rfl h₀ hu]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

/-- **When the as treated contrast is the effect.** Under the hypotheses of `asTreated_eq`, the
as treated contrast equals `τ` iff the treated and the untreated have the same mean untreated
outcome. -/
theorem asTreated_eq_iff [IsFiniteMeasure μ] {M : IVModel Ω} {τ : ℝ}
    (hτ : ∀ z, ∀ᵐ ω ∂μ, M.effect z ω = τ) (h₁ : μ (receivedEq M true) ≠ 0)
    (h₀ : μ (receivedEq M false) ≠ 0) (hu : Integrable (untreatedOutcome M) μ) :
    asTreated M μ = τ ↔ ∫ ω, untreatedOutcome M ω ∂μ[|receivedEq M true] =
      ∫ ω, untreatedOutcome M ω ∂μ[|receivedEq M false] := by
  rw [asTreated_eq hτ h₁ h₀ hu]
  constructor <;> intro h <;> linarith

/-- **The per protocol contrast under a constant effect.** If the unit effect equals `τ` almost
surely for both allocations, the groups `{Z = 1, D = 1}` and `{Z = 0, D = 0}` have positive mass
and the untreated outcome is integrable, then the per protocol contrast is
`τ + (E[Y⁰ | Z = 1, D = 1] - E[Y⁰ | Z = 0, D = 0])`. -/
theorem perProtocol_eq [IsFiniteMeasure μ] {M : IVModel Ω} {τ : ℝ}
    (hτ : ∀ z, ∀ᵐ ω ∂μ, M.effect z ω = τ) (h₁ : μ (protocolEq M true) ≠ 0)
    (h₀ : μ (protocolEq M false) ≠ 0) (hu : Integrable (untreatedOutcome M) μ) :
    perProtocol M μ = τ + (∫ ω, untreatedOutcome M ω ∂μ[|protocolEq M true] -
      ∫ ω, untreatedOutcome M ω ∂μ[|protocolEq M false]) := by
  have hτ' : ∀ᵐ ω ∂μ, M.effect (M.Z ω) ω = τ := by
    filter_upwards [hτ true, hτ false] with ω ht hf
    cases M.Z ω <;> assumption
  rw [perProtocol, integral_cond_Yobs_eq hτ' (measurableSet_protocolEq M true) true
      inter_subset_right h₁ hu,
    integral_cond_Yobs_eq hτ' (measurableSet_protocolEq M false) false inter_subset_right h₀ hu]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

/-- **When the per protocol contrast is the effect.** Under the hypotheses of `perProtocol_eq`,
the per protocol contrast equals `τ` iff the two compared groups have the same mean untreated
outcome. -/
theorem perProtocol_eq_iff [IsFiniteMeasure μ] {M : IVModel Ω} {τ : ℝ}
    (hτ : ∀ z, ∀ᵐ ω ∂μ, M.effect z ω = τ) (h₁ : μ (protocolEq M true) ≠ 0)
    (h₀ : μ (protocolEq M false) ≠ 0) (hu : Integrable (untreatedOutcome M) μ) :
    perProtocol M μ = τ ↔ ∫ ω, untreatedOutcome M ω ∂μ[|protocolEq M true] =
      ∫ ω, untreatedOutcome M ω ∂μ[|protocolEq M false] := by
  rw [perProtocol_eq hτ h₁ h₀ hu]
  constructor <;> intro h <;> linarith

/-- **One sided noncompliance.** If no patient allocated to control receives the treatment,
`D false = false`, the per protocol control group `{Z = 0, D = 0}` is the whole control arm
`{Z = 0}`. -/
theorem protocolEq_false_of_oneSided {M : IVModel Ω} (h : ∀ ω, M.D false ω = false) :
    protocolEq M false = M.instrumentEq false := by
  ext ω
  simp only [protocolEq, receivedEq, instrumentEq, mem_inter_iff, mem_preimage,
    mem_singleton_iff, Dobs, and_iff_left_iff_imp]
  intro hz
  rw [hz, h]

/-! ### The confounded trial of `TrialNoncompliance` -/

section Confounded

open IVHeterogeneity

lemma integral_P2 (f : Space2 → ℝ) : ∫ ω, f ω ∂P2 = (∑ ω, f ω) / 8 := by
  rw [integral_fintype .of_finite]
  have hs : ∀ ω : Space2, P2.real {ω} = 1 / 8 := fun ω => by
    rw [measureReal_def, P2_singleton]
    norm_num [ENNReal.toReal_inv]
  simp only [hs, smul_eq_mul, ← Finset.mul_sum]
  ring

lemma integral_cond_P2 (s : Set Space2) (f : Space2 → ℝ) :
    ∫ ω, f ω ∂P2[|s] = (∑ ω, s.indicator f ω) / ∑ ω, s.indicator 1 ω := by
  have hs : MeasurableSet s := (Set.to_countable s).measurableSet
  rw [integral_cond_eq_inv_mul, ← integral_indicator hs, ← integral_indicator_one hs,
    integral_P2, integral_P2, ← div_eq_inv_mul]
  rcases eq_or_ne (∑ ω, s.indicator (1 : Space2 → ℝ) ω) 0 with h | h
  · have h0 : ∑ ω, s.indicator f ω = 0 := by
      refine Finset.sum_eq_zero fun ω _ => ?_
      have hle := Finset.single_le_sum (f := fun ω => s.indicator (1 : Space2 → ℝ) ω)
        (fun ω _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω) (Finset.mem_univ ω)
      rw [h] at hle
      by_cases hω : ω ∈ s
      · simp [hω] at hle; linarith
      · simp [hω]
    simp [h, h0]
  · field_simp

/-- **Instance.** In `confoundedIV` the as treated contrast is `0.4`: the treated and the
untreated have the same mean baseline level `2`. -/
theorem confoundedIV_asTreated : asTreated confoundedIV P2 = 0.4 := by
  simp only [asTreated, integral_cond_P2, receivedEq, Fintype.sum_prod_type, Fintype.sum_bool,
    Fin.sum_univ_two, Set.indicator, mem_preimage, mem_singleton_iff, Yobs, Dobs, confoundedIV,
    treatmentRule, twoGain]
  norm_num

/-- **Instance.** In `confoundedIV` the per protocol contrast is `0.4`: both compliant groups
contain two units of baseline level `1` for one of level `3`. -/
theorem confoundedIV_perProtocol : perProtocol confoundedIV P2 = 0.4 := by
  simp only [perProtocol, integral_cond_P2, protocolEq, receivedEq, instrumentEq,
    Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, Set.indicator, mem_inter_iff,
    mem_preimage, mem_singleton_iff, Yobs, Dobs, confoundedIV, treatmentRule, twoGain]
  norm_num

/-- **Instance.** In `confoundedIV` the as treated contrast, the per protocol contrast and the
Wald ratio all equal `0.4`. -/
theorem confoundedIV_contrasts :
    asTreated confoundedIV P2 = 0.4 ∧ perProtocol confoundedIV P2 = 0.4 ∧
      confoundedIV.wald P2 = 0.4 :=
  ⟨confoundedIV_asTreated, confoundedIV_perProtocol, confoundedIV_wald⟩

end Confounded

/-! ### A trial in which only patients with a high baseline level comply -/

section OneSided

open IVCounterexample IVHeterogeneity

/-- A trial with one sided noncompliance on `IVCounterexample.Space 2` (a fair allocation and an
independent uniform unit type): a unit of type `1` takes the treatment when allocated to it, a
unit of type `0` never does. The outcome is `0.4` times the treatment received plus the baseline
level `twoGain u`, which is `1` for type `0` and `3` for type `1`. -/
def oneSidedIV : IVModel (Space 2) where
  Z := Prod.fst
  D z ω := z && decide (ω.2 = 1)
  Y _ d ω := (if d then 0.4 else 0) + twoGain ω.2
  measurable_Z := measurable_fst
  measurable_D _ := measurable_of_countable _
  measurable_Y _ _ := measurable_of_countable _

theorem oneSidedIV_compliers : oneSidedIV.compliers = {ω | ω.2 = 1} := by
  ext ⟨a, u⟩
  fin_cases u <;> simp [mem_compliers, oneSidedIV]

theorem oneSidedIV_oneSided (ω : Space 2) : oneSidedIV.D false ω = false := rfl

theorem oneSidedIV_assumptions : oneSidedIV.LATEAssumptions (P 2) := by
  have hI : oneSidedIV.InstrumentIndependence (P 2) :=
    indepFun_fst fun u ↦ oneSidedIV.potentials (true, u)
  have hM : oneSidedIV.Monotonicity (P 2) :=
    Filter.Eventually.of_forall fun ⟨a, u⟩ ↦ by fin_cases u <;> simp [oneSidedIV]
  have h₁ : P 2 (oneSidedIV.instrumentEq true) ≠ 0 :=
    P_ne_zero_of_mem (ω := ((true, 0) : Space 2)) rfl
  have h₀ : P 2 (oneSidedIV.instrumentEq false) ≠ 0 :=
    P_ne_zero_of_mem (ω := ((false, 0) : Space 2)) rfl
  refine ⟨fun _ ↦ Filter.EventuallyEq.rfl, hI, hM, ?_, fun _ ↦ .of_finite⟩
  refine (relevance_iff oneSidedIV hI hM h₁ h₀).2 ?_
  rw [measureReal_def]
  exact ENNReal.toReal_pos (P_ne_zero_of_mem (ω := ((true, 1) : Space 2))
    (by simp [oneSidedIV_compliers])) (measure_ne_top _ _)

/-- **Instance.** In `oneSidedIV` the Wald ratio recovers the effect `0.4`. -/
theorem oneSidedIV_wald : oneSidedIV.wald (P 2) = 0.4 :=
  wald_eq_of_effect_ae_eq oneSidedIV_assumptions
    (P_ne_zero_of_mem (ω := ((true, 1) : Space 2)) (by simp [oneSidedIV_compliers])) true
    (Filter.Eventually.of_forall fun ω ↦ by simp [effect, oneSidedIV])

lemma integral_cond_P_two (s : Set (Space 2)) (f : Space 2 → ℝ) :
    ∫ ω, f ω ∂(P 2)[|s] = (∑ ω, s.indicator f ω) / ∑ ω, s.indicator 1 ω := by
  have hs : MeasurableSet s := (Set.to_countable s).measurableSet
  have hP : ∀ g : Space 2 → ℝ, ∫ ω, g ω ∂P 2 = (∑ ω, g ω) / 4 := fun g => by
    rw [integral_P, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    norm_num
  rw [integral_cond_eq_inv_mul, ← integral_indicator hs, ← integral_indicator_one hs, hP, hP,
    ← div_eq_inv_mul]
  rcases eq_or_ne (∑ ω, s.indicator (1 : Space 2 → ℝ) ω) 0 with h | h
  · have h0 : ∑ ω, s.indicator f ω = 0 := by
      refine Finset.sum_eq_zero fun ω _ => ?_
      have hle := Finset.single_le_sum (f := fun ω => s.indicator (1 : Space 2 → ℝ) ω)
        (fun ω _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω) (Finset.mem_univ ω)
      rw [h] at hle
      by_cases hω : ω ∈ s
      · simp [hω] at hle; linarith
      · simp [hω]
    simp [h, h0]
  · field_simp

/-- **Instance.** In `oneSidedIV` the as treated contrast is `26/15`, not the effect `0.4`. -/
theorem oneSidedIV_asTreated : asTreated oneSidedIV (P 2) = 26 / 15 := by
  simp only [asTreated, integral_cond_P_two, receivedEq, Fintype.sum_prod_type, Fintype.sum_bool,
    Fin.sum_univ_two, Set.indicator, mem_preimage, mem_singleton_iff, Yobs, Dobs, oneSidedIV,
    twoGain]
  norm_num

/-- **Instance.** In `oneSidedIV` the per protocol contrast is `7/5`, not the effect `0.4`. -/
theorem oneSidedIV_perProtocol : perProtocol oneSidedIV (P 2) = 7 / 5 := by
  simp only [perProtocol, integral_cond_P_two, protocolEq, receivedEq, instrumentEq,
    Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, Set.indicator, mem_inter_iff,
    mem_preimage, mem_singleton_iff, Yobs, Dobs, oneSidedIV, twoGain]
  norm_num

lemma oneSidedIV_effect (z : Bool) : ∀ᵐ ω ∂(P 2), oneSidedIV.effect z ω = 0.4 :=
  Filter.Eventually.of_forall fun ω ↦ by simp [effect, oneSidedIV]

/-- **Instance of `asTreated_eq`.** In `oneSidedIV`, with all hypotheses discharged, the as
treated contrast is `0.4` plus the selection term `3 - 5/3 = 4/3`: the treated are all of
baseline level `3`, the untreated have mean baseline level `5/3`. -/
theorem oneSidedIV_asTreated_selection :
    asTreated oneSidedIV (P 2) = 0.4 + (∫ ω, untreatedOutcome oneSidedIV ω
        ∂(P 2)[|receivedEq oneSidedIV true] -
      ∫ ω, untreatedOutcome oneSidedIV ω ∂(P 2)[|receivedEq oneSidedIV false]) ∧
    ∫ ω, untreatedOutcome oneSidedIV ω ∂(P 2)[|receivedEq oneSidedIV true] = 3 ∧
    ∫ ω, untreatedOutcome oneSidedIV ω ∂(P 2)[|receivedEq oneSidedIV false] = 5 / 3 := by
  refine ⟨asTreated_eq oneSidedIV_effect
    (P_ne_zero_of_mem (ω := ((true, 1) : Space 2)) (by simp [receivedEq, Dobs, oneSidedIV]))
    (P_ne_zero_of_mem (ω := ((false, 0) : Space 2)) (by simp [receivedEq, Dobs, oneSidedIV]))
    .of_finite, ?_, ?_⟩ <;>
  · simp only [integral_cond_P_two, receivedEq, untreatedOutcome, Fintype.sum_prod_type,
      Fintype.sum_bool, Fin.sum_univ_two, Set.indicator, mem_preimage, mem_singleton_iff, Dobs,
      oneSidedIV, twoGain]
    norm_num

/-- **Instance of `perProtocol_eq`.** In `oneSidedIV`, with all hypotheses discharged, the per
protocol contrast is `0.4` plus the selection term `3 - 2 = 1`: the compliant treated are all of
baseline level `3`, while the control arm has mean baseline level `2`. -/
theorem oneSidedIV_perProtocol_selection :
    perProtocol oneSidedIV (P 2) = 0.4 + (∫ ω, untreatedOutcome oneSidedIV ω
        ∂(P 2)[|protocolEq oneSidedIV true] -
      ∫ ω, untreatedOutcome oneSidedIV ω ∂(P 2)[|protocolEq oneSidedIV false]) ∧
    ∫ ω, untreatedOutcome oneSidedIV ω ∂(P 2)[|protocolEq oneSidedIV true] = 3 ∧
    ∫ ω, untreatedOutcome oneSidedIV ω ∂(P 2)[|protocolEq oneSidedIV false] = 2 := by
  refine ⟨perProtocol_eq oneSidedIV_effect
    (P_ne_zero_of_mem (ω := ((true, 1) : Space 2))
      (by simp [protocolEq, receivedEq, instrumentEq, Dobs, oneSidedIV]))
    (P_ne_zero_of_mem (ω := ((false, 0) : Space 2))
      (by simp [protocolEq, receivedEq, instrumentEq, Dobs, oneSidedIV]))
    .of_finite, ?_, ?_⟩ <;>
  · simp only [integral_cond_P_two, protocolEq, receivedEq, instrumentEq, untreatedOutcome,
      Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, Set.indicator, mem_inter_iff,
      mem_preimage, mem_singleton_iff, Dobs, oneSidedIV, twoGain]
    norm_num

/-- **Instance of `asTreated_eq_iff`, `perProtocol_eq_iff` and `protocolEq_false_of_oneSided`.**
In `oneSidedIV` the per protocol control group is the whole control arm, and neither contrast is
the effect `0.4`, since the compared groups have different mean untreated outcomes. -/
theorem oneSidedIV_eq_iff_instances :
    protocolEq oneSidedIV false = oneSidedIV.instrumentEq false ∧
      asTreated oneSidedIV (P 2) ≠ 0.4 ∧ perProtocol oneSidedIV (P 2) ≠ 0.4 := by
  obtain ⟨-, hA1, hA0⟩ := oneSidedIV_asTreated_selection
  obtain ⟨-, hP1, hP0⟩ := oneSidedIV_perProtocol_selection
  refine ⟨protocolEq_false_of_oneSided oneSidedIV_oneSided, fun h => ?_, fun h => ?_⟩
  · have := (asTreated_eq_iff oneSidedIV_effect
      (P_ne_zero_of_mem (ω := ((true, 1) : Space 2)) (by simp [receivedEq, Dobs, oneSidedIV]))
      (P_ne_zero_of_mem (ω := ((false, 0) : Space 2)) (by simp [receivedEq, Dobs, oneSidedIV]))
      .of_finite).1 h
    rw [hA1, hA0] at this
    norm_num at this
  · have := (perProtocol_eq_iff oneSidedIV_effect
      (P_ne_zero_of_mem (ω := ((true, 1) : Space 2))
        (by simp [protocolEq, receivedEq, instrumentEq, Dobs, oneSidedIV]))
      (P_ne_zero_of_mem (ω := ((false, 0) : Space 2))
        (by simp [protocolEq, receivedEq, instrumentEq, Dobs, oneSidedIV]))
      .of_finite).1 h
    rw [hP1, hP0] at this
    norm_num at this

/-- **The as treated and per protocol contrasts are not the complier effect.** In `oneSidedIV`
all the assumptions of the LATE theorem hold and the Wald ratio is the effect `0.4`, while the
as treated contrast is `26/15` and the per protocol contrast `7/5`. -/
theorem oneSidedIV_contrasts_ne :
    oneSidedIV.LATEAssumptions (P 2) ∧ oneSidedIV.wald (P 2) = 0.4 ∧
      asTreated oneSidedIV (P 2) = 26 / 15 ∧ perProtocol oneSidedIV (P 2) = 7 / 5 ∧
      asTreated oneSidedIV (P 2) ≠ oneSidedIV.wald (P 2) ∧
      perProtocol oneSidedIV (P 2) ≠ oneSidedIV.wald (P 2) := by
  refine ⟨oneSidedIV_assumptions, oneSidedIV_wald, oneSidedIV_asTreated, oneSidedIV_perProtocol,
    ?_, ?_⟩
  · rw [oneSidedIV_asTreated, oneSidedIV_wald]; norm_num
  · rw [oneSidedIV_perProtocol, oneSidedIV_wald]; norm_num

end OneSided

end TrialNoncompliance

end CausalInference
