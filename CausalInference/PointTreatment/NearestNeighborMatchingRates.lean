/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Expected nearest neighbor discrepancy

## Main definitions and results

* `nearestSampleDistance`: the minimum distance to a nonempty finite sample.
* `measureReal_nearestSampleDistance_gt`: the probability that every draw misses a closed ball.
* `integral_nearestSampleDistance_interval_le` and `integral_nearestSampleDistance_cube_le`:
  explicit mean discrepancy bounds on the interval and the cube.
* `integral_nearestSampleDistance_uniform_zero`: the exact mean at the left endpoint.

## References

* A. Abadie and G. W. Imbens (2006), *Large Sample Properties of Matching Estimators for
  Average Treatment Effects*, Econometrica 74, 235 to 267.
-/

@[expose] public section

namespace CausalInference.PointTreatment

open MeasureTheory ProbabilityTheory Set Metric Finset
open scoped unitInterval

variable {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
  {P : Measure Ω} {M : ℕ}

/-- The least distance from a query to the draws in a nonempty sample. -/
noncomputable def nearestSampleDistance (hM : 0 < M) (x : X) (z : Fin M → X) : ℝ :=
  univ.inf' ⟨⟨0, hM⟩, mem_univ _⟩ fun i => dist x (z i)

/-- The nearest sample distance is the distance to a draw attaining the minimum. -/
theorem exists_nearestSampleDistance_eq (hM : 0 < M) (x : X) (z : Fin M → X) :
    ∃ i, nearestSampleDistance hM x z = dist x (z i) := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf'
    (show (univ : Finset (Fin M)).Nonempty from ⟨⟨0, hM⟩, mem_univ _⟩)
    (fun i => dist x (z i))
  exact ⟨i, hi⟩

/-- The minimum distance is bounded by the distance to each draw. -/
theorem nearestSampleDistance_le_dist (hM : 0 < M) (x : X) (z : Fin M → X) (i : Fin M) :
    nearestSampleDistance hM x z ≤ dist x (z i) :=
  inf'_le _ (mem_univ i)

/-- A radius is less than the minimum distance precisely when it is less than every distance. -/
theorem lt_nearestSampleDistance_iff (hM : 0 < M) (x : X) (z : Fin M → X) (t : ℝ) :
    t < nearestSampleDistance hM x z ↔ ∀ i, t < dist x (z i) := by
  refine ⟨fun h i => h.trans_le (nearestSampleDistance_le_dist hM x z i), fun h => ?_⟩
  obtain ⟨i, hi⟩ := exists_nearestSampleDistance_eq hM x z
  exact hi.symm ▸ h i

/-- The distance to the nearest draw is continuous in the query and finite sample. -/
theorem continuous_nearestSampleDistance (hM : 0 < M) :
    Continuous (fun p : X × (Fin M → X) => nearestSampleDistance hM p.1 p.2) := by
  exact Continuous.finset_inf'_apply ⟨⟨0, hM⟩, mem_univ _⟩ fun i _ =>
    continuous_fst.dist ((continuous_apply i).comp continuous_snd)

/-- The upper tail of the nearest distance equals the probability of one miss raised to the
number of independent draws. -/
theorem measureReal_nearestSampleDistance_gt [MeasurableSpace X] [BorelSpace X]
    [IsProbabilityMeasure P] {ν : Measure X} [IsProbabilityMeasure ν]
    (hM : 0 < M) {Z : Fin M → Ω → X} (hind : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i) ν P) (x : X) (t : ℝ) :
    P.real {ω | t < nearestSampleDistance hM x (fun i => Z i ω)} =
      (1 - ν.real (closedBall x t)) ^ M := by
  have he : {ω | t < nearestSampleDistance hM x (fun i => Z i ω)} =
      ⋂ i, Z i ⁻¹' (closedBall x t)ᶜ := by
    ext ω
    simp [lt_nearestSampleDistance_iff, Metric.mem_closedBall, dist_comm x]
  rw [he, measureReal_def, hind.meas_iInter
    (fun i => ⟨_, isClosed_closedBall.measurableSet.compl, rfl⟩)]
  have hm (i : Fin M) : P (Z i ⁻¹' (closedBall x t)ᶜ) = ν (closedBall x t)ᶜ := by
    rw [← (hlaw i).map_eq,
      Measure.map_apply_of_aemeasurable (hlaw i).aemeasurable
        isClosed_closedBall.measurableSet.compl]
  simp_rw [hm]
  simp [← measureReal_def, measureReal_compl isClosed_closedBall.measurableSet]

private theorem integral_eq_nearest_tail {D : Ω → ℝ} (hD : Integrable D P)
    (hD₀ : ∀ ω, 0 ≤ D ω) (hD₁ : ∀ ω, D ω ≤ 1) :
    (∫ ω, D ω ∂P) = ∫ t in (0 : ℝ)..1, P.real {ω | t < D ω} := by
  rw [hD.integral_eq_integral_meas_lt (Filter.Eventually.of_forall hD₀),
    intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  intro t ht
  have h : 1 < t := by simpa [and_comm, Set.mem_Ioi, Set.mem_Ioc, and_assoc] using ht
  have he : {ω | t < D ω} = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun ω hω => (hD₁ ω).not_gt (h.trans hω)
  simp [he]

private theorem integral_nearest_tail_majorant (M : ℕ) {c : ℝ} (hc : 0 < c) :
    (∫ t in (0 : ℝ)..1, (1 - c * t) ^ M) =
      (1 - (1 - c) ^ (M + 1)) / (c * (M + 1)) := by
  calc
    _ = c⁻¹ * ∫ t in (0 : ℝ)..c, (1 - t) ^ M := by
      simpa only [mul_zero, mul_one, smul_eq_mul] using
        (intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
          (fun t : ℝ => (1 - t) ^ M) hc.ne')
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ M) 1,
        integral_pow, sub_zero, one_pow]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

private theorem integral_le_of_linear_nearest_tail {D : Ω → ℝ} (hD : Integrable D P)
    (hD₀ : ∀ ω, 0 ≤ D ω) (hD₁ : ∀ ω, D ω ≤ 1) {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (htail : ∀ t ∈ Ioc (0 : ℝ) 1, P.real {ω | t < D ω} ≤ (1 - c * t) ^ M) :
    (∫ ω, D ω ∂P) ≤ 1 / (c * (M + 1)) := by
  rw [integral_eq_nearest_tail hD hD₀ hD₁, intervalIntegral.integral_of_le zero_le_one]
  have hi : IntegrableOn (fun t : ℝ => (1 - c * t) ^ M) (Ioc 0 1) :=
    ((by fun_prop : Continuous (fun t : ℝ => (1 - c * t) ^ M)).intervalIntegrable 0 1).1
  calc
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, (1 - c * t) ^ M :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => measureReal_nonneg) hi
        ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall htail))
    _ = _ := by rw [← intervalIntegral.integral_of_le zero_le_one,
                    integral_nearest_tail_majorant M hc]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr hc₁) _)

/-- Each closed subinterval receives at least its length times the lower mass constant. -/
def HasIntervalMassLowerBound (ν : Measure I) (c : ℝ) : Prop :=
  ∀ a b : I, a ≤ b → c * ((b : ℝ) - a) ≤ ν.real (Icc a b)

/-- Each axis aligned subcube receives at least its volume times the lower mass constant. -/
def HasCubeMassLowerBound {k : ℕ} (ν : Measure (Fin k → I)) (c : ℝ) : Prop :=
  ∀ (a b : Fin k → I) (t : ℝ), 0 ≤ t → t ≤ 1 →
    (∀ i, (b i : ℝ) - a i = t) → c * t ^ k ≤ ν.real (Icc a b)

private theorem exists_interval_subset_closedBall (x : I) {t : ℝ} (ht : 0 ≤ t)
    (ht₁ : t ≤ 1) :
    ∃ a b : I, a ≤ b ∧ (b : ℝ) - a = t ∧ Icc a b ⊆ closedBall x t := by
  let r := min (x : ℝ) (1 - t)
  have hr₀ : 0 ≤ r := le_min x.2.1 (sub_nonneg.mpr ht₁)
  have hr₁ : r + t ≤ 1 := by linarith [min_le_right (x : ℝ) (1 - t)]
  let a : I := ⟨r, hr₀, by linarith⟩
  let b : I := ⟨r + t, by positivity, hr₁⟩
  have har : (a : ℝ) ≤ x := min_le_left _ _
  have hbr : (x : ℝ) ≤ b := by
    change (x : ℝ) ≤ min (x : ℝ) (1 - t) + t
    rw [← min_add_add_right]
    exact le_min (le_add_of_nonneg_right ht) (by linarith [x.2.2])
  refine ⟨a, b, show (a : ℝ) ≤ b by change r ≤ r + t; linarith,
    show (r + t) - r = t by ring, ?_⟩
  intro y hy
  have hay : (a : ℝ) ≤ y := hy.1
  have hby : (y : ℝ) ≤ b := hy.2
  rw [Metric.mem_closedBall]
  change |(y : ℝ) - x| ≤ t
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem unitInterval_dist_le_one (x y : I) : dist x y ≤ 1 := by
  change |(x : ℝ) - y| ≤ 1
  exact abs_le.mpr ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩

private theorem nearest_dist_bounds (hM : 0 < M) (x : X) (z : Fin M → X)
    (hdiam : ∀ y : X, dist x y ≤ 1) :
    0 ≤ nearestSampleDistance hM x z ∧ nearestSampleDistance hM x z ≤ 1 := by
  obtain ⟨i, hi⟩ := exists_nearestSampleDistance_eq hM x z
  rw [hi]
  exact ⟨dist_nonneg, hdiam _⟩

private theorem integrable_nearest_of_dist_le_one [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [IsFiniteMeasure P] (hM : 0 < M)
    {x : X} {Z : Fin M → Ω → X} (hZ : ∀ i, AEMeasurable (Z i) P)
    (hdiam : ∀ y : X, dist x y ≤ 1) :
    Integrable (fun ω => nearestSampleDistance hM x (fun i => Z i ω)) P := by
  have hm := (continuous_nearestSampleDistance (X := X) hM).measurable.comp_aemeasurable
    (aemeasurable_const.prodMk (AEMeasurable.of_eval hZ) :
      AEMeasurable (fun ω => (x, fun i => Z i ω)) P)
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun ω => by
    obtain ⟨h₀, h₁⟩ := nearest_dist_bounds hM x (fun i => Z i ω) hdiam
    simpa [Real.norm_eq_abs, abs_of_nonneg h₀] using h₁

private theorem integral_pow_nearest_le [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [IsProbabilityMeasure P] {ν : Measure X} [IsProbabilityMeasure ν]
    (hM : 0 < M) {Z : Fin M → Ω → X} (hind : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i) ν P) (x : X) (hdiam : ∀ y, dist x y ≤ 1)
    {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0 < c)
    (hmass : ∀ t ∈ Ioc (0 : ℝ) 1, c * t ^ k ≤ ν.real (closedBall x t)) :
    (∫ ω, nearestSampleDistance hM x (fun i => Z i ω) ^ k ∂P) ≤ 1 / (c * (M + 1)) := by
  let D := fun ω => nearestSampleDistance hM x (fun i => Z i ω)
  have hD₀ (ω) : 0 ≤ D ω := (nearest_dist_bounds hM x _ hdiam).1
  have hD₁ (ω) : D ω ≤ 1 := (nearest_dist_bounds hM x _ hdiam).2
  have hi : Integrable D P :=
    integrable_nearest_of_dist_le_one hM (fun i => (hlaw i).aemeasurable) hdiam
  have hpow₁ (ω) : D ω ^ k ≤ 1 := by simpa using pow_le_pow_left₀ (hD₀ ω) (hD₁ ω) k
  have hip : Integrable (fun ω => D ω ^ k) P :=
    (integrable_const (1 : ℝ)).mono' (hi.aestronglyMeasurable.pow k)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hD₀ ω) k)]
        exact hpow₁ ω)
  have hprob (t : ℝ) : ν.real (closedBall x t) ≤ 1 := measureReal_le_one
  have hc₁ : c ≤ 1 := by
    simpa using (hmass 1 ⟨zero_lt_one, le_rfl⟩).trans (hprob 1)
  refine integral_le_of_linear_nearest_tail hip (fun ω => pow_nonneg (hD₀ ω) k)
    hpow₁ hc hc₁ (fun t ht => ?_)
  let r := t ^ ((k : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos ht.1 _
  have hr₁ : r ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by positivity)
  have hrk : r ^ k = t := Real.rpow_inv_natCast_pow ht.1.le hk.ne'
  have he : {ω | t < D ω ^ k} = {ω | r < D ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← hrk]
    exact pow_lt_pow_iff_left₀ hr.le (hD₀ ω) hk.ne'
  change P.real {ω | t < D ω ^ k} ≤ _
  rw [he, measureReal_nearestSampleDistance_gt hM hind hlaw x r]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (hprob r))
    (sub_le_sub_left (by simpa only [hrk] using hmass r ⟨hr, hr₁⟩) 1) M

/-- The expected nearest distance in the unit interval is at most
`1 / (c * (M + 1))` under an interval mass lower bound of `c`. -/
theorem integral_nearestSampleDistance_interval_le [IsProbabilityMeasure P]
    {ν : Measure I} [IsProbabilityMeasure ν] (hM : 0 < M) {Z : Fin M → Ω → I}
    (hind : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) ν P) {c : ℝ} (hc : 0 < c)
    (hmass : HasIntervalMassLowerBound ν c) (x : I) :
    (∫ ω, nearestSampleDistance hM x (fun i => Z i ω) ∂P) ≤ 1 / (c * (M + 1)) := by
  simpa only [pow_one] using
    integral_pow_nearest_le hM hind hlaw x (unitInterval_dist_le_one x)
      Nat.one_pos hc (fun t ht => by
        obtain ⟨a, b, hab, hlen, hsub⟩ := exists_interval_subset_closedBall x ht.1.le ht.2
        simpa only [pow_one, ← hlen] using
          (hmass a b hab).trans (measureReal_mono hsub))

/-- In the sup metric on the unit cube, the expected nearest distance is at most
`c ^ (-(1 / k)) / (M + 1) ^ (1 / k)` under a cube mass lower bound of `c`. -/
theorem integral_nearestSampleDistance_cube_le [IsProbabilityMeasure P] {k : ℕ}
    (hk : 0 < k) {ν : Measure (Fin k → I)} [IsProbabilityMeasure ν]
    (hM : 0 < M) {Z : Fin M → Ω → (Fin k → I)} (hind : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i) ν P) {c : ℝ} (hc : 0 < c)
    (hmass : HasCubeMassLowerBound ν c) (x : Fin k → I) :
    (∫ ω, nearestSampleDistance hM x (fun i => Z i ω) ∂P) ≤
      c ^ (-(k : ℝ)⁻¹) / ((M : ℝ) + 1) ^ ((k : ℝ)⁻¹) := by
  have hdiam (y : Fin k → I) : dist x y ≤ 1 :=
    (dist_pi_le_iff zero_le_one).2 fun i => unitInterval_dist_le_one _ _
  have hball (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : c * t ^ k ≤ ν.real (closedBall x t) := by
    choose a b _ hlen hsub using
      fun i => exists_interval_subset_closedBall (x i) ht.1.le ht.2
    refine (hmass a b t ht.1.le ht.2 hlen).trans (measureReal_mono fun y hy => ?_)
    exact Metric.mem_closedBall.mpr <| (dist_pi_le_iff ht.1.le).2 fun i =>
      Metric.mem_closedBall.mp (hsub i ⟨hy.1 i, hy.2 i⟩)
  let D := fun ω => nearestSampleDistance hM x (fun i => Z i ω)
  have hD₀ (ω) : 0 ≤ D ω := (nearest_dist_bounds hM x _ hdiam).1
  have hD₁ (ω) : D ω ≤ 1 := (nearest_dist_bounds hM x _ hdiam).2
  have hi : Integrable D P :=
    integrable_nearest_of_dist_le_one hM (fun i => (hlaw i).aemeasurable) hdiam
  have hip : Integrable (fun ω => D ω ^ k) P :=
    (integrable_const (1 : ℝ)).mono' (hi.aestronglyMeasurable.pow k)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hD₀ ω) k)]
        simpa using pow_le_pow_left₀ (hD₀ ω) (hD₁ ω) k)
  have hj : (∫ ω, D ω ∂P) ^ k ≤ 1 / (c * (M + 1)) :=
    ((convexOn_pow k).map_integral_le (continuous_pow k).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall hD₀) hi hip).trans
      (integral_pow_nearest_le hM hind hlaw x hdiam hk hc hball)
  have hr : 0 ≤ (1 / (c * ((M : ℝ) + 1))) := by positivity
  calc
    (∫ ω, D ω ∂P) ≤ (1 / (c * ((M : ℝ) + 1))) ^ ((k : ℝ)⁻¹) := by
      apply (pow_le_pow_iff_left₀ (integral_nonneg hD₀) (Real.rpow_nonneg hr _) hk.ne').1
      rwa [Real.rpow_inv_natCast_pow hr hk.ne']
    _ = _ := by
      rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
        Real.mul_rpow hc.le (by positivity), Real.rpow_neg hc.le, one_div,
        mul_inv_rev, div_eq_mul_inv, mul_comm]

/-- The mean nearest distance from zero among `M` independent uniform draws is
exactly `1 / (M + 1)`. -/
theorem integral_nearestSampleDistance_uniform_zero [IsProbabilityMeasure P]
    (hM : 0 < M) {Z : Fin M → Ω → I} (hind : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i) volume P) :
    (∫ ω, nearestSampleDistance hM (0 : I) (fun i => Z i ω) ∂P) = 1 / (M + 1) := by
  have hdiam := unitInterval_dist_le_one (0 : I)
  rw [integral_eq_nearest_tail
    (integrable_nearest_of_dist_le_one hM (fun i => (hlaw i).aemeasurable) hdiam)
    (fun ω => (nearest_dist_bounds hM 0 _ hdiam).1)
    (fun ω => (nearest_dist_bounds hM 0 _ hdiam).2)]
  calc
    _ = ∫ t in (0 : ℝ)..1, (1 - (1 : ℝ) * t) ^ M := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      let b : I := ⟨t, ht⟩
      have he : closedBall (0 : I) t = Iic b := by
        ext y
        rw [Metric.mem_closedBall, Set.mem_Iic]
        change |(y : ℝ) - 0| ≤ t ↔ (y : ℝ) ≤ t
        rw [sub_zero, abs_of_nonneg y.2.1]
      rw [measureReal_nearestSampleDistance_gt hM hind hlaw 0 t, he, measureReal_def,
        unitInterval.volume_Iic, ENNReal.toReal_ofReal ht.1, one_mul]
    _ = _ := by
      rw [integral_nearest_tail_majorant M zero_lt_one]
      simp

end CausalInference.PointTreatment
