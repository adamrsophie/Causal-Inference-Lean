/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.UnanchoredArmBasedIdentification
public import CausalInference.NetworkMetaRegression.UnanchoredLocalIdentification
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-!
# Identification from subgroup summaries

With the identity link the rows of the subgroup design are the intercept column and the
subgroup covariate means. Each nonempty fiber is an affine subspace whose dimension is the
number of coefficients minus the rank. Point subgroups at zero and each coordinate unit
vector identify the coefficients under any strictly increasing inverse link.

## Main definitions

* `armBasedSubgroupMoments`, `armBasedBinaryPattern`.

## Main results

* `armBased_subgroupMeans_identity`, `armBased_subgroup_fiber_dimension`,
  `armBased_subgroup_fewer_not_identified`, `ArmBasedModel.subgroup_parameters_eq`.
* `armBased_point_subgroups_injective`, `armBased_cross_classified_injective`.
* `armBased_marginal_subgroups_counterexample`.

## References

* C. O. Chandler and K. J. Ishak (2026), *Anchors away: navigating single-arm indirect
  comparisons with multilevel unanchored meta-regression*, arXiv:2606.20341.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory NetworkMetaAnalysis IndirectComparison

variable {p Z : ℕ}

/-- The moment design for subgroup means under the identity link. The coefficient pair is the
slope vector followed by the intercept. -/
noncomputable def armBasedSubgroupMoments (F : Fin Z → Measure (Fin p → ℝ)) :
    ((Fin p → ℝ) × ℝ) →ₗ[ℝ] (Fin Z → ℝ) where
  toFun w z := w.2 + covMean (F z) ⬝ᵥ w.1
  map_add' u v := by
    funext z
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, dotProduct_add]
    ring
  map_smul' a w := by
    funext z
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      change covMean (F z) i * (a * w.1 i) = _
      ring

/-- Integration of the identity link gives the moment design. -/
theorem armBased_subgroupMeans_identity (F : Fin Z → Measure (Fin p → ℝ))
    [∀ z, IsProbabilityMeasure (F z)] (hF : ∀ z i, Integrable (fun x => x i) (F z))
    (w : (Fin p → ℝ) × ℝ) :
    subgroupMeans F id 0 0 w = armBasedSubgroupMoments F w := by
  funext z
  simp only [subgroupMeans, coefMean, coefPred, zero_add, id_eq]
  change (∫ x, w.2 + ∑ i, x i * w.1 i ∂F z) = w.2 + ∑ i, covMean (F z) i * w.1 i
  have hi : ∀ i : Fin p, Integrable (fun x => x i * w.1 i) (F z) := fun i =>
    (hF z i).mul_const _
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hi i),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_mul_const, covMean]

/-- The nonempty fiber at `w` is the affine translate through `w` of the null space of the
moment design. Its dimension is `p + 1` minus the rank of the design. -/
theorem armBased_subgroup_fiber_dimension (F : Fin Z → Measure (Fin p → ℝ))
    [∀ z, IsProbabilityMeasure (F z)] (hF : ∀ z i, Integrable (fun x => x i) (F z))
    (w : (Fin p → ℝ) × ℝ) :
    let A := armBasedSubgroupMoments F
    let S := AffineSubspace.mk' w (LinearMap.ker A)
    {v | subgroupMeans F id 0 0 v = subgroupMeans F id 0 0 w} = (S : Set _) ∧
      Module.finrank ℝ S.direction = p + 1 - Module.finrank ℝ (LinearMap.range A) := by
  intro A S
  refine ⟨?_, ?_⟩
  · ext v
    change subgroupMeans F id 0 0 v = subgroupMeans F id 0 0 w ↔ v ∈ S
    rw [armBased_subgroupMeans_identity F hF, armBased_subgroupMeans_identity F hF]
    change A v = A w ↔ v ∈ AffineSubspace.mk' w (LinearMap.ker A)
    rw [AffineSubspace.mem_mk']
    change A v = A w ↔ A (v - w) = 0
    rw [map_sub, sub_eq_zero]
  · rw [show S.direction = LinearMap.ker A from AffineSubspace.direction_mk' _ _]
    have hd := LinearMap.finrank_range_add_finrank_ker A
    have hp : Module.finrank ℝ ((Fin p → ℝ) × ℝ) = p + 1 := by simp
    omega

/-- Fewer than `p + 1` subgroup reports leave another solution at every parameter pair. -/
theorem armBased_subgroup_fewer_not_identified (F : Fin Z → Measure (Fin p → ℝ))
    [∀ z, IsProbabilityMeasure (F z)] (hF : ∀ z i, Integrable (fun x => x i) (F z))
    (hZ : Z < p + 1) (w : (Fin p → ℝ) × ℝ) :
    ∃ v, v ≠ w ∧ subgroupMeans F id 0 0 v = subgroupMeans F id 0 0 w := by
  let A := armBasedSubgroupMoments F
  have hn : LinearMap.ker A ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hZ)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hn
  refine ⟨w + v, fun e => hv0 (by simpa using congrArg (fun z => z - w) e), ?_⟩
  rw [armBased_subgroupMeans_identity F hF, armBased_subgroupMeans_identity F hF,
    map_add, LinearMap.mem_ker.1 hv, add_zero]

/-- Full column rank of the subgroup moment design identifies the study intercept and the
treatment slope without any restriction on the other treatment slopes. -/
theorem ArmBasedModel.subgroup_parameters_eq {J K : Type*} {D : ArmBasedDesign J K p}
    {π : Kernel ℝ ℝ} {M N : ArmBasedModel J K p} {j : J} {n : ℕ}
    {F : Fin (n + 1) → Measure (Fin p → ℝ)} [∀ z, IsProbabilityMeasure (F z)]
    (hj : D.report j = .subgroups n F) (hF : ∀ z i, Integrable (fun x => x i) (F z))
    (hrank : Function.Injective (armBasedSubgroupMoments F))
    (hd : M.data D π measurable_id = N.data D π measurable_id) :
    M.intercept j = N.intercept j ∧ M.slope (D.treatment j) = N.slope (D.treatment j) := by
  have hobs := ArmBasedModel.observation_eq hj hd
  let u := (M.slope (D.treatment j), M.intercept j)
  let v := (N.slope (D.treatment j), N.intercept j)
  have e : subgroupMeans F id 0 0 u = subgroupMeans F id 0 0 v := by
    funext z
    have hz := congrFun hobs z
    simp only [subgroupMeans, coefMean_eq_shiftMean, zero_add, u, v]
    exact hz
  rw [armBased_subgroupMeans_identity F hF, armBased_subgroupMeans_identity F hF] at e
  exact ⟨congrArg Prod.snd (hrank e), congrArg Prod.fst (hrank e)⟩

/-- Point subgroups containing zero and every coordinate unit vector identify the affine
predictor for any strictly increasing inverse link. -/
theorem armBased_point_subgroups_injective {I : Type*} (x : I → Fin p → ℝ)
    {ginv : ℝ → ℝ} (hmono : StrictMono ginv) (hzero : (0 : Fin p → ℝ) ∈ Set.range x)
    (hunit : ∀ i : Fin p, Pi.single i 1 ∈ Set.range x) :
    Function.Injective (fun w : (Fin p → ℝ) × ℝ => fun z =>
      shiftMean (Measure.dirac (x z)) ginv (fun y => y ⬝ᵥ w.1) w.2) := by
  intro u v e
  have hx (y : Fin p → ℝ) (hy : y ∈ Set.range x) : u.2 + y ⬝ᵥ u.1 = v.2 + y ⬝ᵥ v.1 := by
    obtain ⟨z, rfl⟩ := hy
    apply hmono.injective
    simpa only [shiftMean, integral_dirac] using congrFun e z
  have h0 : u.2 = v.2 := by simpa using hx 0 hzero
  refine Prod.ext (funext fun i => ?_) h0
  have hi := hx (Pi.single i 1) (hunit i)
  rw [h0, single_dotProduct, single_dotProduct, one_mul, one_mul] at hi
  exact add_left_cancel hi

/-- The real vector corresponding to a Boolean covariate pattern. -/
def armBasedBinaryPattern (b : Fin p → Bool) : Fin p → ℝ :=
  fun i => if b i then 1 else 0

/-- All binary covariate patterns determine the intercept and the slope globally. -/
theorem armBased_cross_classified_injective {ginv : ℝ → ℝ} (hmono : StrictMono ginv) :
    Function.Injective (fun w : (Fin p → ℝ) × ℝ => fun b : Fin p → Bool =>
      shiftMean (Measure.dirac (armBasedBinaryPattern b)) ginv (fun y => y ⬝ᵥ w.1) w.2) := by
  refine armBased_point_subgroups_injective armBasedBinaryPattern hmono
    ⟨fun _ => false, rfl⟩ (fun i => ⟨fun j => decide (j = i), ?_⟩)
  funext j
  by_cases e : j = i
  · subst j
    simp [armBasedBinaryPattern]
  · simp [armBasedBinaryPattern, e, Pi.single_eq_of_ne]

/-- With the exponential inverse link and a joint law supported on two diagonal binary
patterns, all four marginal subgroup means are the same for slopes `(1, 0)` and `(0, 1)`.
Both intercepts are zero. The two covariates then yield the same subgroup law at each level. -/
theorem armBased_marginal_subgroups_counterexample :
    let F := fun (z : Fin 2 × Bool) =>
      Measure.dirac (fun _ : Fin 2 => if z.2 then (1 : ℝ) else 0)
    let u : (Fin 2 → ℝ) × ℝ := (![(1 : ℝ), 0], 0)
    let v : (Fin 2 → ℝ) × ℝ := (![(0 : ℝ), 1], 0)
    u.1 ≠ v.1 ∧ (∀ z, shiftMean (F z) Real.exp (fun x => x ⬝ᵥ u.1) u.2 =
      if z.2 then Real.exp 1 else 1) ∧
      ∀ z, shiftMean (F z) Real.exp (fun x => x ⬝ᵥ u.1) u.2 =
        shiftMean (F z) Real.exp (fun x => x ⬝ᵥ v.1) v.2 := by
  intro F u v
  refine ⟨fun e => ?_, ?_, ?_⟩
  · have e0 := congrFun e 0
    norm_num [u, v] at e0
  · rintro ⟨_, b⟩
    cases b <;> norm_num [F, u, shiftMean, dotProduct, Fin.sum_univ_two]
  · rintro ⟨_, b⟩
    cases b <;> norm_num [F, u, v, shiftMean, dotProduct, Fin.sum_univ_two]

end CausalInference.NetworkMetaRegression
