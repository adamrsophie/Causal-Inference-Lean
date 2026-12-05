/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.UnanchoredArmBasedIdentification

/-!
# Unrestricted slopes with single study means

When every report on a treatment consists of one mean, each study intercept can be
recalibrated separately to accommodate any slope for that treatment. The contrast against
a treatment with full rank individual data remains identified in the aggregate study's
own population, but some target populations distinguish the recalibrated models.

## Main definitions

* `ArmBasedModel.recalibrate`.

## Main results

* `ArmBasedModel.recalibrate_data_eq`, `ArmBasedModel.exists_equal_data_different_contrast`,
  `ArmBasedModel.aggregate_population_contrast_identified`.

## References

* C. O. Chandler and K. J. Ishak (2026), *Anchors away: navigating single-arm indirect
  comparisons with multilevel unanchored meta-regression*, arXiv:2606.20341.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory EffectMeasure NetworkMetaAnalysis

namespace ArmBasedModel

variable {J K : Type*} {p : ℕ} {D : ArmBasedDesign J K p} {π : Kernel ℝ ℝ}
  {ginv : ℝ → ℝ} {k : K} {M : ArmBasedModel J K p}

/-- Replace one treatment slope and recalibrate each intercept of that treatment using the
corresponding study mean and covariate law. -/
noncomputable def recalibrate (D : ArmBasedDesign J K p) (ginv : ℝ → ℝ)
    (M : ArmBasedModel J K p) (k : K) (β : Fin p → ℝ) : ArmBasedModel J K p :=
  open Classical in
  ⟨fun j => if D.treatment j = k then
    calibratedShift (D.law j) ginv β (M.mean D ginv j (D.law j)) else M.intercept j,
    Function.update M.slope k β⟩

/-- The recalibrated treatment has the prescribed slope. -/
@[simp] theorem recalibrate_slope (β : Fin p → ℝ) :
    (M.recalibrate D ginv k β).slope k = β := by
  classical
  simp [recalibrate]

private theorem coefficients_of_ne {j : J} (hj : D.treatment j ≠ k) (β : Fin p → ℝ) :
    (M.recalibrate D ginv k β).intercept j = M.intercept j ∧
      (M.recalibrate D ginv k β).slope (D.treatment j) = M.slope (D.treatment j) := by
  classical
  simp [recalibrate, hj, Function.update_of_ne]

/-- Every study of a different treatment has an unchanged surface. -/
theorem recalibrate_surface_of_ne {j : J} (hj : D.treatment j ≠ k) (β : Fin p → ℝ) :
    (M.recalibrate D ginv k β).surface D ginv j = M.surface D ginv j := by
  obtain ⟨hi, hs⟩ := coefficients_of_ne (M := M) (ginv := ginv) hj β
  funext x
  simp only [surface, hi, hs]

private theorem mean_recalibrate {j : J} (hj : D.treatment j = k) (hmono : StrictMono ginv)
    (hcont : Continuous ginv) (hP : IsProbabilityMeasure (D.law j))
    (hint : ∀ (b : Fin p → ℝ) c, Integrable (fun x => ginv (c + x ⬝ᵥ b)) (D.law j))
    (β : Fin p → ℝ) :
    (M.recalibrate D ginv k β).mean D ginv j (D.law j) = M.mean D ginv j (D.law j) := by
  classical
  let := hP
  have hdot (b : Fin p → ℝ) : Measurable (fun x : Fin p → ℝ => x ⬝ᵥ b) :=
    (by unfold dotProduct; fun_prop : Continuous fun x : Fin p → ℝ => x ⬝ᵥ b).measurable
  have hr : M.mean D ginv j (D.law j) ∈ Set.range ginv := by
    rw [← range_shiftMean hmono hcont (hdot _) (hint (M.slope (D.treatment j)))]
    exact ⟨M.intercept j, rfl⟩
  rw [← range_shiftMean hmono hcont (hdot β) (hint β)] at hr
  refine Eq.trans ?_ (shiftMean_calibratedShift hr)
  simp [mean, recalibrate, hj]

/-- If all studies of the edited treatment report one mean each, every slope gives exactly the
same data after study specific recalibration. -/
theorem recalibrate_data_eq (hmono : StrictMono ginv) (hcont : Continuous ginv)
    (hagg : ∀ j, D.treatment j = k → D.report j = .aggregate)
    (hP : ∀ j, D.treatment j = k → IsProbabilityMeasure (D.law j))
    (hint : ∀ j, D.treatment j = k → ∀ (b : Fin p → ℝ) c,
      Integrable (fun x => ginv (c + x ⬝ᵥ b)) (D.law j)) (β : Fin p → ℝ) :
    (M.recalibrate D ginv k β).data D π hmono.monotone.measurable =
      M.data D π hmono.monotone.measurable := by
  classical
  funext j
  unfold data
  by_cases hj : D.treatment j = k
  · rw [hagg j hj]
    exact mean_recalibrate hj hmono hcont (hP j hj) (hint j hj) β
  · obtain ⟨hi, hs⟩ := coefficients_of_ne (M := M) (ginv := ginv) hj β
    cases D.report j with
    | individual =>
      change (M.recalibrate D ginv k β).individualLaw D π hmono.monotone.measurable j =
        M.individualLaw D π hmono.monotone.measurable j
      unfold individualLaw
      congr 1
      ext1 x
      simp only [Kernel.comap_apply, recalibrate_surface_of_ne hj β]
    | aggregate => simp only [observation, mean, hi, hs]; rfl
    | subgroups => simp only [observation, mean, hi, hs]; rfl

/-- Any changed slope for an aggregate only treatment changes the contrast against another
treatment at some target point mass, while preserving all observations. The scale must invert
the inverse link so it distinguishes the two pointwise means. -/
theorem exists_equal_data_different_contrast {j l : J} (hj : D.treatment j = k)
    (hl : D.treatment l ≠ k) (hmono : StrictMono ginv) (hcont : Continuous ginv)
    (hagg : ∀ u, D.treatment u = k → D.report u = .aggregate)
    (hP : ∀ u, D.treatment u = k → IsProbabilityMeasure (D.law u))
    (hint : ∀ u, D.treatment u = k → ∀ (b : Fin p → ℝ) c,
      Integrable (fun x => ginv (c + x ⬝ᵥ b)) (D.law u))
    {h : ℝ → ℝ} (hh : Function.LeftInverse h ginv)
    {β : Fin p → ℝ} (hb : β ≠ M.slope k) :
    ∃ (N : ArmBasedModel J K p) (x : Fin p → ℝ), N.slope k = β ∧
      N.data D π hmono.monotone.measurable = M.data D π hmono.monotone.measurable ∧
      N.contrast D ginv h j l (Measure.dirac x) ≠
        M.contrast D ginv h j l (Measure.dirac x) := by
  let N := M.recalibrate D ginv k β
  have hs : N.slope k = β := recalibrate_slope _
  refine ⟨N, ?_⟩
  by_contra! hc
  have he (x : Fin p → ℝ) :
      N.intercept j + x ⬝ᵥ β = M.intercept j + x ⬝ᵥ M.slope k := by
    have e := hc x hs (recalibrate_data_eq hmono hcont hagg hP hint β)
    unfold contrast linkMarginal at e
    have hsl : N.surface D ginv l = M.surface D ginv l := recalibrate_surface_of_ne hl β
    rw [integral_dirac, integral_dirac, integral_dirac, integral_dirac, hsl, sub_left_inj] at e
    rw [surface, surface, hj, hs, hh _, hh _] at e
    exact e
  have hi : N.intercept j = M.intercept j := by simpa using he 0
  apply hb
  funext i
  have := he (Pi.single i 1)
  rw [hi, single_dotProduct, single_dotProduct, one_mul, one_mul] at this
  exact add_left_cancel this

/-- In the aggregate study's own population its observed mean and the individually identified
surface of the comparator determine the marginal contrast, with no shared slope restriction. -/
theorem aggregate_population_contrast_identified [IsMarkovKernel π] {j l : J}
    (hπ : ∀ θ, ∫ y, y ∂π θ = θ) (hmono : StrictMono ginv)
    (hj : D.report j = .aggregate) (hl : D.report l = .individual)
    (hF : IsFiniteMeasure (D.law l)) (hrank : AffineRank (D.law l)) (h : ℝ → ℝ) :
    PointIdentified Set.univ (data D π hmono.monotone.measurable)
      (fun M => M.contrast D ginv h j l (D.law j)) := by
  intro M _ N _ hd
  obtain ⟨hi, hs⟩ := individual_parameters_eq hπ hmono hF hrank hl hd
  have hm : M.mean D ginv j (D.law j) = N.mean D ginv j (D.law j) :=
    observation_eq hj hd
  change h (M.mean D ginv j (D.law j)) - h (M.mean D ginv l (D.law j)) =
    h (N.mean D ginv j (D.law j)) - h (N.mean D ginv l (D.law j))
  rw [hm]
  simp only [mean, hi, hs]

end ArmBasedModel

end CausalInference.NetworkMetaRegression
