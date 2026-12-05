/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.UnanchoredArmBasedIdentification

/-!
# Complete pooling of study baselines within treatment

With complete pooling all studies of a treatment have the same intercept. Their calibrated
shifts must therefore agree at the treatment slope, which is identified by one full rank
individual data study of the treatment. Contrasts no longer depend on the selected study pair.

## Main definitions

* `ArmBasedModel.completePooling`.

## Main results

* `ArmBasedModel.complete_pooling_parameters_eq`.
* `ArmBasedModel.complete_pooling_calibrations_eq`,
  `ArmBasedModel.complete_pooling_data_ne`.
* `ArmBasedModel.complete_pooling_contrast_eq`.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026), *Bridging disconnected
  networks and single-arm studies with multilevel network meta-regression*, arXiv:2612.04089.
* C. O. Chandler and K. J. Ishak (2026), *Anchors away: navigating single-arm indirect
  comparisons with multilevel unanchored meta-regression*, arXiv:2606.20341.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression.ArmBasedModel

open MeasureTheory ProbabilityTheory EffectMeasure NetworkMetaAnalysis

variable {J K : Type*} {p : ℕ} {D : ArmBasedDesign J K p} {π : Kernel ℝ ℝ}
  {ginv : ℝ → ℝ}

/-- The complete pooling submodel, with treatment intercepts `a` and slopes `β`. -/
def completePooling (D : ArmBasedDesign J K p) (a : K → ℝ) (β : K → Fin p → ℝ) :
    ArmBasedModel J K p :=
  ⟨a ∘ D.treatment, β⟩

/-- The complete pooling submodel identifies both parameters of a treatment from one of
its full rank individual data studies. -/
theorem complete_pooling_parameters_eq [IsMarkovKernel π] {a a' : K → ℝ}
    {β β' : K → Fin p → ℝ} {j : J} (hπ : ∀ θ, ∫ y, y ∂π θ = θ)
    (hmono : StrictMono ginv) (hF : IsFiniteMeasure (D.law j))
    (hrank : AffineRank (D.law j)) (hj : D.report j = .individual)
    (hd : (completePooling D a β).data D π hmono.monotone.measurable =
      (completePooling D a' β').data D π hmono.monotone.measurable) :
    a (D.treatment j) = a' (D.treatment j) ∧ β (D.treatment j) = β' (D.treatment j) :=
  individual_parameters_eq hπ hmono hF hrank hj hd

/-- Aggregate reports of the same treatment have equal calibrated shifts under complete
pooling. The restriction uses the treatment slope in both calibration equations. -/
theorem complete_pooling_calibrations_eq (a : K → ℝ) (β : K → Fin p → ℝ)
    {j l : J} (ht : D.treatment j = D.treatment l) (hmono : StrictMono ginv)
    (hP : ∀ u, IsProbabilityMeasure (D.calibrationLaw u))
    (hint : ∀ u c, Integrable (fun x => ginv (c + x ⬝ᵥ β (D.treatment u)))
      (D.calibrationLaw u)) :
    calibratedShift (D.calibrationLaw j) ginv (β (D.treatment j))
        ((completePooling D a β).mean D ginv j (D.calibrationLaw j)) =
      calibratedShift (D.calibrationLaw l) ginv (β (D.treatment l))
        ((completePooling D a β).mean D ginv l (D.calibrationLaw l)) := by
  have h1 := intercept_eq_calibrated (M := completePooling D a β) hmono (hP j) (hint j)
  have h2 := intercept_eq_calibrated (M := completePooling D a β) hmono (hP l) (hint l)
  exact h1.symm.trans ((congrArg a ht).trans h2)

/-- At known slopes, unequal calibrated shifts of two aggregate reports of one treatment
rule out complete pooling of the observed data. -/
theorem complete_pooling_data_ne (M : ArmBasedModel J K p) (a : K → ℝ) (β : K → Fin p → ℝ)
    {j l : J} (hj : D.report j ≠ .individual) (hl : D.report l ≠ .individual)
    (ht : D.treatment j = D.treatment l) (hmono : StrictMono ginv)
    (hP : ∀ u, IsProbabilityMeasure (D.calibrationLaw u))
    (hint : ∀ u c, Integrable (fun x => ginv (c + x ⬝ᵥ β (D.treatment u)))
      (D.calibrationLaw u))
    (hne : calibratedShift (D.calibrationLaw j) ginv (β (D.treatment j))
        (M.mean D ginv j (D.calibrationLaw j)) ≠
      calibratedShift (D.calibrationLaw l) ginv (β (D.treatment l))
        (M.mean D ginv l (D.calibrationLaw l))) :
    (completePooling D a β).data D π hmono.monotone.measurable ≠
      M.data D π hmono.monotone.measurable := by
  intro hd
  have hh := complete_pooling_calibrations_eq a β ht hmono hP hint
  rw [calibration_mean_eq hj hd, calibration_mean_eq hl hd] at hh
  exact hne hh

/-- In the complete pooling submodel a contrast depends only on the two treatment labels
and the target law, not on the choice of studies. -/
theorem complete_pooling_contrast_eq (a : K → ℝ) (β : K → Fin p → ℝ)
    {j l j' l' : J} (hj : D.treatment j = D.treatment j') (hl : D.treatment l = D.treatment l')
    (h : ℝ → ℝ) (Q : Measure (Fin p → ℝ)) :
    (completePooling D a β).contrast D ginv h j l Q =
      (completePooling D a β).contrast D ginv h j' l' Q := by
  simp only [contrast, linkMarginal, surface, completePooling, Function.comp_apply, hj, hl]

end CausalInference.NetworkMetaRegression.ArmBasedModel
