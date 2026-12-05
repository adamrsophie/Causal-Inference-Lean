/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.UnanchoredArmBased
public import CausalInference.NetworkMetaRegression.UnanchoredIdentification

/-!
# Identification of arm based unanchored models

One full rank individual data study determines the slope of its treatment. Within a set of
treatments sharing prognostic effects, that slope determines the calibration equations for the
aggregate reports. The identified study intercepts yield the standardized pairwise and pooled
contrasts within that set.

## Main definitions

* `ArmBasedDesign.calibrationLaw`, `ArmBasedModel.SharedPrognosticEffects`,
  `ArmBasedModel.sharedClass`.

## Main results

* `ArmBasedModel.shared_parameters_eq`, `ArmBasedModel.contrast_identified`,
  `ArmBasedModel.pooledContrast_identified`, `ArmBasedModel.contrast_eq_calibrated`.
* `ArmBasedModel.individual_parameters_eq`.

## References

* C. O. Chandler and K. J. Ishak (2026), *Anchors away: navigating single-arm indirect
  comparisons with multilevel unanchored meta-regression*, arXiv:2606.20341.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory EffectMeasure NetworkMetaAnalysis

variable {J K : Type*} {p : ℕ}

/-- The law used for intercept calibration from a single reported mean. For a subgroup report,
use its first subgroup. -/
def ArmBasedDesign.calibrationLaw (D : ArmBasedDesign J K p) (j : J) :
    Measure (Fin p → ℝ) :=
  match D.report j with
  | .subgroups _ F => F 0
  | _ => D.law j

namespace ArmBasedModel

variable {D : ArmBasedDesign J K p} {π : Kernel ℝ ℝ} {ginv : ℝ → ℝ}
  {M N : ArmBasedModel J K p} {j : J}

/-- Two models with the same data agree on every reported observation. -/
theorem observation_eq {hg : Measurable ginv} {r : ArmBasedReport p} (hr : D.report j = r)
    (hd : M.data D π hg = N.data D π hg) :
    M.observation D π hg j r = N.observation D π hg j r := by
  subst r
  exact congrFun hd j

/-- The selected calibration mean of a nonindividual report is observed. -/
theorem calibration_mean_eq {hg : Measurable ginv} (hj : D.report j ≠ .individual)
    (hd : M.data D π hg = N.data D π hg) :
    M.mean D ginv j (D.calibrationLaw j) = N.mean D ginv j (D.calibrationLaw j) := by
  cases hr : D.report j with
  | individual => exact (hj hr).elim
  | aggregate =>
    rw [ArmBasedDesign.calibrationLaw, hr]
    exact observation_eq hr hd
  | subgroups n F =>
    rw [ArmBasedDesign.calibrationLaw, hr]
    exact congrFun (observation_eq hr hd) 0

variable [IsMarkovKernel π]

/-- Equality of the joint individual data laws identifies the conditional mean almost
everywhere under the study law. -/
theorem ae_surface_eq_of_individualLaw_eq (hπ : ∀ θ, ∫ y, y ∂π θ = θ)
    {hg : Measurable ginv} (hF : IsFiniteMeasure (D.law j))
    (hd : M.individualLaw D π hg j = N.individualLaw D π hg j) :
    M.surface D ginv j =ᵐ[D.law j] N.surface D ginv j := by
  let := hF
  filter_upwards [Kernel.ae_eq_of_compProd_eq hd] with x hx
  rw [Kernel.comap_apply, Kernel.comap_apply] at hx
  rw [← hπ (M.surface D ginv j x), hx, hπ]

private theorem individual_coefficients (hπ : ∀ θ, ∫ y, y ∂π θ = θ)
    (hmono : StrictMono ginv) (hF : IsFiniteMeasure (D.law j)) (hrank : AffineRank (D.law j))
    (hj : D.report j = .individual)
    (hd : M.data D π hmono.monotone.measurable = N.data D π hmono.monotone.measurable) :
    M.intercept j = N.intercept j ∧ M.slope (D.treatment j) = N.slope (D.treatment j) := by
  have hae := ae_surface_eq_of_individualLaw_eq hπ (hg := hmono.monotone.measurable)
    hF (observation_eq hj hd)
  exact hrank.eq (hae.mono fun _ hx => hmono.injective hx)

/-- The treatments in `T` have one common slope. -/
def SharedPrognosticEffects (M : ArmBasedModel J K p) (T : Set K) : Prop :=
  ∀ k ∈ T, ∀ l ∈ T, M.slope k = M.slope l

/-- Models with a common slope on `T` and integrable calibration integrands for the
aggregate studies of these treatments. -/
def sharedClass (D : ArmBasedDesign J K p) (ginv : ℝ → ℝ) (T : Set K) :
    Set (ArmBasedModel J K p) :=
  {M | M.SharedPrognosticEffects T ∧
    ∀ j, D.treatment j ∈ T → D.report j ≠ .individual → ∀ c,
      Integrable (fun x => ginv (c + x ⬝ᵥ M.slope (D.treatment j))) (D.calibrationLaw j)}

/-- The study intercept is the calibrated shift at its reported mean and its treatment slope. -/
theorem intercept_eq_calibrated (hmono : StrictMono ginv)
    (hF : IsProbabilityMeasure (D.calibrationLaw j))
    (hint : ∀ c, Integrable (fun x => ginv (c + x ⬝ᵥ M.slope (D.treatment j)))
      (D.calibrationLaw j)) :
    M.intercept j = calibratedShift (D.calibrationLaw j) ginv (M.slope (D.treatment j))
      (M.mean D ginv j (D.calibrationLaw j)) := by
  let := hF
  exact (calibratedShift_eq hmono hint).symm

/-- An individual data study of full affine rank identifies the shared slope on `T`. The data
then identify all study intercepts of those treatments, including in studies that report only
aggregate or subgroup means. -/
theorem shared_parameters_eq {T : Set K} {a : J} (hπ : ∀ θ, ∫ y, y ∂π θ = θ)
    (hmono : StrictMono ginv) (ha : D.report a = .individual) (haT : D.treatment a ∈ T)
    (hrank : AffineRank (D.law a))
    (hF : ∀ j, D.report j = .individual → IsFiniteMeasure (D.law j))
    (hn : ∀ j, D.report j = .individual → D.law j ≠ 0)
    (hP : ∀ j, D.report j ≠ .individual → IsProbabilityMeasure (D.calibrationLaw j))
    (hM : M ∈ sharedClass D ginv T) (hN : N ∈ sharedClass D ginv T)
    (hd : M.data D π hmono.monotone.measurable = N.data D π hmono.monotone.measurable) :
    (∀ k ∈ T, M.slope k = N.slope k) ∧
      ∀ j, D.treatment j ∈ T → M.intercept j = N.intercept j := by
  have hs : ∀ k ∈ T, M.slope k = N.slope k := by
    intro k hk
    rw [hM.1 k hk _ haT, hN.1 k hk _ haT]
    exact (individual_coefficients hπ hmono (hF a ha) hrank ha hd).2
  refine ⟨hs, fun j hj => ?_⟩
  by_cases hi : D.report j = .individual
  · have hae := ae_surface_eq_of_individualLaw_eq hπ (hg := hmono.monotone.measurable)
      (hF j hi) (observation_eq hi hd)
    have : (ae (D.law j)).NeBot := ae_neBot.2 (hn j hi)
    obtain ⟨x, hx⟩ := hae.exists
    have he := hmono.injective hx
    change M.intercept j + x ⬝ᵥ M.slope (D.treatment j) =
      N.intercept j + x ⬝ᵥ N.slope (D.treatment j) at he
    rw [hs _ hj] at he
    exact add_right_cancel he
  · rw [intercept_eq_calibrated hmono (hP j hi) (hM.2 j hj hi),
      intercept_eq_calibrated hmono (hP j hi) (hN.2 j hj hi),
      calibration_mean_eq hi hd, hs _ hj]

/-- Every pairwise standardized contrast within the shared set is identified. -/
theorem contrast_identified {T : Set K} {a j l : J} (hπ : ∀ θ, ∫ y, y ∂π θ = θ)
    (hmono : StrictMono ginv) (ha : D.report a = .individual) (haT : D.treatment a ∈ T)
    (hrank : AffineRank (D.law a))
    (hF : ∀ j, D.report j = .individual → IsFiniteMeasure (D.law j))
    (hn : ∀ j, D.report j = .individual → D.law j ≠ 0)
    (hP : ∀ j, D.report j ≠ .individual → IsProbabilityMeasure (D.calibrationLaw j))
    (hj : D.treatment j ∈ T) (hl : D.treatment l ∈ T)
    (Q : Measure (Fin p → ℝ)) (h : ℝ → ℝ) :
    PointIdentified (sharedClass D ginv T) (data D π hmono.monotone.measurable)
      (fun M => M.contrast D ginv h j l Q) := by
  intro M hM N hN hd
  obtain ⟨hs, hi⟩ := shared_parameters_eq hπ hmono ha haT hrank hF hn hP hM hN hd
  simp only [contrast, linkMarginal, surface, hi j hj, hi l hl, hs _ hj, hs _ hl]

/-- Every weighted average of contrasts within the shared set is identified. -/
theorem pooledContrast_identified [Fintype J] {T : Set K} {a : J}
    (hπ : ∀ θ, ∫ y, y ∂π θ = θ) (hmono : StrictMono ginv)
    (ha : D.report a = .individual) (haT : D.treatment a ∈ T) (hrank : AffineRank (D.law a))
    (hF : ∀ j, D.report j = .individual → IsFiniteMeasure (D.law j))
    (hn : ∀ j, D.report j = .individual → D.law j ≠ 0)
    (hP : ∀ j, D.report j ≠ .individual → IsProbabilityMeasure (D.calibrationLaw j))
    {k l : K} (hk : k ∈ T) (hl : l ∈ T) (Q : Measure (Fin p → ℝ)) (h : ℝ → ℝ)
    (w : J × J → ℝ) (hw : ∑ q ∈ studyPairs D k l, w q = 1) :
    PointIdentified (sharedClass D ginv T) (data D π hmono.monotone.measurable)
      (fun M => M.pooledContrast D ginv h k l Q w hw) := by
  classical
  intro M hM N hN hd
  refine Finset.sum_congr rfl fun q hq => congrArg (fun t => w q * t) ?_
  have e := (Finset.mem_filter.mp hq).2
  exact contrast_identified hπ hmono ha haT hrank hF hn hP
    (e.1 ▸ hk) (e.2 ▸ hl) Q h M hM N hN hd

open Classical in
/-- The plug in formula uses the common slope and calibrates the intercept of every
nonindividual study at its reported mean. Individual study intercepts are used directly. -/
theorem contrast_eq_calibrated {T : Set K} {a j l : J} (hmono : StrictMono ginv)
    (hM : M ∈ sharedClass D ginv T) (ha : D.treatment a ∈ T)
    (hj : D.treatment j ∈ T) (hl : D.treatment l ∈ T)
    (hP : ∀ j, D.report j ≠ .individual → IsProbabilityMeasure (D.calibrationLaw j))
    (Q : Measure (Fin p → ℝ)) (h : ℝ → ℝ) :
    let β := M.slope (D.treatment a)
    let c := fun u => if D.report u = .individual then M.intercept u else
      calibratedShift (D.calibrationLaw u) ginv β (M.mean D ginv u (D.calibrationLaw u))
    M.contrast D ginv h j l Q = h (shiftMean Q ginv (fun x => x ⬝ᵥ β) (c j)) -
      h (shiftMean Q ginv (fun x => x ⬝ᵥ β) (c l)) := by
  classical
  dsimp only
  have hc : ∀ u, D.treatment u ∈ T →
      (if D.report u = .individual then M.intercept u else
        calibratedShift (D.calibrationLaw u) ginv (M.slope (D.treatment a))
          (M.mean D ginv u (D.calibrationLaw u))) = M.intercept u := by
    intro u hu
    split_ifs with hi
    · rfl
    · rw [← hM.1 _ hu _ ha]
      exact (intercept_eq_calibrated hmono (hP u hi) (hM.2 u hu hi)).symm
  rw [hc j hj, hc l hl]
  simp only [contrast, linkMarginal, surface, hM.1 _ hj _ ha, hM.1 _ hl _ ha, shiftMean]

/-- Full rank individual data identify their own intercept and treatment slope without any
restriction on the slopes of other treatments. -/
theorem individual_parameters_eq (hπ : ∀ θ, ∫ y, y ∂π θ = θ) (hmono : StrictMono ginv)
    (hF : IsFiniteMeasure (D.law j)) (hrank : AffineRank (D.law j))
    (hj : D.report j = .individual)
    (hd : M.data D π hmono.monotone.measurable = N.data D π hmono.monotone.measurable) :
    M.intercept j = N.intercept j ∧ M.slope (D.treatment j) = N.slope (D.treatment j) :=
  individual_coefficients hπ hmono hF hrank hj hd

end ArmBasedModel

end CausalInference.NetworkMetaRegression
