/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.UnanchoredArmBasedUnrestricted

/-!
# Two treatments and two single arm studies

The study and treatment labels are both Boolean. The study labeled `true` reports
individual data and the study labeled `false` reports an aggregate mean. The observed
cell parameterization preserves their data exactly.

## Main definitions

* `armBasedPairDesign`.

## Main results

* `armBased_pair_data_eq_iff`, `armBased_pair_shared_identification`,
  `armBased_pair_calibrated`.
* `armBased_pair_unrestricted_slope`, `armBased_pair_source_identification`.

## References

* C. O. Chandler and K. J. Ishak (2026), *Anchors away: navigating single-arm indirect
  comparisons with multilevel unanchored meta-regression*, arXiv:2606.20341.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory EffectMeasure NetworkMetaAnalysis
open ArmBasedModel

variable {p : ℕ}

/-- The two study design with individual evidence for the true treatment and one study
mean for the false treatment. -/
def armBasedPairDesign (FA FB : Measure (Fin p → ℝ)) : ArmBasedDesign Bool Bool p :=
  ⟨id, (fun | true => FA | false => FB), (fun | true => .individual | false => .aggregate)⟩

variable {FA FB : Measure (Fin p → ℝ)} {π : Kernel ℝ ℝ} {ginv : ℝ → ℝ}

private theorem pair_data_true (hg : Measurable ginv) (M : MultilevelModel Bool Bool p) :
    (ofMultilevel id M).data (armBasedPairDesign FA FB) π hg true =
      (MultilevelModel.unanchoredData π hg FA FB true false true false M).1 := by
  change (ofMultilevel id M).individualLaw (armBasedPairDesign FA FB) π hg true = _
  unfold individualLaw MultilevelModel.unanchoredData
  congr 1
  ext1 x
  simp only [Kernel.comap_apply]
  rw [show (ofMultilevel id M).surface (armBasedPairDesign FA FB) ginv true =
      M.surface ginv (M.μ true) true from surface_ofMultilevel _ _ _ _]

private theorem pair_data_false (hg : Measurable ginv) (M : MultilevelModel Bool Bool p) :
    (ofMultilevel id M).data (armBasedPairDesign FA FB) π hg false =
      (MultilevelModel.unanchoredData π hg FA FB true false true false M).2 := by
  change (ofMultilevel id M).mean (armBasedPairDesign FA FB) ginv false FB =
    M.armMean ginv (M.μ false) FB false
  rw [MultilevelModel.armMean_eq_cell]
  rfl

/-- The arm based data on the two observed multilevel cells contain exactly the data in the
two study unanchored comparison. -/
theorem armBased_pair_data_eq_iff (hg : Measurable ginv) (M N : MultilevelModel Bool Bool p) :
    (ofMultilevel id M).data (armBasedPairDesign FA FB) π hg =
      (ofMultilevel id N).data (armBasedPairDesign FA FB) π hg ↔
    MultilevelModel.unanchoredData π hg FA FB true false true false M =
      MultilevelModel.unanchoredData π hg FA FB true false true false N := by
  constructor
  · intro e
    refine Prod.ext (?_) ?_
    · exact (pair_data_true hg M).symm.trans ((congrFun e true).trans (pair_data_true hg N))
    · exact (pair_data_false hg M).symm.trans ((congrFun e false).trans (pair_data_false hg N))
  · intro e
    funext b
    cases b
    · exact (pair_data_false hg M).trans ((congrArg Prod.snd e).trans (pair_data_false hg N).symm)
    · exact (pair_data_true hg M).trans ((congrArg Prod.fst e).trans (pair_data_true hg N).symm)

private theorem pair_contrast (ginv h : ℝ → ℝ) (Q : Measure (Fin p → ℝ))
    (M : MultilevelModel Bool Bool p) :
    (ofMultilevel id M).contrast (armBasedPairDesign FA FB) ginv h false true Q =
      linkMarginal h Q (M.surface ginv (M.μ true) true) (M.surface ginv (M.μ false) false) :=
  contrast_ofMultilevel (armBasedPairDesign FA FB) ginv h M false true Q

private theorem pair_shared_class {M : MultilevelModel Bool Bool p}
    (hM : M ∈ MultilevelModel.unanchoredClass ginv FB true false) :
    ofMultilevel id M ∈ sharedClass (armBasedPairDesign FA FB) ginv Set.univ := by
  have hs := (M.sharedEffectModifiers_pair_iff_cellSlope true false).1 hM.1
  refine ⟨fun k _ l _ => ?_, fun j _ hj => ?_⟩
  · cases k <;> cases l
    · rfl
    · exact hs.symm
    · exact hs
    · rfl
  · cases j
    · exact hM.2
    · exact (hj rfl).elim

/-- Applying the arm based identification theorem to the two study multilevel data identifies
the two cell intercepts, the individual data slope, and every target contrast. -/
theorem armBased_pair_shared_identification [IsMarkovKernel π] [IsFiniteMeasure FA]
    [IsProbabilityMeasure FB] (hπ : ∀ θ, ∫ y, y ∂π θ = θ) (hmono : StrictMono ginv)
    (hrank : AffineRank FA) :
    let S := MultilevelModel.unanchoredClass ginv FB true false
    let obs := MultilevelModel.unanchoredData π hmono.monotone.measurable FA FB
      true false true false
    PointIdentified S obs (fun M => (M.cellIntercept true true, M.cellSlope true,
      M.cellIntercept false false)) ∧
    ∀ (Q : Measure (Fin p → ℝ)) (h : ℝ → ℝ), PointIdentified S obs (fun M =>
      linkMarginal h Q (M.surface ginv (M.μ true) true) (M.surface ginv (M.μ false) false)) := by
  intro S obs
  let D := armBasedPairDesign FA FB
  have hne : FA ≠ 0 := by
    intro hz
    have e : ∀ᵐ x ∂FA, (0 : ℝ) + x ⬝ᵥ (0 : Fin p → ℝ) = 1 + x ⬝ᵥ (0 : Fin p → ℝ) := by
      rw [hz]
      simp
    exact zero_ne_one (hrank.eq e).1
  have hf (j : Bool) (hj : D.report j = .individual) : IsFiniteMeasure (D.law j) := by
    cases j
    · cases hj
    · change IsFiniteMeasure FA
      infer_instance
  have hn (j : Bool) (hj : D.report j = .individual) : D.law j ≠ 0 := by
    cases j
    · cases hj
    · exact hne
  have hp (j : Bool) (hj : D.report j ≠ .individual) :
      IsProbabilityMeasure (D.calibrationLaw j) := by
    cases j
    · change IsProbabilityMeasure FB
      infer_instance
    · exact (hj rfl).elim
  refine ⟨?_, ?_⟩
  · intro M hM N hN hd
    have he := (armBased_pair_data_eq_iff hmono.monotone.measurable M N).2 hd
    obtain ⟨hs, hi⟩ := shared_parameters_eq (a := true) hπ hmono rfl trivial hrank hf hn hp
      (pair_shared_class hM) (pair_shared_class hN) he
    exact Prod.ext (hi true trivial) (Prod.ext (hs true trivial) (hi false trivial))
  · intro Q h M hM N hN hd
    have he := (armBased_pair_data_eq_iff hmono.monotone.measurable M N).2 hd
    have hc := contrast_identified (a := true) hπ hmono rfl trivial hrank hf hn hp
      (j := false) (l := true) trivial trivial Q h _ (pair_shared_class hM)
      _ (pair_shared_class hN) he
    exact (pair_contrast (FA := FA) (FB := FB) ginv h Q M).symm.trans
      (hc.trans (pair_contrast (FA := FA) (FB := FB) ginv h Q N))

/-- In the two study design, the general plug in formula uses the identified cell
intercept of the individual data arm and the calibrated comparator intercept. -/
theorem armBased_pair_calibrated [IsProbabilityMeasure FB] (hmono : StrictMono ginv)
    {M : MultilevelModel Bool Bool p}
    (hM : M ∈ MultilevelModel.unanchoredClass ginv FB true false) (Q : Measure (Fin p → ℝ))
    (h : ℝ → ℝ) :
    let β := M.cellSlope true
    let c := calibratedShift FB ginv β (M.armMean ginv (M.μ false) FB false)
    M.cellIntercept false false = c ∧
      linkMarginal h Q (M.surface ginv (M.μ true) true) (M.surface ginv (M.μ false) false) =
        h (shiftMean Q ginv (fun x => x ⬝ᵥ β) c) -
          h (shiftMean Q ginv (fun x => x ⬝ᵥ β) (M.cellIntercept true true)) := by
  classical
  intro β c
  let D := armBasedPairDesign FB FB
  let N := ofMultilevel id M
  have hs := (M.sharedEffectModifiers_pair_iff_cellSlope true false).1 hM.1
  have hmean : N.mean D ginv false (D.calibrationLaw false) =
      M.armMean ginv (M.μ false) FB false := by
    rw [MultilevelModel.armMean_eq_cell]
    rfl
  have hP : ∀ j, D.report j ≠ .individual → IsProbabilityMeasure (D.calibrationLaw j) := by
    intro j hj
    cases j
    · change IsProbabilityMeasure FB
      infer_instance
    · exact (hj rfl).elim
  have hne : (ArmBasedReport.aggregate : ArmBasedReport p) ≠ .individual := by
    intro e
    cases e
  have hc := intercept_eq_calibrated (D := D) (M := N) (j := false) hmono
    (hP false hne) hM.2
  change M.cellIntercept false false =
    calibratedShift FB ginv (M.cellSlope false) (N.mean D ginv false (D.calibrationLaw false)) at hc
  rw [hmean, ← hs] at hc
  refine ⟨hc, ?_⟩
  have e := contrast_eq_calibrated (D := D) (M := N) (a := true) (j := false) (l := true)
    hmono (pair_shared_class hM) trivial trivial trivial hP Q h
  dsimp only at e
  simp only [show D.report false = .aggregate from rfl,
    show D.report true = .individual from rfl, ite_eq_right hne, ite_true] at e
  rwa [pair_contrast (FA := FB) (FB := FB) ginv h Q M, hmean] at e

/-- Every comparator slope remains feasible in the two study multilevel data without slope
sharing. The compatible multilevel model represents the recalibrated cell parameters. -/
theorem armBased_pair_unrestricted_slope [IsProbabilityMeasure FB] (hmono : StrictMono ginv)
    (hcont : Continuous ginv)
    (hint : ∀ (b : Fin p → ℝ) c, Integrable (fun x => ginv (c + x ⬝ᵥ b)) FB)
    (M : MultilevelModel Bool Bool p) (β : Fin p → ℝ) :
    ∃ N : MultilevelModel Bool Bool p, N.cellSlope false = β ∧
      MultilevelModel.unanchoredData π hmono.monotone.measurable FA FB true false true false N =
      MultilevelModel.unanchoredData π hmono.monotone.measurable FA FB true false true false M := by
  let D := armBasedPairDesign FA FB
  let M₀ := ofMultilevel id M
  let N₀ := M₀.recalibrate D ginv false β
  have htr : ∀ j, D.treatment j = false → j = false := fun _ hj => hj
  have hdata : N₀.data D π hmono.monotone.measurable = M₀.data D π hmono.monotone.measurable :=
    recalibrate_data_eq hmono hcont
      (fun j hj => by rw [htr j hj]; rfl)
      (fun j hj => by rw [htr j hj]; exact inferInstanceAs (IsProbabilityMeasure FB))
      (fun j hj b c => by rw [htr j hj]; exact hint b c) β
  refine ⟨N₀.toMultilevel, ?_, (armBased_pair_data_eq_iff hmono.monotone.measurable _ _).1 ?_⟩
  · simp only [MultilevelModel.cellSlope, toMultilevel, zero_add, N₀, recalibrate_slope]
  · rw [ofMultilevel_toMultilevel]
    exact hdata

/-- The comparator population contrast in the two study design is identified without slope
sharing, by applying the arm based aggregate population theorem. -/
theorem armBased_pair_source_identification [IsMarkovKernel π] [IsFiniteMeasure FA]
    (hπ : ∀ θ, ∫ y, y ∂π θ = θ) (hmono : StrictMono ginv) (hFA : AffineRank FA) (h : ℝ → ℝ) :
    PointIdentified Set.univ
      (MultilevelModel.unanchoredData π hmono.monotone.measurable FA FB true false true false)
      (fun M : MultilevelModel Bool Bool p => linkMarginal h FB
        (M.surface ginv (M.μ true) true) (M.surface ginv (M.μ false) false)) := by
  intro M _ N _ hd
  have he := (armBased_pair_data_eq_iff hmono.monotone.measurable M N).2 hd
  have hc := aggregate_population_contrast_identified (D := armBasedPairDesign FA FB)
    (j := false) (l := true) hπ hmono rfl rfl (inferInstanceAs (IsFiniteMeasure FA)) hFA h
    _ trivial _ trivial he
  exact (pair_contrast (FA := FA) (FB := FB) ginv h FB M).symm.trans
    (hc.trans (pair_contrast (FA := FA) (FB := FB) ginv h FB N))

end CausalInference.NetworkMetaRegression
