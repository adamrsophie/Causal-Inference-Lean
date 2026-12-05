/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.UnanchoredModel

/-!
# Arm based unanchored multilevel model

Each study has one treatment. The no pooling model gives each study its own intercept and
each treatment its own slope. An observation is an individual data law, a study mean, or a
nonempty vector of subgroup means. Standardization uses the study's own intercept and a
common target covariate law for both treatments.

## Main definitions

* `ArmBasedDesign`, `ArmBasedReport`, `ArmBasedModel`, `ArmBasedModel.data`.
* `ArmBasedModel.contrast`, `ArmBasedModel.pooledContrast`.
* `ArmBasedModel.toMultilevel`, `ArmBasedModel.ofMultilevel`.

## Main results

* `ArmBasedModel.surface_toMultilevel`, `ArmBasedModel.surface_ofMultilevel`,
  `ArmBasedModel.contrast_ofMultilevel`.

## References

* C. O. Chandler and K. J. Ishak (2026), *Anchors away: navigating single-arm indirect
  comparisons with multilevel unanchored meta-regression*, arXiv:2606.20341.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory EffectMeasure NetworkMetaAnalysis

/-- The observation scheme of one study. A subgroup report supplies at least one law. -/
inductive ArmBasedReport (p : ℕ)
  | individual
  | aggregate
  | subgroups (n : ℕ) (law : Fin (n + 1) → Measure (Fin p → ℝ))

/-- The observation space of one study with the specified observation scheme. -/
def ArmBasedReport.Observation {p : ℕ} : ArmBasedReport p → Type
  | .individual => Measure ((Fin p → ℝ) × ℝ)
  | .aggregate => ℝ
  | .subgroups n _ => Fin (n + 1) → ℝ

/-- The design pairs each study with one treatment, a covariate law and an observation scheme. -/
structure ArmBasedDesign (J K : Type*) (p : ℕ) where
  /-- The treatment administered in the study. -/
  treatment : J → K
  /-- The study covariate law. -/
  law : J → Measure (Fin p → ℝ)
  /-- The study's observation scheme. -/
  report : J → ArmBasedReport p

/-- No pooling coefficients: the intercept is study specific and the slope treatment specific. -/
@[ext]
structure ArmBasedModel (J K : Type*) (p : ℕ) where
  /-- The study intercept. -/
  intercept : J → ℝ
  /-- The treatment slope. -/
  slope : K → Fin p → ℝ

namespace ArmBasedModel

variable {J K : Type*} {p : ℕ}

/-- The conditional mean of the observed arm in study `j`. -/
def surface (D : ArmBasedDesign J K p) (ginv : ℝ → ℝ) (M : ArmBasedModel J K p)
    (j : J) (x : Fin p → ℝ) : ℝ :=
  ginv (M.intercept j + x ⬝ᵥ M.slope (D.treatment j))

/-- The standardized mean of the observed arm in study `j` under covariate law `Q`. -/
noncomputable def mean (D : ArmBasedDesign J K p) (ginv : ℝ → ℝ) (M : ArmBasedModel J K p)
    (j : J) (Q : Measure (Fin p → ℝ)) : ℝ :=
  shiftMean Q ginv (fun x => x ⬝ᵥ M.slope (D.treatment j)) (M.intercept j)

/-- The marginal comparison of the treatment of `j` against the treatment of `l`. -/
noncomputable def contrast (D : ArmBasedDesign J K p) (ginv h : ℝ → ℝ)
    (M : ArmBasedModel J K p) (j l : J) (Q : Measure (Fin p → ℝ)) : ℝ :=
  linkMarginal h Q (M.surface D ginv l) (M.surface D ginv j)

/-- The model as a multilevel network meta-regression with all intercepts carried by the studies
and all slopes carried by the treatment by covariate terms. -/
def toMultilevel (M : ArmBasedModel J K p) : MultilevelModel J K p :=
  ⟨M.intercept, 0, 0, M.slope⟩

/-- The observed cell intercepts and treatment slopes of a multilevel network meta-regression. -/
def ofMultilevel (k : J → K) (M : MultilevelModel J K p) : ArmBasedModel J K p :=
  ⟨fun j => M.cellIntercept j (k j), M.cellSlope⟩

/-- The multilevel model has the intended cell parameters on every observed arm. -/
@[simp] theorem ofMultilevel_toMultilevel (k : J → K) (M : ArmBasedModel J K p) :
    ofMultilevel k M.toMultilevel = M := by
  ext <;> simp [ofMultilevel, toMultilevel, MultilevelModel.cellIntercept,
    MultilevelModel.cellSlope]

/-- The observed surface is the multilevel surface at the observed cell. -/
theorem surface_ofMultilevel (D : ArmBasedDesign J K p) (ginv : ℝ → ℝ)
    (M : MultilevelModel J K p) (j : J) :
    (ofMultilevel D.treatment M).surface D ginv j =
      M.surface ginv (M.μ j) (D.treatment j) := by
  rw [MultilevelModel.surface_eq_cell]
  rfl

/-- The normalized multilevel parameterization gives the same observed surface. -/
theorem surface_toMultilevel (D : ArmBasedDesign J K p) (ginv : ℝ → ℝ)
    (M : ArmBasedModel J K p) (j : J) :
    M.toMultilevel.surface ginv (M.toMultilevel.μ j) (D.treatment j) = M.surface D ginv j := by
  rw [← surface_ofMultilevel, ofMultilevel_toMultilevel]

/-- The marginal estimand agrees with the contrast of the two observed multilevel surfaces. -/
theorem contrast_ofMultilevel (D : ArmBasedDesign J K p) (ginv h : ℝ → ℝ)
    (M : MultilevelModel J K p) (j l : J) (Q : Measure (Fin p → ℝ)) :
    (ofMultilevel D.treatment M).contrast D ginv h j l Q =
      linkMarginal h Q (M.surface ginv (M.μ l) (D.treatment l))
        (M.surface ginv (M.μ j) (D.treatment j)) := by
  simp only [contrast, surface_ofMultilevel]

/-- The mean indexed outcome kernel composed with the study's conditional mean. -/
noncomputable def individualLaw (D : ArmBasedDesign J K p) (π : Kernel ℝ ℝ) {ginv : ℝ → ℝ}
    (hg : Measurable ginv) (M : ArmBasedModel J K p) (j : J) :
    Measure ((Fin p → ℝ) × ℝ) :=
  D.law j ⊗ₘ π.comap (M.surface D ginv j)
    (M.surface_toMultilevel D ginv j ▸ M.toMultilevel.measurable_surface hg _ _)

/-- The observation associated with one study and its report type. -/
noncomputable def observation (D : ArmBasedDesign J K p) (π : Kernel ℝ ℝ) {ginv : ℝ → ℝ}
    (hg : Measurable ginv) (M : ArmBasedModel J K p) (j : J) :
    (r : ArmBasedReport p) → r.Observation
  | .individual => M.individualLaw D π hg j
  | .aggregate => M.mean D ginv j (D.law j)
  | .subgroups _ F => fun z => M.mean D ginv j (F z)

/-- The observed data, indexed by study. -/
noncomputable def data (D : ArmBasedDesign J K p) (π : Kernel ℝ ℝ) {ginv : ℝ → ℝ}
    (hg : Measurable ginv) (M : ArmBasedModel J K p) : (j : J) → (D.report j).Observation :=
  fun j => M.observation D π hg j (D.report j)

/-- All ordered pairs of studies of `k` and `l`, respectively. -/
noncomputable def studyPairs [Fintype J] (D : ArmBasedDesign J K p) (k l : K) :
    Finset (J × J) :=
  open Classical in
  Finset.univ.filter fun q => D.treatment q.1 = k ∧ D.treatment q.2 = l

/-- A weighted average of pairwise standardized contrasts, with weights summing to one. -/
noncomputable def pooledContrast [Fintype J] (D : ArmBasedDesign J K p) (ginv h : ℝ → ℝ)
    (M : ArmBasedModel J K p) (k l : K) (Q : Measure (Fin p → ℝ))
    (w : J × J → ℝ) (_hw : ∑ q ∈ studyPairs D k l, w q = 1) : ℝ :=
  ∑ q ∈ studyPairs D k l, w q * M.contrast D ginv h q.1 q.2 Q

end ArmBasedModel

end CausalInference.NetworkMetaRegression
