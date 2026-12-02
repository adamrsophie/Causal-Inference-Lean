/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.ReductionLikelihood
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Non-identification on a disconnected network with fixed study baselines

A network of studies `j` with arm sets `arms j`, baselines `base j`, free study intercepts
`μ_j` (fixed baselines) and basic parameters `d` of a reference treatment `r`; the arm `(j, k)`
has linear predictor `μ_j + d̃_k - d̃_{base j}` (`armDesign`). When two treatments `a` and `b`
lie in different components of the comparison graph of the studies, every quantity computed
from the arm level predictors is blind to the cross contrast `d̃_b - d̃_a`.

* **Arm level likelihood and Gaussian law** (`exists_armLaw_eq_of_not_reachable`): there is a
  second parameter `(μ, d')` whose arm level likelihood is equal to that of `(μ, d)` for every
  individual density `f`, aggregate density `L`, inverse link `g⁻¹` and every data set, whose
  Gaussian law of the arm estimates `∏ N((X β)_x, v_x)` is equal for every variance vector, and
  whose cross contrast differs.
* **No unbiased estimator** (`not_exists_unbiased_of_not_reachable_arm`): for any family of laws
  indexed by the vector of arm predictors, no statistic has expectation `d̃_b - d̃_a` at every
  parameter.
* **Maximum likelihood** (`armLikelihood_maximizer_not_unique`): every maximizer of the arm level
  likelihood has a second maximizer with the same intercepts and a different cross contrast.

This is the setting of the contrast based model with fixed (unrelated) study baselines in
Béliveau et al. (2017) and of the network meta-analysis with treatment effect scale in Goring
et al. (2016); it links to `armDesign_exists_ne_relativeEffect` and
`armAdditive_not_ident_of_not_reachable`.

## Main results

* `exists_armLaw_eq_of_not_reachable`, `not_exists_unbiased_of_not_reachable_arm`,
  `armLikelihood_maximizer_not_unique`.

## References

* A. Béliveau, S. Goring, R. W. Platt and P. Gustafson, *Network meta-analysis of disconnected
  networks: How dangerous are random baseline treatment effects?*, Research Synthesis Methods
  8 (2017).
* S. Goring, P. Gustafson, Y. Liu, S. Saab, S. K. Cline and R. W. Platt, *Disconnected by
  design: analytic approach in treatment networks having no common comparator*, Research
  Synthesis Methods 7 (2016).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

/-- **Fixed baselines on a disconnected network: the arm level law does not identify the cross
contrast** (Béliveau et al. 2017; Goring et al. 2016). If `a` and `b` are not connected in the
comparison graph of the studies, then for every intercepts `μ` and basic parameters `d` there are
basic parameters `d'` such that

* the arm level likelihood of `(μ, d')` equals that of `(μ, d)` for every individual density
  `f`, aggregate density `L`, inverse link `g⁻¹` and all individual and aggregate records;
* the Gaussian law `∏ₓ N((X β)_x, v_x)` of the arm estimates is the same for every vector of
  variances `v`;
* the cross contrast differs: `d̃'_b - d̃'_a ≠ d̃_b - d̃_a`. -/
theorem exists_armLaw_eq_of_not_reachable {arms : J → Finset K} {base : J → K} (r : K)
    {a b : K} (hab : ¬(armContrastGraph arms base).Reachable a b) (μ : J → ℝ)
    (d : {k // k ≠ r} → ℝ) :
    ∃ d' : {k // k ≠ r} → ℝ,
      (∀ (f L : ℝ → ℝ → ℝ) (ginv : ℝ → ℝ) (ipd agd : List (ArmIndex arms × ℝ)),
        NetworkMetaRegression.armLikelihood f L ginv base r (Sum.elim μ d') ipd agd =
          NetworkMetaRegression.armLikelihood f L ginv base r (Sum.elim μ d) ipd agd) ∧
      (∀ v : ArmIndex arms → ℝ≥0,
        Measure.pi (fun x => gaussianReal ((armDesign arms base r *ᵥ Sum.elim μ d') x) (v x)) =
          Measure.pi (fun x => gaussianReal ((armDesign arms base r *ᵥ Sum.elim μ d) x) (v x))) ∧
      padReference r d' b - padReference r d' a ≠ padReference r d b - padReference r d a := by
  obtain ⟨d', hd', hne⟩ := armDesign_exists_ne_relativeEffect r hab μ d
  refine ⟨d', fun f L ginv ipd agd => ?_, fun v => by rw [hd'], hne⟩
  simp only [NetworkMetaRegression.armLikelihood, hd']

/-- **No unbiased estimator of a cross contrast with fixed baselines.** Let `P` be any family of
laws indexed by the vector of arm predictors `X β`. If `a` and `b` are not connected in the
comparison graph of the studies, no statistic `T` satisfies `∫ T dP(X β) = d̃_b - d̃_a` for every
parameter `β = (μ, d)`. -/
theorem not_exists_unbiased_of_not_reachable_arm {arms : J → Finset K} {base : J → K} (r : K)
    {a b : K} (hab : ¬(armContrastGraph arms base).Reachable a b) {Ω : Type*}
    [MeasurableSpace Ω] (P : (ArmIndex arms → ℝ) → Measure Ω) :
    ¬∃ T : Ω → ℝ, ∀ β : J ⊕ {k // k ≠ r} → ℝ,
      ∫ ω, T ω ∂P (armDesign arms base r *ᵥ β) =
        padReference r (β ∘ Sum.inr) b - padReference r (β ∘ Sum.inr) a := by
  rintro ⟨T, hT⟩
  obtain ⟨d', hd', hne⟩ := armDesign_exists_ne_relativeEffect r hab (fun _ => (0 : ℝ))
    (fun _ => (0 : ℝ))
  have h1 := hT (Sum.elim (fun _ => 0) d')
  have h2 := hT (Sum.elim (fun _ => 0) (fun _ => 0))
  rw [hd', h2, Sum.elim_comp_inr, Sum.elim_comp_inr] at h1
  exact hne h1.symm

/-- **The maximum likelihood estimate of a cross contrast is not unique with fixed baselines.**
If `(μ, d)` maximizes the arm level likelihood for given densities and data, and `a` and `b` are
not connected in the comparison graph of the studies, then there is a second maximizer `(μ, d')`
with a different cross contrast. -/
theorem armLikelihood_maximizer_not_unique {arms : J → Finset K} {base : J → K} (r : K)
    {a b : K} (hab : ¬(armContrastGraph arms base).Reachable a b) (f L : ℝ → ℝ → ℝ)
    (ginv : ℝ → ℝ) (ipd agd : List (ArmIndex arms × ℝ)) (μ : J → ℝ) (d : {k // k ≠ r} → ℝ)
    (hmax : ∀ β, NetworkMetaRegression.armLikelihood f L ginv base r β ipd agd ≤
      NetworkMetaRegression.armLikelihood f L ginv base r (Sum.elim μ d) ipd agd) :
    ∃ d' : {k // k ≠ r} → ℝ,
      (∀ β, NetworkMetaRegression.armLikelihood f L ginv base r β ipd agd ≤
        NetworkMetaRegression.armLikelihood f L ginv base r (Sum.elim μ d') ipd agd) ∧
      padReference r d' b - padReference r d' a ≠ padReference r d b - padReference r d a := by
  obtain ⟨d', hL, -, hne⟩ := exists_armLaw_eq_of_not_reachable r hab μ d
  exact ⟨d', fun β => (hmax β).trans (hL f L ginv ipd agd).ge, hne⟩

end NetworkMetaAnalysis

end CausalInference
