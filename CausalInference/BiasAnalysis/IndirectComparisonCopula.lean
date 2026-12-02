/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.DistributionsExamples
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniqueness of the copula for continuous margins

Let `H` be a function of two real variables that factors as `H(x, y) = C(F(x), G(y))` through two
continuous distribution functions `F` and `G`. The factor `C` is then determined on the open
unit square: a continuous distribution function takes every value in `(0, 1)`, by the
intermediate value theorem. If the candidate factors are continuous on the closed unit square,
they agree there as well, the closed square being the closure of the open one. This is the
uniqueness part of the theorem of Sklar (1959) for continuous margins, stated for arbitrary
functions `C₁`, `C₂` (no copula property is used).

Applied to the pair `Xᵢ = Qᵢ(Φ(Zᵢ))` obtained from a standard bivariate normal `(Z₁, Z₂)` with
correlation `ρ` and target laws with continuous distribution functions, it shows that the
Gaussian copula `gaussianCopula ρ` is the only factor of the joint distribution function on
`(0, 1)²`.

## Main results

* `Ioo_subset_range_of_tendsto`: a continuous function with limits `0` at `-∞` and `1` at `+∞`
  takes every value in `(0, 1)`.
* `eqOn_Ioo_of_comp_eq`: two factors of the same `H` through continuous distribution functions
  agree on `(0, 1)²`; `eqOn_Icc_of_comp_eq`: they agree on `[0, 1]²` when both are continuous
  there.
* `eqOn_Ioo_of_comp_eq_cdf`: the same for the distribution functions of two probability measures
  on `ℝ` with continuous distribution functions.
* `eqOn_gaussianCopula_of_factor`: any factor of the joint distribution function of the
  transformed Gaussian pair agrees with `gaussianCopula ρ` on `(0, 1)²`.

## References

* A. Sklar, *Fonctions de répartition à n dimensions et leurs marges*, Publications de l'Institut
  de Statistique de l'Université de Paris 8 (1959).
-/

@[expose] public section

namespace CausalInference

namespace BiasAnalysis

namespace IndirectComparisonBias

open MeasureTheory ProbabilityTheory Set Filter Topology Distributions

/-- **A continuous distribution function takes every value in `(0, 1)`.** A continuous
`F : ℝ → ℝ` with `F → 0` at `-∞` and `F → 1` at `+∞` attains every `u ∈ (0, 1)`. -/
theorem Ioo_subset_range_of_tendsto {F : ℝ → ℝ} (hF : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) : Ioo 0 1 ⊆ range F := by
  intro u hu
  obtain ⟨a, ha⟩ := ((tendsto_order.1 hbot).2 u hu.1).exists
  obtain ⟨b, hb⟩ := ((tendsto_order.1 htop).1 u hu.2).exists
  exact intermediate_value_univ a b hF ⟨ha.le, hb.le⟩

/-- **Uniqueness of the factor on the open unit square.** Let `F`, `G` be continuous with limits
`0` at `-∞` and `1` at `+∞`. If `H(x, y) = C₁(F(x), G(y))` and `H(x, y) = C₂(F(x), G(y))` for all
`x, y`, then `C₁ = C₂` on `(0, 1)²`. -/
theorem eqOn_Ioo_of_comp_eq {F G : ℝ → ℝ} {H C₁ C₂ : ℝ → ℝ → ℝ} (hF : Continuous F)
    (hFbot : Tendsto F atBot (𝓝 0)) (hFtop : Tendsto F atTop (𝓝 1)) (hG : Continuous G)
    (hGbot : Tendsto G atBot (𝓝 0)) (hGtop : Tendsto G atTop (𝓝 1))
    (h₁ : ∀ x y, H x y = C₁ (F x) (G y)) (h₂ : ∀ x y, H x y = C₂ (F x) (G y)) :
    EqOn (Function.uncurry C₁) (Function.uncurry C₂) (Ioo 0 1 ×ˢ Ioo 0 1) := by
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  obtain ⟨x, rfl⟩ := Ioo_subset_range_of_tendsto hF hFbot hFtop hu
  obtain ⟨y, rfl⟩ := Ioo_subset_range_of_tendsto hG hGbot hGtop hv
  simp only [Function.uncurry_apply_pair]
  rw [← h₁, ← h₂]

/-- **Uniqueness of the factor on the closed unit square.** Under the hypotheses of
`eqOn_Ioo_of_comp_eq`, if moreover `C₁` and `C₂` are continuous on `[0, 1]²`, they agree on
`[0, 1]²`. -/
theorem eqOn_Icc_of_comp_eq {F G : ℝ → ℝ} {H C₁ C₂ : ℝ → ℝ → ℝ} (hF : Continuous F)
    (hFbot : Tendsto F atBot (𝓝 0)) (hFtop : Tendsto F atTop (𝓝 1)) (hG : Continuous G)
    (hGbot : Tendsto G atBot (𝓝 0)) (hGtop : Tendsto G atTop (𝓝 1))
    (h₁ : ∀ x y, H x y = C₁ (F x) (G y)) (h₂ : ∀ x y, H x y = C₂ (F x) (G y))
    (hC₁ : ContinuousOn (Function.uncurry C₁) (Icc 0 1 ×ˢ Icc 0 1))
    (hC₂ : ContinuousOn (Function.uncurry C₂) (Icc 0 1 ×ˢ Icc 0 1)) :
    EqOn (Function.uncurry C₁) (Function.uncurry C₂) (Icc 0 1 ×ˢ Icc 0 1) := by
  refine EqOn.of_subset_closure (eqOn_Ioo_of_comp_eq hF hFbot hFtop hG hGbot hGtop h₁ h₂)
    hC₁ hC₂ (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) ?_
  rw [closure_prod_eq, closure_Ioo zero_ne_one]

/-- **Uniqueness of the factor for the distribution functions of two laws.** For probability
measures `μ`, `ν` on `ℝ` with continuous distribution functions `F`, `G`, two functions `C₁`,
`C₂` with `H(x, y) = Cᵢ(F(x), G(y))` for all `x, y` agree on `(0, 1)²`. -/
theorem eqOn_Ioo_of_comp_eq_cdf {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {H C₁ C₂ : ℝ → ℝ → ℝ} (hF : Continuous (cdf μ))
    (hG : Continuous (cdf ν)) (h₁ : ∀ x y, H x y = C₁ (cdf μ x) (cdf ν y))
    (h₂ : ∀ x y, H x y = C₂ (cdf μ x) (cdf ν y)) :
    EqOn (Function.uncurry C₁) (Function.uncurry C₂) (Ioo 0 1 ×ˢ Ioo 0 1) :=
  eqOn_Ioo_of_comp_eq hF (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ) hG (tendsto_cdf_atBot ν)
    (tendsto_cdf_atTop ν) h₁ h₂

/-- **The Gaussian copula is the only factor of the transformed Gaussian pair.** Let `Z` have the
standard bivariate normal law with correlation `ρ`, `ρ² ≤ 1`, and `Xᵢ = Qᵢ(Φ(Zᵢ))` for
probability measures `μ₁`, `μ₂` with continuous distribution functions `F₁`, `F₂`. If a function
`C` satisfies `P(X₁ ≤ x, X₂ ≤ y) = C(F₁(x), F₂(y))` for all `x, y`, then `C` agrees with the
Gaussian copula `gaussianCopula ρ` on `(0, 1)²`. -/
theorem eqOn_gaussianCopula_of_factor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ρ : ℝ}
    (hρ : ρ ^ 2 ≤ 1) {Z : Ω → EuclideanSpace ℝ (Fin 2)} (hZ : HasLaw Z (bivariateNormal ρ) P)
    {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hF₁ : Continuous (cdf μ₁)) (hF₂ : Continuous (cdf μ₂)) {C : ℝ → ℝ → ℝ}
    (hC : ∀ x y, P.real {ω | quantile μ₁ (cdf (gaussianReal 0 1) (Z ω 0)) ≤ x ∧
        quantile μ₂ (cdf (gaussianReal 0 1) (Z ω 1)) ≤ y} = C (cdf μ₁ x) (cdf μ₂ y)) :
    EqOn (Function.uncurry C) (Function.uncurry (gaussianCopula ρ)) (Ioo 0 1 ×ˢ Ioo 0 1) :=
  eqOn_Ioo_of_comp_eq_cdf hF₁ hF₂ hC (measureReal_norta_eq_gaussianCopula hρ hZ μ₁ μ₂)

end IndirectComparisonBias

end BiasAnalysis

end CausalInference
