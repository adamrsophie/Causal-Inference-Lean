/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.MetaAnalysis.HierarchicalPredictive

/-!
# Posterior separation across independent components

## Main results

* `baseline_bridge_reference_posterior`: a product prior and product likelihood give a
  reference component posterior that uses only its own prior and likelihood.
* `baseline_bridge_gaussian_reference_posterior`: the result for independent Gaussian cells.
* `baseline_bridge_gaussian_evidence`: positivity and finiteness of the evidence.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory MetaAnalysis
open scoped ENNReal NNReal

/-- When priors and likelihoods factor across the two components, the connected marginal
posterior is unaffected by the prior or likelihood on the other component. -/
theorem baseline_bridge_reference_posterior {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure A) (Q : Measure B) [SFinite P] [SFinite Q]
    {L : A → ℝ≥0∞} {K : B → ℝ≥0∞} (hL : Measurable L) (hK : Measurable K)
    (hL0 : ∫⁻ a, L a ∂P ≠ 0) (hLt : ∫⁻ a, L a ∂P ≠ ∞)
    (hK0 : ∫⁻ b, K b ∂Q ≠ 0) (hKt : ∫⁻ b, K b ∂Q ≠ ∞) :
    (normalizedPosterior (P.prod Q) (fun z => L z.1 * K z.2)).map Prod.fst =
      normalizedPosterior P L := by
  have hZ : (∫⁻ z, L z.1 * K z.2 ∂P.prod Q) = (∫⁻ a, L a ∂P) * (∫⁻ b, K b ∂Q) := by
    have hm : Measurable (fun z : A × B => L z.1 * K z.2) :=
      (hL.comp measurable_fst).mul (hK.comp measurable_snd)
    rw [lintegral_prod _ hm.aemeasurable]
    simp_rw [lintegral_const_mul _ hK]
    rw [lintegral_mul_const _ hL]
  have hprod : normalizedPosterior (P.prod Q) (fun z => L z.1 * K z.2) =
      (normalizedPosterior P L).prod (normalizedPosterior Q K) := by
    rw [normalizedPosterior, normalizedPosterior, normalizedPosterior, hZ,
      Measure.prod_smul_left, Measure.prod_smul_right, prod_withDensity hL hK,
      smul_smul, ENNReal.mul_inv (Or.inl hL0) (Or.inl hLt)]
  have : IsProbabilityMeasure (normalizedPosterior P L) :=
    isProbabilityMeasure_normalizedPosterior hL0 hLt
  have : IsProbabilityMeasure (normalizedPosterior Q K) :=
    isProbabilityMeasure_normalizedPosterior hK0 hKt
  rw [hprod, Measure.map_fst_prod, measure_univ, one_smul]

/-- Finite independent Gaussian cells with nonzero observation variances have a measurable
likelihood with positive finite evidence under every probability prior. -/
theorem baseline_bridge_gaussian_evidence {A I : Type*} [MeasurableSpace A] [Fintype I]
    (P : Measure A) [IsProbabilityMeasure P] {f : A → I → ℝ} (hf : ∀ i, Measurable (f · i))
    {v : I → ℝ≥0} (hv : ∀ i, v i ≠ 0) (y : I → ℝ) :
    let L := fun a => ∏ i, gaussianPDF (f a i) (v i) (y i)
    Measurable L ∧ (∫⁻ a, L a ∂P) ≠ 0 ∧ (∫⁻ a, L a ∂P) ≠ ∞ := by
  let L := fun a => ∏ i, gaussianPDF (f a i) (v i) (y i)
  have hL : Measurable L := Finset.measurable_prod _ fun i _ => by
    have hm : Measurable (fun a => (f a i, v i, y i)) := (hf i).prodMk measurable_const
    exact measurable_uncurry_gaussianPDF.comp hm
  have hLp (a : A) : L a ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => (gaussianPDF_pos (f a i) (hv i) (y i)).ne'
  have hS : Function.support L = Set.univ := by
    ext a
    simp [Function.mem_support, hLp]
  let M := fun i => ENNReal.ofReal (√(2 * Real.pi * (v i : ℝ)))⁻¹
  have hM (a : A) : L a ≤ ∏ i, M i := by
    apply Finset.prod_le_prod
    intro i _
    apply ENNReal.ofReal_le_ofReal
    have hE : Real.exp (-(y i - f a i) ^ 2 / (2 * (v i : ℝ))) ≤ 1 := by
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    simpa only [M, gaussianPDF, gaussianPDFReal, mul_one] using
      mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ (√(2 * Real.pi * (v i : ℝ)))⁻¹)
  refine ⟨hL, ?_, ?_⟩
  · apply ne_of_gt
    rw [lintegral_pos_iff_support hL, hS, measure_univ]
    exact zero_lt_one
  · have hb : (∫⁻ a, L a ∂P) ≤ ∏ i, M i := by
      simpa using (lintegral_mono hM : (∫⁻ a, L a ∂P) ≤ ∫⁻ _a, ∏ i, M i ∂P)
    exact ne_of_lt (hb.trans_lt (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top))

/-- For products of independent normal cell estimates given their component parameters,
every observation variance is positive and the two evidences are positive and finite.
The disconnected component does not enter the connected component update. -/
theorem baseline_bridge_gaussian_reference_posterior {A B I J : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [Fintype I] [Fintype J]
    (P : Measure A) (Q : Measure B) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : A → I → ℝ} {g : B → J → ℝ} (hf : ∀ i, Measurable (f · i))
    (hg : ∀ j, Measurable (g · j)) {v : I → ℝ≥0} {w : J → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) (hw : ∀ j, w j ≠ 0) (y : I → ℝ) (z : J → ℝ) :
    let L := fun a => ∏ i, gaussianPDF (f a i) (v i) (y i)
    let K := fun b => ∏ j, gaussianPDF (g b j) (w j) (z j)
    (normalizedPosterior (P.prod Q) (fun q => L q.1 * K q.2)).map Prod.fst =
      normalizedPosterior P L := by
  obtain ⟨hL, hL0, hLt⟩ := baseline_bridge_gaussian_evidence P hf hv y
  obtain ⟨hK, hK0, hKt⟩ := baseline_bridge_gaussian_evidence Q hg hw z
  exact baseline_bridge_reference_posterior P Q hL hK hL0 hLt hK0 hKt

end CausalInference.NetworkMetaRegression
