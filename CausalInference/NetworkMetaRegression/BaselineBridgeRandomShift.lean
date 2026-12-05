/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.BaselineBridgeRandom
public import CausalInference.NetworkMetaRegression.BaselineBridgeRandomComponents
public import CausalInference.NetworkMetaRegression.Model
public import CausalInference.MetaAnalysis.ConfidenceProfile

/-!
# A common change of baseline treatment

## Main definitions

* `baselineBridgeShift`: a common translation of the baseline and treatment effect coordinates.

## Main results

* `baseline_bridge_predictive_shift`: the predictive distribution translates without changing
  its variance when the estimate and hyperprior locations translate by the same amount.
* `baseline_bridge_shift_predictors`: the linear predictors are unchanged.
* `baseline_bridge_contrast_posterior_shift`: shifting the entire prior by the same
  reparametrization preserves the posterior law of a treatment contrast.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory MetaAnalysis
open scoped ENNReal NNReal ProbabilityTheory

/-- Translating all reference estimates and the proper hyperprior location by the same fixed
amount adds that amount to the predictive mean without changing its variance. -/
theorem baseline_bridge_predictive_shift {ι : Type*} [Fintype ι] [Nonempty ι]
    {V t : ℝ} (hV : 0 < V) (ht : 0 ≤ t) {s : ι → ℝ} (hs : ∀ i, 0 < s i)
    (y : ι → ℝ) (b : ℝ) :
    let u := fun i => s i + t
    posteriorPredictive
      (normalizedPosterior (gaussianReal b V.toNNReal)
        (fun m => ENNReal.ofReal (commonEffectLikelihood u m (fun i => y i + b))))
      (baselineBridgeGaussianKernel t.toNNReal) =
      gaussianReal (posteriorMean 0 V u y + b) (t + posteriorVariance V u).toNNReal := by
  dsimp only
  let u := fun i => s i + t
  let L := fun m => ENNReal.ofReal (commonEffectLikelihood u m y)
  let L' := fun m => ENNReal.ofReal (commonEffectLikelihood u m (fun i => y i + b))
  let K := baselineBridgeGaussianKernel t.toNNReal
  have hT : Measurable (fun z : ℝ => z + b) := by fun_prop
  have hm : Measurable L' := (measurable_commonEffectLikelihood u).of_uncurry_right
  have hsub (x z : ℝ) : x + b - (z + b) = x - z := by ring
  have hLik : L' ∘ (· + b) = L := by
    funext z
    simp only [Function.comp_apply, L, L', commonEffectLikelihood, gaussianPDFReal, hsub]
  have hP := map_normalizedPosterior_comp (μ := gaussianReal 0 V.toNNReal) hT hm
  rw [hLik, gaussianReal_map_add_const, zero_add] at hP
  change posteriorPredictive (normalizedPosterior (gaussianReal b V.toNNReal) L') K = _
  have hp : posteriorPredictive (normalizedPosterior (gaussianReal b V.toNNReal) L') K =
      (posteriorPredictive (normalizedPosterior (gaussianReal 0 V.toNNReal) L) K).map (· + b) := by
    rw [← hP, posteriorPredictive, posteriorPredictive,
      Measure.bind_map hT.aemeasurable K.aemeasurable,
      Measure.map_bind K.aemeasurable hT.aemeasurable]
    congr 1
    funext m
    exact (gaussianReal_map_add_const b).symm
  rw [hp, baseline_bridge_predictive hV ht hs y, gaussianReal_map_add_const]

/-- Add a common fixed offset to the baselines and subtract it from the treatment coordinates. -/
def baselineBridgeShift {J K : Type*} (b : ℝ) (z : (J → ℝ) × (K → ℝ)) :
    (J → ℝ) × (K → ℝ) :=
  (fun j => z.1 j + b, fun k => z.2 k - b)

/-- This translation of intercepts leaves the predictors unchanged with slopes held fixed. -/
theorem baseline_bridge_shift_predictors {J K : Type*} {p : ℕ} (M : MultilevelModel J K p)
    (b : ℝ) (j : J) (k : K) (x : Fin p → ℝ) :
    let z := baselineBridgeShift b (M.μ, M.γ)
    let M' : MultilevelModel J K p := { M with μ := z.1, γ := z.2 }
    M'.eta (M'.μ j) k x = M.eta (M.μ j) k x := by
  simp only [MultilevelModel.eta_eq_affine, baselineBridgeShift]
  ring

/-- Given a fixed offset and the translated prior, all treatment contrasts have the same
posterior laws. The cell likelihoods are for estimates after subtracting the known slope terms. -/
theorem baseline_bridge_contrast_posterior_shift {I J K : Type*} [Fintype I]
    (P : Measure ((J → ℝ) × (K → ℝ))) [IsProbabilityMeasure P]
    (j : I → J) (k : I → K) {v : I → ℝ≥0} (hv : ∀ i, v i ≠ 0)
    (y : I → ℝ) (b : ℝ) (k₁ k₂ : K) :
    let L := fun z : (J → ℝ) × (K → ℝ) => ∏ i, gaussianPDF (z.1 (j i) + z.2 (k i)) (v i) (y i)
    let C := fun z : (J → ℝ) × (K → ℝ) => z.2 k₂ - z.2 k₁
    (∫⁻ z, L z ∂P) ≠ 0 ∧ (∫⁻ z, L z ∂P) ≠ ∞ ∧
      (normalizedPosterior (P.map (baselineBridgeShift b)) L).map C =
        (normalizedPosterior P L).map C := by
  let L := fun z : (J → ℝ) × (K → ℝ) => ∏ i, gaussianPDF (z.1 (j i) + z.2 (k i)) (v i) (y i)
  let C := fun z : (J → ℝ) × (K → ℝ) => z.2 k₂ - z.2 k₁
  have hm (i : I) : Measurable (fun z : (J → ℝ) × (K → ℝ) => z.1 (j i) + z.2 (k i)) :=
    ((measurable_pi_apply (j i)).comp measurable_fst).add
      ((measurable_pi_apply (k i)).comp measurable_snd)
  obtain ⟨hL, h0, ht⟩ := baseline_bridge_gaussian_evidence P hm hv y
  change (∫⁻ z, L z ∂P) ≠ 0 ∧ (∫⁻ z, L z ∂P) ≠ ∞ ∧ _
  refine ⟨h0, ht, ?_⟩
  have hT : Measurable (baselineBridgeShift (J := J) (K := K) b) := by
    unfold baselineBridgeShift
    exact ((Measurable.of_eval fun j => (measurable_pi_apply j).comp measurable_fst
      |>.add_const b)).prodMk (Measurable.of_eval fun k =>
        ((measurable_pi_apply k).comp measurable_snd).sub_const b)
  have hC : Measurable C :=
    ((measurable_pi_apply k₂).comp measurable_snd).sub
      ((measurable_pi_apply k₁).comp measurable_snd)
  have hsub (u a : ℝ) : u + b + (a - b) = u + a := by ring
  have hInv : L ∘ baselineBridgeShift b = L := by
    funext z
    simp only [L, Function.comp_apply, baselineBridgeShift, hsub]
  have hcInv : C ∘ baselineBridgeShift b = C := by
    funext z
    simp only [C, Function.comp_apply, baselineBridgeShift]
    ring
  change (normalizedPosterior (P.map (baselineBridgeShift b)) L).map C = _
  rw [← map_normalizedPosterior_comp (μ := P) hT hL, hInv, Measure.map_map hC hT, hcInv]

end CausalInference.NetworkMetaRegression
