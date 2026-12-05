/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.BaselineBridgeRandomShift

/-!
# Examples of a change of baseline treatment

## Main results

* `baseline_bridge_predictive_shift_example`: shifting two reference estimates by 2.
* `baseline_bridge_contrast_posterior_shift_example`: an invariant contrast for one observed cell.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory MetaAnalysis
open scoped ENNReal NNReal

/-- Adding 2 to estimates 2 and 4 and to the prior location gives predictive mean
`7/2` with the same predictive variance `3/2`. -/
theorem baseline_bridge_predictive_shift_example :
    posteriorPredictive
      (normalizedPosterior (gaussianReal 2 1)
        (fun m => ENNReal.ofReal (commonEffectLikelihood (fun _ : Fin 2 => 2) m ![4, 6])))
      (baselineBridgeGaussianKernel 1) = gaussianReal (7 / 2) (3 / 2 : ℝ).toNNReal := by
  have h := baseline_bridge_predictive_shift (V := 1) one_pos (t := 1) zero_le_one
    (s := fun _ : Fin 2 => 1) (fun _ => one_pos) ![2, 4] 2
  dsimp only at h
  have hy : (fun i : Fin 2 => (![2, 4] : Fin 2 → ℝ) i + 2) = ![4, 6] := by
    funext i
    fin_cases i <;> norm_num
  rw [hy] at h
  norm_num [posteriorMean, posteriorVariance, posteriorPrecision, ivwEstimate, ivWeight,
    PopulationAdjustment.weightedMean, Fin.sum_univ_two] at h
  exact h

/-- In a one-cell Gaussian model the shift by 2 preserves the posterior law of the contrast. -/
theorem baseline_bridge_contrast_posterior_shift_example :
    let P := (Measure.pi fun _ : Fin 1 => gaussianReal 3 (3 / 2 : ℝ≥0)).prod
      (Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
    let L := fun z : (Fin 1 → ℝ) × (Fin 2 → ℝ) => gaussianPDF (z.1 0 + z.2 1) 1 6
    let C := fun z : (Fin 1 → ℝ) × (Fin 2 → ℝ) => z.2 1 - z.2 0
    (∫⁻ z, L z ∂P) ≠ 0 ∧ (∫⁻ z, L z ∂P) ≠ ∞ ∧
      (normalizedPosterior (P.map (baselineBridgeShift 2)) L).map C =
        (normalizedPosterior P L).map C := by
  simpa only [Fin.prod_univ_one] using baseline_bridge_contrast_posterior_shift
    ((Measure.pi fun _ : Fin 1 => gaussianReal 3 (3 / 2 : ℝ≥0)).prod
      (Measure.pi fun _ : Fin 2 => gaussianReal 0 1))
    (fun _ : Fin 1 => 0) (fun _ => 1) (v := fun _ => 1) (fun _ => one_ne_zero) (fun _ => 6)
    2 0 1

end CausalInference.NetworkMetaRegression
