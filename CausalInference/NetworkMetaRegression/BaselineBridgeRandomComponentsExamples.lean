/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.BaselineBridgeRandomComponents

/-!
# Examples of component separation

## Main results

* `baseline_bridge_reference_product_example`: a product posterior with point mass priors.
* `baseline_bridge_reference_gaussian_example`: a normal reference posterior next to a
  disconnected arm observing a noisy sum.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.NetworkMetaRegression

open MeasureTheory ProbabilityTheory MetaAnalysis
open scoped ENNReal NNReal

/-- Likelihood weights 2 and 3 on two point masses leave the connected posterior at its mass. -/
theorem baseline_bridge_reference_product_example :
    (normalizedPosterior ((Measure.dirac (0 : ℝ)).prod (Measure.dirac (1 : ℝ)))
      (fun _ => (2 : ℝ≥0∞) * 3)).map Prod.fst = Measure.dirac 0 := by
  rw [baseline_bridge_reference_posterior _ _ (L := fun _ => 2) (K := fun _ => 3)
    measurable_const measurable_const (by simp) (by simp) (by simp) (by simp)]
  simp [normalizedPosterior, withDensity_const, smul_smul, ENNReal.inv_mul_cancel]

/-- A reference estimate of zero with unit sampling variance updates a prior variance of 2
to posterior variance `2/3`, despite the disconnected noisy cell estimate of 1. -/
theorem baseline_bridge_reference_gaussian_example :
    (normalizedPosterior ((gaussianReal 0 2).prod
        ((gaussianReal 0 (13 / 8 : ℝ≥0)).prod (gaussianReal 0 1)))
      (fun x => gaussianPDF x.1 1 0 * gaussianPDF (x.2.1 + x.2.2) 1 1)).map Prod.fst =
      gaussianReal 0 (2 / 3 : ℝ).toNNReal := by
  have h := baseline_bridge_gaussian_reference_posterior (gaussianReal 0 2)
    ((gaussianReal 0 (13 / 8 : ℝ≥0)).prod (gaussianReal 0 1))
    (f := fun x (_ : Fin 1) => x) (g := fun x (_ : Fin 1) => x.1 + x.2)
    (fun _ => measurable_id) (fun _ => by fun_prop) (v := fun _ => 1) (w := fun _ => 1)
    (fun _ => one_ne_zero) (fun _ => one_ne_zero) ![0] ![1]
  dsimp only at h
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at h
  rw [h]
  have hc := (posterior_commonEffectLikelihood (θ0 := 0) (σ02 := 2) (by norm_num)
    (s := fun _ : Fin 1 => 1) (fun _ => one_pos) ![0]).2.2
  change normalizedPosterior (gaussianReal 0 (2 : ℝ).toNNReal)
    (fun x => ENNReal.ofReal (commonEffectLikelihood (fun _ : Fin 1 => 1) x ![0])) = _ at hc
  norm_num [commonEffectLikelihood, Fin.prod_univ_one, gaussianPDF, posteriorMean,
    posteriorVariance, posteriorPrecision, ivwEstimate, ivWeight,
    PopulationAdjustment.weightedMean] at hc
  exact hc

end CausalInference.NetworkMetaRegression
