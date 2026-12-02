/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.SimulatedCovariatesAttenuationGeneral
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Rank correlation of the Gaussian pair and simulated covariates with uniform margins

The rank correlation of the two coordinates of the standard bivariate normal law with correlation
`ρ` is `(6/π) arcsin(ρ/2)` (`rankCorrelation_bivariateNormal`), and likewise for two coordinates
of `N(0, R)` with `ρ = R_{jk}`. With uniform margins on `(0, 1)` the simulated covariates are
`X_j = Φ(Z_j)`, so their Pearson correlation is this rank correlation
(`correlation_nortaLaw_uniform`). The inequality `|(6/π) arcsin(ρ/2)| ≤ |ρ|` on `[-1, 1]`
(`abs_six_div_pi_mul_arcsin_half_le`) is then the attenuation of correlation for uniform margins,
`|Corr(X_j, X_k)| ≤ |R_{jk}|`, obtained here without the maximal correlation inequality.

## Main results

* `correlation_map_eq_comp`, `rankCorrelation_map`: correlation and rank correlation under an
  image measure.
* `rankCorrelation_bivariateNormal`, `rankCorrelation_multivariateGaussian`.
* `abs_six_div_pi_mul_arcsin_half_le`, `abs_gaussianRankCorrelation_le`.
* `correlation_nortaLaw_uniform`, `abs_correlation_nortaLaw_uniform_le`.

## References

* W. Kruskal (1958), *Ordinal measures of association*, Journal of the American Statistical
  Association.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Set BiasAnalysis.Distributions
  BiasAnalysis.IndirectComparisonBias
open scoped Real

/-! ### Image measures -/

section Map

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}

/-- The Pearson correlation under an image measure is the correlation of the composed variables. -/
theorem correlation_map_eq_comp {T : Ω → Ω'} (hT : Measurable T) {X Y : Ω' → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    LinearIV.correlation X Y (P.map T) = LinearIV.correlation (X ∘ T) (Y ∘ T) P := by
  rw [LinearIV.correlation, LinearIV.correlation,
    covariance_map hX.aestronglyMeasurable hY.aestronglyMeasurable hT.aemeasurable,
    variance_map hX.aemeasurable hT.aemeasurable, variance_map hY.aemeasurable hT.aemeasurable]

/-- **The rank correlation under an image measure.** For measurable `T`, `X`, `Y`, the rank
correlation of `X`, `Y` under `P ∘ T⁻¹` is the rank correlation of `X ∘ T`, `Y ∘ T` under `P`. -/
theorem rankCorrelation_map {T : Ω → Ω'} (hT : Measurable T) {X Y : Ω' → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    rankCorrelation X Y (P.map T) = rankCorrelation (X ∘ T) (Y ∘ T) P := by
  rw [rankCorrelation, rankCorrelation, Measure.map_map hX hT, Measure.map_map hY hT]
  exact correlation_map_eq_comp hT ((cdf _).mono.measurable.comp hX)
    ((cdf _).mono.measurable.comp hY)

end Map

/-! ### The Gaussian pair -/

/-- **The rank correlation of the standard bivariate normal law.** For `ρ ∈ [-1, 1]`, the rank
correlation of the coordinates `Z₀`, `Z₁` under `bivariateNormal ρ` is `(6/π) arcsin(ρ/2)`. -/
theorem rankCorrelation_bivariateNormal {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    rankCorrelation (fun z : EuclideanSpace ℝ (Fin 2) => z 0) (fun z => z 1)
      (bivariateNormal ρ) = gaussianRankCorrelation ρ := by
  rw [bivariateNormal_eq_map (mem_Icc_sq_le_one hρ),
    rankCorrelation_map (gaussPairMap _ _).continuous.measurable (by fun_prop) (by fun_prop)]
  exact rankCorrelation_gaussian_pair hρ

/-- **The rank correlation of two coordinates of `N(0, R)`** is `(6/π) arcsin(R_{jk}/2)`, for `R`
positive semidefinite with unit diagonal. -/
theorem rankCorrelation_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℝ} (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1) (j k : ι) :
    rankCorrelation (fun z : EuclideanSpace ℝ ι => z j) (fun z => z k) (multivariateGaussian 0 R)
      = gaussianRankCorrelation (R j k) := by
  rw [← rankCorrelation_bivariateNormal (mem_Icc_of_posSemidef hR hdiag j k),
    ← map_pair_multivariateGaussian (j := j) (k := k) hR hdiag,
    rankCorrelation_map (by fun_prop) (by fun_prop) (by fun_prop)]
  rfl

/-! ### The inequality `|(6/π) arcsin(ρ/2)| ≤ |ρ|` -/

/-- **`|(6/π) arcsin(ρ/2)| ≤ |ρ|` on `[-1, 1]`.** Concavity of `sin` on `[0, π]` gives the chord
bound `sin t ≥ 3t/π` on `[0, π/6]`; apply it at `t = arcsin(ρ/2)` and use oddness. -/
theorem abs_six_div_pi_mul_arcsin_half_le {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    |6 / π * Real.arcsin (ρ / 2)| ≤ |ρ| := by
  have hpi := Real.pi_pos
  have key : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → 6 / π * Real.arcsin (r / 2) ≤ r := fun r h0 h1 => by
    set t := Real.arcsin (r / 2) with ht
    have ht0 : 0 ≤ t := Real.arcsin_nonneg.2 (by linarith)
    have hsix : Real.arcsin (1 / 2) = π / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith) (by linarith)]
    have ht6 : t ≤ π / 6 := by
      rw [← hsix]
      exact Real.arcsin_le_arcsin (by linarith)
    have hsin : Real.sin t = r / 2 := Real.sin_arcsin (by linarith) (by linarith)
    have hc := strictConcaveOn_sin_Icc.concaveOn.2
      (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, hpi.le⟩)
      (show π / 6 ∈ Icc 0 π from ⟨by positivity, by linarith⟩)
      (show 0 ≤ 1 - t / (π / 6) by rw [sub_nonneg, div_le_one (by positivity)]; exact ht6)
      (show 0 ≤ t / (π / 6) by positivity) (show 1 - t / (π / 6) + t / (π / 6) = 1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, Real.sin_pi_div_six] at hc
    rw [div_mul_cancel₀ _ (by positivity), hsin] at hc
    rw [div_mul_eq_mul_div, div_le_iff₀ hpi]
    have : t / (π / 6) * (1 / 2) = 3 * t / π := by field_simp; ring
    rw [this, div_le_iff₀ hpi] at hc
    linarith
  rcases le_total 0 ρ with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by
      have := Real.arcsin_nonneg.2 (by linarith : 0 ≤ ρ / 2); positivity)]
    exact key ρ h hρ.2
  · have := key (-ρ) (by linarith) (by linarith [hρ.1])
    rw [neg_div, Real.arcsin_neg, mul_neg] at this
    rw [abs_of_nonpos h, abs_of_nonpos (by
      have := Real.arcsin_nonpos.2 (by linarith : ρ / 2 ≤ 0)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this)]
    linarith

/-- The rank correlation of a Gaussian pair is at most its correlation in absolute value. -/
theorem abs_gaussianRankCorrelation_le {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    |gaussianRankCorrelation ρ| ≤ |ρ| :=
  abs_six_div_pi_mul_arcsin_half_le hρ

/-! ### Simulated covariates with uniform margins -/

section Uniform

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Matrix ι ι ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- With uniform margins on `(0, 1)` the simulated covariates are `X_j = Φ(Z_j)`. -/
theorem nortaMap_uniform (z : EuclideanSpace ℝ ι) (j : ι) :
    nortaMap (fun _ => volume.restrict (Ioo (0 : ℝ) 1)) z j = cdf (gaussianReal 0 1) (z j) :=
  quantile_uniform (cdf_mem_Ioo_of_absolutelyContinuous
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero) (z j))

/-- **Simulated covariates with uniform margins.** For `R` positive semidefinite with unit diagonal,
the Pearson correlation of the simulated covariates `X_j`, `X_k` with uniform margins on `(0, 1)`
is the rank correlation `(6/π) arcsin(R_{jk}/2)` of the Gaussian pair `(Z_j, Z_k)`. -/
theorem correlation_nortaLaw_uniform (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1) (j k : ι) :
    cov[fun x => x j, fun x => x k; nortaLaw R (fun _ => volume.restrict (Ioo (0 : ℝ) 1))] /
      (√Var[fun x => x j; nortaLaw R (fun _ => volume.restrict (Ioo (0 : ℝ) 1))] *
        √Var[fun x => x k; nortaLaw R (fun _ => volume.restrict (Ioo (0 : ℝ) 1))]) =
      gaussianRankCorrelation (R j k) := by
  rw [← rankCorrelation_multivariateGaussian hR hdiag j k, rankCorrelation,
    (hasLaw_eval_multivariateGaussian hR (hdiag j)).map_eq,
    (hasLaw_eval_multivariateGaussian hR (hdiag k)).map_eq]
  change LinearIV.correlation _ _ _ = _
  rw [nortaLaw, correlation_map_eq_comp (measurable_nortaMap _) (measurable_pi_apply j)
    (measurable_pi_apply k)]
  congr 1 <;> funext z <;> exact nortaMap_uniform z _

/-- **Attenuation for uniform margins**:
`|Corr(X_j, X_k)| = |(6/π) arcsin(R_{jk}/2)| ≤ |R_{jk}|`. -/
theorem abs_correlation_nortaLaw_uniform_le (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1)
    (j k : ι) :
    |cov[fun x => x j, fun x => x k; nortaLaw R (fun _ => volume.restrict (Ioo (0 : ℝ) 1))] /
      (√Var[fun x => x j; nortaLaw R (fun _ => volume.restrict (Ioo (0 : ℝ) 1))] *
        √Var[fun x => x k; nortaLaw R (fun _ => volume.restrict (Ioo (0 : ℝ) 1))])| ≤
      |R j k| := by
  rw [correlation_nortaLaw_uniform hR hdiag]
  exact abs_gaussianRankCorrelation_le (mem_Icc_of_posSemidef hR hdiag j k)

end Uniform

end PopulationAdjustment

end CausalInference
