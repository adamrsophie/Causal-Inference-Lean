/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.SimulatedCovariatesMaximalCorrelation

/-!
# Attenuation of correlation for simulated covariates with arbitrary margins

Simulated covariates `X_j = Q_j(Φ(Z_j))`, `Z ∼ N(0, R)`, are coordinatewise transformations of a
Gaussian vector. By the Gaussian maximal correlation inequality
(`abs_covariance_multivariateGaussian_le`) their Pearson correlation is at most the Gaussian
correlation in absolute value, whatever the margins: `|Corr(X_j, X_k)| ≤ |R_{jk}|` as soon as
both margins have finite positive variance; `abs_correlation_nortaLaw_fairCoin_le` is the case of
fair coin margins.

## Main results

* `memLp_quantile_cdf_stdNormal`, `variance_nortaLaw_eval`: the transformed coordinates are
  square integrable and have the variances of the margins.
* `abs_covariance_nortaLaw_le`: `|Cov(X_j, X_k)| ≤ |R_{jk}| sd(X_j) sd(X_k)`.
* `abs_correlation_nortaLaw_le`: `|Corr(X_j, X_k)| ≤ |R_{jk}|`.

## References

* M. C. Cario and B. L. Nelson (1997), *Modeling and generating random vectors with arbitrary
  marginal distributions and correlation matrix*, Northwestern University (the construction).
* H. O. Lancaster (1957), *Some properties of the bivariate normal distribution considered in the
  form of a contingency table*, Biometrika (the Gaussian maximal correlation).
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Set BiasAnalysis.Distributions

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Matrix ι ι ℝ} {μ : ι → Measure ℝ}

/-- The marginal transform `t ↦ Q_μ(Φ(t))` pushes `N(0, 1)` to `μ`. -/
theorem hasLaw_quantile_cdf_stdNormal (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    HasLaw (fun t => quantile ν (cdf (gaussianReal 0 1) t)) ν (gaussianReal 0 1) :=
  hasLaw_quantile_cdf_gaussian (P := gaussianReal 0 1) (Z := id) HasLaw.id ν

/-- The marginal transform of a margin with a finite second moment is square integrable under
`N(0, 1)`. -/
theorem memLp_quantile_cdf_stdNormal {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) :
    MemLp (fun t => quantile ν (cdf (gaussianReal 0 1) t)) 2 (gaussianReal 0 1) := by
  have h := hasLaw_quantile_cdf_stdNormal ν
  rw [← h.map_eq] at hν
  exact (memLp_map_measure_iff aestronglyMeasurable_id h.aemeasurable).1 hν

/-- **Each simulated coordinate has the variance of its margin.** -/
theorem variance_nortaLaw_eval (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1)
    [∀ j, IsProbabilityMeasure (μ j)] (j : ι) :
    Var[fun x => x j; nortaLaw R μ] = Var[id; μ j] := by
  rw [← map_eval_nortaLaw (μ := μ) hR hdiag j,
    variance_map aemeasurable_id (measurable_pi_apply j).aemeasurable]
  rfl

/-- **Covariance bound for simulated covariates.** For `R` positive semidefinite with unit
diagonal and margins `μ_j`, `μ_k` with finite second moments,
`|Cov(X_j, X_k)| ≤ |R_{jk}| sd(X_j) sd(X_k)` under the simulated law. -/
theorem abs_covariance_nortaLaw_le (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1)
    [∀ j, IsProbabilityMeasure (μ j)] {j k : ι} (hj : MemLp id 2 (μ j))
    (hk : MemLp id 2 (μ k)) :
    |cov[fun x => x j, fun x => x k; nortaLaw R μ]| ≤
      |R j k| * √Var[fun x => x j; nortaLaw R μ] * √Var[fun x => x k; nortaLaw R μ] := by
  have hm := measurable_nortaMap μ
  rw [nortaLaw, covariance_map (measurable_pi_apply j).aestronglyMeasurable
      (measurable_pi_apply k).aestronglyMeasurable hm.aemeasurable,
    variance_map (measurable_pi_apply j).aemeasurable hm.aemeasurable,
    variance_map (measurable_pi_apply k).aemeasurable hm.aemeasurable]
  exact abs_covariance_multivariateGaussian_le hR hdiag j k
    (memLp_quantile_cdf_stdNormal hj) (memLp_quantile_cdf_stdNormal hk)

/-- **Attenuation of correlation for simulated covariates.** For `R` positive semidefinite with
unit diagonal and margins `μ_j`, `μ_k` with finite second moments and positive variances, the
Pearson correlation of the simulated covariates `X_j`, `X_k` is at most `|R_{jk}|` in absolute
value. The margins are arbitrary probability laws on `ℝ` (atoms allowed), and `j = k` is
allowed. -/
theorem abs_correlation_nortaLaw_le (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1)
    [∀ j, IsProbabilityMeasure (μ j)] {j k : ι} (hj : MemLp id 2 (μ j))
    (hk : MemLp id 2 (μ k)) (hvj : 0 < Var[id; μ j]) (hvk : 0 < Var[id; μ k]) :
    |cov[fun x => x j, fun x => x k; nortaLaw R μ] /
      (√Var[fun x => x j; nortaLaw R μ] * √Var[fun x => x k; nortaLaw R μ])| ≤ |R j k| := by
  have h := abs_covariance_nortaLaw_le hR hdiag hj hk
  rw [variance_nortaLaw_eval hR hdiag] at h ⊢
  rw [variance_nortaLaw_eval hR hdiag] at h ⊢
  have hs := mul_pos (Real.sqrt_pos.2 hvj) (Real.sqrt_pos.2 hvk)
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, ← mul_assoc]
  exact h

end PopulationAdjustment

end CausalInference
