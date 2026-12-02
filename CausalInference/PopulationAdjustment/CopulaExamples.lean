/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.CopulaFGM
public import CausalInference.PopulationAdjustment.CopulaInvariance
public import Mathlib.Probability.Distributions.Exponential

/-!
# Examples of copulas

Concrete instances of the general results on copulas.

* **Discrete margins, non-uniqueness off the range.** Two independent fair coins have joint
  distribution function `F(x) F(y)`. Both the independence copula `uv` and the mixture
  `(M + W)/2` of the Fréchet-Hoeffding bounds reproduce it, since the margins take only the
  values `0, 1/2, 1`, yet the two copulas differ at `(1/4, 1/4)` (`1/16` against `1/8`). The two
  agree on the range of the margins, as they must (`eqOn_range_of_factor`); the continuity
  hypothesis of `IsCopula.eqOn_of_factor` cannot be dropped. A copula for the pair exists all the
  same (`sklar`).
* **Exponential margins with the FGM copula.** For `θ ∈ [-1, 1]` there is a law with standard
  exponential margins and `H(x, y) = (1 - e^{-x})(1 - e^{-y})(1 + θ e^{-x} e^{-y})` for
  `x, y ≥ 0`; at `θ = 1/2` and `x = y = log 2` the value is `9/32`. Its copula is unique on
  `[0, 1]²`, is unchanged by `exp` on both coordinates and becomes the FGM copula with parameter
  `-θ` when the first coordinate is negated.
* **Simulated fair coins.** For the normal to anything construction with fair coin margins,
  `P(X₀ ≤ 0, X₁ ≤ 0)` is `1/4`, `1/2` and `0` at correlations `0`, `1` and `-1`.
* **Concordance.** Kendall's tau of the Gaussian copula at `ρ = 1/2` is `1/3`; Spearman's rho of
  the FGM copula at `θ = 1/2` is `1/6`; the rank correlation of exponential simulated covariates
  at `ρ = 1/2` is `(6/π) arcsin(1/4)`. The FGM family is ordered in `θ`, so both coefficients
  increase with `θ`.

## References

* E. J. Gumbel (1960), *Bivariate exponential distributions*, Journal of the American Statistical
  Association 55, 698-707.
* R. B. Nelsen (2006), *An Introduction to Copulas*, second edition, Springer.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Set Filter BiasAnalysis.Distributions
  BiasAnalysis.IndirectComparisonBias
open scoped ENNReal Real

/-! ### Two fair coins -/

/-- The law of two independent fair coins. -/
noncomputable def coinPair : Measure (ℝ × ℝ) := fairCoin.prod fairCoin

instance : IsProbabilityMeasure coinPair := by rw [coinPair]; infer_instance

lemma map_fst_coinPair : coinPair.map Prod.fst = fairCoin := by
  rw [coinPair, Measure.map_fst_prod, measure_univ, one_smul]

lemma map_snd_coinPair : coinPair.map Prod.snd = fairCoin := by
  rw [coinPair, Measure.map_snd_prod, measure_univ, one_smul]

lemma jointCdf_coinPair (x y : ℝ) :
    jointCdf coinPair x y = cdf fairCoin x * cdf fairCoin y := by
  rw [jointCdf, coinPair, measureReal_prod_prod, cdf_eq_real, cdf_eq_real]

/-- The mixture `(M + W)/2` of the Fréchet-Hoeffding bounds. -/
noncomputable def boundsMixture (u v : ℝ) : ℝ :=
  1 / 2 * min u v + (1 - 1 / 2) * max (u + v - 1) 0

theorem isCopula_boundsMixture : IsCopula boundsMixture :=
  isCopula_min.mix isCopula_max ⟨by norm_num, by norm_num⟩

/-- **Two different copulas for the same pair of fair coins.** Both `uv` and `(M + W)/2` are
copulas reproducing the joint distribution function of two independent fair coins, and they
differ at `(1/4, 1/4)`. -/
theorem coinPair_two_copulas :
    (∀ x y, jointCdf coinPair x y =
      (fun u v : ℝ => u * v) (cdf (coinPair.map Prod.fst) x) (cdf (coinPair.map Prod.snd) y)) ∧
    (∀ x y, jointCdf coinPair x y =
      boundsMixture (cdf (coinPair.map Prod.fst) x) (cdf (coinPair.map Prod.snd) y)) ∧
    (1 / 4 : ℝ) * (1 / 4) = 1 / 16 ∧ boundsMixture (1 / 4) (1 / 4) = 1 / 8 := by
  refine ⟨fun x y => ?_, fun x y => ?_, by norm_num, by norm_num [boundsMixture]⟩
  · rw [jointCdf_coinPair, map_fst_coinPair, map_snd_coinPair]
  · rw [jointCdf_coinPair, map_fst_coinPair, map_snd_coinPair, cdf_fairCoin, cdf_fairCoin,
      boundsMixture]
    split_ifs <;> norm_num

/-- The two copulas of the fair coins agree on the range of the margins. -/
theorem coinPair_eqOn_range :
    EqOn (Function.uncurry fun u v : ℝ => u * v) (Function.uncurry boundsMixture)
      (range (cdf (coinPair.map Prod.fst)) ×ˢ range (cdf (coinPair.map Prod.snd))) :=
  eqOn_range_of_factor coinPair_two_copulas.1 coinPair_two_copulas.2.1

/-- A copula of the fair coins exists by the general form of Sklar's theorem. -/
theorem coinPair_sklar : ∃ C : ℝ → ℝ → ℝ, IsCopula C ∧
    ∀ x y, jointCdf coinPair x y = C (cdf fairCoin x) (cdf fairCoin y) := by
  obtain ⟨C, hC, h⟩ := sklar (μ := coinPair)
  exact ⟨C, hC, fun x y => by rw [h, map_fst_coinPair, map_snd_coinPair]⟩

/-- The distributional transform of a fair coin is uniform, although the coin has atoms. -/
theorem map_distributionalTransform_fairCoin :
    (fairCoin.prod (volume.restrict (Ioo (0 : ℝ) 1))).map
      (fun p => distributionalTransform fairCoin p.1 p.2) = volume.restrict (Ioo (0 : ℝ) 1) :=
  map_distributionalTransform

/-- **The Sklar law is invariant under `exp`** on both coordinates of the fair coins, although
the margins have atoms. -/
theorem sklarLaw_coinPair_exp :
    sklarLaw (coinPair.map (Prod.map Real.exp Real.exp)) = sklarLaw coinPair :=
  sklarLaw_map_prodMap Real.exp_strictMono Real.exp_strictMono

/-! ### The FGM family -/

/-- **Fréchet-Hoeffding and Lipschitz bounds for the FGM copula**. -/
theorem fgmCopula_bounds {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) {u u' v v' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hv' : v' ∈ Icc (0 : ℝ) 1) :
    max (u + v - 1) 0 ≤ fgmCopula θ u v ∧ fgmCopula θ u v ≤ min u v ∧
      |fgmCopula θ u v - fgmCopula θ u' v'| ≤ |u - u'| + |v - v'| :=
  have hC := isCopula_fgmCopula_iff.2 hθ
  ⟨hC.le_apply hu hv, hC.le_min hu hv, hC.abs_sub_le hu hu' hv hv'⟩

/-- The FGM family is increasing in `θ` in the concordance order. -/
lemma fgmCopula_mono {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : fgmCopula θ₁ u v ≤ fgmCopula θ₂ u v := by
  have : 0 ≤ u * v * ((1 - u) * (1 - v)) :=
    mul_nonneg (mul_nonneg hu.1 hv.1) (mul_nonneg (by linarith [hu.2]) (by linarith [hv.2]))
  simp only [fgmCopula]
  nlinarith

/-- **Kendall's tau and Spearman's rho increase along the FGM family**, and lie in `[-1, 1]`. -/
theorem fgm_concordance_mono {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Icc (-1 : ℝ) 1) (h₂ : θ₂ ∈ Icc (-1 : ℝ) 1)
    (h : θ₁ ≤ θ₂) :
    kendallTau (fgmLaw θ₁) ≤ kendallTau (fgmLaw θ₂) ∧
      spearmanRho (fgmLaw θ₁) ≤ spearmanRho (fgmLaw θ₂) ∧
      kendallTau (fgmLaw θ₁) ∈ Icc (-1 : ℝ) 1 ∧ spearmanRho (fgmLaw θ₁) ∈ Icc (-1 : ℝ) 1 := by
  have hle : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      jointCdf (fgmLaw θ₁) u v ≤ jointCdf (fgmLaw θ₂) u v := fun u hu v hv => by
    rw [jointCdf_fgmLaw h₁ hu hv, jointCdf_fgmLaw h₂ hu hv]
    exact fgmCopula_mono h hu hv
  exact ⟨kendallTau_mono (isCopulaLaw_fgmLaw h₁) (isCopulaLaw_fgmLaw h₂) hle,
    spearmanRho_mono (isCopulaLaw_fgmLaw h₁) (isCopulaLaw_fgmLaw h₂) hle,
    kendallTau_mem_Icc (isCopulaLaw_fgmLaw h₁), spearmanRho_mem_Icc (isCopulaLaw_fgmLaw h₁)⟩

/-- **Symmetry of the concordance function** between the FGM and the Gaussian copulas:
`∫ C_ρ dC_θ = ∫ C_θ dC_ρ`. -/
theorem concordanceFunction_fgm_gaussian {θ ρ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1)
    (hρ : ρ ^ 2 ≤ 1) :
    concordanceFunction (fgmLaw θ) (gaussianCopulaLaw ρ) =
      concordanceFunction (gaussianCopulaLaw ρ) (fgmLaw θ) :=
  concordanceFunction_comm (isCopulaLaw_fgmLaw hθ) (isCopulaLaw_gaussianCopulaLaw hρ)

/-- **The average of the Gaussian copula over the unit square**:
`12 ∫∫ C_ρ(u, v) du dv - 3 = (6/π) arcsin(ρ/2)`. -/
theorem integral_gaussianCopula_unitSquare {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    12 * ∫ q, jointCdf (gaussianCopulaLaw ρ) q.1 q.2 ∂uniformPair - 3 =
      gaussianRankCorrelation ρ := by
  rw [← spearmanRho_eq_integral (isCopulaLaw_gaussianCopulaLaw (mem_Icc_sq_le_one hρ)),
    spearmanRho_gaussianCopulaLaw hρ]

/-- **At `θ = 0` the FGM law is the independence law**: a copula law is determined by its
joint distribution function on the unit square. -/
theorem fgmLaw_zero : fgmLaw 0 = uniformPair :=
  (isCopulaLaw_fgmLaw ⟨by norm_num, by norm_num⟩).ext isCopulaLaw_prod fun u hu v hv => by
    rw [jointCdf_fgmLaw ⟨by norm_num, by norm_num⟩ hu hv, jointCdf_prod hu hv, fgmCopula]
    ring

/-- **Kendall's tau of the Gaussian copula at `ρ = 0, 1, -1`** is `0, 1, -1`, the values of
`Π, M, W`, in agreement with `(2/π) arcsin ρ`. -/
theorem kendallTau_gaussianCopulaLaw_special :
    kendallTau (gaussianCopulaLaw 0) = 0 ∧ kendallTau (gaussianCopulaLaw 1) = 1 ∧
      kendallTau (gaussianCopulaLaw (-1)) = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gaussianCopulaLaw_zero]; exact kendallTau_prod
  · rw [gaussianCopulaLaw_one, kendallTau_diag]
  · rw [gaussianCopulaLaw_neg_one, kendallTau_antidiag]

/-- **Spearman's rho of the Gaussian copula at `ρ = 0` and `ρ = -1`** is `0` and `-1`. -/
theorem spearmanRho_gaussianCopulaLaw_special :
    spearmanRho (gaussianCopulaLaw 0) = 0 ∧ spearmanRho (gaussianCopulaLaw (-1)) = -1 := by
  refine ⟨?_, ?_⟩
  · rw [gaussianCopulaLaw_zero]; exact spearmanRho_prod
  · rw [gaussianCopulaLaw_neg_one, spearmanRho_antidiag]

/-- Atoms do not break the almost sure equivalence `F(t) ≤ F(x) ↔ t ≤ x`: for the fair coin it
holds for almost every `t`. -/
theorem ae_cdf_fairCoin_le_iff (x : ℝ) :
    ∀ᵐ t ∂fairCoin, (cdf fairCoin t ≤ cdf fairCoin x ↔ t ≤ x) :=
  ae_cdf_le_iff fairCoin x

/-! ### Exponential margins with the FGM copula -/

lemma cdf_exp_one (x : ℝ) (hx : 0 ≤ x) : cdf (expMeasure 1) x = 1 - Real.exp (-x) := by
  rw [cdf_expMeasure_eq one_pos]
  simp only [hx, ↓reduceIte, one_mul]

lemma continuous_cdf_exp_one : Continuous (cdf (expMeasure 1)) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  refine continuous_cdf_of_measure_singleton _ fun x => ?_
  rw [expMeasure, gammaMeasure]
  exact withDensity_absolutelyContinuous _ _ Real.volume_singleton

/-- **A law with exponential margins and the FGM copula** (a bivariate exponential law of
Gumbel 1960): for `θ ∈ [-1, 1]` there is a probability measure with standard exponential margins
and `H(x, y) = (1 - e^{-x})(1 - e^{-y})(1 + θ e^{-x} e^{-y})` for `x, y ≥ 0`. -/
theorem exists_fgm_exponential {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) :
    ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧ μ.map Prod.fst = expMeasure 1 ∧
      μ.map Prod.snd = expMeasure 1 ∧
      (∀ x y, jointCdf μ x y = fgmCopula θ (cdf (expMeasure 1) x) (cdf (expMeasure 1) y)) ∧
      ∀ x y, 0 ≤ x → 0 ≤ y → jointCdf μ x y =
        (1 - Real.exp (-x)) * (1 - Real.exp (-y)) * (1 + θ * Real.exp (-x) * Real.exp (-y)) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  obtain ⟨μ, hμ, h1, h2, h⟩ :=
    (isCopula_fgmCopula_iff.2 hθ).exists_law (expMeasure 1) (expMeasure 1)
  refine ⟨μ, hμ, h1, h2, h, fun x y hx hy => ?_⟩
  rw [h, cdf_exp_one x hx, cdf_exp_one y hy, fgmCopula]
  ring

/-- **A numerical value**: at `θ = 1/2` there is a law with standard exponential margins and
`H(log 2, log 2) = (1/2)(1/2)(1 + 1/8) = 9/32`. -/
theorem fgm_exponential_value : ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
    μ.map Prod.fst = expMeasure 1 ∧ μ.map Prod.snd = expMeasure 1 ∧
    jointCdf μ (Real.log 2) (Real.log 2) = 9 / 32 := by
  obtain ⟨μ, hμ, h1, h2, -, h⟩ := exists_fgm_exponential (θ := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  refine ⟨μ, hμ, h1, h2, ?_⟩
  rw [h _ _ hl hl, Real.exp_neg, Real.exp_log two_pos]
  norm_num

/-- **Fair coin margins with the FGM copula**: at `θ = 1` there is a law with fair coin margins
and `P(X ≤ 0, Y ≤ 0) = (1/4)(1 + 1/4) = 5/16`. -/
theorem fgm_fairCoin_value : ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
    μ.map Prod.fst = fairCoin ∧ μ.map Prod.snd = fairCoin ∧ jointCdf μ 0 0 = 5 / 16 := by
  obtain ⟨μ, hμ, h1, h2, h⟩ :=
    (isCopula_fgmCopula_iff (θ := 1)).2 ⟨by norm_num, le_rfl⟩ |>.exists_law fairCoin fairCoin
  refine ⟨μ, hμ, h1, h2, ?_⟩
  rw [h, cdf_fairCoin, fgmCopula]
  norm_num

/-- **Uniqueness of the copula of the exponential FGM law**: every copula reproducing its joint
distribution function is the FGM copula on `[0, 1]²`. -/
theorem fgm_exponential_unique {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) {μ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ] (h1 : μ.map Prod.fst = expMeasure 1)
    (h2 : μ.map Prod.snd = expMeasure 1)
    (h : ∀ x y, jointCdf μ x y = fgmCopula θ (cdf (expMeasure 1) x) (cdf (expMeasure 1) y))
    {C : ℝ → ℝ → ℝ} (hC : IsCopula C)
    (hfac : ∀ x y, jointCdf μ x y = C (cdf (expMeasure 1) x) (cdf (expMeasure 1) y)) :
    EqOn (Function.uncurry C) (Function.uncurry (fgmCopula θ)) (Icc 0 1 ×ˢ Icc 0 1) := by
  refine hC.eqOn_of_factor (isCopula_fgmCopula_iff.2 hθ) (by rw [h1]; exact continuous_cdf_exp_one)
    (by rw [h2]; exact continuous_cdf_exp_one) (fun x y => ?_) (fun x y => ?_)
  · rw [hfac, h1, h2]
  · rw [h, h1, h2]

/-- Sklar's theorem for the exponential FGM law: its copula at `(u, v) ∈ (0, 1)²` is
`H(F⁻¹(u), G⁻¹(v))`. -/
theorem fgm_exponential_inversion {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) {μ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ] (h1 : μ.map Prod.fst = expMeasure 1)
    (h2 : μ.map Prod.snd = expMeasure 1)
    (h : ∀ x y, jointCdf μ x y = fgmCopula θ (cdf (expMeasure 1) x) (cdf (expMeasure 1) y))
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    fgmCopula θ u v = jointCdf μ (quantile (expMeasure 1) u) (quantile (expMeasure 1) v) := by
  obtain ⟨C, hC, hfac, huniq, hinv⟩ :=
    sklar_continuous (μ := μ) (by rw [h1]; exact continuous_cdf_exp_one)
      (by rw [h2]; exact continuous_cdf_exp_one)
  have heq := huniq (fgmCopula θ) (isCopula_fgmCopula_iff.2 hθ) (by rw [h1, h2]; exact h)
  have e := @heq (u, v) ⟨⟨hu.1.le, hu.2.le⟩, ⟨hv.1.le, hv.2.le⟩⟩
  simp only [Function.uncurry_apply_pair] at e
  rw [e, hinv u hu v hv, h1, h2]

/-- **The exponential FGM law is unique**: two probability measures with standard exponential
margins and the FGM joint distribution function are equal. -/
theorem fgm_exponential_law_unique {θ : ℝ} {μ μ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] (h1 : μ.map Prod.fst = expMeasure 1)
    (h2 : μ.map Prod.snd = expMeasure 1)
    (h : ∀ x y, jointCdf μ x y = fgmCopula θ (cdf (expMeasure 1) x) (cdf (expMeasure 1) y))
    (h1' : μ'.map Prod.fst = expMeasure 1) (h2' : μ'.map Prod.snd = expMeasure 1)
    (h' : ∀ x y, jointCdf μ' x y = fgmCopula θ (cdf (expMeasure 1) x) (cdf (expMeasure 1) y)) :
    μ = μ' :=
  eq_of_margins_of_factor (by rw [h1, h1']) (by rw [h2, h2']) (C := fgmCopula θ)
    (fun x y => by rw [h, h1, h2]) (fun x y => by rw [h', h1', h2'])

/-- **The copula law of the exponential FGM law** is the FGM law. -/
theorem copulaLaw_fgm_exponential {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) {μ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ] (h1 : μ.map Prod.fst = expMeasure 1)
    (h2 : μ.map Prod.snd = expMeasure 1)
    (h : ∀ x y, jointCdf μ x y = fgmCopula θ (cdf (expMeasure 1) x) (cdf (expMeasure 1) y)) :
    copulaLaw μ = fgmLaw θ :=
  copulaLaw_eq_of_factor (isCopulaLaw_fgmLaw hθ)
    (fun u hu v hv => (jointCdf_fgmLaw hθ hu hv).symm)
    (by rw [h1]; exact continuous_cdf_exp_one) (by rw [h2]; exact continuous_cdf_exp_one)
    (fun x y => by rw [h, h1, h2])

/-- **Invariance under `exp`**: the pair `(e^X, e^Y)` of the exponential FGM law has the same
copula. -/
theorem fgm_exponential_exp {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) {μ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ] (h1 : μ.map Prod.fst = expMeasure 1)
    (h2 : μ.map Prod.snd = expMeasure 1)
    (h : ∀ x y, jointCdf μ x y = fgmCopula θ (cdf (expMeasure 1) x) (cdf (expMeasure 1) y))
    (x y : ℝ) :
    jointCdf (μ.map (Prod.map Real.exp Real.exp)) x y =
      fgmCopula θ (cdf ((μ.map (Prod.map Real.exp Real.exp)).map Prod.fst) x)
        (cdf ((μ.map (Prod.map Real.exp Real.exp)).map Prod.snd) y) :=
  (isCopula_fgmCopula_iff.2 hθ).factor_map_prodMap Real.exp_strictMono Real.exp_strictMono
    (by rw [h1]; exact continuous_cdf_exp_one) (by rw [h2]; exact continuous_cdf_exp_one)
    (fun x y => by rw [h, h1, h2]) x y

/-- The reflection of the FGM copula in its first argument is the FGM copula with parameter
`-θ`: `v - C_θ(1 - u, v) = C_{-θ}(u, v)`. -/
theorem fgmCopula_reflect (θ u v : ℝ) : v - fgmCopula θ (1 - u) v = fgmCopula (-θ) u v := by
  simp only [fgmCopula]; ring

/-- **Negating the first coordinate** of the exponential FGM law gives the FGM copula with
parameter `-θ`. -/
theorem fgm_exponential_neg {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) {μ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ] (h1 : μ.map Prod.fst = expMeasure 1)
    (h2 : μ.map Prod.snd = expMeasure 1)
    (h : ∀ x y, jointCdf μ x y = fgmCopula θ (cdf (expMeasure 1) x) (cdf (expMeasure 1) y))
    (x y : ℝ) :
    jointCdf (μ.map (Prod.map (fun t => -t) id)) x y =
      fgmCopula (-θ) (cdf ((μ.map (Prod.map (fun t => -t) id)).map Prod.fst) x)
        (cdf (expMeasure 1) y) := by
  rw [(isCopula_fgmCopula_iff.2 hθ).factor_map_prodMap_of_strictAnti
    (fun a b hab => neg_lt_neg hab) (by rw [h1]; exact continuous_cdf_exp_one)
    (by rw [h2]; exact continuous_cdf_exp_one) (fun x y => by rw [h, h1, h2]) x y, h2,
    fgmCopula_reflect]

/-! ### Simulated fair coins -/

lemma cdf_fairCoin_zero : cdf fairCoin 0 = 1 / 2 := by
  rw [cdf_fairCoin]; norm_num

/-- **Simulated fair coins**: under the normal to anything construction with correlation `ρ`
and fair coin margins, `P(X₀ ≤ 0, X₁ ≤ 0) = C_ρ(1/2, 1/2)`; this is `1/4`, `1/2` and `0` at
`ρ = 0`, `1` and `-1`. -/
theorem nortaLaw_fairCoin_values :
    jointCdf ((nortaLaw (corrMatrix 0) fun _ => fairCoin).map fun x => (x 0, x 1)) 0 0 = 1 / 4 ∧
    jointCdf ((nortaLaw (corrMatrix 1) fun _ => fairCoin).map fun x => (x 0, x 1)) 0 0 = 1 / 2 ∧
    jointCdf ((nortaLaw (corrMatrix (-1)) fun _ => fairCoin).map fun x => (x 0, x 1)) 0 0 =
      0 := by
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [jointCdf_map_pair_nortaLaw (corrMatrix_posSemidef (by norm_num)) (corrMatrix_diag 0),
      cdf_fairCoin_zero]
    simp only [corrMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [gaussianCopula_zero hh hh]; norm_num
  · rw [jointCdf_map_pair_nortaLaw (corrMatrix_posSemidef (by norm_num)) (corrMatrix_diag 1),
      cdf_fairCoin_zero]
    simp only [corrMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [gaussianCopula_one hh hh]; norm_num
  · rw [jointCdf_map_pair_nortaLaw (corrMatrix_posSemidef (by norm_num)) (corrMatrix_diag (-1)),
      cdf_fairCoin_zero]
    simp only [corrMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [gaussianCopula_neg_one hh hh]; norm_num

/-- **Quantile generation**: if `(U, V)` has the Gaussian copula law, then
`P(Q(U) ≤ 0, Q(V) ≤ 0) = C_ρ(1/2, 1/2)` for the fair coin quantile `Q`. -/
theorem quantile_fairCoin_pair (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1) :
    (gaussianCopulaLaw ρ).real {p | quantile fairCoin p.1 ≤ 0 ∧ quantile fairCoin p.2 ≤ 0} =
      gaussianCopula ρ (1 / 2) (1 / 2) := by
  have := (isCopulaLaw_gaussianCopulaLaw hρ).isProbabilityMeasure
  rw [measureReal_quantile_pair (U := Prod.fst) (V := Prod.snd)
      ⟨aemeasurable_id, Measure.map_id⟩ (isCopulaLaw_gaussianCopulaLaw hρ),
    jointCdf_gaussianCopulaLaw, cdf_fairCoin_zero]

/-! ### Concordance -/

/-- **Kendall's tau of the Gaussian copula at `ρ = 1/2`** is `1/3`. -/
theorem kendallTau_gaussianCopulaLaw_half : kendallTau (gaussianCopulaLaw (1 / 2)) = 1 / 3 := by
  rw [kendallTau_gaussianCopulaLaw ⟨by norm_num, by norm_num⟩,
    show (1 : ℝ) / 2 = Real.sin (π / 6) by rw [Real.sin_pi_div_six],
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  field_simp
  norm_num

/-- **Spearman's rho of the FGM copula at `θ = 1/2`** is `1/6`. -/
theorem spearmanRho_fgmLaw_half : spearmanRho (fgmLaw (1 / 2)) = 1 / 6 := by
  rw [spearmanRho_fgmLaw ⟨by norm_num, by norm_num⟩]; norm_num

/-- **Spearman's rho of the Gaussian copula at `ρ = 1`** is `1`, the value of `M`. -/
theorem spearmanRho_gaussianCopulaLaw_one : spearmanRho (gaussianCopulaLaw 1) = 1 := by
  rw [gaussianCopulaLaw_one, spearmanRho_diag]

/-- **The rank correlation of simulated exponential covariates** at correlation `1/2` is
`(6/π) arcsin(1/4)`. -/
theorem rankCorrelation_nortaLaw_exp :
    rankCorrelation (fun x : Fin 2 → ℝ => x 0) (fun x => x 1)
      (nortaLaw (corrMatrix (1 / 2)) fun _ => expMeasure 1) = 6 / π * Real.arcsin (1 / 4) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  rw [rankCorrelation_nortaLaw (corrMatrix_posSemidef (by norm_num)) (corrMatrix_diag _)
    continuous_cdf_exp_one continuous_cdf_exp_one, gaussianRankCorrelation]
  simp only [corrMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  norm_num

end PopulationAdjustment

end CausalInference
