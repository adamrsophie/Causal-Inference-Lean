/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.CopulaSklar
public import CausalInference.PopulationAdjustment.SimulatedCovariatesRankCorrelation

/-!
# The Gaussian copula

The Gaussian copula with correlation `ρ` is `C_ρ(u, v) = P(Φ(Z₁) ≤ u, Φ(Z₂) ≤ v)` for `(Z₁, Z₂)`
standard bivariate normal with correlation `ρ` (`gaussianCopula ρ`). Its law, the image of
`bivariateNormal ρ` under `z ↦ (Φ(z₁), Φ(z₂))`, has uniform margins, so `C_ρ` is a copula for
`ρ ∈ [-1, 1]` (`isCopula_gaussianCopula`). At `ρ = 0` it is the independence copula, at `ρ = 1`
the upper Fréchet-Hoeffding bound `min(u, v)` and at `ρ = -1` the lower bound
`max(u + v - 1, 0)`: the bivariate normal law degenerates to the law of `(Z, Z)` and of
`(Z, -Z)`.

The rank correlation of a pair depends on its copula only (`rankCorrelation_eq_correlation`): for
any pair with continuous margins whose joint distribution function is `C_ρ(F(x), G(y))`, the
rank correlation is `(6/π) arcsin(ρ/2)`, whatever the margins
(`rankCorrelation_of_gaussianCopula`).

The simulated covariates of the normal to anything construction are the quantile transform of
the Gaussian copula law (`map_pair_nortaLaw_eq_quantilePairLaw`): each pair `(X_j, X_k)` has the
joint distribution function `C_{R_{jk}}(F_j(x), F_k(y))` (`jointCdf_map_pair_nortaLaw`) and, for
continuous margins, rank correlation `(6/π) arcsin(R_{jk}/2)`
(`rankCorrelation_nortaLaw`).

## Main definitions

* `gaussianCopulaLaw ρ`: the law of `(Φ(Z₁), Φ(Z₂))`.

## Main results

* `isCopulaLaw_gaussianCopulaLaw`, `jointCdf_gaussianCopulaLaw`, `isCopula_gaussianCopula`.
* `gaussianCopulaLaw_zero`, `gaussianCopulaLaw_one`, `gaussianCopulaLaw_neg_one`,
  `gaussianCopula_one`, `gaussianCopula_neg_one`.
* `rankCorrelation_eq_correlation`, `copulaLaw_eq_of_factor`, `rankCorrelation_of_gaussianCopula`.
* `map_pair_nortaLaw_eq_quantilePairLaw`, `jointCdf_map_pair_nortaLaw`,
  `rankCorrelation_nortaLaw`.

## References

* R. B. Nelsen (2006), *An Introduction to Copulas*, second edition, Springer.
* W. Kruskal (1958), *Ordinal measures of association*, Journal of the American Statistical
  Association 53, 814-861.
* M. C. Cario and B. L. Nelson (1997), *Modeling and generating random vectors with arbitrary
  marginal distributions and correlation matrix*, technical report, Department of Industrial
  Engineering and Management Sciences, Northwestern University, Evanston, Illinois.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Set Filter Topology BiasAnalysis.Distributions
  BiasAnalysis.IndirectComparisonBias
open scoped ENNReal

/-! ### The Gaussian copula law -/

/-- The **Gaussian copula law** with correlation `ρ`: the law of `(Φ(Z₁), Φ(Z₂))` for
`(Z₁, Z₂)` standard bivariate normal with correlation `ρ`. -/
noncomputable def gaussianCopulaLaw (ρ : ℝ) : Measure (ℝ × ℝ) :=
  (bivariateNormal ρ).map fun z => (cdf (gaussianReal 0 1) (z 0), cdf (gaussianReal 0 1) (z 1))

lemma measurable_stdNormal_cdf_pair :
    Measurable fun z : EuclideanSpace ℝ (Fin 2) =>
      (cdf (gaussianReal 0 1) (z 0), cdf (gaussianReal 0 1) (z 1)) :=
  ((cdf _).mono.measurable.comp (by fun_prop)).prodMk ((cdf _).mono.measurable.comp (by fun_prop))

/-- The standard normal distribution function pushes `N(0, 1)` to the uniform law on `(0, 1)`. -/
lemma map_cdf_stdNormal :
    (gaussianReal 0 1).map (cdf (gaussianReal 0 1)) = volume.restrict (Ioo (0 : ℝ) 1) :=
  map_cdf_eq_uniform _ continuous_cdf_gaussianReal_zero_one

/-- **The Gaussian copula law is a copula law** for `ρ² ≤ 1`. -/
theorem isCopulaLaw_gaussianCopulaLaw {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) :
    IsCopulaLaw (gaussianCopulaLaw ρ) where
  isProbabilityMeasure := by
    have : IsProbabilityMeasure (bivariateNormal ρ) := by
      rw [bivariateNormal]; infer_instance
    rw [gaussianCopulaLaw]; infer_instance
  map_fst := by
    rw [gaussianCopulaLaw, Measure.map_map measurable_fst measurable_stdNormal_cdf_pair]
    have : (Prod.fst ∘ fun z : EuclideanSpace ℝ (Fin 2) =>
        (cdf (gaussianReal 0 1) (z 0), cdf (gaussianReal 0 1) (z 1))) =
        cdf (gaussianReal 0 1) ∘ fun z => z 0 := rfl
    rw [this, ← Measure.map_map (cdf _).mono.measurable (by fun_prop),
      (measurePreserving_bivariateNormal_fst hρ).map_eq, map_cdf_stdNormal]
  map_snd := by
    rw [gaussianCopulaLaw, Measure.map_map measurable_snd measurable_stdNormal_cdf_pair]
    have : (Prod.snd ∘ fun z : EuclideanSpace ℝ (Fin 2) =>
        (cdf (gaussianReal 0 1) (z 0), cdf (gaussianReal 0 1) (z 1))) =
        cdf (gaussianReal 0 1) ∘ fun z => z 1 := rfl
    rw [this, ← Measure.map_map (cdf _).mono.measurable (by fun_prop),
      (measurePreserving_bivariateNormal_snd hρ).map_eq, map_cdf_stdNormal]

/-- The joint distribution function of the Gaussian copula law is the Gaussian copula. -/
theorem jointCdf_gaussianCopulaLaw (ρ u v : ℝ) :
    jointCdf (gaussianCopulaLaw ρ) u v = gaussianCopula ρ u v := by
  rw [jointCdf, gaussianCopulaLaw,
    map_measureReal_apply measurable_stdNormal_cdf_pair (measurableSet_Iic_prod_Iic u v)]
  rfl

/-- **The Gaussian copula is a copula** for `ρ ∈ [-1, 1]`. -/
theorem isCopula_gaussianCopula {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) : IsCopula (gaussianCopula ρ) :=
  ⟨gaussianCopulaLaw ρ, isCopulaLaw_gaussianCopulaLaw hρ, fun u _ v _ =>
    (jointCdf_gaussianCopulaLaw ρ u v).symm⟩

/-! ### The cases `ρ = 0`, `ρ = 1` and `ρ = -1` -/

/-- **At `ρ = 0` the Gaussian copula law is the law of two independent uniforms.** -/
theorem gaussianCopulaLaw_zero :
    gaussianCopulaLaw 0 =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (isCopulaLaw_gaussianCopulaLaw (by norm_num)).ext isCopulaLaw_prod fun u hu v hv => by
    rw [jointCdf_gaussianCopulaLaw, gaussianCopula_zero hu hv, jointCdf_prod hu hv]

/-- For measurable `f`, the image of `N(0, 1)` under `f ∘ Φ` is the image of the uniform law on
`(0, 1)` under `f`. -/
lemma map_stdNormal_cdf_comp {f : ℝ → ℝ × ℝ} (hf : Measurable f) :
    (gaussianReal 0 1).map (f ∘ cdf (gaussianReal 0 1)) =
      (volume.restrict (Ioo (0 : ℝ) 1)).map f := by
  rw [← Measure.map_map hf (cdf _).mono.measurable, map_cdf_stdNormal]

/-- **At `ρ = 1` the Gaussian copula law is the comonotone law** of `(U, U)`: the bivariate
normal law is the law of `(Z, Z)`. -/
theorem gaussianCopulaLaw_one :
    gaussianCopulaLaw 1 = (volume.restrict (Ioo (0 : ℝ) 1)).map fun t => (t, t) := by
  rw [gaussianCopulaLaw, ← map_diag_gaussianReal,
    Measure.map_map measurable_stdNormal_cdf_pair (by fun_prop)]
  exact map_stdNormal_cdf_comp (f := fun t => (t, t)) (by fun_prop)

/-- At `ρ = -1` the bivariate normal law is the law of `(Z, -Z)`. -/
lemma bivariateNormal_neg_one :
    bivariateNormal (-1) = (gaussianReal 0 1).map fun z : ℝ => !₂[z, -z] := by
  rw [bivariateNormal_eq_map (by norm_num), ← measurePreserving_stdNormalPair_fst.map_eq,
    Measure.map_map (by fun_prop) measurable_fst]
  congr 1
  funext p
  simp [gaussPairMap_apply]

/-- **At `ρ = -1` the Gaussian copula law is the countermonotone law** of `(U, 1 - U)`, by
`Φ(-z) = 1 - Φ(z)`. -/
theorem gaussianCopulaLaw_neg_one :
    gaussianCopulaLaw (-1) = (volume.restrict (Ioo (0 : ℝ) 1)).map fun t => (t, 1 - t) := by
  rw [gaussianCopulaLaw, bivariateNormal_neg_one,
    Measure.map_map measurable_stdNormal_cdf_pair (by fun_prop)]
  have : ((fun z : EuclideanSpace ℝ (Fin 2) =>
      (cdf (gaussianReal 0 1) (z 0), cdf (gaussianReal 0 1) (z 1))) ∘ fun z : ℝ => !₂[z, -z]) =
      (fun t => (t, 1 - t)) ∘ cdf (gaussianReal 0 1) := by
    funext z
    simp [cdf_stdNormal_neg]
  rw [this]
  exact map_stdNormal_cdf_comp (f := fun t => (t, 1 - t)) (by fun_prop)

/-- **At `ρ = 1` the Gaussian copula is the upper Fréchet-Hoeffding bound**:
`C_1(u, v) = min(u, v)` on `[0, 1]²`. -/
theorem gaussianCopula_one {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    gaussianCopula 1 u v = min u v := by
  rw [← jointCdf_gaussianCopulaLaw, gaussianCopulaLaw_one, jointCdf_diag hu hv]

/-- **At `ρ = -1` the Gaussian copula is the lower Fréchet-Hoeffding bound**:
`C_{-1}(u, v) = max(u + v - 1, 0)` on `[0, 1]²`. -/
theorem gaussianCopula_neg_one {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    gaussianCopula (-1) u v = max (u + v - 1) 0 := by
  rw [← jointCdf_gaussianCopulaLaw, gaussianCopulaLaw_neg_one, jointCdf_antidiag hu hv]

/-! ### The rank correlation depends on the copula only -/

section Rank

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

lemma map_fst_map_pair (hX : Measurable X) (hY : Measurable Y) :
    (P.map fun ω => (X ω, Y ω)).map Prod.fst = P.map X := by
  rw [Measure.map_map measurable_fst (hX.prodMk hY)]; rfl

lemma map_snd_map_pair (hX : Measurable X) (hY : Measurable Y) :
    (P.map fun ω => (X ω, Y ω)).map Prod.snd = P.map Y := by
  rw [Measure.map_map measurable_snd (hX.prodMk hY)]; rfl

/-- **The rank correlation is the correlation under the copula law**: for measurable `X`, `Y`,
`ρ_S(X, Y)` is the Pearson correlation of the two coordinates under the law of
`(F_X(X), F_Y(Y))`. -/
theorem rankCorrelation_eq_correlation (hX : Measurable X) (hY : Measurable Y) :
    rankCorrelation X Y P =
      LinearIV.correlation Prod.fst Prod.snd (copulaLaw (P.map fun ω => (X ω, Y ω))) := by
  rw [copulaLaw, map_fst_map_pair hX hY, map_snd_map_pair hX hY,
    Measure.map_map (measurable_cdf_pair _ _) (hX.prodMk hY),
    correlation_map_eq_comp ((measurable_cdf_pair _ _).comp (hX.prodMk hY)) measurable_fst
      measurable_snd]
  rfl

/-- **The copula law is the law of the copula**: for continuous margins, if
`H(x, y) = C(F(x), G(y))` for a copula `C` and `ν` is a copula law with joint distribution
function `C` on `[0, 1]²`, then the copula law of `μ` is `ν`. -/
theorem copulaLaw_eq_of_factor {μ ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {C : ℝ → ℝ → ℝ} (hν : IsCopulaLaw ν)
    (hCν : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, C u v = jointCdf ν u v)
    (hF : Continuous (cdf (μ.map Prod.fst))) (hG : Continuous (cdf (μ.map Prod.snd)))
    (hfac : ∀ x y, jointCdf μ x y = C (cdf (μ.map Prod.fst) x) (cdf (μ.map Prod.snd) y)) :
    copulaLaw μ = ν := by
  have hL := isCopulaLaw_copulaLaw hF hG
  have hC : IsCopula C := ⟨ν, hν, hCν⟩
  have hCL : IsCopula (jointCdf (copulaLaw μ)) := ⟨copulaLaw μ, hL, fun _ _ _ _ => rfl⟩
  have heq := hCL.eqOn_of_factor hC hF hG jointCdf_eq_jointCdf_copulaLaw hfac
  exact hL.ext hν fun u hu v hv => (@heq (u, v) ⟨hu, hv⟩).trans (hCν u hu v hv)

/-- **The rank correlation of the Gaussian copula law** is `(6/π) arcsin(ρ/2)`. -/
theorem correlation_gaussianCopulaLaw {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    LinearIV.correlation Prod.fst Prod.snd (gaussianCopulaLaw ρ) = gaussianRankCorrelation ρ := by
  rw [← rankCorrelation_bivariateNormal hρ, rankCorrelation, gaussianCopulaLaw,
    correlation_map_eq_comp measurable_stdNormal_cdf_pair measurable_fst measurable_snd,
    (measurePreserving_bivariateNormal_fst (mem_Icc_sq_le_one hρ)).map_eq,
    (measurePreserving_bivariateNormal_snd (mem_Icc_sq_le_one hρ)).map_eq]
  rfl

/-- **The rank correlation is a property of the copula, not of the margins.** Let `X`, `Y` have
continuous distribution functions `F`, `G` and joint distribution function
`P(X ≤ x, Y ≤ y) = C_ρ(F(x), G(y))` with the Gaussian copula, `ρ ∈ [-1, 1]`. Then the rank
correlation of `X` and `Y` is `(6/π) arcsin(ρ/2)`, whatever `F` and `G`. -/
theorem rankCorrelation_of_gaussianCopula [IsProbabilityMeasure P] (hX : Measurable X)
    (hY : Measurable Y) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (hF : Continuous (cdf (P.map X)))
    (hG : Continuous (cdf (P.map Y)))
    (hfac : ∀ x y, P.real {ω | X ω ≤ x ∧ Y ω ≤ y} =
      gaussianCopula ρ (cdf (P.map X) x) (cdf (P.map Y) y)) :
    rankCorrelation X Y P = gaussianRankCorrelation ρ := by
  set μ := P.map fun ω => (X ω, Y ω)
  have h1 := map_fst_map_pair (P := P) hX hY
  have h2 := map_snd_map_pair (P := P) hX hY
  have hlaw : copulaLaw μ = gaussianCopulaLaw ρ := by
    refine copulaLaw_eq_of_factor (C := gaussianCopula ρ)
      (isCopulaLaw_gaussianCopulaLaw (mem_Icc_sq_le_one hρ))
      (fun u _ v _ => (jointCdf_gaussianCopulaLaw ρ u v).symm) (by rwa [h1]) (by rwa [h2])
      fun x y => ?_
    rw [h1, h2, ← hfac, jointCdf,
      map_measureReal_apply (hX.prodMk hY) (measurableSet_Iic_prod_Iic x y)]
    rfl
  rw [rankCorrelation_eq_correlation hX hY, hlaw, correlation_gaussianCopulaLaw hρ]

end Rank

/-! ### Simulated covariates as a quantile transform of the Gaussian copula -/

section Simulated

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Matrix ι ι ℝ} {μ : ι → Measure ℝ}

/-- **The simulated covariate pair is the quantile transform of the Gaussian copula law**: the
pair `(X_j, X_k)` of the normal to anything law has the law of `(F_j⁻¹(U), F_k⁻¹(V))` for
`(U, V)` with the Gaussian copula law at correlation `R_{jk}`. -/
theorem map_pair_nortaLaw_eq_quantilePairLaw (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1)
    (j k : ι) :
    (nortaLaw R μ).map (fun x => (x j, x k)) =
      quantilePairLaw (gaussianCopulaLaw (R j k)) (μ j) (μ k) := by
  rw [map_pair_nortaLaw hR hdiag, quantilePairLaw, gaussianCopulaLaw,
    Measure.map_map (measurable_quantile_pair _ _) measurable_stdNormal_cdf_pair]
  rfl

/-- **The joint distribution function of a simulated covariate pair** is
`C_{R_{jk}}(F_j(x), F_k(y))`, for any margins (atoms allowed). -/
theorem jointCdf_map_pair_nortaLaw (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1) (j k : ι)
    (x y : ℝ) :
    jointCdf ((nortaLaw R μ).map (fun x => (x j, x k))) x y =
      gaussianCopula (R j k) (cdf (μ j) x) (cdf (μ k) y) := by
  rw [map_pair_nortaLaw_eq_quantilePairLaw hR hdiag,
    jointCdf_quantilePairLaw (isCopulaLaw_gaussianCopulaLaw
      (sq_le_one_of_posSemidef hR hdiag j k)), jointCdf_gaussianCopulaLaw]

/-- **The rank correlation of simulated covariates with continuous margins** is
`(6/π) arcsin(R_{jk}/2)`, whatever the margins: the rank correlation is carried by the Gaussian
copula alone. -/
theorem rankCorrelation_nortaLaw (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1)
    [∀ i, IsProbabilityMeasure (μ i)] {j k : ι} (hj : Continuous (cdf (μ j)))
    (hk : Continuous (cdf (μ k))) :
    rankCorrelation (fun x => x j) (fun x => x k) (nortaLaw R μ) =
      gaussianRankCorrelation (R j k) := by
  have hmj := map_eval_nortaLaw (μ := μ) hR hdiag j
  have hmk := map_eval_nortaLaw (μ := μ) hR hdiag k
  refine rankCorrelation_of_gaussianCopula (measurable_pi_apply j) (measurable_pi_apply k)
    (mem_Icc_of_posSemidef hR hdiag j k) (by rwa [hmj]) (by rwa [hmk]) fun x y => ?_
  rw [hmj, hmk, ← jointCdf_map_pair_nortaLaw hR hdiag j k, jointCdf,
    map_measureReal_apply (by fun_prop) (measurableSet_Iic_prod_Iic x y)]
  rfl

end Simulated

end PopulationAdjustment

end CausalInference
