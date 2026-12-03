/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.CopulaFGM
public import CausalInference.PopulationAdjustment.CopulaInvariance

/-!
# Kendall's tau of the FGM copula and the reflections of a copula

**Kendall's tau of the Farlie-Gumbel-Morgenstern copula** is `2θ/9` for `θ ∈ [-1, 1]`
(`kendallTau_fgmLaw`); with Spearman's rho `θ/3` the ratio of the two coefficients is `3/2` for
every `θ ≠ 0` (`spearmanRho_div_kendallTau_fgmLaw`).

**Reflections.** For a copula law `ν` of `(U, V)`, the laws of `(V, U)`, `(U, 1 - V)` and
`(1 - U, 1 - V)` are copula laws with joint distribution functions `C(v, u)`, `u - C(u, 1 - v)`
and the survival copula `u + v - 1 + C(1 - u, 1 - v)` (`jointCdf_map_swap`, `jointCdf_reflectSnd`,
`jointCdf_reflectBoth`). Hence for every copula `C` the three functions are copulas
(`IsCopula.swap`, `IsCopula.reflectSnd`, `IsCopula.survival`); the first reflection
`v - C(1 - u, v)` is `IsCopula.reflect`. With continuous margins, a strictly decreasing
transformation of the second margin turns the copula into `u - C(u, 1 - v)`, and strictly
decreasing transformations of both margins turn it into the survival copula
(`IsCopula.factor_map_prodMap_id_of_strictAnti`, `IsCopula.factor_map_prodMap_of_strictAnti_both`).
The copula law of `μ` is unchanged by strictly increasing transformations of the margins, whatever
the margins (`copulaLaw_map_prodMap_of_strictMono`).

## Main definitions

* `reflectSnd ν`: the law of `(U, 1 - V)`; `reflectBoth ν`: the law of `(1 - U, 1 - V)`.

## Main results

* `kendallTau_fgmLaw`, `spearmanRho_div_kendallTau_fgmLaw`.
* `IsCopulaLaw.map_swap`, `jointCdf_map_swap`, `IsCopula.swap`.
* `IsCopulaLaw.reflectSnd`, `jointCdf_reflectSnd`, `IsCopula.reflectSnd`.
* `IsCopulaLaw.reflectBoth`, `jointCdf_reflectBoth`, `IsCopula.survival`.
* `copulaLaw_map_prodMap_of_strictMono`, `copulaLaw_map_prodMap_id_of_strictAnti`,
  `copulaLaw_map_prodMap_of_strictAnti_both`.
* `IsCopula.factor_map_prodMap_id_of_strictAnti`, `IsCopula.factor_map_prodMap_of_strictAnti_both`.

## References

* D. J. G. Farlie (1960), *The performance of some correlation coefficients for a general
  bivariate distribution*, Biometrika 47, 307-323.
* R. B. Nelsen (2006), *An Introduction to Copulas*, second edition, Springer.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Set Filter BiasAnalysis.Distributions
open scoped ENNReal

/-! ### Kendall's tau of the FGM copula -/

/-- `∫₀¹ u (1 - 2u) du = -1/6`. -/
lemma integral_uniform_mul_one_sub_two :
    ∫ x, x * (1 - 2 * x) ∂(volume.restrict (Ioo (0 : ℝ) 1)) = -1 / 6 := by
  rw [integral_uniform_eq_intervalIntegral]
  have : (fun x : ℝ => x * (1 - 2 * x)) = fun x => x - 2 * x ^ 2 := funext fun x => by ring
  rw [this, intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
    (((by fun_prop : Continuous fun x : ℝ => x ^ 2).intervalIntegrable _ _).const_mul 2),
    intervalIntegral.integral_const_mul]
  norm_num [integral_pow, integral_id]

/-- `∫₀¹ u (1 - u)(1 - 2u) du = 0`. -/
lemma integral_uniform_mul_one_sub_mul_one_sub_two :
    ∫ x, x * (1 - x) * (1 - 2 * x) ∂(volume.restrict (Ioo (0 : ℝ) 1)) = 0 := by
  rw [integral_uniform_eq_intervalIntegral]
  have : (fun x : ℝ => x * (1 - x) * (1 - 2 * x)) = fun x => x - 3 * x ^ 2 + 2 * x ^ 3 :=
    funext fun x => by ring
  have h2 : IntervalIntegrable (fun x : ℝ => 3 * x ^ 2) volume 0 1 :=
    ((by fun_prop : Continuous fun x : ℝ => x ^ 2).intervalIntegrable _ _).const_mul 3
  have h3 : IntervalIntegrable (fun x : ℝ => 2 * x ^ 3) volume 0 1 :=
    ((by fun_prop : Continuous fun x : ℝ => x ^ 3).intervalIntegrable _ _).const_mul 2
  rw [this, intervalIntegral.integral_add (intervalIntegral.intervalIntegrable_id.sub h2) h3,
    intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  norm_num [integral_pow, integral_id]

/-- **Kendall's tau of the Farlie-Gumbel-Morgenstern copula** is `2θ/9` for `θ ∈ [-1, 1]`. -/
theorem kendallTau_fgmLaw {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) :
    kendallTau (fgmLaw θ) = 2 * θ / 9 := by
  have hmeas : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (fgmDensity θ p) :=
    ENNReal.measurable_ofReal.comp (by unfold fgmDensity; fun_prop)
  have hw : ∫ p, jointCdf (fgmLaw θ) p.1 p.2 ∂(fgmLaw θ) =
      ∫ p, (ENNReal.ofReal (fgmDensity θ p)).toReal • jointCdf (fgmLaw θ) p.1 p.2
        ∂uniformPair :=
    integral_withDensity_eq_integral_toReal_smul hmeas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _
  have hpoly : ∫ p, (ENNReal.ofReal (fgmDensity θ p)).toReal • jointCdf (fgmLaw θ) p.1 p.2
        ∂uniformPair =
      ∫ p, (p.1 * p.2 + θ * ((p.1 * (1 - p.1)) * (p.2 * (1 - p.2))) +
        θ * ((p.1 * (1 - 2 * p.1)) * (p.2 * (1 - 2 * p.2))) +
        θ ^ 2 * ((p.1 * (1 - p.1) * (1 - 2 * p.1)) * (p.2 * (1 - p.2) * (1 - 2 * p.2))))
        ∂uniformPair := by
    refine integral_congr_ae ?_
    filter_upwards [(isCopulaLaw_prod).ae_mem_Ioo] with p hp
    have hd := fgmDensity_nonneg hθ (p := p) ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
    rw [smul_eq_mul, ENNReal.toReal_ofReal hd,
      jointCdf_fgmLaw hθ ⟨hp.1.1.le, hp.1.2.le⟩ ⟨hp.2.1.le, hp.2.2.le⟩, fgmDensity, fgmCopula]
    ring
  have i1 : Integrable (fun p : ℝ × ℝ => p.1 * p.2) uniformPair :=
    integrable_uniformPair_of_continuous (by fun_prop)
  have i2 : Integrable (fun p : ℝ × ℝ => θ * ((p.1 * (1 - p.1)) * (p.2 * (1 - p.2))))
      uniformPair := integrable_uniformPair_of_continuous (by fun_prop)
  have i3 : Integrable (fun p : ℝ × ℝ => θ * ((p.1 * (1 - 2 * p.1)) * (p.2 * (1 - 2 * p.2))))
      uniformPair := integrable_uniformPair_of_continuous (by fun_prop)
  have i4 : Integrable (fun p : ℝ × ℝ => θ ^ 2 *
      ((p.1 * (1 - p.1) * (1 - 2 * p.1)) * (p.2 * (1 - p.2) * (1 - 2 * p.2)))) uniformPair :=
    integrable_uniformPair_of_continuous (by fun_prop)
  have i12 : Integrable (fun p : ℝ × ℝ => p.1 * p.2 +
      θ * ((p.1 * (1 - p.1)) * (p.2 * (1 - p.2)))) uniformPair := i1.add i2
  have i123 : Integrable (fun p : ℝ × ℝ => p.1 * p.2 +
      θ * ((p.1 * (1 - p.1)) * (p.2 * (1 - p.2))) +
      θ * ((p.1 * (1 - 2 * p.1)) * (p.2 * (1 - 2 * p.2)))) uniformPair := i12.add i3
  rw [kendallTau, concordanceFunction, hw, hpoly, integral_add i123 i4,
    integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y),
    integral_prod_mul (fun x : ℝ => x * (1 - x)) (fun y : ℝ => y * (1 - y)),
    integral_prod_mul (fun x : ℝ => x * (1 - 2 * x)) (fun y : ℝ => y * (1 - 2 * y)),
    integral_prod_mul (fun x : ℝ => x * (1 - x) * (1 - 2 * x))
      (fun y : ℝ => y * (1 - y) * (1 - 2 * y)),
    integral_uniform_id, integral_uniform_mul_one_sub, integral_uniform_mul_one_sub_two,
    integral_uniform_mul_one_sub_mul_one_sub_two]
  ring

/-- **Spearman's rho and Kendall's tau of the FGM copula**: `ρ_S = θ/3` and `τ = 2θ/9`, so
`ρ_S = (3/2) τ` for every `θ ∈ [-1, 1]`, and `ρ_S / τ = 3/2` when `θ ≠ 0`. -/
theorem spearmanRho_div_kendallTau_fgmLaw {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) :
    spearmanRho (fgmLaw θ) = 3 / 2 * kendallTau (fgmLaw θ) ∧
      (θ ≠ 0 → spearmanRho (fgmLaw θ) / kendallTau (fgmLaw θ) = 3 / 2) := by
  rw [spearmanRho_fgmLaw hθ, kendallTau_fgmLaw hθ]
  refine ⟨by ring, fun h => ?_⟩
  field_simp
  ring

/-! ### Exchanging the coordinates -/

namespace IsCopulaLaw

variable {ν : Measure (ℝ × ℝ)}

/-- **The law of `(V, U)` is a copula law** when the law of `(U, V)` is. -/
theorem map_swap (hν : IsCopulaLaw ν) : IsCopulaLaw (ν.map Prod.swap) where
  isProbabilityMeasure := by
    have := hν.isProbabilityMeasure
    infer_instance
  map_fst := by
    rw [Measure.map_map measurable_fst measurable_swap]
    exact hν.map_snd
  map_snd := by
    rw [Measure.map_map measurable_snd measurable_swap]
    exact hν.map_fst

end IsCopulaLaw

/-- The joint distribution function of `(V, U)` is `(u, v) ↦ F(v, u)`. -/
theorem jointCdf_map_swap (ν : Measure (ℝ × ℝ)) (u v : ℝ) :
    jointCdf (ν.map Prod.swap) u v = jointCdf ν v u := by
  rw [jointCdf, map_measureReal_apply measurable_swap (measurableSet_Iic_prod_Iic u v),
    preimage_swap_prod]
  rfl

/-- **Exchanging the arguments of a copula gives a copula**: `(u, v) ↦ C(v, u)`. -/
theorem IsCopula.swap {C : ℝ → ℝ → ℝ} (hC : IsCopula C) : IsCopula fun u v => C v u := by
  obtain ⟨ν, hν, e⟩ := hC
  exact ⟨_, hν.map_swap, fun u hu v hv => by
    change C v u = _
    rw [jointCdf_map_swap, e v hv u hu]⟩

/-! ### Reflection of the second coordinate -/

/-- The law of `(U, 1 - V)` for `(U, V) ∼ ν`. -/
noncomputable def reflectSnd (ν : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  ν.map fun p => (p.1, 1 - p.2)

lemma measurable_reflectSnd_map : Measurable fun p : ℝ × ℝ => (p.1, 1 - p.2) := by fun_prop

/-- The second reflection is the first reflection conjugated by the exchange of coordinates. -/
lemma reflectSnd_eq (ν : Measure (ℝ × ℝ)) :
    reflectSnd ν = (reflectFst (ν.map Prod.swap)).map Prod.swap := by
  rw [reflectSnd, reflectFst, Measure.map_map measurable_reflect measurable_swap,
    Measure.map_map measurable_swap (measurable_reflect.comp measurable_swap)]
  rfl

/-- **The law of `(U, 1 - V)` is a copula law.** -/
theorem IsCopulaLaw.reflectSnd {ν : Measure (ℝ × ℝ)} (hν : IsCopulaLaw ν) :
    IsCopulaLaw (reflectSnd ν) := by
  rw [reflectSnd_eq]
  exact hν.map_swap.reflectFst.map_swap

/-- **The joint distribution function of `(U, 1 - V)`**: `u - F(u, 1 - v)` for `u ∈ [0, 1]`. -/
theorem jointCdf_reflectSnd {ν : Measure (ℝ × ℝ)} (hν : IsCopulaLaw ν) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : jointCdf (reflectSnd ν) u v = u - jointCdf ν u (1 - v) := by
  rw [reflectSnd_eq, jointCdf_map_swap, jointCdf_reflectFst hν.map_swap hu, jointCdf_map_swap]

/-- **The second reflection of a copula** `(u, v) ↦ u - C(u, 1 - v)` is a copula: the copula of
`(U, 1 - V)` for `(U, V)` with copula `C`. -/
theorem IsCopula.reflectSnd {C : ℝ → ℝ → ℝ} (hC : IsCopula C) :
    IsCopula fun u v => u - C u (1 - v) := by
  obtain ⟨ν, hν, e⟩ := hC
  refine ⟨_, hν.reflectSnd, fun u hu v hv => ?_⟩
  change u - C u (1 - v) = _
  rw [jointCdf_reflectSnd hν hu, e u hu (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩]

/-! ### Reflection of both coordinates: the survival copula -/

/-- The law of `(1 - U, 1 - V)` for `(U, V) ∼ ν`. -/
noncomputable def reflectBoth (ν : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  ν.map fun p => (1 - p.1, 1 - p.2)

lemma measurable_reflectBoth_map : Measurable fun p : ℝ × ℝ => (1 - p.1, 1 - p.2) := by fun_prop

/-- Reflecting both coordinates is reflecting the first and then the second. -/
lemma reflectBoth_eq (ν : Measure (ℝ × ℝ)) : reflectBoth ν = reflectSnd (reflectFst ν) := by
  rw [reflectBoth, reflectSnd, reflectFst, Measure.map_map measurable_reflectSnd_map
    measurable_reflect]
  rfl

/-- **The law of `(1 - U, 1 - V)` is a copula law.** -/
theorem IsCopulaLaw.reflectBoth {ν : Measure (ℝ × ℝ)} (hν : IsCopulaLaw ν) :
    IsCopulaLaw (reflectBoth ν) := by
  rw [reflectBoth_eq]
  exact hν.reflectFst.reflectSnd

/-- **The joint distribution function of `(1 - U, 1 - V)`**: `u + v - 1 + F(1 - u, 1 - v)` on
`[0, 1]²`. -/
theorem jointCdf_reflectBoth {ν : Measure (ℝ × ℝ)} (hν : IsCopulaLaw ν) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    jointCdf (reflectBoth ν) u v = u + v - 1 + jointCdf ν (1 - u) (1 - v) := by
  rw [reflectBoth_eq, jointCdf_reflectSnd hν.reflectFst hu,
    jointCdf_reflectFst hν ⟨by linarith [hv.2], by linarith [hv.1]⟩]
  ring

/-- **The survival copula** `(u, v) ↦ u + v - 1 + C(1 - u, 1 - v)` of a copula `C` is a copula:
the copula of `(1 - U, 1 - V)` for `(U, V)` with copula `C`. -/
theorem IsCopula.survival {C : ℝ → ℝ → ℝ} (hC : IsCopula C) :
    IsCopula fun u v => u + v - 1 + C (1 - u) (1 - v) := by
  obtain ⟨ν, hν, e⟩ := hC
  refine ⟨_, hν.reflectBoth, fun u hu v hv => ?_⟩
  change u + v - 1 + C (1 - u) (1 - v) = _
  rw [jointCdf_reflectBoth hν hu hv, e (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (1 - v)
    ⟨by linarith [hv.2], by linarith [hv.1]⟩]

/-! ### Monotone transformations of the margins and the copula law -/

variable {μ : Measure (ℝ × ℝ)} {g h : ℝ → ℝ}

/-- The first margin of `(g(X), h(Y))` is the image of the first margin under `g`. -/
lemma map_fst_map_prodMap_of_measurable (hg : Measurable g) (hh : Measurable h) :
    (μ.map (Prod.map g h)).map Prod.fst = (μ.map Prod.fst).map g := by
  rw [Measure.map_map measurable_fst (hg.prodMap hh), Measure.map_map hg measurable_fst]
  rfl

/-- The second margin of `(g(X), h(Y))` is the image of the second margin under `h`. -/
lemma map_snd_map_prodMap_of_measurable (hg : Measurable g) (hh : Measurable h) :
    (μ.map (Prod.map g h)).map Prod.snd = (μ.map Prod.snd).map h := by
  rw [Measure.map_map measurable_snd (hg.prodMap hh), Measure.map_map hh measurable_snd]
  rfl

/-- **The copula law is invariant under strictly increasing transformations of the margins**,
for any margins: the law of `(F_{g(X)}(g(X)), G_{h(Y)}(h(Y)))` is the law of `(F(X), G(Y))`. -/
theorem copulaLaw_map_prodMap_of_strictMono [IsProbabilityMeasure μ] (hg : StrictMono g)
    (hh : StrictMono h) : copulaLaw (μ.map (Prod.map g h)) = copulaLaw μ := by
  have hgm := hg.monotone.measurable
  have hhm := hh.monotone.measurable
  rw [copulaLaw, copulaLaw, map_fst_map_prodMap_of_measurable hgm hhm,
    map_snd_map_prodMap_of_measurable hgm hhm,
    Measure.map_map (measurable_cdf_pair _ _) (hgm.prodMap hhm)]
  congr 1
  funext p
  simp only [Function.comp_apply, Prod.map]
  rw [cdf_map_apply_of_strictMono hg, cdf_map_apply_of_strictMono hh]

/-- **The copula law of `(X, h(Y))` for strictly decreasing `h`** is the second reflection of
the copula law of `(X, Y)`, when the second margin is continuous. -/
theorem copulaLaw_map_prodMap_id_of_strictAnti [IsProbabilityMeasure μ] (hh : StrictAnti h)
    (hG : Continuous (cdf (μ.map Prod.snd))) :
    copulaLaw (μ.map (Prod.map id h)) = reflectSnd (copulaLaw μ) := by
  have hhm : Measurable h := hh.antitone.measurable
  rw [copulaLaw, copulaLaw, reflectSnd, map_fst_map_prodMap_of_measurable measurable_id hhm,
    map_snd_map_prodMap_of_measurable measurable_id hhm, Measure.map_id,
    Measure.map_map (measurable_cdf_pair _ _) (measurable_id.prodMap hhm),
    Measure.map_map measurable_reflectSnd_map (measurable_cdf_pair _ _)]
  congr 1
  funext p
  simp only [Function.comp_apply, Prod.map, id]
  rw [cdf_map_apply_of_strictAnti hh hG]

/-- **The copula law of `(g(X), h(Y))` for strictly decreasing `g`, `h`** is the reflection of
both coordinates of the copula law of `(X, Y)`, when both margins are continuous. -/
theorem copulaLaw_map_prodMap_of_strictAnti_both [IsProbabilityMeasure μ] (hg : StrictAnti g)
    (hh : StrictAnti h) (hF : Continuous (cdf (μ.map Prod.fst)))
    (hG : Continuous (cdf (μ.map Prod.snd))) :
    copulaLaw (μ.map (Prod.map g h)) = reflectBoth (copulaLaw μ) := by
  have hgm : Measurable g := hg.antitone.measurable
  have hhm : Measurable h := hh.antitone.measurable
  rw [copulaLaw, copulaLaw, reflectBoth, map_fst_map_prodMap_of_measurable hgm hhm,
    map_snd_map_prodMap_of_measurable hgm hhm,
    Measure.map_map (measurable_cdf_pair _ _) (hgm.prodMap hhm),
    Measure.map_map measurable_reflectBoth_map (measurable_cdf_pair _ _)]
  congr 1
  funext p
  simp only [Function.comp_apply, Prod.map]
  rw [cdf_map_apply_of_strictAnti hg hF, cdf_map_apply_of_strictAnti hh hG]

/-- **A strictly decreasing transformation of the second margin** (Nelsen 2006): if `(X, Y)` has
continuous margins and copula `C`, then for strictly decreasing `h` the joint distribution function
of `(X, h(Y))` is `F(x) - C(F(x), 1 - G_{h(Y)}(y))`. -/
theorem IsCopula.factor_map_prodMap_id_of_strictAnti [IsProbabilityMeasure μ] {C : ℝ → ℝ → ℝ}
    (hC : IsCopula C) (hh : StrictAnti h) (hF : Continuous (cdf (μ.map Prod.fst)))
    (hG : Continuous (cdf (μ.map Prod.snd)))
    (hfac : ∀ x y, jointCdf μ x y = C (cdf (μ.map Prod.fst) x) (cdf (μ.map Prod.snd) y))
    (x y : ℝ) :
    jointCdf (μ.map (Prod.map id h)) x y =
      cdf (μ.map Prod.fst) x - C (cdf (μ.map Prod.fst) x)
        (1 - cdf ((μ.map (Prod.map id h)).map Prod.snd) y) := by
  have hhm : Measurable h := hh.antitone.measurable
  have hL := isCopulaLaw_copulaLaw hF hG
  have hCL : IsCopula (jointCdf (copulaLaw μ)) := ⟨copulaLaw μ, hL, fun _ _ _ _ => rfl⟩
  have heq := hC.eqOn_of_factor hCL hF hG hfac jointCdf_eq_jointCdf_copulaLaw
  have hb := cdf_le_one ((μ.map (Prod.map id h)).map Prod.snd) y
  have hb0 := cdf_nonneg ((μ.map (Prod.map id h)).map Prod.snd) y
  rw [jointCdf_eq_jointCdf_copulaLaw, copulaLaw_map_prodMap_id_of_strictAnti hh hG,
    map_fst_map_prodMap_of_measurable measurable_id hhm, Measure.map_id,
    jointCdf_reflectSnd hL ⟨cdf_nonneg _ _, cdf_le_one _ _⟩]
  congr 1
  set a := cdf (μ.map Prod.fst) x
  set b := cdf ((μ.map (Prod.map id h)).map Prod.snd) y
  exact (@heq (a, 1 - b) ⟨⟨cdf_nonneg _ _, cdf_le_one _ _⟩, ⟨by linarith, by linarith⟩⟩).symm

/-- **Strictly decreasing transformations of both margins give the survival copula**
(Nelsen 2006): if `(X, Y)` has continuous margins and copula `C`, then for strictly decreasing
`g`, `h` the joint distribution function of `(g(X), h(Y))` is
`Ĉ(F_{g(X)}(x), G_{h(Y)}(y))` with `Ĉ(u, v) = u + v - 1 + C(1 - u, 1 - v)`. -/
theorem IsCopula.factor_map_prodMap_of_strictAnti_both [IsProbabilityMeasure μ]
    {C : ℝ → ℝ → ℝ} (hC : IsCopula C) (hg : StrictAnti g) (hh : StrictAnti h)
    (hF : Continuous (cdf (μ.map Prod.fst))) (hG : Continuous (cdf (μ.map Prod.snd)))
    (hfac : ∀ x y, jointCdf μ x y = C (cdf (μ.map Prod.fst) x) (cdf (μ.map Prod.snd) y))
    (x y : ℝ) :
    jointCdf (μ.map (Prod.map g h)) x y =
      cdf ((μ.map (Prod.map g h)).map Prod.fst) x +
        cdf ((μ.map (Prod.map g h)).map Prod.snd) y - 1 +
        C (1 - cdf ((μ.map (Prod.map g h)).map Prod.fst) x)
          (1 - cdf ((μ.map (Prod.map g h)).map Prod.snd) y) := by
  have hL := isCopulaLaw_copulaLaw hF hG
  have hCL : IsCopula (jointCdf (copulaLaw μ)) := ⟨copulaLaw μ, hL, fun _ _ _ _ => rfl⟩
  have heq := hC.eqOn_of_factor hCL hF hG hfac jointCdf_eq_jointCdf_copulaLaw
  set a := cdf ((μ.map (Prod.map g h)).map Prod.fst) x
  set b := cdf ((μ.map (Prod.map g h)).map Prod.snd) y
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  rw [jointCdf_eq_jointCdf_copulaLaw, copulaLaw_map_prodMap_of_strictAnti_both hg hh hF hG,
    jointCdf_reflectBoth hL ha hb]
  congr 1
  exact (@heq (1 - a, 1 - b) ⟨⟨by linarith [ha.2], by linarith [ha.1]⟩,
    ⟨by linarith [hb.2], by linarith [hb.1]⟩⟩).symm

end PopulationAdjustment

end CausalInference
