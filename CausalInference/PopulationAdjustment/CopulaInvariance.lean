/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.CopulaSklarGeneral

/-!
# Invariance of the copula under monotone transformations of the margins

Let `(X, Y) ∼ μ` and let `g`, `h` be strictly increasing. The pair `(g(X), h(Y))` has the same
copula as `(X, Y)` (Nelsen 2006). For arbitrary margins the distributional
transform is unchanged pointwise, `W_{g(X)}(g(x), v) = W_X(x, v)`, so the Sklar law is the same
(`sklarLaw_map_prodMap`); no continuity of `g`, `h` or of the margins is used. For continuous
margins, every copula of `(X, Y)` is a copula of `(g(X), h(Y))`
(`IsCopula.factor_map_prodMap`).

If instead `g` is strictly decreasing and the margins are continuous, `(g(X), Y)` has the
reflected copula `Ĉ(u, v) = v - C(1 - u, v)` (Nelsen 2006): its copula law is the
image of the copula law of `(X, Y)` under `(u, v) ↦ (1 - u, v)`
(`copulaLaw_map_prodMap_of_strictAnti`, `IsCopula.factor_map_prodMap_of_strictAnti`).

## Main results

* `cdf_map_apply_of_strictMono`, `leftLim_cdf_map_apply_of_strictMono`,
  `distributionalTransform_map_of_strictMono`.
* `sklarLaw_map_prodMap`: the Sklar law is invariant under strictly increasing transformations.
* `IsCopula.factor_map_prodMap`: a copula of `(X, Y)` with continuous margins is a copula of
  `(g(X), h(Y))`.
* `cdf_map_apply_of_strictAnti`, `copulaLaw_map_prodMap_of_strictAnti`,
  `IsCopula.factor_map_prodMap_of_strictAnti`: the reflected copula.

## References

* R. B. Nelsen (2006), *An Introduction to Copulas*, second edition, Springer.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Set Filter Topology BiasAnalysis.Distributions
open scoped ENNReal

/-! ### One margin -/

section OneMargin

variable {m : Measure ℝ} [IsProbabilityMeasure m] {g : ℝ → ℝ}

/-- For strictly increasing `g`, `F_{g(X)}(g(x)) = F_X(x)`. -/
theorem cdf_map_apply_of_strictMono (hg : StrictMono g) (x : ℝ) :
    cdf (m.map g) (g x) = cdf m x := by
  rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hg.monotone.measurable measurableSet_Iic]
  congr 1
  ext t; simp [hg.le_iff_le]

/-- For strictly increasing `g`, `F_{g(X)}(g(x)⁻) = F_X(x⁻)`. -/
theorem leftLim_cdf_map_apply_of_strictMono (hg : StrictMono g) (x : ℝ) :
    Function.leftLim (cdf (m.map g)) (g x) = Function.leftLim (cdf m) x := by
  have h1 := measure_Iio_eq_leftLim (m.map g) (g x)
  have h2 := measure_Iio_eq_leftLim m x
  rw [Measure.map_apply hg.monotone.measurable measurableSet_Iio] at h1
  have : g ⁻¹' Iio (g x) = Iio x := by ext t; simp [hg.lt_iff_lt]
  rw [this, h2] at h1
  exact ((ENNReal.ofReal_eq_ofReal_iff (leftLim_cdf_nonneg _) (leftLim_cdf_nonneg _)).1 h1).symm

/-- **The distributional transform is invariant under strictly increasing maps**:
`W_{g(X)}(g(x), v) = W_X(x, v)`. -/
theorem distributionalTransform_map_of_strictMono (hg : StrictMono g) (x v : ℝ) :
    distributionalTransform (m.map g) (g x) v = distributionalTransform m x v := by
  rw [distributionalTransform, distributionalTransform, cdf_map_apply_of_strictMono hg,
    leftLim_cdf_map_apply_of_strictMono hg]

/-- For strictly decreasing `g` and a continuous distribution function,
`F_{g(X)}(g(x)) = 1 - F_X(x)`. -/
theorem cdf_map_apply_of_strictAnti (hg : StrictAnti g) (hF : Continuous (cdf m)) (x : ℝ) :
    cdf (m.map g) (g x) = 1 - cdf m x := by
  have hpre : g ⁻¹' Iic (g x) = Ici x := by ext t; simp [hg.le_iff_ge]
  have hleft : Function.leftLim (cdf m) x = cdf m x :=
    leftLim_eq_of_tendsto ((hF.tendsto x).mono_left nhdsWithin_le_nhds)
  have hIci : m (Ici x) = ENNReal.ofReal (1 - cdf m x) := by
    rw [← compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, measure_Iio_eq_leftLim, hleft,
      ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (cdf_nonneg m x)]
  rw [cdf_eq_real, map_measureReal_apply hg.antitone.measurable measurableSet_Iic, hpre,
    measureReal_def, hIci, ENNReal.toReal_ofReal (by linarith [cdf_le_one m x])]

end OneMargin

/-! ### Strictly increasing transformations -/

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {g h : ℝ → ℝ}

omit [IsProbabilityMeasure μ] in
lemma map_fst_map_prodMap (hg : StrictMono g) (hh : StrictMono h) :
    (μ.map (Prod.map g h)).map Prod.fst = (μ.map Prod.fst).map g := by
  rw [Measure.map_map measurable_fst (hg.monotone.measurable.prodMap hh.monotone.measurable),
    Measure.map_map hg.monotone.measurable measurable_fst]
  rfl

omit [IsProbabilityMeasure μ] in
lemma map_snd_map_prodMap (hg : StrictMono g) (hh : StrictMono h) :
    (μ.map (Prod.map g h)).map Prod.snd = (μ.map Prod.snd).map h := by
  rw [Measure.map_map measurable_snd (hg.monotone.measurable.prodMap hh.monotone.measurable),
    Measure.map_map hh.monotone.measurable measurable_snd]
  rfl

/-- **The copula is invariant under strictly increasing transformations of the margins, for
arbitrary margins** (Nelsen 2006): the Sklar law of `(g(X), h(Y))` is the Sklar
law of `(X, Y)`. -/
theorem sklarLaw_map_prodMap (hg : StrictMono g) (hh : StrictMono h) :
    sklarLaw (μ.map (Prod.map g h)) = sklarLaw μ := by
  have hm : Measurable (Prod.map g h) := hg.monotone.measurable.prodMap hh.monotone.measurable
  have hprod : (μ.map (Prod.map g h)).prod uniformPair =
      (μ.prod uniformPair).map (Prod.map (Prod.map g h) id) := by
    rw [← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id]
  rw [sklarLaw, sklarLaw, hprod,
    Measure.map_map (measurable_sklarTransform _) (hm.prodMap measurable_id)]
  congr 1
  funext q
  obtain ⟨⟨x, y⟩, ⟨v, w⟩⟩ := q
  simp only [Function.comp_apply, Prod.map_apply, id, sklarTransform]
  rw [map_fst_map_prodMap hg hh, map_snd_map_prodMap hg hh,
    distributionalTransform_map_of_strictMono hg, distributionalTransform_map_of_strictMono hh]

/-- **A copula of `(X, Y)` is a copula of `(g(X), h(Y))`** for strictly increasing `g`, `h`, when
the margins of `(X, Y)` are continuous: if `H(x, y) = C(F(x), G(y))` for a copula `C`, then the
joint distribution function of `(g(X), h(Y))` is `C(F_{g(X)}(x), G_{h(Y)}(y))`. -/
theorem IsCopula.factor_map_prodMap {C : ℝ → ℝ → ℝ} (hC : IsCopula C) (hg : StrictMono g)
    (hh : StrictMono h) (hF : Continuous (cdf (μ.map Prod.fst)))
    (hG : Continuous (cdf (μ.map Prod.snd)))
    (hfac : ∀ x y, jointCdf μ x y = C (cdf (μ.map Prod.fst) x) (cdf (μ.map Prod.snd) y))
    (x y : ℝ) :
    jointCdf (μ.map (Prod.map g h)) x y =
      C (cdf ((μ.map (Prod.map g h)).map Prod.fst) x)
        (cdf ((μ.map (Prod.map g h)).map Prod.snd) y) := by
  have hS : IsCopula (jointCdf (sklarLaw μ)) :=
    ⟨sklarLaw μ, isCopulaLaw_sklarLaw μ, fun _ _ _ _ => rfl⟩
  have heq := hC.eqOn_of_factor hS hF hG hfac (jointCdf_eq_jointCdf_sklarLaw μ)
  rw [jointCdf_eq_jointCdf_sklarLaw, sklarLaw_map_prodMap hg hh]
  set a := cdf ((μ.map (Prod.map g h)).map Prod.fst) x
  set b := cdf ((μ.map (Prod.map g h)).map Prod.snd) y
  exact (@heq (a, b) ⟨⟨cdf_nonneg _ _, cdf_le_one _ _⟩, ⟨cdf_nonneg _ _, cdf_le_one _ _⟩⟩).symm

/-! ### A strictly decreasing transformation of one margin -/

omit [IsProbabilityMeasure μ] in
lemma map_fst_map_prodMap_id {g : ℝ → ℝ} (hg : Measurable g) :
    (μ.map (Prod.map g id)).map Prod.fst = (μ.map Prod.fst).map g := by
  rw [Measure.map_map measurable_fst (hg.prodMap measurable_id),
    Measure.map_map hg measurable_fst]
  rfl

omit [IsProbabilityMeasure μ] in
lemma map_snd_map_prodMap_id {g : ℝ → ℝ} (hg : Measurable g) :
    (μ.map (Prod.map g id)).map Prod.snd = μ.map Prod.snd := by
  rw [Measure.map_map measurable_snd (hg.prodMap measurable_id)]
  rfl

/-- **The copula law of `(g(X), Y)` for strictly decreasing `g`** is the reflection of the copula
law of `(X, Y)`, when the first margin is continuous:
`(F_{g(X)}(g(X)), G(Y)) = (1 - F(X), G(Y))`. -/
theorem copulaLaw_map_prodMap_of_strictAnti (hg : StrictAnti g)
    (hF : Continuous (cdf (μ.map Prod.fst))) :
    copulaLaw (μ.map (Prod.map g id)) = reflectFst (copulaLaw μ) := by
  have hgm : Measurable g := hg.antitone.measurable
  rw [copulaLaw, copulaLaw, reflectFst, map_fst_map_prodMap_id hgm, map_snd_map_prodMap_id hgm,
    Measure.map_map (measurable_cdf_pair _ _) (hgm.prodMap measurable_id),
    Measure.map_map measurable_reflect (measurable_cdf_pair _ _)]
  congr 1
  funext p
  obtain ⟨a, b⟩ := p
  simp only [Function.comp_apply, Prod.map, id]
  rw [cdf_map_apply_of_strictAnti hg hF]

/-- **A strictly decreasing transformation of the first margin gives the reflected copula**
(Nelsen 2006): if `(X, Y)` has continuous margins and copula `C`, then for
strictly decreasing `g` the joint distribution function of `(g(X), Y)` is
`Ĉ(F_{g(X)}(x), G(y))` with `Ĉ(u, v) = v - C(1 - u, v)`. -/
theorem IsCopula.factor_map_prodMap_of_strictAnti {C : ℝ → ℝ → ℝ} (hC : IsCopula C)
    (hg : StrictAnti g) (hF : Continuous (cdf (μ.map Prod.fst)))
    (hG : Continuous (cdf (μ.map Prod.snd)))
    (hfac : ∀ x y, jointCdf μ x y = C (cdf (μ.map Prod.fst) x) (cdf (μ.map Prod.snd) y))
    (x y : ℝ) :
    jointCdf (μ.map (Prod.map g id)) x y =
      cdf (μ.map Prod.snd) y - C (1 - cdf ((μ.map (Prod.map g id)).map Prod.fst) x)
        (cdf (μ.map Prod.snd) y) := by
  have hgm : Measurable g := hg.antitone.measurable
  have hL := isCopulaLaw_copulaLaw hF hG
  have hCL : IsCopula (jointCdf (copulaLaw μ)) := ⟨copulaLaw μ, hL, fun _ _ _ _ => rfl⟩
  have heq := hC.eqOn_of_factor hCL hF hG hfac jointCdf_eq_jointCdf_copulaLaw
  have hu := cdf_le_one ((μ.map (Prod.map g id)).map Prod.fst) x
  have hu0 := cdf_nonneg ((μ.map (Prod.map g id)).map Prod.fst) x
  rw [jointCdf_eq_jointCdf_copulaLaw, copulaLaw_map_prodMap_of_strictAnti hg hF,
    map_snd_map_prodMap_id hgm, jointCdf_reflectFst hL ⟨cdf_nonneg _ _, cdf_le_one _ _⟩]
  congr 1
  set a := cdf ((μ.map (Prod.map g id)).map Prod.fst) x
  set b := cdf (μ.map Prod.snd) y
  exact (@heq (1 - a, b) ⟨⟨by linarith, by linarith⟩, ⟨cdf_nonneg _ _, cdf_le_one _ _⟩⟩).symm

end PopulationAdjustment

end CausalInference
