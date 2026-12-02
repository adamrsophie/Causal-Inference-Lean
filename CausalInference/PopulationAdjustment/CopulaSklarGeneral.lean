/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.CopulaSklar

/-!
# Sklar's theorem for arbitrary margins

Every probability measure on `ℝ × ℝ` has a copula, whatever its margins (continuous, discrete or
mixed). For margins with atoms `F(X)` is not uniform, and the copula is obtained from the
**distributional transform** `W = F(X⁻) + V (F(X) - F(X⁻))` with `V` uniform on `(0, 1)` and
independent of `X` (Rüschendorf 2009): it spreads each atom of `F` uniformly over its jump. Then
`W` is uniform on `(0, 1)` (`map_distributionalTransform`) and `W ≤ F(x) ↔ X ≤ x` almost surely
(`ae_distributionalTransform_le_iff`). Applying the transform to both coordinates of
`(X, Y) ∼ μ`, with independent `V₁`, `V₂`, gives a copula law `sklarLaw μ` whose joint distribution
function `C` satisfies `H(x, y) = C(F(x), G(y))` (`sklar`). Uniqueness on `range F × range G` is
`eqOn_range_of_factor`; off these ranges the copula of a law with atoms is not unique
(`CopulaExamples`).

## Main definitions

* `distributionalTransform m t v = F(t⁻) + v (F(t) - F(t⁻))`.
* `sklarLaw μ`: the law of the coordinatewise distributional transform of `(X, Y) ∼ μ`.

## Main results

* `map_distributionalTransform`: the distributional transform is uniform on `(0, 1)`.
* `ae_distributionalTransform_le_iff`: `W ≤ F(x) ↔ X ≤ x` almost surely.
* `isCopulaLaw_sklarLaw`, `jointCdf_eq_jointCdf_sklarLaw`, `sklar`: Sklar's theorem for any
  margins.

## References

* A. Sklar (1959), *Fonctions de répartition à n dimensions et leurs marges*, Publications de
  l'Institut de Statistique de l'Université de Paris 8, 229-231.
* L. Rüschendorf (2009), *On the distributional transform, Sklar's theorem, and the empirical
  copula process*, Journal of Statistical Planning and Inference 139, 3921-3927.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Set Filter Topology BiasAnalysis.Distributions
open scoped ENNReal

/-! ### The distributional transform on `ℝ` -/

section DistributionalTransform

/-- The **distributional transform** `W(t, v) = F(t⁻) + v (F(t) - F(t⁻))` of a law `m` on `ℝ`
with distribution function `F`. -/
noncomputable def distributionalTransform (m : Measure ℝ) (t v : ℝ) : ℝ :=
  Function.leftLim (cdf m) t + v * (cdf m t - Function.leftLim (cdf m) t)

variable {m : Measure ℝ}

lemma leftLim_cdf_le_cdf (t : ℝ) : Function.leftLim (cdf m) t ≤ cdf m t :=
  (cdf m).mono.leftLim_le le_rfl

lemma cdf_le_leftLim_cdf {s t : ℝ} (h : s < t) : cdf m s ≤ Function.leftLim (cdf m) t :=
  (cdf m).mono.le_leftLim h

lemma leftLim_cdf_nonneg (t : ℝ) : 0 ≤ Function.leftLim (cdf m) t :=
  (cdf_nonneg m (t - 1)).trans (cdf_le_leftLim_cdf (by linarith))

lemma measurable_distributionalTransform :
    Measurable fun p : ℝ × ℝ => distributionalTransform m p.1 p.2 := by
  unfold distributionalTransform
  have h1 : Measurable fun p : ℝ × ℝ => Function.leftLim (cdf m) p.1 :=
    (cdf m).mono.leftLim.measurable.comp measurable_fst
  have h2 : Measurable fun p : ℝ × ℝ => cdf m p.1 := (cdf m).mono.measurable.comp measurable_fst
  exact h1.add (measurable_snd.mul (h2.sub h1))

/-- `F(t⁻) ≤ W(t, v) ≤ F(t)` for `v ∈ [0, 1]`. -/
lemma distributionalTransform_bounds {t v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    Function.leftLim (cdf m) t ≤ distributionalTransform m t v ∧
      distributionalTransform m t v ≤ cdf m t := by
  have hJ := sub_nonneg.2 (leftLim_cdf_le_cdf (m := m) t)
  unfold distributionalTransform
  constructor
  · have := mul_nonneg hv.1 hJ
    linarith
  · have := mul_le_of_le_one_left hJ hv.2
    linarith

/-- The mass of an atom is the jump of the distribution function. -/
lemma measure_singleton_eq_jump [IsProbabilityMeasure m] (t : ℝ) :
    m {t} = ENNReal.ofReal (cdf m t - Function.leftLim (cdf m) t) := by
  have h := (cdf m).measure_singleton t
  rwa [measure_cdf] at h

/-- **The distributional transform preserves the lower orthants**: for `X ∼ m` and an
independent uniform `V`, almost surely `W(X, V) ≤ F(x) ↔ X ≤ x`. If `X > x` and `W ≤ F(x)`, then
`F(x) ≤ F(X⁻) ≤ W ≤ F(x)` forces `V (F(X) - F(X⁻)) = 0`, so `F(X) = F(x)`: a flat stretch, which
is null (`measure_flat`). -/
theorem ae_distributionalTransform_le_iff [IsProbabilityMeasure m] (x : ℝ) :
    ∀ᵐ p ∂(m.prod (volume.restrict (Ioo (0 : ℝ) 1))),
      (distributionalTransform m p.1 p.2 ≤ cdf m x ↔ p.1 ≤ x) := by
  have hnull : (m.prod (volume.restrict (Ioo (0 : ℝ) 1)))
      ((univ ×ˢ (Ioo (0 : ℝ) 1)ᶜ) ∪ ({t | x < t ∧ cdf m t ≤ cdf m x} ×ˢ univ)) = 0 := by
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, Measure.restrict_apply' measurableSet_Ioo, compl_inter_self,
        measure_empty, mul_zero]
    · rw [Measure.prod_prod, measure_flat m x, zero_mul]
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) hnull
  by_contra hB
  simp only [mem_union, mem_prod, mem_univ, true_and, and_true, mem_compl_iff, not_or,
    not_not] at hB
  obtain ⟨hv, hflat⟩ := hB
  apply hp
  have hb := distributionalTransform_bounds (m := m) (t := p.1) ⟨hv.1.le, hv.2.le⟩
  refine ⟨fun h => not_lt.1 fun hlt => hflat ⟨hlt, ?_⟩, fun h => hb.2.trans ((cdf m).mono h)⟩
  have h1 := cdf_le_leftLim_cdf (m := m) hlt
  have hJ : p.2 * (cdf m p.1 - Function.leftLim (cdf m) p.1) = 0 := by
    unfold distributionalTransform at h hb
    linarith [hb.1]
  have hJ0 := (mul_eq_zero.1 hJ).resolve_left hv.1.ne'
  unfold distributionalTransform at h
  linarith

/-- `λ((-∞, c] ∩ (0, 1)) = c` for `c ≤ 1` (read as `0` for `c < 0`). -/
lemma volume_Iic_inter_Ioo {c : ℝ} (h1 : c ≤ 1) :
    volume (Iic c ∩ Ioo (0 : ℝ) 1) = ENNReal.ofReal c := by
  rcases le_or_gt c 0 with h0 | h0
  · rw [ENNReal.ofReal_of_nonpos h0]
    exact measure_mono_null (fun t ht => absurd (ht.2.1.trans_le (ht.1.trans h0)) (lt_irrefl _))
      measure_empty
  · rw [← Measure.restrict_apply measurableSet_Iic, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
      ← measureReal_def, uniform_real_Iic ⟨h0.le, h1⟩]

/-- `P(W ≤ u) = u` for `u ∈ (0, 1)`. With `q = F⁻¹(u)`, the section of `{W ≤ u}` at `X = t` is
everything for `t < q`, an interval of length `(u - F(q⁻))/(F(q) - F(q⁻))` at `t = q`, and null
for almost every `t > q`; so the probability is `F(q⁻) + (u - F(q⁻)) = u`. -/
lemma measure_distributionalTransform_le [IsProbabilityMeasure m] {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    (m.prod (volume.restrict (Ioo (0 : ℝ) 1))) {p | distributionalTransform m p.1 p.2 ≤ u} =
      ENNReal.ofReal u := by
  set unif := volume.restrict (Ioo (0 : ℝ) 1)
  set q := quantile m u
  have hq1 : u ≤ cdf m q := le_cdf_quantile hu
  have hlt : ∀ t < q, cdf m t < u := fun t ht =>
    not_le.1 fun h => absurd ((quantile_le_iff hu t).2 h) (not_le.2 ht)
  have hL : Function.leftLim (cdf m) q ≤ u := by
    refine le_of_tendsto ((cdf m).mono.tendsto_leftLim q) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < q)
    exact (hlt t ht).le
  have hs : MeasurableSet {p : ℝ × ℝ | distributionalTransform m p.1 p.2 ≤ u} :=
    measurableSet_le measurable_distributionalTransform measurable_const
  set g : ℝ → ℝ≥0∞ := fun t => unif {v | distributionalTransform m t v ≤ u}
  rw [Measure.prod_apply hs]
  change ∫⁻ t, g t ∂m = _
  have hae : g =ᵐ[m] fun t =>
      (Iio q).indicator (fun _ => 1) t + ({q} : Set ℝ).indicator (fun _ => g q) t := by
    have hfl : ∀ᵐ t ∂m, t ∉ {t | q < t ∧ cdf m t ≤ cdf m q} :=
      measure_eq_zero_iff_ae_notMem.1 (measure_flat m q)
    filter_upwards [hfl] with t ht
    rcases lt_trichotomy t q with htq | rfl | htq
    · have h1 : g t = 1 := by
        refine le_antisymm prob_le_one ?_
        calc (1 : ℝ≥0∞) = unif (Ioo 0 1) := by
              simp [unif, Measure.restrict_apply' measurableSet_Ioo]
          _ ≤ g t := measure_mono fun v hv =>
              ((distributionalTransform_bounds (m := m) (t := t) ⟨hv.1.le, hv.2.le⟩).2.trans
                (hlt t htq).le : distributionalTransform m t v ≤ u)
      simp [h1, htq, htq.ne]
    · simp
    · have hFt : cdf m q < cdf m t := lt_of_not_ge fun h => ht ⟨htq, h⟩
      have h0 : g t = 0 := by
        change unif _ = 0
        rw [Measure.restrict_apply' measurableSet_Ioo]
        refine measure_mono_null (fun v hv => ?_) measure_empty
        obtain ⟨hv1, hv2⟩ := hv
        have hv' : distributionalTransform m t v ≤ u := hv1
        have hleft := cdf_le_leftLim_cdf (m := m) htq
        exfalso
        unfold distributionalTransform at hv'
        rcases (sub_nonneg.2 (leftLim_cdf_le_cdf (m := m) t)).lt_or_eq with hJ | hJ
        · have := mul_pos hv2.1 hJ
          linarith
        · rw [← hJ, mul_zero, add_zero] at hv'
          have : Function.leftLim (cdf m) t = cdf m t := by linarith
          linarith
      simp [h0, htq.not_gt, htq.ne']
  rw [lintegral_congr_ae hae,
    lintegral_add_left (measurable_const.indicator measurableSet_Iio),
    lintegral_indicator_const measurableSet_Iio, lintegral_indicator_const
    (measurableSet_singleton q), measure_Iio_eq_leftLim, measure_singleton_eq_jump, one_mul]
  have hL0 := leftLim_cdf_nonneg (m := m) q
  rcases (sub_nonneg.2 (leftLim_cdf_le_cdf (m := m) q)).lt_or_eq with hJ | hJ
  · set θ := (u - Function.leftLim (cdf m) q) / (cdf m q - Function.leftLim (cdf m) q)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hJ.le
    have hθ1 : θ ≤ 1 := (div_le_one hJ).2 (by linarith)
    have hgq : g q = ENNReal.ofReal θ := by
      change unif _ = _
      have hset : {v | distributionalTransform m q v ≤ u} = Iic θ := by
        ext v
        simp only [mem_ofPred_eq, mem_Iic, distributionalTransform, θ]
        rw [le_div_iff₀ hJ]
        constructor <;> intro h <;> linarith
      rw [hset, Measure.restrict_apply' measurableSet_Ioo, volume_Iic_inter_Ioo hθ1]
    rw [hgq, ← ENNReal.ofReal_mul hθ0, ← ENNReal.ofReal_add hL0 (mul_nonneg hθ0 hJ.le)]
    congr 1
    simp only [θ]
    field_simp
    ring
  · rw [← hJ, ENNReal.ofReal_zero, mul_zero, add_zero]
    congr 1
    linarith

/-- **The distributional transform is uniform**: for `X ∼ m` and an independent uniform `V`,
`W(X, V)` is uniform on `(0, 1)`, whatever the atoms of `m`. -/
theorem map_distributionalTransform [IsProbabilityMeasure m] :
    (m.prod (volume.restrict (Ioo (0 : ℝ) 1))).map (fun p => distributionalTransform m p.1 p.2) =
      volume.restrict (Ioo (0 : ℝ) 1) := by
  have hW := measurable_distributionalTransform (m := m)
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply hW measurableSet_Iic, Measure.restrict_apply' measurableSet_Ioo]
  change (m.prod (volume.restrict (Ioo (0 : ℝ) 1))) {p | distributionalTransform m p.1 p.2 ≤ a} = _
  rcases le_or_gt a 0 with ha | ha
  · have h0 : volume (Iic a ∩ Ioo (0 : ℝ) 1) = 0 :=
      measure_mono_null (fun t ht => absurd (ht.2.1.trans_le (ht.1.trans ha)) (lt_irrefl _))
        measure_empty
    rw [h0]
    refine le_antisymm ?_ bot_le
    have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [ENNReal.ofReal_zero] at this
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    calc (m.prod (volume.restrict (Ioo (0 : ℝ) 1))) {p | distributionalTransform m p.1 p.2 ≤ a}
        ≤ (m.prod (volume.restrict (Ioo (0 : ℝ) 1)))
            {p | distributionalTransform m p.1 p.2 ≤ ε} :=
          measure_mono fun p (hp : _ ≤ a) => (hp.trans (ha.trans hε.1.le) : _ ≤ ε)
      _ = ENNReal.ofReal ε := measure_distributionalTransform_le hε
  rcases lt_or_ge a 1 with ha1 | ha1
  · rw [measure_distributionalTransform_le ⟨ha, ha1⟩, volume_Iic_inter_Ioo ha1.le]
  · have h1 : volume (Iic a ∩ Ioo (0 : ℝ) 1) = 1 := by
      rw [inter_eq_right.2 fun t (ht : t ∈ Ioo (0 : ℝ) 1) => (ht.2.le.trans ha1 : t ≤ a),
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
    rw [h1]
    refine le_antisymm prob_le_one ?_
    have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[<] 1) (𝓝 1) := by
      have := (ENNReal.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      rwa [ENNReal.ofReal_one] at this
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with ε hε
    calc ENNReal.ofReal ε =
          (m.prod (volume.restrict (Ioo (0 : ℝ) 1))) {p | distributionalTransform m p.1 p.2 ≤ ε} :=
          (measure_distributionalTransform_le hε).symm
      _ ≤ (m.prod (volume.restrict (Ioo (0 : ℝ) 1)))
            {p | distributionalTransform m p.1 p.2 ≤ a} :=
          measure_mono fun p (hp : _ ≤ ε) => (hp.trans (hε.2.le.trans ha1) : _ ≤ a)

end DistributionalTransform

/-! ### Sklar's theorem for arbitrary margins -/

section Sklar

/-- The law of two independent uniforms on `(0, 1)`. -/
noncomputable abbrev uniformPair : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))

/-- The coordinatewise distributional transform
`((x, y), (v₁, v₂)) ↦ (W_F(x, v₁), W_G(y, v₂))`. -/
noncomputable def sklarTransform (μ : Measure (ℝ × ℝ)) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  (distributionalTransform (μ.map Prod.fst) q.1.1 q.2.1,
    distributionalTransform (μ.map Prod.snd) q.1.2 q.2.2)

/-- The **Sklar law** of `μ`: the law of the coordinatewise distributional transform of
`(X, Y) ∼ μ`, with independent uniforms `V₁`, `V₂` independent of `(X, Y)`. -/
noncomputable def sklarLaw (μ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (μ.prod uniformPair).map (sklarTransform μ)

variable (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma measurable_sklarTransform : Measurable (sklarTransform μ) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      distributionalTransform (μ.map Prod.fst) q.1.1 q.2.1 :=
    measurable_distributionalTransform.comp (f := fun q : (ℝ × ℝ) × (ℝ × ℝ) => (q.1.1, q.2.1))
      (by fun_prop)
  have h2 : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      distributionalTransform (μ.map Prod.snd) q.1.2 q.2.2 :=
    measurable_distributionalTransform.comp (f := fun q : (ℝ × ℝ) × (ℝ × ℝ) => (q.1.2, q.2.2))
      (by fun_prop)
  exact h1.prodMk h2

omit [IsProbabilityMeasure μ] in
/-- The pair `(X, V₁)` has law `μ_X ⊗ Unif(0, 1)`. -/
lemma map_fst_fst_prod :
    (μ.prod uniformPair).map (fun q => (q.1.1, q.2.1)) =
      (μ.map Prod.fst).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h : uniformPair.map Prod.fst = volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [← h, Measure.map_prod_map _ _ measurable_fst measurable_fst]
  rfl

omit [IsProbabilityMeasure μ] in
/-- The pair `(Y, V₂)` has law `μ_Y ⊗ Unif(0, 1)`. -/
lemma map_snd_snd_prod :
    (μ.prod uniformPair).map (fun q => (q.1.2, q.2.2)) =
      (μ.map Prod.snd).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h : uniformPair.map Prod.snd = volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  rw [← h, Measure.map_prod_map _ _ measurable_snd measurable_snd]
  rfl

/-- **The Sklar law is a copula law**: each coordinate is a distributional transform, hence
uniform on `(0, 1)`. -/
theorem isCopulaLaw_sklarLaw : IsCopulaLaw (sklarLaw μ) where
  isProbabilityMeasure := by rw [sklarLaw]; infer_instance
  map_fst := by
    rw [sklarLaw, Measure.map_map measurable_fst (measurable_sklarTransform μ)]
    have : Prod.fst ∘ sklarTransform μ =
        (fun p : ℝ × ℝ => distributionalTransform (μ.map Prod.fst) p.1 p.2) ∘
          (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (q.1.1, q.2.1)) := rfl
    rw [this, ← Measure.map_map measurable_distributionalTransform (by fun_prop),
      map_fst_fst_prod, map_distributionalTransform]
  map_snd := by
    rw [sklarLaw, Measure.map_map measurable_snd (measurable_sklarTransform μ)]
    have : Prod.snd ∘ sklarTransform μ =
        (fun p : ℝ × ℝ => distributionalTransform (μ.map Prod.snd) p.1 p.2) ∘
          (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (q.1.2, q.2.2)) := rfl
    rw [this, ← Measure.map_map measurable_distributionalTransform (by fun_prop),
      map_snd_snd_prod, map_distributionalTransform]

/-- **The joint distribution function factors through the Sklar law**:
`H(x, y) = C(F(x), G(y))` with `C` the joint distribution function of `sklarLaw μ`. -/
theorem jointCdf_eq_jointCdf_sklarLaw (x y : ℝ) :
    jointCdf μ x y =
      jointCdf (sklarLaw μ) (cdf (μ.map Prod.fst) x) (cdf (μ.map Prod.snd) y) := by
  have h1 : ∀ᵐ q ∂(μ.prod uniformPair),
      (distributionalTransform (μ.map Prod.fst) q.1.1 q.2.1 ≤ cdf (μ.map Prod.fst) x ↔
        q.1.1 ≤ x) := by
    have h := ae_distributionalTransform_le_iff (m := μ.map Prod.fst) x
    rw [← map_fst_fst_prod μ] at h
    exact ae_of_ae_map (by fun_prop) h
  have h2 : ∀ᵐ q ∂(μ.prod uniformPair),
      (distributionalTransform (μ.map Prod.snd) q.1.2 q.2.2 ≤ cdf (μ.map Prod.snd) y ↔
        q.1.2 ≤ y) := by
    have h := ae_distributionalTransform_le_iff (m := μ.map Prod.snd) y
    rw [← map_snd_snd_prod μ] at h
    exact ae_of_ae_map (by fun_prop) h
  have hset : sklarTransform μ ⁻¹' (Iic (cdf (μ.map Prod.fst) x) ×ˢ Iic (cdf (μ.map Prod.snd) y))
      =ᵐ[μ.prod uniformPair] (Iic x ×ˢ Iic y) ×ˢ univ := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [h1, h2] with q hq1 hq2
    simp only [mem_preimage, mem_prod, mem_Iic, mem_univ, and_true, sklarTransform]
    rw [hq1, hq2]
  rw [jointCdf, jointCdf, sklarLaw,
    map_measureReal_apply (measurable_sklarTransform μ) (measurableSet_Iic_prod_Iic _ _),
    measureReal_congr hset, measureReal_prod_prod, probReal_univ, mul_one]

/-- **Sklar's theorem for arbitrary margins** (Sklar 1959; Nelsen 2006). For
every probability measure `μ` on `ℝ × ℝ` with marginal distribution functions `F`, `G`
(continuous, discrete or mixed) there is a copula `C` with `H(x, y) = C(F(x), G(y))` for all
`x, y`. -/
theorem sklar : ∃ C : ℝ → ℝ → ℝ, IsCopula C ∧
    ∀ x y, jointCdf μ x y = C (cdf (μ.map Prod.fst) x) (cdf (μ.map Prod.snd) y) :=
  ⟨jointCdf (sklarLaw μ), ⟨sklarLaw μ, isCopulaLaw_sklarLaw μ, fun _ _ _ _ => rfl⟩,
    jointCdf_eq_jointCdf_sklarLaw μ⟩

end Sklar

end PopulationAdjustment

end CausalInference
