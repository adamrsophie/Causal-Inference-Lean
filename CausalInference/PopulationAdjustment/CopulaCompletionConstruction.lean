/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.Copula

/-!
# Grounded, 2-increasing functions with uniform margins are copulas

A function `C` on `[0, 1]²` is grounded (`C(u, 0) = C(0, v) = 0`), has uniform margins
(`C(u, 1) = u`, `C(1, v) = v`) and is `2`-increasing (every rectangle in `[0, 1]²` has
nonnegative `C`-volume) exactly when it is a copula in the sense of `IsCopula`, the joint
distribution function of a probability measure with uniform margins (Nelsen 2006; Sklar 1959).
This file builds the measure (`isCopula_of_isCopulaFunction`, `isCopula_iff_isCopulaFunction`).
Example: `C(u, v) = u v` is a copula function, and the measure built from it gives the rectangle
`(1/4, 3/4] × (1/2, 1]` the mass `1/4` (`product_copula_rectangle`).

The construction: with `D(u, v) = C(clamp u, clamp v)`, for each `v` the function `u ↦ D(u, v)`
is a Stieltjes function whose measure `μ_v` is at most Lebesgue measure. For rational `q` the
density `h_q = dμ_q/du` is, for almost every `u`, a distribution function in `q`; the kernel
`u ↦ κ_u` it defines gives the measure `U ⊗ κ`, `U` uniform on `(0, 1]`, whose joint
distribution function is `C` on `[0, 1]²`.

## References

* R. B. Nelsen, *An Introduction to Copulas*, second edition, Springer, 2006.
* A. Sklar, *Fonctions de répartition à n dimensions et leurs marges*, Publications de
  l'Institut de Statistique de l'Université de Paris 8 (1959), 229 to 231.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CausalInference

namespace PopulationAdjustment

/-- A **copula function** on `[0, 1]²`: grounded, with uniform margins, and `2`-increasing. -/
structure IsCopulaFunction (C : ℝ → ℝ → ℝ) : Prop where
  zero_left : ∀ v ∈ Icc (0 : ℝ) 1, C 0 v = 0
  zero_right : ∀ u ∈ Icc (0 : ℝ) 1, C u 0 = 0
  one_left : ∀ v ∈ Icc (0 : ℝ) 1, C 1 v = v
  one_right : ∀ u ∈ Icc (0 : ℝ) 1, C u 1 = u
  volume_nonneg : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, ∀ v₁ ∈ Icc (0 : ℝ) 1,
    ∀ v₂ ∈ Icc (0 : ℝ) 1, u₁ ≤ u₂ → v₁ ≤ v₂ → 0 ≤ C u₂ v₂ - C u₂ v₁ - C u₁ v₂ + C u₁ v₁

namespace IsCopulaFunction

/-- The clamp `max 0 (min u 1)` of `u` to `[0, 1]`. -/
noncomputable def unitClamp (u : ℝ) : ℝ := max 0 (min u 1)

lemma unitClamp_mem (u : ℝ) : unitClamp u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma unitClamp_mono : Monotone unitClamp := fun _ _ h =>
  max_le_max le_rfl (min_le_min h le_rfl)

lemma unitClamp_of_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : unitClamp u = u := by
  rw [unitClamp, min_eq_left hu.2, max_eq_right hu.1]

lemma unitClamp_sub_le {a b : ℝ} (h : a ≤ b) : unitClamp b - unitClamp a ≤ b - a := by
  simp only [unitClamp, min_def, max_def]
  split_ifs <;> linarith

lemma unitClamp_of_nonpos {u : ℝ} (hu : u ≤ 0) : unitClamp u = 0 := by
  rw [unitClamp, max_eq_left (min_le_of_left_le hu)]

lemma unitClamp_of_one_le {u : ℝ} (hu : 1 ≤ u) : unitClamp u = 1 := by
  rw [unitClamp, min_eq_right hu, max_eq_right zero_le_one]

variable {C : ℝ → ℝ → ℝ} (hC : IsCopulaFunction C)
include hC

/-- `C` on the clamped arguments. -/
noncomputable def ext (u v : ℝ) : ℝ := C (unitClamp u) (unitClamp v)

omit hC in
lemma ext_def (u v : ℝ) : ext (C := C) u v = C (unitClamp u) (unitClamp v) := rfl

lemma ext_volume_nonneg {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    0 ≤ ext (C := C) u₂ v₂ - ext (C := C) u₂ v₁ - ext (C := C) u₁ v₂ + ext (C := C) u₁ v₁ :=
  hC.volume_nonneg _ (unitClamp_mem _) _ (unitClamp_mem _) _ (unitClamp_mem _) _
    (unitClamp_mem _) (unitClamp_mono hu) (unitClamp_mono hv)

lemma ext_zero_left (v : ℝ) {u : ℝ} (hu : u ≤ 0) : ext (C := C) u v = 0 := by
  rw [ext_def, unitClamp_of_nonpos hu, hC.zero_left _ (unitClamp_mem _)]

lemma ext_zero_right (u : ℝ) {v : ℝ} (hv : v ≤ 0) : ext (C := C) u v = 0 := by
  rw [ext_def, unitClamp_of_nonpos hv, hC.zero_right _ (unitClamp_mem _)]

lemma ext_one_left (v : ℝ) {u : ℝ} (hu : 1 ≤ u) : ext (C := C) u v = unitClamp v := by
  rw [ext_def, unitClamp_of_one_le hu, hC.one_left _ (unitClamp_mem _)]

lemma ext_one_right (u : ℝ) {v : ℝ} (hv : 1 ≤ v) : ext (C := C) u v = unitClamp u := by
  rw [ext_def, unitClamp_of_one_le hv, hC.one_right _ (unitClamp_mem _)]

/-- Increments in the first argument lie between `0` and the increment of the argument. -/
lemma ext_sub_left {u₁ u₂ : ℝ} (h : u₁ ≤ u₂) (v : ℝ) :
    0 ≤ ext (C := C) u₂ v - ext (C := C) u₁ v ∧
      ext (C := C) u₂ v - ext (C := C) u₁ v ≤ u₂ - u₁ := by
  have h0 := hC.ext_volume_nonneg h (show (0 : ℝ) ≤ max 0 v from le_max_left _ _)
  have h1 := hC.ext_volume_nonneg h (show v ≤ max 1 v from le_max_right _ _)
  rw [hC.ext_zero_right u₂ le_rfl, hC.ext_zero_right u₁ le_rfl] at h0
  rw [hC.ext_one_right u₂ (le_max_left _ _), hC.ext_one_right u₁ (le_max_left _ _)] at h1
  have hc := unitClamp_sub_le h
  have e : ext (C := C) u₂ (max 0 v) = ext (C := C) u₂ v ∧
      ext (C := C) u₁ (max 0 v) = ext (C := C) u₁ v := by
    rcases le_total v 0 with hv | hv
    · rw [max_eq_left hv, hC.ext_zero_right _ le_rfl, hC.ext_zero_right _ le_rfl,
        hC.ext_zero_right _ hv, hC.ext_zero_right _ hv]
      exact ⟨rfl, rfl⟩
    · rw [max_eq_right hv]; exact ⟨rfl, rfl⟩
  rw [e.1, e.2] at h0
  constructor <;> linarith

/-- Increments in the second argument lie between `0` and the increment of the argument. -/
lemma ext_sub_right (u : ℝ) {v₁ v₂ : ℝ} (h : v₁ ≤ v₂) :
    0 ≤ ext (C := C) u v₂ - ext (C := C) u v₁ ∧
      ext (C := C) u v₂ - ext (C := C) u v₁ ≤ v₂ - v₁ := by
  have h0 := hC.ext_volume_nonneg (show (0 : ℝ) ≤ max 0 u from le_max_left _ _) h
  have h1 := hC.ext_volume_nonneg (show u ≤ max 1 u from le_max_right _ _) h
  rw [hC.ext_zero_left v₂ le_rfl, hC.ext_zero_left v₁ le_rfl] at h0
  rw [hC.ext_one_left v₂ (le_max_left _ _), hC.ext_one_left v₁ (le_max_left _ _)] at h1
  have hc := unitClamp_sub_le h
  have e : ext (C := C) (max 0 u) v₂ = ext (C := C) u v₂ ∧
      ext (C := C) (max 0 u) v₁ = ext (C := C) u v₁ := by
    rcases le_total u 0 with hu | hu
    · rw [max_eq_left hu, hC.ext_zero_left _ le_rfl, hC.ext_zero_left _ le_rfl,
        hC.ext_zero_left _ hu, hC.ext_zero_left _ hu]
      exact ⟨rfl, rfl⟩
    · rw [max_eq_right hu]; exact ⟨rfl, rfl⟩
  rw [e.1, e.2] at h0
  constructor <;> linarith

lemma continuous_ext_left (v : ℝ) : Continuous fun u => ext (C := C) u v := by
  refine (LipschitzWith.of_dist_le' (K := 1) fun a b => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, one_mul]
  rcases le_total a b with h | h
  · obtain ⟨h1, h2⟩ := hC.ext_sub_left h v
    rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact h2
  · obtain ⟨h1, h2⟩ := hC.ext_sub_left h v
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    exact h2

/-! ### Stieltjes functions in the first argument -/

/-- `u ↦ D(u, v)`. -/
noncomputable def stieltjesLeft (v : ℝ) : StieltjesFunction ℝ where
  toFun u := ext (C := C) u v
  mono' _ _ h := by linarith [(hC.ext_sub_left h v).1]
  right_continuous' x := (hC.continuous_ext_left v).continuousWithinAt

/-- `u ↦ u - D(u, v)`. -/
noncomputable def stieltjesCompl (v : ℝ) : StieltjesFunction ℝ where
  toFun u := u - ext (C := C) u v
  mono' _ _ h := by linarith [(hC.ext_sub_left h v).2]
  right_continuous' x := (continuous_id.sub (hC.continuous_ext_left v)).continuousWithinAt

/-- `u ↦ D(u, w) - D(u, v)` for `v ≤ w`. -/
noncomputable def stieltjesDiff {v w : ℝ} (hvw : v ≤ w) : StieltjesFunction ℝ where
  toFun u := ext (C := C) u w - ext (C := C) u v
  mono' a b h := by linarith [hC.ext_volume_nonneg h hvw]
  right_continuous' x :=
    ((hC.continuous_ext_left w).sub (hC.continuous_ext_left v)).continuousWithinAt

/-- The measure `μ_v` of `u ↦ D(u, v)`. -/
noncomputable def leftMeasure (v : ℝ) : Measure ℝ := (hC.stieltjesLeft v).measure

lemma leftMeasure_Ioc (v a b : ℝ) :
    hC.leftMeasure v (Ioc a b) = ENNReal.ofReal (ext (C := C) b v - ext (C := C) a v) :=
  (hC.stieltjesLeft v).measure_Ioc a b

lemma leftMeasure_add_compl (v : ℝ) :
    hC.leftMeasure v + (hC.stieltjesCompl v).measure = volume := by
  rw [leftMeasure, ← StieltjesFunction.measure_add, Real.volume_eq_stieltjes_id]
  congr 1
  ext u
  simp [stieltjesLeft, stieltjesCompl]

lemma leftMeasure_add_diff {v w : ℝ} (hvw : v ≤ w) :
    hC.leftMeasure v + (hC.stieltjesDiff hvw).measure = hC.leftMeasure w := by
  rw [leftMeasure, leftMeasure, ← StieltjesFunction.measure_add]
  congr 1
  ext u
  simp [stieltjesLeft, stieltjesDiff]

lemma leftMeasure_le_volume (v : ℝ) : hC.leftMeasure v ≤ volume := by
  rw [← hC.leftMeasure_add_compl v]
  exact Measure.le_add_right le_rfl

lemma leftMeasure_absolutelyContinuous (v : ℝ) : hC.leftMeasure v ≪ volume :=
  Measure.absolutelyContinuous_of_le (hC.leftMeasure_le_volume v)

instance (v : ℝ) : IsFiniteMeasure (hC.leftMeasure v) := by
  refine ⟨?_⟩
  have h : Tendsto (hC.stieltjesLeft v) atBot (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_le_atBot 0] with u hu
      exact (hC.ext_zero_left v hu).symm)
  have h' : Tendsto (hC.stieltjesLeft v) atTop (𝓝 (unitClamp v)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with u hu
      exact (hC.ext_one_left v hu).symm)
  rw [leftMeasure, StieltjesFunction.measure_univ _ h h']
  exact ENNReal.ofReal_lt_top

lemma ext_nonneg (u v : ℝ) : 0 ≤ ext (C := C) u v := by
  have h := (hC.ext_sub_left (min_le_left u 0) v).1
  rwa [hC.ext_zero_left v (min_le_right u 0), sub_zero] at h

lemma leftMeasure_real_Ioc (v : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (hC.leftMeasure v).real (Ioc a b) = ext (C := C) b v - ext (C := C) a v := by
  rw [measureReal_def, hC.leftMeasure_Ioc, ENNReal.toReal_ofReal (hC.ext_sub_left hab v).1]

/-! ### The densities -/

/-- The density `h_q(u) = dμ_q/du`, as a function of `u` and the rational `q`. -/
noncomputable def ratCdf (u : ℝ) (q : ℚ) : ℝ := ((hC.leftMeasure q).rnDeriv volume u).toReal

lemma measurable_ratCdf : Measurable hC.ratCdf :=
  measurable_pi_iff.2 fun _ => (Measure.measurable_rnDeriv _ _).ennreal_toReal

lemma measurable_ratCdf_apply (q : ℚ) : Measurable fun u => hC.ratCdf u q :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

lemma ratCdf_nonneg (u : ℝ) (q : ℚ) : 0 ≤ hC.ratCdf u q := ENNReal.toReal_nonneg

lemma integrableOn_ratCdf (q : ℚ) (s : Set ℝ) : IntegrableOn (fun u => hC.ratCdf u q) s :=
  Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _)

lemma setIntegral_ratCdf (q : ℚ) (s : Set ℝ) :
    ∫ u in s, hC.ratCdf u q = (hC.leftMeasure q).real s :=
  Measure.setIntegral_toReal_rnDeriv (hC.leftMeasure_absolutelyContinuous q) s

lemma setLIntegral_ratCdf (q : ℚ) (s : Set ℝ) :
    ∫⁻ u in s, ENNReal.ofReal (hC.ratCdf u q) = hC.leftMeasure q s := by
  rw [← Measure.setLIntegral_rnDeriv (hC.leftMeasure_absolutelyContinuous q) s]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [Measure.rnDeriv_ne_top (hC.leftMeasure q) volume] with u hu
  exact ENNReal.ofReal_toReal hu

lemma ratCdf_mono_ae {q r : ℚ} (h : q ≤ r) : ∀ᵐ u, hC.ratCdf u q ≤ hC.ratCdf u r := by
  have hqr : (q : ℝ) ≤ r := by exact_mod_cast h
  have hadd := Measure.rnDeriv_add' (hC.leftMeasure q) (hC.stieltjesDiff hqr).measure volume
  rw [hC.leftMeasure_add_diff hqr] at hadd
  filter_upwards [hadd, Measure.rnDeriv_ne_top (hC.leftMeasure q) volume,
    Measure.rnDeriv_ne_top (hC.stieltjesDiff hqr).measure volume] with u hu h1 h2
  simp only [ratCdf, hu, Pi.add_apply]
  rw [ENNReal.toReal_add h1 h2]
  linarith [ENNReal.toReal_nonneg (a := (hC.stieltjesDiff hqr).measure.rnDeriv volume u)]

lemma ratCdf_le_one_ae (q : ℚ) : ∀ᵐ u, hC.ratCdf u q ≤ 1 := by
  have hadd := Measure.rnDeriv_add' (hC.leftMeasure q) (hC.stieltjesCompl q).measure volume
  rw [hC.leftMeasure_add_compl] at hadd
  filter_upwards [hadd, Measure.rnDeriv_self (volume : Measure ℝ)] with u hu hs
  simp only [Pi.add_apply] at hu
  rw [hs] at hu
  have hle : (hC.leftMeasure q).rnDeriv volume u ≤ 1 := by
    rw [hu]; exact le_self_add
  simpa [ratCdf] using ENNReal.toReal_mono ENNReal.one_ne_top hle

lemma ratCdf_eq_zero_ae {q : ℚ} (hq : (q : ℝ) ≤ 0) : ∀ᵐ u, hC.ratCdf u q = 0 := by
  have h0 : hC.leftMeasure q = 0 := by
    have : hC.stieltjesLeft q = StieltjesFunction.const ℝ 0 := by
      ext u
      exact hC.ext_zero_right u hq
    rw [leftMeasure, this, StieltjesFunction.measure_const]
  filter_upwards [Measure.rnDeriv_zero (volume : Measure ℝ)] with u hu
  simp only [ratCdf, h0, hu, Pi.zero_apply, ENNReal.toReal_zero]

lemma ratCdf_eq_one_ae {q : ℚ} (hq : 1 ≤ (q : ℝ)) :
    ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)), hC.ratCdf u q = 1 := by
  have hint : ∫ u in Ioc (0 : ℝ) 1, (1 - hC.ratCdf u q) = 0 := by
    rw [integral_sub (integrable_const _) (hC.integrableOn_ratCdf q _), setIntegral_const,
      hC.setIntegral_ratCdf, hC.leftMeasure_real_Ioc _ zero_le_one, hC.ext_one_left _ le_rfl,
      hC.ext_zero_left _ le_rfl, unitClamp_of_one_le hq, Real.volume_real_Ioc]
    norm_num
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun u => 1 - hC.ratCdf u q :=
    ae_restrict_of_ae ((hC.ratCdf_le_one_ae q).mono fun u hu => sub_nonneg.2 hu)
  have h := (integral_eq_zero_iff_of_nonneg_ae hnn
    ((integrable_const 1).sub (hC.integrableOn_ratCdf q _))).1 hint
  filter_upwards [h] with u hu
  simp only [Pi.zero_apply] at hu
  linarith

lemma ae_ratCdf_mono : ∀ᵐ u, ∀ q r : ℚ, q ≤ r → hC.ratCdf u q ≤ hC.ratCdf u r := by
  rw [ae_all_iff]
  intro q
  rw [ae_all_iff]
  intro r
  by_cases h : q ≤ r
  · filter_upwards [hC.ratCdf_mono_ae h] with u hu _
    exact hu
  · exact ae_of_all _ fun u h' => absurd h' h

lemma ratCdf_iInf_ae (t : ℚ) :
    ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)), ⨅ r : Ioi t, hC.ratCdf u r = hC.ratCdf u t := by
  set g := fun u => ⨅ r : Ioi t, hC.ratCdf u r with hgdef
  have hne : Nonempty (Ioi t) := ⟨⟨t + 1, by simp⟩⟩
  have hbdd : ∀ u, BddBelow (range fun r : Ioi t => hC.ratCdf u r) := fun u =>
    ⟨0, by rintro _ ⟨r, rfl⟩; exact hC.ratCdf_nonneg u r⟩
  have hle : ∀ u (r : Ioi t), g u ≤ hC.ratCdf u r := fun u r => ciInf_le (hbdd u) r
  have hg0 : ∀ u, 0 ≤ g u := fun u => le_ciInf fun r => hC.ratCdf_nonneg u r
  have hge : ∀ᵐ u, hC.ratCdf u t ≤ g u := by
    filter_upwards [hC.ae_ratCdf_mono] with u hu
    exact le_ciInf fun r => hu _ _ (le_of_lt r.2)
  have hgm : Measurable g := Measurable.iInf fun r => hC.measurable_ratCdf_apply r
  have hgi : IntegrableOn g (Ioc (0 : ℝ) 1) := by
    refine Integrable.mono' (hC.integrableOn_ratCdf (t + 1) _) hgm.aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 u)]
    exact hle u ⟨t + 1, by simp⟩
  have hInt : ∀ r : ℚ, t < r → ∫ u in Ioc (0 : ℝ) 1, (g u - hC.ratCdf u t) ≤ r - t := by
    intro r hr
    have htr : (t : ℝ) ≤ r := by exact_mod_cast hr.le
    calc ∫ u in Ioc (0 : ℝ) 1, (g u - hC.ratCdf u t)
        ≤ ∫ u in Ioc (0 : ℝ) 1, (hC.ratCdf u r - hC.ratCdf u t) :=
          integral_mono (hgi.sub (hC.integrableOn_ratCdf t _))
            ((hC.integrableOn_ratCdf r _).sub (hC.integrableOn_ratCdf t _))
            fun u => by linarith [hle u ⟨r, hr⟩]
      _ = unitClamp r - unitClamp t := by
          rw [integral_sub (hC.integrableOn_ratCdf r _) (hC.integrableOn_ratCdf t _),
            hC.setIntegral_ratCdf, hC.setIntegral_ratCdf, hC.leftMeasure_real_Ioc _ zero_le_one,
            hC.leftMeasure_real_Ioc _ zero_le_one, hC.ext_one_left _ le_rfl,
            hC.ext_one_left _ le_rfl, hC.ext_zero_left _ le_rfl, hC.ext_zero_left _ le_rfl]
          ring
      _ ≤ r - t := unitClamp_sub_le htr
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun u => g u - hC.ratCdf u t :=
    ae_restrict_of_ae (hge.mono fun u hu => sub_nonneg.2 hu)
  have hzero : ∫ u in Ioc (0 : ℝ) 1, (g u - hC.ratCdf u t) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hnn)
    by_contra hpos
    push Not at hpos
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (t : ℝ) <
      t + ∫ u in Ioc (0 : ℝ) 1, (g u - hC.ratCdf u t) by linarith)
    have := hInt r (by exact_mod_cast hr1)
    linarith
  have h := (integral_eq_zero_iff_of_nonneg_ae hnn (hgi.sub (hC.integrableOn_ratCdf t _))).1 hzero
  filter_upwards [h] with u hu
  simp only [Pi.zero_apply] at hu
  linarith

/-- **For almost every `u ∈ (0, 1]` the densities `q ↦ h_q(u)` form a distribution function on
the rationals.** -/
lemma ae_isRatStieltjesPoint :
    ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)), IsRatStieltjesPoint hC.ratCdf u := by
  have h1 := ae_restrict_of_ae (s := Ioc (0 : ℝ) 1) hC.ae_ratCdf_mono
  have h2 : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)), ∀ q : ℚ, (q : ℝ) ≤ 0 →
      hC.ratCdf u q = 0 := by
    refine ae_restrict_of_ae (ae_all_iff.2 fun q => ?_)
    by_cases hq : (q : ℝ) ≤ 0
    · filter_upwards [hC.ratCdf_eq_zero_ae hq] with u hu _
      exact hu
    · exact ae_of_all _ fun u h => absurd h hq
  have h3 : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)), ∀ q : ℚ, 1 ≤ (q : ℝ) →
      hC.ratCdf u q = 1 := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : 1 ≤ (q : ℝ)
    · filter_upwards [hC.ratCdf_eq_one_ae hq] with u hu _
      exact hu
    · exact ae_of_all _ fun u h => absurd h hq
  have h4 := ae_all_iff.2 hC.ratCdf_iInf_ae
  filter_upwards [h1, h2, h3, h4] with u hm hz ho hi
  exact
    { mono := fun q r h => hm q r h
      tendsto_atTop_one := tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (1 : ℚ)] with q hq
        exact (ho q (by exact_mod_cast hq)).symm)
      tendsto_atBot_zero := tendsto_const_nhds.congr' (by
        filter_upwards [eventually_le_atBot (0 : ℚ)] with q hq
        exact (hz q (by exact_mod_cast hq)).symm)
      iInf_rat_gt_eq := hi }

/-! ### The measure -/

/-- The kernel `u ↦ κ_u` with distribution function `q ↦ h_q(u)` at almost every `u`. -/
noncomputable def kernel : Kernel ℝ ℝ where
  toFun u := (stieltjesOfMeasurableRat hC.ratCdf hC.measurable_ratCdf u).measure
  measurable' := measurable_measure_stieltjesOfMeasurableRat _

instance : IsMarkovKernel hC.kernel :=
  ⟨fun u => by simp only [kernel, Kernel.coe_mk]; infer_instance⟩

omit hC in
instance isProbabilityMeasure_uniform :
    IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by simp⟩

/-- The measure `U ⊗ κ`, with `U` uniform on `(0, 1]`. -/
noncomputable def copulaMeasure : Measure (ℝ × ℝ) := volume.restrict (Ioc (0 : ℝ) 1) ⊗ₘ hC.kernel

instance : IsProbabilityMeasure hC.copulaMeasure := by
  rw [copulaMeasure]; infer_instance

lemma copulaMeasure_Iic_rat {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (q : ℚ) :
    hC.copulaMeasure (Iic u ×ˢ Iic (q : ℝ)) = ENNReal.ofReal (ext (C := C) u q) := by
  rw [copulaMeasure, Measure.compProd_apply_prod measurableSet_Iic measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have hae : ∀ᵐ a ∂(volume.restrict (Iic u ∩ Ioc (0 : ℝ) 1)),
      hC.kernel a (Iic (q : ℝ)) = ENNReal.ofReal (hC.ratCdf a q) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right
      hC.ae_isRatStieltjesPoint] with a ha
    simp only [kernel, Kernel.coe_mk]
    rw [measure_stieltjesOfMeasurableRat_Iic, stieltjesOfMeasurableRat_eq,
      toRatCDF_of_isRatStieltjesPoint ha]
  have hset : Iic u ∩ Ioc (0 : ℝ) 1 = Ioc 0 u := by
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hu.2⟩
  rw [lintegral_congr_ae hae, hC.setLIntegral_ratCdf, hset, hC.leftMeasure_Ioc,
    hC.ext_zero_left _ le_rfl, sub_zero]

/-- **The joint distribution function of `U ⊗ κ` is `D`** on `[0, 1] × ℝ`. -/
lemma copulaMeasure_real_Iic {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    hC.copulaMeasure.real (Iic u ×ˢ Iic v) = ext (C := C) u v := by
  have hq : ∀ q : ℚ, hC.copulaMeasure.real (Iic u ×ˢ Iic (q : ℝ)) = ext (C := C) u q :=
    fun q => by
      rw [measureReal_def, hC.copulaMeasure_Iic_rat hu, ENNReal.toReal_ofReal (hC.ext_nonneg _ _)]
  have hmono : ∀ {a b : ℝ}, a ≤ b → hC.copulaMeasure.real (Iic u ×ˢ Iic a) ≤
      hC.copulaMeasure.real (Iic u ×ˢ Iic b) := fun h =>
    measureReal_mono (prod_mono le_rfl (Iic_subset_Iic.2 h))
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
    (le_of_forall_pos_lt_add fun ε hε => ?_)
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show v < v + ε by linarith)
    have h1 := hmono hq1.le
    have h2 := (hC.ext_sub_right u hq1.le).2
    rw [hq] at h1
    linarith
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show v - ε < v by linarith)
    have h1 := hmono hq2.le
    have h2 := (hC.ext_sub_right u hq2.le).2
    rw [hq] at h1
    linarith

omit hC in
lemma volume_Ioo_real_Iic (v : ℝ) :
    (volume.restrict (Ioo (0 : ℝ) 1)).real (Iic v) = unitClamp v := by
  have hset : Iic v ∩ Ioo (0 : ℝ) 1 = Iic (unitClamp v) ∩ Ioo 0 1 := by
    ext t
    simp only [mem_inter_iff, mem_Iic]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(IsCopulaLaw.le_clamp_iff h2).2 h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(IsCopulaLaw.le_clamp_iff h2).1 h1, h2⟩
  rw [measureReal_restrict_apply measurableSet_Iic, hset,
    ← measureReal_restrict_apply measurableSet_Iic]
  exact uniform_real_Iic (unitClamp_mem v)

/-- **`U ⊗ κ` is a copula law.** -/
theorem isCopulaLaw_copulaMeasure : IsCopulaLaw hC.copulaMeasure := by
  have hU : volume.restrict (Ioo (0 : ℝ) 1) = volume.restrict (Ioc 0 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [hU]
    exact Measure.fst_compProd _ _
  · refine Measure.ext_of_Iic _ _ fun v => ?_
    have hfin : (volume.restrict (Ioo (0 : ℝ) 1)) (Iic v) ≠ ∞ := measure_ne_top _ _
    rw [Measure.map_apply measurable_snd measurableSet_Iic,
      ← ENNReal.ofReal_toReal hfin, ← measureReal_def, volume_Ioo_real_Iic]
    have hpre : Prod.snd ⁻¹' Iic v = (univ : Set ℝ) ×ˢ Iic v := by
      ext p; simp
    have huniv : hC.copulaMeasure (univ ×ˢ Iic v) = hC.copulaMeasure (Iic 1 ×ˢ Iic v) := by
      rw [copulaMeasure, Measure.compProd_apply_prod MeasurableSet.univ measurableSet_Iic,
        Measure.compProd_apply_prod measurableSet_Iic measurableSet_Iic, Measure.restrict_univ,
        Measure.restrict_eq_self_of_ae_mem (s := Iic (1 : ℝ))]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      exact ha.2
    rw [hpre, huniv, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
      hC.copulaMeasure_real_Iic ⟨zero_le_one, le_rfl⟩, hC.ext_one_left _ le_rfl]

end IsCopulaFunction

/-- **A grounded, `2`-increasing function with uniform margins on `[0, 1]²` is a copula**: it is
the joint distribution function of a probability measure with uniform margins on `[0, 1]²`
(Nelsen 2006; Sklar 1959). -/
theorem isCopula_of_isCopulaFunction {C : ℝ → ℝ → ℝ} (hC : IsCopulaFunction C) : IsCopula C :=
  ⟨hC.copulaMeasure, hC.isCopulaLaw_copulaMeasure, fun u hu v hv => by
    rw [jointCdf, hC.copulaMeasure_real_Iic hu, IsCopulaFunction.ext_def,
      IsCopulaFunction.unitClamp_of_mem hu, IsCopulaFunction.unitClamp_of_mem hv]⟩

/-- **The copulas are exactly the grounded, `2`-increasing functions with uniform margins.** -/
theorem isCopula_iff_isCopulaFunction {C : ℝ → ℝ → ℝ} : IsCopula C ↔ IsCopulaFunction C := by
  refine ⟨fun hC => ⟨fun v hv => hC.apply_zero_left hv, fun u hu => hC.apply_zero_right hu,
    fun v hv => hC.apply_one_left hv, fun u hu => hC.apply_one_right hu,
    fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ hu hv => ?_⟩, isCopula_of_isCopulaFunction⟩
  have := hC.volume_nonneg hu₁ hu₂ hv₁ hv₂ hu hv
  linarith

/-- **Example**: `C(u, v) = u v` is grounded, `2`-increasing and has uniform margins, so it is a
copula; a copula law with this joint distribution function gives `(1/4, 3/4] × (1/2, 1]` the mass
`(3/4 - 1/4)(1 - 1/2) = 1/4`. -/
theorem product_copula_rectangle :
    IsCopulaFunction (fun u v => u * v) ∧
      ∃ ν : Measure (ℝ × ℝ), IsCopulaLaw ν ∧
        ν.real (Ioc (1 / 4 : ℝ) (3 / 4) ×ˢ Ioc (1 / 2 : ℝ) 1) = 1 / 4 := by
  have hC : IsCopulaFunction (fun u v : ℝ => u * v) :=
    { zero_left := fun v _ => zero_mul v
      zero_right := fun u _ => mul_zero u
      one_left := fun v _ => one_mul v
      one_right := fun u _ => mul_one u
      volume_nonneg := fun u₁ _ u₂ _ v₁ _ v₂ _ hu hv => by
        have := mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 hv)
        linarith }
  refine ⟨hC, ?_⟩
  obtain ⟨ν, hν, h⟩ := isCopula_of_isCopulaFunction hC
  have := hν.isFiniteMeasure
  refine ⟨ν, hν, ?_⟩
  have m : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ∈ Icc (0 : ℝ) 1 := fun x h0 h1 => ⟨h0, h1⟩
  rw [← jointCdf_rectangle ν (by norm_num) (by norm_num),
    ← h _ (m _ (by norm_num) (by norm_num)) _ (m _ (by norm_num) (by norm_num)),
    ← h _ (m _ (by norm_num) (by norm_num)) _ (m _ (by norm_num) (by norm_num)),
    ← h _ (m _ (by norm_num) (by norm_num)) _ (m _ (by norm_num) (by norm_num)),
    ← h _ (m _ (by norm_num) (by norm_num)) _ (m _ (by norm_num) (by norm_num))]
  norm_num

end PopulationAdjustment

end CausalInference
