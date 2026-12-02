/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.DistributionsExamples

/-!
# Bivariate copulas

A **copula law** is a probability measure on `ℝ × ℝ` whose two margins are the uniform law on
`(0, 1)`; a **copula** is a function `C` of two real variables that agrees on the unit square
with the joint distribution function `(u, v) ↦ ν((-∞, u] × (-∞, v])` of a copula law `ν`. This is
the definition of Sklar (1959) and of Nelsen (2006), read through the
probability measure that a copula induces.

From the measure one reads off the classical properties: a copula is grounded,
`C(0, v) = C(u, 0) = 0`; it has uniform margins, `C(u, 1) = u` and `C(1, v) = v`; it is
`2`-increasing, the `C`-volume `C(u₂, v₂) - C(u₁, v₂) - C(u₂, v₁) + C(u₁, v₁)` of every rectangle
being the probability of that rectangle; and it is Lipschitz with constant `1` in each argument.
The Fréchet-Hoeffding bounds `max(u + v - 1, 0) ≤ C(u, v) ≤ min(u, v)` hold, and the two bounds
are themselves copulas, the laws of `(U, 1 - U)` and `(U, U)` for a uniform `U`; the independence
copula `u v` is the law of two independent uniforms.

## Main definitions

* `IsCopulaLaw ν`: `ν` is a probability measure on `ℝ × ℝ` with uniform margins on `(0, 1)`.
* `jointCdf ν x y = ν((-∞, x] × (-∞, y])`: the joint distribution function.
* `IsCopula C`: `C` agrees on `[0, 1]²` with the joint distribution function of a copula law.
* `reflectFst ν`: the law of `(1 - U, V)` for `(U, V) ∼ ν`.

## Main results

* `IsCopula.apply_zero_left`, `IsCopula.apply_zero_right` (grounded),
  `IsCopula.apply_one_right`, `IsCopula.apply_one_left` (uniform margins),
  `IsCopula.volume_nonneg` (`2`-increasing), `IsCopula.abs_sub_le_left`,
  `IsCopula.abs_sub_le_right`, `IsCopula.abs_sub_le` (Lipschitz), `IsCopula.continuousOn`.
* `IsCopula.le_min`, `IsCopula.le_apply`: the Fréchet-Hoeffding bounds.
* `isCopula_mul`, `isCopula_min`, `isCopula_max`: the independence copula and the two bounds
  are copulas.
* `ext_of_jointCdf`, `IsCopulaLaw.ext`: a finite measure on `ℝ × ℝ` is determined by its joint
  distribution function, a copula law by its values on the unit square.
* `IsCopulaLaw.mix`, `jointCdf_reflectFst`: mixtures and reflections of copula laws.

## References

* A. Sklar (1959), *Fonctions de répartition à n dimensions et leurs marges*, Publications de
  l'Institut de Statistique de l'Université de Paris 8, 229-231.
* W. Hoeffding (1940), *Masstabinvariante Korrelationstheorie*, Schriften des Mathematischen
  Instituts und des Instituts für Angewandte Mathematik der Universität Berlin 5, 181-233.
* M. Fréchet (1951), *Sur les tableaux de corrélation dont les marges sont données*, Annales de
  l'Université de Lyon, Section A, Series 3, 14, 53-77.
* R. B. Nelsen (2006), *An Introduction to Copulas*, second edition, Springer.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-! ### The joint distribution function -/

/-- The **joint distribution function** of a measure `ν` on `ℝ × ℝ`:
`(x, y) ↦ ν((-∞, x] × (-∞, y])`. -/
noncomputable def jointCdf (ν : Measure (ℝ × ℝ)) (x y : ℝ) : ℝ := ν.real (Iic x ×ˢ Iic y)

/-- **A finite measure on `ℝ × ℝ` is determined by its joint distribution function.** The
rectangles `(-∞, x] × (-∞, y]` form a π-system generating the Borel σ-algebra of `ℝ × ℝ`. -/
theorem ext_of_jointCdf {ν ν' : Measure (ℝ × ℝ)} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (h : ∀ x y, ν (Iic x ×ˢ Iic y) = ν' (Iic x ×ˢ Iic y)) : ν = ν' := by
  have hspan : IsCountablySpanning (range (Iic : ℝ → Set ℝ)) :=
    ⟨fun n => Iic (n : ℝ), fun n => mem_range_self _,
      eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_ge x)⟩
  have hgen : (inferInstance : MeasurableSpace (ℝ × ℝ)) =
      MeasurableSpace.generateFrom (image2 (· ×ˢ ·) (range Iic) (range Iic)) := by
    rw [← generateFrom_prod_eq hspan hspan, ← borel_eq_generateFrom_Iic ℝ,
      ← BorelSpace.measurable_eq]
  refine ext_of_generate_finite _ hgen (isPiSystem_Iic.prod isPiSystem_Iic) ?_ ?_
  · rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    exact h x y
  · have hU : (univ : Set (ℝ × ℝ)) = ⋃ n : ℕ, Iic (n : ℝ) ×ˢ Iic (n : ℝ) := by
      refine (eq_univ_of_forall fun p => mem_iUnion.2 ?_).symm
      obtain ⟨n, hn⟩ := exists_nat_ge (max p.1 p.2)
      exact ⟨n, (le_max_left _ _).trans hn, (le_max_right _ _).trans hn⟩
    have hmono : Monotone fun n : ℕ => Iic (n : ℝ) ×ˢ Iic (n : ℝ) := fun m n hmn =>
      prod_mono (Iic_subset_Iic.2 (Nat.cast_le.2 hmn)) (Iic_subset_Iic.2 (Nat.cast_le.2 hmn))
    rw [hU, hmono.measure_iUnion, hmono.measure_iUnion]
    simp only [h]

lemma measurableSet_Iic_prod_Iic (x y : ℝ) : MeasurableSet (Iic x ×ˢ Iic y) :=
  measurableSet_Iic.prod measurableSet_Iic

/-- Increments of the joint distribution function in the first argument:
`F(x₂, y) - F(x₁, y) = ν((x₁, x₂] × (-∞, y])` for `x₁ ≤ x₂`. -/
lemma jointCdf_sub_left (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] {x₁ x₂ : ℝ} (h : x₁ ≤ x₂)
    (t : Set ℝ) (ht : MeasurableSet t) :
    ν.real (Iic x₂ ×ˢ t) - ν.real (Iic x₁ ×ˢ t) = ν.real (Ioc x₁ x₂ ×ˢ t) := by
  rw [← Iic_union_Ioc_eq_Iic h, union_prod, measureReal_union _ (measurableSet_Ioc.prod ht)]
  · ring
  · exact disjoint_prod.2 (Or.inl (Iic_disjoint_Ioc le_rfl))

/-- Increments of the joint distribution function in the second argument. -/
lemma jointCdf_sub_right (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] {y₁ y₂ : ℝ} (h : y₁ ≤ y₂)
    (s : Set ℝ) (hs : MeasurableSet s) :
    ν.real (s ×ˢ Iic y₂) - ν.real (s ×ˢ Iic y₁) = ν.real (s ×ˢ Ioc y₁ y₂) := by
  rw [← Iic_union_Ioc_eq_Iic h, prod_union, measureReal_union _ (hs.prod measurableSet_Ioc)]
  · ring
  · exact disjoint_prod.2 (Or.inr (Iic_disjoint_Ioc le_rfl))

/-- **The `ν`-volume of a rectangle.** For `x₁ ≤ x₂` and `y₁ ≤ y₂`,
`F(x₂, y₂) - F(x₁, y₂) - F(x₂, y₁) + F(x₁, y₁) = ν((x₁, x₂] × (y₁, y₂])`. -/
theorem jointCdf_rectangle (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    jointCdf ν x₂ y₂ - jointCdf ν x₁ y₂ - jointCdf ν x₂ y₁ + jointCdf ν x₁ y₁ =
      ν.real (Ioc x₁ x₂ ×ˢ Ioc y₁ y₂) := by
  have h1 := jointCdf_sub_left ν hx (Iic y₂) measurableSet_Iic
  have h2 := jointCdf_sub_left ν hx (Iic y₁) measurableSet_Iic
  have h3 := jointCdf_sub_right ν hy (Ioc x₁ x₂) measurableSet_Ioc
  simp only [jointCdf]
  linarith

/-! ### Copula laws -/

/-- A **copula law**: a probability measure on `ℝ × ℝ` whose two margins are the uniform law on
`(0, 1)`. -/
structure IsCopulaLaw (ν : Measure (ℝ × ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure ν
  map_fst : ν.map Prod.fst = volume.restrict (Ioo (0 : ℝ) 1)
  map_snd : ν.map Prod.snd = volume.restrict (Ioo (0 : ℝ) 1)

/-- A **copula**: a function of two real variables that agrees on the unit square `[0, 1]²` with
the joint distribution function of a copula law (Sklar 1959; Nelsen 2006). -/
def IsCopula (C : ℝ → ℝ → ℝ) : Prop :=
  ∃ ν : Measure (ℝ × ℝ), IsCopulaLaw ν ∧
    ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, C u v = jointCdf ν u v

/-- The uniform law on `(0, 1)` gives `(-∞, u]` the mass `u` for `u ∈ [0, 1]`. -/
lemma uniform_real_Iic {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (volume.restrict (Ioo (0 : ℝ) 1)).real (Iic u) = u := by
  rw [measureReal_restrict_apply measurableSet_Iic]
  rcases hu.2.lt_or_eq with h | rfl
  · rw [show Iic u ∩ Ioo 0 1 = Ioc 0 u by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩]
    rw [Real.volume_real_Ioc_of_le hu.1, sub_zero]
  · rw [inter_eq_right.2 fun t (ht : t ∈ Ioo (0 : ℝ) 1) => (le_of_lt ht.2 : t ≤ 1),
      Real.volume_real_Ioo_of_le zero_le_one, sub_zero]

/-- The uniform law on `(0, 1)` gives `(a, b]` at most the mass `b - a`. -/
lemma uniform_real_Ioc_le (a b : ℝ) :
    (volume.restrict (Ioo (0 : ℝ) 1)).real (Ioc a b) ≤ max (b - a) 0 := by
  rw [measureReal_restrict_apply measurableSet_Ioc, ← Real.volume_real_Ioc]
  exact measureReal_mono inter_subset_left measure_Ioc_lt_top.ne

/-- The uniform law on `(0, 1)` has no atoms. -/
lemma uniform_singleton (a : ℝ) : volume.restrict (Ioo (0 : ℝ) 1) {a} = 0 := by
  rw [Measure.restrict_apply (measurableSet_singleton a)]
  exact measure_mono_null inter_subset_left Real.volume_singleton

namespace IsCopulaLaw

variable {ν : Measure (ℝ × ℝ)}

theorem isFiniteMeasure (hν : IsCopulaLaw ν) : IsFiniteMeasure ν := by
  have := hν.isProbabilityMeasure
  infer_instance

/-- The mass of a vertical strip `s × ℝ` is the uniform mass of `s`. -/
lemma measure_prod_univ (hν : IsCopulaLaw ν) {s : Set ℝ} (hs : MeasurableSet s) :
    ν (s ×ˢ univ) = volume.restrict (Ioo (0 : ℝ) 1) s := by
  rw [← hν.map_fst, Measure.map_apply measurable_fst hs, prod_univ]

/-- The mass of a horizontal strip `ℝ × t` is the uniform mass of `t`. -/
lemma measure_univ_prod (hν : IsCopulaLaw ν) {t : Set ℝ} (ht : MeasurableSet t) :
    ν (univ ×ˢ t) = volume.restrict (Ioo (0 : ℝ) 1) t := by
  rw [← hν.map_snd, Measure.map_apply measurable_snd ht, univ_prod]

/-- The probability of a vertical strip `s × ℝ` is the uniform probability of `s`. -/
lemma real_prod_univ (hν : IsCopulaLaw ν) {s : Set ℝ} (hs : MeasurableSet s) :
    ν.real (s ×ˢ univ) = (volume.restrict (Ioo (0 : ℝ) 1)).real s := by
  simp only [measureReal_def, hν.measure_prod_univ hs]

/-- The probability of a horizontal strip `ℝ × t` is the uniform probability of `t`. -/
lemma real_univ_prod (hν : IsCopulaLaw ν) {t : Set ℝ} (ht : MeasurableSet t) :
    ν.real (univ ×ˢ t) = (volume.restrict (Ioo (0 : ℝ) 1)).real t := by
  simp only [measureReal_def, hν.measure_univ_prod ht]

/-- Under a copula law both coordinates lie in `(0, 1)` almost surely. -/
lemma ae_mem_Ioo (hν : IsCopulaLaw ν) : ∀ᵐ p ∂ν, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ t ∂(ν.map Prod.fst), t ∈ Ioo (0 : ℝ) 1 := by
    rw [hν.map_fst]; exact ae_restrict_mem measurableSet_Ioo
  have h2 : ∀ᵐ t ∂(ν.map Prod.snd), t ∈ Ioo (0 : ℝ) 1 := by
    rw [hν.map_snd]; exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1,
    ae_of_ae_map measurable_snd.aemeasurable h2] with p hp1 hp2
  exact ⟨hp1, hp2⟩

/-- The clamp `max 0 (min u 1)` of `u` to `[0, 1]`. -/
lemma le_clamp_iff {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : t ≤ max 0 (min u 1) ↔ t ≤ u := by
  constructor
  · intro h
    rcases le_total u 1 with hu | hu
    · rcases le_total 0 u with h0 | h0
      · rwa [min_eq_left hu, max_eq_right h0] at h
      · rw [min_eq_left hu, max_eq_left h0] at h; linarith [ht.1]
    · linarith [ht.2, le_max_right 0 (min u 1), min_le_left u 1]
  · intro h
    exact le_max_of_le_right (le_min h ht.2.le)

/-- **The joint distribution function of a copula law is determined on the unit square**:
`F(u, v) = F(clamp u, clamp v)` with `clamp u = max 0 (min u 1)`. -/
theorem jointCdf_clamp (hν : IsCopulaLaw ν) (u v : ℝ) :
    jointCdf ν u v = jointCdf ν (max 0 (min u 1)) (max 0 (min v 1)) := by
  simp only [jointCdf, measureReal_def]
  congr 1
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hν.ae_mem_Ioo] with p hp
  simp only [mem_prod, mem_Iic, le_clamp_iff hp.1, le_clamp_iff hp.2]

/-- **A copula law is determined by its joint distribution function on the unit square.** -/
theorem ext {ν' : Measure (ℝ × ℝ)} (hν : IsCopulaLaw ν) (hν' : IsCopulaLaw ν')
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, jointCdf ν u v = jointCdf ν' u v) :
    ν = ν' := by
  have := hν.isFiniteMeasure
  have := hν'.isFiniteMeasure
  refine ext_of_jointCdf fun x y => ?_
  have hc : ∀ w : ℝ, max 0 (min w 1) ∈ Icc (0 : ℝ) 1 := fun w =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have := h _ (hc x) _ (hc y)
  rw [← hν.jointCdf_clamp, ← hν'.jointCdf_clamp] at this
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this

/-- `F(u, v) ≤ u`: the rectangle lies in the vertical strip. -/
lemma jointCdf_le_left (hν : IsCopulaLaw ν) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    jointCdf ν u v ≤ u := by
  have := hν.isFiniteMeasure
  calc jointCdf ν u v ≤ ν.real (Iic u ×ˢ univ) :=
        measureReal_mono (prod_mono le_rfl (subset_univ _))
    _ = u := by rw [hν.real_prod_univ measurableSet_Iic, uniform_real_Iic hu]

/-- `F(u, v) ≤ v`. -/
lemma jointCdf_le_right (hν : IsCopulaLaw ν) (u : ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    jointCdf ν u v ≤ v := by
  have := hν.isFiniteMeasure
  calc jointCdf ν u v ≤ ν.real (univ ×ˢ Iic v) :=
        measureReal_mono (prod_mono (subset_univ _) le_rfl)
    _ = v := by rw [hν.real_univ_prod measurableSet_Iic, uniform_real_Iic hv]

/-- The joint distribution function vanishes on the left edge: `F(0, v) = 0`. -/
lemma jointCdf_zero_left (hν : IsCopulaLaw ν) (v : ℝ) : jointCdf ν 0 v = 0 :=
  le_antisymm (hν.jointCdf_le_left ⟨le_rfl, zero_le_one⟩ v) measureReal_nonneg

/-- The joint distribution function vanishes on the bottom edge: `F(u, 0) = 0`. -/
lemma jointCdf_zero_right (hν : IsCopulaLaw ν) (u : ℝ) : jointCdf ν u 0 = 0 :=
  le_antisymm (hν.jointCdf_le_right u ⟨le_rfl, zero_le_one⟩) measureReal_nonneg

/-- The second margin of the joint distribution function: `F(u, 1) = u` on `[0, 1]`. -/
lemma jointCdf_one_right (hν : IsCopulaLaw ν) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    jointCdf ν u 1 = u := by
  rw [jointCdf, measureReal_congr (t := Iic u ×ˢ univ), hν.real_prod_univ measurableSet_Iic,
    uniform_real_Iic hu]
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [hν.ae_mem_Ioo] with p hp
  simp only [mem_prod, mem_Iic, mem_univ, and_true, hp.2.2.le]

/-- The first margin of the joint distribution function: `F(1, v) = v` on `[0, 1]`. -/
lemma jointCdf_one_left (hν : IsCopulaLaw ν) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    jointCdf ν 1 v = v := by
  rw [jointCdf, measureReal_congr (t := univ ×ˢ Iic v), hν.real_univ_prod measurableSet_Iic,
    uniform_real_Iic hv]
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [hν.ae_mem_Ioo] with p hp
  simp only [mem_prod, mem_Iic, mem_univ, true_and, hp.1.2.le]

/-- The increment in the first argument is between `0` and `u₂ - u₁`. -/
lemma jointCdf_sub_left_le (hν : IsCopulaLaw ν) {u₁ u₂ : ℝ} (h : u₁ ≤ u₂) (v : ℝ) :
    0 ≤ jointCdf ν u₂ v - jointCdf ν u₁ v ∧ jointCdf ν u₂ v - jointCdf ν u₁ v ≤ u₂ - u₁ := by
  have := hν.isFiniteMeasure
  rw [jointCdf, jointCdf, jointCdf_sub_left ν h _ measurableSet_Iic]
  refine ⟨measureReal_nonneg, ?_⟩
  calc ν.real (Ioc u₁ u₂ ×ˢ Iic v) ≤ ν.real (Ioc u₁ u₂ ×ˢ univ) :=
        measureReal_mono (prod_mono le_rfl (subset_univ _))
    _ ≤ max (u₂ - u₁) 0 := by
        rw [hν.real_prod_univ measurableSet_Ioc]
        exact uniform_real_Ioc_le _ _
    _ = u₂ - u₁ := max_eq_left (by linarith)

/-- The increment in the second argument is between `0` and `v₂ - v₁`. -/
lemma jointCdf_sub_right_le (hν : IsCopulaLaw ν) (u : ℝ) {v₁ v₂ : ℝ} (h : v₁ ≤ v₂) :
    0 ≤ jointCdf ν u v₂ - jointCdf ν u v₁ ∧ jointCdf ν u v₂ - jointCdf ν u v₁ ≤ v₂ - v₁ := by
  have := hν.isFiniteMeasure
  rw [jointCdf, jointCdf, jointCdf_sub_right ν h _ measurableSet_Iic]
  refine ⟨measureReal_nonneg, ?_⟩
  calc ν.real (Iic u ×ˢ Ioc v₁ v₂) ≤ ν.real (univ ×ˢ Ioc v₁ v₂) :=
        measureReal_mono (prod_mono (subset_univ _) le_rfl)
    _ ≤ max (v₂ - v₁) 0 := by
        rw [hν.real_univ_prod measurableSet_Ioc]
        exact uniform_real_Ioc_le _ _
    _ = v₂ - v₁ := max_eq_left (by linarith)

/-- The lower Fréchet-Hoeffding bound for a copula law: `u + v - 1 ≤ F(u, v)` on `[0, 1]²`. -/
lemma add_sub_one_le_jointCdf (hν : IsCopulaLaw ν) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : u + v - 1 ≤ jointCdf ν u v := by
  have := hν.isProbabilityMeasure
  have h := measureReal_union_add_inter (μ := ν) (s := Iic u ×ˢ univ)
    (MeasurableSet.univ.prod measurableSet_Iic : MeasurableSet (univ ×ˢ Iic v))
  have hi : (Iic u ×ˢ univ) ∩ (univ ×ˢ Iic v) = Iic u ×ˢ Iic v := by
    rw [prod_inter_prod, univ_inter, inter_univ]
  rw [hi, hν.real_prod_univ measurableSet_Iic, hν.real_univ_prod measurableSet_Iic,
    uniform_real_Iic hu, uniform_real_Iic hv] at h
  have h1 : ν.real ((Iic u ×ˢ univ) ∪ (univ ×ˢ Iic v)) ≤ 1 := measureReal_le_one
  rw [jointCdf]
  linarith

end IsCopulaLaw
/-! ### Properties of copulas -/

namespace IsCopula

variable {C : ℝ → ℝ → ℝ}

lemma zero_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

lemma one_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- **A copula is grounded** in its first argument: `C(0, v) = 0`. -/
theorem apply_zero_left (hC : IsCopula C) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : C 0 v = 0 := by
  obtain ⟨ν, hν, h⟩ := hC
  rw [h 0 zero_mem v hv, hν.jointCdf_zero_left]

/-- **A copula is grounded** in its second argument: `C(u, 0) = 0`. -/
theorem apply_zero_right (hC : IsCopula C) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : C u 0 = 0 := by
  obtain ⟨ν, hν, h⟩ := hC
  rw [h u hu 0 zero_mem, hν.jointCdf_zero_right]

/-- **Uniform margins**: `C(u, 1) = u`. -/
theorem apply_one_right (hC : IsCopula C) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : C u 1 = u := by
  obtain ⟨ν, hν, h⟩ := hC
  rw [h u hu 1 one_mem, hν.jointCdf_one_right hu]

/-- **Uniform margins**: `C(1, v) = v`. -/
theorem apply_one_left (hC : IsCopula C) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : C 1 v = v := by
  obtain ⟨ν, hν, h⟩ := hC
  rw [h 1 one_mem v hv, hν.jointCdf_one_left hv]

/-- **A copula is `2`-increasing**: for `u₁ ≤ u₂`, `v₁ ≤ v₂` in `[0, 1]` the `C`-volume
`C(u₂, v₂) - C(u₁, v₂) - C(u₂, v₁) + C(u₁, v₁)` of the rectangle is the probability of
`(u₁, u₂] × (v₁, v₂]` under the copula law, hence nonnegative. -/
theorem volume_nonneg (hC : IsCopula C) {u₁ u₂ v₁ v₂ : ℝ} (hu₁ : u₁ ∈ Icc (0 : ℝ) 1)
    (hu₂ : u₂ ∈ Icc (0 : ℝ) 1) (hv₁ : v₁ ∈ Icc (0 : ℝ) 1) (hv₂ : v₂ ∈ Icc (0 : ℝ) 1)
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) : 0 ≤ C u₂ v₂ - C u₁ v₂ - C u₂ v₁ + C u₁ v₁ := by
  obtain ⟨ν, hν, h⟩ := hC
  have := hν.isFiniteMeasure
  rw [h _ hu₂ _ hv₂, h _ hu₁ _ hv₂, h _ hu₂ _ hv₁, h _ hu₁ _ hv₁, jointCdf_rectangle ν hu hv]
  exact measureReal_nonneg

/-- **Lipschitz in the first argument**: `|C(u, v) - C(u', v)| ≤ |u - u'|` on `[0, 1]²`. -/
theorem abs_sub_le_left (hC : IsCopula C) {u u' v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hu' : u' ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) : |C u v - C u' v| ≤ |u - u'| := by
  obtain ⟨ν, hν, h⟩ := hC
  rw [h u hu v hv, h u' hu' v hv]
  rcases le_total u' u with h1 | h1
  · obtain ⟨a, b⟩ := hν.jointCdf_sub_left_le h1 v
    rw [abs_of_nonneg a, abs_of_nonneg (by linarith)]; exact b
  · obtain ⟨a, b⟩ := hν.jointCdf_sub_left_le h1 v
    rw [abs_sub_comm, abs_of_nonneg a, abs_sub_comm, abs_of_nonneg (by linarith)]; exact b

/-- **Lipschitz in the second argument**: `|C(u, v) - C(u, v')| ≤ |v - v'|` on `[0, 1]²`. -/
theorem abs_sub_le_right (hC : IsCopula C) {u v v' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (hv' : v' ∈ Icc (0 : ℝ) 1) : |C u v - C u v'| ≤ |v - v'| := by
  obtain ⟨ν, hν, h⟩ := hC
  rw [h u hu v hv, h u hu v' hv']
  rcases le_total v' v with h1 | h1
  · obtain ⟨a, b⟩ := hν.jointCdf_sub_right_le u h1
    rw [abs_of_nonneg a, abs_of_nonneg (by linarith)]; exact b
  · obtain ⟨a, b⟩ := hν.jointCdf_sub_right_le u h1
    rw [abs_sub_comm, abs_of_nonneg a, abs_sub_comm, abs_of_nonneg (by linarith)]; exact b

/-- **A copula is Lipschitz**: `|C(u, v) - C(u', v')| ≤ |u - u'| + |v - v'|` on `[0, 1]²`. -/
theorem abs_sub_le (hC : IsCopula C) {u u' v v' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hu' : u' ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hv' : v' ∈ Icc (0 : ℝ) 1) :
    |C u v - C u' v'| ≤ |u - u'| + |v - v'| :=
  calc |C u v - C u' v'| = |(C u v - C u' v) + (C u' v - C u' v')| := by ring_nf
    _ ≤ |C u v - C u' v| + |C u' v - C u' v'| := abs_add_le _ _
    _ ≤ |u - u'| + |v - v'| :=
        add_le_add (hC.abs_sub_le_left hu hu' hv) (hC.abs_sub_le_right hu' hv hv')

/-- **A copula is continuous on the unit square.** -/
theorem continuousOn (hC : IsCopula C) :
    ContinuousOn (Function.uncurry C) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := 2) fun p hp q hq => ?_).continuousOn
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  rw [Real.dist_eq]
  calc |C p.1 p.2 - C q.1 q.2| ≤ |p.1 - q.1| + |p.2 - q.2| := hC.abs_sub_le hp1 hq1 hp2 hq2
    _ ≤ dist p q + dist p q := by
        rw [← Real.dist_eq, ← Real.dist_eq, Prod.dist_eq]
        exact add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = (2 : NNReal) * dist p q := by push_cast; ring

/-- **The upper Fréchet-Hoeffding bound**: `C(u, v) ≤ min(u, v)` on `[0, 1]²`. -/
theorem le_min (hC : IsCopula C) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    C u v ≤ min u v := by
  obtain ⟨ν, hν, h⟩ := hC
  rw [h u hu v hv]
  exact _root_.le_min (hν.jointCdf_le_left hu v) (hν.jointCdf_le_right u hv)

/-- **The lower Fréchet-Hoeffding bound**: `max(u + v - 1, 0) ≤ C(u, v)` on `[0, 1]²`. -/
theorem le_apply (hC : IsCopula C) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    max (u + v - 1) 0 ≤ C u v := by
  obtain ⟨ν, hν, h⟩ := hC
  rw [h u hu v hv]
  exact max_le (hν.add_sub_one_le_jointCdf hu hv) measureReal_nonneg

/-- A copula takes values in `[0, 1]` on the unit square. -/
theorem mem_Icc (hC : IsCopula C) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    C u v ∈ Icc (0 : ℝ) 1 :=
  ⟨(le_max_right _ _).trans (hC.le_apply hu hv), (hC.le_min hu hv).trans
    ((min_le_left _ _).trans hu.2)⟩

/-- A copula is nondecreasing in each argument on the unit square. -/
theorem mono (hC : IsCopula C) {u u' v v' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hu' : u' ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hv' : v' ∈ Icc (0 : ℝ) 1)
    (huu : u ≤ u') (hvv : v ≤ v') : C u v ≤ C u' v' := by
  obtain ⟨ν, hν, h⟩ := hC
  rw [h u hu v hv, h u' hu' v' hv']
  linarith [(hν.jointCdf_sub_left_le huu v).1, (hν.jointCdf_sub_right_le u' hvv).1]

end IsCopula

/-! ### The independence copula and the Fréchet-Hoeffding bounds as copulas -/

/-- The map `t ↦ 1 - t` preserves the uniform law on `(0, 1)`. -/
theorem map_one_sub_uniform :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (fun t => 1 - t) = volume.restrict (Ioo (0 : ℝ) 1) := by
  have h := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage
    (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  have hpre : (fun t : ℝ => 1 - t) ⁻¹' Ioo 0 1 = Ioo 0 1 := by
    ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
  rw [hpre] at h
  exact h.map_eq

/-- The uniform law on `(0, 1)` gives `(a, b]` the mass `b - a` for `0 ≤ a ≤ b ≤ 1`. -/
lemma uniform_real_Ioc {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    (volume.restrict (Ioo (0 : ℝ) 1)).real (Ioc a b) = b - a := by
  have h := measureReal_union (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (Iic_disjoint_Ioc (a := a) (b := a) (c := b) le_rfl) measurableSet_Ioc
  rw [Iic_union_Ioc_eq_Iic hab, uniform_real_Iic hb, uniform_real_Iic ha] at h
  linarith

/-- **The independence copula law**: two independent uniforms on `(0, 1)`. -/
theorem isCopulaLaw_prod :
    IsCopulaLaw ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) where
  isProbabilityMeasure := inferInstance
  map_fst := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  map_snd := by rw [Measure.map_snd_prod, measure_univ, one_smul]

/-- The joint distribution function of two independent uniforms is `u v` on `[0, 1]²`. -/
theorem jointCdf_prod {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    jointCdf ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) u v =
      u * v := by
  rw [jointCdf, measureReal_prod_prod, uniform_real_Iic hu, uniform_real_Iic hv]

/-- **The independence copula** `Π(u, v) = u v` is a copula. -/
theorem isCopula_mul : IsCopula fun u v => u * v :=
  ⟨_, isCopulaLaw_prod, fun _ hu _ hv => (jointCdf_prod hu hv).symm⟩

/-- **The comonotone copula law**: the law of `(U, U)` for `U` uniform on `(0, 1)`. -/
theorem isCopulaLaw_diag :
    IsCopulaLaw ((volume.restrict (Ioo (0 : ℝ) 1)).map fun t => (t, t)) where
  isProbabilityMeasure := inferInstance
  map_fst := by
    rw [Measure.map_map measurable_fst (by fun_prop)]
    exact Measure.map_id
  map_snd := by
    rw [Measure.map_map measurable_snd (by fun_prop)]
    exact Measure.map_id

/-- The joint distribution function of `(U, U)` is `min(u, v)` on `[0, 1]²`. -/
theorem jointCdf_diag {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    jointCdf ((volume.restrict (Ioo (0 : ℝ) 1)).map fun t => (t, t)) u v = min u v := by
  rw [jointCdf, map_measureReal_apply (by fun_prop) (measurableSet_Iic_prod_Iic u v)]
  have : (fun t : ℝ => (t, t)) ⁻¹' (Iic u ×ˢ Iic v) = Iic (min u v) := by
    ext t; simp
  rw [this, uniform_real_Iic ⟨le_min hu.1 hv.1, (min_le_left _ _).trans hu.2⟩]

/-- **The upper Fréchet-Hoeffding bound** `M(u, v) = min(u, v)` is a copula, the copula of a
comonotone pair. -/
theorem isCopula_min : IsCopula fun u v => min u v :=
  ⟨_, isCopulaLaw_diag, fun _ hu _ hv => (jointCdf_diag hu hv).symm⟩

/-- **The countermonotone copula law**: the law of `(U, 1 - U)` for `U` uniform on `(0, 1)`. -/
theorem isCopulaLaw_antidiag :
    IsCopulaLaw ((volume.restrict (Ioo (0 : ℝ) 1)).map fun t => (t, 1 - t)) where
  isProbabilityMeasure := inferInstance
  map_fst := by
    rw [Measure.map_map measurable_fst (by fun_prop)]
    exact Measure.map_id
  map_snd := by
    rw [Measure.map_map measurable_snd (by fun_prop)]
    exact map_one_sub_uniform

/-- The joint distribution function of `(U, 1 - U)` is `max(u + v - 1, 0)` on `[0, 1]²`. -/
theorem jointCdf_antidiag {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    jointCdf ((volume.restrict (Ioo (0 : ℝ) 1)).map fun t => (t, 1 - t)) u v =
      max (u + v - 1) 0 := by
  rw [jointCdf, map_measureReal_apply (by fun_prop) (measurableSet_Iic_prod_Iic u v)]
  have hpre : (fun t : ℝ => (t, 1 - t)) ⁻¹' (Iic u ×ˢ Iic v) = Icc (1 - v) u := by
    ext t; simp only [mem_preimage, mem_prod, mem_Iic, mem_Icc]; constructor <;>
      rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpre]
  rcases le_or_gt (1 - v) u with h | h
  · have hae : Icc (1 - v) u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] Ioc (1 - v) u := by
      refine (Ioc_ae_eq_Icc' ?_).symm
      exact uniform_singleton _
    rw [measureReal_congr hae, uniform_real_Ioc ⟨by linarith [hv.2], by linarith [hv.1]⟩ hu h,
      max_eq_left (by linarith)]
    ring
  · rw [Icc_eq_empty (not_le.2 h), measureReal_empty, max_eq_right (by linarith)]

/-- **The lower Fréchet-Hoeffding bound** `W(u, v) = max(u + v - 1, 0)` is a copula, the copula
of a countermonotone pair. -/
theorem isCopula_max : IsCopula fun u v => max (u + v - 1) 0 :=
  ⟨_, isCopulaLaw_antidiag, fun _ hu _ hv => (jointCdf_antidiag hu hv).symm⟩

/-! ### Mixtures and reflections -/

/-- **A mixture of copula laws is a copula law**: for `a ∈ [0, 1]`,
`a ν₁ + (1 - a) ν₂` has uniform margins. -/
theorem IsCopulaLaw.mix {ν₁ ν₂ : Measure (ℝ × ℝ)} (h₁ : IsCopulaLaw ν₁) (h₂ : IsCopulaLaw ν₂)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    IsCopulaLaw (ENNReal.ofReal a • ν₁ + ENNReal.ofReal (1 - a) • ν₂) := by
  have := h₁.isProbabilityMeasure
  have := h₂.isProbabilityMeasure
  have hsum : ENNReal.ofReal a + ENNReal.ofReal (1 - a) = 1 := by
    rw [← ENNReal.ofReal_add ha.1 (by linarith [ha.2])]; norm_num
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · simp [hsum]
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul, h₁.map_fst,
      h₂.map_fst, ← add_smul, hsum, one_smul]
    all_goals fun_prop
  · rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul, h₁.map_snd,
      h₂.map_snd, ← add_smul, hsum, one_smul]
    all_goals fun_prop

/-- The joint distribution function of a mixture is the mixture of the joint distribution
functions. -/
theorem jointCdf_mix (ν₁ ν₂ : Measure (ℝ × ℝ)) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (u v : ℝ) :
    jointCdf (ENNReal.ofReal a • ν₁ + ENNReal.ofReal (1 - a) • ν₂) u v =
      a * jointCdf ν₁ u v + (1 - a) * jointCdf ν₂ u v := by
  have hfin : ∀ (c : ℝ) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν],
      (ENNReal.ofReal c • ν) (Iic u ×ˢ Iic v) ≠ ∞ := fun c ν _ => by
    simp only [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [jointCdf, measureReal_add_apply (hfin a ν₁) (hfin (1 - a) ν₂), measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal ha.1,
    ENNReal.toReal_ofReal (by linarith [ha.2])]
  rfl

/-- **A mixture of copulas is a copula.** -/
theorem IsCopula.mix {C₁ C₂ : ℝ → ℝ → ℝ} (h₁ : IsCopula C₁) (h₂ : IsCopula C₂) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) : IsCopula fun u v => a * C₁ u v + (1 - a) * C₂ u v := by
  obtain ⟨ν₁, hν₁, e₁⟩ := h₁
  obtain ⟨ν₂, hν₂, e₂⟩ := h₂
  have := hν₁.isFiniteMeasure
  have := hν₂.isFiniteMeasure
  exact ⟨_, hν₁.mix hν₂ ha, fun u hu v hv => by
    rw [jointCdf_mix _ _ ha, ← e₁ u hu v hv, ← e₂ u hu v hv]⟩

/-- The law of `(1 - U, V)` for `(U, V) ∼ ν`. -/
noncomputable def reflectFst (ν : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  ν.map fun p => (1 - p.1, p.2)

lemma measurable_reflect : Measurable fun p : ℝ × ℝ => (1 - p.1, p.2) := by fun_prop

/-- **The reflection of a copula law is a copula law.** -/
theorem IsCopulaLaw.reflectFst {ν : Measure (ℝ × ℝ)} (hν : IsCopulaLaw ν) :
    IsCopulaLaw (reflectFst ν) := by
  have := hν.isProbabilityMeasure
  refine ⟨by rw [PopulationAdjustment.reflectFst]; infer_instance, ?_, ?_⟩
  · rw [PopulationAdjustment.reflectFst, Measure.map_map measurable_fst measurable_reflect]
    have : (Prod.fst ∘ fun p : ℝ × ℝ => (1 - p.1, p.2)) = (fun t => 1 - t) ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map (by fun_prop) measurable_fst, hν.map_fst, map_one_sub_uniform]
  · rw [PopulationAdjustment.reflectFst, Measure.map_map measurable_snd measurable_reflect]
    exact hν.map_snd

/-- Under a copula law the first coordinate has no atoms: `ν({a} × ℝ) = 0`. -/
lemma IsCopulaLaw.measure_singleton_prod {ν : Measure (ℝ × ℝ)} (hν : IsCopulaLaw ν) (a : ℝ)
    (t : Set ℝ) : ν ({a} ×ˢ t) = 0 :=
  measure_mono_null (prod_mono le_rfl (subset_univ t))
    (by rw [hν.measure_prod_univ (measurableSet_singleton a), uniform_singleton])

/-- **The joint distribution function of the reflected law**:
`F̂(u, v) = v - F(1 - u, v)` on `[0, 1]²`. -/
theorem jointCdf_reflectFst {ν : Measure (ℝ × ℝ)} (hν : IsCopulaLaw ν) {u v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : jointCdf (reflectFst ν) u v = v - jointCdf ν (1 - u) v := by
  have := hν.isFiniteMeasure
  rw [jointCdf, PopulationAdjustment.reflectFst,
    map_measureReal_apply measurable_reflect (measurableSet_Iic_prod_Iic u v)]
  have hpre : (fun p : ℝ × ℝ => (1 - p.1, p.2)) ⁻¹' (Iic u ×ˢ Iic v) = Ici (1 - u) ×ˢ Iic v := by
    ext p; simp only [mem_preimage, mem_prod, mem_Iic, mem_Ici]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  have hU := measureReal_union (μ := ν) (s₁ := Iio (1 - u) ×ˢ Iic v)
    (s₂ := Ici (1 - u) ×ˢ Iic v) (disjoint_prod.2 (Or.inl (Iio_disjoint_Ici le_rfl)))
    (measurableSet_Ici.prod measurableSet_Iic)
  rw [← union_prod, Iio_union_Ici, hν.real_univ_prod measurableSet_Iic, uniform_real_Iic hv] at hU
  have hae : Iio (1 - u) ×ˢ Iic v =ᵐ[ν] Iic (1 - u) ×ˢ Iic v := by
    have h0 := hν.measure_singleton_prod (1 - u) (Iic v)
    rw [← Iio_union_right (a := 1 - u), union_prod]
    exact (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 h0)).symm
  rw [hpre, jointCdf, ← measureReal_congr hae]
  linarith

/-- **The reflected copula** `Ĉ(u, v) = v - C(1 - u, v)` of a copula `C` is a copula: it is the
copula of `(1 - U, V)` for `(U, V)` with copula `C`. -/
theorem IsCopula.reflect {C : ℝ → ℝ → ℝ} (hC : IsCopula C) :
    IsCopula fun u v => v - C (1 - u) v := by
  obtain ⟨ν, hν, e⟩ := hC
  refine ⟨_, hν.reflectFst, fun u hu v hv => ?_⟩
  change v - C (1 - u) v = _
  rw [jointCdf_reflectFst hν hv, e (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ v hv]

end PopulationAdjustment

end CausalInference
