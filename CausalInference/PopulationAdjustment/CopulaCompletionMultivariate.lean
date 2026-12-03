/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.Copula

/-!
# Copulas in dimension `d` and the Fréchet-Hoeffding bounds

A `d`-dimensional copula law is a probability measure on `ℝ^ι`, `d = card ι`, whose margins are
uniform on `(0, 1)` (`IsCopulaLawPi`), and a `d`-copula is a function that agrees on `[0, 1]^d`
with the joint distribution function of such a law (`IsCopulaPi`; Sklar 1959, Nelsen 2006).

* **Fréchet-Hoeffding bounds**: `max(∑ᵢ uᵢ - d + 1, 0) ≤ C(u) ≤ min_i uᵢ` on `[0, 1]^d`
  (`IsCopulaLawPi.jointCdfPi_le`, `IsCopulaLawPi.le_jointCdfPi`, `IsCopulaPi.le_apply`,
  `IsCopulaPi.apply_le`, `IsCopulaPi.apply_le_inf'`).
* **The lower bound is not a copula for `d ≥ 3`** (`not_isCopulaPi_lowerFH`): under a copula law
  the three events `xᵢ ≤ 1/2` would have mass `1/2` each and pairwise intersections of mass
  `W(1/2, 1/2, 1, …, 1) = 0`, so their union would have mass `3/2`. For `d = 3` the box
  `[1/2, 1]³` has `W`-volume `-1/2` (`lowerFH_three_box_volume`).
* **The independence copula** `Π uᵢ` (`isCopulaLawPi_uniform`): at `u = (1/2, 1/2, 1/2)` the bounds
  read `0 ≤ 1/8 ≤ 1/2` (`uniform_three_bounds`).

## References

* M. Fréchet (1951), *Sur les tableaux de corrélation dont les marges sont données*, Annales de
  l'Université de Lyon, Section A, Series 3, 14, 53-77.
* W. Hoeffding (1940), *Masstabinvariante Korrelationstheorie*, Schriften des Mathematischen
  Instituts und des Instituts für Angewandte Mathematik der Universität Berlin 5, 181-233.
* R. B. Nelsen (2006), *An Introduction to Copulas*, second edition, Springer.
* A. Sklar (1959), *Fonctions de répartition à n dimensions et leurs marges*, Publications de
  l'Institut de Statistique de l'Université de Paris 8, 229-231.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace CausalInference

namespace PopulationAdjustment

variable {ι : Type*} [Fintype ι]

/-- A **`d`-dimensional copula law**: a probability measure on `ℝ^ι` whose margins are uniform on
`(0, 1)`. -/
structure IsCopulaLawPi (ν : Measure (ι → ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure ν
  map_eval : ∀ i, ν.map (fun x => x i) = volume.restrict (Ioo (0 : ℝ) 1)

/-- The joint distribution function `ν(x ≤ u)` of a measure on `ℝ^ι`. -/
noncomputable def jointCdfPi (ν : Measure (ι → ℝ)) (u : ι → ℝ) : ℝ :=
  ν.real (Set.pi univ fun i => Iic (u i))

/-- A **`d`-copula**: a function that agrees on `[0, 1]^ι` with the joint distribution function of
a `d`-dimensional copula law. -/
def IsCopulaPi (C : (ι → ℝ) → ℝ) : Prop :=
  ∃ ν : Measure (ι → ℝ), IsCopulaLawPi ν ∧
    ∀ u ∈ Set.pi univ fun _ : ι => Icc (0 : ℝ) 1, C u = jointCdfPi ν u

/-- The **lower Fréchet-Hoeffding function** `W(u) = max(∑ᵢ uᵢ - d + 1, 0)`. -/
noncomputable def lowerFH (u : ι → ℝ) : ℝ := max (∑ i, u i - Fintype.card ι + 1) 0

omit [Fintype ι] in
lemma measurableSet_pi_Iic [Countable ι] (u : ι → ℝ) :
    MeasurableSet (Set.pi univ fun i => Iic (u i)) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Iic

namespace IsCopulaLawPi

variable {ν : Measure (ι → ℝ)} (hν : IsCopulaLawPi ν)
include hν

omit [Fintype ι] in
lemma real_coord (i : ι) {s : Set ℝ} (hs : MeasurableSet s) :
    ν.real {x | x i ∈ s} = (volume.restrict (Ioo (0 : ℝ) 1)).real s := by
  rw [← hν.map_eval i, map_measureReal_apply (measurable_pi_apply i) hs]
  rfl

omit [Fintype ι] in
lemma real_coord_Iic (i : ι) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ν.real {x | x i ≤ u} = u := by
  have := hν.real_coord i (measurableSet_Iic (a := u))
  simp only [mem_Iic] at this
  rw [this, uniform_real_Iic hu]

omit [Fintype ι] in
/-- **The upper Fréchet-Hoeffding bound**: `ν(x ≤ u) ≤ uᵢ` for every `i`, so
`ν(x ≤ u) ≤ min_i uᵢ`. -/
theorem jointCdfPi_le {u : ι → ℝ} (hu : u ∈ Set.pi univ fun _ : ι => Icc (0 : ℝ) 1) (i : ι) :
    jointCdfPi ν u ≤ u i := by
  have := hν.isProbabilityMeasure
  rw [jointCdfPi, ← hν.real_coord_Iic i (hu i (mem_univ i))]
  exact measureReal_mono fun x hx => hx i (mem_univ i)

/-- **The lower Fréchet-Hoeffding bound**: `∑ᵢ uᵢ - d + 1 ≤ ν(x ≤ u)`. -/
theorem le_jointCdfPi {u : ι → ℝ} (hu : u ∈ Set.pi univ fun _ : ι => Icc (0 : ℝ) 1) :
    ∑ i, u i - Fintype.card ι + 1 ≤ jointCdfPi ν u := by
  have := hν.isProbabilityMeasure
  have hcompl : (Set.pi univ fun i => Iic (u i))ᶜ = ⋃ i, {x : ι → ℝ | x i ≤ u i}ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_pi, mem_univ, true_implies, mem_Iic, mem_iUnion,
      mem_ofPred_eq, not_forall]
  have hle := measureReal_iUnion_fintype_le (μ := ν) fun i => {x : ι → ℝ | x i ≤ u i}ᶜ
  rw [← hcompl, probReal_compl_eq_one_sub (measurableSet_pi_Iic u)] at hle
  have hi : ∀ i, ν.real {x : ι → ℝ | x i ≤ u i}ᶜ = 1 - u i := fun i => by
    rw [probReal_compl_eq_one_sub (measurableSet_le (measurable_pi_apply i) measurable_const),
      hν.real_coord_Iic i (hu i (mem_univ i))]
  simp only [hi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hle
  rw [jointCdfPi]
  linarith

/-- The two sided bound `W(u) ≤ ν(x ≤ u)`. -/
theorem lowerFH_le_jointCdfPi {u : ι → ℝ}
    (hu : u ∈ Set.pi univ fun _ : ι => Icc (0 : ℝ) 1) : lowerFH u ≤ jointCdfPi ν u :=
  max_le (hν.le_jointCdfPi hu) measureReal_nonneg

end IsCopulaLawPi

namespace IsCopulaPi

variable {C : (ι → ℝ) → ℝ} (hC : IsCopulaPi C)
include hC

omit [Fintype ι] in
/-- **Upper Fréchet-Hoeffding bound for a `d`-copula**: `C(u) ≤ uᵢ` for every `i`. -/
theorem apply_le {u : ι → ℝ} (hu : u ∈ Set.pi univ fun _ : ι => Icc (0 : ℝ) 1) (i : ι) :
    C u ≤ u i := by
  obtain ⟨ν, hν, h⟩ := hC
  rw [h u hu]
  exact hν.jointCdfPi_le hu i

/-- **Upper Fréchet-Hoeffding bound for a `d`-copula**, with the minimum:
`C(u) ≤ min_i uᵢ`. -/
theorem apply_le_inf' [Nonempty ι] {u : ι → ℝ}
    (hu : u ∈ Set.pi univ fun _ : ι => Icc (0 : ℝ) 1) :
    C u ≤ Finset.univ.inf' Finset.univ_nonempty u :=
  Finset.le_inf' _ _ fun i _ => hC.apply_le hu i

/-- **Lower Fréchet-Hoeffding bound for a `d`-copula**: `max(∑ᵢ uᵢ - d + 1, 0) ≤ C(u)`. -/
theorem le_apply {u : ι → ℝ} (hu : u ∈ Set.pi univ fun _ : ι => Icc (0 : ℝ) 1) :
    lowerFH u ≤ C u := by
  obtain ⟨ν, hν, h⟩ := hC
  rw [h u hu]
  exact hν.lowerFH_le_jointCdfPi hu

end IsCopulaPi

/-- **For `d ≥ 3` the lower Fréchet-Hoeffding function is not a `d`-copula.** -/
theorem not_isCopulaPi_lowerFH (hd : 3 ≤ Fintype.card ι) : ¬ IsCopulaPi (lowerFH (ι := ι)) := by
  classical
  rintro ⟨ν, hν, h⟩
  have := hν.isProbabilityMeasure
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := ι) (by simpa using hd)
  set A : Fin 3 → Set (ι → ℝ) := fun a => {x | x (e a) ≤ 1 / 2}
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hA : ∀ a, ν.real (A a) = 1 / 2 := fun a => hν.real_coord_Iic (e a) hhalf
  have hAm : ∀ a, MeasurableSet (A a) := fun a =>
    measurableSet_le (measurable_pi_apply _) measurable_const
  -- coordinates are below `1` almost surely
  have hlt : ∀ᵐ x ∂ν, ∀ k, x k ≤ 1 := by
    refine ae_all_iff.2 fun k => ?_
    have h0 : ν {x | x k ≤ 1}ᶜ = 0 := by
      have hm : MeasurableSet {x : ι → ℝ | x k ≤ 1} :=
        measurableSet_le (measurable_pi_apply k) measurable_const
      rw [prob_compl_eq_one_sub hm, ← ofReal_measureReal (measure_ne_top _ _),
        hν.real_coord_Iic k ⟨zero_le_one, le_rfl⟩]
      simp
    exact measure_eq_zero_iff_ae_notMem.1 h0 |>.mono fun x hx => by simpa using hx
  -- pairwise intersections are null
  have hinter : ∀ a b, a ≠ b → ν.real (A a ∩ A b) = 0 := by
    intro a b hab
    have heab : e a ≠ e b := e.injective.ne hab
    set u : ι → ℝ := fun k => if k = e a ∨ k = e b then 1 / 2 else 1
    have hu : u ∈ Set.pi univ fun _ : ι => Icc (0 : ℝ) 1 := fun k _ => by
      simp only [u]; split_ifs <;> norm_num
    have hsum : ∑ k, u k = Fintype.card ι - 1 := by
      have : ∀ k, u k = 1 - (if k = e a then 1 / 2 else 0) - (if k = e b then 1 / 2 else 0) :=
        fun k => by
          simp only [u]
          by_cases ha : k = e a
          · subst ha; norm_num [heab]
          · by_cases hb : k = e b
            · subst hb; norm_num [ha]
            · simp [ha, hb]
      simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      ring
    have hW : jointCdfPi ν u = 0 := by
      rw [← h u hu, lowerFH, hsum]
      norm_num
    refine le_antisymm ?_ measureReal_nonneg
    rw [← hW, jointCdfPi, measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hlt] with x hx hxA
    intro k _
    simp only [mem_Iic, u]
    split_ifs with hk
    · rcases hk with rfl | rfl
      · exact hxA.1
      · exact hxA.2
    · exact hx k
  -- the union of the three events
  have h01 : ν.real (A 0 ∪ A 1) = 1 := by
    have := measureReal_union_add_inter (μ := ν) (s := A 0) (hAm 1)
    rw [hinter 0 1 (by decide), hA, hA] at this
    linarith
  have h012 : ν.real ((A 0 ∪ A 1) ∪ A 2) = 3 / 2 := by
    have := measureReal_union_add_inter (μ := ν) (s := A 0 ∪ A 1) (hAm 2)
    have hi : ν.real ((A 0 ∪ A 1) ∩ A 2) = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      rw [union_inter_distrib_right]
      refine (measureReal_union_le _ _).trans ?_
      rw [hinter 0 2 (by decide), hinter 1 2 (by decide)]
      norm_num
    rw [hi, h01, hA] at this
    linarith
  have : ν.real ((A 0 ∪ A 1) ∪ A 2) ≤ 1 := measureReal_le_one
  linarith

/-- **A box of negative `W`-volume for `d = 3`**: the `W`-volume of `[1/2, 1]³` is `-1/2`. -/
theorem lowerFH_three_box_volume :
    lowerFH (ι := Fin 3) ![1, 1, 1] - lowerFH ![1 / 2, 1, 1] - lowerFH ![1, 1 / 2, 1] -
        lowerFH ![1, 1, 1 / 2] + lowerFH ![1 / 2, 1 / 2, 1] + lowerFH ![1 / 2, 1, 1 / 2] +
        lowerFH ![1, 1 / 2, 1 / 2] - lowerFH ![1 / 2, 1 / 2, 1 / 2] = -1 / 2 := by
  simp only [lowerFH, Fin.sum_univ_three, Fintype.card_fin, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-! ### The independence copula -/

/-- **The product of uniform laws is a `d`-dimensional copula law.** -/
theorem isCopulaLawPi_uniform :
    IsCopulaLawPi (Measure.pi fun _ : ι => volume.restrict (Ioo (0 : ℝ) 1)) := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  refine ⟨inferInstance, fun i => ?_⟩
  exact (measurePreserving_eval (fun _ : ι => volume.restrict (Ioo (0 : ℝ) 1)) i).map_eq

lemma jointCdfPi_uniform {u : ι → ℝ} (hu : u ∈ Set.pi univ fun _ : ι => Icc (0 : ℝ) 1) :
    jointCdfPi (Measure.pi fun _ : ι => volume.restrict (Ioo (0 : ℝ) 1)) u = ∏ i, u i := by
  rw [jointCdfPi, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => by
    rw [← measureReal_def, uniform_real_Iic (hu i (mem_univ i))]

/-- **The bounds for the independence copula at `(1/2, 1/2, 1/2)`**: `0 ≤ 1/8 ≤ 1/2`, computed
from `jointCdfPi_uniform` and the Fréchet-Hoeffding bounds. -/
theorem uniform_three_bounds :
    let ν := Measure.pi fun _ : Fin 3 => volume.restrict (Ioo (0 : ℝ) 1)
    jointCdfPi ν (fun _ => 1 / 2) = 1 / 8 ∧ lowerFH (fun _ : Fin 3 => (1 / 2 : ℝ)) = 0 ∧
      lowerFH (fun _ : Fin 3 => (1 / 2 : ℝ)) ≤ jointCdfPi ν (fun _ => 1 / 2) ∧
      jointCdfPi ν (fun _ => 1 / 2) ≤ 1 / 2 := by
  intro ν
  have hu : (fun _ : Fin 3 => (1 / 2 : ℝ)) ∈ Set.pi univ fun _ : Fin 3 => Icc (0 : ℝ) 1 :=
    fun _ _ => ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, isCopulaLawPi_uniform.lowerFH_le_jointCdfPi hu,
    isCopulaLawPi_uniform.jointCdfPi_le hu 0⟩
  · rw [jointCdfPi_uniform hu]
    simp
    norm_num
  · simp only [lowerFH, Fin.sum_univ_three, Fintype.card_fin]
    norm_num

end PopulationAdjustment

end CausalInference
