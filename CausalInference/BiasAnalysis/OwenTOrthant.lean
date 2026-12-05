/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.BiasAnalysis.OwenTProbability
public import CausalInference.PopulationAdjustment.SimulatedCovariatesAttenuation

/-!
# Equal thresholds for the bivariate normal law

## Main results

* `bivariateNormal_lower_owenT`: the equal-threshold lower orthant from Owen's T.
* `bivariateNormal_upper_owenT`: the corresponding reflected upper orthant.

## References

* D. B. Owen (1956), Tables for computing bivariate normal probabilities,
  Annals of Mathematical Statistics 27, 1075 to 1090.
-/

@[expose] public section

namespace CausalInference.BiasAnalysis

open MeasureTheory ProbabilityTheory Set Real Complex
open Distributions IndirectComparisonBias PopulationAdjustment
open scoped Real

private abbrev OwenPlane := EuclideanSpace ℝ (Fin 2)

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "slope" => fun r : ℝ => √((1 - r) / (1 + r))

private theorem owen_corr_sq_lt {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) : ρ ^ 2 < 1 := by
  have hp : 0 < (1 - ρ) * (1 + ρ) := mul_pos (by linarith [hρ.2]) (by linarith [hρ.1])
  linarith only [show (1 - ρ) * (1 + ρ) = 1 - ρ ^ 2 by ring, hp]

private theorem owen_slope_mul {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    √(1 - ρ ^ 2) * slope ρ = 1 - ρ := by
  have hn : 0 ≤ 1 - ρ := by linarith [hρ.2]
  have hd : 0 < 1 + ρ := by linarith [hρ.1]
  rw [← Real.sqrt_mul (sub_nonneg.2 (owen_corr_sq_lt hρ).le),
    show (1 - ρ ^ 2) * ((1 - ρ) / (1 + ρ)) = (1 - ρ) ^ 2 by field_simp; ring,
    Real.sqrt_sq hn]

private theorem owen_map_swap {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) :
    (bivariateNormal ρ).map (fun x : OwenPlane => !₂[x 1, x 0]) = bivariateNormal ρ := by
  have hm : Measurable (fun x : OwenPlane => !₂[x 1, x 0]) := by fun_prop
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have he (x : OwenPlane) :
      (inner ℝ !₂[x 1, x 0] t : ℝ) = inner ℝ x !₂[t 1, t 0] := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring_nf
  simp_rw [he]
  rw [← charFun_apply, charFun_bivariateNormal hρ, charFun_bivariateNormal hρ]
  congr 1
  simp
  ring_nf

private theorem owen_map_neg {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) :
    (bivariateNormal ρ).map (fun x : OwenPlane => -x) = bivariateNormal ρ := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map measurable_neg.aemeasurable (by fun_prop)]
  have he (x : OwenPlane) : (inner ℝ (-x) t : ℝ) = inner ℝ x (-t) := by simp
  simp_rw [he]
  rw [← charFun_apply, charFun_bivariateNormal hρ, charFun_bivariateNormal hρ]
  simp only [PiLp.neg_apply, neg_sq]
  congr 1
  ring_nf

private theorem owen_ae_off_diag {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    ∀ᵐ x ∂bivariateNormal ρ, x 0 ≠ x 1 := by
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (sub_pos.2 (owen_corr_sq_lt hρ))
  let a : ℝ := slope ρ
  have ha : √(1 - ρ ^ 2) * a = 1 - ρ := owen_slope_mul hρ
  rw [ae_iff]
  simp only [not_not]
  rw [bivariateNormal_eq_map (owen_corr_sq_lt hρ).le,
    Measure.map_apply (gaussPairMap _ _).measurable (measurableSet_eq_fun
      (by fun_prop) (by fun_prop))]
  have hpre : gaussPairMap ρ √(1 - ρ ^ 2) ⁻¹' {x | x 0 = x 1} =
      {p : ℝ × ℝ | p.2 = a * p.1} := by
    ext p
    simp only [mem_preimage, gaussPairMap_apply, mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    calc
      _ ↔ √(1 - ρ ^ 2) * p.2 = √(1 - ρ ^ 2) * (a * p.1) := by
        rw [← mul_assoc, ha]
        constructor <;> intro h <;> linarith
      _ ↔ _ := mul_left_cancel_iff_of_pos hs
  rw [hpre, Measure.prod_apply (measurableSet_eq_fun measurable_snd (by fun_prop))]
  have hsli (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = a * p.1} = {a * x} := rfl
  let := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  simp_rw [hsli, measure_singleton, lintegral_zero]

private theorem owen_measurable_coord (i : Fin 2) : Measurable fun x : OwenPlane => x i := by
  fun_prop

private theorem owen_lower_nonneg {ρ h : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (hh : 0 ≤ h) :
    (bivariateNormal ρ).real {x | x 0 ≤ h ∧ x 1 ≤ h} = Φ h - 2 * owenT h (slope ρ) := by
  let μ := bivariateNormal ρ
  let L : Set OwenPlane := {x | h < x 0 ∧ x 1 < x 0}
  let R : Set OwenPlane := {x | h < x 1 ∧ x 0 < x 1}
  let S : Set OwenPlane := {x | x 0 ≤ h ∧ x 1 ≤ h}
  have hL : MeasurableSet L := (measurableSet_lt measurable_const (owen_measurable_coord 0)).inter
    (measurableSet_lt (owen_measurable_coord 1) (owen_measurable_coord 0))
  have hR : MeasurableSet R := (measurableSet_lt measurable_const (owen_measurable_coord 1)).inter
    (measurableSet_lt (owen_measurable_coord 0) (owen_measurable_coord 1))
  have hS : MeasurableSet S := (measurableSet_le (owen_measurable_coord 0) measurable_const).inter
    (measurableSet_le (owen_measurable_coord 1) measurable_const)
  have hdisj : Disjoint L R := disjoint_left.2 fun _ hx hy => lt_asymm hx.2 hy.2
  have hcompl : Sᶜ =ᵐ[μ] L ∪ R := by
    filter_upwards [owen_ae_off_diag hρ] with x hx
    change (¬ (x 0 ≤ h ∧ x 1 ≤ h)) ↔ ((h < x 0 ∧ x 1 < x 0) ∨ (h < x 1 ∧ x 0 < x 1))
    simp only [not_and_or, not_le]
    constructor
    · intro hx'
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · exact Or.inr ⟨hx'.elim (fun hz => hz.trans hlt) id, hlt⟩
      · exact Or.inl ⟨hx'.elim id (fun hz => hz.trans hgt), hgt⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩)
      · exact Or.inl hz
      · exact Or.inr hz
  have hswap : μ.real R = μ.real L := by
    calc
      μ.real R = (μ.map (fun x : OwenPlane => !₂[x 1, x 0])).real L := by
        rw [map_measureReal_apply (by fun_prop) hL]
        congr 1
      _ = μ.real L := by
        unfold μ
        rw [owen_map_swap (owen_corr_sq_lt hρ).le]
  let a := slope ρ
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (sub_pos.2 (owen_corr_sq_lt hρ))
  have ha : 0 < a := Real.sqrt_pos.2 (div_pos (by linarith [hρ.2]) (by linarith [hρ.1]))
  have hsa : √(1 - ρ ^ 2) * a = 1 - ρ := owen_slope_mul hρ
  have hmap : μ.real L = stdNormalPair.real {p : ℝ × ℝ | h < p.1 ∧ p.2 < a * p.1} := by
    unfold μ
    rw [bivariateNormal_eq_map (owen_corr_sq_lt hρ).le,
      map_measureReal_apply (gaussPairMap _ _).measurable hL]
    congr 1
    ext p
    simp only [L, mem_preimage, gaussPairMap_apply, mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    refine and_congr_right fun _ => ?_
    calc
      _ ↔ √(1 - ρ ^ 2) * p.2 < √(1 - ρ ^ 2) * (a * p.1) := by
        rw [← mul_assoc, hsa]
        constructor <;> intro hy <;> linarith
      _ ↔ _ := mul_lt_mul_iff_of_pos_left hs
  let W : Set (ℝ × ℝ) := {p | h < p.1 ∧ 0 < p.2 ∧ p.2 < a * p.1}
  let B : Set (ℝ × ℝ) := Ioi h ×ˢ Iic 0
  have hB : MeasurableSet B := measurableSet_Ioi.prod measurableSet_Iic
  have hsplit : {p : ℝ × ℝ | h < p.1 ∧ p.2 < a * p.1} = W ∪ B := by
    ext p
    change (h < p.1 ∧ p.2 < a * p.1) ↔
      (h < p.1 ∧ 0 < p.2 ∧ p.2 < a * p.1) ∨ (h < p.1 ∧ p.2 ≤ 0)
    constructor
    · rintro ⟨hx, hy⟩
      exact (lt_or_ge 0 p.2).elim (fun hy0 => Or.inl ⟨hx, hy0, hy⟩)
        (fun hy0 => Or.inr ⟨hx, hy0⟩)
    · rintro (⟨hx, _, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨hx, hy⟩
      · exact ⟨hx, hy.trans_lt (mul_pos ha (hh.trans_lt hx))⟩
  have hw : stdNormalPair.real W = owenT h a := measureReal_stdNormalPair_wedge hh ha.le
  have hb : stdNormalPair.real B = (1 - Φ h) / 2 := by
    unfold B
    rw [stdNormalPair, measureReal_prod_prod, ← compl_Iic, probReal_compl_eq_one_sub
      measurableSet_Iic, ← cdf_eq_real, ← cdf_eq_real, cdf_stdNormal_zero]
    ring_nf
  have hWB : Disjoint W B :=
    disjoint_left.2 fun _ hx hy => (not_le_of_gt hx.2.1) hy.2
  have hleft : μ.real L = owenT h a + (1 - Φ h) / 2 := by
    rw [hmap, hsplit, measureReal_union hWB hB, hw, hb]
  have ht := (probReal_compl_eq_one_sub (μ := μ) hS).symm.trans
    ((measureReal_congr hcompl).trans (measureReal_union hdisj hR))
  change μ.real S = Φ h - 2 * owenT h a
  linarith

private theorem owen_upper_reflect {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (h : ℝ) :
    (bivariateNormal ρ).real {x | -h < x 0 ∧ -h < x 1} =
      (bivariateNormal ρ).real {x | x 0 ≤ h ∧ x 1 ≤ h} := by
  let μ := bivariateNormal ρ
  let U : Set OwenPlane := {x | -h < x 0 ∧ -h < x 1}
  let S : Set OwenPlane := {x | x 0 < h ∧ x 1 < h}
  let C : Set OwenPlane := {x | x 0 ≤ h ∧ x 1 ≤ h}
  have hS : MeasurableSet S := (measurableSet_lt (owen_measurable_coord 0) measurable_const).inter
    (measurableSet_lt (owen_measurable_coord 1) measurable_const)
  let := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hd : ∀ᵐ t ∂gaussianReal 0 1, t ≠ h := by
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton (μ := gaussianReal 0 1) h
  have hs := (measurePreserving_bivariateNormal_fst hρ).quasiMeasurePreserving.ae hd
  have ht := (measurePreserving_bivariateNormal_snd hρ).quasiMeasurePreserving.ae hd
  have hSC : S =ᵐ[μ] C := by
    filter_upwards [hs, ht] with x hx hy
    change (x 0 < h ∧ x 1 < h) ↔ (x 0 ≤ h ∧ x 1 ≤ h)
    exact ⟨fun hz => ⟨hz.1.le, hz.2.le⟩,
      fun hz => ⟨lt_of_le_of_ne hz.1 hx, lt_of_le_of_ne hz.2 hy⟩⟩
  change μ.real U = μ.real C
  calc
    _ = (μ.map (fun x : OwenPlane => -x)).real S := by
      rw [map_measureReal_apply measurable_neg hS]
      congr 1
      ext x
      simp only [U, S, mem_preimage, mem_ofPred_eq, PiLp.neg_apply]
      constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨by linarith, by linarith⟩
    _ = μ.real S := by
      unfold μ
      rw [owen_map_neg hρ]
    _ = _ := measureReal_congr hSC

private theorem owen_upper_inclusion_exclusion {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (h : ℝ) :
    (bivariateNormal ρ).real {x | h < x 0 ∧ h < x 1} =
      1 - 2 * Φ h + (bivariateNormal ρ).real {x | x 0 ≤ h ∧ x 1 ≤ h} := by
  let μ := bivariateNormal ρ
  let A := (fun x : OwenPlane => x 0) ⁻¹' Iic h
  let B := (fun x : OwenPlane => x 1) ⁻¹' Iic h
  have hA : MeasurableSet A := (owen_measurable_coord 0) measurableSet_Iic
  have hB : MeasurableSet B := (owen_measurable_coord 1) measurableSet_Iic
  have hmA : μ.real A = Φ h := by
    unfold μ A
    rw [← map_measureReal_apply (owen_measurable_coord 0) measurableSet_Iic,
      (measurePreserving_bivariateNormal_fst hρ).map_eq, ← cdf_eq_real]
  have hmB : μ.real B = Φ h := by
    unfold μ B
    rw [← map_measureReal_apply (owen_measurable_coord 1) measurableSet_Iic,
      (measurePreserving_bivariateNormal_snd hρ).map_eq, ← cdf_eq_real]
  have hsum := measureReal_union_add_inter (μ := μ) (s := A) hB
  rw [hmA, hmB] at hsum
  have hu : {x : OwenPlane | h < x 0 ∧ h < x 1} = (A ∪ B)ᶜ := by
    ext x
    simp [A, B]
  change μ.real {x | h < x 0 ∧ h < x 1} = 1 - 2 * Φ h + μ.real (A ∩ B)
  rw [hu, probReal_compl_eq_one_sub (hA.union hB)]
  linarith

/-- The standard bivariate normal probability that both coordinates are at most `h`. -/
theorem bivariateNormal_lower_owenT {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (h : ℝ) :
    (bivariateNormal ρ).real {x | x 0 ≤ h ∧ x 1 ≤ h} = Φ h - 2 * owenT h (slope ρ) := by
  rcases le_or_gt 0 h with hh | hh
  · exact owen_lower_nonneg hρ hh
  · have hr := (owen_corr_sq_lt hρ).le
    rw [← owen_upper_reflect hr, owen_upper_inclusion_exclusion hr,
      owen_lower_nonneg hρ (neg_nonneg.2 hh.le), owenT_neg_left, cdf_stdNormal_neg]
    ring_nf

/-- The standard bivariate normal probability that both coordinates exceed `-h`. -/
theorem bivariateNormal_upper_owenT {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (h : ℝ) :
    (bivariateNormal ρ).real {x | -h < x 0 ∧ -h < x 1} = Φ h - 2 * owenT h (slope ρ) := by
  rw [owen_upper_reflect (owen_corr_sq_lt hρ).le, bivariateNormal_lower_owenT hρ]

end CausalInference.BiasAnalysis
