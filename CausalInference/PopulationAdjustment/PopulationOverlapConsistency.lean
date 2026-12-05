/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.PopulationOverlapFraction
public import CausalInference.PopulationAdjustment.PopulationOverlapSampleSize
public import CausalInference.Estimation.LawOfLargeNumbers

/-!
# Consistency of the true propensity overlap fraction

## Main definitions

* `OverlapDensityPair.sampleFraction` forms the ratio from the two empirical weight moments.

## Main results

* `OverlapDensityPair.sample_fraction_eq_ess_div` identifies the ratio with sample effective size
  divided by pooled sample size when some weight is nonzero.
* `OverlapDensityPair.tendsto_sample_fraction_ae` proves almost sure convergence.

## References

* S. J. Perren, H. Pedder, N. J. Welton and D. M. Phillippo (2026),
  *Bridging disconnected networks and single-arm studies with multilevel network meta-regression*,
  arXiv:2612.04089.
-/

@[expose] public section

namespace CausalInference.PopulationAdjustment.OverlapDensityPair

open MeasureTheory ProbabilityTheory Filter Topology

variable {X Ω : Type*} [MeasurableSpace X] {ρ : Measure X}
  (d : OverlapDensityPair ρ)

/-- The observed fraction is zero when no weighted observation exists. Otherwise it is
the squared empirical mean of the weight divided by the empirical second moment. -/
noncomputable def sampleFraction (O : ℕ → Ω → Bool × X) (n : ℕ) (ω : Ω) : ℝ :=
  if sampleMean (fun z => d.weight z ^ 2) O n ω = 0 then 0
  else sampleMean d.weight O n ω ^ 2 / sampleMean (fun z => d.weight z ^ 2) O n ω

/-- A nonempty sample with some nonzero weight has fraction equal to its effective sample size
divided by the combined sample size. -/
theorem sample_fraction_eq_ess_div (O : ℕ → Ω → Bool × X) {n : ℕ} (hn : 0 < n) (ω : Ω)
    (hw : ∃ i : Fin n, d.weight (O i ω) ≠ 0) :
    d.sampleFraction O n ω = overlapSampleESS (n := n) (fun i => (O i ω).1)
      (fun i => offsetStudyPropensity (d.density true (O i ω).2) (d.density false (O i ω).2)) /
      n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsq : 0 < ∑ i : Fin n, d.weight (O i ω) ^ 2 := sum_sq_pos_iff.2 hw
  simp only [sampleFraction, sampleMean, Finset.sum_range]
  rw [ite_eq_right (mul_ne_zero (inv_ne_zero hn') hsq.ne')]
  unfold overlapSampleESS ess
  change ((n : ℝ)⁻¹ * ∑ i : Fin n, d.weight (O i ω)) ^ 2 /
    ((n : ℝ)⁻¹ * ∑ i : Fin n, d.weight (O i ω) ^ 2) =
      (∑ i : Fin n, d.weight (O i ω)) ^ 2 / (∑ i : Fin n, d.weight (O i ω) ^ 2) / n
  field_simp

private theorem sample_fraction_as_ratio (O : ℕ → Ω → Bool × X) (n : ℕ) (ω : Ω) :
    d.sampleFraction O n ω =
      sampleMean d.weight O n ω ^ 2 / sampleMean (fun z => d.weight z ^ 2) O n ω := by
  unfold sampleFraction
  split_ifs with h
  · rw [h, div_zero]
  · rfl

variable [MeasurableSpace Ω]

/-- For independent identically distributed labeled observations from the pooled law,
the fraction using the true offset propensity converges almost surely to the population fraction.
If the second moment is zero, every weight vanishes almost surely. -/
theorem tendsto_sample_fraction_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {O : ℕ → Ω → Bool × X} (hO : IsIIDSample O P) {p : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1) (hLaw : HasLaw (O 0) (d.pooledLaw p) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => d.sampleFraction O n ω) atTop (𝓝 (d.fraction p)) := by
  let g := fun z => d.weight z ^ 2
  have := d.isProbabilityMeasure_pooledLaw hp hq
  have hg : Measurable g := d.measurable_weight.pow_const 2
  have hig : Integrable g (d.pooledLaw p) :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (d.weight_mem z).1 (d.weight_mem z).2 2).trans_eq (one_pow _))
  by_cases hzero : (∫ z, g z ∂d.pooledLaw p) = 0
  · have hz : d.weight =ᵐ[d.pooledLaw p] 0 := by
      have hv := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg (d.weight z))
        hig).1 hzero
      filter_upwards [hv] with z hz
      exact (pow_eq_zero_iff two_ne_zero).1 hz
    have hm : d.weight =ᵐ[P.map (O 0)] 0 := hLaw.map_eq ▸ hz
    filter_upwards [hO.ae_forall hm] with ω hω
    have hlim : d.fraction p = 0 := ite_eq_left hzero
    rw [hlim, show (fun n => d.sampleFraction O n ω) = (fun _ : ℕ => 0) by
      funext n
      simp [d.sample_fraction_as_ratio, sampleMean, hω]]
    exact tendsto_const_nhds
  · have hiw : Integrable d.weight (d.pooledLaw p) :=
      Integrable.of_bound d.measurable_weight.aestronglyMeasurable 1 (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (d.weight_mem z).1]
        exact (d.weight_mem z).2)
    have h₁ := hO.tendsto_ae_smul_sum d.measurable_weight (hLaw.integrable_comp hiw)
    have h₂ := hO.tendsto_ae_smul_sum hg (hLaw.integrable_comp hig)
    have hi₁ : (∫ ω, d.weight (O 0 ω) ∂P) = ∫ z, d.weight z ∂d.pooledLaw p :=
      hLaw.integral_comp hiw.aestronglyMeasurable
    have hi₂ : (∫ ω, g (O 0 ω) ∂P) = ∫ z, g z ∂d.pooledLaw p :=
      hLaw.integral_comp hig.aestronglyMeasurable
    rw [hi₁] at h₁
    rw [hi₂] at h₂
    filter_upwards [h₁, h₂] with ω hω₁ hω₂
    have hratio := (hω₁.pow 2).div hω₂ hzero
    have hf : d.fraction p = PointTreatment.essFraction (d.pooledLaw p) d.weight :=
      ite_eq_right hzero
    rw [hf]
    convert hratio using 1
    · funext n
      simp only [d.sample_fraction_as_ratio, sampleMean, Pi.div_apply, smul_eq_mul, g]
    · rfl

end CausalInference.PopulationAdjustment.OverlapDensityPair

