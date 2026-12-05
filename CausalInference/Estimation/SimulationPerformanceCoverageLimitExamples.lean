/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.SimulationPerformanceCoverageLimit

/-!
# Fixed width coverage for constant and normal estimates

## Main results

* `fixedWidthCoverage_constant_model` gives expectation one with one replication and limiting
  coverage one under a point mass at three and half width one.
* `fixedWidthCoverage_normal_three` gives the exact moments for three normal replications with
  standardized half width one and residual correlation negative one half.

## References

* T. P. Morris, I. R. White and M. J. Crowther (2019), *Using simulation studies to evaluate
  statistical methods*, Statistics in Medicine 38, 2074 to 2102, Table 6.
-/

@[expose] public section

namespace CausalInference.SimulationPerformance

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-- For i.i.d. estimates equal to three and interval half width one, both the one replication
expectation and the limiting coverage are one. -/
theorem fixedWidthCoverage_constant_model :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (T : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsIIDSample T P ∧ (∀ i, HasLaw (T i) (Measure.dirac 3) P) ∧
      P[fixedWidthBiasElimCoverage 1 T 1] = 1 ∧
      Var[fixedWidthBiasElimCoverage 1 T 1; P] = 0 ∧
      Tendsto (fun n => P[fixedWidthBiasElimCoverage 1 T n]) atTop (𝓝 1) ∧
      IsConsistent (fixedWidthBiasElimCoverage 1 T) 1 P := by
  obtain ⟨Ω, _, P, T, hP, -, hT, hlaw⟩ := exists_isIIDSample (Measure.dirac (3 : ℝ))
  let := hP
  have hOne := fixedWidthBiasElimCoverage_one_moments (P := P) (T := T) (w := 1) (by norm_num)
  refine ⟨Ω, inferInstance, P, T, hP, hT, hlaw, ?_, hOne.2, ?_⟩
  · rw [integral_fixedWidthBiasElimCoverage hT 1 (n := 1) Nat.one_pos]
    have h : {ω | |fixedWidthCoverageResidual T 1 0 ω| ≤ 1} = univ := by
      ext ω
      simp [fixedWidthCoverageResidual, sampleMean]
    rw [h, probReal_univ]
  · have hm : P[T 0] = 3 := by
      rw [show T 0 = id ∘ T 0 from rfl,
        (hlaw 0).integral_comp measurable_id.aestronglyMeasurable, integral_dirac]
      rfl
    have hF : ContinuousAt (cdf (Measure.dirac (3 : ℝ))) 2 ∧
        ContinuousAt (cdf (Measure.dirac (3 : ℝ))) 4 := by
      constructor
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [Iio_mem_nhds (show (2 : ℝ) < 3 by norm_num)] with x hx
        rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
        simp [(not_le_of_gt (show x < 3 from hx))]
      · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
        filter_upwards [Ioi_mem_nhds (show (3 : ℝ) < 4 by norm_num)] with x hx
        rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
        simp [(show 3 ≤ x from (show 3 < x from hx).le)]
    have h2 : MemLp (T 0) 2 P :=
      (hlaw 0).memLp (memLp_dirac (by simp))
    have hlo : ContinuousAt (cdf (P.map (T 0))) (P[T 0] - 1) := by
      rw [(hlaw 0).map_eq, hm, show (3 : ℝ) - 1 = 2 by norm_num]
      exact hF.1
    have hup : ContinuousAt (cdf (P.map (T 0))) (P[T 0] + 1) := by
      rw [(hlaw 0).map_eq, hm, show (3 : ℝ) + 1 = 4 by norm_num]
      exact hF.2
    have h := fixedWidthBiasElimCoverage_limits hT 1 h2 hlo hup
    dsimp only at h
    rwa [(hlaw 0).map_eq, hm, show (3 : ℝ) - 1 = 2 by norm_num,
      show (3 : ℝ) + 1 = 4 by norm_num, measureReal_def, Measure.dirac_apply' _ measurableSet_Icc,
      Set.indicator_of_mem (show (3 : ℝ) ∈ Icc 2 4 by norm_num), Pi.one_apply,
      ENNReal.toReal_one] at h

/-- Three replications from `N(1, 4)` and half width `√(8/3)` give standardized half width
one, with pairwise residual correlation `-1/2`. -/
theorem fixedWidthCoverage_normal_three :
    let p := cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (-1)
    let p₂ := fixedWidthNormalOrthant (-1 / 2) 1 1 -
      fixedWidthNormalOrthant (-1 / 2) (-1) 1 - fixedWidthNormalOrthant (-1 / 2) 1 (-1) +
        fixedWidthNormalOrthant (-1 / 2) (-1) (-1)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (T : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsIIDSample T P ∧
      (∀ i, HasLaw (T i) (gaussianReal 1 (4 : ℝ).toNNReal) P) ∧
      P[fixedWidthBiasElimCoverage (√(8 / 3)) T 3] = p ∧
      Var[fixedWidthBiasElimCoverage (√(8 / 3)) T 3; P] =
        p * (1 - p) / 3 + 2 / 3 * (p₂ - p ^ 2) := by
  intro p p₂
  obtain ⟨Ω, _, P, T, hP, -, hT, hlaw⟩ := exists_isIIDSample (gaussianReal 1 (4 : ℝ).toNNReal)
  let := hP
  refine ⟨Ω, inferInstance, P, T, hP, hT, hlaw, ?_⟩
  have h := fixedWidthBiasElimCoverage_normal_moments (n := 3) (by norm_num) hT
    (s := 4) (by norm_num) (hlaw 0) (Real.sqrt_nonneg (8 / 3))
  dsimp only at h
  have ha : √(8 / 3 : ℝ) / √(4 * (1 - ((3 : ℕ) : ℝ)⁻¹)) = 1 := by
    rw [show (4 : ℝ) * (1 - ((3 : ℕ) : ℝ)⁻¹) = 8 / 3 by norm_num]
    exact div_self (by positivity)
  rw [ha] at h
  change _ = p ∧ Var[fixedWidthBiasElimCoverage (√(8 / 3)) T 3; P] =
    p * (1 - p) / 3 + 2 / 3 * (p₂ - p ^ 2)
  norm_num [p, p₂, neg_div] at h ⊢
  exact h

end CausalInference.SimulationPerformance
