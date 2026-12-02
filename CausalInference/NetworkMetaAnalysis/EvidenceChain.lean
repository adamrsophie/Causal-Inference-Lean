/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A chain of evidence with mixed comparisons

Three thrombolytic strategies (t-PA, SK, and conventional care CC) are linked to one-year
survival through reperfusion. Twelve binomial data points inform seven basic parameters: the
reperfusion probabilities `π_tPA, π_SK, π_CC` and the survival probabilities given reperfusion
or not, under thrombolysis (`π_{R,T}, π_{NR,T}`) or conventional care (`π_{R,CC}, π_{NR,CC}`).
The two arms of the 20-trials study report one-year survival, which the chain predicts as
`π_{R,T} π_SK + π_{NR,T} (1 - π_SK)` and `π_{R,CC} π_CC + π_{NR,CC} (1 - π_CC)` (Ades 2003,
Equations (2) to (4)).

## Main definitions

* `chainSurvival r a b = r a + (1 - r) b`; `ChainParams`; `chainData θ : Fin 12 → ℝ`, the
  binomial probabilities of the equal study effects model.
* `skccDifference θ`: the SK minus CC difference in one-year survival; `printedEq9 θ`: the
  expression printed as Equation (9).
* `expit`; `reSurvival`: the random study effects predictions, Equations (7) and (8).

## Main results

* `toReal_measure_eq_chainSurvival`: **the chain of evidence is the law of total probability**:
  `P(S) = P(R) P(S | R) + P(Rᶜ) P(S | Rᶜ)`.
* `chainData_injective`: the seven basic parameters are identified by the first ten data points.
* `mem_range_chainData_iff`: **consistency is direct = indirect**: a vector of twelve
  probabilities is produced by the model iff five equations hold, three equating repeated
  reperfusion parameters and two equating the direct 20-trials survival with its indirect chain
  prediction. Twelve data points, seven parameters, five constraints: `df = 12 - 7 = 5`.
* `chainSurvival_strictMono`: the predicted survival increases with reperfusion when
  reperfusion improves survival; `reSurvival_sk_gt_cc`: under the random study effects model a
  positive effect of SK on reperfusion and of reperfusion on survival give SK a higher
  predicted survival than CC in the 20-trials study.
* `naive_analysis`: the numbers of Section 2.1: pooled reperfusion `0.115` (CC) and `0.535` (SK),
  predicted survival `0.853` (CC; the paper's `0.852` multiplies the rounded `0.115`) and `0.903`
  (SK), observed `0.808` and `0.846`, predicted difference `0.051` and observed `0.038`.
* `printedEq9_ne`: **a correction to Equation (9)**: the printed expression uses the
  thrombolysis survival parameters for the CC arm and drops the bracket around the CC term; with
  every parameter `1/2` the true difference is `0` and the printed one is `1/2`.
  `skccDifference_instance`: the text says "subtracting (3) from (4)", which gives CC minus SK;
  with an SK minus CC difference of `1/4` it gives `-1/4`.

## References

* A. E. Ades, *A chain of evidence with mixed comparisons: models for multi-parameter synthesis
  and consistency of evidence*, Statistics in Medicine 22 (2003).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace CausalInference

namespace NetworkMetaAnalysis

namespace EvidenceChain

/-- Survival through the chain: reperfusion probability `r`, survival `a` if reperfused and
`b` if not. -/
def chainSurvival (r a b : ℝ) : ℝ := r * a + (1 - r) * b

/-- **The chain of evidence is the law of total probability.** For events `R` (reperfusion,
measurable) and `S` (survival) under a probability measure,
`P(S) = P(R) P(S | R) + (1 - P(R)) P(S | Rᶜ)`. -/
theorem toReal_measure_eq_chainSurvival {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {R : Set Ω} (hR : MeasurableSet R) (S : Set Ω) :
    (μ S).toReal = chainSurvival (μ R).toReal (μ[S | R]).toReal (μ[S | Rᶜ]).toReal := by
  have h := cond_add_cond_compl_eq (t := S) hR μ
  rw [prob_compl_eq_one_sub hR] at h
  have hR1 : μ R ≤ 1 := prob_le_one
  rw [← h, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hR1 ENNReal.one_ne_top, ENNReal.toReal_one,
    chainSurvival]
  ring

theorem chainSurvival_mem_Icc {r a b : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    chainSurvival r a b ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hr0, hr1⟩ := hr
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  unfold chainSurvival
  constructor <;> nlinarith [mul_nonneg hr0 ha0, mul_nonneg (sub_nonneg.2 hr1) hb0]

/-- When survival is higher with reperfusion, the predicted survival strictly increases with the
reperfusion probability. -/
theorem chainSurvival_strictMono {a b : ℝ} (hab : b < a) :
    StrictMono fun r => chainSurvival r a b := by
  intro r s hrs
  simp only [chainSurvival]
  nlinarith

/-- The seven basic parameters of the equal study effects model. -/
structure ChainParams where
  /-- Reperfusion with t-PA. -/
  tpa : ℝ
  /-- Reperfusion with SK. -/
  sk : ℝ
  /-- Reperfusion with conventional care. -/
  cc : ℝ
  /-- Survival if reperfused, under thrombolysis. -/
  rT : ℝ
  /-- Survival if not reperfused, under thrombolysis. -/
  nrT : ℝ
  /-- Survival if reperfused, under conventional care. -/
  rCC : ℝ
  /-- Survival if not reperfused, under conventional care. -/
  nrCC : ℝ

/-- The binomial probabilities of the twelve data points (Ades 2003, Equations (3), (4)). -/
noncomputable def chainData (θ : ChainParams) : Fin 12 → ℝ :=
  ![θ.tpa, θ.sk, θ.tpa, θ.cc, θ.sk, θ.cc, θ.rT, θ.nrT, θ.rCC, θ.nrCC,
    chainSurvival θ.sk θ.rT θ.nrT, chainSurvival θ.cc θ.rCC θ.nrCC]

/-- **Identification**: the parameters are determined by the data probabilities. -/
theorem chainData_injective : Function.Injective chainData := by
  intro θ θ' h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h3 := congrFun h 3
  have h6 := congrFun h 6
  have h7 := congrFun h 7
  have h8 := congrFun h 8
  have h9 := congrFun h 9
  simp only [chainData] at h0 h1 h3 h6 h7 h8 h9
  cases θ; cases θ'
  simp_all

/-- **Consistency: direct equals indirect.** Twelve probabilities come from the model iff
the three repeated reperfusion probabilities agree and the two 20-trials survival
probabilities equal their chain predictions. -/
theorem mem_range_chainData_iff (y : Fin 12 → ℝ) :
    y ∈ Set.range chainData ↔
      y 2 = y 0 ∧ y 4 = y 1 ∧ y 5 = y 3 ∧ y 10 = chainSurvival (y 1) (y 6) (y 7) ∧
        y 11 = chainSurvival (y 3) (y 8) (y 9) := by
  constructor
  · rintro ⟨θ, rfl⟩
    simp [chainData]
  · rintro ⟨h2, h4, h5, h10, h11⟩
    refine ⟨⟨y 0, y 1, y 3, y 6, y 7, y 8, y 9⟩, ?_⟩
    ext i
    fin_cases i <;> simp [chainData, h2, h4, h5, h10, h11]

/-- The predicted SK minus CC difference in one-year survival. -/
def skccDifference (θ : ChainParams) : ℝ :=
  chainSurvival θ.sk θ.rT θ.nrT - chainSurvival θ.cc θ.rCC θ.nrCC

/-- The expression printed as Equation (9). -/
def printedEq9 (θ : ChainParams) : ℝ :=
  θ.rT * θ.sk + θ.nrT * (1 - θ.sk) - θ.rT * θ.cc + θ.nrT * (1 - θ.cc)

/-- The difference is Equation (3) minus Equation (4). -/
theorem skccDifference_eq (θ : ChainParams) :
    skccDifference θ = chainData θ 10 - chainData θ 11 := by
  simp [skccDifference, chainData]

/-- **The printed Equation (9) is not the difference.** With every parameter `1/2` the two
arms are identical and the difference is `0`, while the printed expression is `1/2`. -/
theorem printedEq9_ne :
    skccDifference ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ = 0 ∧
      printedEq9 ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ = 1 / 2 := by
  simp only [skccDifference, printedEq9, chainSurvival]
  norm_num

/-- Equation (4) minus Equation (3) is the negative of the SK minus CC difference. -/
theorem skccDifference_sub_order (θ : ChainParams) :
    chainData θ 11 - chainData θ 10 = -skccDifference θ := by
  rw [skccDifference_eq]; ring

/-- With reperfusion `1` under SK and `0` under CC, survival `3/4` if reperfused and `1/2` if
not, the SK minus CC difference is `1/4`, and Equation (4) minus Equation (3) is `-1/4`. -/
theorem skccDifference_instance :
    skccDifference ⟨1, 1, 0, 3 / 4, 1 / 2, 3 / 4, 1 / 2⟩ = 1 / 4 ∧
      chainData ⟨1, 1, 0, 3 / 4, 1 / 2, 3 / 4, 1 / 2⟩ 11 -
        chainData ⟨1, 1, 0, 3 / 4, 1 / 2, 3 / 4, 1 / 2⟩ 10 = -(1 / 4) := by
  have h : skccDifference ⟨1, 1, 0, 3 / 4, 1 / 2, 3 / 4, 1 / 2⟩ = 1 / 4 := by
    simp only [skccDifference, chainSurvival]; norm_num
  exact ⟨h, by rw [skccDifference_sub_order, h]⟩

/-! ### Random study effects -/

/-- The inverse logit. -/
noncomputable def expit (x : ℝ) : ℝ := Real.exp x / (1 + Real.exp x)

theorem expit_strictMono : StrictMono expit := by
  intro x y hxy
  unfold expit
  have hx := Real.exp_pos x
  have hy := Real.exp_pos y
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.exp_lt_exp.2 hxy]

/-- The predicted survival of an arm of the 20-trials study (Equations (7) and (8)): baseline
log odds of reperfusion `μ` plus the treatment effect `δ`, baseline log odds of survival `η`
plus the reperfusion effect `β`. -/
noncomputable def reSurvival (μ δ η β : ℝ) : ℝ :=
  chainSurvival (expit (μ + δ)) (expit (η + β)) (expit η)

/-- **The SK arm survives better** when SK improves reperfusion (`δ_SK > 0`) and reperfusion
improves survival (`β > 0`). -/
theorem reSurvival_sk_gt_cc {μ δ η β : ℝ} (hδ : 0 < δ) (hβ : 0 < β) :
    reSurvival μ 0 η β < reSurvival μ δ η β :=
  chainSurvival_strictMono (expit_strictMono (by linarith))
    (expit_strictMono (by linarith))

/-! ### Instances -/

/-- **The naive analysis of Section 2.1**, recomputed. -/
theorem naive_analysis :
    (1 + 14 : ℝ) / (14 + 116) ∈ Set.Ioo 0.115 0.1155 ∧
      (44 + 93 : ℝ) / (122 + 134) ∈ Set.Ioo 0.535 0.5355 ∧
      chainSurvival ((1 + 14) / (14 + 116)) (14 / 14) (85 / 102) ∈ Set.Ioo 0.8525 0.853 ∧
      chainSurvival 0.115 (14 / 14) (85 / 102) = 0.8525 ∧
      chainSurvival ((44 + 93) / (122 + 134)) (88 / 93) (35 / 41) ∈ Set.Ioo 0.903 0.9035 ∧
      (2111 : ℝ) / 2612 ∈ Set.Ioo 0.808 0.8085 ∧ (2260 : ℝ) / 2672 ∈ Set.Ioo 0.8455 0.846 ∧
      chainSurvival ((44 + 93) / (122 + 134)) (88 / 93) (35 / 41) -
          chainSurvival ((1 + 14) / (14 + 116)) (14 / 14) (85 / 102) ∈ Set.Ioo 0.0505 0.051 ∧
      (2260 : ℝ) / 2672 - 2111 / 2612 ∈ Set.Ioo 0.0375 0.038 := by
  simp only [chainSurvival, Set.mem_Ioo]
  norm_num

theorem total_probability_instance :
    (Measure.dirac true {b : Bool | b = true}).toReal =
      chainSurvival (Measure.dirac true {true}).toReal
        ((Measure.dirac true)[{b : Bool | b = true} | {true}]).toReal
        ((Measure.dirac true)[{b : Bool | b = true} | {true}ᶜ]).toReal := by
  have : IsProbabilityMeasure (Measure.dirac true) := ⟨by simp⟩
  exact toReal_measure_eq_chainSurvival _ (MeasurableSet.singleton true) _

theorem chainSurvival_mem_instance :
    chainSurvival (137 / 256) (88 / 93) (35 / 41) ∈ Set.Icc (0 : ℝ) 1 :=
  chainSurvival_mem_Icc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩

theorem strictMono_instance :
    chainSurvival (15 / 130) (14 / 14) (85 / 102) <
      chainSurvival (137 / 256) (14 / 14) (85 / 102) :=
  chainSurvival_strictMono (by norm_num) (by norm_num)

theorem injective_instance {θ : ChainParams}
    (h : chainData θ = chainData ⟨0.6, 0.5, 0.1, 0.9, 0.8, 1, 0.8⟩) :
    θ = ⟨0.6, 0.5, 0.1, 0.9, 0.8, 1, 0.8⟩ :=
  chainData_injective h

/-- The observed proportions of the twelve data points are not exactly consistent:
`78/118 ≠ 25/33` for the two t-PA reperfusion proportions. -/
theorem observed_not_in_range :
    ![78 / 118, 44 / 122, 25 / 33, 1 / 14, 93 / 134, 14 / 116, 88 / 93, 35 / 41, 14 / 14,
      85 / 102, 2260 / 2672, 2111 / 2612] ∉ Set.range chainData := by
  rw [mem_range_chainData_iff]
  intro h
  have := h.1
  norm_num at this

theorem range_instance :
    chainData ⟨0.6, 0.5, 0.1, 0.9, 0.8, 1, 0.8⟩ ∈ Set.range chainData ∧
      chainData ⟨0.6, 0.5, 0.1, 0.9, 0.8, 1, 0.8⟩ 10 = 0.85 := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  simp [chainData, chainSurvival]
  norm_num

theorem reSurvival_instance : reSurvival 0 0 0 1 < reSurvival 0 1 0 1 :=
  reSurvival_sk_gt_cc one_pos one_pos

theorem expit_instance : expit 0 = 1 / 2 := by
  simp [expit]; norm_num

end EvidenceChain

end NetworkMetaAnalysis

end CausalInference
