/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.SimulatedCovariatesFittedLimitLaw
public import CausalInference.PopulationAdjustment.OutcomeModelFitNormalityExamples
public import CausalInference.PopulationAdjustment.WeightedNormalityWaldExamples

/-!
# The simulated comparison at the fitted surface in a finite model

The trial is the coin model of `OutcomeModelFitNormalityExamples`: three independent fair coins
`(c₀, c₁, c₂)`, response `1[c₀] + 1[c₁] + 1[c₂]`, fitted by least squares on the design
`(1, 1[c₀])`, with population coefficient `β* = (1, 1)` and sandwich `[[1, -1], [-1, 2]]`. The
covariates are simulated from `nortaLaw (corrMatrix (1/2)) (fun _ => fairCoin)`, fair coin margins
with a Gaussian copula, through i.i.d. `N(0, R)` draws independent of the trial sample, and the
simulated design row is `u(x) = (1, x₀)`.

* The simulated design mean is `ζ = (1, 1/2)` (`coinSimRow_mean`), the fit part is
  `ζᵀ V ζ = 1/2` (`coinSim_fitPart`), the simulation part is `Var(1 + x₀) = 1/4`
  (`coinSim_simulationPart`), and with as many draws as trial units (`ρ = 1`) the total variance
  is `3/4` (`coinSim_limitVariance`).
* `coinSim_tendstoInDistribution`: `√n (Ŝ_n - 3/2) ⇒ N(0, 3/4)`; every hypothesis of
  `tendstoInDistribution_simulated_leastSquaresFit` is verified.
* `coinSim_unanchored`: against an external aggregate reported exactly as `2` (its limit
  variance is `0`), the unanchored comparison satisfies
  `√n ((2 - Ŝ_n) - (2 - 3/2)) ⇒ N(0, 0 + 3/4)`; every hypothesis of
  `tendstoInDistribution_simulated_leastSquaresFit_unanchored` is verified.
* `coinSim_rescaled`: with `2n` draws (`ρ = 1/2`) the Monte Carlo error of the additive surface
  `x₀ + x₁`, whose simulated variance is `2/3`, satisfies `√n (Ŝ_n - 1) ⇒ N(0, 1/3)`; every
  hypothesis of `tendstoInDistribution_simulated_rescaled` is verified.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Filter Topology Matrix BiasAnalysis.Distributions
open scoped NNReal

/-- Integrals under the simulated law of the coins: a surface `f` on the four binary points has
simulated mean `f(0,0) + (f(1,0) - f(0,0))/2 + (f(0,1) - f(0,0))/2 + I(f)/3`. -/
theorem integral_simLaw_eq (f : (Fin 2 → ℝ) → ℝ) :
    ∫ x, f x ∂simLaw = f ![0, 0] + (f ![1, 0] - f ![0, 0]) / 2 + (f ![0, 1] - f ![0, 0]) / 2 +
      binaryInteraction f / 3 := by
  have hR := corrMatrix_posSemidef (ρ := 1 / 2) (by norm_num)
  rw [(integral_binary_expand ae_nortaLaw_half_binary f).2,
    integral_eval_nortaLaw_fairCoin hR (corrMatrix_diag _),
    integral_eval_nortaLaw_fairCoin hR (corrMatrix_diag _), integral_mul_nortaLaw_half]
  ring

/-- The simulated design row `u(x) = (1, x₀)`. -/
noncomputable def coinSimRow (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![1, x 0]

theorem measurable_coinSimRow (j : Fin 2) : Measurable fun x => coinSimRow x j := by
  fin_cases j
  · exact measurable_const
  · exact measurable_pi_apply 0

theorem memLp_coinSimRow (j : Fin 2) : MemLp (fun x => coinSimRow x j) 2 simLaw :=
  (memLp_two_iff_integrable_sq (measurable_coinSimRow j).aestronglyMeasurable).2
    (integrable_simLaw _)

/-- The simulated design mean is `ζ = (1, 1/2)`. -/
theorem coinSimRow_mean : (fun j => ∫ x, coinSimRow x j ∂simLaw) = ![1, 1 / 2] := by
  funext j
  rw [integral_simLaw_eq]
  fin_cases j <;> norm_num [coinSimRow, binaryInteraction]

/-- The simulated mean of the limit surface `u(x) ⬝ β* = 1 + x₀` is `3/2`. -/
theorem coinSimRow_center : ∫ x, coinSimRow x ⬝ᵥ ![1, 1] ∂simLaw = 3 / 2 := by
  rw [integral_simLaw_eq]
  norm_num [coinSimRow, binaryInteraction, dotProduct, Fin.sum_univ_two]

/-- **The fit part of the limit variance**: `ζᵀ V ζ = 1/2` for `ζ = (1, 1/2)` and the sandwich
`V = [[1, -1], [-1, 2]]` of the coins. -/
theorem coinSim_fitPart :
    (fun j => ∫ x, coinSimRow x j ∂simLaw) ⬝ᵥ leastSquaresSandwich
        (simSampleLaw.map (coinFitSample 0)) (fun o => coinFitDesign o.1) coinFitResponse *ᵥ
          (fun j => ∫ x, coinSimRow x j ∂simLaw) = 1 / 2 := by
  rw [map_coinFitSample, coinFit_leastSquaresSandwich, coinSimRow_mean]
  norm_num [dotProduct, mulVec, Fin.sum_univ_two]

/-- **The simulation part of the limit variance**: the simulated variance of the limit surface
`u(x) ⬝ β* = 1 + x₀` is `1/4`. -/
theorem coinSim_simulationPart :
    ∫ x, (coinSimRow x ⬝ᵥ projectionCoef (simSampleLaw.map (coinFitSample 0))
      (fun o => coinFitDesign o.1) coinFitResponse - ∫ y, coinSimRow y ⬝ᵥ projectionCoef
        (simSampleLaw.map (coinFitSample 0)) (fun o => coinFitDesign o.1) coinFitResponse
          ∂simLaw) ^ 2 ∂simLaw = 1 / 4 := by
  rw [map_coinFitSample, coinFit_projectionCoef, coinSimRow_center, integral_simLaw_eq]
  norm_num [coinSimRow, binaryInteraction, dotProduct, Fin.sum_univ_two]

/-- **The limit variance of the simulated comparison at the fitted surface** is
`1/2 + 1 · 1/4 = 3/4`, the fit part plus the simulation part with `ρ = 1`. -/
theorem coinSim_limitVariance :
    ((fun j => ∫ x, coinSimRow x j ∂simLaw) ⬝ᵥ leastSquaresSandwich
        (simSampleLaw.map (coinFitSample 0)) (fun o => coinFitDesign o.1) coinFitResponse *ᵥ
          fun j => ∫ x, coinSimRow x j ∂simLaw).toNNReal +
      (1 : ℝ).toNNReal * (∫ x, (coinSimRow x ⬝ᵥ projectionCoef
        (simSampleLaw.map (coinFitSample 0)) (fun o => coinFitDesign o.1) coinFitResponse -
          ∫ y, coinSimRow y ⬝ᵥ projectionCoef (simSampleLaw.map (coinFitSample 0))
            (fun o => coinFitDesign o.1) coinFitResponse ∂simLaw) ^ 2 ∂simLaw).toNNReal =
      3 / 4 := by
  rw [coinSim_fitPart, coinSim_simulationPart, Real.toNNReal_one, one_mul,
    ← Real.toNNReal_add (by norm_num) (by norm_num)]
  norm_num
  rw [Real.toNNReal_div (by norm_num)]
  norm_num

theorem coinSim_hypotheses :
    (∀ j, MemLp (fun o => coinFitDesign (o : Bool × Bool × Bool).1 j) 2
      (simSampleLaw.map (coinFitSample 0))) ∧
    (designGram (simSampleLaw.map (coinFitSample 0)) fun o => coinFitDesign o.1).PosDef ∧
    ∀ j, MemLp (fun o => coinFitDesign (o : Bool × Bool × Bool).1 j * (coinFitResponse o -
      coinFitDesign o.1 ⬝ᵥ projectionCoef (simSampleLaw.map (coinFitSample 0))
        (fun o => coinFitDesign o.1) coinFitResponse)) 2 (simSampleLaw.map (coinFitSample 0)) := by
  rw [map_coinFitSample]
  exact ⟨fun _ => MemLp.of_discrete, coinFit_posDef, fun _ => MemLp.of_discrete⟩

theorem tendsto_natCast_div_self :
    Tendsto (fun n : ℕ => (n : ℝ) / (n : ℕ)) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn =>
    (div_self (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn))).symm)

/-- **The simulated comparison at the fitted surface in the coin model.** With `n` simulated
covariate vectors, `√n (n⁻¹ ∑_{i < n} u(X'_i) ⬝ β̂_n - 3/2) ⇒ N(0, 3/4)`; every hypothesis of
`tendstoInDistribution_simulated_leastSquaresFit` is verified. -/
theorem coinSim_tendstoInDistribution :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      (sampleMean (fun x => coinSimRow x ⬝ᵥ leastSquaresFit (fun o => coinFitDesign o.1)
        coinFitResponse coinFitSample n ω) (fun i ω => nortaMap (fun _ => fairCoin) (simDraws i ω))
          n ω - 3 / 2)) atTop id (fun _ => simSampleLaw) (gaussianReal 0 (3 / 4)) := by
  have h := tendstoInDistribution_simulated_leastSquaresFit (r := coinFitResponse)
    (μ := fun _ => fairCoin) (m := fun n => n) (u := coinSimRow) isIIDSample_coinFitSample
    (fun _ => measurable_of_finite _) (measurable_of_finite _) coinSim_hypotheses.1
    coinSim_hypotheses.2.1 coinSim_hypotheses.2.2 isIIDSample_simDraws map_simDraws
    (indepFun_independentSamplesLaw _ _) tendsto_id tendsto_natCast_div_self
    measurable_coinSimRow memLp_coinSimRow (Y := id) (P' := gaussianReal 0 (3 / 4))
    (by rw [coinSim_limitVariance]; exact HasLaw.id)
  rwa [map_coinFitSample, coinFit_projectionCoef, coinSimRow_center] at h

/-- **The unanchored simulated comparison at the fitted surface in the coin model.** Against an
external aggregate reported exactly as `2`,
`√n ((2 - Ŝ_n) - (2 - 3/2)) ⇒ N(0, 0 + 3/4)`; every hypothesis of
`tendstoInDistribution_simulated_leastSquaresFit_unanchored` is verified. -/
theorem coinSim_unanchored :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      ((2 - sampleMean (fun x => coinSimRow x ⬝ᵥ leastSquaresFit (fun o => coinFitDesign o.1)
        coinFitResponse coinFitSample n ω) (fun i ω => nortaMap (fun _ => fairCoin) (simDraws i ω))
          n ω) - (2 - 3 / 2))) atTop id (fun _ => simSampleLaw) (gaussianReal 0 (0 + 3 / 4)) := by
  have h := tendstoInDistribution_simulated_leastSquaresFit_unanchored (r := coinFitResponse)
    (μ := fun _ => fairCoin) (m := fun n => n) (u := coinSimRow) isIIDSample_coinFitSample
    (fun _ => measurable_of_finite _) (measurable_of_finite _) coinSim_hypotheses.1
    coinSim_hypotheses.2.1 coinSim_hypotheses.2.2 isIIDSample_simDraws map_simDraws
    (indepFun_independentSamplesLaw _ _) tendsto_id tendsto_natCast_div_self
    measurable_coinSimRow memLp_coinSimRow coinSim_limitVariance (mb := fun _ _ => 2) (θb := 2)
    (tendstoInDistribution_sqrt_mul_sub_self 2) hasLaw_zero_gaussianReal
    (fun _ => indepFun_const_left _ _) (Y := id) HasLaw.id
  rwa [map_coinFitSample, coinFit_projectionCoef, coinSimRow_center] at h

/-- **The Monte Carlo error with twice as many draws.** With `2n` simulated covariate vectors,
`n / (2n) → 1/2`, and the additive surface `x₀ + x₁` of simulated mean `1` and simulated
variance `2/3`, `√n ((2n)⁻¹ ∑_{i < 2n} (X'_{i,0} + X'_{i,1}) - 1) ⇒ N(0, 1/3)`; every hypothesis
of `tendstoInDistribution_simulated_rescaled` is verified. -/
theorem coinSim_rescaled :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      (sampleMean (simOutcome false) (fun i ω => nortaMap (fun _ => fairCoin) (simDraws i ω))
        (2 * n) ω - 1)) atTop id (fun _ => simSampleLaw) (gaussianReal 0 (1 / 3)) := by
  have hm1 : ∫ x, simOutcome false x ∂simLaw = 1 := simExample_armMean.1
  have hv : (1 / 2 : ℝ).toNNReal *
      (∫ x, (simOutcome false x - ∫ y, simOutcome false y ∂simLaw) ^ 2 ∂simLaw).toNNReal =
        1 / 3 := by
    rw [hm1, integral_simLaw_eq]
    norm_num [simOutcome, binaryInteraction]
    rw [Real.toNNReal_div (by norm_num), Real.toNNReal_div (by norm_num)]
    norm_num
  have hm : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n two_pos) tendsto_id
  have hρ : Tendsto (fun n : ℕ => (n : ℝ) / ((2 * n : ℕ) : ℝ)) atTop (𝓝 (1 / 2)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn => by
      have : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
      push_cast
      field_simp)
  have h := tendstoInDistribution_simulated_rescaled (μ := fun _ => fairCoin) isIIDSample_simDraws
    map_simDraws (measurable_simOutcome false)
    ((memLp_two_iff_integrable_sq (measurable_simOutcome false).aestronglyMeasurable).2
      (integrable_simLaw _)) hm hρ
  rwa [hv, hm1] at h

end PopulationAdjustment

end CausalInference
