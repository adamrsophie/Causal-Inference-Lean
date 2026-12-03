/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.BalancingWeightsChoice

/-!
# Worked examples for the choice of balancing weights

The scalar feature `x = (0, 1, 2)`.

* **Target `10/7`.** Entropy balancing gives `(1/7, 2/7, 4/7)` (the tilt `β = log 2`) with
  effective sample size `7/3`; the weights of largest effective sample size are the Lagrange
  weights `(5/42, 14/42, 23/42)` with effective sample size `294/125 > 7/3`.
* **Target `1/10`.** The Lagrange weights are `(47/60, 20/60, -7/60)`, with a negative weight, and
  the weights of largest effective sample size are not affine in the feature.
* **Several studies.** Pooling two copies, mixing two targets, and the variance of a mixture.

## Main results

* `balancingWeights_example`, `ess_entropyExample`, `essWeights_example`, `ess_essExample`,
  `ess_example_lt`, `klUniform_example`, `lagrangeWeights_example`.
* `lagrangeWeights_signed`, `essWeights_not_affine`.
* `ess_pooled_example`, `mix_example`, `mixture_variance_example`.

## References

* M. Belger, A. Brnabic, Z. Kadziola, H. Petto and D. Faries, two abstracts in Value in Health 18
  (2015), A31-A32 and A33.
-/

@[expose] public section

open Finset Matrix

namespace CausalInference

namespace PopulationAdjustment

/-- The scalar feature `x = (0, 1, 2)`. -/
def threePoints : Fin 3 → Fin 1 → ℝ := fun i _ => (i : ℝ)

/-- The constant target vector `fun _ => s`. -/
def constTarget (s : ℝ) : Fin 1 → ℝ := fun _ => s

/-- Balance of weights on the three points at a scalar target: `∑ᵢ wᵢ • xᵢ = s` exactly when
`w₁ + 2 w₂ = s`. -/
theorem sum_smul_threePoints (w : Fin 3 → ℝ) (s : ℝ) :
    ∑ i, w i • threePoints i = constTarget s ↔ w 1 + 2 * w 2 = s := by
  rw [funext_iff]
  simp only [Fin.forall_fin_one, constTarget]
  simp [threePoints, Fin.sum_univ_three, mul_comm (w 2)]

theorem mem_balancingSet_threePoints {w : Fin 3 → ℝ} {s : ℝ} :
    w ∈ balancingSet (fun i => threePoints i - constTarget s) ↔
      (∀ i, 0 ≤ w i) ∧ w 0 + w 1 + w 2 = 1 ∧ w 1 + 2 * w 2 = s := by
  rw [mem_balancingSet_sub_iff, sum_smul_threePoints, Fin.sum_univ_three]

theorem dotProduct_threePoints (β : Fin 1 → ℝ) (i : Fin 3) :
    β ⬝ᵥ threePoints i = β 0 * i := by
  simp [dotProduct, threePoints]

/-! ### Entropy balancing at the target `10/7` -/

/-- The entropy balancing weights `(1/7, 2/7, 4/7)`. -/
noncomputable def entropyExample : Fin 3 → ℝ := ![1 / 7, 2 / 7, 4 / 7]

/-- The weights of largest effective sample size `(5/42, 14/42, 23/42)`. -/
noncomputable def essExample : Fin 3 → ℝ := ![5 / 42, 14 / 42, 23 / 42]

theorem entropyExample_mem :
    entropyExample ∈ balancingSet (fun i => threePoints i - constTarget (10 / 7)) := by
  rw [mem_balancingSet_threePoints]
  refine ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> simp [entropyExample] <;> norm_num
  · simp [entropyExample]; norm_num
  · simp [entropyExample]; norm_num

/-- **The entropy balancing weights at `10/7` are `(1/7, 2/7, 4/7)`**: the tilt
`exp(log 2 · xᵢ) = (1, 2, 4)` balances the features, so `β = log 2` minimizes the dual. -/
theorem balancingWeights_example :
    balancingWeights (fun i => threePoints i - constTarget (10 / 7)) = entropyExample := by
  set β : Fin 1 → ℝ := fun _ => Real.log 2
  have hexp : (fun i => Real.exp (β ⬝ᵥ threePoints i)) = ![1, 2, 4] := by
    funext i
    rw [dotProduct_threePoints]
    fin_cases i
    · simp
    · simp [β, Real.exp_log]
    · simp only [β]
      norm_num
      rw [mul_two, Real.exp_add, Real.exp_log (by norm_num)]
      norm_num
  have hent :
      entropyWeights (fun i => threePoints i - constTarget (10 / 7)) β = entropyExample := by
    rw [entropyWeights_sub_eq_normalizedWeights, hexp]
    funext i
    fin_cases i <;> simp [normalizedWeights, entropyExample, Fin.sum_univ_three] <;> norm_num
  have hβ : IsMinOn (logPartition (fun i => threePoints i - constTarget (10 / 7))) Set.univ β := by
    rw [isMinOn_logPartition_iff]
    have hsc : (fun i => Real.exp (β ⬝ᵥ (threePoints i - constTarget (10 / 7)))) =
        fun i => Real.exp (-(β ⬝ᵥ constTarget (10 / 7))) * ![(1 : ℝ), 2, 4] i := by
      funext i
      rw [← hexp, dotProduct_sub, ← Real.exp_add]
      ring_nf
    rw [hsc, momentBalanced_smul_iff (Real.exp_pos _).ne', momentBalanced_iff_sum_mul]
    intro j
    fin_cases j
    simp [Fin.sum_univ_three, threePoints, constTarget]
    norm_num
  rw [← entropyWeights_eq_balancingWeights hβ, hent]

theorem ess_entropyExample : ess entropyExample = 7 / 3 := by
  simp [ess, entropyExample, Fin.sum_univ_three]; norm_num

theorem essExample_affine (i : Fin 3) :
    essExample i = 5 / 42 + (fun _ => (9 / 42 : ℝ)) ⬝ᵥ threePoints i := by
  rw [dotProduct_threePoints]
  fin_cases i <;> simp [essExample] <;> norm_num

theorem essExample_mem :
    essExample ∈ balancingSet (fun i => threePoints i - constTarget (10 / 7)) := by
  rw [mem_balancingSet_threePoints]
  refine ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> simp [essExample] <;> norm_num
  · simp [essExample]; norm_num
  · simp [essExample]; norm_num

/-- **The weights of largest effective sample size at `10/7` are `(5/42, 14/42, 23/42)`**, the
nonnegative weights affine in the feature. -/
theorem essWeights_example :
    essWeights (fun i => threePoints i - constTarget (10 / 7)) = essExample :=
  (eq_essWeights_of_affine _ _ essExample_affine essExample_mem).1.symm

theorem ess_essExample : ess essExample = 294 / 125 := by
  simp [ess, essExample, Fin.sum_univ_three]; norm_num

/-- **The comparison at `10/7`**: entropy balancing has effective sample size `7/3`, strictly less
than `294/125`. -/
theorem ess_example_lt :
    ess (balancingWeights (fun i => threePoints i - constTarget (10 / 7))) <
        ess (essWeights (fun i => threePoints i - constTarget (10 / 7))) ∧
      (7 / 3 : ℝ) < 294 / 125 := by
  have hpos : ∃ q ∈ balancingSet (fun i => threePoints i - constTarget (10 / 7)),
      ∀ i, 0 < q i := ⟨entropyExample, entropyExample_mem, fun i => by
        fin_cases i <;> simp [entropyExample]⟩
  refine ⟨ess_balancingWeights_lt hpos ?_, by norm_num⟩
  rw [balancingWeights_example, essWeights_example]
  intro h
  have := congrFun h 0
  simp [entropyExample, essExample] at this
  norm_num at this

/-- The divergence from uniform weights is minimized at `(1/7, 2/7, 4/7)` among the weights
balancing the feature at `10/7`. -/
theorem klUniform_example :
    IsMinOn klUniform (balancingSet (fun i => threePoints i - constTarget (10 / 7)))
      entropyExample := by
  have hpos : ∃ q ∈ balancingSet (fun i => threePoints i - constTarget (10 / 7)),
      ∀ i, 0 < q i := ⟨entropyExample, entropyExample_mem, fun i => by
        fin_cases i <;> simp [entropyExample]⟩
  rw [← balancingWeights_example]
  exact (balancingWeights_isMinOn_klUniform hpos).1

/-! ### The Lagrange weights -/

theorem featureCov_threePoints : featureCov threePoints 0 0 = 2 / 3 := by
  simp [featureCov, featureMean, threePoints, Fin.sum_univ_three, vecMulVec]
  norm_num

theorem isUnit_det_featureCov_threePoints : IsUnit (featureCov threePoints).det := by
  rw [det_fin_one, featureCov_threePoints, isUnit_iff_ne_zero]; norm_num

/-- Two affine weight vectors that sum to one and balance the same target coincide. -/
theorem eq_of_affine_affine {x : Fin 3 → Fin 1 → ℝ} {t : Fin 1 → ℝ} {v w : Fin 3 → ℝ}
    {α α' : ℝ} {β β' : Fin 1 → ℝ} (hv : ∀ i, v i = α + β ⬝ᵥ x i)
    (hw : ∀ i, w i = α' + β' ⬝ᵥ x i) (hv1 : ∑ i, v i = 1) (hvt : ∑ i, v i • x i = t)
    (hw1 : ∑ i, w i = 1) (hwt : ∑ i, w i • x i = t) : v = w := by
  have h1 := sumSq_eq_add_of_affine α' β' hw hw1 hwt hv1 hvt
  have h2 := sumSq_eq_add_of_affine α β hv hv1 hvt hw1 hwt
  exact eq_of_sumSq_sub_eq_zero (le_antisymm (by linarith [sumSq_nonneg (w - v)])
    (sumSq_nonneg _))

/-- **The Lagrange weights at `10/7` are `(5/42, 14/42, 23/42)`**: `S = 2/3` is invertible and the
closed form `wᵢ = (1/3)(1 + (xᵢ - 1)(3/2)(10/7 - 1))` gives the weights of largest effective
sample size. -/
theorem lagrangeWeights_example :
    lagrangeWeights threePoints (constTarget (10 / 7)) = essExample := by
  obtain ⟨h1, h2, h3⟩ := lagrangeWeights_spec threePoints (constTarget (10 / 7))
    isUnit_det_featureCov_threePoints
  refine eq_of_affine_affine h3 essExample_affine h1 h2 ?_ ?_
  · simp [essExample, Fin.sum_univ_three]; norm_num
  · rw [sum_smul_threePoints]; simp [essExample]; norm_num

/-! ### A target where the affine weights are negative -/

/-- The affine weights `(47/60, 20/60, -7/60)` balancing the feature at `1/10`. -/
noncomputable def signedExample : Fin 3 → ℝ := ![47 / 60, 20 / 60, -7 / 60]

theorem signedExample_affine (i : Fin 3) :
    signedExample i = 47 / 60 + (fun _ => (-27 / 60 : ℝ)) ⬝ᵥ threePoints i := by
  rw [dotProduct_threePoints]
  fin_cases i <;> simp [signedExample] <;> norm_num

theorem signedExample_sum : ∑ i, signedExample i = 1 := by
  simp [signedExample, Fin.sum_univ_three]; norm_num

theorem signedExample_balance : ∑ i, signedExample i • threePoints i = constTarget (1 / 10) := by
  rw [sum_smul_threePoints]; simp [signedExample]; norm_num

/-- **The Lagrange weights at `1/10` have a negative weight**: they are
`(47/60, 20/60, -7/60)`. -/
theorem lagrangeWeights_signed :
    lagrangeWeights threePoints (constTarget (1 / 10)) = signedExample ∧ signedExample 2 < 0 := by
  obtain ⟨h1, h2, h3⟩ := lagrangeWeights_spec threePoints (constTarget (1 / 10))
    isUnit_det_featureCov_threePoints
  exact ⟨eq_of_affine_affine h3 signedExample_affine h1 h2 signedExample_sum
    signedExample_balance, by norm_num [signedExample]⟩

/-- **The weights of largest effective sample size need not be affine**: at the target `1/10`
the feasible set is nonempty, yet `essWeights` is not of the form `α + βxᵢ`, since the only
affine balancing weights `(47/60, 20/60, -7/60)` have a negative weight. -/
theorem essWeights_not_affine :
    (balancingSet (fun i => threePoints i - constTarget (1 / 10))).Nonempty ∧
      ¬ ∃ (α : ℝ) (β : Fin 1 → ℝ), ∀ i,
        essWeights (fun i => threePoints i - constTarget (1 / 10)) i = α + β ⬝ᵥ threePoints i := by
  have hne : (balancingSet (fun i => threePoints i - constTarget (1 / 10))).Nonempty := by
    refine ⟨![9 / 10, 1 / 10, 0], mem_balancingSet_threePoints.2 ⟨fun i => ?_, ?_, ?_⟩⟩
    · fin_cases i <;> norm_num
    · simp; norm_num
    · simp
  refine ⟨hne, fun ⟨α, β, h⟩ => ?_⟩
  obtain ⟨hE, -, -, -⟩ := essWeights_isMinOn hne
  obtain ⟨hE0, hE1, hEt⟩ := mem_balancingSet_sub_iff.1 hE
  have heq := eq_of_affine_affine h signedExample_affine hE1 hEt signedExample_sum
    signedExample_balance
  have := hE0 2
  rw [heq] at this
  simp [signedExample] at this
  norm_num at this

/-! ### Several studies -/

/-- **Pooling two copies of the three points**: the weights of largest effective sample size on
the pooled data have effective sample size at least `7/3 + 7/3`. -/
theorem ess_pooled_example :
    7 / 3 + 7 / 3 ≤ ess (essWeights (Sum.elim (fun i => threePoints i - constTarget (10 / 7))
      (fun i => threePoints i - constTarget (10 / 7)))) := by
  have h := ess_add_le_ess_essWeights entropyExample_mem entropyExample_mem
  rwa [ess_entropyExample] at h

/-- **Mixing targets**: the entropy weights at `10/7` and the uniform weights at `1` mix with
weight `1/2` to weights balancing the feature at `17/14`. -/
theorem mix_example :
    (fun i => 1 / 2 * entropyExample i + (1 - 1 / 2) * ![1 / 3, 1 / 3, 1 / 3] i) ∈
      balancingSet fun i => threePoints i - ((1 / 2 : ℝ) • constTarget (10 / 7) +
        (1 - 1 / 2 : ℝ) • constTarget 1) := by
  refine mix_mem_balancingSet_sub entropyExample_mem ?_ (by norm_num) (by norm_num)
  rw [mem_balancingSet_threePoints]
  refine ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num
  · simp; norm_num
  · simp; norm_num

/-- **Averaged variances differ from the mixture variance**: two populations with means `0, 2`
and variances `1, 1` mixed with weight `1/2` have variance `2`, not the average `1`. -/
theorem mixture_variance_example :
    (1 / 2 : ℝ) * (1 + 0 ^ 2) + (1 - 1 / 2) * (1 + 2 ^ 2) - (1 / 2 * 0 + (1 - 1 / 2) * 2) ^ 2 = 2 ∧
      (1 / 2 : ℝ) * (1 + 0 ^ 2) + (1 - 1 / 2) * (1 + 2 ^ 2) - (1 / 2 * 0 + (1 - 1 / 2) * 2) ^ 2 ≠
        1 / 2 * 1 + (1 - 1 / 2) * 1 := by
  refine ⟨by norm_num, fun h => ?_⟩
  have := ((mixture_variance (1 / 2) 0 2 1 1).2.1 h)
  norm_num at this

end PopulationAdjustment

end CausalInference
