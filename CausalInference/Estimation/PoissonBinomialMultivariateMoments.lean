/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialConstant
public import CausalInference.NetworkMetaRegression.AggregateCountPoissonApproximation

/-!
# Poisson approximation and binomial moment matching

The normalized variance defect characterizes convergence in total variation to the Poisson law.
For matching both moments by a binomial law, the mean and variance determine the only possible
trial count and success probability.

## Main results

* `tendsto_poisson_distance_iff`.
* `binomial_moment_matching_iff`.

## References

* W. Ehm, *Binomial approximation to the Poisson binomial distribution*, Statistics and
  Probability Letters 11 (1991), 7 to 16.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

namespace CausalInference.PoissonBinomial

open NetworkMetaRegression

/-- Append trials with success probability zero. -/
private noncomputable def padTrials {n : ℕ} (q : Fin n → I) (m : ℕ) : Fin (n + m) → I :=
  Fin.append q (fun _ : Fin m => 0)

private theorem poissonBinomial_pad {n : ℕ} (q : Fin n → I) (m : ℕ) :
    poissonBinomial (padTrials q m) = poissonBinomial q := by
  have hp : poissonBinomialPoly (padTrials q m) = poissonBinomialPoly q := by
    simp [poissonBinomialPoly, Fin.prod_univ_add, padTrials, bernoulliGenPoly]
  refine Measure.ext_of_singleton fun k => ?_
  have h := congrArg (fun P : Polynomial ℝ => P.coeff k) hp
  rw [← (measureReal_poissonBinomial_singleton _ _).1,
    ← (measureReal_poissonBinomial_singleton _ _).1] at h
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := poissonBinomial q), h]

private theorem meanProb_pad {n : ℕ} (q : Fin n → I) (m : ℕ) :
    (meanProb (padTrials q m) : ℝ) = (∑ j, (q j : ℝ)) / ((n + m : ℕ) : ℝ) := by
  change (∑ j, (padTrials q m j : ℝ)) / _ = _
  simp [padTrials, Fin.sum_univ_add]

private theorem poisson_finite_sandwich {n : ℕ} (q : Fin n → I)
    (hlam : 0 < ∑ i, (q i : ℝ)) :
    let lam := ∑ i, (q i : ℝ)
    let S := ∑ i, (q i : ℝ) ^ 2
    let d := tvDist (poissonBinomial q) (poissonMeasure lam.toNNReal) / 2
    (1 / 124) * min 1 (1 / lam) * S ≤ d ∧ d ≤ min 1 (1 / lam) * S := by
  intro lam S d
  let θ m := meanProb (padTrials q m)
  let x m := ((n + m : ℕ) : ℝ) * θ m * (1 - θ m)
  let y m := (((n + m + 1 : ℕ) : ℝ) * θ m * (1 - θ m))
  let W m := ∑ i, ((padTrials q m i : ℝ) - θ m) ^ 2
  let B m := Bin(n + m, θ m)
  let P := poissonBinomial q
  let Q := poissonMeasure lam.toNNReal
  have htime : Tendsto (fun m : ℕ => n + m) atTop atTop :=
    tendsto_atTop_mono (fun m => by change m ≤ n + m; omega) tendsto_id
  have hθ (m : ℕ) : (θ m : ℝ) = lam / ((n + m : ℕ) : ℝ) := meanProb_pad q m
  have hθlim : Tendsto (fun m => (θ m : ℝ)) atTop (𝓝 0) := by
    simpa only [hθ, Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat lam).comp htime
  have hmean (m : ℕ) : ((n + m : ℕ) : ℝ) * θ m = lam := by
    simpa [θ, lam, padTrials, Fin.sum_univ_add] using
      (sum_eq_mul_meanProb (padTrials q m)).symm
  have hxlim : Tendsto x atTop (𝓝 lam) := by
    have h : x = fun m => lam * (1 - θ m) := funext fun m => by simp only [x, hmean]
    rw [h]
    simpa using (hθlim.const_sub 1).const_mul lam
  have hylim : Tendsto y atTop (𝓝 lam) := by
    have h : y = fun m => (lam + θ m) * (1 - θ m) := funext fun m => by
      change ((n + m + 1 : ℕ) : ℝ) * θ m * (1 - θ m) = _
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hmean]
    rw [h]
    simpa using (hθlim.const_add lam).mul (hθlim.const_sub 1)
  have hvar := (integral_variance_poissonBinomial q).2
  have hV : variance (fun k : ℕ => (k : ℝ)) P = lam - S := by
    rw [hvar, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hW (m : ℕ) : W m = x m - (lam - S) := by
    rw [show W m = ∑ i, ((padTrials q m i : ℝ) - meanProb (padTrials q m)) ^ 2 from rfl,
      sum_sq_eq_sub_variance, poissonBinomial_pad, hV]
  have hWlim : Tendsto W atTop (𝓝 S) := by
    rw [show W = (fun m => x m - (lam - S)) from funext hW]
    simpa using hxlim.sub_const (lam - S)
  have hbin : Tendsto (fun m => tvDist (B m) Q) atTop (𝓝 0) := by
    have hB (m : ℕ) : θ m = Set.projIcc 0 1 zero_le_one ((lam.toNNReal : ℝ) / (n + m : ℕ)) := by
      have hlam' : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal _ hlam.le
      rw [hlam', ← hθ, Set.projIcc_of_mem _ (θ m).2]
    simpa only [Function.comp_def, B, Q, hB] using
      (tendsto_tvDist_binomial_poissonMeasure lam.toNNReal).comp htime
  have hD : Tendsto (fun m => tvDist P (B m)) atTop (𝓝 (tvDist P Q)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun m => tvDist P Q - tvDist (B m) Q) atTop _ by
        simpa using hbin.const_sub (tvDist P Q))
      (show Tendsto (fun m => tvDist P Q + tvDist (B m) Q) atTop _ by
        simpa using hbin.const_add (tvDist P Q)) ?_ ?_
    · exact Eventually.of_forall fun m => by linarith [tvDist_triangle P (B m) Q]
    · exact Eventually.of_forall fun m => by
        simpa only [tvDist_comm Q (B m)] using tvDist_triangle P Q (B m)
  have hD2 : Tendsto (fun m => tvDist P (B m) / 2) atTop (𝓝 d) := hD.div_const 2
  have hInterior : ∀ᶠ m in atTop, 0 < (θ m : ℝ) ∧ (θ m : ℝ) < 1 := by
    filter_upwards [hθlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with m hm
    refine ⟨?_, hm⟩
    by_contra! h
    have hm0 : (θ m : ℝ) = 0 := le_antisymm h (θ m).2.1
    have hh := hmean m
    rw [hm0, mul_zero] at hh
    exact hlam.ne' hh.symm
  have hxinv : Tendsto (fun m => (1 : ℝ) / x m) atTop (𝓝 (1 / lam)) :=
    tendsto_const_nhds.div hxlim hlam.ne'
  have hyinv : Tendsto (fun m => (1 : ℝ) / y m) atTop (𝓝 (1 / lam)) :=
    tendsto_const_nhds.div hylim hlam.ne'
  constructor
  · apply le_of_tendsto_of_tendsto
      (((tendsto_const_nhds.min hxinv).const_mul (1 / 124)).mul hWlim) hD2
    filter_upwards [hInterior] with m hm
    have h := mul_min_le_half_tvDist_ehm (padTrials q m) hm.1 hm.2
    simpa only [θ, x, W, B, P, poissonBinomial_pad] using h
  · rw [min_comm]
    apply le_of_tendsto_of_tendsto hD2 ((hyinv.min tendsto_const_nhds).mul hWlim)
    filter_upwards [hInterior] with m hm
    have h := tvDist_poissonBinomial_binomial_le (padTrials q m)
    have hc := ehmConst_le_min (n := n + m) hm.1 hm.2
    have he : ehmConst (n + m) (θ m) ≤ min (1 / y m) 1 := by simpa only [y, Nat.cast_add,
      Nat.cast_one] using hc
    have hW0 : 0 ≤ W m := sum_nonneg fun _ _ => sq_nonneg _
    change tvDist (poissonBinomial (padTrials q m)) (B m) ≤
      2 * ehmConst (n + m) (θ m) * W m at h
    rw [poissonBinomial_pad] at h
    linarith [mul_le_mul_of_nonneg_right he hW0]

private theorem defect_eq_sq_sum_div {n : ℕ} (q : Fin n → I) (hlam : 0 < ∑ i, (q i : ℝ)) :
    1 - variance (fun k : ℕ => (k : ℝ)) (poissonBinomial q) / (∑ i, (q i : ℝ)) =
      (∑ i, (q i : ℝ) ^ 2) / (∑ i, (q i : ℝ)) := by
  rw [(integral_variance_poissonBinomial q).2]
  have he : ∑ i, (q i : ℝ) * (1 - q i) = ∑ i, ((q i : ℝ) - (q i : ℝ) ^ 2) :=
    sum_congr rfl fun i _ => by ring
  rw [he, sum_sub_distrib]
  field_simp
  ring

private theorem poisson_defect_bounds {n : ℕ} (q : Fin n → I)
    (hlam : 0 < ∑ i, (q i : ℝ)) :
    let lam := ∑ i, (q i : ℝ)
    let R := (∑ i, (q i : ℝ) ^ 2) / lam
    let d := tvDist (poissonBinomial q) (poissonMeasure lam.toNNReal) / 2
    0 ≤ R ∧ d ≤ R ∧ R ^ 2 ≤ 124 * d := by
  intro lam R d
  let S := ∑ i, (q i : ℝ) ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hSlam : S ≤ lam := sum_le_sum fun i _ => by
    simpa only [pow_two, mul_one] using
      mul_le_mul_of_nonneg_left (q i).2.2 (q i).2.1
  have hSlam2 : S ≤ lam ^ 2 := sum_sq_le_sq_sum_of_nonneg (s := univ) fun i _ => (q i).2.1
  have hR : 0 ≤ R := div_nonneg hS hlam.le
  have hR1 : R ≤ 1 := (div_le_one hlam).2 hSlam
  obtain ⟨hl, hu⟩ := poisson_finite_sandwich q hlam
  change 1 / 124 * min 1 (1 / lam) * S ≤ d at hl
  change d ≤ min 1 (1 / lam) * S at hu
  refine ⟨hR, ?_, ?_⟩
  · have h := hu.trans (mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (1 / lam)) hS)
    simpa only [one_div_mul_eq_div] using h
  · rcases le_total lam 1 with h | h
    · rw [min_eq_left ((le_div_iff₀ hlam).2 (by simpa using h)), mul_one] at hl
      have hh : R ^ 2 ≤ S := by
        change (S / lam) ^ 2 ≤ S
        rw [div_pow, div_le_iff₀ (by positivity)]
        simpa only [pow_two] using mul_le_mul_of_nonneg_left hSlam2 hS
      linarith
    · rw [min_eq_right ((div_le_one hlam).2 h)] at hl
      have he : 1 / lam * S = R := by change 1 / lam * S = S / lam; ring
      rw [mul_assoc, he] at hl
      nlinarith [mul_nonneg hR (sub_nonneg.mpr hR1)]

/-- Ehm's Remark 1, equation (4). Convergence in total variation to the Poisson laws is
equivalent to convergence of the variance to mean ratios to one. -/
theorem tendsto_poisson_distance_iff {n : ℕ → ℕ} (q : ∀ m, Fin (n m) → I)
    (hlam : ∀ m, 0 < ∑ i, (q m i : ℝ)) :
    Tendsto (fun m => tvDist (poissonBinomial (q m))
      (poissonMeasure ((∑ i, (q m i : ℝ))).toNNReal) / 2) atTop (𝓝 0) ↔
    Tendsto (fun m => variance (fun k : ℕ => (k : ℝ)) (poissonBinomial (q m)) /
      (∑ i, (q m i : ℝ))) atTop (𝓝 1) := by
  let lam m := ∑ i, (q m i : ℝ)
  let t m := variance (fun k : ℕ => (k : ℝ)) (poissonBinomial (q m)) / lam m
  let R m := (∑ i, (q m i : ℝ) ^ 2) / lam m
  let d m := tvDist (poissonBinomial (q m)) (poissonMeasure (lam m).toNNReal) / 2
  have he (m : ℕ) : 1 - t m = R m := defect_eq_sq_sum_div (q m) (hlam m)
  have hb (m : ℕ) := poisson_defect_bounds (q m) (hlam m)
  change Tendsto d atTop (𝓝 0) ↔ Tendsto t atTop (𝓝 1)
  constructor
  · intro hd
    have hmul : Tendsto (fun m => 124 * d m) atTop (𝓝 0) := by simpa using hd.const_mul 124
    have hlim : Tendsto (fun m => Real.sqrt (124 * d m)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hmul
    have hR : Tendsto R atTop (𝓝 0) :=
      squeeze_zero (fun m => (hb m).1)
        (fun m => Real.le_sqrt_of_sq_le (hb m).2.2) hlim
    have ht : t = fun m => 1 - R m := funext fun m => by rw [← he]; ring
    rw [ht]
    simpa using hR.const_sub 1
  · intro ht
    have hR : Tendsto R atTop (𝓝 0) := by
      simpa only [sub_self, he] using ht.const_sub 1
    exact squeeze_zero (fun _ => div_nonneg tvDist_nonneg (by norm_num))
      (fun m => (hb m).2.1) hR

/-- Ehm's Remark 3. A binomial law matches both the mean and variance of a Poisson binomial
law of positive mean exactly when its parameters satisfy the two moment equations solved for the
trial count and success probability. In particular the candidate trial count must be integral. -/
theorem binomial_moment_matching_iff {n : ℕ} (q : Fin n → I)
    (hlam : 0 < ∑ i, (q i : ℝ)) (m : ℕ) (p : I) :
    let lam := ∑ i, (q i : ℝ)
    let S := ∑ i, (q i : ℝ) ^ 2
    ((∫ k : ℕ, (k : ℝ) ∂Bin(m, p)) = (∫ k : ℕ, (k : ℝ) ∂poissonBinomial q) ∧
      variance (fun k : ℕ => (k : ℝ)) Bin(m, p) =
        variance (fun k : ℕ => (k : ℝ)) (poissonBinomial q)) ↔
      (p : ℝ) = S / lam ∧ (m : ℝ) = lam ^ 2 / S := by
  intro lam S
  obtain ⟨hme, hva⟩ := integral_variance_poissonBinomial q
  rw [integral_binomial_id, variance_binomial, hme, hva]
  have he : ∑ i, (q i : ℝ) * (1 - q i) = lam - S := by
    simp only [lam, S, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hS : 0 < S := by
    by_contra! h
    have hz : ∑ i, (q i : ℝ) ^ 2 = 0 := le_antisymm h (sum_nonneg fun _ _ => sq_nonneg _)
    have hz' (i : Fin n) : (q i : ℝ) = 0 := by
      have hi := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (q i : ℝ)).1 hz i (mem_univ i)
      exact mul_self_eq_zero.mp (by simpa only [pow_two] using hi)
    simp only [hz', sum_const_zero, lt_self_iff_false] at hlam
  rw [he]
  constructor
  · rintro ⟨hm, hv⟩
    change (m : ℝ) * p = lam at hm
    rw [hm] at hv
    have hp : (p : ℝ) = S / lam := (eq_div_iff hlam.ne').2 (by nlinarith)
    rw [hp] at hm
    have h : (m : ℝ) * S / lam = lam := by simpa only [mul_div_assoc] using hm
    have h' : (m : ℝ) * S = lam * lam := (div_eq_iff (show lam ≠ 0 from hlam.ne')).1 h
    exact ⟨hp, (eq_div_iff hS.ne').2 (by simpa only [pow_two] using h')⟩
  · rintro ⟨hp, hm⟩
    have h : (m : ℝ) * p = lam := by rw [hp, hm]; field_simp
    change (m : ℝ) * p = lam ∧ (m : ℝ) * p * (1 - p) = lam - S
    refine ⟨h, ?_⟩
    rw [h, hp]
    have hn : lam ≠ 0 := hlam.ne'
    field_simp

end CausalInference.PoissonBinomial
