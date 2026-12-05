/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.PoissonBinomialHypergeometricBound
public import CausalInference.NetworkMetaRegression.AggregateCountMultinomial
public import CausalInference.NetworkMetaAnalysis.MultipleFollowUpJoint

/-!
# The multivariate hypergeometric count law

The mass of a count vector is the product of the within-category binomial coefficients divided
by the binomial coefficient for the entire population.

## Main definitions

* `urnCategoryProb`, `urnCountSupport`, `multivariateHypergeometricLaw`.

## Main results

* `multivariateHypergeometricLaw_singleton`, `isProbabilityMeasure_multivariateHypergeometricLaw`.
* `one_sub_descFactorial_div_pow_le`, `half_tvDist_multivariateHypergeometric_le_collision`.
* `tvDist_multivariateHypergeometric_eq_sum`, `half_tvDist_multivariateHypergeometric_le`.

## References

* W. Ehm, *Binomial approximation to the Poisson binomial distribution*, Statistics and
  Probability Letters 11 (1991), 7 to 16.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace CausalInference.PoissonBinomial

open NetworkMetaRegression

/-- A category probability for a uniform draw from a finite urn. -/
noncomputable def urnCategoryProb {g : ℕ} (N : Fin g → ℕ) (j : Fin g) : ℝ :=
  N j / ((∑ i, N i : ℕ) : ℝ)

/-- The finite set of category count vectors with total equal to the sample size. -/
def urnCountSupport (g r : ℕ) : Finset (Fin g → ℕ) :=
  (Fintype.piFinset (fun _ : Fin g => range (r + 1))).filter fun k => ∑ i, k i = r

private theorem mem_urnCountSupport {g r : ℕ} (k : Fin g → ℕ) :
    k ∈ urnCountSupport g r ↔ ∑ i, k i = r := by
  rw [urnCountSupport, mem_filter, Fintype.mem_piFinset]
  refine and_iff_right_of_imp fun he i => ?_
  rw [mem_range, Nat.lt_succ_iff, ← he]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)

private theorem sum_urnCountSupport_cons {A : Type*} [AddCommMonoid A] {g r : ℕ}
    (f : (Fin (g + 1) → ℕ) → A) :
    ∑ k ∈ urnCountSupport (g + 1) r, f k =
      ∑ i ∈ range (r + 1), ∑ k ∈ urnCountSupport g (r - i), f (Fin.cons i k) := by
  trans ∑ ik ∈ (range (r + 1)).sigma (fun i => urnCountSupport g (r - i)),
    f (Fin.cons ik.1 ik.2)
  swap
  · exact sum_sigma (range (r + 1)) (fun i => urnCountSupport g (r - i))
      (fun ik => f (Fin.cons ik.1 ik.2))
  refine sum_nbij' (fun k => ⟨k 0, fun j => k j.succ⟩)
    (fun ik => Fin.cons ik.1 ik.2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_urnCountSupport, Fin.sum_univ_succ] at hk
    rw [mem_sigma, mem_range, mem_urnCountSupport]
    change k 0 < r + 1 ∧ (∑ j : Fin g, k j.succ) = r - k 0
    exact ⟨by omega, by omega⟩
  · intro ik hik
    obtain ⟨i, k⟩ := ik
    rw [mem_sigma, mem_range, mem_urnCountSupport] at hik
    rw [mem_urnCountSupport, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    change i < r + 1 ∧ (∑ j : Fin g, k j) = r - i at hik
    omega
  · intro k _
    ext j
    exact Fin.cases (by simp) (fun i => by simp) j
  · rintro ⟨i, k⟩ _
    simp
  · intro k _
    congr 1
    ext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp

private theorem sum_urnCountSupport_prod_choose {g : ℕ} (N : Fin g → ℕ) (r : ℕ) :
    ∑ k ∈ urnCountSupport g r, ∏ i, (N i).choose (k i) = (∑ i, N i).choose r := by
  induction g generalizing r with
  | zero =>
    by_cases hr : r = 0
    · subst r
      have he : urnCountSupport 0 0 = univ := by
        ext k
        simp only [mem_urnCountSupport, Finset.univ_eq_empty, sum_empty, mem_univ]
      simp [he]
    · have he : urnCountSupport 0 r = ∅ := by
        ext k
        simp [mem_urnCountSupport, Ne.symm hr]
      simp [he, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hr)]
  | succ g ih =>
    rw [sum_urnCountSupport_cons, Fin.sum_univ_succ]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_sum, ih]
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (N 0).choose i * (∑ a : Fin g, N a.succ).choose j)]

/-- The law of the vector of category counts in a sample drawn without replacement. -/
noncomputable def multivariateHypergeometricLaw {g : ℕ} (N : Fin g → ℕ) (r : ℕ) :
    Measure (Fin g → ℕ) :=
  ∑ k ∈ urnCountSupport g r,
    ((∏ j, ((N j).choose (k j) : ℝ≥0∞)) / ((∑ j, N j).choose r : ℝ≥0∞)) • Measure.dirac k

/-- The multivariate hypergeometric mass at a vector with exactly `r` draws. -/
theorem multivariateHypergeometricLaw_singleton {g r : ℕ} (N : Fin g → ℕ) (k : Fin g → ℕ) :
    multivariateHypergeometricLaw N r {k} =
      if ∑ j, k j = r then
        (∏ j, ((N j).choose (k j) : ℝ≥0∞)) / ((∑ j, N j).choose r : ℝ≥0∞)
      else 0 := by
  rw [multivariateHypergeometricLaw, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k),
    Set.indicator, Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq']
  simp only [mem_urnCountSupport]

/-- The multivariate hypergeometric count law has total mass one when the sample fits. -/
theorem isProbabilityMeasure_multivariateHypergeometricLaw {g r : ℕ} (N : Fin g → ℕ)
    (hr : r ≤ ∑ j, N j) : IsProbabilityMeasure (multivariateHypergeometricLaw N r) := by
  constructor
  rw [multivariateHypergeometricLaw, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.div_eq_inv_mul]
  simp only [← Nat.cast_prod]
  rw [← mul_sum, ← Nat.cast_sum, sum_urnCountSupport_prod_choose,
    ENNReal.inv_mul_cancel]
  · exact Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
  · exact ENNReal.natCast_ne_top _

open NetworkMetaAnalysis.MultipleFollowUp

private theorem urnCategoryProb_weights {g : ℕ} (N : Fin g → ℕ) (hN : 0 < ∑ j, N j) :
    EffectMeasure.IsWeights (urnCategoryProb N) := by
  have hp : (0 : ℝ) < ((∑ j, N j : ℕ) : ℝ) := by exact_mod_cast hN
  refine ⟨fun j => by unfold urnCategoryProb; positivity, ?_⟩
  simp only [urnCategoryProb, ← sum_div, ← Nat.cast_sum, div_self hp.ne']

private theorem multinomial_eq_factorials {g : ℕ} (k : Fin g → ℕ) :
    (Nat.multinomial univ k : ℝ) = ((∑ j, k j).factorial : ℝ) / ∏ j, ((k j).factorial : ℝ) := by
  rw [eq_div_iff (by positivity), mul_comm, ← Nat.cast_prod, ← Nat.cast_mul]
  exact_mod_cast Nat.multinomial_spec univ k

private theorem urn_multinomial_mass {g r : ℕ} (N k : Fin g → ℕ) :
    (multinomialLaw r (urnCategoryProb N)).real {k} =
      if ∑ j, k j = r then multinomialPMF univ k (urnCategoryProb N) else 0 := by
  have hp (j : Fin g) : 0 ≤ urnCategoryProb N j := by unfold urnCategoryProb; positivity
  rw [measureReal_def, multinomialLaw_singleton hp]
  split_ifs with hk
  · rw [ENNReal.toReal_ofReal, multinomialPMF, multinomial_eq_factorials, hk]
    exact mul_nonneg (by positivity) (prod_nonneg fun j _ => pow_nonneg (hp j) _)
  · simp

private theorem hyper_mass_real {g r : ℕ} (N k : Fin g → ℕ) :
    (multivariateHypergeometricLaw N r).real {k} =
      if ∑ j, k j = r then
        (∏ j, ((N j).choose (k j) : ℝ)) / ((∑ j, N j).choose r : ℝ) else 0 := by
  rw [measureReal_def, multivariateHypergeometricLaw_singleton]
  split_ifs <;> simp [ENNReal.toReal_prod]

private theorem urn_multinomial_mass_raw {g r : ℕ} (N k : Fin g → ℕ) (hk : ∑ j, k j = r) :
    (multinomialLaw r (urnCategoryProb N)).real {k} =
      (r.factorial : ℝ) / (∏ j, ((k j).factorial : ℝ)) *
        ((∏ j, (N j : ℝ) ^ k j) / ((∑ j, N j : ℕ) : ℝ) ^ r) := by
  rw [urn_multinomial_mass, ite_eq_left hk, multinomialPMF, multinomial_eq_factorials, hk]
  simp only [urnCategoryProb, div_pow, prod_div_distrib, prod_pow_eq_pow_sum, hk]

private theorem sum_supported_mass {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Countable A] (μ : Measure A) [IsProbabilityMeasure μ] (s : Finset A)
    (h : ∀ a ∉ s, μ.real {a} = 0) : ∑ a ∈ s, μ.real {a} = 1 := by
  classical
  have hr : μ.restrict (s : Set A) = μ := by
    refine Measure.ext_of_singleton fun a => ?_
    rw [Measure.restrict_apply (measurableSet_singleton a)]
    by_cases ha : a ∈ s
    · rw [Set.singleton_inter_of_mem (show a ∈ (s : Set A) from ha)]
    · have hzero : μ {a} = 0 := by
        have hz := h a ha
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hz
        exact hz.resolve_right (measure_ne_top _ _)
      rw [Set.singleton_inter_of_notMem (show a ∉ (s : Set A) from ha), measure_empty, hzero]
  rw [sum_measureReal_singleton, measureReal_def, ← Measure.restrict_apply_univ, hr, measure_univ,
    ENNReal.toReal_one]

/-- The count-law distance is the sum of the absolute mass differences on feasible counts. -/
theorem tvDist_multivariateHypergeometric_eq_sum {g r : ℕ} (N : Fin g → ℕ)
    (hN : 0 < ∑ j, N j) (hr : r ≤ ∑ j, N j) :
    tvDist (multivariateHypergeometricLaw N r) (multinomialLaw r (urnCategoryProb N)) =
      ∑ k ∈ urnCountSupport g r,
        |(multivariateHypergeometricLaw N r).real {k} -
          (multinomialLaw r (urnCategoryProb N)).real {k}| := by
  let := isProbabilityMeasure_multivariateHypergeometricLaw N hr
  let := isProbabilityMeasure_multinomialLaw (N := r) (urnCategoryProb_weights N hN)
  rw [(tvDist_eq_tsum_abs_measureReal_singleton _ _).2]
  apply tsum_eq_sum
  intro k hk
  have hn := mt (mem_urnCountSupport k).mpr hk
  rw [hyper_mass_real, urn_multinomial_mass, ite_eq_right hn, ite_eq_right hn, sub_self, abs_zero]

private theorem hyper_mass_sum {g r : ℕ} (N : Fin g → ℕ) (hr : r ≤ ∑ j, N j) :
    ∑ k ∈ urnCountSupport g r, (multivariateHypergeometricLaw N r).real {k} = 1 := by
  let := isProbabilityMeasure_multivariateHypergeometricLaw N hr
  exact sum_supported_mass _ _ fun k hk => by
    rw [hyper_mass_real, ite_eq_right (mt (mem_urnCountSupport k).mpr hk)]

private theorem urn_multinomial_mass_sum {g r : ℕ} (N : Fin g → ℕ) (hN : 0 < ∑ j, N j) :
    ∑ k ∈ urnCountSupport g r, (multinomialLaw r (urnCategoryProb N)).real {k} = 1 := by
  let := isProbabilityMeasure_multinomialLaw (N := r) (urnCategoryProb_weights N hN)
  exact sum_supported_mass _ _ fun k hk => by
    rw [urn_multinomial_mass, ite_eq_right (mt (mem_urnCountSupport k).mpr hk)]

private theorem descFactorial_div_pow_le_one {n r : ℕ} (hn : 0 < n) :
    (n.descFactorial r : ℝ) / (n : ℝ) ^ r ≤ 1 := by
  rw [div_le_one (by positivity)]
  exact_mod_cast Nat.descFactorial_le_pow n r

/-- One minus the falling factorial ratio is at most the pairwise collision bound. -/
theorem one_sub_descFactorial_div_pow_le {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    1 - (n.descFactorial r : ℝ) / (n : ℝ) ^ r ≤ r * ((r : ℝ) - 1) / (2 * n) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hrn : r ≤ n := by omega
    have he : (n.descFactorial (r + 1) : ℝ) / (n : ℝ) ^ (r + 1) =
        ((n.descFactorial r : ℝ) / (n : ℝ) ^ r) * (1 - r / (n : ℝ)) := by
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hrn, pow_succ]
      field_simp
    rw [he]
    have h := mul_le_mul_of_nonneg_right (descFactorial_div_pow_le_one (r := r) hn)
      (show 0 ≤ (r : ℝ) / n by positivity)
    have hstep := ih hrn
    push_cast
    calc
      _ = 1 - (n.descFactorial r : ℝ) / (n : ℝ) ^ r +
          ((n.descFactorial r : ℝ) / (n : ℝ) ^ r) * (r / (n : ℝ)) := by ring
      _ ≤ r * ((r : ℝ) - 1) / (2 * n) + r / (n : ℝ) := by linarith
      _ = _ := by ring

private theorem scaled_hyper_mass_le {g r : ℕ} (N k : Fin g → ℕ)
    (hN : 0 < ∑ j, N j) (hr : r ≤ ∑ j, N j) (hk : ∑ j, k j = r) :
    ((∑ j, N j).descFactorial r : ℝ) / ((∑ j, N j : ℕ) : ℝ) ^ r *
        (multivariateHypergeometricLaw N r).real {k} ≤
      (multinomialLaw r (urnCategoryProb N)).real {k} := by
  let n := ∑ j, N j
  change (n.descFactorial r : ℝ) / (n : ℝ) ^ r * _ ≤ _
  have hn : (0 : ℝ) < n := by exact_mod_cast hN
  have hc : (0 : ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hr
  have hf : 0 < ∏ j, ((k j).factorial : ℝ) := by positivity
  have he : ∏ j, ((N j).descFactorial (k j) : ℝ) =
      (∏ j, ((k j).factorial : ℝ)) * ∏ j, ((N j).choose (k j) : ℝ) := by
    simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, prod_mul_distrib]
  rw [urn_multinomial_mass_raw _ _ hk]
  calc
    _ = (r.factorial : ℝ) / (∏ j, ((k j).factorial : ℝ)) *
        ((∏ j, ((N j).descFactorial (k j) : ℝ)) / (n : ℝ) ^ r) := by
      rw [hyper_mass_real, ite_eq_left hk, he, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.cast_mul]
      change (r.factorial * (n.choose r : ℝ)) / (n : ℝ) ^ r *
        ((∏ j, ((N j).choose (k j) : ℝ)) / n.choose r) = _
      field_simp
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity))
        (by positivity)
      refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ => ?_
      exact_mod_cast Nat.descFactorial_le_pow (N j) (k j)

/-- The sampling collision bound for the multivariate count laws. -/
theorem half_tvDist_multivariateHypergeometric_le_collision {g r : ℕ} (N : Fin g → ℕ)
    (hN : 0 < ∑ j, N j) (hr : r ≤ ∑ j, N j) :
    tvDist (multivariateHypergeometricLaw N r) (multinomialLaw r (urnCategoryProb N)) / 2 ≤
      ((r : ℝ) * (r - 1)) / (2 * ((∑ j, N j : ℕ) : ℝ)) := by
  let n := ∑ j, N j
  let c := (n.descFactorial r : ℝ) / (n : ℝ) ^ r
  let H k := (multivariateHypergeometricLaw N r).real {k}
  let M k := (multinomialLaw r (urnCategoryProb N)).real {k}
  let S := urnCountSupport g r
  have hc := descFactorial_div_pow_le_one (r := r) hN
  have hpoint k (hk : k ∈ S) : |H k - M k| ≤ (1 - c) * H k + (M k - c * H k) := by
    have hle := scaled_hyper_mass_le N k hN hr ((mem_urnCountSupport k).mp hk)
    change c * H k ≤ M k at hle
    have hp := mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ H k from measureReal_nonneg)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h := sum_le_sum hpoint
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at h
  change (∑ k ∈ S, |H k - M k|) ≤ (1 - c) * (∑ k ∈ S, H k) +
    ((∑ k ∈ S, M k) - c * (∑ k ∈ S, H k)) at h
  rw [show (∑ k ∈ S, H k) = 1 from hyper_mass_sum N hr,
    show (∑ k ∈ S, M k) = 1 from urn_multinomial_mass_sum N hN] at h
  rw [tvDist_multivariateHypergeometric_eq_sum N hN hr]
  exact (show (∑ k ∈ S, |H k - M k|) / 2 ≤ 1 - c by linarith).trans
    (one_sub_descFactorial_div_pow_le hN hr)

private theorem hyper_mass_cons {g r i : ℕ} (N : Fin (g + 1) → ℕ) (k : Fin g → ℕ)
    (hi : i ≤ r) (hk : ∑ j, k j = r - i) (hb : r ≤ ∑ j : Fin g, N j.succ) :
    (multivariateHypergeometricLaw N r).real {Fin.cons i k} =
      hyperMass (N 0) (∑ j : Fin g, N j.succ) r i *
        (multivariateHypergeometricLaw (fun j => N j.succ) (r - i)).real {k} := by
  have hks : ∑ j, Fin.cons i k j = r := by
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, hk, Nat.add_sub_of_le hi]
  have hc : (0 : ℝ) < (∑ j : Fin g, N j.succ).choose (r - i) := by
    exact_mod_cast Nat.choose_pos ((Nat.sub_le _ _).trans hb)
  have hc' : (0 : ℝ) < (N 0 + ∑ j : Fin g, N j.succ).choose r := by
    exact_mod_cast Nat.choose_pos (hb.trans (Nat.le_add_left _ _))
  rw [hyper_mass_real, ite_eq_left hks, hyperMass_of_le hi, hyper_mass_real,
    ite_eq_left hk, Fin.sum_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  field_simp

private theorem multinomial_mass_cons {g r i : ℕ} (N : Fin (g + 1) → ℕ) (k : Fin g → ℕ)
    (hi : i ≤ r) (hk : ∑ j, k j = r - i) (hb : 0 < ∑ j : Fin g, N j.succ) :
    (multinomialLaw r (urnCategoryProb N)).real {Fin.cons i k} =
      binomialMass r (urnCategoryProb N 0) i *
        (multinomialLaw (r - i) (urnCategoryProb fun j => N j.succ)).real {k} := by
  have hks : ∑ j, Fin.cons i k j = r := by
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, hk, Nat.add_sub_of_le hi]
  have hb' : (0 : ℝ) < ((∑ j : Fin g, N j.succ : ℕ) : ℝ) := by exact_mod_cast hb
  let a : ℝ := N 0
  let b : ℝ := ((∑ j : Fin g, N j.succ : ℕ) : ℝ)
  have hab : 0 < a + b := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hb'
  have ht : ((∑ j, N j : ℕ) : ℝ) = a + b := by rw [Fin.sum_univ_succ, Nat.cast_add]
  have hq : 1 - urnCategoryProb N 0 = b / (a + b) := by
    rw [urnCategoryProb, ht]
    change 1 - a / (a + b) = _
    field_simp
    ring
  rw [urn_multinomial_mass_raw _ _ hks, urn_multinomial_mass_raw _ _ hk, binomialMass,
    hq, urnCategoryProb, ht, Nat.cast_choose ℝ hi, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, div_pow]
  have hp : (a + b) ^ r = (a + b) ^ i * (a + b) ^ (r - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  rw [hp]
  have hf : 0 < ∏ j, ((k j).factorial : ℝ) := by positivity
  change (r.factorial : ℝ) / (i.factorial * ∏ j, ((k j).factorial : ℝ)) *
      ((a ^ i * ∏ j, (N j.succ : ℝ) ^ k j) / ((a + b) ^ i * (a + b) ^ (r - i))) = _
  field_simp
  ring

private theorem hyper_left_count_weight {a b r : ℕ} (ha : r ≤ a) (hr : 1 ≤ r) :
    ∑ i ∈ range (r + 1), hyperMass a b r i * ((r : ℝ) - i) = r * b / ((a : ℝ) + b) := by
  have h1 := sum_hyperMass (n₂ := b) ha
  have h2 := sum_hyperMass_mul_self (n₂ := b) ha hr
  have hf : (0 : ℝ) < a + b := by exact_mod_cast (show 0 < a + b by omega)
  simp only [mul_sub, mul_comm _ (r : ℝ), sum_sub_distrib, ← mul_sum, h1, h2, mul_one]
  field_simp
  ring

private theorem sum_abs_hyper_sub_binomial_le {a b r : ℕ} (ha : r ≤ a) (hb : r ≤ b)
    (hr : 1 ≤ r) (θ : I) (hθ : (θ : ℝ) = a / (a + b)) :
    ∑ i ∈ range (r + 1), |hyperMass a b r i - binomialMass r θ i| ≤
      2 * ((r : ℝ) / (a + b)) := by
  have h := (half_tvDist_hypergeometric_le ha hb hr θ hθ).2
  obtain ⟨q, hQ, hq⟩ := exists_poissonBinomial_eq_hypergeometric ha hb
  rw [← hQ, tvDist_poissonBinomial_binomial_eq] at h
  simp only [poissonBinomial_real_eq_coeff, show trialPoly (fun j => (q j : ℝ)) univ =
    poissonBinomialPoly q from rfl, hq, binomial_real_eq_binomialMass] at h
  have hn : (0 : ℝ) < a + b := by exact_mod_cast (show 0 < a + b by omega)
  have hn1 : (0 : ℝ) < a + b - 1 := by
    have : (2 : ℝ) ≤ a + b := by exact_mod_cast (show 2 ≤ a + b by omega)
    linarith
  have hle : ((r : ℝ) - 1) / (a + b - 1) ≤ r / (a + b) := by
    rw [div_le_div_iff₀ hn1 hn]
    have : (r : ℝ) ≤ a + b := by exact_mod_cast (show r ≤ a + b by omega)
    nlinarith
  linarith

private theorem urn_tv_zero_draws {g : ℕ} (N : Fin g → ℕ) (hN : 0 < ∑ j, N j) :
    tvDist (multivariateHypergeometricLaw N 0) (multinomialLaw 0 (urnCategoryProb N)) = 0 := by
  rw [tvDist_multivariateHypergeometric_eq_sum N hN (Nat.zero_le _)]
  refine sum_eq_zero fun k hk => ?_
  have hs := (mem_urnCountSupport k).mp hk
  have hz : ∀ j, k j = 0 := fun j => by
    have h := single_le_sum (s := univ) (f := k) (fun _ _ => Nat.zero_le _) (mem_univ j)
    omega
  rw [hyper_mass_real, ite_eq_left hs, urn_multinomial_mass_raw _ _ hs]
  simp [hz]

private theorem urn_tv_one_category {r : ℕ} (N : Fin 1 → ℕ) (hN : 0 < N 0) (hr : r ≤ N 0) :
    tvDist (multivariateHypergeometricLaw N r) (multinomialLaw r (urnCategoryProb N)) = 0 := by
  rw [tvDist_multivariateHypergeometric_eq_sum N (by simpa using hN) (by simpa using hr)]
  refine sum_eq_zero fun k hk => ?_
  have hs := (mem_urnCountSupport k).mp hk
  have he : k 0 = r := by simpa using hs
  have hchoose : (0 : ℝ) < (N 0).choose r := by exact_mod_cast Nat.choose_pos hr
  have hn : (0 : ℝ) < N 0 := by exact_mod_cast hN
  rw [hyper_mass_real, ite_eq_left hs, urn_multinomial_mass_raw _ _ hs]
  have hf : (r.factorial : ℝ) ≠ 0 := by positivity
  simp [he, hchoose.ne', hn.ne', hf]

private theorem urn_tv_category_step {g r : ℕ} (N : Fin (g + 2) → ℕ)
    (hpos : ∀ j, 0 < N j) (hr : 1 ≤ r) (hsize : ∀ j, r ≤ N j)
    (hind : ∀ i ≤ r,
      tvDist (multivariateHypergeometricLaw (fun j : Fin (g + 1) => N j.succ) (r - i))
        (multinomialLaw (r - i) (urnCategoryProb fun j : Fin (g + 1) => N j.succ)) / 2 ≤
          g * ((r - i : ℕ) : ℝ) / ((∑ j : Fin (g + 1), N j.succ : ℕ) : ℝ)) :
    tvDist (multivariateHypergeometricLaw N r) (multinomialLaw r (urnCategoryProb N)) / 2 ≤
      (g + 1 : ℕ) * (r : ℝ) / ((∑ j, N j : ℕ) : ℝ) := by
  let B : Fin (g + 1) → ℕ := fun j => N j.succ
  let a := N 0
  let b := ∑ j, B j
  have hsumb : B 0 ≤ b :=
    single_le_sum (s := univ) (f := B) (fun _ _ => Nat.zero_le _) (mem_univ 0)
  have hb : r ≤ b := (hsize ((0 : Fin (g + 1)).succ)).trans hsumb
  have hb0 : 0 < b := lt_of_lt_of_le (hpos _) hsumb
  have ha : r ≤ a := hsize 0
  have htotal : ∑ j, N j = a + b := Fin.sum_univ_succ N
  have ht0 : 0 < ∑ j, N j := by rw [htotal]; omega
  have hrt : r ≤ ∑ j, N j := by rw [htotal]; omega
  let θ : I := ⟨(a : ℝ) / ((a : ℝ) + b), by
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb0
    refine ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩⟩
  have hθ : (θ : ℝ) = (a : ℝ) / ((a : ℝ) + b) := rfl
  have hθ' : urnCategoryProb N 0 = θ := by
    rw [urnCategoryProb, hθ, htotal, Nat.cast_add]
  let U i := hyperMass a b r i
  let V i := binomialMass r θ i
  let H (i : ℕ) (k : Fin (g + 1) → ℕ) := (multivariateHypergeometricLaw B (r - i)).real {k}
  let M (i : ℕ) (k : Fin (g + 1) → ℕ) := (multinomialLaw (r - i) (urnCategoryProb B)).real {k}
  have hU (i : ℕ) (hi : i ≤ r) : 0 ≤ U i := by
    rw [show U i = hyperMass a b r i from rfl, hyperMass_of_le hi]
    positivity
  rw [tvDist_multivariateHypergeometric_eq_sum N ht0 hrt, sum_urnCountSupport_cons]
  have hsplit (i : ℕ) (hi : i ∈ range (r + 1)) :
      ∑ k ∈ urnCountSupport (g + 1) (r - i),
        |(multivariateHypergeometricLaw N r).real {Fin.cons i k} -
          (multinomialLaw r (urnCategoryProb N)).real {Fin.cons i k}| ≤
        U i * (2 * (g * ((r : ℝ) - i) / b)) + |U i - V i| := by
    have hir : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hpc (k : Fin (g + 1) → ℕ) (hk : k ∈ urnCountSupport (g + 1) (r - i)) :
        |(multivariateHypergeometricLaw N r).real {Fin.cons i k} -
          (multinomialLaw r (urnCategoryProb N)).real {Fin.cons i k}| ≤
            U i * |H i k - M i k| + |U i - V i| * M i k := by
      have hs := (mem_urnCountSupport k).mp hk
      rw [hyper_mass_cons N k hir hs hb, multinomial_mass_cons N k hir hs hb0, hθ']
      change |U i * H i k - V i * M i k| ≤ _
      have he : U i * H i k - V i * M i k =
          U i * (H i k - M i k) + (U i - V i) * M i k := by ring
      rw [he]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg (hU i hir),
        abs_of_nonneg (show 0 ≤ M i k from measureReal_nonneg)]
    refine (sum_le_sum hpc).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have hm : ∑ k ∈ urnCountSupport (g + 1) (r - i), M i k = 1 :=
      urn_multinomial_mass_sum B hb0
    rw [hm, mul_one]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (hU i hir)
    have hv := hind i hir
    rw [tvDist_multivariateHypergeometric_eq_sum B hb0 ((Nat.sub_le _ _).trans hb),
      Nat.cast_sub hir] at hv
    change (∑ k ∈ urnCountSupport (g + 1) (r - i), |H i k - M i k|) / 2 ≤ _ at hv
    linarith
  have hsum := sum_le_sum hsplit
  rw [sum_add_distrib] at hsum
  have he :
      ∑ i ∈ range (r + 1), U i * (2 * (g * ((r : ℝ) - i) / b)) =
        (2 * (g : ℝ) / b) * (r * b / ((a : ℝ) + b)) := by
    rw [← hyper_left_count_weight ha hr, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [he] at hsum
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb0
  have hcan : (2 * (g : ℝ) / b) * (r * b / ((a : ℝ) + b)) =
      2 * (g : ℝ) * r / ((a : ℝ) + b) := by
    field_simp
  rw [hcan] at hsum
  have hs := sum_abs_hyper_sub_binomial_le ha hb hr θ hθ
  change (∑ i ∈ range (r + 1), |U i - V i|) ≤ _ at hs
  rw [htotal, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  have heq : 2 * (((g : ℝ) + 1) * r / ((a : ℝ) + b)) =
      2 * (g : ℝ) * r / ((a : ℝ) + b) + 2 * ((r : ℝ) / (a + b)) := by ring
  linarith

private theorem half_tvDist_urn_categories {g r : ℕ} (N : Fin (g + 1) → ℕ)
    (hpos : ∀ j, 0 < N j) (hsize : ∀ j, r ≤ N j) :
    tvDist (multivariateHypergeometricLaw N r) (multinomialLaw r (urnCategoryProb N)) / 2 ≤
      (g : ℝ) * r / ((∑ j, N j : ℕ) : ℝ) := by
  induction g generalizing r with
  | zero => rw [urn_tv_one_category N (hpos 0) (hsize 0)]; simp
  | succ g ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hn : 0 < ∑ j, N j := by
        exact (hpos 0).trans_le (single_le_sum (s := univ) (fun _ _ => Nat.zero_le _) (mem_univ 0))
      rw [urn_tv_zero_draws N hn]
      simp
    · apply urn_tv_category_step N hpos (by omega) hsize
      intro i _
      exact ih _ (fun j => hpos j.succ) (fun j => (Nat.sub_le _ _).trans (hsize j.succ))

/-- Ehm's Theorem 3 for `g + 1` colors. If each category holds at least `r` items,
the distance between the two count laws is at most `min(g, (r - 1)/2) r/n`. -/
theorem half_tvDist_multivariateHypergeometric_le {g r : ℕ} (N : Fin (g + 1) → ℕ)
    (hr : 1 ≤ r) (hsize : ∀ j, r ≤ N j) :
    tvDist (multivariateHypergeometricLaw N r) (multinomialLaw r (urnCategoryProb N)) / 2 ≤
      min (g : ℝ) (((r : ℝ) - 1) / 2) * r / ((∑ j, N j : ℕ) : ℝ) := by
  have hpos j := hr.trans (hsize j)
  have hrt : r ≤ ∑ j, N j :=
    (hsize 0).trans (single_le_sum (s := univ) (fun _ _ => Nat.zero_le _) (mem_univ 0))
  have h₁ := half_tvDist_urn_categories N hpos hsize
  have h₂ := half_tvDist_multivariateHypergeometric_le_collision N (hr.trans hrt) hrt
  rcases le_total (g : ℝ) (((r : ℝ) - 1) / 2) with h | h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]
    convert h₂ using 1; ring

end CausalInference.PoissonBinomial
