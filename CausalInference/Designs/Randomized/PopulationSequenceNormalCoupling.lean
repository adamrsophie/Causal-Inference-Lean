/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Designs.Randomized.PopulationSequenceNormalMeasure
public import CausalInference.Designs.Randomized.Bernoulli

/-!
# Permutation averages for complete randomization

## Main definitions

* `permAverage`: the average of a function over the unit permutations.
* `allocationTotal`: the sum of a vector over the treated units.

## Main results

* `perm_average_comp_eq_complete_expect`: uniform permutation of a fixed allocation
  reproduces complete randomization at its arm size.
* `complete_bernoulli_test_bound`: a bound on the difference of Lipschitz test expectations
  under complete and Bernoulli randomization when both totals use the same scale.

## References

* J. Hájek (1960), Limiting distributions in simple random sampling from a finite population,
  Publications of the Mathematical Institute of the Hungarian Academy of Sciences 5, 361 to 374.
-/

@[expose] public section

namespace CausalInference.Randomized

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem exists_comp_perm_of_numTreated_eq (a b : ι → Bool)
    (h : numTreated a = numTreated b) : ∃ σ : Equiv.Perm ι, a ∘ σ = b := by
  classical
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq
    {i | b i = true} {i | a i = true} h.symm
  refine ⟨σ, funext fun i => ?_⟩
  have hm : a (σ i) = true ↔ b i = true := by
    have hm' : σ i ∈ ({j | a j = true} : Finset ι) ↔
        i ∈ ({j | b j = true} : Finset ι) := by
      rw [← hσ]
      simp only [mem_map_equiv, Equiv.symm_apply_apply]
    simpa using hm'
  cases h₁ : a (σ i) <;> cases h₂ : b i <;> simp_all [Function.comp_apply]

omit [DecidableEq ι] in
/-- The uniformly weighted average of a function of the unit permutation. -/
noncomputable def permAverage (F : Equiv.Perm ι → ℝ) : ℝ :=
  (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ * ∑ σ, F σ

/-- Uniform relabeling of any allocation with `m` treated units gives the expectation
under complete randomization with `m` treated units. -/
theorem perm_average_comp_eq_complete_expect (m : ℕ) (hm : m ≤ Fintype.card ι)
    (a : ι → Bool) (ha : numTreated a = m) (f : (ι → Bool) → ℝ) :
    permAverage (fun σ => f (a ∘ σ)) = (completeDesign m hm).expect f := by
  classical
  let d := completeDesign m hm
  let F (b : ι → Bool) := permAverage (fun σ => f (b ∘ σ))
  have hF (b : ι → Bool) (hb : b ∈ d.support) : F b = F a := by
    obtain ⟨τ, rfl⟩ := exists_comp_perm_of_numTreated_eq a b
      (ha.trans (mem_completeSupport.mp hb).symm)
    unfold F permAverage
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Equiv.Perm ι => f (a ∘ σ))
  have h₁ : d.expect F = F a := by
    rw [d.expect_congr hF, d.expect_const]
  have h₂ : d.expect F = d.expect f := by
    simp only [F, permAverage, d.expect_mul_left, d.expect_sum,
      completeDesign_expect_comp_perm, d, sum_const, card_univ, nsmul_eq_mul]
    have : Nonempty (Equiv.Perm ι) := ⟨Equiv.refl ι⟩
    have hcard : (Fintype.card (Equiv.Perm ι) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Equiv.Perm ι) ≠ 0)
    field_simp
  exact h₁.symm.trans h₂

omit [DecidableEq ι] in
private theorem exists_nested_allocation (m : ℕ) (hm : m ≤ Fintype.card ι) (a : ι → Bool) :
    ∃ b : ι → Bool, numTreated b = m ∧
      ((∀ i, b i = true → a i = true) ∨ (∀ i, a i = true → b i = true)) := by
  classical
  let s : Finset ι := {i | a i = true}
  by_cases h : m ≤ s.card
  · obtain ⟨t, hts, ht⟩ := exists_subset_card_eq h
    refine ⟨fun i => decide (i ∈ t), ?_, Or.inl ?_⟩
    · simpa [numTreated] using ht
    · intro i hi
      simpa [s] using hts (of_decide_eq_true hi)
  · have hc : Fintype.card ι - m ≤ sᶜ.card := by
      rw [card_compl]
      omega
    obtain ⟨t, hts, ht⟩ := exists_subset_card_eq hc
    refine ⟨fun i => decide (i ∈ tᶜ), ?_, Or.inr ?_⟩
    · rw [show numTreated (fun i => decide (i ∈ tᶜ)) = tᶜ.card by
        unfold numTreated
        congr 1
        ext i
        simp]
      rw [card_compl, ht, Nat.sub_sub_self hm]
    · intro i hi
      have hnot : i ∉ t := fun hit => (mem_compl.mp (hts hit)) (by simpa [s] using hi)
      simp [hnot]

omit [DecidableEq ι] in
private noncomputable def nestedAllocation (m : ℕ) (hm : m ≤ Fintype.card ι) (a : ι → Bool) :
    ι → Bool :=
  (exists_nested_allocation m hm a).choose

omit [DecidableEq ι] in
private theorem nestedAllocation_spec (m : ℕ) (hm : m ≤ Fintype.card ι) (a : ι → Bool) :
    numTreated (nestedAllocation m hm a) = m ∧
      ((∀ i, nestedAllocation m hm a i = true → a i = true) ∨
        (∀ i, a i = true → nestedAllocation m hm a i = true)) :=
  (exists_nested_allocation m hm a).choose_spec

omit [DecidableEq ι] in
/-- The sum of a fixed vector over the treated units of an allocation. -/
def allocationTotal (x : ι → ℝ) (a : ι → Bool) : ℝ :=
  ∑ i, treatInd a i * x i

private theorem complete_expect_allocationTotal_sq (x : ι → ℝ) (hx : ∑ i, x i = 0)
    (r : ℕ) (hr : r ≤ Fintype.card ι) (hN : 1 < Fintype.card ι) :
    (completeDesign r hr).expect (fun a => allocationTotal x a ^ 2) =
      r * (1 - r / (Fintype.card ι : ℝ)) * popVar x := by
  let d := completeDesign (ι := ι) r hr
  let p : ℝ := r / Fintype.card ι
  let q : ℝ := r * (r - 1) / (Fintype.card ι * (Fintype.card ι - 1))
  have e (i : ι) : d.inclusionProb i = p :=
    completeDesign_inclusionProb r hr (by omega) i
  have hmean : d.expect (allocationTotal x) = 0 := by
    change d.expect (fun a => ∑ i, treatInd a i * x i) = 0
    rw [d.expect_sum]
    have h (i : ι) : d.expect (fun a => treatInd a i * x i) = x i * p := by
      rw [d.expect_congr (g := fun a => x i * treatInd a i) (fun _ _ => mul_comm _ _),
        d.expect_mul_left, ← Design.inclusionProb, e]
    simp only [h, ← sum_mul, hx, zero_mul]
  have hc (i j : ι) : d.pairInclusionProb i j - d.inclusionProb i * d.inclusionProb j =
      if i = j then p - p * p else q - p * p := by
    split_ifs with hij
    · subst j
      rw [d.pairInclusionProb_self, e]
    · rw [completeDesign_pairInclusionProb r hr hN hij, e, e]
  have hvar := d.variance_eq_of_expect _ _ hmean
  simp only [sub_zero] at hvar
  change d.expect _ = _
  rw [← hvar]
  rw [d.variance_of_linear (allocationTotal x) 0 x (fun _ _ => (zero_add _).symm)]
  simp only [hc]
  rw [sum_sum_ite_eq, hx]
  have hNr : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hp : p - p * p - (q - p * p) =
      r * (1 - (r : ℝ) / Fintype.card ι) / ((Fintype.card ι : ℝ) - 1) := by
    dsimp only [p, q]
    field_simp
    ring
  simp only [hp, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero,
    popVar, popMean, hx, sub_zero]
  ring

omit [DecidableEq ι] in
private theorem allocationTotal_sub_of_nested (x : ι → ℝ) (a b : ι → Bool)
    (h : ∀ i, b i = true → a i = true) :
    allocationTotal x a - allocationTotal x b = allocationTotal x (fun i => a i && !b i) := by
  simp only [allocationTotal, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases ha : a i <;> cases hb : b i <;> simp_all [treatInd]

private theorem perm_average_sq_sub_le_of_nested (x : ι → ℝ) (hx : ∑ i, x i = 0)
    (a b : ι → Bool) (h : ∀ i, b i = true → a i = true) (hN : 1 < Fintype.card ι) :
    permAverage (fun σ => (allocationTotal x (a ∘ σ) - allocationTotal x (b ∘ σ)) ^ 2) ≤
      |(numTreated a : ℝ) - numTreated b| * popVar x := by
  let c (i : ι) : Bool := a i && !b i
  have hdiff (σ : Equiv.Perm ι) :
      allocationTotal x (a ∘ σ) - allocationTotal x (b ∘ σ) =
        allocationTotal x (c ∘ σ) :=
    allocationTotal_sub_of_nested _ _ _ (fun i => h (σ i))
  have hcount : (numTreated c : ℝ) = (numTreated a : ℝ) - numTreated b := by
    simpa only [allocationTotal, mul_one, ← numTreated_eq_sum] using
      (allocationTotal_sub_of_nested (fun _ => 1) a b h).symm
  have hr : numTreated c ≤ Fintype.card ι := card_filter_le _ _
  have hp : 0 ≤ popVar x := popVar_nonneg x hN
  calc
    _ = permAverage (fun σ => allocationTotal x (c ∘ σ) ^ 2) := by simp only [hdiff]
    _ = _ := perm_average_comp_eq_complete_expect (numTreated c) hr c rfl
      (fun w => allocationTotal x w ^ 2)
    _ = (numTreated c : ℝ) * (1 - numTreated c / (Fintype.card ι : ℝ)) * popVar x :=
      complete_expect_allocationTotal_sq x hx _ hr hN
    _ ≤ (numTreated c : ℝ) * popVar x := by
      have hle : 1 - (numTreated c : ℝ) / Fintype.card ι ≤ (1 : ℝ) :=
        sub_le_self _ (by positivity)
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)) hp
    _ = _ := by rw [← hcount, abs_of_nonneg (Nat.cast_nonneg _)]

private theorem perm_average_sq_sub_le (x : ι → ℝ) (hx : ∑ i, x i = 0)
    (m : ℕ) (hm : m ≤ Fintype.card ι) (a : ι → Bool) (hN : 1 < Fintype.card ι) :
    permAverage (fun σ => (allocationTotal x (a ∘ σ) -
      allocationTotal x (nestedAllocation m hm a ∘ σ)) ^ 2) ≤
      |(numTreated a : ℝ) - m| * popVar x := by
  obtain ⟨hc, h | h⟩ := nestedAllocation_spec m hm a
  · simpa only [hc] using perm_average_sq_sub_le_of_nested x hx a _ h hN
  · have hflip (u v : ℝ) : (u - v) ^ 2 = (v - u) ^ 2 := by ring
    have heq : (fun σ : Equiv.Perm ι => (allocationTotal x (a ∘ σ) -
        allocationTotal x (nestedAllocation m hm a ∘ σ)) ^ 2) =
        fun (σ : Equiv.Perm ι) => (allocationTotal x (nestedAllocation m hm a ∘ σ) -
          allocationTotal x (a ∘ σ)) ^ 2 := funext fun _ => hflip _ _
    rw [heq]
    simpa only [hc, abs_sub_comm (m : ℝ)] using
      perm_average_sq_sub_le_of_nested x hx _ a h hN

private theorem perm_average_const (c : ℝ) :
    permAverage (fun (_ : Equiv.Perm ι) => c) = c := by
  have : Nonempty (Equiv.Perm ι) := ⟨Equiv.refl ι⟩
  have h : (Fintype.card (Equiv.Perm ι) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Equiv.Perm ι) ≠ 0)
  simp [permAverage, h]

private theorem perm_average_mono {f g : Equiv.Perm ι → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    permAverage f ≤ permAverage g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => h σ) (by positivity)

private theorem bernoulli_expect_comp_perm (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Equiv.Perm ι) (f : (ι → Bool) → ℝ) :
    (bernoulliDesign p hp hp').expect (fun a => f (a ∘ σ)) =
      (bernoulliDesign p hp hp').expect f := by
  let e : (ι → Bool) ≃ (ι → Bool) := Equiv.arrowCongr σ.symm (Equiv.refl Bool)
  have hw (a : ι → Bool) : bernoulliWeight p (e a) = bernoulliWeight p a :=
    Equiv.prod_comp σ (fun i => if a i then p else 1 - p)
  have hs := Equiv.sum_comp e (fun a => bernoulliWeight p a * f a)
  change (∑ a, bernoulliWeight p (e a) * f (e a)) = _ at hs
  simp only [hw] at hs
  exact hs

private theorem bernoulli_expect_perm_average (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (f : (ι → Bool) → ℝ) :
    (bernoulliDesign p hp hp').expect (fun a => permAverage (fun σ => f (a ∘ σ))) =
      (bernoulliDesign p hp hp').expect f := by
  simp only [permAverage, Design.expect_mul_left, Design.expect_sum,
    bernoulli_expect_comp_perm]
  exact perm_average_const _

/-- The difference of test expectations under complete and Bernoulli randomization is
controlled by the expected arm-size discrepancy. The same normalization is used for both
totals. The inequality holds at any positive smoothing scale `δ`. -/
theorem complete_bernoulli_test_bound (x : ι → ℝ) (hx : ∑ i, x i = 0)
    (hN : 1 < Fintype.card ι) (m : ℕ) (hm : m ≤ Fintype.card ι)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (s δ L : ℝ) (hs : 0 < s) (hδ : 0 < δ)
    (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : ∀ u v, |f u - f v| ≤ L * |u - v|) :
    |(completeDesign m hm).expect (fun a => f (allocationTotal x a / s)) -
      (bernoulliDesign p hp hp').expect (fun a => f (allocationTotal x a / s))| ≤
      L * δ + (L * popVar x / (4 * δ * s ^ 2)) *
        (bernoulliDesign (ι := ι) p hp hp').expect (fun a => |(numTreated a : ℝ) - m|) := by
  let d := bernoulliDesign (ι := ι) p hp hp'
  let e := completeDesign (ι := ι) m hm
  let F (a : ι → Bool) := f (allocationTotal x a / s)
  let X (a : ι → Bool) (σ : Equiv.Perm ι) := allocationTotal x (a ∘ σ)
  let Y (a : ι → Bool) (σ : Equiv.Perm ι) :=
    allocationTotal x (nestedAllocation m hm a ∘ σ)
  have he (a : ι → Bool) : permAverage (fun σ => f (Y a σ / s)) = e.expect F :=
    perm_average_comp_eq_complete_expect m hm _ (nestedAllocation_spec m hm a).1 F
  have hd : d.expect (fun a => permAverage (fun σ => f (X a σ / s))) = d.expect F :=
    bernoulli_expect_perm_average p hp hp' F
  have hcoef : 0 ≤ L / (4 * δ * s ^ 2) := by positivity
  have htest (a : ι → Bool) (σ : Equiv.Perm ι) :
      |f (Y a σ / s) - f (X a σ / s)| ≤
        L * δ + L / (4 * δ * s ^ 2) * (X a σ - Y a σ) ^ 2 := by
    refine (hf _ _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos hs, abs_sub_comm (Y a σ)]
    set u := |X a σ - Y a σ|
    have hu : (X a σ - Y a σ) ^ 2 = u ^ 2 := (sq_abs _).symm
    have hu' : u / s ≤ δ + u ^ 2 / (4 * δ * s ^ 2) := by
      field_simp
      nlinarith only [sq_nonneg (s * δ * 2 - u)]
    rw [hu]
    convert mul_le_mul_of_nonneg_left hu' hL using 1
    ring
  have havg (a : ι → Bool) (c : ℝ) (hc : |c| ≤ 1) :
      c * (e.expect F - permAverage (fun σ => f (X a σ / s))) ≤
        L * δ + (L * popVar x / (4 * δ * s ^ 2)) * |(numTreated a : ℝ) - m| := by
    rw [← he a, show c * (permAverage (fun σ => f (Y a σ / s)) -
        permAverage (fun σ => f (X a σ / s))) =
      permAverage (fun σ => c * (f (Y a σ / s) - f (X a σ / s))) by
        simp only [permAverage, mul_sub, sum_sub_distrib, ← mul_sum]
        ring]
    calc
      _ ≤ permAverage (fun σ => L * δ + L / (4 * δ * s ^ 2) * (X a σ - Y a σ) ^ 2) :=
        perm_average_mono fun σ => (le_abs_self _).trans
          (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (htest a σ))
      _ = L * δ + L / (4 * δ * s ^ 2) *
          permAverage (fun σ => (X a σ - Y a σ) ^ 2) := by
        have hcst := perm_average_const (ι := ι) (L * δ)
        simp only [permAverage, sum_add_distrib, mul_add, ← mul_sum] at hcst ⊢
        rw [hcst]
        ring
      _ ≤ _ := by
        rw [show L * popVar x / (4 * δ * s ^ 2) * |(numTreated a : ℝ) - m| =
            L / (4 * δ * s ^ 2) * (|(numTreated a : ℝ) - m| * popVar x) by ring]
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          (perm_average_sq_sub_le x hx m hm a hN) hcoef) _
  change |e.expect F - d.expect F| ≤ _
  have hfinish (c : ℝ) (hc : |c| ≤ 1) : c * (e.expect F - d.expect F) ≤
      L * δ + (L * popVar x / (4 * δ * s ^ 2)) * d.expect (fun a => |(numTreated a : ℝ) - m|) := by
    rw [← hd, ← d.expect_const (e.expect F), ← d.expect_sub, ← d.expect_mul_left,
      ← d.expect_mul_left, ← d.expect_const (L * δ), ← d.expect_add]
    exact d.expect_mono fun a _ => havg a c hc
  exact abs_le.mpr ⟨by linarith only [hfinish (-1) (by norm_num)],
    by simpa only [one_mul] using hfinish 1 (by norm_num)⟩

end CausalInference.Randomized
