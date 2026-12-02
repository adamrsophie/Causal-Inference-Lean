/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ComponentInteraction

/-!
# Component network meta-analysis: unanchored additive models

**Anchors.** The anchored additive model with anchor `z` measures every treatment against `z`:
`θ_X - θ_z = ∑_{c ∈ X} (θ_c - θ_z)` for a combination `X` of single-component treatments. This
can hold for at most one anchor: if it holds for anchors `y` and `z`, both outside a combination
of `m` components, then `(m - 1) (θ_y - θ_z) = 0` (`sub_mul_eq_zero_of_anchored`), so
`θ_y = θ_z` when `m ≥ 2` (`eq_of_anchored_of_two_le`). The unanchored model gives the anchor its
own component; the anchored model is the unanchored model with that component dropped, that is
with the anchor effect `0` (`componentDesign_dropColumn_mulVec`). The anchored design is a linear
transform of the unanchored one, so the unanchored model fits at least as well as the model
anchored at any of its components (`networkQ_le_dropColumn`).

**The arm-level model.** Arms `j` of studies `s j` receive treatments `t j`. The arm-level additive
model with study baselines `α` has arm means `α_{s j} + (C γ)_{t j}` (`armMean`). A linear function
`c · γ` of the component effects is identified in this model exactly when it is estimable in the
contrast model whose comparisons are the pairs of arms of the same study
(`armMean_identified_iff`): the arm-level model identifies what the contrast model identifies, and
in a disconnected network no more.

**The common baseline assumption.** With a baseline common to all studies, `α_{s} = μ`, every
relative effect `θ_{t j'} - θ_{t j}` is identified, across studies as well
(`armMean_const_identified`). An estimator `w · Y` that is unbiased for `c · γ` under the common
baseline has, under study baselines `α`, the bias `∑_j w_j α_{s j}`
(`dotProduct_armMean_of_unbiased`). The bias vanishes for every `α` exactly when the weights of
each study sum to zero (`forall_bias_eq_zero_iff`). For two single-arm studies of treatments `a`
and `b`, the difference of the arm means has bias `α₂ - α₁` (`twoStudies_bias`).

## Main definitions

* `dropColumn`, `columnEmbedding`: the anchored combination matrix.
* `armMean`: the arm means of the arm-level model.
* `ArmPair`, `armTail`, `armHead`: the contrast network of the pairs of arms of the same study.

## Main results

* `sub_mul_eq_zero_of_anchored`, `eq_of_anchored_of_two_le`.
* `componentDesign_dropColumn_mulVec`, `networkQ_le_dropColumn`.
* `armMean_identified_iff`, `armMean_const_identified`.
* `dotProduct_armMean_of_unbiased`, `forall_bias_eq_zero_iff`, `twoStudies_bias`.

## References

* A. Wigle and A. Béliveau, *Bayesian unanchored additive models for component network
  meta-analysis*, Statistics in Medicine 41 (2022).
* G. Rücker, S. Schmitz and G. Schwarzer, *Component network meta-analysis compared to a
  matching method in a disconnected network: a case study*, Biometrical Journal 63 (2021).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix

/-! ### At most one anchor -/

/-- **Additivity holds for at most one anchor**: if the levels are additive with anchor `z` and
with anchor `y` for a combination `X` of the components in `S`, a set of `m` components containing
neither anchor, then `(m - 1) (θ_y - θ_z) = 0`. -/
theorem sub_mul_eq_zero_of_anchored {ι : Type*} (S : Finset ι) (θ : ι → ℝ) (θX θy θz : ℝ)
    (hz : θX - θz = ∑ c ∈ S, (θ c - θz)) (hy : θX - θy = ∑ c ∈ S, (θ c - θy)) :
    ((S.card : ℝ) - 1) * (θy - θz) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hz hy
  linarith

/-- With a combination of at least two components, additivity with two anchors forces the two
anchors to have the same level. -/
theorem eq_of_anchored_of_two_le {ι : Type*} (S : Finset ι) (hS : 2 ≤ S.card) (θ : ι → ℝ)
    (θX θy θz : ℝ) (hz : θX - θz = ∑ c ∈ S, (θ c - θz))
    (hy : θX - θy = ∑ c ∈ S, (θ c - θy)) : θy = θz := by
  have h := sub_mul_eq_zero_of_anchored S θ θX θy θz hz hy
  have hm : (S.card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
    linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hm)

/-! ### The anchored model is nested in the unanchored model -/

section Anchor

variable {E K Comp : Type*} [Fintype K] [DecidableEq K] [Fintype Comp] [DecidableEq Comp]

/-- The **anchored combination matrix** with anchor component `z`: the columns other than `z`. -/
def dropColumn (C : Matrix K Comp ℝ) (z : Comp) : Matrix K {c // c ≠ z} ℝ :=
  Matrix.of fun k c => C k c.1

/-- The embedding of the components other than `z`. -/
def columnEmbedding (z : Comp) : Matrix Comp {c // c ≠ z} ℝ :=
  Matrix.of fun c c' => if c = c'.1 then 1 else 0

omit [Fintype K] [DecidableEq K] in
theorem dropColumn_eq_mul (C : Matrix K Comp ℝ) (z : Comp) :
    dropColumn C z = C * columnEmbedding z := by
  ext k c'
  rw [Matrix.mul_apply]
  simp [dropColumn, columnEmbedding]

/-- **The anchored model is the unanchored model with anchor effect zero**: the anchored mean
vector of `δ` is the unanchored mean vector of the effects that extend `δ` by `0` at `z`. -/
theorem componentDesign_dropColumn_mulVec (tail head : E → K) (C : Matrix K Comp ℝ) (z : Comp)
    (δ : {c // c ≠ z} → ℝ) :
    componentDesign tail head (dropColumn C z) *ᵥ δ =
      componentDesign tail head C *ᵥ (fun c => if h : c = z then 0 else δ ⟨c, h⟩) := by
  have hδ : columnEmbedding z *ᵥ δ = fun c => if h : c = z then 0 else δ ⟨c, h⟩ := by
    funext c
    simp only [columnEmbedding, mulVec, dotProduct, of_apply, ite_mul, one_mul, zero_mul]
    by_cases h : c = z
    · subst h
      simp only [dite_true]
      exact Finset.sum_eq_zero fun i _ => by simp [Ne.symm i.2]
    · simp only [h, dite_false]
      rw [Finset.sum_eq_single ⟨c, h⟩ (fun i _ hi => by
        simp only [ite_eq_right_iff]
        exact fun e => absurd (Subtype.ext e.symm) hi) (fun hn => absurd (Finset.mem_univ _) hn)]
      simp
  rw [dropColumn_eq_mul, componentDesign, componentDesign, ← Matrix.mul_assoc, ← mulVec_mulVec,
    hδ]

/-- **The unanchored model fits at least as well as every anchored model**: if the unanchored
design has full column rank, its Q statistic is at most that of the model anchored at any
component `z`. -/
theorem networkQ_le_dropColumn [Fintype E] [DecidableEq E] {tail head : E → K}
    {C : Matrix K Comp ℝ} {V : Matrix E E ℝ} (hV : V.PosDef)
    (hX : Function.Injective (componentDesign tail head C).mulVec) (z : Comp) (y : E → ℝ) :
    networkQ (componentDesign tail head C) V y ≤
      networkQ (componentDesign tail head (dropColumn C z)) V y :=
  networkQ_le_of_mul hV hX
    (by rw [dropColumn_eq_mul, componentDesign, componentDesign, Matrix.mul_assoc]) y

end Anchor

/-! ### The arm-level model -/

section Arm

variable {A S K Comp : Type*} [Fintype Comp]

/-- The **arm means of the arm-level additive model**: arm `j` of study `s j` receiving treatment
`t j` has mean `α_{s j} + (C γ)_{t j}` for study baselines `α` and component effects `γ`. -/
def armMean (s : A → S) (t : A → K) (C : Matrix K Comp ℝ) (α : S → ℝ) (γ : Comp → ℝ) :
    A → ℝ :=
  fun j => α (s j) + (C *ᵥ γ) (t j)

/-- The **pairs of arms of the same study**, the comparisons of the contrast network of the arms. -/
abbrev ArmPair (s : A → S) : Type _ := {x : A × A // s x.1 = s x.2}

/-- The first treatment of a pair of arms. -/
def armTail (s : A → S) (t : A → K) : ArmPair s → K := fun x => t x.1.1

/-- The second treatment of a pair of arms. -/
def armHead (s : A → S) (t : A → K) : ArmPair s → K := fun x => t x.1.2

/-- **The arm-level model identifies what the contrast model identifies**: with free study
baselines, `c · γ` takes the same value for all parameters with the same arm means exactly when
`c` lies in the row space of the contrast design of the pairs of arms of the same study. -/
theorem armMean_identified_iff [Fintype A] [DecidableEq S] [Fintype K] [DecidableEq K]
    (s : A → S) (t : A → K) (C : Matrix K Comp ℝ) (c : Comp → ℝ) :
    (∀ α γ α' γ', armMean s t C α γ = armMean s t C α' γ' → c ⬝ᵥ γ = c ⬝ᵥ γ') ↔
      IsLinearEstimable (componentDesign (armTail s t) (armHead s t) C) c := by
  rw [isEstimable_iff_identified]
  constructor
  · intro h γ γ' hγ
    have hpair : ∀ j j', s j = s j' →
        (C *ᵥ γ) (t j) - (C *ᵥ γ') (t j) = (C *ᵥ γ) (t j') - (C *ᵥ γ') (t j') := by
      intro j j' hjj
      have := congrFun hγ ⟨(j, j'), hjj⟩
      rw [componentDesign_mulVec_apply, componentDesign_mulVec_apply] at this
      simp only [armTail, armHead] at this
      linarith
    let α' : S → ℝ := fun σ =>
      if hσ : ∃ j, s j = σ then (C *ᵥ γ) (t hσ.choose) - (C *ᵥ γ') (t hσ.choose) else 0
    classical
    refine h 0 γ α' γ' (funext fun j => ?_)
    have hex : ∃ j', s j' = s j := ⟨j, rfl⟩
    simp only [armMean, Pi.zero_apply, zero_add, α', hex, dite_true]
    have := hpair _ _ hex.choose_spec
    linarith
  · intro h α γ α' γ' hm
    apply h
    funext x
    obtain ⟨⟨j, j'⟩, hjj⟩ := x
    rw [componentDesign_mulVec_apply, componentDesign_mulVec_apply]
    have h1 := congrFun hm j
    have h2 := congrFun hm j'
    simp only [armMean] at h1 h2
    simp only [armTail, armHead]
    rw [← hjj] at h2
    linarith

/-- **A common baseline identifies every relative effect**: if all studies share the baseline,
the relative effect of the treatments of any two arms, in the same study or not, takes the same
value for all parameters with the same arm means. -/
theorem armMean_const_identified (s : A → S) (t : A → K) (C : Matrix K Comp ℝ) (j j' : A)
    (μ μ' : ℝ) (γ γ' : Comp → ℝ)
    (h : armMean s t C (fun _ => μ) γ = armMean s t C (fun _ => μ') γ') :
    (C *ᵥ γ) (t j') - (C *ᵥ γ) (t j) = (C *ᵥ γ') (t j') - (C *ᵥ γ') (t j) := by
  have h1 := congrFun h j
  have h2 := congrFun h j'
  simp only [armMean] at h1 h2
  linarith

/-- **The bias of an estimator built on the common baseline assumption**: if `w · Y` has mean
`c · γ` whenever the studies share a baseline, then under study baselines `α` its mean is
`c · γ + ∑_j w_j α_{s j}`. -/
theorem dotProduct_armMean_of_unbiased [Fintype A] {s : A → S} {t : A → K}
    {C : Matrix K Comp ℝ} {w : A → ℝ} {c : Comp → ℝ}
    (h : ∀ μ γ, w ⬝ᵥ armMean s t C (fun _ => μ) γ = c ⬝ᵥ γ) (α : S → ℝ) (γ : Comp → ℝ) :
    w ⬝ᵥ armMean s t C α γ = c ⬝ᵥ γ + w ⬝ᵥ (fun j => α (s j)) := by
  have h0 := h 0 γ
  have hsplit : armMean s t C α γ = (fun j => α (s j)) + armMean s t C (fun _ => 0) γ := by
    funext j; simp [armMean]
  rw [hsplit, dotProduct_add, h0, add_comm]

/-- **When the bias vanishes for all study baselines**: `∑_j w_j α_{s j} = 0` for every `α`
exactly when the weights of each study sum to zero. -/
theorem forall_bias_eq_zero_iff [Fintype A] [DecidableEq S] (s : A → S) (w : A → ℝ) :
    (∀ α : S → ℝ, w ⬝ᵥ (fun j => α (s j)) = 0) ↔
      ∀ σ, ∑ j ∈ Finset.univ.filter (fun j => s j = σ), w j = 0 := by
  have key : ∀ α : S → ℝ, w ⬝ᵥ (fun j => α (s j)) =
      ∑ σ ∈ Finset.univ.image s, α σ * ∑ j ∈ Finset.univ.filter (fun j => s j = σ), w j := by
    intro α
    rw [dotProduct, ← Finset.sum_fiberwise_of_maps_to (g := s) (t := Finset.univ.image s)
      (fun j _ => Finset.mem_image_of_mem s (Finset.mem_univ j))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2, mul_comm]
  constructor
  · intro h σ
    by_cases hσ : σ ∈ Finset.univ.image s
    · have := key (fun σ' => if σ' = σ then 1 else 0)
      rw [h (fun σ' => if σ' = σ then 1 else 0), Finset.sum_eq_single σ] at this
      · simpa using this.symm
      · intro b _ hb; simp [hb]
      · intro h'; exact absurd hσ h'
    · refine Finset.sum_eq_zero fun j hj => absurd ?_ hσ
      rw [← (Finset.mem_filter.1 hj).2]
      exact Finset.mem_image_of_mem s (Finset.mem_univ j)
  · intro h α
    rw [key]
    exact Finset.sum_eq_zero fun σ _ => by rw [h σ, mul_zero]

end Arm

/-! ### Two single-arm studies -/

/-- The two single-arm studies: arm `0` in study `0` and arm `1` in study `1`. -/
def twoStudiesStudy : Fin 2 → Fin 2 := id

/-- **The bias of the unanchored comparison of two single-arm studies**: arms of treatments `a`
and `b` in different studies; the difference `Y₁ - Y₀` of the arm means is unbiased for
`θ_b - θ_a` under a common baseline, and under study baselines `α` its mean is
`θ_b - θ_a + (α₁ - α₀)`. -/
theorem twoStudies_bias {K Comp : Type*} [Fintype Comp] (C : Matrix K Comp ℝ) (a b : K) :
    (∀ μ γ, ![-1, 1] ⬝ᵥ armMean twoStudiesStudy ![a, b] C (fun _ => μ) γ =
        treatmentContrast C a b ⬝ᵥ γ) ∧
    ∀ α γ, ![-1, 1] ⬝ᵥ armMean twoStudiesStudy ![a, b] C α γ =
        treatmentContrast C a b ⬝ᵥ γ + (α 1 - α 0) := by
  refine ⟨fun μ γ => ?_, fun α γ => ?_⟩ <;>
  · rw [treatmentContrast_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, armMean, twoStudiesStudy]
    ring

end NetworkMetaAnalysis

end CausalInference
