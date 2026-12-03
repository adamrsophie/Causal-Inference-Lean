/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.IndirectComparison.AnchoredBias
public import CausalInference.Basic.FiniteDistribution

/-!
# Effect modifiers distributed differently across comparisons

A network of treatments `K` is compared in studies whose study-level covariate `c` takes values
in a finite type `C`. On the analysis scale (for instance log odds) treatment `t` has conditional
mean `θ t c` at covariate value `c`, so the conditional relative effect of `t` against `s` is
`linkContrast id (θ s) (θ t) c = θ t c - θ s c`. Studies comparing `s` with `t` have covariate law
`q`, and their pooled relative effect is the mean conditional effect under `q`
(`pooledContrast`). The indirect comparison of `c` with `b` through the common comparator `a`
subtracts the pooled effect of `b` against `a` from the pooled effect of `c` against `a`
(`indirectContrast`); its target in a population with covariate law `π` is the mean conditional
effect of `c` against `b` under `π`.

In the vocabulary of directed acyclic graphs (Jansen, Schmid and Salanti, 2012) the node of the
comparison type points to the node of the relative effect, and a covariate whose law differs
between comparison types and that modifies the relative effect opens a back-door path; see
`ComparisonGraphBias.lean`.

## Main definitions

* `pooledContrast θ q s t`: the mean of the conditional effect of `t` against `s` under `q`.
* `indirectContrast θ qab qac a b c`: `pooledContrast θ qac a c - pooledContrast θ qab a b`.

## Main results

* `indirectContrast_sub_target`: the bias of the indirect comparison is
  `(E_ac - E_π)[θ c - θ a] - (E_ab - E_π)[θ b - θ a]`; `indirectContrast_sub_target_eq_integral`
  shows that it is the anchored bias decomposition `anchoredEstimand_sub_linkConditional` of the
  covariate laws seen as measures.
* `indirectContrast_eq_target_of_map_fst_eq`: a covariate `w` that is prognostic but does not
  modify the relative effects causes no bias, however imbalanced its law: only the laws of the
  effect modifiers `x` matter (through `anchoredBias_eq_of_map_fst_eq`).
* `indirectContrast_sub_target_linear`: under a linear modification of the effect by a covariate
  summary `m`, the bias is `γ_ac (m_ac - m_π) - γ_ab (m_ab - m_π)` with the interactions
  `γ_at = β t - β a`.
* `forall_indirectContrast_eq_iff`: the indirect comparison is unbiased for every model of the
  conditional means exactly when both covariate laws equal the target law.
* `forall_indirectContrast_eq_iff_of_shared`: when the conditional effect of `c` against `b` is
  the same at every covariate value (shared modification of the effects against `a`), the
  indirect comparison is unbiased for every such model exactly when the two covariate laws agree;
  the target law no longer matters, but an imbalance between the studies comparing `a` with `b`
  and those comparing `a` with `c` still biases.

## References

* J. P. Jansen, C. H. Schmid and G. Salanti, Directed acyclic graphs can help understand bias in
  indirect and mixed treatment comparisons, *Journal of Clinical Epidemiology* 65 (2012) 798 to
  807.
-/

@[expose] public section

namespace CausalInference

namespace ComparisonGraph

open MeasureTheory IndirectComparison EffectMeasure

variable {K C : Type*} [Fintype C]

/-- The pooled relative effect of `t` against `s` in studies with covariate law `q`: the mean of
the conditional effect `θ t c - θ s c`. -/
noncomputable def pooledContrast (θ : K → C → ℝ) (q : FiniteDist C) (s t : K) : ℝ :=
  q.expect (linkContrast id (θ s) (θ t))

/-- The indirect comparison of `c` with `b` through `a`: the pooled effect of `c` against `a`
minus the pooled effect of `b` against `a`. -/
noncomputable def indirectContrast (θ : K → C → ℝ) (qab qac : FiniteDist C) (a b c : K) : ℝ :=
  pooledContrast θ qac a c - pooledContrast θ qab a b

theorem pooledContrast_eq_sum (θ : K → C → ℝ) (q : FiniteDist C) (s t : K) :
    pooledContrast θ q s t = ∑ x, q x * (θ t x - θ s x) := rfl

/-- The pooled effects of a common covariate law are consistent:
`pooledContrast θ q s t = pooledContrast θ q s u + pooledContrast θ q u t`. -/
theorem pooledContrast_add (θ : K → C → ℝ) (q : FiniteDist C) (s u t : K) :
    pooledContrast θ q s u + pooledContrast θ q u t = pooledContrast θ q s t := by
  simp only [pooledContrast_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **The bias of the indirect comparison.** -/
theorem indirectContrast_sub_target (θ : K → C → ℝ) (qab qac π : FiniteDist C) (a b c : K) :
    indirectContrast θ qab qac a b c - pooledContrast θ π b c =
      (pooledContrast θ qac a c - pooledContrast θ π a c) -
        (pooledContrast θ qab a b - pooledContrast θ π a b) := by
  rw [indirectContrast, ← pooledContrast_add θ π a b c]
  ring

/-- **The bias is the anchored bias decomposition.** With the covariate laws seen as measures,
the bias of the indirect comparison is the right side of
`anchoredEstimand_sub_linkConditional`, with `a` as the common comparator. -/
theorem indirectContrast_sub_target_eq_integral [MeasurableSpace C] [MeasurableSingletonClass C]
    (θ : K → C → ℝ) (qab qac π : FiniteDist C) (a b c : K) :
    indirectContrast θ qab qac a b c - pooledContrast θ π b c =
      (∫ x, linkContrast id (θ b) (θ a) x ∂qab.toMeasure -
          ∫ x, linkContrast id (θ b) (θ a) x ∂π.toMeasure) -
        (∫ x, linkContrast id (θ c) (θ a) x ∂qac.toMeasure -
          ∫ x, linkContrast id (θ c) (θ a) x ∂π.toMeasure) := by
  rw [← anchoredEstimand_sub_linkConditional Integrable.of_finite Integrable.of_finite
    Integrable.of_finite Integrable.of_finite]
  simp only [linkConditional, FiniteDist.integral_toMeasure, indirectContrast, pooledContrast,
    FiniteDist.expect, linkContrast, id]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- **Balanced covariate laws give no bias.** -/
theorem indirectContrast_eq_target_of_eq (θ : K → C → ℝ) (π : FiniteDist C) (a b c : K) :
    indirectContrast θ π π a b c = pooledContrast θ π b c := by
  rw [indirectContrast, ← pooledContrast_add θ π a b c]
  ring

/-! ### Prognostic covariates and effect modifiers -/

section Prognostic

variable {X W : Type*} [Fintype X] [Fintype W] [DecidableEq X] [MeasurableSpace X]
  [MeasurableSingletonClass X] [MeasurableSpace W] [MeasurableSingletonClass W]

/-- **Only the laws of the effect modifiers matter.** Split the covariate as `(x, w)` and suppose
that the conditional effects of `b` and of `c` against `a` depend on `x` alone (`w` may be
prognostic: it may move every arm, but it does not modify the effects). Then the bias of the
indirect comparison depends on the covariate laws only through the laws of `x`. -/
theorem indirectContrast_sub_target_eq_of_map_fst_eq (θ : K → X × W → ℝ) (a b c : K)
    {τb τc : X → ℝ} (hb : ∀ x w, θ b (x, w) - θ a (x, w) = τb x)
    (hc : ∀ x w, θ c (x, w) - θ a (x, w) = τc x) {qab qac π qab' qac' π' : FiniteDist (X × W)}
    (eab : qab.map Prod.fst = qab'.map Prod.fst) (eac : qac.map Prod.fst = qac'.map Prod.fst)
    (eπ : π.map Prod.fst = π'.map Prod.fst) :
    indirectContrast θ qab qac a b c - pooledContrast θ π b c =
      indirectContrast θ qab' qac' a b c - pooledContrast θ π' b c := by
  rw [indirectContrast_sub_target_eq_integral, indirectContrast_sub_target_eq_integral]
  have h₁ : ∀ x w, linkContrast id (θ b) (θ a) (x, w) = -τb x := fun x w => by
    simp only [linkContrast, id, ← hb x w]; ring
  have h₂ : ∀ x w, linkContrast id (θ c) (θ a) (x, w) = -τc x := fun x w => by
    simp only [linkContrast, id, ← hc x w]; ring
  have m : ∀ f : X → ℝ, Measurable f := fun f => measurable_of_countable f
  have hmap : ∀ q q' : FiniteDist (X × W), q.map Prod.fst = q'.map Prod.fst →
      q.toMeasure.map Prod.fst = q'.toMeasure.map Prod.fst := fun q q' h => by
    rw [← FiniteDist.toMeasure_map, ← FiniteDist.toMeasure_map, h]
  exact anchoredBias_eq_of_map_fst_eq h₁ h₂ (m _) (m _) (hmap _ _ eab) (hmap _ _ eac)
    (hmap _ _ eπ)

/-- **A prognostic covariate that is not an effect modifier does not bias**, however imbalanced: if
the conditional effects depend on `x` alone and the laws of `x` in the studies comparing `a` with
`b` and in those comparing `a` with `c` equal the target law of `x`, the indirect comparison has no
bias. -/
theorem indirectContrast_eq_target_of_map_fst_eq (θ : K → X × W → ℝ) (a b c : K)
    {τb τc : X → ℝ} (hb : ∀ x w, θ b (x, w) - θ a (x, w) = τb x)
    (hc : ∀ x w, θ c (x, w) - θ a (x, w) = τc x) {qab qac π : FiniteDist (X × W)}
    (eab : qab.map Prod.fst = π.map Prod.fst) (eac : qac.map Prod.fst = π.map Prod.fst) :
    indirectContrast θ qab qac a b c = pooledContrast θ π b c := by
  have h := indirectContrast_sub_target_eq_of_map_fst_eq θ a b c hb hc eab eac
    (rfl : π.map Prod.fst = π.map Prod.fst)
  rw [indirectContrast_eq_target_of_eq, sub_self] at h
  exact sub_eq_zero.1 h

end Prognostic

/-! ### Linear effect modification -/

/-- **The bias under linear effect modification.** Let `θ t x = μ t + β t * m x + ρ x`, with a
common prognostic part `ρ` and the covariate summary `m` modifying the effects through the
coefficients `β`. With the interactions `γ_ab = β b - β a`, `γ_ac = β c - β a` and the mean
summaries `m_ab`, `m_ac`, `m_π` of the three laws, the bias of the indirect comparison is
`γ_ac (m_ac - m_π) - γ_ab (m_ab - m_π)`. -/
theorem indirectContrast_sub_target_linear (μ β : K → ℝ) (m ρ : C → ℝ)
    (qab qac π : FiniteDist C) (a b c : K) :
    indirectContrast (fun t x => μ t + β t * m x + ρ x) qab qac a b c -
        pooledContrast (fun t x => μ t + β t * m x + ρ x) π b c =
      (β c - β a) * (qac.expect m - π.expect m) - (β b - β a) * (qab.expect m - π.expect m) := by
  rw [indirectContrast_sub_target]
  have e : ∀ (q : FiniteDist C) (s t : K),
      pooledContrast (fun t x => μ t + β t * m x + ρ x) q s t =
        (μ t - μ s) + (β t - β s) * q.expect m := by
    intro q s t
    simp only [pooledContrast_eq_sum, FiniteDist.expect, Finset.mul_sum]
    have h1 : ∑ x, q x * (μ t - μ s) = μ t - μ s := by
      rw [← Finset.sum_mul, q.sum_eq_one, one_mul]
    rw [← h1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e, e, e, e]
  ring

/-! ### When is the indirect comparison unbiased? -/

/-- **Unbiased for every model iff the covariate laws are those of the target.** Let `a`, `b`,
`c` be distinct. The indirect comparison equals the target for every choice of the conditional
means `θ` exactly when the covariate laws of the studies comparing `a` with `b` and of those
comparing `a` with `c` both equal the target law. -/
theorem forall_indirectContrast_eq_iff {a b c : K}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (qab qac π : FiniteDist C) :
    (∀ θ : K → C → ℝ, indirectContrast θ qab qac a b c = pooledContrast θ π b c) ↔
      (∀ x, qab x = π x) ∧ ∀ x, qac x = π x := by
  classical
  constructor
  · intro h
    -- indicator models: `θ` is the indicator of `x` at one treatment and `0` elsewhere
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have := h fun s y => if s = b then (if y = x then 1 else 0) else 0
      simp [indirectContrast, pooledContrast_eq_sum, hab, hbc.symm] at this
      linarith
    · have := h fun s y => if s = c then (if y = x then 1 else 0) else 0
      simp [indirectContrast, pooledContrast_eq_sum, hac, hbc] at this
      linarith
  · rintro ⟨h1, h2⟩ θ
    rw [FiniteDist.ext h1, FiniteDist.ext h2, indirectContrast_eq_target_of_eq]

/-- **Shared effect modification.** If the conditional effect of `c` against `b` does not depend
on the covariate, the bias of the indirect comparison is `(E_ac - E_ab)[θ c - θ a]`: it does not
involve the target law. -/
theorem indirectContrast_sub_target_of_shared (θ : K → C → ℝ) (qab qac π : FiniteDist C)
    (a b c : K) {d : ℝ} (hd : ∀ x, θ c x - θ b x = d) :
    indirectContrast θ qab qac a b c - pooledContrast θ π b c =
      pooledContrast θ qac a c - pooledContrast θ qab a c := by
  have hπ : ∀ q : FiniteDist C, pooledContrast θ q b c = d := fun q => by
    simp only [pooledContrast_eq_sum, hd, ← Finset.sum_mul, q.sum_eq_one, one_mul]
  rw [indirectContrast, hπ, ← pooledContrast_add θ qab a b c, hπ]
  ring

/-- **Under shared modification, unbiased iff the two study laws agree.** Let `a ≠ b` and
`a ≠ c`. Among the
models in which the conditional effect of `c` against `b` is a constant, the indirect comparison
is unbiased for all of them exactly when the covariate laws of the studies comparing `a` with
`b` and of those comparing `a` with `c` agree. -/
theorem forall_indirectContrast_eq_iff_of_shared {a b c : K}
    (hab : a ≠ b) (hac : a ≠ c) (qab qac π : FiniteDist C) :
    (∀ θ : K → C → ℝ, (∃ d, ∀ x, θ c x - θ b x = d) →
        indirectContrast θ qab qac a b c = pooledContrast θ π b c) ↔ ∀ x, qab x = qac x := by
  classical
  constructor
  · intro h x
    -- the model with `θ a = -1{x}` and `θ b = θ c = 0`
    let θ : K → C → ℝ := fun s y => if s = a then -(if y = x then 1 else 0) else 0
    have hθ : ∃ d, ∀ y, θ c y - θ b y = d := ⟨0, fun y => by
      simp [θ, Ne.symm hac, Ne.symm hab]⟩
    have h1 := h θ hθ
    have h2 := indirectContrast_sub_target_of_shared θ qab qac π a b c
      (Classical.choose_spec hθ)
    rw [h1, sub_self] at h2
    simp [θ, pooledContrast_eq_sum, hac.symm] at h2
    linarith
  · intro hq θ ⟨d, hd⟩
    have h2 := indirectContrast_sub_target_of_shared θ qab qac π a b c hd
    rw [← sub_eq_zero, h2, FiniteDist.ext hq, sub_self]

end ComparisonGraph

end CausalInference
