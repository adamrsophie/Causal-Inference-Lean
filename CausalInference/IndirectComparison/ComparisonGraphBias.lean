/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.IndirectComparison.ComparisonGraph
public import CausalInference.Graphical.Criteria.BackDoor
public import CausalInference.Graphical.GlobalMarkov

/-!
# Adjustment, inconsistency and the graphs of indirect comparisons

This file continues `ComparisonGraph.lean`. Stratifying the indirect comparison by a covariate
summary that carries all the effect modification, and reweighting the strata to the target law,
removes the bias (`stratifiedContrast_eq_target`). When direct evidence on `b` against `c` is
also available, the difference between the indirect and the direct estimates (the
inconsistency) is the bias of the indirect comparison measured against the covariate law of the
direct studies (`inconsistency_eq`).

The second part records the directed acyclic graphs of Jansen, Schmid and Salanti (2012) with
the comparison type `TC` and the relative effect `D`, and decides the back-door criterion for the
adjustment sets discussed there. Through the global Markov property, any law factorizing along
the graph with a collider inherits the stated independences.

## Main definitions

* `stratumMass q s s₀`, `stratumContrast θ q s s₀ u t`: the mass of the stratum `s = s₀` under
  `q` and the pooled effect of `t` against `u` within it.
* `stratifiedContrast θ qab qac s w a b c`: the indirect comparison within strata of `s`, averaged
  with the weights `w`.
* `inconsistency θ qab qac qbc a b c`: indirect minus direct estimate of `c` against `b`.
* `mixedContrast l θ qab qac qbc a b c`: the combination `l direct + (1 - l) indirect`.
* `comparisonFig3`, ..., `comparisonFig7`, `colliderFig1C`: the graphs.

## Main results

* `stratifiedContrast_eq_target`: if the conditional effects of `b` and `c` against `a` depend on
  the covariate only through `s`, every stratum of positive target mass is present in both sets
  of studies, and the strata are weighted by the target law of `s`, the stratified indirect
  comparison is unbiased, whatever the imbalance of the covariate laws.
* `inconsistency_eq`: inconsistency is `(E_ac - E_bc)[θ c - θ a] - (E_ab - E_bc)[θ b - θ a]`;
  `inconsistency_linear` gives it under linear effect modification.
* `indirect_ne_or_direct_ne_of_inconsistency_ne_zero`: a nonzero inconsistency means that the
  indirect or the direct estimate is biased for every target law.
* `mixedContrast_sub_target`, `mixedContrast_mem_Icc`: the bias of a combined estimate is the
  weighted bias of its parts, and the combined estimate lies between them.
* `comparisonFig4_backDoor`, `comparisonFig5_backDoor`, `comparisonFig7_backDoor` and the
  others: the back-door criterion for the comparison type and the relative effect, decided for
  the adjustment sets of the figures; `comparisonFig5_condIndep` and `colliderFig1C_condIndep`:
  independences of every factorizing law.

## References

* J. P. Jansen, C. H. Schmid and G. Salanti, Directed acyclic graphs can help understand bias in
  indirect and mixed treatment comparisons, *Journal of Clinical Epidemiology* 65 (2012) 798 to
  807.
-/

@[expose] public section

namespace CausalInference

namespace ComparisonGraph

open Finset

variable {K C S : Type*} [Fintype C]

/-! ### Stratified adjustment -/

section Stratified

variable [DecidableEq S]

/-- The mass of the stratum `s = s₀` under `q`. -/
def stratumMass (q : FiniteDist C) (s : C → S) (s₀ : S) : ℝ :=
  ∑ x, if s x = s₀ then q x else 0

/-- The pooled effect of `t` against `u` in the stratum `s = s₀` of studies with covariate law
`q`; it is meaningful when the stratum has positive mass. -/
noncomputable def stratumContrast (θ : K → C → ℝ) (q : FiniteDist C) (s : C → S) (s₀ : S)
    (u t : K) : ℝ :=
  (∑ x, if s x = s₀ then q x * (θ t x - θ u x) else 0) / stratumMass q s s₀

/-- The indirect comparison of `c` with `b` through `a` within the strata of `s`, averaged with
the weights `w`. -/
noncomputable def stratifiedContrast [Fintype S] (θ : K → C → ℝ) (qab qac : FiniteDist C)
    (s : C → S) (w : S → ℝ) (a b c : K) : ℝ :=
  ∑ s₀, w s₀ * (stratumContrast θ qac s s₀ a c - stratumContrast θ qab s s₀ a b)

/-- Within a stratum of positive mass, an effect that depends on the covariate only through `s`
is pooled to its value on the stratum. -/
theorem stratumContrast_of_factor (θ : K → C → ℝ) (q : FiniteDist C) (s : C → S) (s₀ : S)
    {u t : K} {τ : S → ℝ} (h : ∀ x, θ t x - θ u x = τ (s x)) (hq : stratumMass q s s₀ ≠ 0) :
    stratumContrast θ q s s₀ u t = τ s₀ := by
  rw [stratumContrast, div_eq_iff hq, stratumMass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : s x = s₀
  · simp [hx, h x, mul_comm]
  · simp [hx]

/-- **Stratification removes the bias.** Suppose that the conditional effects of `b` and of `c`
against `a` depend on the covariate only through the summary `s`, and that every stratum of positive
target mass is present among both the studies comparing `a` with `b` and those comparing `a` with
`c`. Weighting the stratified indirect comparisons by the target law of `s` gives the target,
however differently the covariate is distributed in the two sets of studies. -/
theorem stratifiedContrast_eq_target [Fintype S] (θ : K → C → ℝ) (qab qac π : FiniteDist C)
    (s : C → S) (a b c : K) {τb τc : S → ℝ} (hb : ∀ x, θ b x - θ a x = τb (s x))
    (hc : ∀ x, θ c x - θ a x = τc (s x))
    (hpos : ∀ s₀, stratumMass π s s₀ ≠ 0 →
      stratumMass qab s s₀ ≠ 0 ∧ stratumMass qac s s₀ ≠ 0) :
    stratifiedContrast θ qab qac s (stratumMass π s) a b c = pooledContrast θ π b c := by
  have key : ∀ s₀, stratumMass π s s₀ *
      (stratumContrast θ qac s s₀ a c - stratumContrast θ qab s s₀ a b) =
        stratumMass π s s₀ * (τc s₀ - τb s₀) := by
    intro s₀
    by_cases h0 : stratumMass π s s₀ = 0
    · simp [h0]
    obtain ⟨h1, h2⟩ := hpos s₀ h0
    rw [stratumContrast_of_factor θ qac s s₀ hc h2, stratumContrast_of_factor θ qab s s₀ hb h1]
  rw [stratifiedContrast, Finset.sum_congr rfl fun s₀ _ => key s₀, pooledContrast_eq_sum]
  simp only [stratumMass, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  have e : θ c x - θ b x = τc (s x) - τb (s x) := by linarith [hb x, hc x]
  rw [e]

end Stratified

/-! ### Inconsistency and mixed estimates -/

/-- The inconsistency of the loop `a`, `b`, `c`: the indirect estimate of `c` against `b` through
`a` minus the direct estimate from the studies comparing `b` with `c`, with covariate law
`qbc`. -/
noncomputable def inconsistency (θ : K → C → ℝ) (qab qac qbc : FiniteDist C) (a b c : K) : ℝ :=
  indirectContrast θ qab qac a b c - pooledContrast θ qbc b c

/-- **The inconsistency formula.** -/
theorem inconsistency_eq (θ : K → C → ℝ) (qab qac qbc : FiniteDist C) (a b c : K) :
    inconsistency θ qab qac qbc a b c =
      (pooledContrast θ qac a c - pooledContrast θ qbc a c) -
        (pooledContrast θ qab a b - pooledContrast θ qbc a b) :=
  indirectContrast_sub_target θ qab qac qbc a b c

/-- **The inconsistency under linear effect modification**: with the summary `m` modifying the
effects through `β`, the inconsistency is `γ_ac (m_ac - m_bc) - γ_ab (m_ab - m_bc)`. -/
theorem inconsistency_linear (μ β : K → ℝ) (m ρ : C → ℝ) (qab qac qbc : FiniteDist C)
    (a b c : K) :
    inconsistency (fun t x => μ t + β t * m x + ρ x) qab qac qbc a b c =
      (β c - β a) * (qac.expect m - qbc.expect m) -
        (β b - β a) * (qab.expect m - qbc.expect m) :=
  indirectContrast_sub_target_linear μ β m ρ qab qac qbc a b c

/-- **Inconsistency signals bias**: if the inconsistency is not zero, then for every target law
the indirect or the direct estimate of `c` against `b` is biased. -/
theorem indirect_ne_or_direct_ne_of_inconsistency_ne_zero (θ : K → C → ℝ)
    (qab qac qbc π : FiniteDist C) (a b c : K) (h : inconsistency θ qab qac qbc a b c ≠ 0) :
    indirectContrast θ qab qac a b c ≠ pooledContrast θ π b c ∨
      pooledContrast θ qbc b c ≠ pooledContrast θ π b c := by
  rw [← not_and_or]
  rintro ⟨h1, h2⟩
  exact h (by rw [inconsistency, h1, h2, sub_self])

/-- The combination of the direct estimate, with weight `l`, and the indirect estimate. -/
noncomputable def mixedContrast (l : ℝ) (θ : K → C → ℝ) (qab qac qbc : FiniteDist C)
    (a b c : K) : ℝ :=
  l * pooledContrast θ qbc b c + (1 - l) * indirectContrast θ qab qac a b c

/-- **The bias of a combined estimate** is the weighted bias of the direct and the indirect
estimate. -/
theorem mixedContrast_sub_target (l : ℝ) (θ : K → C → ℝ) (qab qac qbc π : FiniteDist C)
    (a b c : K) :
    mixedContrast l θ qab qac qbc a b c - pooledContrast θ π b c =
      l * (pooledContrast θ qbc b c - pooledContrast θ π b c) +
        (1 - l) * (indirectContrast θ qab qac a b c - pooledContrast θ π b c) := by
  rw [mixedContrast]
  ring

/-- **A combined estimate lies between the direct and the indirect estimate.** -/
theorem mixedContrast_mem_Icc {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (θ : K → C → ℝ)
    (qab qac qbc : FiniteDist C) (a b c : K) :
    mixedContrast l θ qab qac qbc a b c ∈
      Set.Icc (min (pooledContrast θ qbc b c) (indirectContrast θ qab qac a b c))
        (max (pooledContrast θ qbc b c) (indirectContrast θ qab qac a b c)) := by
  set d := pooledContrast θ qbc b c
  set i := indirectContrast θ qab qac a b c
  have e : mixedContrast l θ qab qac qbc a b c = l * d + (1 - l) * i := rfl
  rw [e]
  constructor
  · have := min_le_left d i
    have := min_le_right d i
    nlinarith
  · have := le_max_left d i
    have := le_max_right d i
    nlinarith

/-! ### The graphs -/

open Criteria

/-- The comparison type `TC = 0` points to the relative effect `D = 1`; the effect modifier
`C1 = 2` points to `D` only: heterogeneity without imbalance. -/
abbrev comparisonFig3 : Digraph (Fin 3) := ofEdges [(0, 1), (2, 1)]

/-- Both the measured modifier `C1 = 2` and the unmeasured modifier `U1 = 3` point to `TC = 0`
and to `D = 1`. -/
abbrev comparisonFig4 : Digraph (Fin 4) := ofEdges [(0, 1), (2, 1), (2, 0), (3, 0), (3, 1)]

/-- Severity `C1 = 2` points to `TC = 0` and to the treatment history `C2 = 3`; the marker
`C3 = 4` points to `C2` and modifies the relative effect `D = 1`. -/
abbrev comparisonFig5 : Digraph (Fin 5) := ofEdges [(0, 1), (2, 0), (2, 3), (4, 3), (4, 1)]

/-- The unmeasured modifier `U1 = 2` points to `TC = 0`, to `D = 1` and to the baseline risk
`B = 3`. -/
abbrev comparisonFig6 : Digraph (Fin 4) := ofEdges [(0, 1), (2, 0), (2, 1), (2, 3)]

/-- As `comparisonFig6`, with a second modifier `U2 = 4` that is balanced across comparisons and
also affects the baseline risk `B = 3`. -/
abbrev comparisonFig7 : Digraph (Fin 5) :=
  ofEdges [(0, 1), (2, 0), (2, 1), (2, 3), (4, 3), (4, 1)]

/-- A single trial: treatment `T = 0`, outcome `O = 1`, adverse events `C2 = 2` and marker
`C3 = 3`, with `T → O`, `T → C2`, `C3 → C2` and `C3 → O`. -/
abbrev colliderFig1C : Digraph (Fin 4) := ofEdges [(0, 1), (0, 2), (3, 2), (3, 1)]

/-- Without imbalance the empty set is admissible. -/
theorem comparisonFig3_backDoor :
    comparisonFig3.IsAcyclic ∧ comparisonFig3.BackDoor {0} {1} ∅ := by
  constructor <;> decide +kernel

/-- **Imbalanced modifiers open back-door paths**: neither the empty set nor the measured
modifier alone is admissible; both modifiers together are. -/
theorem comparisonFig4_backDoor :
    comparisonFig4.IsAcyclic ∧ ¬ comparisonFig4.BackDoor {0} {1} ∅ ∧
      ¬ comparisonFig4.BackDoor {0} {1} {2} ∧ comparisonFig4.BackDoor {0} {1} {2, 3} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Adjusting for a collider opens a path**: the empty set, severity, the marker and both are
admissible; treatment history alone is not, and history with the marker is again. -/
theorem comparisonFig5_backDoor :
    comparisonFig5.IsAcyclic ∧ comparisonFig5.BackDoor {0} {1} ∅ ∧
      comparisonFig5.BackDoor {0} {1} {2} ∧ comparisonFig5.BackDoor {0} {1} {4} ∧
      comparisonFig5.BackDoor {0} {1} {2, 4} ∧ ¬ comparisonFig5.BackDoor {0} {1} {3} ∧
      comparisonFig5.BackDoor {0} {1} {3, 4} ∧ comparisonFig5.BackDoor {0} {1} {2, 3} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The unmeasured modifier is admissible; the baseline risk, a child of it, is not. -/
theorem comparisonFig6_backDoor :
    comparisonFig6.IsAcyclic ∧ ¬ comparisonFig6.BackDoor {0} {1} ∅ ∧
      comparisonFig6.BackDoor {0} {1} {2} ∧ ¬ comparisonFig6.BackDoor {0} {1} {3} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Adjusting for the baseline risk can harm**: `U1` is admissible, and so is `U1` with the
baseline risk, but the baseline risk alone is not, nor is it together with `U2` absent `U1`. -/
theorem comparisonFig7_backDoor :
    comparisonFig7.IsAcyclic ∧ ¬ comparisonFig7.BackDoor {0} {1} ∅ ∧
      comparisonFig7.BackDoor {0} {1} {2} ∧ comparisonFig7.BackDoor {0} {1} {2, 3} ∧
      ¬ comparisonFig7.BackDoor {0} {1} {3} ∧ ¬ comparisonFig7.BackDoor {0} {1} {3, 4} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- In the single trial, treatment and marker are d-separated by the empty set but not by the
collider. -/
theorem colliderFig1C_dSep :
    colliderFig1C.IsAcyclic ∧ colliderFig1C.DSep {0} {3} ∅ ∧
      ¬ colliderFig1C.DSep {0} {3} {2} := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

section Factorization

variable {α : Fin 5 → Type*} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
  {p : FiniteDist (∀ v, α v)}

/-- **The marker is balanced across comparisons**: in every law factorizing along
`comparisonFig5`, the comparison type is independent of the marker, marginally and given
severity. -/
theorem comparisonFig5_condIndep (h : comparisonFig5.Factorizes p) :
    p.CondIndep {0} {4} ∅ ∧ p.CondIndep {0} {4} {2} :=
  ⟨h.condIndep_of_dSep (by decide +kernel)
      (by simp only [coe_singleton, coe_empty]; decide +kernel),
    h.condIndep_of_dSep (by decide +kernel) (by simp only [coe_singleton]; decide +kernel)⟩

end Factorization

/-- In every law factorizing along `colliderFig1C`, treatment and marker are independent. -/
theorem colliderFig1C_condIndep {α : Fin 4 → Type*} [∀ v, Fintype (α v)]
    [∀ v, DecidableEq (α v)] {p : FiniteDist (∀ v, α v)} (h : colliderFig1C.Factorizes p) :
    p.CondIndep {0} {3} ∅ :=
  h.condIndep_of_dSep (by decide +kernel) (by simp only [coe_singleton, coe_empty]; decide +kernel)

end ComparisonGraph

end CausalInference
