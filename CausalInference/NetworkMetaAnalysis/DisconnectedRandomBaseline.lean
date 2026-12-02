/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.NetworkModel
public import CausalInference.Estimation.LawOfLargeNumbers

/-!
# Random baselines on a disconnected network

With random (exchangeable) baselines the absolute effect of the reference treatment `r` in study
`j` is drawn around a common mean `m`, so the arm `(j, k)` has expectation `m + d̃_k`
(`randomBaselineDesign`): the model of Dias and Ades (2016, the contrast based model with a
baseline model), of Béliveau et al. (2017, random baseline treatment effects) and of Goring et
al. (2016, network meta-analysis with treatment response).

* **Identification without connectivity** (`randomBaselineDesign_injective`,
  `randomBaseline_integral_glsEstimate`): if every treatment appears in some arm, the design has
  full column rank whatever the comparison graph, and the generalized least squares estimate
  of every contrast `d̃_t - d̃_s` is unbiased for every positive definite covariance (in
  particular the compound symmetric covariance of a random baseline).
* **The moment estimator and its limit** (`randomBaseline_tendsto`): for independent pairs of
  studies, one in each subnetwork, the average difference of their reference arms converges
  almost surely to `(m_t + d̃_t) - (m_s + d̃_s)`; with exchangeable baselines (`m_s = m_t`) the
  limit is the cross contrast.
* **The danger: a shifted baseline mean** (`randomBaseline_shift_bias`): if the baseline mean of
  the studies of a component `C` (not holding `r`) is shifted by `δ`, then every statistic that is
  unbiased for `d̃_t - d̃_s` under exchangeable baselines, for any family of laws indexed by the arm
  means, has expectation `d̃_t - d̃_s + δ (1[t ∈ C] - 1[s ∈ C])`. In the two subnetwork case the
  factor is exactly `±1`: the shift is not detectable and passes in full to the cross contrast.

## Main definitions

* `randomBaselineDesign`.

## Main results

* `randomBaselineDesign_mulVec`, `randomBaselineDesign_injective`,
  `randomBaseline_integral_glsEstimate`, `randomBaseline_tendsto`, `randomBaseline_shift_bias`.

## References

* A. Béliveau, S. Goring, R. W. Platt and P. Gustafson, *Network meta-analysis of disconnected
  networks: How dangerous are random baseline treatment effects?*, Research Synthesis Methods
  8 (2017).
* S. Dias and A. E. Ades, *Absolute or relative effects? Arm-based synthesis of trial data*,
  Research Synthesis Methods 7 (2016).
* S. M. Goring, P. Gustafson, Y. Liu, S. Saab, S. K. Cline and R. W. Platt, *Disconnected by
  design: analytic approach in treatment networks having no common comparator*, Research
  Synthesis Methods 7 (2016).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

variable {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

/-- The **random baseline design**: the arm `(j, k)` has mean `m + d̃_k`, with the common baseline
mean `m` and the basic parameters `d` of the reference `r`. -/
def randomBaselineDesign (arms : J → Finset K) (r : K) :
    Matrix (ArmIndex arms) (Unit ⊕ {k // k ≠ r}) ℝ :=
  Matrix.of fun x => Sum.elim (fun _ => 1) (fun k => if k.1 = x.1.2 then 1 else 0)

omit [Fintype J] [DecidableEq J] in
/-- The random baseline design computes `m + d̃_k`. -/
theorem randomBaselineDesign_mulVec (arms : J → Finset K) (r : K)
    (β : Unit ⊕ {k // k ≠ r} → ℝ) (x : ArmIndex arms) :
    (randomBaselineDesign arms r *ᵥ β) x = β (Sum.inl ()) + padReference r (β ∘ Sum.inr) x.1.2 := by
  have hsum : ∀ t : K, ∑ k : {k // k ≠ r}, (if k.1 = t then β (Sum.inr k) else 0) =
      padReference r (β ∘ Sum.inr) t := by
    intro t
    by_cases ht : t = r
    · subst ht
      rw [padReference_self]
      exact Finset.sum_eq_zero fun k _ => ite_eq_right_iff.2 fun h => absurd h k.2
    · rw [padReference_of_ne ht, Fintype.sum_eq_single ⟨t, ht⟩]
      · simp
      · intro k hk
        exact ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) hk
  simp only [randomBaselineDesign, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.univ_unique,
    Finset.sum_singleton]
  rw [hsum]

omit [Fintype J] [DecidableEq J] in
/-- **Random baselines identify every contrast, connected or not.** If every treatment appears
in some arm, the random baseline design has full column rank. -/
theorem randomBaselineDesign_injective {arms : J → Finset K} (r : K)
    (hcover : ∀ k, ∃ j, k ∈ arms j) : Function.Injective (randomBaselineDesign arms r).mulVec := by
  intro β β' h
  have e : ∀ x : ArmIndex arms, β (Sum.inl ()) + padReference r (β ∘ Sum.inr) x.1.2 =
      β' (Sum.inl ()) + padReference r (β' ∘ Sum.inr) x.1.2 := fun x => by
    rw [← randomBaselineDesign_mulVec, ← randomBaselineDesign_mulVec, h]
  obtain ⟨jr, hjr⟩ := hcover r
  have hm : β (Sum.inl ()) = β' (Sum.inl ()) := by
    simpa using e ⟨(jr, r), hjr⟩
  funext i
  rcases i with ⟨⟩ | k
  · exact hm
  · obtain ⟨j, hj⟩ := hcover k.1
    have := e ⟨(j, k.1), hj⟩
    simp only [padReference_val, Function.comp_apply, hm] at this
    linarith

/-- **The generalized least squares estimate of a cross contrast under random baselines is
unbiased**, for every positive definite covariance and with no connectivity condition: if every
treatment appears in some arm, `E[d̂̃_t - d̂̃_s] = d̃_t - d̃_s`. -/
theorem randomBaseline_integral_glsEstimate {arms : J → Finset K} (r : K)
    (hcover : ∀ k, ∃ j, k ∈ arms j) {Ω : Type*} [MeasurableSpace Ω]
    {P : (Unit ⊕ {k // k ≠ r} → ℝ) → Measure Ω} {Y : ArmIndex arms → Ω → ℝ}
    {V : Matrix (ArmIndex arms) (ArmIndex arms) ℝ}
    (h : IsLinearModel (ArmIndex arms) P Y (randomBaselineDesign arms r) V) (hV : V.PosDef)
    (β : Unit ⊕ {k // k ≠ r} → ℝ) (s t : K) :
    ∫ ω, (padReference r (glsEstimate (randomBaselineDesign arms r) V (fun i => Y i ω) ∘
        Sum.inr) t - padReference r (glsEstimate (randomBaselineDesign arms r) V
        (fun i => Y i ω) ∘ Sum.inr) s) ∂P β =
      padReference r (β ∘ Sum.inr) t - padReference r (β ∘ Sum.inr) s := by
  have hX := randomBaselineDesign_injective r hcover
  have := h.isProbabilityMeasure β
  have hint : ∀ k, Integrable (fun ω => glsEstimate (randomBaselineDesign arms r) V
      (fun i => Y i ω) k) (P β) := fun k => by
    simp only [glsEstimate]
    exact (memLp_matrix_mulVec (h.memLp β) _ k).integrable one_le_two
  have hpad : ∀ u : K, Integrable (fun ω => padReference r (glsEstimate
      (randomBaselineDesign arms r) V (fun i => Y i ω) ∘ Sum.inr) u) (P β) := fun u => by
    by_cases hu : u = r
    · subst hu; simp
    · simp only [padReference_of_ne hu, Function.comp_apply]; exact hint _
  have hval : ∀ u : K, ∫ ω, padReference r (glsEstimate (randomBaselineDesign arms r) V
      (fun i => Y i ω) ∘ Sum.inr) u ∂P β = padReference r (β ∘ Sum.inr) u := fun u => by
    by_cases hu : u = r
    · subst hu; simp
    · simp only [padReference_of_ne hu, Function.comp_apply]
      exact h.integral_glsEstimate hV hX β _
  rw [integral_sub (hpad t) (hpad s), hval, hval]

/-- **The moment estimator of random baselines and its limit.** Let `O i = (U_i, W_i)` be
independent and identically distributed pairs of reference arm outcomes, `U_i` from a study of the
first subnetwork with mean `m_s + d̃_s` and `W_i` from a study of the second with mean
`m_t + d̃_t`. Then the average of `W_i - U_i` converges almost surely to
`(m_t + d̃_t) - (m_s + d̃_s)`: to the cross contrast `d̃_t - d̃_s` exactly when the baseline means
agree, and to the cross contrast plus `m_t - m_s` otherwise. -/
theorem randomBaseline_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {O : ℕ → Ω → ℝ × ℝ} (hO : IsIIDSample O μ)
    (hU : Integrable (fun ω => (O 0 ω).1) μ) (hW : Integrable (fun ω => (O 0 ω).2) μ)
    {ms mt ds dt : ℝ} (EU : ∫ ω, (O 0 ω).1 ∂μ = ms + ds) (EW : ∫ ω, (O 0 ω).2 ∂μ = mt + dt) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, ((O i ω).2 - (O i ω).1)) atTop
      (𝓝 ((dt - ds) + (mt - ms))) := by
  have h := hO.tendsto_ae_smul_sum (f := fun z : ℝ × ℝ => z.2 - z.1)
    (measurable_snd.sub measurable_fst) (hW.sub hU)
  have hE : ∫ ω, (O 0 ω).2 - (O 0 ω).1 ∂μ = (dt - ds) + (mt - ms) := by
    rw [integral_sub hW hU, EU, EW]; ring
  filter_upwards [h] with ω hω
  rw [← hE]
  simpa [smul_eq_mul] using hω

omit [Fintype J] [DecidableEq J] in
/-- **A shifted baseline mean passes in full to the cross contrast.** Let `P` be any family of
laws indexed by the vector of arm means, and `T` a statistic with `E[T] = d̃_t - d̃_s` under every
random baseline mean vector `m + d̃_k`. Let the studies in `S` be exactly those whose arms are
treatments in `C`, with `r ∉ C` (a union of components of the comparison graph). If the baseline
mean of the studies in `S` is shifted by `δ`, then
`E[T] = d̃_t - d̃_s + δ (1[t ∈ C] - 1[s ∈ C])`. -/
theorem randomBaseline_shift_bias {arms : J → Finset K} (r : K) {Ω : Type*} [MeasurableSpace Ω]
    (P : (ArmIndex arms → ℝ) → Measure Ω) (T : Ω → ℝ) {s t : K}
    (hT : ∀ β, ∫ ω, T ω ∂P (randomBaselineDesign arms r *ᵥ β) =
      padReference r (β ∘ Sum.inr) t - padReference r (β ∘ Sum.inr) s)
    (S : J → Prop) [DecidablePred S] (C : K → Prop) [DecidablePred C]
    (hSC : ∀ x : ArmIndex arms, S x.1.1 ↔ C x.1.2) (hr : ¬C r) (δ : ℝ)
    (β : Unit ⊕ {k // k ≠ r} → ℝ) :
    ∫ ω, T ω ∂P (fun x => (randomBaselineDesign arms r *ᵥ β) x + if S x.1.1 then δ else 0) =
      (padReference r (β ∘ Sum.inr) t - padReference r (β ∘ Sum.inr) s) +
        δ * ((if C t then 1 else 0) - (if C s then 1 else 0)) := by
  let γ : Unit ⊕ {k // k ≠ r} → ℝ := Sum.elim (fun _ => 0) (fun k => if C k.1 then δ else 0)
  have hpad : ∀ u : K, padReference r ((β + γ) ∘ Sum.inr) u =
      padReference r (β ∘ Sum.inr) u + if C u then δ else 0 := fun u => by
    by_cases hu : u = r
    · subst hu; simp [hr]
    · simp [padReference_of_ne hu, γ]
  have hmean : (fun x : ArmIndex arms => (randomBaselineDesign arms r *ᵥ β) x +
      if S x.1.1 then δ else 0) = randomBaselineDesign arms r *ᵥ (β + γ) := by
    funext x
    rw [randomBaselineDesign_mulVec, randomBaselineDesign_mulVec, hpad]
    simp only [Pi.add_apply, γ, Sum.elim_inl, add_zero]
    by_cases hx : S x.1.1
    · have hc := (hSC x).1 hx
      simp only [hx, hc, ite_true]
      ring
    · have hc : ¬C x.1.2 := fun h => hx ((hSC x).2 h)
      simp [hx, hc]
  rw [hmean, hT, hpad, hpad]
  split_ifs <;> ring

end NetworkMetaAnalysis

end CausalInference
