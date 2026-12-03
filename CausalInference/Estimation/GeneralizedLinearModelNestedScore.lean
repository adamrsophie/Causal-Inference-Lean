/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelNestedTests

/-!
# The score statistic of a nested pair of canonical fits

For the nested pair of `GLM.nestedDeviance`, write `β̃_n = T γ̂_n` for the restricted fit in the
full coordinates. The **score (Rao) statistic** is
`Sₙ = Z̃ₙᵀ Âₙ(β̃_n)⁻¹ Z̃ₙ`, with `Z̃ₙ = √n n⁻¹ ∑_{i < n} ψ(Oᵢ, β̃_n)` the normalized score of the
full model at the restricted fit and `Âₙ` the empirical information. This file proves:

* the **expansion of the normalized score at a random coefficient**
  `√n Ψₙ(β̃_n) - √n Ψₙ(β₀) + A √n (β̃_n - β₀) → 0` in probability, for every `β̃_n → β₀` with
  `√n (β̃_n - β₀)` bounded in probability (`tendstoInMeasure_sqrt_smul_score_sub`), from the
  mean value inequality for `b'` on each record and the small oscillation of `b''`;
* `Sₙ - Zₙᵀ N Zₙ → 0` with the nested form `N` (`tendstoInMeasure_nestedScore_sub_quadForm`), with
  no model for the response;
* `Sₙ - Dₙ → 0` and `Sₙ - Wₙ → 0` in probability, with `Wₙ` the Wald statistic
  `GLM.nestedWald` (`tendstoInMeasure_nestedScore_sub_nestedDeviance`,
  `tendstoInMeasure_nestedScore_sub_nestedWald`),
  so the deviance difference, the Wald statistic and the score statistic differ by `o_p(1)`;
* `Sₙ / φ ⇒ χ²_{dim κ - dim ι}` under the hypotheses of Wilks's theorem
  (`tendstoInDistribution_nestedScore`).

## Main definitions

* `GLM.nestedScore`.

## Main results

* `GLM.abs_deriv_sub_sub_mul_le`, `GLM.empiricalInfo_mulVec_apply`,
  `GLM.quadForm_inv_mul_nestedForm_mulVec`.
* `GLM.tendstoInMeasure_sqrt_smul_score_sub`, `GLM.aemeasurable_nestedScore`.
* `GLM.tendstoInMeasure_nestedScore_sub_quadForm`,
  `GLM.tendstoInMeasure_nestedScore_sub_nestedDeviance`,
  `GLM.tendstoInMeasure_nestedScore_sub_nestedWald`, `GLM.tendstoInDistribution_nestedScore`.

## References

* C. R. Rao (1948), *Large sample tests of statistical hypotheses concerning several parameters
  with applications to problems of estimation*, Proceedings of the Cambridge Philosophical
  Society 44.
* A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix ExpDispersion

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {Θ L : Set ℝ} {b : ℝ → ℝ} {K : Set (κ → ℝ)}
  {K' : Set (ι → ℝ)}

/-- **The mean value inequality for `b'`**: if `b''` varies by at most `ε` from `b''(θ₀)` between
`θ₀` and `θ`, then `|b'(θ) - b'(θ₀) - b''(θ₀) (θ - θ₀)| ≤ ε |θ - θ₀|`. -/
theorem abs_deriv_sub_sub_mul_le (hb : IsCumulantFunction Θ b) {θ θ₀ ε : ℝ} (hθ : θ ∈ Θ)
    (hθ₀ : θ₀ ∈ Θ) (hε : ∀ s ∈ uIcc θ₀ θ, |deriv (deriv b) s - deriv (deriv b) θ₀| ≤ ε) :
    |deriv b θ - deriv b θ₀ - deriv (deriv b) θ₀ * (θ - θ₀)| ≤ ε * |θ - θ₀| := by
  have hsub : uIcc θ₀ θ ⊆ Θ := (hb.convex.ordConnected).uIcc_subset hθ₀ hθ
  set c := deriv (deriv b) θ₀
  set g' : ℝ → ℝ := fun t => deriv b t - deriv b θ₀ - c * (t - θ₀) with hg'def
  have hg'' : ∀ t ∈ uIcc θ₀ θ, HasDerivWithinAt g'
      (deriv (deriv b) t - c) (uIcc θ₀ θ) t := fun t ht => by
    have h1 := hb.hasDerivAt_deriv (hsub ht)
    have := (h1.sub_const (deriv b θ₀)).sub (((hasDerivAt_id t).sub_const θ₀).const_mul c)
    refine (this.congr_deriv ?_).hasDerivWithinAt
    ring
  have hmain := (convex_uIcc θ₀ θ).norm_image_sub_le_of_norm_hasDerivWithin_le hg''
    (fun s hs => by rw [Real.norm_eq_abs]; exact hε s hs) left_mem_uIcc right_mem_uIcc
  have hg'0 : g' θ₀ = 0 := by simp [g']
  rw [hg'0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmain
  exact hmain

omit [Fintype κ] in
/-- A row of the empirical information applied to a vector:
`(Âₙ(β) v)_j = n⁻¹ ∑_{i < n} b''(Xᵢ ⬝ β) Xᵢⱼ (Xᵢ ⬝ v)`. -/
theorem empiricalInfo_mulVec_apply [Fintype κ] {Ω : Type*} (b : ℝ → ℝ)
    (O : ℕ → Ω → (κ → ℝ) × ℝ) (n : ℕ) (ω : Ω) (β v : κ → ℝ) (j : κ) :
    (Matrix.of (empiricalInfo b O n ω β) *ᵥ v) j = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      deriv (deriv b) ((O i ω).1 ⬝ᵥ β) * (O i ω).1 j * ((O i ω).1 ⬝ᵥ v) := by
  simp only [mulVec, dotProduct, Matrix.of_apply, empiricalInfo, infoArray, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The score limit form: `(A N z)ᵀ A⁻¹ (A N z) = zᵀ N z` for a symmetric invertible `A` and an
invertible `Tᵀ A T`, with `N` the nested form. -/
theorem quadForm_inv_mul_nestedForm_mulVec [DecidableEq κ] [DecidableEq ι] {A : Matrix κ κ ℝ}
    (hAs : Aᵀ = A) (hA : IsUnit A.det) {T : Matrix κ ι ℝ} (hM : IsUnit (Tᵀ * A * T).det)
    (z : EuclideanSpace ℝ κ) :
    quadForm A⁻¹ (WithLp.toLp 2 ((A * nestedForm A T) *ᵥ WithLp.ofLp z)) =
      quadForm (nestedForm A T) z := by
  rw [quadForm_mulVec, transpose_mul, transpose_nestedForm hAs, hAs]
  have e : nestedForm A T * A * A⁻¹ * (A * nestedForm A T) = nestedForm A T * A * nestedForm A T :=
    by rw [Matrix.mul_assoc (nestedForm A T * A), ← Matrix.mul_assoc A⁻¹,
      nonsing_inv_mul A hA, Matrix.one_mul]
  rw [e, nestedForm_mul_mul_nestedForm hA hM]

/-- The **score (Rao) statistic** `Z̃ₙᵀ Âₙ(β̃_n)⁻¹ Z̃ₙ` of the nested pair, with `β̃_n = T γ̂_n` the
restricted fit in the full coordinates and `Z̃ₙ = √n n⁻¹ ∑_{i < n} ψ(Oᵢ, β̃_n)`. -/
noncomputable def nestedScore [DecidableEq κ] {Ω : Type*} (b : ℝ → ℝ) (Θ : Set ℝ)
    (K' : Set (ι → ℝ)) (T : Matrix κ ι ℝ) (O : ℕ → Ω → (κ → ℝ) × ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  quadForm (Matrix.of (empiricalInfo b O n ω
      (T *ᵥ canonicalFit b Θ K' (fun i ω => restrictRecord T (O i ω)) n ω)))⁻¹
    (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, glmEstFun b (O i ω)
      (WithLp.toLp 2 (T *ᵥ canonicalFit b Θ K' (fun i ω => restrictRecord T (O i ω)) n ω))))

section Sample

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → (κ → ℝ) × ℝ}

omit [IsProbabilityMeasure P] in
/-- `1 + X` is bounded in probability when `X` is. -/
theorem boundedInProbability_one_add {X : ℕ → Ω → ℝ} (hX : BoundedInProbability P X) :
    BoundedInProbability P (fun n ω => 1 + X n ω) := by
  have h1 : BoundedInProbability P (fun _ _ => (1 : ℝ)) := fun η hη =>
    ⟨2, two_pos, Eventually.of_forall fun n => by
      have : {ω : Ω | (2 : ℝ) ≤ |(1 : ℝ)|} = ∅ := by
        ext; simp only [abs_one, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]; norm_num
      simp⟩
  exact h1.add hX

/-- **The normalized score at a random coefficient.** For an i.i.d. sample whose law satisfies
`FitRegular`, `β₀` interior to `K`, and `β̃_n → β₀` in probability with `√n (β̃_n - β₀)` bounded in
probability, `√n Ψₙ(β̃_n) - √n Ψₙ(β₀) + A √n (β̃_n - β₀) → 0` in probability, with
`Ψₙ(β) = n⁻¹ ∑_{i < n} ψ(Oᵢ, β)` and `A` the bread at `β₀`. -/
theorem tendstoInMeasure_sqrt_smul_score_sub [DecidableEq κ] (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L) {β₀ : κ → ℝ} (hβ₀ : K ∈ 𝓝 β₀)
    {βs : ℕ → Ω → κ → ℝ} (hβs : TendstoInMeasure P βs atTop (fun _ => β₀))
    (hu : BoundedInProbability P (fun (n : ℕ) ω =>
      ‖√(n : ℝ) • (WithLp.toLp 2 (βs n ω) - WithLp.toLp 2 β₀ : EuclideanSpace ℝ κ)‖)) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, glmEstFun b (O i ω) (WithLp.toLp 2 (βs n ω))) -
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, glmEstFun b (O i ω) (WithLp.toLp 2 β₀)) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (glmBread (P.map (O 0)) b β₀)
          (√(n : ℝ) • (WithLp.toLp 2 (βs n ω) - WithLp.toLp 2 β₀))) atTop (fun _ => 0) := by
  set V : ℕ → Ω → EuclideanSpace ℝ κ := fun (n : ℕ) ω =>
      √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, glmEstFun b (O i ω) (WithLp.toLp 2 (βs n ω))) -
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, glmEstFun b (O i ω) (WithLp.toLp 2 β₀)) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (glmBread (P.map (O 0)) b β₀)
          (√(n : ℝ) • (WithLp.toLp 2 (βs n ω) - WithLp.toLp 2 β₀)) with hV
  suffices hcoord : ∀ j, TendstoInMeasure P (fun n ω => WithLp.ofLp (V n ω) j) atTop
      (fun _ => 0) by
    have hpi := tendstoInMeasure_pi (X := fun j n ω => WithLp.ofLp (V n ω) j)
      (c := fun _ => (0 : ℝ)) hcoord
    have := hpi.comp_continuousAt (PiLp.continuous_toLp 2 (fun _ : κ => ℝ)).continuousAt
    exact TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => rfl)
      (ae_of_all _ fun ω => rfl) this
  intro j
  set A := glmBread (P.map (O 0)) b β₀ with hAdef
  set u : ℕ → Ω → EuclideanSpace ℝ κ := fun (n : ℕ) ω =>
    √(n : ℝ) • (WithLp.toLp 2 (βs n ω) - WithLp.toLp 2 β₀) with hudef
  set Ah : ℕ → Ω → κ → κ → ℝ := fun n ω => empiricalInfo b O n ω (βs n ω) with hAh
  -- the first piece: the empirical information against the bread
  set T1 : ℕ → Ω → ℝ := fun n ω =>
    -∑ k, (Ah n ω j k - A j k) * WithLp.ofLp (u n ω) k with hT1
  have hinfo := tendstoInMeasure_empiricalInfo hO h hβ₀ hβs
  have hdiff : TendstoInMeasure P (fun n ω => (Fintype.card κ : ℝ) * ‖Ah n ω - fun j k => A j k‖)
      atTop (fun _ => 0) := by
    have h1 : TendstoInMeasure P (fun n ω => Ah n ω - fun j k => A j k) atTop (fun _ => 0) := by
      exact TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => rfl)
        (ae_of_all _ fun ω => by simp [hAdef])
        (hinfo.sub (tendstoInMeasure_const (μ := P) (fun j k => A j k)))
    have := (tendstoInMeasure_norm_zero h1).const_mul (Fintype.card κ : ℝ)
    simp only [mul_zero] at this
    exact this
  have hT1lim : TendstoInMeasure P T1 atTop (fun _ => 0) := by
    refine (tendstoInMeasure_mul_zero hdiff hu).of_norm_le (Eventually.of_forall fun n ω => ?_)
    simp only [hT1, norm_neg, Real.norm_eq_abs]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card κ : ℝ) * _),
      abs_norm]
    calc |∑ k, (Ah n ω j k - A j k) * WithLp.ofLp (u n ω) k|
        ≤ ∑ k, |(Ah n ω j k - A j k) * WithLp.ofLp (u n ω) k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : κ, ‖Ah n ω - fun j k => A j k‖ * ‖u n ω‖ := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          refine mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
          · rw [← Real.norm_eq_abs]
            exact (norm_le_pi_norm (Ah n ω j - fun k => A j k) k).trans
              (norm_le_pi_norm (Ah n ω - fun j k => A j k) j)
          · rw [← Real.norm_eq_abs]
            exact (norm_le_pi_norm _ k).trans (norm_ofLp_le (u n ω))
      _ = _ := by simp; ring
  have hid : ∀ (n : ℕ) ω, WithLp.ofLp (V n ω) j - T1 n ω = √(n : ℝ) * ((n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, (O i ω).1 j * (deriv b ((O i ω).1 ⬝ᵥ β₀) -
        deriv b ((O i ω).1 ⬝ᵥ βs n ω) - deriv (deriv b) ((O i ω).1 ⬝ᵥ βs n ω) *
          ((O i ω).1 ⬝ᵥ β₀ - (O i ω).1 ⬝ᵥ βs n ω))) := fun n ω => by
    have hAhd : (Matrix.of (Ah n ω) *ᵥ WithLp.ofLp (u n ω)) j = √(n : ℝ) * ((n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, deriv (deriv b) ((O i ω).1 ⬝ᵥ βs n ω) * (O i ω).1 j *
          ((O i ω).1 ⬝ᵥ βs n ω - (O i ω).1 ⬝ᵥ β₀)) := by
      simp only [hudef, hAh, WithLp.ofLp_smul, WithLp.ofLp_sub, empiricalInfo_mulVec_apply,
        dotProduct_smul, dotProduct_sub, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hT1' : T1 n ω = -(Matrix.of (Ah n ω) *ᵥ WithLp.ofLp (u n ω)) j +
        (A *ᵥ WithLp.ofLp (u n ω)) j := by
      simp only [hT1, mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
      ring
    have hX : WithLp.ofLp (V n ω) j =
        √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          ((O i ω).2 - deriv b ((O i ω).1 ⬝ᵥ βs n ω)) * (O i ω).1 j) -
        √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          ((O i ω).2 - deriv b ((O i ω).1 ⬝ᵥ β₀)) * (O i ω).1 j) +
        (A *ᵥ WithLp.ofLp (u n ω)) j := by
      simp only [hV, hudef, glmEstFun, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
        WithLp.ofLp_sum, Matrix.ofLp_toEuclideanCLM, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have key : ∑ i ∈ Finset.range n, (O i ω).1 j * (deriv b ((O i ω).1 ⬝ᵥ β₀) -
        deriv b ((O i ω).1 ⬝ᵥ βs n ω) - deriv (deriv b) ((O i ω).1 ⬝ᵥ βs n ω) *
          ((O i ω).1 ⬝ᵥ β₀ - (O i ω).1 ⬝ᵥ βs n ω)) =
        ∑ i ∈ Finset.range n, ((O i ω).2 - deriv b ((O i ω).1 ⬝ᵥ βs n ω)) * (O i ω).1 j -
        ∑ i ∈ Finset.range n, ((O i ω).2 - deriv b ((O i ω).1 ⬝ᵥ β₀)) * (O i ω).1 j +
        ∑ i ∈ Finset.range n, deriv (deriv b) ((O i ω).1 ⬝ᵥ βs n ω) * (O i ω).1 j *
          ((O i ω).1 ⬝ᵥ βs n ω - (O i ω).1 ⬝ᵥ β₀) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hX, hT1', hAhd, key]
    ring
  have hT2 : TendstoInMeasure P (fun n ω => WithLp.ofLp (V n ω) j - T1 n ω) atTop 0 := by
    obtain ⟨B, hB⟩ := h.bound
    obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.1 hβ₀
    set B' : ℝ := max B 0 with hB'
    set C : ℝ := Fintype.card κ * B' with hC
    have hB'0 : 0 ≤ B' := le_max_right _ _
    have hC0 : 0 ≤ C := by positivity
    have hX1 : BoundedInProbability P (fun n ω => ‖1 + ‖u n ω‖‖) :=
      boundedInProbability_of_abs_le (boundedInProbability_one_add hu) fun n ω => by
        rw [Real.norm_eq_abs, abs_abs]
    refine ParametricFamily.tendstoInMeasure_zero_of_abs_le_mul_sq
      (X := fun n ω => 1 + ‖u n ω‖) hX1 fun η hη => ?_
    set ε : ℝ := η / (B' * C + 1) with hεdef
    have hε : 0 < ε := by positivity
    have hβ₀K : β₀ ∈ K := mem_of_mem_nhds hβ₀
    refine (((hβs.withProbTendingToOne_dist_lt hr).inter
      (WithProbTendingToOne.of_ae (hO.ae_forall (h.pred_mem.and hB)))).inter
      (withProbTendingToOne_oscillation hO h hβ₀ hβs hε)).mono fun n ω hω => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := hω
    simp only [mem_ofPred_eq] at h1 h2 h3 ⊢
    rw [hid]
    have hβsK : βs n ω ∈ K := hrK (Metric.mem_ball.2 h1)
    set D : ℝ := ‖βs n ω - β₀‖ with hD
    have hterm : ∀ i ∈ Finset.range n, |(O i ω).1 j * (deriv b ((O i ω).1 ⬝ᵥ β₀) -
        deriv b ((O i ω).1 ⬝ᵥ βs n ω) - deriv (deriv b) ((O i ω).1 ⬝ᵥ βs n ω) *
          ((O i ω).1 ⬝ᵥ β₀ - (O i ω).1 ⬝ᵥ βs n ω))| ≤ B' * (ε * (C * D)) := by
      intro i _
      obtain ⟨hL, hBi⟩ := h2 i
      have hm := abs_deriv_sub_sub_mul_le h.cumulant (h.pred_subset (hL _ hβ₀K))
        (h.pred_subset (hL _ hβsK)) (h3 i)
      have hs : ∑ k, |(O i ω).1 k| ≤ C := by
        calc ∑ k, |(O i ω).1 k| ≤ ∑ _k : κ, B' :=
              Finset.sum_le_sum fun k _ => (hBi k).trans (le_max_left _ _)
          _ = C := by simp [hC]
      have hd : |(O i ω).1 ⬝ᵥ β₀ - (O i ω).1 ⬝ᵥ βs n ω| ≤ C * D := by
        rw [← dotProduct_sub]
        refine (PopulationAdjustment.abs_dotProduct_le_norm_mul _ _).trans ?_
        rw [hD, norm_sub_rev, mul_comm]
        exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      rw [abs_mul]
      exact mul_le_mul ((hBi j).trans (le_max_left _ _))
        (hm.trans (mul_le_mul_of_nonneg_left hd hε.le)) (abs_nonneg _) hB'0
    have hu' : √(n : ℝ) * D ≤ ‖u n ω‖ := by
      have e : ‖u n ω‖ = √(n : ℝ) *
          ‖(WithLp.toLp 2 (βs n ω) - WithLp.toLp 2 β₀ : EuclideanSpace ℝ κ)‖ := by
        simp only [hudef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [e]
      exact mul_le_mul_of_nonneg_left
        (norm_ofLp_le (WithLp.toLp 2 (βs n ω) - WithLp.toLp 2 β₀ : EuclideanSpace ℝ κ))
        (Real.sqrt_nonneg _)
    have hsq : ‖u n ω‖ ≤ (1 + ‖u n ω‖) ^ 2 := by nlinarith [norm_nonneg (u n ω)]
    have hεC : B' * C * ε ≤ η := by
      have hpos : 0 < B' * C + 1 := by positivity
      rw [hεdef, mul_div_assoc', div_le_iff₀ hpos]
      nlinarith [mul_nonneg hB'0 hC0]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, abs_zero]
      positivity
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    calc |√(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (O i ω).1 j *
          (deriv b ((O i ω).1 ⬝ᵥ β₀) - deriv b ((O i ω).1 ⬝ᵥ βs n ω) -
            deriv (deriv b) ((O i ω).1 ⬝ᵥ βs n ω) *
              ((O i ω).1 ⬝ᵥ β₀ - (O i ω).1 ⬝ᵥ βs n ω)))|
        ≤ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ _i ∈ Finset.range n, B' * (ε * (C * D))) := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul,
            abs_of_nonneg (inv_nonneg.2 hn'.le)]
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      _ = B' * C * ε * (√(n : ℝ) * D) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
      _ ≤ η * (1 + ‖u n ω‖) ^ 2 := by
          calc B' * C * ε * (√(n : ℝ) * D) ≤ η * ‖u n ω‖ :=
                mul_le_mul hεC hu' (by positivity) hη.le
            _ ≤ η * (1 + ‖u n ω‖) ^ 2 := mul_le_mul_of_nonneg_left hsq hη.le
  exact TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => by simp)
    (ae_of_all _ fun ω => by simp) (hT1lim.add hT2)


/-- **The score statistic is the nested quadratic form of the score up to `o_p(1)`.** Under the
hypotheses of `tendstoInMeasure_nestedDeviance_sub_quadForm`, with no model for the response,
`Sₙ - Zₙᵀ (A⁻¹ - T (Tᵀ A T)⁻¹ Tᵀ) Zₙ → 0` in probability. -/
theorem tendstoInMeasure_nestedScore_sub_quadForm [DecidableEq κ] [DecidableEq ι]
    (hO : IsIIDSample O P) (h : FitRegular (P.map (O 0)) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (P.map (O 0))) {T : Matrix κ ι ℝ}
    (hT : Function.Injective T.mulVec) (hK' : IsCompact K') (hmaps : MapsTo T.mulVec K' K)
    {γ₀ : ι → ℝ} (hγ₀ : K' ∈ 𝓝 γ₀) (hβ₀ : K ∈ 𝓝 (T *ᵥ γ₀))
    (hscore : popScore (P.map (O 0)) b (T *ᵥ γ₀) = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => nestedScore b Θ K' T O n ω -
      quadForm (nestedForm (glmBread (P.map (O 0)) b (T *ᵥ γ₀)) T)
        (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          glmEstFun b (O i ω) (WithLp.toLp 2 (T *ᵥ γ₀))))) atTop (fun _ => 0) := by
  have : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  have hβK : T *ᵥ γ₀ ∈ K := mem_of_mem_nhds hβ₀
  set A := glmBread (P.map (O 0)) b (T *ᵥ γ₀) with hAdef
  have hApd := h.posDef_glmBread hβK
  have hA : IsUnit A.det := isUnit_iff_ne_zero.2 hApd.det_pos.ne'
  have hM : IsUnit (Tᵀ * A * T).det := by
    have := hApd.conjTranspose_mul_mul_same hT
    rw [conjTranspose_eq_transpose_of_trivial] at this
    exact isUnit_iff_ne_zero.2 this.det_pos.ne'
  set Z : ℕ → Ω → EuclideanSpace ℝ κ := fun n ω => √(n : ℝ) • ((n : ℝ)⁻¹ •
    ∑ i ∈ Finset.range n, glmEstFun b (O i ω) (WithLp.toLp 2 (T *ᵥ γ₀))) with hZ
  have hzero := integral_glmEstFun_eq_zero hO h hβK hscore
  have hclt := hO.tendstoInDistribution_multivariateGaussian
    (measurable_glmEstFun b (WithLp.toLp 2 (T *ᵥ γ₀))) (memLp_glmEstFun hO h hY2 hβK) HasLaw.id
  simp only [hzero, sub_zero] at hclt
  have hZb : BoundedInProbability P (fun n ω => ‖Z n ω‖) := hclt.boundedInProbability
  have hbd : ∀ F : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ,
      BoundedInProbability P (fun n ω => ‖F (Z n ω)‖) := fun F => by
    refine boundedInProbability_of_abs_le (hZb.const_mul (c := fun _ => ‖F‖) (B := ‖F‖)
      (Eventually.of_forall fun _ => le_of_eq (abs_norm _))) fun n ω => ?_
    rw [abs_norm, abs_of_nonneg (by positivity)]
    exact F.le_opNorm _
  -- the restricted fit in the full coordinates
  set βs : ℕ → Ω → κ → ℝ := fun n ω =>
    T *ᵥ canonicalFit b Θ K' (fun i ω => restrictRecord T (O i ω)) n ω with hβsdef
  have hexp2 := tendstoInMeasure_sqrt_smul_restrictedFit_sub hO h hY2 hT hK' hmaps hγ₀ hβK hscore
  set G := Matrix.toEuclideanCLM (𝕜 := ℝ) (T * (Tᵀ * A * T)⁻¹ * Tᵀ) with hG
  have hu : BoundedInProbability P (fun (n : ℕ) ω =>
      ‖√(n : ℝ) • (WithLp.toLp 2 (βs n ω) - WithLp.toLp 2 (T *ᵥ γ₀) : EuclideanSpace ℝ κ)‖) :=
    boundedInProbability_norm_of_sub (Y := fun n ω => G (Z n ω)) hexp2 (hbd G)
  have hcons : TendstoInMeasure P βs atTop (fun _ => T *ᵥ γ₀) := by
    set O' : ℕ → Ω → (ι → ℝ) × ℝ := fun i ω => restrictRecord T (O i ω) with hO'def
    have hO' : IsIIDSample O' P := hO.comp (measurable_restrictRecord T)
    have hlaw' : P.map (O' 0) = (P.map (O 0)).map (restrictRecord T) :=
      (AEMeasurable.map_map_of_aemeasurable (measurable_restrictRecord T).aemeasurable
        (hO.aemeasurable 0)).symm
    have h' : FitRegular (P.map (O' 0)) b Θ K' L := by
      rw [hlaw']; exact h.restrict hT hK' hmaps
    have hscore' : popScore (P.map (O' 0)) b γ₀ = 0 := by
      rw [hlaw']; exact popScore_map_restrictRecord_eq_zero h T hβK hscore
    exact (tendstoInMeasure_canonicalFit hO' h' (mem_of_mem_nhds hγ₀) hscore').comp_continuousAt
      (Continuous.matrix_mulVec continuous_const continuous_id).continuousAt
  have hsc := tendstoInMeasure_sqrt_smul_score_sub hO h hβ₀ hcons hu
  set A' := Matrix.toEuclideanCLM (𝕜 := ℝ) A with hA'
  set F := Matrix.toEuclideanCLM (𝕜 := ℝ) (A * nestedForm A T) with hF
  have hAexp : TendstoInMeasure P (fun (n : ℕ) ω => A' (√(n : ℝ) •
      (WithLp.toLp 2 (βs n ω) - WithLp.toLp 2 (T *ᵥ γ₀)) - G (Z n ω))) atTop (fun _ => 0) := by
    have := hexp2.comp_continuousAt A'.continuous.continuousAt
    refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => rfl)
      (ae_of_all _ fun ω => by simp) this
  have hac : TendstoInMeasure P (fun (n : ℕ) ω =>
      √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, glmEstFun b (O i ω)
        (WithLp.toLp 2 (βs n ω))) - F (Z n ω)) atTop (fun _ => 0) := by
    refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_)
      (ae_of_all _ fun ω => by simp) (hsc.sub hAexp)
    have hFZ : F (Z n ω) = Z n ω - A' (G (Z n ω)) := by
      ext k
      simp only [hF, hA', hG, nestedForm, Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_sub,
        Matrix.mul_sub, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mul_nonsing_inv A hA,
        Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    simp only [Pi.sub_apply, map_sub, hFZ]
    abel
  have hinfo := tendstoInMeasure_empiricalInfo hO h hβ₀ hcons
  have hdet : A.det ≠ 0 := hApd.det_pos.ne'
  have hcinv : ContinuousAt (fun M : κ → κ → ℝ => (fun j k => (Matrix.of M)⁻¹ j k))
      (fun j k => A j k) :=
    continuousAt_matrix_inv A (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)
  have hinv := hinfo.comp_continuousAt hcinv
  have hQ := tendstoInMeasure_quadForm_sub_quadForm hinv hac (hbd F)
  refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => rfl) hQ
  simp only [nestedScore]
  congr 1
  rw [← quadForm_inv_mul_nestedForm_mulVec (transpose_glmBread _ _ _) hA hM]
  rfl


omit [IsProbabilityMeasure P] in
/-- **The score statistic is almost everywhere measurable.** -/
theorem aemeasurable_nestedScore [DecidableEq κ] (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L) {T : Matrix κ ι ℝ} (hK' : IsCompact K')
    (hne' : K'.Nonempty) (n : ℕ) : AEMeasurable (nestedScore b Θ K' T O n) P := by
  have hO' : ∀ i, AEMeasurable (fun ω => restrictRecord T (O i ω)) P := fun i =>
    (measurable_restrictRecord T).comp_aemeasurable (hO.aemeasurable i)
  have hγ : AEMeasurable (fun ω => T *ᵥ canonicalFit b Θ K'
      (fun i ω => restrictRecord T (O i ω)) n ω) P :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable.comp_aemeasurable
      (aemeasurable_canonicalFit h.cumulant hK' hne' hO' n)
  have hdot : Measurable fun p : ((κ → ℝ) × ℝ) × (κ → ℝ) => p.1.1 ⬝ᵥ p.2 :=
    ((continuous_fst.comp continuous_fst).dotProduct continuous_snd).measurable
  have hinfo : Measurable fun p : ((κ → ℝ) × ℝ) × (κ → ℝ) => infoArray b p.1 p.2 :=
    measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun k =>
      (((measurable_deriv _).comp hdot).mul
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))).mul
        ((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst))
  have hM : AEMeasurable (fun ω => empiricalInfo b O n ω (T *ᵥ canonicalFit b Θ K'
      (fun i ω => restrictRecord T (O i ω)) n ω)) P :=
    (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      hinfo.comp_aemeasurable ((hO.aemeasurable i).prodMk hγ)).const_smul ((n : ℝ)⁻¹)
  have hinv : Measurable fun M : κ → κ → ℝ => (fun j k => (Matrix.of M)⁻¹ j k) := by
    have hdet : Continuous fun M : κ → κ → ℝ => (Matrix.of M).det :=
      Continuous.matrix_det continuous_id
    have hadj : Continuous fun M : κ → κ → ℝ => (fun j k => (Matrix.of M).adjugate j k) :=
      Continuous.matrix_adjugate continuous_id
    refine measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun k => ?_
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact hdet.measurable.inv.mul ((continuous_apply k).comp
      ((continuous_apply j).comp hadj)).measurable
  have hψ : Measurable fun p : ((κ → ℝ) × ℝ) × (κ → ℝ) =>
      glmEstFun b p.1 (WithLp.toLp 2 p.2) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun k =>
      ((measurable_snd.comp measurable_fst).sub ((measurable_deriv b).comp hdot)).mul
        ((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)))
  have hv : AEMeasurable (fun ω => √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      glmEstFun b (O i ω) (WithLp.toLp 2 (T *ᵥ canonicalFit b Θ K'
        (fun i ω => restrictRecord T (O i ω)) n ω)))) P :=
    ((Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      hψ.comp_aemeasurable ((hO.aemeasurable i).prodMk hγ)).const_smul
          ((n : ℝ)⁻¹)).const_smul (√(n : ℝ))
  have hq : Continuous fun p : (κ → κ → ℝ) × EuclideanSpace ℝ κ =>
      quadForm (Matrix.of p.1) p.2 :=
    ((PiLp.continuous_ofLp 2 _).comp continuous_snd).dotProduct
      (Continuous.matrix_mulVec continuous_fst ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  exact hq.measurable.comp_aemeasurable ((hinv.comp_aemeasurable hM).prodMk hv)

/-- **The score statistic and the deviance difference differ by `o_p(1)`**, under the hypotheses
of `tendstoInMeasure_nestedDeviance_sub_quadForm`. -/
theorem tendstoInMeasure_nestedScore_sub_nestedDeviance [DecidableEq κ]
    (hO : IsIIDSample O P) (h : FitRegular (P.map (O 0)) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (P.map (O 0))) {T : Matrix κ ι ℝ}
    (hT : Function.Injective T.mulVec) (hK' : IsCompact K') (hmaps : MapsTo T.mulVec K' K)
    {γ₀ : ι → ℝ} (hγ₀ : K' ∈ 𝓝 γ₀) (hβ₀ : K ∈ 𝓝 (T *ᵥ γ₀))
    (hscore : popScore (P.map (O 0)) b (T *ᵥ γ₀) = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => nestedScore b Θ K' T O n ω -
      nestedDeviance b Θ K K' T O n ω) atTop (fun _ => 0) := by
  classical
  exact TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => by simp)
    (ae_of_all _ fun ω => by simp)
    ((tendstoInMeasure_nestedScore_sub_quadForm hO h hY2 hT hK' hmaps hγ₀ hβ₀ hscore).sub
      (tendstoInMeasure_nestedDeviance_sub_quadForm hO h hY2 hT hK' hmaps hγ₀ hβ₀ hscore))

/-- **The score statistic and the Wald statistic differ by `o_p(1)`**, under the hypotheses of
`tendstoInMeasure_nestedDeviance_sub_quadForm`. -/
theorem tendstoInMeasure_nestedScore_sub_nestedWald [DecidableEq κ]
    (hO : IsIIDSample O P) (h : FitRegular (P.map (O 0)) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (P.map (O 0))) {T : Matrix κ ι ℝ}
    (hT : Function.Injective T.mulVec) (hK' : IsCompact K') (hmaps : MapsTo T.mulVec K' K)
    {γ₀ : ι → ℝ} (hγ₀ : K' ∈ 𝓝 γ₀) (hβ₀ : K ∈ 𝓝 (T *ᵥ γ₀))
    (hscore : popScore (P.map (O 0)) b (T *ᵥ γ₀) = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => nestedScore b Θ K' T O n ω -
      nestedWald b Θ K K' T O n ω) atTop (fun _ => 0) := by
  classical
  exact TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => by simp)
    (ae_of_all _ fun ω => by simp)
    ((tendstoInMeasure_nestedScore_sub_nestedDeviance hO h hY2 hT hK' hmaps hγ₀ hβ₀ hscore).sub
      (tendstoInMeasure_nestedWald_sub_nestedDeviance hO h hY2 hT hK' hmaps hγ₀ hβ₀ hscore))

variable {R : Measure (κ → ℝ)} [IsProbabilityMeasure R] {η : Kernel (κ → ℝ) ℝ}
  [IsMarkovKernel η]

/-- **The chi-squared limit of the score statistic.** Under the hypotheses of
`tendstoInDistribution_nestedDeviance`, `Sₙ / φ ⇒ χ²_{dim κ - dim ι}`. -/
theorem tendstoInDistribution_nestedScore [DecidableEq κ] (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = R ⊗ₘ η) (h : FitRegular (R ⊗ₘ η) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (R ⊗ₘ η)) {T : Matrix κ ι ℝ}
    (hT : Function.Injective T.mulVec) (hK' : IsCompact K') (hmaps : MapsTo T.mulVec K' K)
    {γ₀ : ι → ℝ} (hγ₀ : K' ∈ 𝓝 γ₀) (hβ₀ : K ∈ 𝓝 (T *ᵥ γ₀))
    (hmean : ∀ᵐ x ∂R, ∫ y, y ∂(η x) = deriv b (x ⬝ᵥ T *ᵥ γ₀)) {φ : ℝ} (hφ : 0 < φ)
    (hvar : ∀ᵐ x ∂R, ∫ y, (y - deriv b (x ⬝ᵥ T *ᵥ γ₀)) ^ 2 ∂(η x) =
      φ * deriv (deriv b) (x ⬝ᵥ T *ᵥ γ₀))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquared (Fintype.card κ - Fintype.card ι)) P') :
    TendstoInDistribution (fun (n : ℕ) ω => nestedScore b Θ K' T O n ω / φ)
      atTop W (fun _ => P) P' := by
  classical
  have hD := tendstoInDistribution_nestedDeviance hO hlaw h hY2 hT hK' hmaps hγ₀ hβ₀ hmean hφ
    hvar hW
  have hβK : T *ᵥ γ₀ ∈ K := mem_of_mem_nhds hβ₀
  have hscore := popScore_compProd_eq_zero h hβK hmean
  rw [← hlaw] at h hY2 hscore
  have hSD := (tendstoInMeasure_nestedScore_sub_nestedDeviance hO h hY2 hT hK' hmaps hγ₀ hβ₀
    hscore).const_mul φ⁻¹
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ W hD ?_ fun n =>
    (aemeasurable_nestedScore hO h hK' ⟨γ₀, mem_of_mem_nhds hγ₀⟩ n).div_const φ
  refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => by simp) hSD
  simp only [Pi.sub_apply]
  ring

end Sample

end GLM

end CausalInference
