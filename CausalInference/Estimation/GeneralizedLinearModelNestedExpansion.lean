/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelFitDeviance

/-!
# The quadratic expansion of the canonical log likelihood at the fit

Let the records `(X, Y)` of an i.i.d. sample have a law `ν` satisfying `GLM.FitRegular ν b Θ K L`
with a square integrable response, and let `β*` be a root of the population score equation
interior to `K`. Write `S_n` for the criterion `fitSum` of the first `n` records, `A` for the
bread `E[b''(X ⬝ β*) X Xᵀ]` and `Zₙ = √n n⁻¹ ∑_{i < n} ψ(Oᵢ, β*)` for the normalized score. This
file proves

`2 (S_n(β̂_n) - S_n(β*)) - Zₙᵀ A⁻¹ Zₙ → 0` in probability
(`tendstoInMeasure_two_mul_fitSum_sub_sub_quadForm`).

No model for the law of the response given the covariates is assumed. The steps are:

* **The empirical information at a random coefficient.** For every `β̃_n → β*` in probability,
  `Âₙ(β̃_n) = n⁻¹ ∑_{i < n} b''(Xᵢ ⬝ β̃_n) Xᵢ Xᵢᵀ → A` in probability
  (`tendstoInMeasure_empiricalInfo`), by the uniform law of large numbers on `K`.
* **The oscillation of `b''`.** For every `ε > 0`, with probability tending to one, `b''` varies
  by at most `ε` on every segment between `Xᵢ ⬝ β̃_n` and `Xᵢ ⬝ β*`
  (`withProbTendingToOne_oscillation`), by uniform continuity of `b''` on `L`.
* **The linear expansion** `√n (β̂_n - β*) = A⁻¹ Zₙ + o_p(1)`
  (`tendstoInMeasure_sqrt_smul_canonicalFit_sub`), from the vector Z-estimator theorem.
* **Quadratic forms of sequences bounded in probability**
  (`tendstoInMeasure_quadForm_sub_quadForm`).

## Main definitions

* `GLM.empiricalInfo`.

## Main results

* `tendstoInMeasure_empiricalInfo`, `withProbTendingToOne_oscillation`.
* `tendstoInMeasure_sqrt_smul_canonicalFit_sub`.
* `tendstoInMeasure_quadForm_sub_quadForm`.
* `tendstoInMeasure_two_mul_fitSum_sub_sub_quadForm`.

## References

* S. S. Wilks (1938), *The large sample distribution of the likelihood ratio for testing
  composite hypotheses*, Annals of Mathematical Statistics 9.
* L. Fahrmeir and H. Kaufmann (1985), *Consistency and asymptotic normality of the maximum
  likelihood estimator in generalized linear models*, Annals of Statistics 13.
* A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix ExpDispersion
open scoped ENNReal

variable {κ : Type*} [Fintype κ] {Θ L : Set ℝ} {b : ℝ → ℝ} {K : Set (κ → ℝ)}

/-! ### Bounds for quadratic forms -/

/-- A bilinear value of an array is bounded through sup norms:
`|v ⬝ A w| ≤ (card κ)² ‖A‖ ‖v‖ ‖w‖`. -/
theorem abs_dotProduct_of_mulVec_le_card (A : κ → κ → ℝ) (v w : κ → ℝ) :
    |v ⬝ᵥ Matrix.of A *ᵥ w| ≤ (Fintype.card κ : ℝ) ^ 2 * ‖A‖ * (‖v‖ * ‖w‖) := by
  have hv : ∀ i, |v i| ≤ ‖v‖ := fun i => by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i
  have hw : ∀ i, |w i| ≤ ‖w‖ := fun i => by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w i
  have hA : ∀ i j, |A i j| ≤ ‖A‖ := fun i j => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
  calc |v ⬝ᵥ Matrix.of A *ᵥ w| = |∑ i, ∑ j, v i * (A i j * w j)| := by
        simp [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ _i : κ, ∑ _j : κ, ‖v‖ * (‖A‖ * ‖w‖) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hv i) (mul_le_mul (hA i j) (hw j) (abs_nonneg _) (norm_nonneg _))
          (by positivity) (norm_nonneg _)
    _ = (Fintype.card κ : ℝ) ^ 2 * ‖A‖ * (‖v‖ * ‖w‖) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

omit [Fintype κ] in
/-- The sup norm of the coordinates of a Euclidean vector is at most its Euclidean norm. -/
theorem norm_ofLp_le [Fintype κ] (z : EuclideanSpace ℝ κ) : ‖WithLp.ofLp z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => PiLp.norm_apply_le z i

/-- A quadratic form is bounded through sup norms: `|zᵀ A z| ≤ (card κ)² ‖A‖ ‖z‖²`. -/
theorem abs_quadForm_of_le (A : κ → κ → ℝ) (z : EuclideanSpace ℝ κ) :
    |quadForm (Matrix.of A) z| ≤ (Fintype.card κ : ℝ) ^ 2 * ‖A‖ * ‖z‖ ^ 2 := by
  refine (abs_dotProduct_of_mulVec_le_card A _ _).trans ?_
  rw [show ‖z‖ ^ 2 = ‖z‖ * ‖z‖ from sq _]
  gcongr <;> exact norm_ofLp_le z

/-- The difference of two values of a quadratic form:
`aᵀ A a - cᵀ A c = (a - c)ᵀ A a + cᵀ A (a - c)`. -/
theorem quadForm_sub_quadForm (A : Matrix κ κ ℝ) (a c : EuclideanSpace ℝ κ) :
    quadForm A a - quadForm A c =
      WithLp.ofLp (a - c) ⬝ᵥ A *ᵥ WithLp.ofLp a + WithLp.ofLp c ⬝ᵥ A *ᵥ WithLp.ofLp (a - c) := by
  simp only [quadForm, WithLp.ofLp_sub, sub_dotProduct, mulVec_sub, dotProduct_sub]
  ring

/-- **The quadratic form of the inverse**: `(A⁻¹ z)ᵀ A (A⁻¹ z) = zᵀ A⁻¹ z` for an invertible `A`;
no symmetry is needed. -/
theorem quadForm_mulVec_inv [DecidableEq κ] {A : Matrix κ κ ℝ} (hA : A.det ≠ 0)
    (z : EuclideanSpace ℝ κ) :
    quadForm A (WithLp.toLp 2 (A⁻¹ *ᵥ WithLp.ofLp z)) = quadForm A⁻¹ z := by
  simp only [quadForm]
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), one_mulVec, dotProduct_comm]

/-! ### Sequences bounded in probability -/

section Bounded

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- A sequence dominated by a sequence bounded in probability is bounded in probability. -/
theorem boundedInProbability_of_abs_le {X Y : ℕ → Ω → ℝ} (hY : BoundedInProbability μ Y)
    (h : ∀ n ω, |X n ω| ≤ |Y n ω|) : BoundedInProbability μ X := by
  intro η hη
  obtain ⟨M, hM, hYM⟩ := hY η hη
  refine ⟨M, hM, hYM.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact hω.trans (h n ω)

/-- The norms of a sequence tending to zero in probability tend to zero in probability. -/
theorem tendstoInMeasure_norm_zero {E : Type*} [SeminormedAddCommGroup E] {X : ℕ → Ω → E}
    (hX : TendstoInMeasure μ X atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => ‖X n ω‖) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at hX ⊢
  intro ε hε
  simpa using hX ε hε

/-- **`o_p(1) + O_p(1)` is `O_p(1)`.** If `X n - Y n → 0` in probability and the norms of `Y n`
are bounded in probability, so are the norms of `X n`. -/
theorem boundedInProbability_norm_of_sub {E : Type*} [SeminormedAddCommGroup E]
    {X Y : ℕ → Ω → E} (hXY : TendstoInMeasure μ (fun n ω => X n ω - Y n ω) atTop (fun _ => 0))
    (hY : BoundedInProbability μ (fun n ω => ‖Y n ω‖)) :
    BoundedInProbability μ (fun n ω => ‖X n ω‖) := by
  have h1 := boundedInProbability_of_tendstoInMeasure (tendstoInMeasure_norm_zero hXY)
  refine boundedInProbability_of_abs_le (h1.add hY) fun n ω => ?_
  rw [abs_norm, abs_of_nonneg (by positivity)]
  calc ‖X n ω‖ = ‖(X n ω - Y n ω) + Y n ω‖ := by rw [sub_add_cancel]
    _ ≤ ‖X n ω - Y n ω‖ + ‖Y n ω‖ := norm_add_le _ _

/-- **`o_p(1) O_p(1)` is `o_p(1)`** for real sequences. -/
theorem tendstoInMeasure_mul_zero {X Y : ℕ → Ω → ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ => 0)) (hY : BoundedInProbability μ Y) :
    TendstoInMeasure μ (fun n ω => X n ω * Y n ω) atTop (fun _ => 0) :=
  hX.smul_boundedInProbability
    (boundedInProbability_of_abs_le hY fun n ω => by rw [Real.norm_eq_abs, abs_abs])

/-- **Quadratic forms of sequences bounded in probability.** If the arrays `M n → A` in
probability, `a n - c n → 0` in probability and the norms of `c n` are bounded in probability,
then `(a n)ᵀ (M n) (a n) - (c n)ᵀ A (c n) → 0` in probability. -/
theorem tendstoInMeasure_quadForm_sub_quadForm {M : ℕ → Ω → κ → κ → ℝ} {A : κ → κ → ℝ}
    (hM : TendstoInMeasure μ M atTop (fun _ => A)) {a c : ℕ → Ω → EuclideanSpace ℝ κ}
    (hac : TendstoInMeasure μ (fun n ω => a n ω - c n ω) atTop (fun _ => 0))
    (hc : BoundedInProbability μ (fun n ω => ‖c n ω‖)) :
    TendstoInMeasure μ (fun n ω => quadForm (Matrix.of (M n ω)) (a n ω) -
      quadForm (Matrix.of A) (c n ω)) atTop (fun _ => 0) := by
  set C : ℝ := (Fintype.card κ : ℝ) ^ 2
  have ha := boundedInProbability_norm_of_sub hac hc
  have hMA : TendstoInMeasure μ (fun n ω => C * ‖M n ω - A‖) atTop (fun _ => 0) := by
    have h1 : TendstoInMeasure μ (fun n ω => M n ω - A) atTop (fun _ => 0) := by
      have := hM.sub (tendstoInMeasure_const (μ := μ) A)
      simp only [sub_self] at this
      exact this
    have := (tendstoInMeasure_norm_zero h1).const_mul C
    simp only [mul_zero] at this
    exact this
  have hT1 := tendstoInMeasure_mul_zero (tendstoInMeasure_mul_zero hMA ha) ha
  have hac' : TendstoInMeasure μ (fun n ω => C * ‖A‖ * ‖a n ω - c n ω‖) atTop (fun _ => 0) := by
    have := (tendstoInMeasure_norm_zero hac).const_mul (C * ‖A‖)
    simp only [mul_zero] at this
    exact this
  have hT2 := tendstoInMeasure_mul_zero hac' (ha.add hc)
  have hT : TendstoInMeasure μ (fun n ω => C * ‖M n ω - A‖ * ‖a n ω‖ * ‖a n ω‖ +
      C * ‖A‖ * ‖a n ω - c n ω‖ * (‖a n ω‖ + ‖c n ω‖)) atTop 0 := by
    exact TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => rfl)
      (ae_of_all _ fun ω => by simp) (hT1.add hT2)
  refine TendstoInMeasure.of_norm_le (f := fun n ω => C * ‖M n ω - A‖ * ‖a n ω‖ * ‖a n ω‖ +
    C * ‖A‖ * ‖a n ω - c n ω‖ * (‖a n ω‖ + ‖c n ω‖)) hT (Eventually.of_forall fun n ω => ?_)
  simp only [Real.norm_eq_abs]
  have e : quadForm (Matrix.of (M n ω)) (a n ω) - quadForm (Matrix.of A) (c n ω) =
      quadForm (Matrix.of (M n ω - A)) (a n ω) +
        (quadForm (Matrix.of A) (a n ω) - quadForm (Matrix.of A) (c n ω)) := by
    simp only [quadForm, ← Matrix.of_sub_of, sub_mulVec, dotProduct_sub]
    ring
  rw [e, quadForm_sub_quadForm]
  have b1 := abs_quadForm_of_le (M n ω - A) (a n ω)
  have b2 := abs_dotProduct_of_mulVec_le_card A (WithLp.ofLp (a n ω - c n ω))
    (WithLp.ofLp (a n ω))
  have b3 := abs_dotProduct_of_mulVec_le_card A (WithLp.ofLp (c n ω))
    (WithLp.ofLp (a n ω - c n ω))
  have n1 := norm_ofLp_le (a n ω - c n ω)
  have n2 := norm_ofLp_le (a n ω)
  have n3 := norm_ofLp_le (c n ω)
  have hC : 0 ≤ C * ‖A‖ := by positivity
  have hb2 : |WithLp.ofLp (a n ω - c n ω) ⬝ᵥ Matrix.of A *ᵥ WithLp.ofLp (a n ω)| ≤
      C * ‖A‖ * (‖a n ω - c n ω‖ * ‖a n ω‖) :=
    b2.trans (mul_le_mul_of_nonneg_left (mul_le_mul n1 n2 (norm_nonneg _) (norm_nonneg _)) hC)
  have hb3 : |WithLp.ofLp (c n ω) ⬝ᵥ Matrix.of A *ᵥ WithLp.ofLp (a n ω - c n ω)| ≤
      C * ‖A‖ * (‖c n ω‖ * ‖a n ω - c n ω‖) :=
    b3.trans (mul_le_mul_of_nonneg_left (mul_le_mul n3 n1 (norm_nonneg _) (norm_nonneg _)) hC)
  have hpos : 0 ≤ C * ‖M n ω - A‖ * ‖a n ω‖ * ‖a n ω‖ +
      C * ‖A‖ * ‖a n ω - c n ω‖ * (‖a n ω‖ + ‖c n ω‖) := by positivity
  rw [abs_of_nonneg hpos]
  calc |quadForm (Matrix.of (M n ω - A)) (a n ω) +
        (WithLp.ofLp (a n ω - c n ω) ⬝ᵥ Matrix.of A *ᵥ WithLp.ofLp (a n ω) +
          WithLp.ofLp (c n ω) ⬝ᵥ Matrix.of A *ᵥ WithLp.ofLp (a n ω - c n ω))|
      ≤ |quadForm (Matrix.of (M n ω - A)) (a n ω)| +
        (|WithLp.ofLp (a n ω - c n ω) ⬝ᵥ Matrix.of A *ᵥ WithLp.ofLp (a n ω)| +
          |WithLp.ofLp (c n ω) ⬝ᵥ Matrix.of A *ᵥ WithLp.ofLp (a n ω - c n ω)|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ C * ‖M n ω - A‖ * ‖a n ω‖ ^ 2 + (C * ‖A‖ * (‖a n ω - c n ω‖ * ‖a n ω‖) +
          C * ‖A‖ * (‖c n ω‖ * ‖a n ω - c n ω‖)) := add_le_add b1 (add_le_add hb2 hb3)
    _ = _ := by ring

end Bounded

/-! ### The empirical information at a random coefficient -/

/-- The **information array** of one record: `b''(x ⬝ β) x xᵀ`, as an array `κ → κ → ℝ`. -/
noncomputable def infoArray (b : ℝ → ℝ) (q : (κ → ℝ) × ℝ) (β : κ → ℝ) : κ → κ → ℝ :=
  fun j k => deriv (deriv b) (q.1 ⬝ᵥ β) * q.1 j * q.1 k

/-- The **empirical information** `n⁻¹ ∑_{i < n} b''(Xᵢ ⬝ β) Xᵢ Xᵢᵀ` of the first `n` records. -/
noncomputable def empiricalInfo {Ω : Type*} (b : ℝ → ℝ) (O : ℕ → Ω → (κ → ℝ) × ℝ) (n : ℕ)
    (ω : Ω) (β : κ → ℝ) : κ → κ → ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, infoArray b (O i ω) β

omit [Fintype κ] in
theorem measurable_infoArray [Fintype κ] (b : ℝ → ℝ) (β : κ → ℝ) :
    Measurable fun q : (κ → ℝ) × ℝ => infoArray b q β :=
  measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun k =>
    (((measurable_deriv _).comp (continuous_fst.dotProduct continuous_const).measurable).mul
      ((measurable_pi_apply j).comp measurable_fst)).mul
      ((measurable_pi_apply k).comp measurable_fst)

omit [Fintype κ] in
/-- The quadratic form of the empirical information is the average of the record
contributions: `vᵀ Âₙ(β) v = n⁻¹ ∑_{i < n} b''(Xᵢ ⬝ β) (Xᵢ ⬝ v)²`. -/
theorem dotProduct_empiricalInfo_mulVec [Fintype κ] {Ω : Type*} (b : ℝ → ℝ)
    (O : ℕ → Ω → (κ → ℝ) × ℝ) (n : ℕ) (ω : Ω) (β v : κ → ℝ) :
    v ⬝ᵥ Matrix.of (empiricalInfo b O n ω β) *ᵥ v =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        deriv (deriv b) ((O i ω).1 ⬝ᵥ β) * ((O i ω).1 ⬝ᵥ v) ^ 2 := by
  have hM : ∀ j k, empiricalInfo b O n ω β j k =
      ∑ i ∈ Finset.range n, (n : ℝ)⁻¹ * infoArray b (O i ω) β j k := fun j k => by
    simp [empiricalInfo, Finset.sum_apply, Finset.mul_sum]
  have hR : ∀ i, deriv (deriv b) ((O i ω).1 ⬝ᵥ β) * ((O i ω).1 ⬝ᵥ v) ^ 2 =
      ∑ j, ∑ k, v j * (infoArray b (O i ω) β j k * v k) := fun i => by
    rw [PosteriorLimit.sq_dotProduct_mul_eq]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [infoArray]
    ring
  rw [Finset.sum_congr rfl fun i _ => hR i]
  simp only [dotProduct, mulVec, Matrix.of_apply, hM, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

omit [Fintype κ] in
/-- **The quadratic form of the empirical information at the normalized difference** is the sum
of the record contributions:
`(√n (β - β'))ᵀ Âₙ(β) (√n (β - β')) = ∑_{i < n} b''(Xᵢ ⬝ β) (Xᵢ ⬝ (β - β'))²`. -/
theorem quadForm_empiricalInfo [Fintype κ] {Ω : Type*} (b : ℝ → ℝ)
    (O : ℕ → Ω → (κ → ℝ) × ℝ) (n : ℕ) (ω : Ω) (β β' : κ → ℝ) :
    quadForm (Matrix.of (empiricalInfo b O n ω β))
        (√(n : ℝ) • (WithLp.toLp 2 β - WithLp.toLp 2 β' : EuclideanSpace ℝ κ)) =
      ∑ i ∈ Finset.range n, deriv (deriv b) ((O i ω).1 ⬝ᵥ β) * ((O i ω).1 ⬝ᵥ (β - β')) ^ 2 := by
  have e : WithLp.ofLp (√(n : ℝ) • (WithLp.toLp 2 β - WithLp.toLp 2 β' :
      EuclideanSpace ℝ κ)) = √(n : ℝ) • (β - β') := rfl
  rw [quadForm, e, mulVec_smul, dotProduct_smul, smul_dotProduct,
    dotProduct_empiricalInfo_mulVec, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, Real.sq_sqrt (Nat.cast_nonneg n)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_mul]

section Sample

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → (κ → ℝ) × ℝ}

/-- **The empirical information at a consistent coefficient converges to the bread.** For an
i.i.d. sample whose law satisfies `FitRegular`, `β₀` interior to `K` and `β̃_n → β₀` in
probability, `n⁻¹ ∑_{i < n} b''(Xᵢ ⬝ β̃_n) Xᵢ Xᵢᵀ → A = E[b''(X ⬝ β₀) X Xᵀ]` in probability. The
uniform law of large numbers on `K` applies with the constant envelope `M B²`, `M` a bound of
`b''` on `L` and `B` a bound of the covariates. -/
theorem tendstoInMeasure_empiricalInfo (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L) {β₀ : κ → ℝ} (hβ₀ : K ∈ 𝓝 β₀)
    {βs : ℕ → Ω → κ → ℝ} (hβs : TendstoInMeasure P βs atTop (fun _ => β₀)) :
    TendstoInMeasure P (fun n ω => empiricalInfo b O n ω (βs n ω)) atTop
      (fun _ => fun j k => glmBread (P.map (O 0)) b β₀ j k) := by
  have : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  obtain ⟨B, hB⟩ := h.bound
  have hβK : β₀ ∈ K := mem_of_mem_nhds hβ₀
  obtain ⟨hc, hu⟩ := uniform_law_of_large_numbers hO h.isCompact (ψ := infoArray b)
    (fun β _ => measurable_infoArray b β) (by
      filter_upwards [h.ae_admissible] with q hq
      refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => ?_
      exact ((h.cumulant.continuousOn_deriv_deriv.comp
        (continuous_const.dotProduct continuous_id).continuousOn fun β hβ => hq β hβ).mul
        continuousOn_const).mul continuousOn_const)
    (H := fun _ => M * max B 0 * max B 0) (integrable_const _) (by
      filter_upwards [h.pred_mem, hB] with q hq hqB β hβ
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
      rw [Real.norm_eq_abs, infoArray, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hM _ (hq β hβ)).2.2.2 ((hqB j).trans (le_max_left _ _))
        (abs_nonneg _) hM0) ((hqB k).trans (le_max_left _ _)) (abs_nonneg _) (by positivity))
  have hlim := hu.comp_tendstoInMeasure hβ₀ (hc.continuousAt hβ₀) hβs
  have e : ∫ z, infoArray b z β₀ ∂(P.map (O 0)) =
      fun j k => glmBread (P.map (O 0)) b β₀ j k := by
    funext j k
    rw [integral_apply_apply (F := fun z => infoArray b z β₀)
      (fun i j => h.integrable_breadEntry hβK i j) j k]
    rfl
  rw [e] at hlim
  exact hlim

/-! ### The oscillation of `b''` along the segments -/

omit [IsProbabilityMeasure P] in
/-- **The oscillation of `b''` along the segments tends to zero in probability.** For an i.i.d.
sample whose law satisfies `FitRegular`, `β₀` interior to `K` and `β̃_n → β₀` in probability, for
every `ε > 0`, with probability tending to one, `|b''(s) - b''(Xᵢ ⬝ β̃_n)| ≤ ε` for every record
`i` and every `s` between `Xᵢ ⬝ β̃_n` and `Xᵢ ⬝ β₀`. The segment lies in `L` once `β̃_n` is in a
ball around `β₀` inside `K`, and `b''` is uniformly continuous on the compact `L`. -/
theorem withProbTendingToOne_oscillation (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L) {β₀ : κ → ℝ} (hβ₀ : K ∈ 𝓝 β₀)
    {βs : ℕ → Ω → κ → ℝ} (hβs : TendstoInMeasure P βs atTop (fun _ => β₀)) {ε : ℝ}
    (hε : 0 < ε) :
    WithProbTendingToOne P (fun n => {ω | ∀ i, ∀ s ∈ uIcc ((O i ω).1 ⬝ᵥ βs n ω)
      ((O i ω).1 ⬝ᵥ β₀), |deriv (deriv b) s - deriv (deriv b) ((O i ω).1 ⬝ᵥ βs n ω)| ≤ ε}) := by
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.1 hβ₀
  obtain ⟨B, hB⟩ := h.bound
  have huc := h.isCompact_pred.uniformContinuousOn_of_continuous
    (h.cumulant.continuousOn_deriv_deriv.mono h.pred_subset)
  obtain ⟨δ, hδ, hδL⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  set C : ℝ := Fintype.card κ * max B 0 + 1 with hC
  have hC0 : 0 < C := by positivity
  refine ((hβs.withProbTendingToOne_dist_lt (lt_min hr (div_pos hδ hC0))).inter
    (WithProbTendingToOne.of_ae (hO.ae_forall (h.pred_mem.and hB)))).mono fun n ω hω => ?_
  obtain ⟨h1, h2⟩ := hω
  simp only [mem_ofPred_eq] at h1 h2 ⊢
  intro i s hs
  obtain ⟨hL, hBi⟩ := h2 i
  set x := (O i ω).1
  set β₁ := βs n ω
  have hd : dist β₁ β₀ < r := lt_of_lt_of_le h1 (min_le_left _ _)
  have hd' : dist β₁ β₀ < δ / C := lt_of_lt_of_le h1 (min_le_right _ _)
  rw [← segment_eq_uIcc, segment_eq_image'] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  have hseg : β₁ + t • (β₀ - β₁) ∈ K := by
    refine hrK ((convex_ball β₀ r).segment_subset (Metric.mem_ball.2 hd)
      (Metric.mem_ball_self hr) ?_)
    rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  have es : x ⬝ᵥ β₁ + t • (x ⬝ᵥ β₀ - x ⬝ᵥ β₁) = x ⬝ᵥ (β₁ + t • (β₀ - β₁)) := by
    simp [dotProduct_add, dotProduct_smul, dotProduct_sub]
  have hsL : x ⬝ᵥ β₁ + t • (x ⬝ᵥ β₀ - x ⬝ᵥ β₁) ∈ L := by rw [es]; exact hL _ hseg
  have haL : x ⬝ᵥ β₁ ∈ L := hL _ (hrK (Metric.mem_ball.2 hd))
  have hsum : ∑ j, |x j| ≤ Fintype.card κ * max B 0 := by
    calc ∑ j, |x j| ≤ ∑ _j : κ, max B 0 :=
          Finset.sum_le_sum fun j _ => (hBi j).trans (le_max_left _ _)
      _ = Fintype.card κ * max B 0 := by simp
  have hxd : |x ⬝ᵥ β₀ - x ⬝ᵥ β₁| < δ := by
    rw [← dotProduct_sub]
    refine (PopulationAdjustment.abs_dotProduct_le_norm_mul x _).trans_lt ?_
    rw [← dist_eq_norm, dist_comm]
    calc dist β₁ β₀ * ∑ j, |x j| ≤ dist β₁ β₀ * C :=
          mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
      _ < δ / C * C := mul_lt_mul_of_pos_right hd' hC0
      _ = δ := div_mul_cancel₀ δ hC0.ne'
  have hdist : dist (x ⬝ᵥ β₁ + t • (x ⬝ᵥ β₀ - x ⬝ᵥ β₁)) (x ⬝ᵥ β₁) < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
    calc t * |x ⬝ᵥ β₀ - x ⬝ᵥ β₁| ≤ 1 * |x ⬝ᵥ β₀ - x ⬝ᵥ β₁| :=
          mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
      _ < δ := by rw [one_mul]; exact hxd
  have := hδL _ hsL _ haL hdist
  rw [Real.dist_eq] at this
  exact this.le

/-! ### The linear expansion of the fit -/

/-- **The linear expansion of the canonical fit.** For an i.i.d. sample whose law `ν` satisfies
`FitRegular` with a square integrable response and a root `β*` of the population score equation
interior to `K`, `√n (β̂_n - β*) - A⁻¹ Zₙ → 0` in probability, where `A` is the bread and
`Zₙ = √n n⁻¹ ∑_{i < n} ψ(Oᵢ, β*)` the normalized score. No model for the law of the response
given the covariates is assumed. -/
theorem tendstoInMeasure_sqrt_smul_canonicalFit_sub [DecidableEq κ] (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (P.map (O 0))) {β' : κ → ℝ} (hβ' : K ∈ 𝓝 β')
    (hscore : popScore (P.map (O 0)) b β' = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) •
        (WithLp.toLp 2 (canonicalFit b Θ K O n ω) - WithLp.toLp 2 β' : EuclideanSpace ℝ κ) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) (glmBread (P.map (O 0)) b β')⁻¹
        (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          glmEstFun b (O i ω) (WithLp.toLp 2 β')))) atTop (fun _ => 0) := by
  have : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  set ν := P.map (O 0) with hν
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  obtain ⟨B, hB⟩ := h.bound
  have hβK : β' ∈ K := mem_of_mem_nhds hβ'
  have hcons := tendstoInMeasure_canonicalFit hO h hβK hscore
  have hpre : WithLp.ofLp ⁻¹' K ∈ 𝓝 (WithLp.toLp 2 β' : EuclideanSpace ℝ κ) :=
    (PiLp.continuous_ofLp 2 _).continuousAt.preimage_mem_nhds (by simpa using hβ')
  obtain ⟨r, hr, hrK⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hpre
  have hball : ∀ θ ∈ Metric.closedBall (WithLp.toLp 2 β' : EuclideanSpace ℝ κ) r,
      WithLp.ofLp θ ∈ K := fun θ hθ => hrK hθ
  have hlinm : ∀ β : κ → ℝ, Measurable fun q : (κ → ℝ) × ℝ => q.1 ⬝ᵥ β := fun β =>
    (continuous_fst.dotProduct continuous_const).measurable
  have hψm := measurable_glmEstFun b (WithLp.toLp 2 β')
  have hJm : ∀ θ ∈ Metric.closedBall (WithLp.toLp 2 β' : EuclideanSpace ℝ κ) r, ∀ i j,
      Measurable fun q : (κ → ℝ) × ℝ => glmEstJac b q θ i j := fun θ _ i j =>
    ((((measurable_deriv (deriv b)).comp (hlinm _)).mul
      ((measurable_pi_apply i).comp measurable_fst)).mul
      ((measurable_pi_apply j).comp measurable_fst)).neg
  have hderiv : ∀ᵐ q ∂ν, ∀ θ ∈ Metric.closedBall (WithLp.toLp 2 β' : EuclideanSpace ℝ κ) r,
      HasFDerivAt (glmEstFun b q) (Matrix.toEuclideanCLM (𝕜 := ℝ) (glmEstJac b q θ)) θ :=
    h.ae_admissible.mono fun q hq θ hθ =>
      hasFDerivAt_glmEstFun h.cumulant q (hq _ (hball θ hθ))
  have hcont : ∀ᵐ q ∂ν, ∀ i j, ContinuousOn (fun θ => glmEstJac b q θ i j)
      (Metric.closedBall (WithLp.toLp 2 β' : EuclideanSpace ℝ κ) r) := by
    filter_upwards [h.ae_admissible] with q hq i j
    have hc : ContinuousOn (fun θ : EuclideanSpace ℝ κ => deriv (deriv b)
        (q.1 ⬝ᵥ WithLp.ofLp θ)) (Metric.closedBall (WithLp.toLp 2 β') r) :=
      h.cumulant.continuousOn_deriv_deriv.comp
        (continuous_const.dotProduct (PiLp.continuous_ofLp 2 _)).continuousOn
        fun θ hθ => hq _ (hball θ hθ)
    exact ((hc.mul continuousOn_const).mul continuousOn_const).neg
  have hdom : ∀ᵐ q ∂ν, ∀ θ ∈ Metric.closedBall (WithLp.toLp 2 β' : EuclideanSpace ℝ κ) r,
      ∀ i j, |glmEstJac b q θ i j| ≤ (fun _ => M * max B 0 * max B 0) q := by
    filter_upwards [h.pred_mem, hB] with q hq hqB θ hθ i j
    simp only [glmEstJac, Matrix.of_apply, abs_neg, abs_mul]
    exact mul_le_mul (mul_le_mul (hM _ (hq _ (hball θ hθ))).2.2.2
      ((hqB i).trans (le_max_left _ _)) (abs_nonneg _) hM0)
      ((hqB j).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  have hzero := integral_glmEstFun_eq_zero hO h hβK hscore
  have hmemLp := memLp_glmEstFun hO h hY2 hβK
  have hbread := breadMatrix_glmEstJac ν b β'
  have hA : (breadMatrix ν (glmEstJac b) (WithLp.toLp 2 β')).det ≠ 0 := by
    rw [hbread]
    exact (h.posDef_glmBread hβK).det_pos.ne'
  have hroot := withProbTendingToOne_sum_glmEstFun_eq_zero hO h hβ' hcons
  have hres := vectorZEstimator_tendstoInMeasure_sub hO hr hψm hJm hderiv hcont
    (integrable_const _) hdom hzero hmemLp hA
    (θh := fun n ω => WithLp.toLp 2 (canonicalFit b Θ K O n ω))
    (hcons.comp_continuousAt (PiLp.continuous_toLp 2 _).continuousAt)
    ((tendstoInMeasure_const (μ := P) (0 : EuclideanSpace ℝ κ)).congr_withProbTendingToOne
      hroot fun n ω hω => by
        simp only [Set.mem_ofPred_eq] at hω
        simp [hω])
  rw [hbread] at hres
  exact hres

/-! ### The quadratic expansion at the fit -/

/-- **The quadratic expansion of the canonical log likelihood at the fit.** For an i.i.d. sample
whose law `ν` satisfies `FitRegular` with a square integrable response and a root `β*` of the
population score equation interior to `K`,
`2 (S_n(β̂_n) - S_n(β*)) - Zₙᵀ A⁻¹ Zₙ → 0` in probability, with `S_n` the criterion of the first
`n` records, `A` the bread and `Zₙ = √n n⁻¹ ∑_{i < n} ψ(Oᵢ, β*)` the normalized score. No model
for the law of the response given the covariates is assumed. With probability tending to one
the fit is an interior root of the sample score equations and the oscillation of `b''` along
the segments is small, so `abs_two_mul_fitSum_sub_sub_le` bounds the remainder of
`2 (S_n(β̂_n) - S_n(β*)) - uₙᵀ Âₙ(β̂_n) uₙ`, `uₙ = √n (β̂_n - β*)`; then `Âₙ(β̂_n) → A` and
`uₙ = A⁻¹ Zₙ + o_p(1)`. -/
theorem tendstoInMeasure_two_mul_fitSum_sub_sub_quadForm [DecidableEq κ] (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (P.map (O 0))) {β' : κ → ℝ} (hβ' : K ∈ 𝓝 β')
    (hscore : popScore (P.map (O 0)) b β' = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      2 * (fitSum b Θ K (fun i : Fin n => O i ω) (canonicalFit b Θ K O n ω) -
        fitSum b Θ K (fun i : Fin n => O i ω) β') -
      quadForm (glmBread (P.map (O 0)) b β')⁻¹ (√(n : ℝ) • ((n : ℝ)⁻¹ •
        ∑ i ∈ Finset.range n, glmEstFun b (O i ω) (WithLp.toLp 2 β')))) atTop (fun _ => 0) := by
  have : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  set ν := P.map (O 0) with hν
  set A := glmBread ν b β' with hAdef
  have hβK : β' ∈ K := mem_of_mem_nhds hβ'
  have hAdet : A.det ≠ 0 := (h.posDef_glmBread hβK).det_pos.ne'
  have hne : K.Nonempty := ⟨β', hβK⟩
  set Z : ℕ → Ω → EuclideanSpace ℝ κ := fun n ω => √(n : ℝ) • ((n : ℝ)⁻¹ •
    ∑ i ∈ Finset.range n, glmEstFun b (O i ω) (WithLp.toLp 2 β')) with hZ
  set u : ℕ → Ω → EuclideanSpace ℝ κ := fun n ω => √(n : ℝ) •
    (WithLp.toLp 2 (canonicalFit b Θ K O n ω) - WithLp.toLp 2 β') with hu
  set c : ℕ → Ω → EuclideanSpace ℝ κ := fun n ω =>
    Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ (Z n ω) with hc
  have hexp : TendstoInMeasure P (fun n ω => u n ω - c n ω) atTop (fun _ => 0) :=
    tendstoInMeasure_sqrt_smul_canonicalFit_sub hO h hY2 hβ' hscore
  have hzero := integral_glmEstFun_eq_zero hO h hβK hscore
  have hclt := hO.tendstoInDistribution_multivariateGaussian
    (measurable_glmEstFun b (WithLp.toLp 2 β')) (memLp_glmEstFun hO h hY2 hβK) HasLaw.id
  simp only [hzero, sub_zero] at hclt
  have hZb : BoundedInProbability P (fun n ω => ‖Z n ω‖) := hclt.boundedInProbability
  have hcb : BoundedInProbability P (fun n ω => ‖c n ω‖) := by
    refine boundedInProbability_of_abs_le (hZb.const_mul (c := fun _ =>
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖) (B := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖)
      (Eventually.of_forall fun _ => le_of_eq (abs_norm _))) fun n ω => ?_
    rw [abs_norm, abs_of_nonneg (by positivity)]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹).le_opNorm _
  have hub := boundedInProbability_norm_of_sub hexp hcb
  have hcons := tendstoInMeasure_canonicalFit hO h hβK hscore
  have hinfo := tendstoInMeasure_empiricalInfo hO h hβ' hcons
  have hQ := tendstoInMeasure_quadForm_sub_quadForm hinfo hexp hcb
  have hcq : ∀ n ω, quadForm (Matrix.of fun j k => A j k) (c n ω) =
      quadForm A⁻¹ (Z n ω) := fun n ω => by
    rw [← quadForm_mulVec_inv hAdet]
    rfl
  -- the remainder of the quadratic expansion
  obtain ⟨B, hB⟩ := h.bound
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.1 hβ'
  set C : ℝ := Fintype.card κ * max B 0 with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hrem : TendstoInMeasure P (fun (n : ℕ) ω =>
      2 * (fitSum b Θ K (fun i : Fin n => O i ω) (canonicalFit b Θ K O n ω) -
        fitSum b Θ K (fun i : Fin n => O i ω) β') -
      quadForm (Matrix.of (empiricalInfo b O n ω (canonicalFit b Θ K O n ω))) (u n ω))
      atTop 0 := by
    refine ParametricFamily.tendstoInMeasure_zero_of_abs_le_mul_sq
      (X := fun n ω => ‖u n ω‖)
      (boundedInProbability_of_abs_le hub fun n ω => by rw [norm_norm]) fun η hη => ?_
    set ε : ℝ := η / (2 * (C ^ 2 + 1)) with hεdef
    have hε : 0 < ε := by positivity
    refine (((hcons.withProbTendingToOne_dist_lt hr).inter
      (WithProbTendingToOne.of_ae (hO.ae_forall ((h.ae_admissible.and h.pred_mem).and
        hB)))).inter (withProbTendingToOne_oscillation hO h hβ' hcons hε)).mono
      fun n ω hω => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := hω
    simp only [mem_ofPred_eq] at h1 h2 h3 ⊢
    set βh := canonicalFit b Θ K O n ω with hβh
    have hβhK : βh ∈ K := (canonicalFit_mem_isMaxOn h.cumulant h.isCompact hne O n ω).1
    have hKn : K ∈ 𝓝 βh := Metric.mem_nhds_iff.2
      ⟨r - dist βh β', sub_pos.2 h1, fun y hy => hrK (by
        rw [Metric.mem_ball] at hy ⊢
        linarith [dist_triangle y βh β'])⟩
    have hx : ∀ i : Fin n, (O i ω).1 ∈ admissibleCovariates K Θ := fun i => (h2 i).1.1
    have hroot := sampleScore_eq_zero_of_isMaxOn h.cumulant (x := fun i : Fin n => O i ω) hx
      hKn (canonicalFit_mem_isMaxOn h.cumulant h.isCompact hne O n ω).2
    have hexpd := abs_two_mul_fitSum_sub_sub_le h.cumulant (x := fun i : Fin n => O i ω) hx
      hβK hβhK hroot (ε := ε) fun i => h3 i
    have hq : quadForm (Matrix.of (empiricalInfo b O n ω βh)) (u n ω) =
        ∑ i : Fin n, deriv (deriv b) ((O i ω).1 ⬝ᵥ βh) * ((O i ω).1 ⬝ᵥ (β' - βh)) ^ 2 := by
      rw [quadForm_empiricalInfo, ← Fin.sum_univ_eq_sum_range
        (fun i => deriv (deriv b) ((O i ω).1 ⬝ᵥ βh) * ((O i ω).1 ⬝ᵥ (βh - β')) ^ 2)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← neg_sub βh β', dotProduct_neg, neg_sq]
    have hsq : ∀ i : Fin n, ((O i ω).1 ⬝ᵥ (β' - βh)) ^ 2 ≤
        C ^ 2 * ‖(WithLp.toLp 2 βh - WithLp.toLp 2 β' : EuclideanSpace ℝ κ)‖ ^ 2 := by
      intro i
      have hs : ∑ j, |(O i ω).1 j| ≤ C := by
        calc ∑ j, |(O i ω).1 j| ≤ ∑ _j : κ, max B 0 :=
              Finset.sum_le_sum fun j _ => ((h2 i).2 j).trans (le_max_left _ _)
          _ = C := by simp [hCdef]
      have h0 : ‖β' - βh‖ ≤ ‖(WithLp.toLp 2 βh - WithLp.toLp 2 β' : EuclideanSpace ℝ κ)‖ := by
        rw [norm_sub_rev (WithLp.toLp 2 βh)]
        exact norm_ofLp_le (WithLp.toLp 2 β' - WithLp.toLp 2 βh : EuclideanSpace ℝ κ)
      have h1' := PopulationAdjustment.abs_dotProduct_le_norm_mul (O i ω).1 (β' - βh)
      rw [← sq_abs]
      have : |(O i ω).1 ⬝ᵥ (β' - βh)| ≤
          C * ‖(WithLp.toLp 2 βh - WithLp.toLp 2 β' : EuclideanSpace ℝ κ)‖ := by
        calc |(O i ω).1 ⬝ᵥ (β' - βh)| ≤ ‖β' - βh‖ * ∑ j, |(O i ω).1 j| := h1'
          _ ≤ ‖(WithLp.toLp 2 βh - WithLp.toLp 2 β' : EuclideanSpace ℝ κ)‖ * C :=
            mul_le_mul h0 hs (Finset.sum_nonneg fun j _ => abs_nonneg _) (norm_nonneg _)
          _ = _ := mul_comm _ _
      calc |(O i ω).1 ⬝ᵥ (β' - βh)| ^ 2 ≤
            (C * ‖(WithLp.toLp 2 βh - WithLp.toLp 2 β' : EuclideanSpace ℝ κ)‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = _ := by ring
    have hnu : ‖u n ω‖ ^ 2 =
        n * ‖(WithLp.toLp 2 βh - WithLp.toLp 2 β' : EuclideanSpace ℝ κ)‖ ^ 2 := by
      simp only [hu, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg n)]
      rfl
    have hsum : ∑ i : Fin n, ((O i ω).1 ⬝ᵥ (β' - βh)) ^ 2 ≤ C ^ 2 * ‖u n ω‖ ^ 2 := by
      calc ∑ i : Fin n, ((O i ω).1 ⬝ᵥ (β' - βh)) ^ 2 ≤ ∑ _i : Fin n,
            C ^ 2 * ‖(WithLp.toLp 2 βh - WithLp.toLp 2 β' : EuclideanSpace ℝ κ)‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => hsq i
        _ = C ^ 2 * ‖u n ω‖ ^ 2 := by rw [hnu]; simp; ring
    rw [hq]
    refine hexpd.trans ?_
    calc 2 * ε * ∑ i : Fin n, ((O i ω).1 ⬝ᵥ (β' - βh)) ^ 2 ≤ 2 * ε * (C ^ 2 * ‖u n ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ η * ‖u n ω‖ ^ 2 := by
          have : 2 * ε * C ^ 2 ≤ η := by
            have hpos : 0 < C ^ 2 + 1 := by positivity
            rw [hεdef, show 2 * (η / (2 * (C ^ 2 + 1))) * C ^ 2 = η * C ^ 2 / (C ^ 2 + 1) by
              field_simp, div_le_iff₀ hpos]
            nlinarith [sq_nonneg C]
          have h' := mul_le_mul_of_nonneg_right this (sq_nonneg ‖u n ω‖)
          linarith [h']
  have htot := hrem.add hQ
  refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    htot
  · simp only [Pi.add_apply]
    rw [hcq]
    ring
  · simp

end Sample

end GLM

end CausalInference
