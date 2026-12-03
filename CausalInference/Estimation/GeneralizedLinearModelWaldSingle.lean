/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelWaldConstraint
public import CausalInference.Estimation.GeneralizedLinearModelFitDelta

/-!
# The Wald statistic of a single linear constraint and the z statistic

For a single constraint `c ⬝ β = 0`, the constraint matrix is the row `c`
(`Matrix.replicateRow (Fin 1) c`) and the Wald statistic in constraint form is
`W^c_n = n (c ⬝ β̂_n)² / (c ⬝ Âₙ(β̂_n)⁻¹ c)` when the denominator is not `0`
(`GLM.constraintWald_replicateRow`). The
**z statistic** is `zₙ = √n (c ⬝ β̂_n) / √(c ⬝ Âₙ(β̂_n)⁻¹ c)` (`GLM.waldZ`). This file proves:

* when `c ⬝ Âₙ⁻¹ c > 0`, `zₙ² = W^c_n` and `zₙ = sign(c ⬝ β̂_n) √(W^c_n)`
  (`GLM.sq_waldZ`, `GLM.waldZ_eq_sign_mul_sqrt`), and `c ⬝ Âₙ⁻¹ c > 0` with probability tending to
  one (`GLM.withProbTendingToOne_pos_dotProduct_inv`);
* under `c ⬝ β₀ = 0`, a correct conditional mean and the conditional variance `φ b''`,
  `√n (c ⬝ β̂_n) / √(φ c ⬝ Âₙ⁻¹ c) ⇒ N(0, 1)` (`GLM.tendstoInDistribution_waldZ`). The numerator
  is the delta method for the canonical fit with the linear map `β ↦ c ⬝ β`
  (`GLM.tendstoInDistribution_comp_canonicalFit`), whose limit variance is `φ c ⬝ A⁻¹ c`, and the
  denominator converges in probability to its square root.

## Main definitions

* `GLM.waldZ`.

## Main results

* `GLM.inv_of_fin_one`, `GLM.quadForm_replicateRow`, `GLM.constraintWald_replicateRow`.
* `GLM.sq_waldZ`, `GLM.waldZ_eq_sign_mul_sqrt`.
* `GLM.tendstoInMeasure_dotProduct_inv`, `GLM.withProbTendingToOne_pos_dotProduct_inv`,
  `GLM.withProbTendingToOne_waldZ_eq`.
* `GLM.tendstoInDistribution_waldZ`.

## References

* A. Wald (1943), *Tests of statistical hypotheses concerning several parameters when the number
  of observations is large*, Transactions of the American Mathematical Society 54.
* P. McCullagh and J. A. Nelder (1989), *Generalized Linear Models*, 2nd ed., Chapman and Hall.
* A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix ExpDispersion
open PopulationAdjustment.BayesStandardization
open scoped NNReal

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ L : Set ℝ} {b : ℝ → ℝ} {K : Set (κ → ℝ)}

/-- The inverse of a one by one matrix `(a)` is `(a⁻¹)`. -/
theorem inv_of_fin_one (a : ℝ) :
    (Matrix.of fun _ _ => a : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = Matrix.of fun _ _ => a⁻¹ := by
  rw [Matrix.inv_def, adjugate_fin_one, det_fin_one, Ring.inverse_eq_inv']
  ext i j
  fin_cases i
  fin_cases j
  simp

omit [DecidableEq κ] in
/-- **The quadratic form of a single row**: with `C` the row `c` and `c ⬝ M c ≠ 0`,
`(C v)ᵀ (C M Cᵀ)⁻¹ (C v) = (c ⬝ v)² / (c ⬝ M c)`. -/
theorem quadForm_replicateRow (M : Matrix κ κ ℝ) (c v : κ → ℝ) (_hc : c ⬝ᵥ M *ᵥ c ≠ 0) :
    quadForm (replicateRow (Fin 1) c * M * (replicateRow (Fin 1) c)ᵀ)⁻¹
        (WithLp.toLp 2 (replicateRow (Fin 1) c *ᵥ v)) = (c ⬝ᵥ v) ^ 2 / (c ⬝ᵥ M *ᵥ c) := by
  have hG : replicateRow (Fin 1) c * M * (replicateRow (Fin 1) c)ᵀ =
      Matrix.of fun _ _ => c ⬝ᵥ M *ᵥ c := by
    ext i j
    simp only [Matrix.mul_apply, replicateRow_apply, transpose_apply, Matrix.of_apply, mulVec,
      dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hv : replicateRow (Fin 1) c *ᵥ v = fun _ => c ⬝ᵥ v := by
    funext i
    simp [mulVec, dotProduct, replicateRow_apply]
  rw [hG, inv_of_fin_one, quadForm, WithLp.ofLp_toLp, hv]
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton]
  ring

/-- **The Wald statistic of a single constraint**: for the row `c`,
`W^c_n = n (c ⬝ β̂_n)² / (c ⬝ Âₙ(β̂_n)⁻¹ c)` when `c ⬝ Âₙ(β̂_n)⁻¹ c ≠ 0`. -/
theorem constraintWald_replicateRow {Ω : Type*} (b : ℝ → ℝ) (Θ : Set ℝ) (K : Set (κ → ℝ))
    (c : κ → ℝ) (O : ℕ → Ω → (κ → ℝ) × ℝ) (n : ℕ) (ω : Ω)
    (hv : c ⬝ᵥ (Matrix.of (empiricalInfo b O n ω (canonicalFit b Θ K O n ω)))⁻¹ *ᵥ c ≠ 0) :
    constraintWald b Θ K (replicateRow (Fin 1) c) O n ω = n * (c ⬝ᵥ canonicalFit b Θ K O n ω) ^ 2 /
      (c ⬝ᵥ (Matrix.of (empiricalInfo b O n ω (canonicalFit b Θ K O n ω)))⁻¹ *ᵥ c) := by
  rw [constraintWald_eq_mul, quadForm_replicateRow _ _ _ hv, mul_div_assoc]

/-- The **z statistic** `√n (c ⬝ β̂_n) / √(c ⬝ Âₙ(β̂_n)⁻¹ c)` of the hypothesis `c ⬝ β = 0`. -/
noncomputable def waldZ {Ω : Type*} (b : ℝ → ℝ) (Θ : Set ℝ) (K : Set (κ → ℝ)) (c : κ → ℝ)
    (O : ℕ → Ω → (κ → ℝ) × ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  √(n : ℝ) * (c ⬝ᵥ canonicalFit b Θ K O n ω) /
    √(c ⬝ᵥ (Matrix.of (empiricalInfo b O n ω (canonicalFit b Θ K O n ω)))⁻¹ *ᵥ c)

/-- **The square of the z statistic is the Wald statistic** of the row `c`, when
`c ⬝ Âₙ⁻¹ c > 0`. -/
theorem sq_waldZ {Ω : Type*} (b : ℝ → ℝ) (Θ : Set ℝ) (K : Set (κ → ℝ)) (c : κ → ℝ)
    (O : ℕ → Ω → (κ → ℝ) × ℝ) (n : ℕ) (ω : Ω)
    (hv : 0 < c ⬝ᵥ (Matrix.of (empiricalInfo b O n ω (canonicalFit b Θ K O n ω)))⁻¹ *ᵥ c) :
    waldZ b Θ K c O n ω ^ 2 = constraintWald b Θ K (replicateRow (Fin 1) c) O n ω := by
  rw [constraintWald_replicateRow _ _ _ _ _ _ _ hv.ne', waldZ, div_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt hv.le]

/-- **The z statistic is the signed square root of the Wald statistic**:
`zₙ = sign(c ⬝ β̂_n) √(W^c_n)` when `c ⬝ Âₙ⁻¹ c > 0`. -/
theorem waldZ_eq_sign_mul_sqrt {Ω : Type*} (b : ℝ → ℝ) (Θ : Set ℝ) (K : Set (κ → ℝ))
    (c : κ → ℝ) (O : ℕ → Ω → (κ → ℝ) × ℝ) (n : ℕ) (ω : Ω)
    (hv : 0 < c ⬝ᵥ (Matrix.of (empiricalInfo b O n ω (canonicalFit b Θ K O n ω)))⁻¹ *ᵥ c) :
    waldZ b Θ K c O n ω = (SignType.sign (c ⬝ᵥ canonicalFit b Θ K O n ω) : ℝ) *
      √(constraintWald b Θ K (replicateRow (Fin 1) c) O n ω) := by
  rw [constraintWald_replicateRow _ _ _ _ _ _ _ hv.ne', Real.sqrt_div' _ hv.le,
    Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq_eq_abs, waldZ]
  conv_lhs => rw [← sign_mul_abs (c ⬝ᵥ canonicalFit b Θ K O n ω)]
  ring

section Sample

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → (κ → ℝ) × ℝ}

/-- **The variance estimate converges in probability**: under `FitRegular`, a root `β₀` of the
population score interior to `K`, `c ⬝ Âₙ(β̂_n)⁻¹ c → c ⬝ A⁻¹ c` in probability. -/
theorem tendstoInMeasure_dotProduct_inv (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L) {β₀ : κ → ℝ} (hβ₀ : K ∈ 𝓝 β₀)
    (hscore : popScore (P.map (O 0)) b β₀ = 0) (c : κ → ℝ) :
    TendstoInMeasure P (fun n ω =>
      c ⬝ᵥ (Matrix.of (empiricalInfo b O n ω (canonicalFit b Θ K O n ω)))⁻¹ *ᵥ c) atTop
      (fun _ => c ⬝ᵥ (glmBread (P.map (O 0)) b β₀)⁻¹ *ᵥ c) := by
  have : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  have hβK : β₀ ∈ K := mem_of_mem_nhds hβ₀
  set A := glmBread (P.map (O 0)) b β₀ with hAdef
  have hcons := tendstoInMeasure_canonicalFit hO h hβK hscore
  have hinfo := tendstoInMeasure_empiricalInfo hO h hβ₀ hcons
  have h1 : ContinuousAt (fun M : Matrix κ κ ℝ => M⁻¹) A :=
    continuousAt_matrix_inv A (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (h.posDef_glmBread hβK).det_pos.ne')
  have h2 : Continuous fun M : Matrix κ κ ℝ => c ⬝ᵥ M *ᵥ c :=
    continuous_const.dotProduct (Continuous.matrix_mulVec continuous_id continuous_const)
  exact hinfo.comp_continuousAt (g := fun M : κ → κ → ℝ => c ⬝ᵥ (Matrix.of M)⁻¹ *ᵥ c)
    (ContinuousAt.comp (f := fun M : Matrix κ κ ℝ => M⁻¹) h2.continuousAt h1)

/-- **The variance estimate is positive with probability tending to one**, for `c ≠ 0`, under the
hypotheses of `tendstoInMeasure_dotProduct_inv`. -/
theorem withProbTendingToOne_pos_dotProduct_inv (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L) {β₀ : κ → ℝ} (hβ₀ : K ∈ 𝓝 β₀)
    (hscore : popScore (P.map (O 0)) b β₀ = 0) {c : κ → ℝ} (hc : c ≠ 0) :
    WithProbTendingToOne P (fun n => {ω |
      0 < c ⬝ᵥ (Matrix.of (empiricalInfo b O n ω (canonicalFit b Θ K O n ω)))⁻¹ *ᵥ c}) := by
  have : IsProbabilityMeasure (P.map (O 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hO.aemeasurable 0)).2 inferInstance
  have hv : 0 < c ⬝ᵥ (glmBread (P.map (O 0)) b β₀)⁻¹ *ᵥ c := by
    simpa using (h.posDef_glmBread (mem_of_mem_nhds hβ₀)).inv.dotProduct_mulVec_pos hc
  refine ((tendstoInMeasure_dotProduct_inv hO h hβ₀ hscore c).withProbTendingToOne_dist_lt
    hv).mono fun n ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
  have := (abs_lt.1 hω).1
  linarith

/-- **The z statistic is the signed square root of the Wald statistic with probability tending
to one**: under the hypotheses of `tendstoInMeasure_dotProduct_inv` and `c ≠ 0`, the event
`zₙ² = W^c_n` and `zₙ = sign(c ⬝ β̂_n) √(W^c_n)` has probability tending to one. -/
theorem withProbTendingToOne_waldZ_eq (hO : IsIIDSample O P)
    (h : FitRegular (P.map (O 0)) b Θ K L) {β₀ : κ → ℝ} (hβ₀ : K ∈ 𝓝 β₀)
    (hscore : popScore (P.map (O 0)) b β₀ = 0) {c : κ → ℝ} (hc : c ≠ 0) :
    WithProbTendingToOne P (fun n => {ω |
      waldZ b Θ K c O n ω ^ 2 = constraintWald b Θ K (replicateRow (Fin 1) c) O n ω ∧
      waldZ b Θ K c O n ω = (SignType.sign (c ⬝ᵥ canonicalFit b Θ K O n ω) : ℝ) *
        √(constraintWald b Θ K (replicateRow (Fin 1) c) O n ω)}) :=
  (withProbTendingToOne_pos_dotProduct_inv hO h hβ₀ hscore hc).mono fun n ω hω =>
    ⟨sq_waldZ b Θ K c O n ω hω, waldZ_eq_sign_mul_sqrt b Θ K c O n ω hω⟩

omit [IsProbabilityMeasure P] in
/-- The variance estimate is almost everywhere measurable. -/
theorem aemeasurable_dotProduct_inv (hO : IsIIDSample O P) (h : FitRegular (P.map (O 0)) b Θ K L)
    (hne : K.Nonempty) (c : κ → ℝ) (n : ℕ) :
    AEMeasurable (fun ω =>
      c ⬝ᵥ (Matrix.of (empiricalInfo b O n ω (canonicalFit b Θ K O n ω)))⁻¹ *ᵥ c) P := by
  have hβ := aemeasurable_canonicalFit h.cumulant h.isCompact hne (fun i => hO.aemeasurable i) n
  have hdot : Measurable fun p : ((κ → ℝ) × ℝ) × (κ → ℝ) => p.1.1 ⬝ᵥ p.2 :=
    ((continuous_fst.comp continuous_fst).dotProduct continuous_snd).measurable
  have hinfo : Measurable fun p : ((κ → ℝ) × ℝ) × (κ → ℝ) => infoArray b p.1 p.2 :=
    measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun k =>
      (((measurable_deriv _).comp hdot).mul
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))).mul
        ((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst))
  have hM : AEMeasurable (fun ω => empiricalInfo b O n ω (canonicalFit b Θ K O n ω)) P :=
    (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      hinfo.comp_aemeasurable ((hO.aemeasurable i).prodMk hβ)).const_smul ((n : ℝ)⁻¹)
  have hq : Continuous fun M : κ → κ → ℝ => c ⬝ᵥ Matrix.of M *ᵥ c :=
    continuous_const.dotProduct (Continuous.matrix_mulVec continuous_id continuous_const)
  exact hq.measurable.comp_aemeasurable ((measurable_inv_array (ρ := κ)).comp_aemeasurable hM)

variable {R : Measure (κ → ℝ)} [IsProbabilityMeasure R] {η : Kernel (κ → ℝ) ℝ}
  [IsMarkovKernel η]

/-- **The z statistic of a single constraint is asymptotically standard normal.** For an i.i.d.
sample with law `R ⊗ η` satisfying `FitRegular` on `K` with a square integrable response, `β₀`
interior to `K`, a correct conditional mean `∫ y dη x = b'(x ⬝ β₀)` and conditional variance
`∫ (y - b'(x ⬝ β₀))² dη x = φ b''(x ⬝ β₀)` with `φ > 0`, `c ≠ 0` and the hypothesis `c ⬝ β₀ = 0`,
`√n (c ⬝ β̂_n) / √(φ c ⬝ Âₙ(β̂_n)⁻¹ c) ⇒ N(0, 1)`. -/
theorem tendstoInDistribution_waldZ (hO : IsIIDSample O P)
    (hlaw : P.map (O 0) = R ⊗ₘ η) (h : FitRegular (R ⊗ₘ η) b Θ K L)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 (R ⊗ₘ η)) {β₀ : κ → ℝ} (hβ₀ : K ∈ 𝓝 β₀)
    (hmean : ∀ᵐ x ∂R, ∫ y, y ∂(η x) = deriv b (x ⬝ᵥ β₀)) {φ : ℝ} (hφ : 0 < φ)
    (hvar : ∀ᵐ x ∂R, ∫ y, (y - deriv b (x ⬝ᵥ β₀)) ^ 2 ∂(η x) = φ * deriv (deriv b) (x ⬝ᵥ β₀))
    {c : κ → ℝ} (hc : c ≠ 0) (hH0 : c ⬝ᵥ β₀ = 0)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * (c ⬝ᵥ canonicalFit b Θ K O n ω) /
      √(φ * (c ⬝ᵥ (Matrix.of (empiricalInfo b O n ω (canonicalFit b Θ K O n ω)))⁻¹ *ᵥ c)))
      atTop Z (fun _ => P) P' := by
  have hβK : β₀ ∈ K := mem_of_mem_nhds hβ₀
  have hA := h.posDef_glmBread hβK
  set v := c ⬝ᵥ (glmBread (R ⊗ₘ η) b β₀)⁻¹ *ᵥ c with hvdef
  have hv : 0 < v := by simpa using hA.inv.dotProduct_mulVec_pos hc
  set s := √(φ * v) with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hφ hv)
  have hsand := glmSandwich_eq_smul_inv (glmMeat_compProd_eq_smul h hY2 hβK hvar)
    hA.det_pos.ne'
  have hsv : c ⬝ᵥ glmSandwich (R ⊗ₘ η) b β₀ *ᵥ c = φ * v := by
    rw [hsand, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hscore := popScore_compProd_eq_zero h hβK hmean
  rw [← hlaw] at h hY2 hscore hsv hvdef
  have hX := tendstoInDistribution_comp_canonicalFit hO h hY2 hβ₀ hscore
    (designCLM c).continuous.measurable (designCLM c).hasFDerivAt (Z := id)
    (P' := gaussianReal 0 (φ * v).toNNReal) (by rw [hsv]; exact HasLaw.id)
  have hY : TendstoInMeasure P (fun n ω => √(φ *
      (c ⬝ᵥ (Matrix.of (empiricalInfo b O n ω (canonicalFit b Θ K O n ω)))⁻¹ *ᵥ c))) atTop
      (fun _ => s) := by
    rw [hsdef, hvdef]
    exact (tendstoInMeasure_dotProduct_inv hO h hβ₀ hscore c).comp_continuousAt
      (g := fun t => √(φ * t)) (continuous_const.mul continuous_id).sqrt.continuousAt
  have hYm : ∀ n, AEMeasurable (fun ω => √(φ *
      (c ⬝ᵥ (Matrix.of (empiricalInfo b O n ω (canonicalFit b Θ K O n ω)))⁻¹ *ᵥ c))) P :=
    fun n => ((aemeasurable_dotProduct_inv hO h ⟨β₀, hβK⟩ c n).const_mul φ).sqrt
  have key := hX.div_tendstoInMeasure_const hs.ne' hY hYm
  have hlawZ : HasLaw (fun x : ℝ => id x / s) (gaussianReal 0 1)
      (gaussianReal 0 (φ * v).toNNReal) := by
    refine ⟨(measurable_id.div_const s).aemeasurable, ?_⟩
    have e : (fun x : ℝ => id x / s) = fun x => s⁻¹ * x := by
      funext x; rw [id, div_eq_inv_mul]
    rw [e, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (mul_pos hφ hv).le,
      NNReal.coe_one, inv_pow, hsdef, Real.sq_sqrt (mul_pos hφ hv).le]
    exact inv_mul_cancel₀ (mul_pos hφ hv).ne'
  refine (TendstoInDistribution.congr (fun n => ae_of_all _ fun ω => ?_) EventuallyEq.rfl
    key).of_hasLaw hlawZ hZ
  simp only [designCLM_apply, hH0, sub_zero]

end Sample

end GLM

end CausalInference
