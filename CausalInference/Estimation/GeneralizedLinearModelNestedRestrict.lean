/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelFitDeviance

/-!
# The restricted model of a nested pair of canonical generalized linear models

A nested pair of canonical generalized linear models restricts the coefficient of the full model
to the column space of a matrix `T : Matrix κ ι ℝ` of full column rank: `β = T γ`. The
restricted model is again a canonical model, with the covariate `Tᵀ x` in place of `x`, since
`x ⬝ (T γ) = (Tᵀ x) ⬝ γ`. This file derives every ingredient of the restricted model from the full
model and the rank of `T`:

* the regularity `GLM.FitRegular` of the restricted records, for a compact set `K'` of restricted
  coefficients that `T` maps into `K` (`GLM.FitRegular.restrict`), and the preimage
  `K' = T⁻¹(K)` as one such set (`GLM.isCompact_preimage_mulVec`);
* the score `E[Tᵀ X (Y - b'(X ⬝ T γ))] = Tᵀ E[X (Y - b'(X ⬝ T γ))]`
  (`GLM.popScore_map_restrictRecord`), so a root of the full score at `T γ₀` gives a root of the
  restricted score at `γ₀`;
* the bread `Tᵀ A T` (`GLM.glmBread_map_restrictRecord`) and the estimating function
  `Tᵀ ψ` (`GLM.glmEstFun_restrictRecord`);
* the criterion of the restricted records at `γ`, which is the criterion of the full records at
  `T γ` when every covariate is admissible (`GLM.fitSum_restrictRecord`);
* the difference of the two quadratic forms of the scores, which is the nested form
  (`GLM.quadForm_inv_sub_quadForm_inv_transpose`).

## Main definitions

* `GLM.restrictRecord`.

## Main results

* `GLM.FitRegular.restrict`, `GLM.popScore_map_restrictRecord`,
  `GLM.glmBread_map_restrictRecord`, `GLM.fitSum_restrictRecord`,
  `GLM.quadForm_inv_sub_quadForm_inv_transpose`.

## References

* P. McCullagh and J. A. Nelder (1989), *Generalized Linear Models*, 2nd ed., Chapman and Hall.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix ExpDispersion

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {Θ L : Set ℝ} {b : ℝ → ℝ} {K : Set (κ → ℝ)}

/-- The **restricted record** `(Tᵀ x, y)` of a record `(x, y)`. -/
def restrictRecord (T : Matrix κ ι ℝ) (q : (κ → ℝ) × ℝ) : (ι → ℝ) × ℝ :=
  (q.1 ᵥ* T, q.2)

omit [Fintype ι] in
theorem continuous_restrictRecord (T : Matrix κ ι ℝ) : Continuous (restrictRecord T) :=
  (continuous_fst.matrix_vecMul continuous_const).prodMk continuous_snd

omit [Fintype ι] in
theorem measurable_restrictRecord [Finite ι] (T : Matrix κ ι ℝ) :
    Measurable (restrictRecord T) :=
  (continuous_restrictRecord T).measurable

/-- The linear predictor of a restricted record at `γ` is the linear predictor of the record at
`T γ`. -/
theorem restrictRecord_dotProduct (T : Matrix κ ι ℝ) (q : (κ → ℝ) × ℝ) (γ : ι → ℝ) :
    (restrictRecord T q).1 ⬝ᵥ γ = q.1 ⬝ᵥ T *ᵥ γ :=
  (dotProduct_mulVec q.1 T γ).symm

/-- A covariate admissible for `K` gives a restricted covariate admissible for every `K'` that
`T` maps into `K`. -/
theorem restrictRecord_mem_admissibleCovariates {T : Matrix κ ι ℝ} {K' : Set (ι → ℝ)}
    (hmaps : MapsTo T.mulVec K' K) {q : (κ → ℝ) × ℝ} (hq : q.1 ∈ admissibleCovariates K Θ) :
    (restrictRecord T q).1 ∈ admissibleCovariates K' Θ := fun γ hγ => by
  rw [restrictRecord_dotProduct]
  exact hq _ (hmaps hγ)

/-- **The criterion of the restricted records** at `γ` is the criterion of the records at `T γ`,
when every covariate is admissible for `K` and `T` maps `K'` into `K`. -/
theorem fitSum_restrictRecord {T : Matrix κ ι ℝ} {K' : Set (ι → ℝ)}
    (hmaps : MapsTo T.mulVec K' K) {n : ℕ} {x : Fin n → (κ → ℝ) × ℝ}
    (hx : ∀ i, (x i).1 ∈ admissibleCovariates K Θ) (γ : ι → ℝ) :
    fitSum b Θ K' (fun i => restrictRecord T (x i)) γ = fitSum b Θ K x (T *ᵥ γ) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fitTerm_of_mem (restrictRecord_mem_admissibleCovariates hmaps (hx i)),
    fitTerm_of_mem (hx i), restrictRecord_dotProduct]
  rfl

/-! ### Regularity of the restricted records -/

/-- **Regularity of the restricted records.** If the records satisfy `FitRegular` on `K`, `T` has
full column rank and maps the compact set `K'` into `K`, the restricted records satisfy
`FitRegular` on `K'` with the same set `L` of linear predictors. -/
theorem FitRegular.restrict {ν : Measure ((κ → ℝ) × ℝ)} (h : FitRegular ν b Θ K L)
    {T : Matrix κ ι ℝ} (hT : Function.Injective T.mulVec) {K' : Set (ι → ℝ)}
    (hK' : IsCompact K') (hmaps : MapsTo T.mulVec K' K) :
    FitRegular (ν.map (restrictRecord T)) b Θ K' L where
  cumulant := h.cumulant
  isCompact := hK'
  isCompact_pred := h.isCompact_pred
  pred_subset := h.pred_subset
  pred_mem := by
    have hs : MeasurableSet {q' : (ι → ℝ) × ℝ | ∀ γ ∈ K', q'.1 ⬝ᵥ γ ∈ L} := by
      have e : {q' : (ι → ℝ) × ℝ | ∀ γ ∈ K', q'.1 ⬝ᵥ γ ∈ L} =
          ⋂ γ ∈ K', (fun q' : (ι → ℝ) × ℝ => q'.1 ⬝ᵥ γ) ⁻¹' L := by
        ext; simp
      rw [e]
      exact (isClosed_biInter fun γ _ => h.isCompact_pred.isClosed.preimage
        (continuous_fst.dotProduct continuous_const)).measurableSet
    rw [ae_map_iff (measurable_restrictRecord T).aemeasurable hs]
    filter_upwards [h.pred_mem] with q hq γ hγ
    rw [restrictRecord_dotProduct]
    exact hq _ (hmaps hγ)
  bound := by
    obtain ⟨B, hB⟩ := h.bound
    refine ⟨∑ j, ∑ i, max B 0 * |T j i|, ?_⟩
    have hs : MeasurableSet {q' : (ι → ℝ) × ℝ | ∀ i, |q'.1 i| ≤ ∑ j, ∑ i, max B 0 * |T j i|} := by
      rw [ofPred_forall]
      exact (isClosed_iInter fun i => isClosed_le
        ((continuous_apply i).comp continuous_fst).abs continuous_const).measurableSet
    rw [ae_map_iff (measurable_restrictRecord T).aemeasurable hs]
    filter_upwards [hB] with q hq i
    calc |(q.1 ᵥ* T) i| = |∑ j, q.1 j * T j i| := rfl
      _ ≤ ∑ j, |q.1 j * T j i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, max B 0 * |T j i| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ((hq j).trans (le_max_left _ _)) (abs_nonneg _)
      _ ≤ ∑ j, ∑ i', max B 0 * |T j i'| := Finset.sum_le_sum fun j _ =>
          Finset.single_le_sum (f := fun i' => max B 0 * |T j i'|)
            (fun i' _ => by positivity) (Finset.mem_univ i)
  integrable_resp :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable
      (measurable_restrictRecord T).aemeasurable).2 h.integrable_resp
  fullRank v hv := by
    have hs : MeasurableSet {q' : (ι → ℝ) × ℝ | q'.1 ⬝ᵥ v = 0} :=
      (isClosed_eq (continuous_fst.dotProduct continuous_const)
        continuous_const).measurableSet
    rw [ae_map_iff (measurable_restrictRecord T).aemeasurable hs] at hv
    have h0 : T *ᵥ v = 0 := h.fullRank _ (hv.mono fun q hq => by
      rw [← restrictRecord_dotProduct]; exact hq)
    exact hT (by rw [h0, mulVec_zero])

omit [Fintype ι] in
/-- The square integrable response of the records is the response of the restricted records. -/
theorem memLp_map_restrictRecord [Finite ι] {ν : Measure ((κ → ℝ) × ℝ)} (T : Matrix κ ι ℝ)
    (hY2 : MemLp (fun q : (κ → ℝ) × ℝ => q.2) 2 ν) :
    MemLp (fun q : (ι → ℝ) × ℝ => q.2) 2 (ν.map (restrictRecord T)) :=
  (memLp_map_measure_iff measurable_snd.aestronglyMeasurable
    (measurable_restrictRecord T).aemeasurable).2 hY2

omit [Fintype κ] in
/-- The preimage of a compact set under a linear map of full column rank is compact. -/
theorem isCompact_preimage_mulVec {T : Matrix κ ι ℝ} (hT : Function.Injective T.mulVec)
    (hK : IsCompact K) : IsCompact (T.mulVec ⁻¹' K) := by
  have hemb : Topology.IsClosedEmbedding T.mulVec :=
    LinearMap.isClosedEmbedding_of_injective (f := Matrix.mulVecLin T)
      (LinearMap.ker_eq_bot.2 hT)
  exact hemb.isCompact_preimage hK

/-! ### Measurability of the criterion at a random coefficient -/

omit [Fintype ι] in
/-- **The criterion at a random coefficient of `K` is almost everywhere measurable.** The record
contribution agrees, for coefficients in `K`, with a function of the record and the coefficient
that is continuous on the measurable set of admissible records and coefficients in `K` and zero
elsewhere. -/
theorem aemeasurable_fitSum_comp (hb : IsCumulantFunction Θ b) (hK : IsCompact K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {O : ℕ → Ω → (κ → ℝ) × ℝ}
    (hO : ∀ i, AEMeasurable (O i) P) (n : ℕ) {β : Ω → κ → ℝ} (hβ : AEMeasurable β P)
    (hβK : ∀ ω, β ω ∈ K) :
    AEMeasurable (fun ω => fitSum b Θ K (fun i : Fin n => O i ω) (β ω)) P := by
  classical
  set S : Set (((κ → ℝ) × ℝ) × (κ → ℝ)) :=
    (fun p => p.1.1) ⁻¹' admissibleCovariates K Θ ∩ Prod.snd ⁻¹' K with hSdef
  set f : ((κ → ℝ) × ℝ) × (κ → ℝ) → ℝ :=
    fun p => p.1.2 * (p.1.1 ⬝ᵥ p.2) - b (p.1.1 ⬝ᵥ p.2) with hfdef
  have hdot : Continuous fun p : ((κ → ℝ) × ℝ) × (κ → ℝ) => p.1.1 ⬝ᵥ p.2 :=
    (continuous_fst.comp continuous_fst).dotProduct continuous_snd
  have hS : MeasurableSet S :=
    ((isOpen_admissibleCovariates hK hb.isOpen).preimage
      (continuous_fst.comp continuous_fst)).measurableSet.inter
      (hK.isClosed.preimage continuous_snd).measurableSet
  have hf : ContinuousOn f S :=
    ((continuous_snd.comp continuous_fst).mul hdot).continuousOn.sub
      (hb.continuousOn.comp hdot.continuousOn fun p hp => hp.1 p.2 hp.2)
  have hG : Measurable (S.piecewise f 0) := hf.measurable_piecewise continuousOn_const hS
  have e : (fun ω => fitSum b Θ K (fun i : Fin n => O i ω) (β ω)) =
      fun ω => ∑ i : Fin n, S.piecewise f 0 (O i ω, β ω) := by
    funext ω
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hq : (O i ω).1 ∈ admissibleCovariates K Θ
    · have hm : (O i ω, β ω) ∈ S := ⟨hq, hβK ω⟩
      rw [fitTerm_of_mem hq, Set.piecewise_eq_of_mem _ _ _ hm]
    · have hm : (O i ω, β ω) ∉ S := fun h => hq h.1
      rw [fitTerm_of_notMem hq, Set.piecewise_eq_of_notMem _ _ _ hm]
      rfl
  rw [e]
  exact Finset.aemeasurable_fun_sum _ fun i _ => hG.comp_aemeasurable ((hO i).prodMk hβ)

/-! ### Score, bread and estimating function of the restricted records -/

/-- **The score of the restricted records** is `Tᵀ` times the score of the records at `T γ`. -/
theorem popScore_map_restrictRecord {ν : Measure ((κ → ℝ) × ℝ)} [IsFiniteMeasure ν]
    (h : FitRegular ν b Θ K L) (T : Matrix κ ι ℝ) {γ : ι → ℝ} (hγ : T *ᵥ γ ∈ K) :
    popScore (ν.map (restrictRecord T)) b γ = popScore ν b (T *ᵥ γ) ᵥ* T := by
  funext i
  have hm : Measurable fun q' : (ι → ℝ) × ℝ => q'.1 i * (q'.2 - deriv b (q'.1 ⬝ᵥ γ)) :=
    ((measurable_pi_apply i).comp measurable_fst).mul (measurable_snd.sub
      ((measurable_deriv b).comp (continuous_fst.dotProduct continuous_const).measurable))
  change ∫ q', q'.1 i * (q'.2 - deriv b (q'.1 ⬝ᵥ γ)) ∂(ν.map (restrictRecord T)) =
    ∑ j, (∫ q, q.1 j * (q.2 - deriv b (q.1 ⬝ᵥ T *ᵥ γ)) ∂ν) * T j i
  rw [integral_map (measurable_restrictRecord T).aemeasurable hm.aestronglyMeasurable]
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ fun j _ => (h.integrable_scoreIntegrand hγ j).mul_const _]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [restrictRecord_dotProduct]
  simp only [restrictRecord, vecMul, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A root of the score of the records at `T γ₀` is a root of the score of the restricted
records at `γ₀`. -/
theorem popScore_map_restrictRecord_eq_zero {ν : Measure ((κ → ℝ) × ℝ)} [IsFiniteMeasure ν]
    (h : FitRegular ν b Θ K L) (T : Matrix κ ι ℝ) {γ₀ : ι → ℝ} (hγ₀ : T *ᵥ γ₀ ∈ K)
    (hscore : popScore ν b (T *ᵥ γ₀) = 0) :
    popScore (ν.map (restrictRecord T)) b γ₀ = 0 := by
  rw [popScore_map_restrictRecord h T hγ₀, hscore, zero_vecMul]

omit [Fintype κ] in
/-- The integral of a double finite sum of integrable functions is the double sum of the
integrals. -/
theorem integral_sum_sum_of_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype κ] {F : κ → κ → α → ℝ} (hF : ∀ j l, Integrable (F j l) μ) :
    ∫ q, ∑ j, ∑ l, F j l q ∂μ = ∑ j, ∑ l, ∫ q, F j l q ∂μ := by
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hF j l]
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun l _ => hF j l

/-- **The bread of the restricted records** is `Tᵀ A T`, `A` the bread of the records at `T γ`. -/
theorem glmBread_map_restrictRecord {ν : Measure ((κ → ℝ) × ℝ)} [IsFiniteMeasure ν]
    (h : FitRegular ν b Θ K L) (T : Matrix κ ι ℝ) {γ : ι → ℝ} (hγ : T *ᵥ γ ∈ K) :
    glmBread (ν.map (restrictRecord T)) b γ = Tᵀ * glmBread ν b (T *ᵥ γ) * T := by
  ext i k
  have hm : Measurable fun q' : (ι → ℝ) × ℝ => deriv (deriv b) (q'.1 ⬝ᵥ γ) * q'.1 i * q'.1 k :=
    (((measurable_deriv _).comp (continuous_fst.dotProduct continuous_const).measurable).mul
      ((measurable_pi_apply i).comp measurable_fst)).mul
      ((measurable_pi_apply k).comp measurable_fst)
  simp only [glmBread, Matrix.mul_apply, of_apply, transpose_apply]
  rw [integral_map (measurable_restrictRecord T).aemeasurable hm.aestronglyMeasurable]
  calc ∫ q, deriv (deriv b) ((restrictRecord T q).1 ⬝ᵥ γ) * (restrictRecord T q).1 i *
        (restrictRecord T q).1 k ∂ν
      = ∫ q, ∑ l, ∑ j, T j i * (deriv (deriv b) (q.1 ⬝ᵥ T *ᵥ γ) * q.1 j * q.1 l) * T l k ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        simp only [restrictRecord_dotProduct]
        simp only [restrictRecord, vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ l, ∑ j, ∫ q, T j i * (deriv (deriv b) (q.1 ⬝ᵥ T *ᵥ γ) * q.1 j * q.1 l) * T l k ∂ν :=
        integral_sum_sum_of_integrable fun l j =>
          ((h.integrable_breadEntry hγ j l).const_mul _).mul_const _
    _ = _ := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_mul_const, integral_const_mul]

/-- **The estimating function of a restricted record** is `Tᵀ` times the estimating function of
the record at `T γ`. -/
theorem glmEstFun_restrictRecord [DecidableEq κ] (b : ℝ → ℝ) (T : Matrix κ ι ℝ)
    (q : (κ → ℝ) × ℝ) (γ : ι → ℝ) :
    glmEstFun b (restrictRecord T q) (WithLp.toLp 2 γ) =
      Matrix.toEuclideanLin Tᵀ (glmEstFun b q (WithLp.toLp 2 (T *ᵥ γ))) := by
  ext i
  rw [glmEstFun, glmEstFun, WithLp.ofLp_toLp, WithLp.ofLp_toLp, restrictRecord_dotProduct]
  simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Pi.smul_apply, smul_eq_mul, mulVec,
    dotProduct, transpose_apply]
  simp only [restrictRecord, vecMul, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### The nested form -/

/-- **The difference of the quadratic forms of the two scores is the nested form**:
`zᵀ A⁻¹ z - (Tᵀ z)ᵀ (Tᵀ A T)⁻¹ (Tᵀ z) = zᵀ (A⁻¹ - T (Tᵀ A T)⁻¹ Tᵀ) z`. -/
theorem quadForm_inv_sub_quadForm_inv_transpose [DecidableEq κ] [DecidableEq ι]
    (A : Matrix κ κ ℝ) (T : Matrix κ ι ℝ) (z : EuclideanSpace ℝ κ) :
    quadForm A⁻¹ z - quadForm (Tᵀ * A * T)⁻¹ (Matrix.toEuclideanLin Tᵀ z) =
      quadForm (nestedForm A T) z := by
  simp only [quadForm, nestedForm, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec (WithLp.ofLp z) T, ← mulVec_transpose T]

end GLM

end CausalInference
