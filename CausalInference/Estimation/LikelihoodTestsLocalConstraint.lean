/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelWaldConstraint
public import CausalInference.Estimation.LikelihoodTestsLocal

/-!
# Constraint Wald limits under local alternatives

The observed information is evaluated at the canonical fit. The Gaussian score limit
projects onto the constraint coordinates, with a shift given by the local direction.

## Main definitions

* `GLM.constraintWaldAt`: the Wald statistic for an affine constraint on a finite sample.

## Main results

* `GLM.constraintWaldAt_zero`: the statistic for a homogeneous constraint.
* `GLM.tendstoInDistribution_constraintWaldAt_local`: the noncentral limit for a local shift.

## References

* A. Wald (1943), Tests of statistical hypotheses concerning several parameters when the
  number of observations is large, Transactions of the American Mathematical Society 54.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Real Filter Set
open scoped Topology NNReal

namespace CausalInference.GLM

open ParametricFamily

variable {κ ρ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]

/-- The Wald statistic for `C β = c` from a finite sample and its canonical fit. -/
noncomputable def constraintWaldAt (b : ℝ → ℝ) (Θ : Set ℝ) (K : Set (κ → ℝ))
    (C : Matrix ρ κ ℝ) (c : ρ → ℝ) (n : ℕ) (x : Fin n → (κ → ℝ) × ℝ) : ℝ :=
  let β := fitCoef b Θ K n x
  let M := Matrix.of ((n : ℝ)⁻¹ • ∑ i : Fin n, infoArray b (x i) β)
  quadForm (C * M⁻¹ * Cᵀ)⁻¹ (√(n : ℝ) • WithLp.toLp 2 (C *ᵥ β - c))

/-- The finite sample statistic at a zero right hand side equals the constraint
statistic computed from the first `n` observations. -/
theorem constraintWaldAt_zero {Ω : Type*} (b : ℝ → ℝ) (Θ : Set ℝ) (K : Set (κ → ℝ))
    (C : Matrix ρ κ ℝ) (O : ℕ → Ω → (κ → ℝ) × ℝ) (n : ℕ) (ω : Ω) :
    constraintWaldAt b Θ K C 0 n (fun i ↦ O i ω) = constraintWald b Θ K C O n ω := by
  simp [constraintWaldAt, constraintWald, canonicalFit, empiricalInfo, Finset.sum_range]

private theorem measurable_constraintWaldAt {b : ℝ → ℝ} {Θ : Set ℝ} {K : Set (κ → ℝ)}
    (hb : ExpDispersion.IsCumulantFunction Θ b) (hK : IsCompact K) (hne : K.Nonempty)
    (C : Matrix ρ κ ℝ) (c : ρ → ℝ) (n : ℕ) :
    Measurable (constraintWaldAt b Θ K C c n) := by
  have hβ := (fitCoef_spec hb hK hne n).1
  have hI i : Measurable fun x : Fin n → (κ → ℝ) × ℝ ↦
      infoArray b (x i) (fitCoef b Θ K n x) := by
    have hx : Measurable fun x : Fin n → (κ → ℝ) × ℝ ↦ (x i).1 :=
      measurable_fst.comp (measurable_pi_apply i)
    have hc : Continuous fun z : (κ → ℝ) × (κ → ℝ) ↦ z.1 ⬝ᵥ z.2 :=
      continuous_fst.dotProduct continuous_snd
    have hdot := hc.measurable.comp (hx.prodMk hβ)
    exact measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun k ↦
      (((measurable_deriv _).comp hdot).mul ((measurable_pi_apply j).comp hx)).mul
        ((measurable_pi_apply k).comp hx)
  have hM := (Finset.measurable_fun_sum Finset.univ fun i _ ↦ hI i).const_smul ((n : ℝ)⁻¹)
  have hc : Continuous fun β : κ → ℝ ↦ C *ᵥ β :=
    Continuous.matrix_mulVec continuous_const continuous_id
  have hvec : Measurable fun x : Fin n → (κ → ℝ) × ℝ ↦
      (WithLp.toLp 2 (C *ᵥ fitCoef b Θ K n x - c) : EuclideanSpace ℝ ρ) :=
    (PiLp.continuous_toLp 2 _).measurable.comp ((hc.measurable.comp hβ).sub_const c)
  have hv := hvec.const_smul (√(n : ℝ))
  have hq : Continuous fun p : (ρ → ρ → ℝ) × EuclideanSpace ℝ ρ ↦
      quadForm (Matrix.of p.1) p.2 :=
    ((PiLp.continuous_ofLp 2 _).comp continuous_snd).dotProduct
      (Continuous.matrix_mulVec continuous_fst ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  exact hq.measurable.comp (((measurable_constraintGramInv C).comp hM).prodMk hv)

private theorem constraintLocal_inv_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {s : ℝ} (hs : s ≠ 0) :
    (s • A)⁻¹ = s⁻¹ • A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs, one_smul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA.det_pos.ne')]

private theorem constraintLocal_gaussian {I : Matrix κ κ ℝ} (hI : I.PosDef)
    {C : Matrix ρ κ ℝ} (hC : Function.Injective Cᵀ.mulVec) [NeZero (Fintype.card ρ)]
    (h : κ → ℝ) :
    let G := C * I⁻¹ * Cᵀ
    let B := C * I⁻¹
    (multivariateGaussian (WithLp.toLp 2 (I *ᵥ h)) I).map (quadForm (Bᵀ * G⁻¹ * B)) =
      noncentralChiSquared (Fintype.card ρ)
        (quadForm G⁻¹ (WithLp.toLp 2 (C *ᵥ h))).toNNReal := by
  dsimp only
  let G := C * I⁻¹ * Cᵀ
  let B := C * I⁻¹
  let M := Bᵀ * G⁻¹ * B
  have hG := posDef_mul_inv_mul_transpose hI hC
  have hIu := isUnit_iff_ne_zero.2 hI.det_pos.ne'
  have hGu := isUnit_iff_ne_zero.2 hG.det_pos.ne'
  have htI : I⁻¹ᵀ = I⁻¹ := by
    rw [transpose_nonsing_inv, ← conjTranspose_eq_transpose_of_trivial, hI.isHermitian.eq]
  have htG : G⁻¹ᵀ = G⁻¹ := by
    rw [transpose_nonsing_inv, ← conjTranspose_eq_transpose_of_trivial, hG.isHermitian.eq]
  have hBI : B * I = C := by
    dsimp only [B]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hIu, Matrix.mul_one]
  have hBIB : B * I * Bᵀ = G := by
    rw [hBI, show Bᵀ = I⁻¹ * Cᵀ by simp [B, transpose_mul, htI], ← Matrix.mul_assoc]
  have ht : Mᵀ = M := by simp [M, transpose_mul, htG, Matrix.mul_assoc]
  have hM : M * I * M = M := by
    calc
      M * I * M = Bᵀ * (G⁻¹ * (B * I * Bᵀ) * G⁻¹) * B := by
        simp only [M, Matrix.mul_assoc]
      _ = M := by rw [hBIB, Matrix.nonsing_inv_mul _ hGu, Matrix.one_mul]
  have htr : (M * I).trace = (Fintype.card ρ : ℝ) := by
    calc
      (M * I).trace = (Bᵀ * (G⁻¹ * (B * I))).trace := by simp only [M, Matrix.mul_assoc]
      _ = (G⁻¹ * (B * I * Bᵀ)).trace := by rw [trace_mul_comm, Matrix.mul_assoc]
      _ = _ := by rw [hBIB, Matrix.nonsing_inv_mul _ hGu]; simp
  rw [multivariateGaussian_map_quadForm_projection_noncentral hI ht hM htr,
    ← quadForm_toLp_mulVec, WithLp.ofLp_toLp, mulVec_mulVec, hBI]

private theorem constraintLocal_slutsky {S : Type*} [MeasurableSpace S]
    {Q : ∀ n : ℕ, Measure (Fin n → S)} [∀ n, IsProbabilityMeasure (Q n)]
    {X W : ∀ n : ℕ, (Fin n → S) → ℝ} {L : Measure ℝ} [IsProbabilityMeasure L]
    (hX : TendstoInDistribution X atTop id Q L) (hW : ∀ n, Measurable (W n))
    (hD : ∀ ε > 0, Tendsto (fun n ↦ Q n {x | ε ≤ |W n x - X n x|}) atTop (𝓝 0)) :
    TendstoInDistribution W atTop id Q L := by
  let P := Measure.infinitePi Q
  have he n := measurePreserving_eval_infinitePi Q n
  let X' (n : ℕ) (x : ∀ j, Fin j → S) := X n (x n)
  let W' (n : ℕ) (x : ∀ j, Fin j → S) := W n (x n)
  have hmap (n : ℕ) (f : (Fin n → S) → ℝ) (hf : AEMeasurable f (Q n)) :
      P.map (fun x ↦ f (x n)) = (Q n).map f := by
    have hn := (he n).map_eq
    rw [← hn] at hf
    change P.map (f ∘ Function.eval n) = _
    rw [← hf.map_map_of_aemeasurable (he n).measurable.aemeasurable, hn]
  have hX' : TendstoInDistribution X' atTop id (fun _ ↦ P) L := by
    refine ⟨fun n ↦ ?_, aemeasurable_id, ?_⟩
    · have hn := hX.forall_aemeasurable n
      rw [← (he n).map_eq] at hn
      exact hn.comp_measurable (he n).measurable
    · exact hX.tendsto.congr fun n ↦
        Subtype.ext (hmap n (X n) (hX.forall_aemeasurable n)).symm
  have hsmall : TendstoInMeasure P (fun n x ↦ W' n x - X' n x) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine (hD ε hε).congr fun n ↦ ?_
    have hmeas : NullMeasurableSet {x | ε ≤ |W n x - X n x|} (Q n) :=
      nullMeasurableSet_le aemeasurable_const
        ((continuous_abs.measurable.comp_aemeasurable
          ((hW n).aemeasurable.sub (hX.forall_aemeasurable n))))
    change _ = P {x | ε ≤ ‖W' n x - X' n x - (0 : ℝ)‖}
    simp only [sub_zero, Real.norm_eq_abs]
    exact ((he n).measure_preimage hmeas).symm
  have hw := tendstoInDistribution_of_tendstoInMeasure_sub W' id hX' hsmall
    (fun n ↦ ((hW n).comp (he n).measurable).aemeasurable)
  refine ⟨fun n ↦ (hW n).aemeasurable, aemeasurable_id, ?_⟩
  exact hw.tendsto.congr fun n ↦ Subtype.ext (hmap n (W n) (hW n).aemeasurable)

private theorem local_popScore_eq_zero
    {p : ℕ} {S : Type*} [MeasurableSpace S] {F : ParametricFamily (Fin p → ℝ) S}
    {θ₀ : Fin p → ℝ} (hreg : F.IsRegularAtVec θ₀)
    {record : S → (Fin p → ℝ) × ℝ} (hrecord : Measurable record) {b : ℝ → ℝ} {φ : ℝ}
    (hψ : ∀ x, glmEstFun b (record x) (WithLp.toLp 2 θ₀) =
      φ • WithLp.toLp 2 (F.scoreVec θ₀ x)) :
    popScore ((F.law θ₀).map record) b θ₀ = 0 := by
  ext j
  simp only [popScore, Pi.zero_apply]
  have hg : Measurable (fun q : (Fin p → ℝ) × ℝ ↦
      q.1 j * (q.2 - deriv b (q.1 ⬝ᵥ θ₀))) :=
    ((measurable_pi_apply j).comp measurable_fst).mul
      (measurable_snd.sub ((measurable_deriv b).comp
        (continuous_fst.dotProduct continuous_const).measurable))
  rw [integral_map hrecord.aemeasurable hg.aestronglyMeasurable]
  have he x : (record x).1 j * ((record x).2 - deriv b ((record x).1 ⬝ᵥ θ₀)) =
      φ * F.scoreVec θ₀ x j := by
    simpa [glmEstFun, mul_comm] using
      congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v j) (hψ x)
  simp_rw [he]
  rw [integral_const_mul, integral_scoreVec_eq_zero hreg.mem_nhds
    hreg.interchange.1.self_of_nhds, mul_zero]

/-- Under `θ₀ + h / √n`, the constraint Wald statistic divided by the dispersion
converges to a noncentral chi-squared law. The degrees of freedom count the independent
rows of `C`, and the noncentrality is the inverse information Gram form at `C h`.
The score and information identities relate the parametric model to the canonical
criterion used for fitting the records. -/
theorem tendstoInDistribution_constraintWaldAt_local
    {p : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {O : ℕ → Ω → S} (hO : IsIIDSample O μ)
    {F : ParametricFamily (Fin p → ℝ) S} [SigmaFinite F.ν] {θ₀ : Fin p → ℝ}
    (hlaw : μ.map (O 0) = F.law θ₀) (hreg : F.IsRegularAtVec θ₀)
    {r : ℝ} (hs : F.IsScoreRegularVec θ₀ r) (hI : (F.fisherInfoMatrix θ₀).PosDef)
    (h : Fin p → ℝ) (hm : F.LineMeasurable θ₀ h)
    {record : S → (Fin p → ℝ) × ℝ} (hrecord : Measurable record)
    {b : ℝ → ℝ} {Θ L : Set ℝ} {K : Set (Fin p → ℝ)}
    (hfit : FitRegular ((F.law θ₀).map record) b Θ K L)
    (hY2 : MemLp (fun x ↦ (record x).2) 2 (F.law θ₀)) (hK : K ∈ 𝓝 θ₀)
    {φ : ℝ} (hφ : 0 < φ)
    (hψ : ∀ x, glmEstFun b (record x) (WithLp.toLp 2 θ₀) =
      φ • WithLp.toLp 2 (F.scoreVec θ₀ x))
    (hinfo : glmBread ((F.law θ₀).map record) b θ₀ = φ • F.fisherInfoMatrix θ₀)
    {C : Matrix ρ (Fin p) ℝ} (hC : Function.Injective Cᵀ.mulVec)
    [NeZero (Fintype.card ρ)] {c : ρ → ℝ} (hc : C *ᵥ θ₀ = c) :
    TendstoInDistribution
      (fun (n : ℕ) x ↦ constraintWaldAt b Θ K C c n (record ∘ x) / φ) atTop id
      (fun n ↦ (F.localAlternativeSampleLaw (mem_of_mem_nhds hreg.mem_nhds) h n : Measure _))
      (noncentralChiSquared (Fintype.card ρ)
        (quadForm (C * (F.fisherInfoMatrix θ₀)⁻¹ * Cᵀ)⁻¹
          (WithLp.toLp 2 (C *ᵥ h))).toNNReal) := by
  let V (i : ℕ) (ω : Ω) := record (O i ω)
  have hV : IsIIDSample V μ := hO.comp hrecord
  have hVl : μ.map (V 0) = (F.law θ₀).map record := by
    rw [← hlaw, hrecord.aemeasurable.map_map_of_aemeasurable (hO.aemeasurable 0)]
    rfl
  have hf : FitRegular (μ.map (V 0)) b Θ K L := hVl ▸ hfit
  have hy : MemLp Prod.snd 2 (μ.map (V 0)) := by
    rw [hVl]
    exact (memLp_map_measure_iff (by fun_prop) hrecord.aemeasurable).2 hY2
  have hz : popScore (μ.map (V 0)) b θ₀ = 0 :=
    hVl ▸ local_popScore_eq_zero hreg hrecord hψ
  let I := F.fisherInfoMatrix θ₀
  let A := glmBread (μ.map (V 0)) b θ₀
  let G := C * I⁻¹ * Cᵀ
  let B := C * I⁻¹
  let M := Bᵀ * G⁻¹ * B
  let Z (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
    √(n : ℝ) • ((n : ℝ)⁻¹ •
      ∑ i ∈ Finset.range n, glmEstFun b (V i ω) (WithLp.toLp 2 θ₀))
  let W (n : ℕ) (x : Fin n → S) := constraintWaldAt b Θ K C c n (record ∘ x) / φ
  let X (n : ℕ) (x : Fin n → S) := quadForm M (F.scoreSumLocal θ₀ n x)
  have hW n : Measurable (W n) := by
    have hw := measurable_constraintWaldAt hf.cumulant hf.isCompact
      ⟨θ₀, mem_of_mem_nhds hK⟩ C c n
    exact (hw.comp (measurable_pi_iff.2 fun i ↦ hrecord.comp
      (measurable_pi_apply i))).div_const _
  have hX n : Measurable (X n) := by
    have hu : ∀ i : Fin n, Measurable fun x : Fin n → S ↦
        (WithLp.toLp 2 (F.scoreVec θ₀ (x i)) : EuclideanSpace ℝ (Fin p)) :=
      fun i ↦ (PiLp.continuous_toLp 2 _).measurable.comp
        (hs.measurable_scoreVec.comp (measurable_pi_apply i))
    exact (continuous_quadForm M).measurable.comp
      ((Finset.measurable_fun_sum Finset.univ fun i _ ↦ hu i).const_smul (√(n : ℝ))⁻¹)
  have hA : A = φ • I := by dsimp only [A, I]; rwa [hVl]
  have hAi : A⁻¹ = φ⁻¹ • I⁻¹ := hA ▸ constraintLocal_inv_smul hI hφ.ne'
  have hgram : (C * A⁻¹ * Cᵀ)⁻¹ = φ • G⁻¹ := by
    rw [hAi, Matrix.mul_smul, Matrix.smul_mul,
      constraintLocal_inv_smul (posDef_mul_inv_mul_transpose hI hC) (inv_ne_zero hφ.ne'),
      inv_inv]
  have hZ n ω : Z n ω = φ • F.scoreSumLocal θ₀ n (fun i ↦ O i ω) := by
    simp only [Z, V, hψ, scoreSumLocal, ← Finset.smul_sum, smul_smul, Finset.sum_range]
    rw [← mul_assoc, sqrt_mul_inv_self, mul_comm]
  let J := matrixCLM (C * A⁻¹)
  have hJ n ω : J (Z n ω) = matrixCLM B (F.scoreSumLocal θ₀ n (fun i ↦ O i ω)) := by
    dsimp only [J, B]
    rw [hZ, map_smul, hAi, Matrix.mul_smul, matrixCLM_apply, matrixCLM_apply, smul_mulVec,
      WithLp.toLp_smul, smul_smul, mul_inv_cancel₀ hφ.ne', one_smul]
  have hcoeff := TendstoInMeasure.comp_continuousAt
    (tendstoInMeasure_sqrt_smul_canonicalFit_sub hV hf hy hK hz)
    (matrixCLM C).continuous.continuousAt
  have hCfit : TendstoInMeasure μ
      (fun (n : ℕ) ω ↦
        √(n : ℝ) • WithLp.toLp 2 (C *ᵥ canonicalFit b Θ K V n ω - c) - J (Z n ω))
      atTop (fun _ ↦ 0) := by
    simpa only [← matrixCLM_eq_toEuclideanCLM, map_sub, map_smul, map_zero,
      ← ContinuousLinearMap.comp_apply, ← matrixCLM_mul, matrixCLM_apply,
      WithLp.ofLp_toLp, ← mulVec_mulVec, ← mulVec_sub, WithLp.toLp_sub, hc, Z, J, A] using hcoeff
  have hn := hV.tendstoInDistribution_multivariateGaussian
    (measurable_glmEstFun b (WithLp.toLp 2 θ₀)) (memLp_glmEstFun hV hf hy (mem_of_mem_nhds hK))
    HasLaw.id
  simp only [integral_glmEstFun_eq_zero hV hf (mem_of_mem_nhds hK) hz, sub_zero] at hn
  have hbounded : BoundedInProbability μ (fun n ω ↦ ‖J (Z n ω)‖) :=
    (hn.continuous_comp J.continuous).boundedInProbability
  have hnull := (tendstoInMeasure_quadForm_sub_quadForm
    (tendstoInMeasure_constraintGramInv hV hf hK hz hC) hCfit hbounded).const_mul φ⁻¹
  have hnull' : TendstoInMeasure μ (fun n ω ↦ W n (fun i ↦ O i ω) - X n (fun i ↦ O i ω))
      atTop 0 := by
    refine hnull.congr' (Eventually.of_forall fun n ↦ ae_of_all _ fun ω ↦ ?_)
      (ae_of_all _ fun _ ↦ mul_zero _)
    let Kinv :=
      (C * (Matrix.of (empiricalInfo b V n ω (canonicalFit b Θ K V n ω)))⁻¹ * Cᵀ)⁻¹
    let v := (√(n : ℝ) • WithLp.toLp 2 (C *ᵥ canonicalFit b Θ K V n ω - c) :
      EuclideanSpace ℝ ρ)
    change φ⁻¹ * (quadForm Kinv v - quadForm (C * A⁻¹ * Cᵀ)⁻¹ (J (Z n ω))) =
      W n (fun i ↦ O i ω) - X n (fun i ↦ O i ω)
    have he : W n (fun i ↦ O i ω) = quadForm Kinv v / φ := by
      simp [W, V, Kinv, v, constraintWaldAt, canonicalFit, empiricalInfo, Finset.sum_range,
        Function.comp_def]
    rw [he, hJ, hgram, quadForm_smul_matrix, matrixCLM_apply, quadForm_toLp_mulVec]
    simp only [X, M]
    field_simp [hφ.ne']
  let Q (n : ℕ) : Measure (Fin n → S) :=
    F.localAlternativeSampleLaw (mem_of_mem_nhds hreg.mem_nhds) h n
  have : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦
    (F.localAlternativeSampleLaw (mem_of_mem_nhds hreg.mem_nhds) h n).prop
  have hQ := localAlternativeSampleLaw_eventually_eq hreg.mem_nhds h
  have hD (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ Q n {x | ε ≤ |W n x - X n x|}) atTop (𝓝 0) := by
    refine (tendsto_measure_abs_ge_zero_local hO hlaw hreg hs h hm
      (fun n ↦ (hW n).sub (hX n)) hnull' hε).congr' ?_
    filter_upwards [hQ] with n hn
    exact congrArg (fun P : Measure (Fin n → S) ↦ P _) hn.symm
  have hx := (scoreSumLocal_tendstoInDistribution hO hlaw hreg hs hI hm).continuous_comp
    (continuous_quadForm M)
  change TendstoInDistribution X atTop (quadForm M) Q _ at hx
  have hx' : TendstoInDistribution X atTop id Q
      (noncentralChiSquared (Fintype.card ρ)
        (quadForm G⁻¹ (WithLp.toLp 2 (C *ᵥ h))).toNNReal) := by
    refine ⟨hx.forall_aemeasurable, aemeasurable_id, ?_⟩
    convert hx.tendsto using 2
    apply congrArg nhds
    apply Subtype.ext
    change (noncentralChiSquared (Fintype.card ρ)
      (quadForm G⁻¹ (WithLp.toLp 2 (C *ᵥ h))).toNNReal).map id = _
    rw [Measure.map_id]
    exact (constraintLocal_gaussian hI hC h).symm
  exact constraintLocal_slutsky hx' hW hD

end CausalInference.GLM
