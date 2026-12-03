/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaAnalysis.ThresholdBayes
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The normal posterior for a general design

Let the parameters `d` have the normal prior `N(m₀, Σ₀)`, `Σ₀` positive definite, and let the
data be `y = X d + ε` with `ε ~ N(0, V)` independent of `d`, `V` positive definite, for an
arbitrary design matrix `X` (any rank). With the precision
`A = Xᵀ V⁻¹ X + Σ₀⁻¹` and the influence matrix `H = A⁻¹ Xᵀ V⁻¹` (`penalizedMatrix X V Σ₀⁻¹`):

* the residual `e = d - β̃(y)`, `β̃ = penalizedEstimate X V Σ₀⁻¹ m₀`, is a Gaussian vector with
  mean `0` and covariance `A⁻¹`, independent of the data `y`
  (`indepFun_posteriorResidual`, `map_posteriorResidual`);
* hence the joint law of `(y, d)` is the law of `y` composed with the kernel
  `y ↦ N(β̃(y), A⁻¹)` (`map_data_param_eq_compProd`), and the conditional distribution of `d`
  given `y` (`condDistrib`) is `N(β̃(y), A⁻¹)` for almost every `y`
  (`condDistrib_param_data`).

So the posterior has precision `Σ₀⁻¹ + Xᵀ V⁻¹ X` and its mean is affine in the data,
`β̃(y) = H y + A⁻¹ Σ₀⁻¹ m₀`, with influence matrix `H = Σ_post Xᵀ V⁻¹`, whatever the rank of `X`.
The threshold results of `ThresholdBayes.lean` stated for `penalizedEstimate` therefore apply to
the actual posterior mean (`integral_posteriorKernel`, `isBest_posteriorMean_iff`).

The proof is the Gaussian conditioning argument: `e` and `y` are jointly Gaussian (an affine image
of the independent pair `(d, ε)`) and uncorrelated, because `H (X Σ₀ Xᵀ + V) = Σ₀ Xᵀ`.

## Main definitions

* `designPrecision X V Σ₀ = Xᵀ V⁻¹ X + Σ₀⁻¹`, the posterior precision.
* `IsNormalLinearModel P X V Σ₀ m₀ d ε`: `d` Gaussian with mean `m₀` and covariance `Σ₀`, `ε`
  Gaussian with mean `0` and covariance `V`, independent, `Σ₀` and `V` positive definite.
* `posteriorResidual X V Σ₀ m₀ d ε`: the residual `d - β̃(X d + ε)`.
* `posteriorKernel X V Σ₀ m₀`: the kernel `y ↦ N(β̃(y), A⁻¹)` on `p → ℝ`.

## Main results

* `one_sub_penalizedMatrix_mul_mul`, `penalizedMatrix_cross`, `penalizedMatrix_covariance`: the
  matrix identities `(1 - H X) Σ₀ = A⁻¹`, `(1 - H X) Σ₀ Xᵀ = H V` and
  `(1 - H X) Σ₀ (1 - H X)ᵀ + H V Hᵀ = A⁻¹`.
* `covariance_mulVec_add_mulVec`: covariances of linear combinations of uncorrelated vectors.
* `isNormalLinearModel_of_hasLaw`: the model from multivariate normal laws `N(m₀, Σ₀)` and
  `N(0, V)`.
* `IsNormalLinearModel.indepFun_posteriorResidual`, `IsNormalLinearModel.map_posteriorResidual`:
  the residual is independent of the data and has law `N(0, A⁻¹)`.
* `IsNormalLinearModel.map_data_param_eq_compProd`, `IsNormalLinearModel.condDistrib_param_data`:
  the joint law of `(y, d)` and the conditional distribution of `d` given `y`.
* `posteriorKernel_eq_multivariateGaussian`, `integral_posteriorKernel`,
  `integral_posteriorKernel_eq_affine`: the posterior is `N(β̃(y), A⁻¹)` with mean
  `β̃(y) = H y + A⁻¹ Σ₀⁻¹ m₀`.
* `integral_posteriorKernel_add_smul_single`, `isBest_posteriorMean_iff`: the threshold analysis
  of `ThresholdBayes.lean` for the posterior mean of a general design.

## References

* D. M. Phillippo, S. Dias, A. E. Ades, V. Didelez and N. J. Welton, *Sensitivity of treatment
  recommendations to bias in network meta-analysis*, Journal of the Royal Statistical Society
  Series A 181 (2018).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

/-! ### Matrix identities -/

section MatrixIdentities

variable (X : Matrix n p ℝ) (V : Matrix n n ℝ) (S0 : Matrix p p ℝ)

/-- The posterior precision `Xᵀ V⁻¹ X + Σ₀⁻¹`. -/
noncomputable def designPrecision : Matrix p p ℝ := Xᵀ * V⁻¹ * X + S0⁻¹

variable {X V S0}

/-- `1 - H X = A⁻¹ Σ₀⁻¹`. -/
theorem one_sub_penalizedMatrix_mul (hA : IsUnit (designPrecision X V S0).det) :
    1 - penalizedMatrix X V S0⁻¹ * X = (designPrecision X V S0)⁻¹ * S0⁻¹ := by
  have h1 : (designPrecision X V S0)⁻¹ * designPrecision X V S0 = 1 :=
    nonsing_inv_mul _ hA
  rw [designPrecision] at h1 ⊢
  rw [penalizedMatrix, ← h1]
  simp only [Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- `(1 - H X) Σ₀ = A⁻¹`. -/
theorem one_sub_penalizedMatrix_mul_mul (hS : IsUnit S0.det)
    (hA : IsUnit (designPrecision X V S0).det) :
    (1 - penalizedMatrix X V S0⁻¹ * X) * S0 = (designPrecision X V S0)⁻¹ := by
  rw [one_sub_penalizedMatrix_mul hA, Matrix.mul_assoc, nonsing_inv_mul _ hS, Matrix.mul_one]

/-- **The cross covariance vanishes**: `(1 - H X) Σ₀ Xᵀ - H V = 0`. -/
theorem penalizedMatrix_cross (hV : IsUnit V.det) (hS : IsUnit S0.det)
    (hA : IsUnit (designPrecision X V S0).det) :
    (1 - penalizedMatrix X V S0⁻¹ * X) * S0 * Xᵀ - penalizedMatrix X V S0⁻¹ * V = 0 := by
  rw [one_sub_penalizedMatrix_mul_mul hS hA, penalizedMatrix, Matrix.mul_assoc _ V⁻¹ V,
    nonsing_inv_mul _ hV, Matrix.mul_one]
  rw [designPrecision]
  exact sub_self _

/-- **The posterior covariance**: `(1 - H X) Σ₀ (1 - H X)ᵀ + H V Hᵀ = A⁻¹`. -/
theorem penalizedMatrix_covariance (hV : IsUnit V.det) (hS : IsUnit S0.det)
    (hA : IsUnit (designPrecision X V S0).det) :
    (1 - penalizedMatrix X V S0⁻¹ * X) * S0 * (1 - penalizedMatrix X V S0⁻¹ * X)ᵀ +
        penalizedMatrix X V S0⁻¹ * V * (penalizedMatrix X V S0⁻¹)ᵀ =
      (designPrecision X V S0)⁻¹ := by
  have hc := penalizedMatrix_cross hV hS hA
  have h1 := one_sub_penalizedMatrix_mul_mul hS hA
  set H := penalizedMatrix X V S0⁻¹
  have e : (designPrecision X V S0)⁻¹ * Xᵀ = H * V := by rw [← h1]; exact sub_eq_zero.1 hc
  rw [transpose_sub, transpose_one, transpose_mul, Matrix.mul_sub, Matrix.mul_one, h1,
    ← Matrix.mul_assoc, e]
  abel

end MatrixIdentities

/-! ### Covariances of linear combinations -/

section Covariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

omit [DecidableEq n] [DecidableEq p] in
/-- **Covariances of linear combinations of two uncorrelated vectors.** If the coordinates of
`d` and `ε` are square integrable with covariance matrices `Σ` and `W` and all cross covariances
vanish, then `Cov((B d + C ε)ᵢ, (D d + F ε)ₗ) = (B Σ Dᵀ + C W Fᵀ)ᵢₗ`. -/
theorem covariance_mulVec_add_mulVec [IsFiniteMeasure P] {d : Ω → p → ℝ} {ε : Ω → n → ℝ}
    {S W : Matrix _ _ ℝ}
    (hd : ∀ j, MemLp (fun ω => d ω j) 2 P) (hε : ∀ k, MemLp (fun ω => ε ω k) 2 P)
    (hdc : ∀ j j', cov[fun ω => d ω j, fun ω => d ω j'; P] = S j j')
    (hεc : ∀ k k', cov[fun ω => ε ω k, fun ω => ε ω k'; P] = W k k')
    (hx : ∀ j k, cov[fun ω => d ω j, fun ω => ε ω k; P] = 0)
    {q r : Type*}
    (B : Matrix q p ℝ) (C : Matrix q n ℝ) (D : Matrix r p ℝ) (F : Matrix r n ℝ) (i : q) (l : r) :
    cov[fun ω => (B *ᵥ d ω + C *ᵥ ε ω) i, fun ω => (D *ᵥ d ω + F *ᵥ ε ω) l; P] =
      (B * S * Dᵀ + C * W * Fᵀ) i l := by
  have hB : MemLp (fun ω => ∑ j, B i j * d ω j) 2 P := memLp_finsetSum _ fun j _ =>
    (hd j).const_mul _
  have hC : MemLp (fun ω => ∑ k, C i k * ε ω k) 2 P := memLp_finsetSum _ fun k _ =>
    (hε k).const_mul _
  have hD : MemLp (fun ω => ∑ j, D l j * d ω j) 2 P := memLp_finsetSum _ fun j _ =>
    (hd j).const_mul _
  have hF : MemLp (fun ω => ∑ k, F l k * ε ω k) 2 P := memLp_finsetSum _ fun k _ =>
    (hε k).const_mul _
  have e1 : (fun ω => (B *ᵥ d ω + C *ᵥ ε ω) i) =
      (fun ω => ∑ j, B i j * d ω j) + fun ω => ∑ k, C i k * ε ω k := by
    funext ω; simp [mulVec, dotProduct]
  have e2 : (fun ω => (D *ᵥ d ω + F *ᵥ ε ω) l) =
      (fun ω => ∑ j, D l j * d ω j) + fun ω => ∑ k, F l k * ε ω k := by
    funext ω; simp [mulVec, dotProduct]
  rw [e1, e2, covariance_add_left hB hC (hD.add hF), covariance_add_right hB hD hF,
    covariance_add_right hC hD hF]
  rw [covariance_fun_sum_fun_sum (fun j => (hd j).const_mul _) (fun j => (hd j).const_mul _),
    covariance_fun_sum_fun_sum (fun j => (hd j).const_mul _) (fun k => (hε k).const_mul _),
    covariance_fun_sum_fun_sum (fun k => (hε k).const_mul _) (fun j => (hd j).const_mul _),
    covariance_fun_sum_fun_sum (fun k => (hε k).const_mul _) (fun k => (hε k).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hdc, hεc, hx,
    fun k j => (covariance_comm (μ := P) (fun ω => ε ω k) (fun ω => d ω j)).trans (hx j k),
    mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, Finset.sum_mul,
]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring

end Covariance

/-! ### The posterior kernel -/

section Kernel

theorem continuous_penalizedEstimate (X : Matrix n p ℝ) (V : Matrix n n ℝ) (P0 : Matrix p p ℝ)
    (m0 : p → ℝ) : Continuous (penalizedEstimate X V P0 m0) := by
  unfold penalizedEstimate
  fun_prop

omit [Fintype p] [DecidableEq p] in
/-- Shifting an independent component by a function of the first: the image of `μ ⊗ ν` under
`(a, u) ↦ (a, f a + u)` is `μ` composed with the kernel `a ↦ ν` shifted by `f a`. -/
theorem map_prod_shift_eq_compProd {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {E : Type*} [MeasurableSpace E] [Add E] [MeasurableAdd₂ E] (ν : Measure E)
    [IsProbabilityMeasure ν] {f : α → E} (hf : Measurable f) :
    (μ.prod ν).map (fun q => (q.1, f q.1 + q.2)) =
      μ ⊗ₘ (Kernel.deterministic f hf ×ₖ Kernel.const α ν).map (fun q => q.1 + q.2) := by
  have hG : Measurable fun q : α × E => (q.1, f q.1 + q.2) := by fun_prop
  have hadd : Measurable fun q : E × E => q.1 + q.2 := by fun_prop
  have : IsMarkovKernel ((Kernel.deterministic f hf ×ₖ Kernel.const α ν).map
      (fun q => q.1 + q.2)) := Kernel.IsMarkovKernel.map _ hadd
  ext s hs
  rw [Measure.map_apply hG hs, Measure.prod_apply (hG hs), Measure.compProd_apply hs]
  refine lintegral_congr fun a => ?_
  rw [Kernel.map_apply' _ hadd _ (measurable_prodMk_left hs), Kernel.prod_apply,
    Kernel.deterministic_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left (hadd (measurable_prodMk_left hs))]
  rfl

variable (X : Matrix n p ℝ) (V : Matrix n n ℝ) (S0 : Matrix p p ℝ) (m0 : p → ℝ)

/-- **The posterior kernel** `y ↦ N(β̃(y), A⁻¹)` on `p → ℝ`: the law `N(0, A⁻¹)` shifted by the
penalized estimate `β̃(y) = penalizedEstimate X V Σ₀⁻¹ m₀ y`. -/
noncomputable def posteriorKernel : Kernel (n → ℝ) (p → ℝ) :=
  (Kernel.deterministic (penalizedEstimate X V S0⁻¹ m0)
      (continuous_penalizedEstimate X V S0⁻¹ m0).measurable ×ₖ
    Kernel.const (n → ℝ) ((multivariateGaussian 0 (designPrecision X V S0)⁻¹).map
      WithLp.ofLp)).map (fun q => q.1 + q.2)

instance : IsMarkovKernel (posteriorKernel X V S0 m0) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- The posterior kernel at `y` is `N(0, A⁻¹)` shifted by `β̃(y)`. -/
theorem posteriorKernel_apply (y : n → ℝ) :
    posteriorKernel X V S0 m0 y =
      ((multivariateGaussian 0 (designPrecision X V S0)⁻¹).map WithLp.ofLp).map
        (fun u => penalizedEstimate X V S0⁻¹ m0 y + u) := by
  rw [posteriorKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.deterministic_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (by fun_prop) measurable_prodMk_left]
  rfl

/-- The posterior kernel at `y` is the multivariate normal law `N(β̃(y), A⁻¹)`, read on
`p → ℝ`. -/
theorem posteriorKernel_eq_multivariateGaussian (y : n → ℝ) :
    posteriorKernel X V S0 m0 y =
      (multivariateGaussian (WithLp.toLp 2 (penalizedEstimate X V S0⁻¹ m0 y))
        (designPrecision X V S0)⁻¹).map WithLp.ofLp := by
  rw [posteriorKernel_apply, multivariateGaussian, multivariateGaussian,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext v
  simp

/-- **The posterior mean is the penalized estimate**: the mean of `N(β̃(y), A⁻¹)` is `β̃(y)`. -/
theorem integral_posteriorKernel (y : n → ℝ) :
    ∫ u, u ∂posteriorKernel X V S0 m0 y = penalizedEstimate X V S0⁻¹ m0 y := by
  rw [posteriorKernel_eq_multivariateGaussian, integral_map (by fun_prop)
    (by fun_prop)]
  have := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : p => ℝ)).integral_comp_comm
    (μ := multivariateGaussian (WithLp.toLp 2 (penalizedEstimate X V S0⁻¹ m0 y))
      (designPrecision X V S0)⁻¹) (fun x => x)
  refine this.trans ?_
  rw [integral_id_multivariateGaussian]
  rfl

/-- **The posterior mean is affine in the data** with influence matrix
`H = A⁻¹ Xᵀ V⁻¹ = Σ_post Xᵀ V⁻¹`. -/
theorem integral_posteriorKernel_eq_affine (y : n → ℝ) :
    ∫ u, u ∂posteriorKernel X V S0 m0 y =
      penalizedMatrix X V S0⁻¹ *ᵥ y + (designPrecision X V S0)⁻¹ *ᵥ (S0⁻¹ *ᵥ m0) := by
  rw [integral_posteriorKernel, penalizedEstimate_eq_affine]
  rfl

/-- **Moving one data point moves the posterior mean along a column of `H`.** -/
theorem integral_posteriorKernel_add_smul_single (y : n → ℝ) (m : n) (β : ℝ) :
    ∫ u, u ∂posteriorKernel X V S0 m0 (y + β • Pi.single m 1) =
      ∫ u, u ∂posteriorKernel X V S0 m0 y + β • fun j => penalizedMatrix X V S0⁻¹ j m := by
  rw [integral_posteriorKernel, integral_posteriorKernel, penalizedEstimate_add_smul_single]

/-- **The threshold analysis of the posterior mean for a general design.** Treatment `k` stays
strictly best for the posterior mean after data point `m` moves by `β` exactly when `β` lies in
the invariant set of column `m` of `H`; the invariant set is described by
`mem_decisionInvariantSet_iff`. -/
theorem isBest_posteriorMean_iff (y : n → ℝ) (m : n) (k : p) (β : ℝ) :
    IsBest (∫ u, u ∂posteriorKernel X V S0 m0 (y + β • Pi.single m 1)) k ↔
      β ∈ decisionInvariantSet (∫ u, u ∂posteriorKernel X V S0 m0 y)
        (fun j => penalizedMatrix X V S0⁻¹ j m) k := by
  rw [integral_posteriorKernel, integral_posteriorKernel]
  exact isBest_penalizedEstimate_iff X V S0⁻¹ m0 y m k β

end Kernel

/-! ### The normal linear model with a normal prior -/

section Model

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The normal linear model with a normal prior**: the parameter vector `d` is Gaussian with
mean `m₀` and covariance `Σ₀`, the error `ε` is Gaussian with mean `0` and covariance `V`, the
two are independent, and `Σ₀`, `V` are positive definite. The data are `y = X d + ε`. -/
structure IsNormalLinearModel (P : Measure Ω) (X : Matrix n p ℝ) (V : Matrix n n ℝ)
    (S0 : Matrix p p ℝ) (m0 : p → ℝ) (d : Ω → p → ℝ) (ε : Ω → n → ℝ) : Prop where
  gaussian_param : HasGaussianLaw d P
  gaussian_noise : HasGaussianLaw ε P
  indep : IndepFun d ε P
  mean_param : ∀ j, ∫ ω, d ω j ∂P = m0 j
  mean_noise : ∀ k, ∫ ω, ε ω k ∂P = 0
  cov_param : ∀ j j', cov[fun ω => d ω j, fun ω => d ω j'; P] = S0 j j'
  cov_noise : ∀ k k', cov[fun ω => ε ω k, fun ω => ε ω k'; P] = V k k'
  posDef_prior : S0.PosDef
  posDef_noise : V.PosDef

/-- The residual `e = d - β̃(y)` of the parameter about the penalized estimate of the data
`y = X d + ε`, with prior precision `Σ₀⁻¹`. -/
noncomputable def posteriorResidual (X : Matrix n p ℝ) (V : Matrix n n ℝ) (S0 : Matrix p p ℝ)
    (m0 : p → ℝ) (d : Ω → p → ℝ) (ε : Ω → n → ℝ) (ω : Ω) : p → ℝ :=
  d ω - penalizedEstimate X V S0⁻¹ m0 (X *ᵥ d ω + ε ω)

variable {P : Measure Ω} {X : Matrix n p ℝ} {V : Matrix n n ℝ} {S0 : Matrix p p ℝ}
  {m0 : p → ℝ} {d : Ω → p → ℝ} {ε : Ω → n → ℝ}

/-- The residual is affine in the parameter and the error:
`e = (1 - H X) d - H ε - A⁻¹ Σ₀⁻¹ m₀`. -/
theorem posteriorResidual_eq (ω : Ω) :
    posteriorResidual X V S0 m0 d ε ω =
      ((1 - penalizedMatrix X V S0⁻¹ * X) *ᵥ d ω + (-penalizedMatrix X V S0⁻¹) *ᵥ ε ω) -
        (designPrecision X V S0)⁻¹ *ᵥ (S0⁻¹ *ᵥ m0) := by
  rw [posteriorResidual, penalizedEstimate_eq_affine, mulVec_add, sub_mulVec, one_mulVec,
    neg_mulVec, ← mulVec_mulVec]
  simp only [designPrecision]
  abel


omit [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p] in
/-- A Gaussian vector shifted by a constant is Gaussian. -/
theorem hasGaussianLaw_add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} {Z : Ω → E} (hZ : HasGaussianLaw Z P)
    (c : E) : HasGaussianLaw (fun ω => Z ω + c) P where
  aemeasurable := hZ.aemeasurable.add_const c
  isGaussian_map := by
    have := hZ.isGaussian_map
    have e : P.map (fun ω => Z ω + c) = (P.map Z).map (fun x => x + c) :=
      (AEMeasurable.map_map_of_aemeasurable (measurable_add_const c).aemeasurable
        hZ.aemeasurable).symm
    rw [e]
    infer_instance

omit [Fintype n] [DecidableEq n] in
/-- The coordinates of a vector with law `N(m, S)`: mean `m` and covariance `S`. -/
theorem moments_of_hasLaw_multivariateGaussian {q : Type*} [Fintype q] [DecidableEq q]
    {P : Measure Ω} {Z : Ω → q → ℝ} {m : q → ℝ} {S : Matrix q q ℝ} (hS : S.PosSemidef)
    (hZ : HasLaw (fun ω => WithLp.toLp 2 (Z ω)) (multivariateGaussian (WithLp.toLp 2 m) S) P) :
    HasGaussianLaw Z P ∧ (∀ j, ∫ ω, Z ω j ∂P = m j) ∧
      ∀ j j', cov[fun ω => Z ω j, fun ω => Z ω j'; P] = S j j' := by
  refine ⟨(hZ.hasGaussianLaw).map_equiv (PiLp.continuousLinearEquiv 2 ℝ fun _ : q => ℝ),
    fun j => ?_, fun j j' => ?_⟩
  · have h1 := hZ.integral_comp (f := fun x : EuclideanSpace ℝ q => x j) (by fun_prop)
    have hint : Integrable (fun x : EuclideanSpace ℝ q => x)
        (multivariateGaussian (WithLp.toLp 2 m) S) := IsGaussian.integrable_fun_id
    rw [← eval_integral_piLp (fun i => hint.eval_piLp i), integral_id_multivariateGaussian]
      at h1
    exact h1
  · rw [← covariance_eval_multivariateGaussian (μ := WithLp.toLp 2 m) hS j j']
    exact hZ.covariance_fun_comp (f := fun x : EuclideanSpace ℝ q => x j)
      (g := fun x : EuclideanSpace ℝ q => x j') (by fun_prop) (by fun_prop)

/-- **A normal linear model from multivariate normal laws.** If `d` has law `N(m₀, Σ₀)`, `ε` has
law `N(0, V)`, they are independent, and `Σ₀`, `V` are positive definite, then
`IsNormalLinearModel` holds. -/
theorem isNormalLinearModel_of_hasLaw {P : Measure Ω} {X : Matrix n p ℝ} {V : Matrix n n ℝ}
    {S0 : Matrix p p ℝ} {m0 : p → ℝ} {d : Ω → p → ℝ} {ε : Ω → n → ℝ}
    (hd : HasLaw (fun ω => WithLp.toLp 2 (d ω)) (multivariateGaussian (WithLp.toLp 2 m0) S0) P)
    (hε : HasLaw (fun ω => WithLp.toLp 2 (ε ω)) (multivariateGaussian 0 V) P)
    (hind : IndepFun d ε P) (hS : S0.PosDef) (hV : V.PosDef) :
    IsNormalLinearModel P X V S0 m0 d ε := by
  obtain ⟨hd1, hd2, hd3⟩ := moments_of_hasLaw_multivariateGaussian hS.posSemidef hd
  obtain ⟨hε1, hε2, hε3⟩ := moments_of_hasLaw_multivariateGaussian (m := 0) hV.posSemidef hε
  exact ⟨hd1, hε1, hind, hd2, fun k => by simpa using hε2 k, hd3, hε3, hS, hV⟩

namespace IsNormalLinearModel

variable (h : IsNormalLinearModel P X V S0 m0 d ε)
include h

omit [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p] in
theorem isProbabilityMeasure : IsProbabilityMeasure P := h.gaussian_param.isProbabilityMeasure

omit [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p] in
theorem memLp_param (j : p) : MemLp (fun ω => d ω j) 2 P :=
  (h.gaussian_param.eval j).memLp_two

omit [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p] in
theorem memLp_noise (k : n) : MemLp (fun ω => ε ω k) 2 P :=
  (h.gaussian_noise.eval k).memLp_two

omit [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p] in
theorem cov_cross (j : p) (k : n) : cov[fun ω => d ω j, fun ω => ε ω k; P] = 0 :=
  (h.indep.comp (measurable_pi_apply j) (measurable_pi_apply k)).covariance_eq_zero
    (h.memLp_param j) (h.memLp_noise k)

theorem posDef_precision : (designPrecision X V S0).PosDef :=
  posDef_gram_add h.posDef_noise h.posDef_prior.inv

theorem isUnit_det_precision : IsUnit (designPrecision X V S0).det :=
  (isUnit_iff_isUnit_det _).1 h.posDef_precision.isUnit

omit [DecidableEq n] [DecidableEq p] in
theorem integral_mulVec_add_mulVec (B : Matrix p p ℝ) (C : Matrix p n ℝ) (i : p) :
    ∫ ω, (B *ᵥ d ω + C *ᵥ ε ω) i ∂P = (B *ᵥ m0) i := by
  have := h.isProbabilityMeasure
  simp only [Pi.add_apply, mulVec, dotProduct]
  rw [integral_add (integrable_finsetSum _ fun j _ =>
      ((h.memLp_param j).integrable one_le_two).const_mul _)
    (integrable_finsetSum _ fun k _ => ((h.memLp_noise k).integrable one_le_two).const_mul _),
    integral_finsetSum _ fun j _ => ((h.memLp_param j).integrable one_le_two).const_mul _,
    integral_finsetSum _ fun k _ => ((h.memLp_noise k).integrable one_le_two).const_mul _]
  simp [integral_const_mul, h.mean_param, h.mean_noise]

/-- **The residual has mean zero.** -/
theorem integral_posteriorResidual (i : p) :
    ∫ ω, posteriorResidual X V S0 m0 d ε ω i ∂P = 0 := by
  have := h.isProbabilityMeasure
  simp_rw [posteriorResidual_eq, Pi.sub_apply]
  rw [integral_sub _ (integrable_const _), integral_mulVec_add_mulVec h, integral_const,
    one_sub_penalizedMatrix_mul h.isUnit_det_precision, ← mulVec_mulVec]
  · simp
  · simp only [Pi.add_apply, mulVec, dotProduct]
    exact (integrable_finsetSum _ fun j _ =>
      ((h.memLp_param j).integrable one_le_two).const_mul _).add
      (integrable_finsetSum _ fun k _ => ((h.memLp_noise k).integrable one_le_two).const_mul _)

omit [DecidableEq n] [DecidableEq p] in
theorem memLp_mulVec_add_mulVec {q : Type*} (B : Matrix q p ℝ) (C : Matrix q n ℝ)
    (i : q) : MemLp (fun ω => (B *ᵥ d ω + C *ᵥ ε ω) i) 2 P := by
  simp only [Pi.add_apply, mulVec, dotProduct]
  exact (memLp_finsetSum _ fun j _ => (h.memLp_param j).const_mul _).add
    (memLp_finsetSum _ fun k _ => (h.memLp_noise k).const_mul _)

/-- **The residual is uncorrelated with the data.** -/
theorem cov_posteriorResidual_data (i : p) (l : n) :
    cov[fun ω => posteriorResidual X V S0 m0 d ε ω i, fun ω => (X *ᵥ d ω + ε ω) l; P] = 0 := by
  have := h.isProbabilityMeasure
  simp_rw [posteriorResidual_eq, Pi.sub_apply]
  rw [covariance_sub_const_left ((h.memLp_mulVec_add_mulVec _ _ i).integrable one_le_two)]
  have e : (fun ω => (X *ᵥ d ω + ε ω) l) = fun ω => (X *ᵥ d ω + (1 : Matrix n n ℝ) *ᵥ ε ω) l := by
    simp
  rw [e, covariance_mulVec_add_mulVec h.memLp_param h.memLp_noise h.cov_param h.cov_noise
    h.cov_cross, transpose_one, Matrix.mul_one, Matrix.neg_mul, ← sub_eq_add_neg,
    penalizedMatrix_cross ((isUnit_iff_isUnit_det _).1 h.posDef_noise.isUnit)
      ((isUnit_iff_isUnit_det _).1 h.posDef_prior.isUnit) h.isUnit_det_precision]
  rfl

/-- **The covariance of the residual is the inverse posterior precision.** -/
theorem cov_posteriorResidual (i j : p) :
    cov[fun ω => posteriorResidual X V S0 m0 d ε ω i,
      fun ω => posteriorResidual X V S0 m0 d ε ω j; P] = (designPrecision X V S0)⁻¹ i j := by
  have := h.isProbabilityMeasure
  simp_rw [posteriorResidual_eq, Pi.sub_apply]
  rw [covariance_sub_const_left ((h.memLp_mulVec_add_mulVec _ _ i).integrable one_le_two),
    covariance_sub_const_right ((h.memLp_mulVec_add_mulVec _ _ j).integrable one_le_two),
    covariance_mulVec_add_mulVec h.memLp_param h.memLp_noise h.cov_param h.cov_noise
    h.cov_cross, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
    penalizedMatrix_covariance ((isUnit_iff_isUnit_det _).1 h.posDef_noise.isUnit)
      ((isUnit_iff_isUnit_det _).1 h.posDef_prior.isUnit) h.isUnit_det_precision]

/-- **The residual and the data are jointly Gaussian**: an affine image of the independent
Gaussian pair `(d, ε)`. -/
theorem hasGaussianLaw_residual_data :
    HasGaussianLaw (fun ω => (posteriorResidual X V S0 m0 d ε ω, X *ᵥ d ω + ε ω)) P := by
  set H := penalizedMatrix X V S0⁻¹
  let L : ((p → ℝ) × (n → ℝ)) →ₗ[ℝ] ((p → ℝ) × (n → ℝ)) :=
    LinearMap.prod (((1 - H * X).mulVecLin ∘ₗ LinearMap.fst ℝ _ _) +
      ((-H).mulVecLin ∘ₗ LinearMap.snd ℝ _ _))
      ((X.mulVecLin ∘ₗ LinearMap.fst ℝ _ _) + LinearMap.snd ℝ _ _)
  have hZ := IndepFun.hasGaussianLaw h.gaussian_param h.gaussian_noise h.indep
  have hT := hasGaussianLaw_add_const (hZ.map (LinearMap.toContinuousLinearMap L))
    (-((designPrecision X V S0)⁻¹ *ᵥ (S0⁻¹ *ᵥ m0)), 0)
  convert hT using 2 with ω
  simp only [LinearMap.coe_toContinuousLinearMap', Function.comp_apply, posteriorResidual_eq]
  refine Prod.ext ?_ ?_ <;> simp [L, H, sub_eq_add_neg, add_mulVec, neg_mulVec, add_assoc]

/-- **The residual is independent of the data**: jointly Gaussian and uncorrelated. -/
theorem indepFun_posteriorResidual :
    IndepFun (posteriorResidual X V S0 m0 d ε) (fun ω => X *ᵥ d ω + ε ω) P :=
  HasGaussianLaw.indepFun_of_covariance_eval (X := fun i ω => posteriorResidual X V S0 m0 d ε ω i)
    (Y := fun l ω => (X *ᵥ d ω + ε ω) l) h.hasGaussianLaw_residual_data
    h.cov_posteriorResidual_data

theorem hasGaussianLaw_posteriorResidual : HasGaussianLaw (posteriorResidual X V S0 m0 d ε) P :=
  h.hasGaussianLaw_residual_data.fst

/-- **The law of the residual is `N(0, A⁻¹)`**, `A = Xᵀ V⁻¹ X + Σ₀⁻¹` the posterior precision. -/
theorem map_posteriorResidual :
    P.map (fun ω => WithLp.toLp 2 (posteriorResidual X V S0 m0 d ε ω)) =
      multivariateGaussian 0 (designPrecision X V S0)⁻¹ := by
  have := h.isProbabilityMeasure
  have hG : HasGaussianLaw (fun ω => WithLp.toLp 2 fun i => posteriorResidual X V S0 m0 d ε ω i)
      P := HasGaussianLaw.toLp_pi 2 (X := fun i ω => posteriorResidual X V S0 m0 d ε ω i)
    h.hasGaussianLaw_posteriorResidual
  have := hG.isGaussian_map
  have hL : ∀ i, MemLp (fun ω => posteriorResidual X V S0 m0 d ε ω i) 2 P := fun i =>
    (h.hasGaussianLaw_posteriorResidual.eval i).memLp_two
  apply IsGaussian.ext
  · change ∫ x, x ∂_ = ∫ x, x ∂_
    rw [integral_id_multivariateGaussian, integral_map (f := fun x => x) hG.aemeasurable
      aestronglyMeasurable_id]
    ext i
    rw [eval_integral_piLp (fun i => (hL i).integrable one_le_two)]
    simpa using h.integral_posteriorResidual i
  · ext x y
    rw [covarianceBilin_apply_pi hL, covarianceBilin_multivariateGaussian
      h.posDef_precision.inv.posSemidef]
    simp only [h.cov_posteriorResidual, dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The law of the residual on `p → ℝ` is `N(0, A⁻¹)`. -/
theorem map_posteriorResidual_ofLp :
    P.map (posteriorResidual X V S0 m0 d ε) =
      (multivariateGaussian 0 (designPrecision X V S0)⁻¹).map WithLp.ofLp := by
  have he := h.hasGaussianLaw_posteriorResidual.aemeasurable
  rw [← h.map_posteriorResidual, AEMeasurable.map_map_of_aemeasurable (by fun_prop)
    (by fun_prop)]
  rfl

/-- **The joint law of the data and the parameter**: `law(y, d) = law(y) ⊗ N(β̃(y), A⁻¹)`. -/
theorem map_data_param_eq_compProd :
    P.map (fun ω => (X *ᵥ d ω + ε ω, d ω)) =
      P.map (fun ω => X *ᵥ d ω + ε ω) ⊗ₘ posteriorKernel X V S0 m0 := by
  have := h.isProbabilityMeasure
  have hy : AEMeasurable (fun ω => X *ᵥ d ω + ε ω) P :=
    h.hasGaussianLaw_residual_data.snd.aemeasurable
  have he := h.hasGaussianLaw_posteriorResidual.aemeasurable
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hy he).1 h.indepFun_posteriorResidual.symm
  have hmeas := (continuous_penalizedEstimate X V S0⁻¹ m0).measurable
  have e : (fun ω => (X *ᵥ d ω + ε ω, d ω)) = (fun q : (n → ℝ) × (p → ℝ) =>
      (q.1, penalizedEstimate X V S0⁻¹ m0 q.1 + q.2)) ∘
        fun ω => (X *ᵥ d ω + ε ω, posteriorResidual X V S0 m0 d ε ω) := by
    funext ω
    simp [posteriorResidual]
  rw [e, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hy.prodMk he), hprod,
    h.map_posteriorResidual_ofLp, map_prod_shift_eq_compProd _ _ hmeas]
  rfl

/-- **The posterior law for a general design.** The conditional distribution of the parameter
given the data is `N(β̃(y), A⁻¹)` for almost every `y`: precision `Σ₀⁻¹ + Xᵀ V⁻¹ X` and mean
`β̃(y) = H y + A⁻¹ Σ₀⁻¹ m₀`, whatever the rank of `X`. -/
theorem condDistrib_param_data [IsFiniteMeasure P] :
    condDistrib d (fun ω => X *ᵥ d ω + ε ω) P =ᵐ[P.map (fun ω => X *ᵥ d ω + ε ω)]
      posteriorKernel X V S0 m0 :=
  condDistrib_ae_eq_of_measure_eq_compProd h.hasGaussianLaw_residual_data.snd.aemeasurable
    h.gaussian_param.aemeasurable h.map_data_param_eq_compProd

end IsNormalLinearModel

end Model

end NetworkMetaAnalysis

end CausalInference
