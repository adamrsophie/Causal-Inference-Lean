/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.NetworkMetaRegression.AggregationLog
public import CausalInference.NetworkMetaRegression.Estimands

/-!
# The log link: moment generating functions and the marginal rate ratio

On the log link the aggregate mean of arm `k` is the covariate moment generating function at the
slope vector `b_k = β₁ + β₂,k`, scaled by `exp(α + γ_k)`:
`θ_k = exp(α + γ_k) M_F(b_k)` (`MultilevelModel.armMean_exp_eq_mgf`). The marginal log rate ratio
of `b` against `a` is therefore `(γ_b - γ_a) + log M_F(b_b) - log M_F(b_a)`
(`MultilevelModel.linkMarginal_log_eq_mgf`).

For a Gaussian covariate law with covariance matrix `Σ` the marginal log rate ratio is the
conditional one at the covariate mean plus half the difference of the two slope variances
(`MultilevelModel.linkMarginal_log_gaussian`,
`MultilevelModel.linkMarginal_sub_linkConditional_log_gaussian`). When `a` is the reference
(`β₂,a = 0`) the difference is `β₁ᵀ Σ β₂,b + ½ β₂,bᵀ Σ β₂,b`
(`MultilevelModel.linkMarginal_sub_linkConditional_log_gaussian_anchored`), and by the
Cauchy-Schwarz inequality for the covariance form (`sq_dotProduct_covMatrix_le`) its absolute
value is at most `√(β₁ᵀΣβ₁) √(β₂,bᵀΣβ₂,b) + ½ β₂,bᵀΣβ₂,b`
(`MultilevelModel.abs_linkMarginal_sub_linkConditional_log_gaussian_le`): the gap is small when
the effect modifiers vary little in the population.

## Main results

* `slopeVar_add`, `slopeVar_smul`, `sq_dotProduct_covMatrix_le`.
* `tendsto_lognormalMomentBound`, `not_integrable_exp_mul_lognormal`.
* `MultilevelModel.armMean_exp_eq_mgf`, `MultilevelModel.linkMarginal_log_eq_mgf`.
* `MultilevelModel.linkMarginal_log_gaussian`,
  `MultilevelModel.linkMarginal_sub_linkConditional_log_gaussian`,
  `MultilevelModel.linkMarginal_sub_linkConditional_log_gaussian_anchored`,
  `MultilevelModel.abs_linkMarginal_sub_linkConditional_log_gaussian_le`.

## References

* D. M. Phillippo, S. Dias, A. E. Ades, M. Belger, A. Brnabic, A. Schacht, D. Saure, Z. Kadziola
  and N. J. Welton, *Multilevel network meta-regression for population-adjusted treatment
  comparisons*, Journal of the Royal Statistical Society Series A 183 (2020).
-/

@[expose] public section

namespace CausalInference

namespace NetworkMetaRegression

open MeasureTheory ProbabilityTheory EffectMeasure IndirectComparison NetworkMetaAnalysis Matrix
open BiasAnalysis.MeasurementError (covMatrix)

variable {p : ℕ}

/-! ### The covariance form -/

/-- The covariance matrix of the coordinates is symmetric. -/
theorem covMatrix_coord_transpose (F : Measure (Fin p → ℝ)) :
    (covMatrix F fun i (x : Fin p → ℝ) => x i)ᵀ = covMatrix F fun i (x : Fin p → ℝ) => x i := by
  ext i j
  simp only [transpose_apply, covMatrix, of_apply]
  exact covariance_comm _ _

/-- The covariance form is symmetric: `wᵀ Σ u = uᵀ Σ w`. -/
theorem dotProduct_covMatrix_comm (F : Measure (Fin p → ℝ)) (u w : Fin p → ℝ) :
    w ⬝ᵥ covMatrix F (fun i x => x i) *ᵥ u = u ⬝ᵥ covMatrix F (fun i x => x i) *ᵥ w := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, covMatrix_coord_transpose]

/-- **Expansion of the slope variance**:
`(u + w)ᵀ Σ (u + w) = uᵀ Σ u + 2 uᵀ Σ w + wᵀ Σ w`. -/
theorem slopeVar_add (F : Measure (Fin p → ℝ)) (u w : Fin p → ℝ) :
    slopeVar F (u + w) =
      slopeVar F u + 2 * (u ⬝ᵥ covMatrix F (fun i x => x i) *ᵥ w) + slopeVar F w := by
  have h := dotProduct_covMatrix_comm F u w
  simp only [slopeVar, mulVec_add, dotProduct_add, add_dotProduct] at h ⊢
  rw [h]
  ring

/-- The slope variance is quadratic: `(t w)ᵀ Σ (t w) = t² wᵀ Σ w`. -/
theorem slopeVar_smul (F : Measure (Fin p → ℝ)) (t : ℝ) (w : Fin p → ℝ) :
    slopeVar F (t • w) = t ^ 2 * slopeVar F w := by
  simp only [slopeVar, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- **The Cauchy-Schwarz inequality for the covariance form**:
`(uᵀ Σ w)² ≤ (uᵀ Σ u)(wᵀ Σ w)` for a probability law with square integrable coordinates. -/
theorem sq_dotProduct_covMatrix_le {F : Measure (Fin p → ℝ)} [IsProbabilityMeasure F]
    (hF : ∀ i, MemLp (fun x : Fin p → ℝ => x i) 2 F) (u w : Fin p → ℝ) :
    (u ⬝ᵥ covMatrix F (fun i x => x i) *ᵥ w) ^ 2 ≤ slopeVar F u * slopeVar F w := by
  have hq : ∀ t : ℝ, 0 ≤ slopeVar F w * (t * t) +
      2 * (u ⬝ᵥ covMatrix F (fun i x => x i) *ᵥ w) * t + slopeVar F u := by
    intro t
    have h0 := slopeVar_nonneg hF (u + t • w)
    rw [slopeVar_add, slopeVar_smul, mulVec_smul, dotProduct_smul, smul_eq_mul] at h0
    nlinarith
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith

/-! ### The log-normal law has no moment generating function -/

section LogNormal

open Filter
open scoped Nat

/-- For `s > 0`, `s ^ n exp(n² / 2) / n!` tends to infinity: the moments
`E[(s e^Z)^n] / n!` of `s e^Z`, `Z ∼ N(0, 1)`, are unbounded. -/
theorem tendsto_lognormalMomentBound {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => s ^ n * Real.exp ((n : ℝ) ^ 2 / 2) / (n ! : ℝ)) atTop atTop := by
  have hx : Tendsto (fun n : ℕ => (n : ℝ) / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const two_pos
  have hT := (Real.tendsto_exp_div_pow_atTop 1).comp hx
  have hev : ∀ᶠ n : ℕ in atTop, 4 / s ≤ Real.exp ((n : ℝ) / 2) / ((n : ℝ) / 2) ^ 1 ∧ 1 ≤ n :=
    (hT.eventually_ge_atTop (4 / s)).and (eventually_ge_atTop 1)
  refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  filter_upwards [hev] with n ⟨h4, hn⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [pow_one] at h4
  have h2 : 2 ≤ s * Real.exp ((n : ℝ) / 2) / n := by
    rw [le_div_iff₀ hn0]
    rw [div_le_div_iff₀ hs (by positivity)] at h4
    nlinarith
  have hfac : ((n ! : ℕ) : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have hfac0 : (0 : ℝ) < (n ! : ℕ) := by exact_mod_cast Nat.factorial_pos n
  have he : Real.exp ((n : ℝ) ^ 2 / 2) = Real.exp ((n : ℝ) / 2) ^ n := by
    rw [← Real.exp_nat_mul]; ring_nf
  calc (2 : ℝ) ^ n ≤ (s * Real.exp ((n : ℝ) / 2) / n) ^ n := pow_le_pow_left₀ (by norm_num) h2 n
    _ = s ^ n * Real.exp ((n : ℝ) ^ 2 / 2) / (n : ℝ) ^ n := by rw [div_pow, mul_pow, he]
    _ ≤ s ^ n * Real.exp ((n : ℝ) ^ 2 / 2) / (n ! : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hfac0 hfac

/-- **The log-normal law has no moment generating function**: under the law of `e^Z`,
`Z ∼ N(0, 1)`, the function `w ↦ exp(s w)` is not integrable for any `s > 0`. The proof bounds
`exp(s e^z)` below by `(s e^z)^n / n!` and uses `E[e^{nZ}] = exp(n² / 2)`. -/
theorem not_integrable_exp_mul_lognormal {s : ℝ} (hs : 0 < s) :
    ¬ Integrable (fun w => Real.exp (s * w)) ((gaussianReal 0 1).map Real.exp) := by
  intro hI
  rw [integrable_map_measure (by fun_prop) (by fun_prop)] at hI
  have hb : ∀ n : ℕ, s ^ n * Real.exp ((n : ℝ) ^ 2 / 2) / (n ! : ℝ) ≤
      ∫ z, Real.exp (s * Real.exp z) ∂gaussianReal 0 1 := by
    intro n
    have hg : Integrable (fun z => s ^ n / (n ! : ℝ) * Real.exp (n * z)) (gaussianReal 0 1) :=
      (integrable_exp_mul_gaussianReal _).const_mul _
    have hm : ∫ z, Real.exp (n * z) ∂gaussianReal 0 1 = Real.exp ((n : ℝ) ^ 2 / 2) := by
      have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) n
      simpa [mgf] using this
    calc s ^ n * Real.exp ((n : ℝ) ^ 2 / 2) / (n ! : ℝ)
        = ∫ z, s ^ n / (n ! : ℝ) * Real.exp (n * z) ∂gaussianReal 0 1 := by
          rw [integral_const_mul, hm]; ring
      _ ≤ _ := integral_mono hg hI fun z => by
          have := Real.pow_div_factorial_le_exp (x := s * Real.exp z) (by positivity) n
          rw [mul_pow, ← Real.exp_nat_mul] at this
          simp only [Function.comp_apply]
          calc s ^ n / (n ! : ℝ) * Real.exp (n * z) = s ^ n * Real.exp (n * z) / n ! := by ring
            _ ≤ _ := this
  obtain ⟨n, hn⟩ := ((tendsto_lognormalMomentBound hs).eventually_gt_atTop
    (∫ z, Real.exp (s * Real.exp z) ∂gaussianReal 0 1)).exists
  exact absurd (hb n) (not_le.2 hn)

end LogNormal

namespace MultilevelModel

variable {J K : Type*}

/-! ### The moment generating function -/

/-- **The log link aggregate mean is a moment generating function**: for an integrable rate,
`θ_k = exp(α + γ_k) M_F(β₁ + β₂,k)` with `M_F(b) = ∫ exp(xᵀb) F(dx)`. -/
theorem armMean_exp_eq_mgf (M : MultilevelModel J K p) (α : ℝ) (F : Measure (Fin p → ℝ))
    (k : K) (_hint : Integrable (fun x : Fin p → ℝ => Real.exp (x ⬝ᵥ (M.β₁ + M.β₂ k))) F) :
    M.armMean Real.exp α F k =
      Real.exp (α + M.γ k) * mgf (fun x => x ⬝ᵥ (M.β₁ + M.β₂ k)) F 1 := by
  simp only [armMean, surface, eta_eq_affine, Real.exp_add, mgf, one_mul]
  exact integral_const_mul _ _

/-- **The marginal log rate ratio through moment generating functions**: for a probability law
of the covariates under which both rates are integrable,
`log θ_b - log θ_a = (γ_b - γ_a) + log M_F(β₁ + β₂,b) - log M_F(β₁ + β₂,a)`. -/
theorem linkMarginal_log_eq_mgf (M : MultilevelModel J K p) (α : ℝ) (F : Measure (Fin p → ℝ))
    [IsProbabilityMeasure F] (a b : K)
    (ha : Integrable (fun x : Fin p → ℝ => Real.exp (x ⬝ᵥ (M.β₁ + M.β₂ a))) F)
    (hb : Integrable (fun x : Fin p → ℝ => Real.exp (x ⬝ᵥ (M.β₁ + M.β₂ b))) F) :
    linkMarginal Real.log F (M.surface Real.exp α a) (M.surface Real.exp α b) =
      (M.γ b - M.γ a) + Real.log (mgf (fun x => x ⬝ᵥ (M.β₁ + M.β₂ b)) F 1) -
        Real.log (mgf (fun x => x ⬝ᵥ (M.β₁ + M.β₂ a)) F 1) := by
  have hpa : 0 < mgf (fun x => x ⬝ᵥ (M.β₁ + M.β₂ a)) F 1 := mgf_pos (by simpa using ha)
  have hpb : 0 < mgf (fun x => x ⬝ᵥ (M.β₁ + M.β₂ b)) F 1 := mgf_pos (by simpa using hb)
  change Real.log (M.armMean Real.exp α F b) - Real.log (M.armMean Real.exp α F a) = _
  rw [armMean_exp_eq_mgf M α F b hb, armMean_exp_eq_mgf M α F a ha,
    Real.log_mul (Real.exp_pos _).ne' hpb.ne', Real.log_mul (Real.exp_pos _).ne' hpa.ne',
    Real.log_exp, Real.log_exp]
  ring

/-! ### Gaussian covariates -/

/-- **The marginal log rate ratio under Gaussian covariates**:
`(γ_b - γ_a) + x̄ᵀ(β₂,b - β₂,a) + (v_b - v_a) / 2`, with `v_k = (β₁ + β₂,k)ᵀ Σ (β₁ + β₂,k)`. -/
theorem linkMarginal_log_gaussian (M : MultilevelModel J K p) (α : ℝ) (F : Measure (Fin p → ℝ))
    [IsGaussian F] (a b : K) :
    linkMarginal Real.log F (M.surface Real.exp α a) (M.surface Real.exp α b) =
      (M.γ b - M.γ a) + covMean F ⬝ᵥ (M.β₂ b - M.β₂ a) +
        (slopeVar F (M.β₁ + M.β₂ b) - slopeVar F (M.β₁ + M.β₂ a)) / 2 := by
  change Real.log (M.armMean Real.exp α F b) - Real.log (M.armMean Real.exp α F a) = _
  rw [armMean_exp_gaussian, armMean_exp_gaussian, Real.log_exp, Real.log_exp, eta_eq_affine,
    eta_eq_affine, dotProduct_add, dotProduct_add, dotProduct_sub]
  ring

/-- **Marginal minus conditional log rate ratio under Gaussian covariates**: the marginal effect
exceeds the conditional effect at the covariate mean (the plug in value) by `(v_b - v_a) / 2`. -/
theorem linkMarginal_sub_linkConditional_log_gaussian (M : MultilevelModel J K p) (α : ℝ)
    (F : Measure (Fin p → ℝ)) [IsGaussian F] (a b : K) :
    linkMarginal Real.log F (M.surface Real.exp α a) (M.surface Real.exp α b) -
        linkConditional Real.log F (M.surface Real.exp α a) (M.surface Real.exp α b) =
      (slopeVar F (M.β₁ + M.β₂ b) - slopeVar F (M.β₁ + M.β₂ a)) / 2 := by
  rw [linkMarginal_log_gaussian, linkConditional_surface Real.log_exp M α
    (fun i => (memLp_coord_of_isGaussian F i).integrable one_le_two)]
  ring

/-- **The gap with a reference arm**: if `β₂,a = 0`, the marginal log rate ratio of `b` against
`a` minus the conditional one at the covariate mean is `β₁ᵀ Σ β₂,b + ½ β₂,bᵀ Σ β₂,b`. -/
theorem linkMarginal_sub_linkConditional_log_gaussian_anchored (M : MultilevelModel J K p)
    (α : ℝ) (F : Measure (Fin p → ℝ)) [IsGaussian F] {a : K} (ha : M.β₂ a = 0) (b : K) :
    linkMarginal Real.log F (M.surface Real.exp α a) (M.surface Real.exp α b) -
        linkConditional Real.log F (M.surface Real.exp α a) (M.surface Real.exp α b) =
      M.β₁ ⬝ᵥ covMatrix F (fun i x => x i) *ᵥ M.β₂ b + slopeVar F (M.β₂ b) / 2 := by
  rw [linkMarginal_sub_linkConditional_log_gaussian, ha, add_zero, slopeVar_add]
  ring

/-- **A bound on the gap**: with `β₂,a = 0`, the marginal minus the conditional log rate ratio is
at most `√(β₁ᵀΣβ₁) √(β₂,bᵀΣβ₂,b) + ½ β₂,bᵀΣβ₂,b` in absolute value. -/
theorem abs_linkMarginal_sub_linkConditional_log_gaussian_le (M : MultilevelModel J K p)
    (α : ℝ) (F : Measure (Fin p → ℝ)) [IsGaussian F] {a : K} (ha : M.β₂ a = 0) (b : K) :
    |linkMarginal Real.log F (M.surface Real.exp α a) (M.surface Real.exp α b) -
        linkConditional Real.log F (M.surface Real.exp α a) (M.surface Real.exp α b)| ≤
      Real.sqrt (slopeVar F M.β₁) * Real.sqrt (slopeVar F (M.β₂ b)) +
        slopeVar F (M.β₂ b) / 2 := by
  have hF := memLp_coord_of_isGaussian F
  rw [linkMarginal_sub_linkConditional_log_gaussian_anchored M α F ha b]
  have h1 := slopeVar_nonneg hF M.β₁
  have h2 := slopeVar_nonneg hF (M.β₂ b)
  have hcs : |M.β₁ ⬝ᵥ covMatrix F (fun i x => x i) *ᵥ M.β₂ b| ≤
      Real.sqrt (slopeVar F M.β₁) * Real.sqrt (slopeVar F (M.β₂ b)) := by
    rw [← Real.sqrt_mul h1, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sq_dotProduct_covMatrix_le hF _ _)
  calc _ ≤ |M.β₁ ⬝ᵥ covMatrix F (fun i x => x i) *ᵥ M.β₂ b| + |slopeVar F (M.β₂ b) / 2| :=
        abs_add_le _ _
    _ ≤ _ := by rw [abs_of_nonneg (by linarith : 0 ≤ slopeVar F (M.β₂ b) / 2)]; linarith [hcs]

end MultilevelModel

end NetworkMetaRegression

end CausalInference
