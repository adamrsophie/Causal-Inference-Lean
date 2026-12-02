/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.PopulationAdjustment.OutcomeModelFitNormality

/-!
# The least squares limit variance under a correct homoscedastic model

When the regression of the response on a conditioning variable `C` is linear in the design,
`E[r | C] = d ⬝ ξ₀` with `d = w(C)`, the population least squares coefficient is `ξ₀`
(`projectionCoef_eq_of_condExp`). When in addition the conditional second moment of the residual
is constant, `E[(r - d ⬝ ξ₀)² | C] = σ²`, the meat is `σ² E[d dᵀ]`
(`residualMeat_eq_smul_designGram`), the sandwich reduces to `σ² E[d dᵀ]⁻¹`
(`leastSquaresSandwich_eq_smul_inv`), and the least squares fit satisfies
`√n (β̂_n - ξ₀) ⇒ N(0, σ² E[d dᵀ]⁻¹)` (`tendstoInDistribution_leastSquaresFit_homoscedastic`).
Both reductions are proved from the conditional moments by the tower property.

## Main results

* `projectionCoef_eq_of_condExp`, `residualMeat_eq_smul_designGram`,
  `leastSquaresSandwich_eq_smul_inv`.
* `tendstoInDistribution_leastSquaresFit_homoscedastic`.

## References

* A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press.
-/

@[expose] public section

namespace CausalInference

namespace PopulationAdjustment

open MeasureTheory ProbabilityTheory Filter Topology Matrix

variable {κ 𝒪 𝒞 : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace 𝒪] [MeasurableSpace 𝒞]
  {ν : Measure 𝒪} [IsProbabilityMeasure ν] {C : 𝒪 → 𝒞} {w : 𝒞 → κ → ℝ} {r : 𝒪 → ℝ}
  {ξ₀ : κ → ℝ}

/-- **The population least squares coefficient of a correct linear regression.** If the design
is `w(C)` for a measurable conditioning variable `C`, the design and the response have finite
second moments, the design second moment is invertible and `E[r | C] = w(C) ⬝ ξ₀`, then the
population least squares coefficient is `ξ₀`. -/
theorem projectionCoef_eq_of_condExp (hC : Measurable C) (hw : ∀ j, Measurable fun c => w c j)
    (hd2 : ∀ j, MemLp (fun o => w (C o) j) 2 ν) (hr2 : MemLp r 2 ν)
    (hG : (designGram ν fun o => w (C o)).det ≠ 0)
    (hreg : ν[r | MeasurableSpace.comap C inferInstance] =ᵐ[ν] fun o => w (C o) ⬝ᵥ ξ₀) :
    projectionCoef ν (fun o => w (C o)) r = ξ₀ := by
  have h := gram_mulVec_eq_cross_of_condExp hC hw (hr2.integrable one_le_two)
    (fun j k => (hd2 j).integrable_mul (hd2 k)) (fun j => (hd2 j).integrable_mul hr2) hreg
  rw [projectionCoef, ← h]
  change (designGram ν fun o => w (C o))⁻¹ *ᵥ (designGram ν fun o => w (C o)) *ᵥ ξ₀ = ξ₀
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hG), one_mulVec]

omit [DecidableEq κ] [MeasurableSpace 𝒞] [IsProbabilityMeasure ν] in
/-- The residual `r - w(C) ⬝ ξ₀` has finite second moments when the design and the response
have. -/
theorem memLp_response_sub_dotProduct (hd2 : ∀ j, MemLp (fun o => w (C o) j) 2 ν)
    (hr2 : MemLp r 2 ν) :
    MemLp (fun o => r o - w (C o) ⬝ᵥ ξ₀) 2 ν := by
  refine hr2.sub ?_
  simp only [dotProduct]
  exact memLp_finsetSum _ fun k _ => (hd2 k).mul_const (ξ₀ k)

omit [DecidableEq κ] in
/-- **The meat under a constant conditional residual second moment.** If the design is `w(C)`,
the weighted design `w(C) (r - w(C) ⬝ ξ₀)` and the response have finite second moments and
`E[(r - w(C) ⬝ ξ₀)² | C] = σ²`, then `E[(r - d ⬝ ξ₀)² d dᵀ] = σ² E[d dᵀ]`. -/
theorem residualMeat_eq_smul_designGram (hC : Measurable C)
    (hw : ∀ j, Measurable fun c => w c j) (hd2 : ∀ j, MemLp (fun o => w (C o) j) 2 ν)
    (hr2 : MemLp r 2 ν) (hde : ∀ j, MemLp (fun o => w (C o) j * (r o - w (C o) ⬝ᵥ ξ₀)) 2 ν)
    {σ2 : ℝ} (hvar : ν[fun o => (r o - w (C o) ⬝ᵥ ξ₀) ^ 2 | MeasurableSpace.comap C inferInstance]
      =ᵐ[ν] fun _ => σ2) :
    residualMeat ν (fun o => w (C o)) r ξ₀ = σ2 • designGram ν fun o => w (C o) := by
  ext j k
  simp only [residualMeat, designGram, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hm := hC.comap_le
  have hz : StronglyMeasurable[MeasurableSpace.comap C inferInstance]
      fun o => w (C o) j * w (C o) k :=
    (((hw j).mul (hw k)).comp (comap_measurable C)).stronglyMeasurable
  have hprod : Integrable (fun o => w (C o) j * w (C o) k * (r o - w (C o) ⬝ᵥ ξ₀) ^ 2) ν :=
    ((hde j).integrable_mul (hde k)).congr (ae_of_all _ fun o => by simp only [Pi.mul_apply]; ring)
  have he2 : Integrable (fun o => (r o - w (C o) ⬝ᵥ ξ₀) ^ 2) ν :=
    (memLp_response_sub_dotProduct hd2 hr2).integrable_sq
  have h1 := condExp_mul_of_stronglyMeasurable_left hz hprod he2
  calc ∫ o, (r o - w (C o) ⬝ᵥ ξ₀) ^ 2 * (w (C o) j * w (C o) k) ∂ν
      = ∫ o, w (C o) j * w (C o) k * (r o - w (C o) ⬝ᵥ ξ₀) ^ 2 ∂ν :=
        integral_congr_ae (ae_of_all _ fun o => by ring)
    _ = ∫ o, ν[(fun o => w (C o) j * w (C o) k) * fun o => (r o - w (C o) ⬝ᵥ ξ₀) ^ 2 |
          MeasurableSpace.comap C inferInstance] o ∂ν := (integral_condExp hm).symm
    _ = ∫ o, w (C o) j * w (C o) k * σ2 ∂ν :=
        integral_congr_ae (h1.trans (EventuallyEq.mul (ae_eq_refl _) hvar))
    _ = σ2 * ∫ o, w (C o) j * w (C o) k ∂ν := by rw [integral_mul_const]; ring

/-- **The sandwich of a correct homoscedastic model** is `σ² E[d dᵀ]⁻¹`. -/
theorem leastSquaresSandwich_eq_smul_inv (hC : Measurable C)
    (hw : ∀ j, Measurable fun c => w c j) (hd2 : ∀ j, MemLp (fun o => w (C o) j) 2 ν)
    (hr2 : MemLp r 2 ν) (hG : (designGram ν fun o => w (C o)).det ≠ 0)
    (hreg : ν[r | MeasurableSpace.comap C inferInstance] =ᵐ[ν] fun o => w (C o) ⬝ᵥ ξ₀)
    (hde : ∀ j, MemLp (fun o => w (C o) j * (r o - w (C o) ⬝ᵥ ξ₀)) 2 ν)
    {σ2 : ℝ} (hvar : ν[fun o => (r o - w (C o) ⬝ᵥ ξ₀) ^ 2 | MeasurableSpace.comap C inferInstance]
      =ᵐ[ν] fun _ => σ2) :
    leastSquaresSandwich ν (fun o => w (C o)) r = σ2 • (designGram ν fun o => w (C o))⁻¹ := by
  rw [leastSquaresSandwich, projectionCoef_eq_of_condExp hC hw hd2 hr2 hG hreg,
    residualMeat_eq_smul_designGram hC hw hd2 hr2 hde hvar, Matrix.mul_smul, Matrix.smul_mul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hG), Matrix.one_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → 𝒪}

/-- **Asymptotic normality of least squares under a correct homoscedastic model.** For an i.i.d.
sample with law `ν` of one record, a design `w(C)` of a measurable conditioning variable `C`
with finite second moments and a positive definite second moment `A`, a measurable response with
finite second moments, a correct linear regression `E[r | C] = w(C) ⬝ ξ₀`, a constant conditional
residual second moment `E[(r - w(C) ⬝ ξ₀)² | C] = σ²`, and a square integrable weighted design
`w(C) (r - w(C) ⬝ ξ₀)`, the fit satisfies `√n (β̂_n - ξ₀) ⇒ N(0, σ² A⁻¹)`. -/
theorem tendstoInDistribution_leastSquaresFit_homoscedastic (hO : IsIIDSample O P)
    (hν : P.map (O 0) = ν) (hC : Measurable C) (hw : ∀ j, Measurable fun c => w c j)
    (hr : Measurable r) (hd2 : ∀ j, MemLp (fun o => w (C o) j) 2 ν) (hr2 : MemLp r 2 ν)
    (hG : (designGram ν fun o => w (C o)).PosDef)
    (hreg : ν[r | MeasurableSpace.comap C inferInstance] =ᵐ[ν] fun o => w (C o) ⬝ᵥ ξ₀)
    (hde : ∀ j, MemLp (fun o => w (C o) j * (r o - w (C o) ⬝ᵥ ξ₀)) 2 ν)
    {σ2 : ℝ} (hvar : ν[fun o => (r o - w (C o) ⬝ᵥ ξ₀) ^ 2 | MeasurableSpace.comap C inferInstance]
      =ᵐ[ν] fun _ => σ2)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ κ}
    (hY : HasLaw Y (multivariateGaussian 0 (σ2 • (designGram ν fun o => w (C o))⁻¹)) P') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      (WithLp.toLp 2 (leastSquaresFit (fun o => w (C o)) r O n ω) - WithLp.toLp 2 ξ₀ :
        EuclideanSpace ℝ κ)) atTop Y (fun _ => P) P' := by
  subst hν
  have hβ := projectionCoef_eq_of_condExp hC hw hd2 hr2 hG.det_pos.ne' hreg
  have hV := leastSquaresSandwich_eq_smul_inv hC hw hd2 hr2 hG.det_pos.ne' hreg hde hvar
  have h := tendstoInDistribution_leastSquaresFit (d := fun o => w (C o)) hO
    (fun j => (hw j).comp hC) hr hd2 hG
    (by rw [hβ]; exact hde) (Y := Y) (by rw [hV]; exact hY)
  rwa [hβ] at h

end PopulationAdjustment

end CausalInference
