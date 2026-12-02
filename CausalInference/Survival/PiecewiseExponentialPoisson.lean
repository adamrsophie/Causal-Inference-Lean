/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Survival.PiecewiseExponential
public import CausalInference.Estimation.GeneralizedLinearModelConcave
public import CausalInference.Estimation.ExponentialDispersionInstancesCount
public import CausalInference.StructuralNested.GTestsCensored
public import CausalInference.NetworkMetaRegression.UnanchoredSurvivalLikelihood

/-!
# The piecewise exponential model as Poisson regression

The censored likelihood of the piecewise exponential model,
`∏_k lam_k ^ D_k exp(-lam_k E_k)` (`PiecewiseExponential.prod_censoredContribution_step`),
is, up to a factor free of the rates, the likelihood of independent Poisson counts `D_k` with
means `E_k lam_k` (Holford 1980; Laird and Olivier 1981). The counts need not be Poisson: only
the likelihoods are proportional.

## Main definitions

* `poissonLik μ d = μ^d exp(-μ) / d!`.
* `pwLik lam D E = ∏_k lam_k ^ D_k exp(-lam_k E_k)` and its logarithm `pwLogLik`.
* `profileLogLik`, `breslowLogPL`: the profile log likelihood of the proportional hazards
  piecewise exponential model and the Breslow form of the partial likelihood.
* `coxLogPL E C β`: the two sample partial log likelihood in Breslow's form.

## Main results

* `prod_poissonLik`: **the likelihood identity.**
  `∏_k Pois(D_k; E_k lam_k) = pwLik lam D E · ∏_k E_k ^ D_k / D_k!`;
  `log_prod_poissonLik_sub`: on the log scale the difference is `∑_k (D_k log E_k - log D_k!)`,
  free of the rates. `prod_poissonLik_subject`: per subject (Crowther et al., Equation (2)) the
  factor is `∏ e_ik ^ d_ik`, positive because an event in interval `k` has `e_ik > 0`.
* `isMaxOn_poisson_iff`: hence the two likelihoods have the same maximizers on every set.
* `pwLogLik_le`, `pwLogLik_eq_max_iff`: **the estimate is events over person time.** With
  `D > 0` and `E > 0` the interval term `D log x - E x` has the unique maximizer `x = D / E`.
  `exists_max_iff`: a maximizer over `x > 0` exists iff `D > 0 ∧ E > 0` or `D = E = 0`.
  `not_isMaxOn_of_no_events`: an interval with person time and no events leaves the full
  likelihood without a maximizer (the nuisance estimates noted by Crowther et al.).
* `poissonOffsetLogLik_eq`: the Poisson log likelihood with log link and offset `log e` is
  `GLM.logLik exp id X e (d / e) 1` plus `∑ (d log e - log d!)`; `isMaxOn_poissonOffset_iff`
  and `eq_of_poissonOffset_score`: its maximizers are the solutions of the score equations
  `Xᵀ (d - e exp(X β)) = 0`, and they are unique under a full rank design.
* `profileLogLik_isMaxOn`: for fixed `β` the rates `D_k / S_k(β)` maximize; their value is
  `profileLogLik`. `profileLogLik_eq_breslow`: **profile likelihood and Breslow.** If every
  subject at risk in interval `k` is exposed for its full width `Δ_k` (`e_ik = Δ_k r_ik`, which
  holds when the cut points are the distinct event times and censoring happens at cut points),
  then `profileLogLik β = breslowLogPL β + ∑_k (D_k log D_k - D_k - D_k log Δ_k)`. With one event
  per interval this is the Cox partial likelihood. The hypothesis cannot be dropped:
  `PiecewiseExponentialExamples` gives a sample with a subject censored inside an interval for
  which the difference depends on `β`.
* `stratified_profileLogLik_eq_breslow`: with trial stratified baselines (Crowther et al.,
  Models B and D) the profile is the stratified Breslow partial likelihood plus a constant.
* `poissonKernel_collapse`: collapsing rows with the same covariate pattern leaves the Poisson
  log likelihood kernel unchanged.
* `hasDerivAt_coxLogPL`: **the score test at `β = 0` is the log rank statistic**: the derivative
  at `0` of the two sample partial log likelihood is `GTest.logRankC` (Cox 1972, Section 7).
* `integrand_first_failure`: Cox's conditional probability argument. For proportional hazards
  `r_j h₀`, `f_i ∏_{j ≠ i} S_j = (r_i / R) · phDensity h₀ R` pointwise with `R = ∑_j r_j`;
  `integral_first_failure`: the integral is `r_i / R`.

## References

* T. R. Holford, *The analysis of rates and of survivorship using log-linear models*,
  Biometrics 36 (1980).
* N. Laird, D. Olivier, *Covariance analysis of censored survival data using log-linear
  analysis techniques*, Journal of the American Statistical Association 76 (1981).
* N. Breslow, *Covariance analysis of censored survival data*, Biometrics 30 (1974).
* D. R. Cox, *Regression models and life-tables*, Journal of the Royal Statistical Society B 34
  (1972), Sections 4 to 7.
* M. J. Crowther, R. D. Riley, J. A. Staessen, J. Wang, F. Gueyffier, P. C. Lambert,
  *Individual patient data meta-analysis of survival data using Poisson regression models*,
  BMC Medical Research Methodology 12 (2012).
-/

@[expose] public section

open Finset Set Function MeasureTheory Filter Topology Real

namespace CausalInference

namespace Survival

namespace PiecewisePoisson

/-- The Poisson probability of `d` with mean `μ`. -/
noncomputable def poissonLik (μ : ℝ) (d : ℕ) : ℝ := μ ^ d * exp (-μ) / d.factorial

/-- The piecewise exponential likelihood `∏_k lam_k ^ D_k exp(-lam_k E_k)`. -/
noncomputable def pwLik {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (D : ι → ℕ) (E : ι → ℝ) : ℝ :=
  ∏ k ∈ s, lam k ^ D k * exp (-(lam k * E k))

/-- **The likelihood identity.** Poisson counts `D_k` with means `E_k lam_k` have likelihood
`pwLik lam D E · ∏_k E_k ^ D_k / D_k!`. -/
theorem prod_poissonLik {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (D : ι → ℕ) (E : ι → ℝ) :
    ∏ k ∈ s, poissonLik (E k * lam k) (D k) =
      pwLik s lam D E * ∏ k ∈ s, E k ^ D k / (D k).factorial := by
  rw [pwLik, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [poissonLik, mul_pow, mul_comm (E k) (lam k)]
  ring

/-- **The log likelihood difference.** With positive rates and person times,
`log ∏ Pois(D_k; E_k lam_k) - log pwLik = ∑_k (D_k log E_k - log D_k!)`, free of the rates. -/
theorem log_prod_poissonLik_sub {ι : Type*} (s : Finset ι) {lam : ι → ℝ} (D : ι → ℕ)
    {E : ι → ℝ} (hlam : ∀ k ∈ s, 0 < lam k) (hE : ∀ k ∈ s, 0 < E k) :
    log (∏ k ∈ s, poissonLik (E k * lam k) (D k)) - log (pwLik s lam D E) =
      ∑ k ∈ s, (D k * log (E k) - log (D k).factorial) := by
  have hpw : 0 < pwLik s lam D E :=
    Finset.prod_pos fun k hk => mul_pos (pow_pos (hlam k hk) _) (exp_pos _)
  have hc : ∀ k ∈ s, 0 < E k ^ D k / ((D k).factorial : ℝ) := fun k hk =>
    div_pos (pow_pos (hE k hk) _) (by exact_mod_cast Nat.factorial_pos _)
  rw [prod_poissonLik, log_mul hpw.ne' (Finset.prod_pos hc).ne', add_sub_cancel_left,
    log_prod (fun k hk => (hc k hk).ne')]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [log_div (pow_pos (hE k hk) _).ne' (by exact_mod_cast (Nat.factorial_pos _).ne'),
    log_pow]

/-- **The same maximizers.** If one likelihood is a positive multiple of the other, with the
factor free of the parameter, the maximizers on any set coincide. -/
theorem isMaxOn_poisson_iff {α : Type*} {L P : α → ℝ} {C : ℝ} (hC : 0 < C)
    (hP : ∀ a, P a = L a * C) (A : Set α) (a : α) : IsMaxOn P A a ↔ IsMaxOn L A a := by
  simp only [IsMaxOn, IsMaxFilter, eventually_principal, hP]
  exact forall₂_congr fun b _ => mul_le_mul_iff_left₀ hC

open PiecewiseExponential in
/-- **Per subject Poisson terms** (Crowther et al., Equation (2)): `∏_i ∏_k Pois(d_ik; e_ik lam_k)`
is the censored likelihood times `∏_i ∏_k e_ik ^ d_ik`, and that factor is positive for
positive observed times. -/
theorem prod_poissonLik_subject {c : ℕ → ℝ} {K n : ℕ} (hc : IsCutPoints c) (hK : 0 < K)
    (lam : ℕ → ℝ) (obs : Fin n → ℝ × Bool) (hobs : ∀ i, 0 < (obs i).1) :
    ∏ i, ∏ k ∈ range K, poissonLik (expo c K k (obs i).1 * lam k)
        (eventCount c K k (obs i).1 (obs i).2) =
      (∏ i, NetworkMetaRegression.censoredContribution (stepDensity c K lam)
          (fun s => exp (-stepCumHazard c K lam s)) (obs i).1 (obs i).2) *
        ∏ i, ∏ k ∈ range K, expo c K k (obs i).1 ^ eventCount c K k (obs i).1 (obs i).2 ∧
      0 < ∏ i, ∏ k ∈ range K, expo c K k (obs i).1 ^ eventCount c K k (obs i).1 (obs i).2 := by
  classical
  have hd : ∀ i k, eventCount c K k (obs i).1 (obs i).2 ≤ 1 := fun i k => by
    unfold eventCount; split_ifs <;> simp
  refine ⟨?_, Finset.prod_pos fun i _ => Finset.prod_pos fun k _ => ?_⟩
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [censoredContribution_step hc hK lam (hobs i), prod_poissonLik, pwLik]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hd i k) with h | h <;> simp [h]
  · unfold eventCount
    split_ifs with h
    · rw [pow_one, expo_of_mem h.2]; exact sub_pos.2 (mem_intervalSet.1 h.2).1
    · simp

/-! ### The estimate: events over person time -/

/-- The log likelihood of one interval, `D log x - E x`. -/
noncomputable def pwLogLik (D E x : ℝ) : ℝ := D * log x - E * x

/-- **Events over person time maximize.** For `D > 0`, `E > 0`, `x > 0`:
`D log x - E x ≤ D log(D / E) - D`. -/
theorem pwLogLik_le {D E x : ℝ} (hD : 0 < D) (hE : 0 < E) (hx : 0 < x) :
    pwLogLik D E x ≤ pwLogLik D E (D / E) := by
  unfold pwLogLik
  have h := log_le_sub_one_of_pos (show 0 < x * E / D by positivity)
  rw [log_div (by positivity) hD.ne', log_mul hx.ne' hE.ne'] at h
  have hED : E * (D / E) = D := by field_simp
  rw [log_div hD.ne' hE.ne', hED]
  have : D * (log x + log E - log D) ≤ D * (x * E / D - 1) :=
    mul_le_mul_of_nonneg_left h hD.le
  have hxD : D * (x * E / D - 1) = x * E - D := by field_simp
  rw [hxD, mul_sub, mul_add] at this
  linarith

/-- **The maximizer is unique**: equality holds only at `x = D / E`. -/
theorem pwLogLik_eq_max_iff {D E x : ℝ} (hD : 0 < D) (hE : 0 < E) (hx : 0 < x) :
    pwLogLik D E x = pwLogLik D E (D / E) ↔ x = D / E := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  by_contra hne
  have hne' : x * E / D ≠ 1 := by
    intro h1; apply hne; field_simp; linarith [(div_eq_one_iff_eq hD.ne').1 h1]
  have hlt := log_lt_sub_one_of_pos (show 0 < x * E / D by positivity) hne'
  rw [log_div (by positivity) hD.ne', log_mul hx.ne' hE.ne'] at hlt
  unfold pwLogLik at h
  have hED : E * (D / E) = D := by field_simp
  rw [log_div hD.ne' hE.ne', hED] at h
  have : D * (log x + log E - log D) < D * (x * E / D - 1) := mul_lt_mul_of_pos_left hlt hD
  have hxD : D * (x * E / D - 1) = x * E - D := by field_simp
  rw [hxD, mul_sub, mul_add] at this
  linarith

/-- **Exact existence conditions.** For `D, E ≥ 0`, the interval term `D log x - E x` has a
maximizer over `x > 0` iff `D > 0 ∧ E > 0` or `D = E = 0`. -/
theorem exists_max_iff {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) :
    (∃ x, 0 < x ∧ ∀ y, 0 < y → pwLogLik D E y ≤ pwLogLik D E x) ↔
      (0 < D ∧ 0 < E) ∨ (D = 0 ∧ E = 0) := by
  constructor
  · rintro ⟨x, hx, hmax⟩
    rcases hD.eq_or_lt with hD0 | hDp
    · rcases hE.eq_or_lt with hE0 | hEp
      · exact Or.inr ⟨hD0.symm, hE0.symm⟩
      · exfalso
        have := hmax (x / 2) (by positivity)
        simp only [pwLogLik, ← hD0, zero_mul, zero_sub, neg_le_neg_iff] at this
        nlinarith
    · rcases hE.eq_or_lt with hE0 | hEp
      · exfalso
        have := hmax (2 * x) (by positivity)
        simp only [pwLogLik, ← hE0, zero_mul, sub_zero] at this
        rw [log_mul two_ne_zero hx.ne'] at this
        nlinarith [log_pos one_lt_two]
      · exact Or.inl ⟨hDp, hEp⟩
  · rintro (⟨hDp, hEp⟩ | ⟨rfl, rfl⟩)
    · exact ⟨D / E, by positivity, fun y hy => pwLogLik_le hDp hEp hy⟩
    · exact ⟨1, one_pos, fun y _ => by simp [pwLogLik]⟩

/-- **No events, no maximizer.** If interval `k` has person time `E k > 0` and no events, the
full log likelihood `∑_j (D_j log lam_j - E_j lam_j)` has no maximizer over positive rates. -/
theorem not_isMaxOn_of_no_events {ι : Type*} (s : Finset ι) (D E : ι → ℝ)
    {k : ι} (hk : k ∈ s) (hD : D k = 0) (hE : 0 < E k) (lam : ι → ℝ) (hlam : ∀ j, 0 < lam j) :
    ¬ ∀ lam' : ι → ℝ, (∀ j, 0 < lam' j) →
      ∑ j ∈ s, pwLogLik (D j) (E j) (lam' j) ≤ ∑ j ∈ s, pwLogLik (D j) (E j) (lam j) := by
  classical
  intro hmax
  have h := hmax (Function.update lam k (lam k / 2)) fun j => by
    rcases eq_or_ne j k with rfl | hj
    · simp; linarith [hlam j]
    · simp [hj, hlam j]
  rw [← Finset.add_sum_erase s (fun j => pwLogLik (D j) (E j) (update lam k (lam k / 2) j)) hk,
    ← Finset.add_sum_erase s (fun j => pwLogLik (D j) (E j) (lam j)) hk] at h
  have hrest : ∑ j ∈ s.erase k, pwLogLik (D j) (E j) (update lam k (lam k / 2) j) =
      ∑ j ∈ s.erase k, pwLogLik (D j) (E j) (lam j) :=
    Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, update_self] at h
  simp only [pwLogLik, hD, zero_mul, zero_sub] at h
  nlinarith [mul_pos hE (hlam k)]

/-! ### The log linear model: Poisson regression with an offset -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open Matrix

/-- The Poisson log likelihood with log link and offset `log e`: means `e_i exp((X β)_i)`. -/
noncomputable def poissonOffsetLogLik (X : Matrix ι κ ℝ) (d : ι → ℕ) (e : ι → ℝ) (β : κ → ℝ) :
    ℝ :=
  ∑ i, log (poissonLik (e i * exp ((X *ᵥ β) i)) (d i))

/-- **The offset model is a weighted canonical Poisson GLM.** With positive person times,
the Poisson log likelihood with offset `log e` is `GLM.logLik exp id X e (d / e) 1` plus
`∑_i (d_i log e_i - log d_i!)`, a term free of `β`. -/
theorem poissonOffsetLogLik_eq (X : Matrix ι κ ℝ) (d : ι → ℕ) {e : ι → ℝ}
    (he : ∀ i, 0 < e i) (β : κ → ℝ) :
    poissonOffsetLogLik X d e β =
      GLM.logLik exp id X e (fun i => d i / e i) 1 β +
        ∑ i, (d i * log (e i) - log (d i).factorial) := by
  unfold poissonOffsetLogLik GLM.logLik
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hμ : 0 < e i * exp ((X *ᵥ β) i) := mul_pos (he i) (exp_pos _)
  rw [poissonLik, log_div (mul_pos (pow_pos hμ _) (exp_pos _)).ne'
      (by exact_mod_cast (Nat.factorial_pos _).ne'),
    log_mul (pow_pos hμ _).ne' (exp_pos _).ne', log_pow, log_exp,
    log_mul (he i).ne' (exp_pos _).ne', log_exp, id]
  have := (he i).ne'
  field_simp
  ring

/-- **The score equations of the offset model**: `β'` maximizes the Poisson log likelihood with
offset `log e` iff `Xᵀ (d - e exp(X β')) = 0`. -/
theorem isMaxOn_poissonOffset_iff (X : Matrix ι κ ℝ) (d : ι → ℕ) {e : ι → ℝ}
    (he : ∀ i, 0 < e i) (β' : κ → ℝ) :
    IsMaxOn (poissonOffsetLogLik X d e) univ β' ↔
      Xᵀ *ᵥ (fun i => d i - e i * exp ((X *ᵥ β') i)) = 0 := by
  have hadm : GLM.admissible X univ = univ := by ext β; simp [GLM.admissible]
  have hscore : (fun i => e i * ((fun i => (d i : ℝ) / e i) i - deriv exp ((X *ᵥ β') i))) =
      fun i => d i - e i * exp ((X *ᵥ β') i) := by
    funext i; rw [Real.deriv_exp]; have := (he i).ne'; field_simp
  rw [← hscore, ← GLM.isMaxOn_iff_score_eq_zero ExpDispersion.isCumulantFunction_poisson X
    (fun i => (he i).le) _ one_pos (by simp [GLM.admissible]), hadm]
  simp only [IsMaxOn, IsMaxFilter, eventually_principal, Set.mem_univ, true_implies,
    poissonOffsetLogLik_eq X d he, add_le_add_iff_right]

/-- **Uniqueness** under a full rank design. -/
theorem eq_of_poissonOffset_score {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (d : ι → ℕ) {e : ι → ℝ} (he : ∀ i, 0 < e i) {β₁ β₂ : κ → ℝ}
    (h₁ : Xᵀ *ᵥ (fun i => d i - e i * exp ((X *ᵥ β₁) i)) = 0)
    (h₂ : Xᵀ *ᵥ (fun i => d i - e i * exp ((X *ᵥ β₂) i)) = 0) : β₁ = β₂ := by
  have hs : ∀ β : κ → ℝ, (fun i => e i * ((fun i => (d i : ℝ) / e i) i - deriv exp ((X *ᵥ β) i)))
      = fun i => d i - e i * exp ((X *ᵥ β) i) := fun β => by
    funext i; rw [Real.deriv_exp]; have := (he i).ne'; field_simp
  exact GLM.eq_of_score_eq_zero ExpDispersion.isCumulantFunction_poisson hX he _
    (by simp [GLM.admissible]) (by simp [GLM.admissible]) (by rw [hs]; exact h₁)
    (by rw [hs]; exact h₂)

/-! ### The profile likelihood and Breslow's partial likelihood -/

variable {n m : ℕ}

/-- `S_k(β) = ∑_i e_ik exp(β z_i)`. -/
noncomputable def riskSum (e : Fin n → Fin m → ℝ) (z : Fin n → ℝ) (β : ℝ) (k : Fin m) : ℝ :=
  ∑ i, e i k * exp (β * z i)

/-- The log likelihood of the proportional hazards piecewise exponential model with rates
`lam_k exp(β z_i)`: `∑_k (D_k log lam_k - lam_k S_k(β)) + β ∑_{i,k} d_ik z_i`. -/
noncomputable def phLogLik (d e : Fin n → Fin m → ℝ) (z : Fin n → ℝ) (β : ℝ) (lam : Fin m → ℝ) :
    ℝ :=
  ∑ k, pwLogLik (∑ i, d i k) (riskSum e z β k) (lam k) + β * ∑ i, ∑ k, d i k * z i

/-- The per subject form: `∑_i ∑_k (d_ik log(lam_k e^{β z_i}) - lam_k e^{β z_i} e_ik)`. -/
theorem phLogLik_eq_sum (d e : Fin n → Fin m → ℝ) (z : Fin n → ℝ) (β : ℝ) {lam : Fin m → ℝ}
    (hlam : ∀ k, 0 < lam k) :
    phLogLik d e z β lam =
      ∑ i, ∑ k, (d i k * log (lam k * exp (β * z i)) - lam k * exp (β * z i) * e i k) := by
  unfold phLogLik pwLogLik riskSum
  conv_rhs => rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [log_mul (hlam k).ne' (exp_pos _).ne', log_exp]
  ring

/-- The profile log likelihood `∑_k (D_k log(D_k / S_k(β)) - D_k) + β ∑ d z`. -/
noncomputable def profileLogLik (d e : Fin n → Fin m → ℝ) (z : Fin n → ℝ) (β : ℝ) : ℝ :=
  phLogLik d e z β fun k => (∑ i, d i k) / riskSum e z β k

/-- **Profiling out the rates.** For fixed `β`, with `D_k > 0` and `S_k(β) > 0`, the rates
`D_k / S_k(β)` maximize `phLogLik` over positive rates; the maximum is `profileLogLik β`. -/
theorem profileLogLik_isMaxOn (d e : Fin n → Fin m → ℝ) (z : Fin n → ℝ) (β : ℝ)
    (hD : ∀ k, 0 < ∑ i, d i k) (hS : ∀ k, 0 < riskSum e z β k) {lam : Fin m → ℝ}
    (hlam : ∀ k, 0 < lam k) : phLogLik d e z β lam ≤ profileLogLik d e z β := by
  unfold profileLogLik phLogLik
  exact add_le_add_left (Finset.sum_le_sum fun k _ => pwLogLik_le (hD k) (hS k) (hlam k)) _

/-- The Breslow form of the log partial likelihood with at-risk indicators `r`:
`∑_k (β ∑_i d_ik z_i - D_k log ∑_i r_ik exp(β z_i))`. -/
noncomputable def breslowLogPL (d r : Fin n → Fin m → ℝ) (z : Fin n → ℝ) (β : ℝ) : ℝ :=
  ∑ k, (β * ∑ i, d i k * z i - (∑ i, d i k) * log (∑ i, r i k * exp (β * z i)))

/-- **Profile likelihood equals Breslow.** If the person time is the interval width for every
subject at risk (`e_ik = Δ_k r_ik`, `Δ_k > 0`), with `r ≥ 0`, someone at risk in every interval
and `D_k > 0`, then the profile log likelihood is Breslow's log partial likelihood plus
`∑_k (D_k log D_k - D_k - D_k log Δ_k)`, a term free of `β`. -/
theorem profileLogLik_eq_breslow (d r : Fin n → Fin m → ℝ) (z : Fin n → ℝ) (Δ : Fin m → ℝ)
    (hΔ : ∀ k, 0 < Δ k) (hr : ∀ i k, 0 ≤ r i k) (hrk : ∀ k, ∃ i, 0 < r i k)
    (hD : ∀ k, 0 < ∑ i, d i k) (β : ℝ) :
    profileLogLik d (fun i k => Δ k * r i k) z β =
      breslowLogPL d r z β +
        ∑ k, ((∑ i, d i k) * log (∑ i, d i k) - ∑ i, d i k - (∑ i, d i k) * log (Δ k)) := by
  have hR : ∀ k, 0 < ∑ i, r i k * exp (β * z i) := fun k => by
    obtain ⟨i, hi⟩ := hrk k
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hr j k) (exp_pos _).le)
      ⟨i, mem_univ _, mul_pos hi (exp_pos _)⟩
  have hS : ∀ k, riskSum (fun i k => Δ k * r i k) z β k = Δ k * ∑ i, r i k * exp (β * z i) :=
    fun k => by simp only [riskSum, Finset.mul_sum, mul_assoc]
  unfold profileLogLik phLogLik breslowLogPL pwLogLik
  simp only [hS]
  rw [← Finset.sum_add_distrib, Finset.sum_comm (f := fun i k => d i k * z i), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcancel : Δ k * (∑ i, r i k * exp (β * z i)) *
      ((∑ i, d i k) / (Δ k * ∑ i, r i k * exp (β * z i))) = ∑ i, d i k := by
    rw [mul_div_assoc', mul_div_cancel_left₀ _ (mul_pos (hΔ k) (hR k)).ne']
  rw [log_div (hD k).ne' (mul_pos (hΔ k) (hR k)).ne', log_mul (hΔ k).ne' (hR k).ne',
    hcancel]
  ring

/-- **Trial stratified baselines** (Crowther et al., Models B and D, Equation (8)). With a
separate step baseline in each trial `j` and a common log hazard ratio `β`, profiling out every
baseline rate gives the sum over trials of the Breslow log partial likelihoods, the stratified
Cox model, plus a term free of `β`. So the common effect of the stratified Poisson model is
the maximizer of the stratified Breslow partial likelihood. -/
theorem stratified_profileLogLik_eq_breslow {J : Type*} (T : Finset J)
    (d r : J → Fin n → Fin m → ℝ) (z : J → Fin n → ℝ) (Δ : J → Fin m → ℝ)
    (hΔ : ∀ j k, 0 < Δ j k) (hr : ∀ j i k, 0 ≤ r j i k) (hrk : ∀ j k, ∃ i, 0 < r j i k)
    (hD : ∀ j k, 0 < ∑ i, d j i k) (β : ℝ) :
    ∑ j ∈ T, profileLogLik (d j) (fun i k => Δ j k * r j i k) (z j) β =
      ∑ j ∈ T, breslowLogPL (d j) (r j) (z j) β +
        ∑ j ∈ T, ∑ k, ((∑ i, d j i k) * log (∑ i, d j i k) - ∑ i, d j i k -
          (∑ i, d j i k) * log (Δ j k)) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    profileLogLik_eq_breslow (d j) (r j) (z j) (Δ j) (hΔ j) (hr j) (hrk j) (hD j) β

/-- **Collapsing over covariate patterns** (Crowther et al., Section "Model fitting"). When the
linear predictor of row `i` depends only on its pattern `g i`, the Poisson log likelihood kernel
`∑_i (d_i η_{g i} - e_i exp η_{g i})` equals the kernel of the collapsed data, with the totals
`D_p = ∑_{g i = p} d_i` and `E_p = ∑_{g i = p} e_i`; so both fits have the same estimates. -/
theorem poissonKernel_collapse {ι P : Type*} [Fintype ι] [Fintype P] [DecidableEq P]
    (g : ι → P) (η : P → ℝ) (d e : ι → ℝ) :
    ∑ i, (d i * η (g i) - e i * exp (η (g i))) =
      ∑ p, ((∑ i with g i = p, d i) * η p - (∑ i with g i = p, e i) * exp (η p)) := by
  rw [← Finset.sum_fiberwise Finset.univ g]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

/-! ### The score at zero is the log rank statistic -/

open StructuralNested.GTest

/-- The two sample partial log likelihood in Breslow's form, `β` the log hazard ratio of the
sample `E` against `C`: `∑_t (β d_E(t) - d(t) log(n_E(t) e^β + n_C(t)))` over the distinct
observed times. -/
noncomputable def coxLogPL {a b : ℕ} (E : Fin a → ℝ × Bool) (C : Fin b → ℝ × Bool) (β : ℝ) :
    ℝ :=
  ∑ t ∈ eventTimes (times E) (times C), ((deathsC E t : ℝ) * β -
    ((deathsC E t : ℝ) + deathsC C t) * log (atRiskC E t * exp β + atRiskC C t))

theorem atRiskC_add_pos {a b : ℕ} (E : Fin a → ℝ × Bool) (C : Fin b → ℝ × Bool) {t : ℝ}
    (ht : t ∈ eventTimes (times E) (times C)) : (0 : ℝ) < atRiskC E t + atRiskC C t := by
  classical
  unfold eventTimes at ht
  rcases Finset.mem_union.1 ht with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
  · have : 0 < atRiskC E (times E i) :=
      Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl _⟩⟩
    positivity
  · have : 0 < atRiskC C (times C i) :=
      Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl _⟩⟩
    positivity

/-- **Cox's score test is the log rank test.** The derivative at `β = 0` of the two sample
partial log likelihood is the log rank statistic `GTest.logRankC E C`, observed minus expected
events in `E` summed over the observed times. -/
theorem hasDerivAt_coxLogPL {a b : ℕ} (E : Fin a → ℝ × Bool) (C : Fin b → ℝ × Bool) :
    HasDerivAt (coxLogPL E C) (logRankC E C) 0 := by
  unfold coxLogPL logRankC weightedLogRankC
  refine HasDerivAt.fun_sum fun t ht => ?_
  have hpos := atRiskC_add_pos E C ht
  have h1 : HasDerivAt (fun β => (atRiskC E t : ℝ) * exp β + atRiskC C t)
      ((atRiskC E t : ℝ) * exp 0) 0 :=
    (((hasDerivAt_exp 0).const_mul _).add_const _)
  have h2 := h1.log (by simpa using hpos.ne')
  have h3 := ((hasDerivAt_id (0 : ℝ)).const_mul (deathsC E t : ℝ)).sub
    (h2.const_mul ((deathsC E t : ℝ) + deathsC C t))
  convert h3 using 1
  · funext β; simp
  · simp only [oeC, Real.exp_zero, mul_one, one_mul]
    ring

/-! ### Cox's conditional probability argument -/

open ContinuousTime NetworkMetaRegression in
/-- **The integrand of "subject `i` fails first".** With hazards `r_j h₀` and `R = ∑_j r_j`,
`r_i h₀(t) exp(-r_i H₀(t)) ∏_{j ≠ i} exp(-r_j H₀(t)) = (r_i / R) · phDensity h₀ R t` for
`t > 0`. -/
theorem integrand_first_failure {ι : Type*} [DecidableEq ι] (s : Finset ι) (h₀ : ℝ → ℝ)
    (r : ι → ℝ) {i : ι} (hi : i ∈ s) (hR : 0 < ∑ j ∈ s, r j) {t : ℝ} (ht : 0 < t) :
    r i * h₀ t * exp (-(r i * cumHazard h₀ t)) *
        ∏ j ∈ s.erase i, exp (-(r j * cumHazard h₀ t)) =
      r i / (∑ j ∈ s, r j) * phDensity h₀ (∑ j ∈ s, r j) t := by
  have hsum : ∑ j ∈ s, r j = r i + ∑ j ∈ s.erase i, r j := (Finset.add_sum_erase s r hi).symm
  simp only [NetworkMetaRegression.phDensity, ht, ↓reduceIte]
  rw [← exp_sum]
  have hexp : exp (-(r i * cumHazard h₀ t)) * exp (∑ j ∈ s.erase i, -(r j * cumHazard h₀ t)) =
      exp (-((∑ j ∈ s, r j) * cumHazard h₀ t)) := by
    rw [← exp_add, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum]
    ring_nf
  rw [mul_assoc (r i * h₀ t), hexp]
  field_simp

open ContinuousTime NetworkMetaRegression in
/-- **Cox's argument, integrated**: for a continuous baseline hazard, nonnegative on
`[0, ∞)`, with `H₀ → ∞`, positive relative hazards, `∫_{(0,∞)} f_i ∏_{j ≠ i} S_j = r_i / R`. -/
theorem integral_first_failure {ι : Type*} [DecidableEq ι] (s : Finset ι) {h₀ : ℝ → ℝ}
    (hcont : Continuous h₀) (hnn : ∀ u, 0 ≤ u → 0 ≤ h₀ u)
    (hH : Tendsto (cumHazard h₀) atTop atTop) (r : ι → ℝ) {i : ι} (hi : i ∈ s)
    (hR : 0 < ∑ j ∈ s, r j) :
    ∫ t in Ioi 0, r i * h₀ t * exp (-(r i * cumHazard h₀ t)) *
        ∏ j ∈ s.erase i, exp (-(r j * cumHazard h₀ t)) = r i / ∑ j ∈ s, r j := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht =>
    integrand_first_failure s h₀ r hi hR ht, integral_const_mul]
  have h1 : ∫ t in Ioi 0, phDensity h₀ (∑ j ∈ s, r j) t = 1 := by
    have hmass := phEventLaw_real_Ioi hcont hnn hH hR 0
    have hm : Measurable (phDensity h₀ (∑ j ∈ s, r j)) :=
      (measurable_phDensity_uncurry hcont).comp (measurable_const.prodMk measurable_id)
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (phDensity_nonneg hnn hR.le)) hm.aestronglyMeasurable,
      ← Function.comp_def ENNReal.ofReal, ← withDensity_apply _ measurableSet_Ioi]
    rw [measureReal_def] at hmass
    rw [show phEventLaw h₀ (∑ j ∈ s, r j) = volume.withDensity (ENNReal.ofReal ∘ phDensity h₀
      (∑ j ∈ s, r j)) from rfl] at hmass
    rw [hmass, max_self, (show cumHazard h₀ 0 = 0 by simp [cumHazard]), mul_zero, neg_zero,
      exp_zero]
  rw [h1, mul_one]

end PiecewisePoisson

end Survival

end CausalInference
