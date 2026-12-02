/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.GeneralizedLinearModelConcave
public import CausalInference.Estimation.MeasurableMaximizer
public import CausalInference.Estimation.Estimator

/-!
# The maximum likelihood fit of a canonical generalized linear model with random design

The data are i.i.d. records `q = (x, y)` with a covariate vector `x ∈ ℝ^κ` and a response
`y ∈ ℝ`. For a cumulant function `b` on the natural parameter set `Θ`
(`ExpDispersion.IsCumulantFunction Θ b`) the canonical generalized linear model has linear
predictor `η = x ⬝ β`, natural parameter `θ = η`, and per record log likelihood
`(y η - b(η)) / φ`. The dispersion `φ > 0` does not change the maximizer, so the criterion of
this file is the log likelihood at `φ = 1`.

**The natural parameter set.** `b` is only meaningful on `Θ`, which is a half line for the
gamma family. The fit is restricted to a compact set `K` of coefficients, and a record enters
the criterion only when its covariate is **admissible** for `K`: `x ⬝ β ∈ Θ` for every `β ∈ K`
(`admissibleCovariates K Θ`, an open set). Records with an inadmissible covariate contribute
zero (`fitTerm`). Under the hypotheses of the limit theorems almost every covariate is
admissible, so with probability one the criterion is the log likelihood of the sample
(`fitSum_eq_logLik`), the log likelihood `GLM.logLik` of the design `X` whose rows are the
covariates.

**The fit.** `canonicalFit b Θ K O n ω` is a maximizer over `K` of the criterion of the first
`n` records, chosen measurably in the data (`exists_measurable_forall_isMaxOn`): it is defined
on every sample, lies in `K`, maximizes the criterion (`canonicalFit_mem_isMaxOn`) and is almost
everywhere measurable (`aemeasurable_canonicalFit`).

**The population criterion and score.** `popCrit ν b β = ∫ (y x ⬝ β - b(x ⬝ β)) dν` and
`popScore ν b β = ∫ x (y - b'(x ⬝ β)) dν`.

## Main definitions

* `GLM.admissibleCovariates`, `GLM.fitTerm`, `GLM.fitSum`, `GLM.sampleDesign`,
  `GLM.sampleResponse`, `GLM.fitCoef`, `GLM.canonicalFit`, `GLM.popCrit`, `GLM.popScore`.

## Main results

* `isOpen_admissibleCovariates`, `measurable_fitTerm`, `continuousOn_fitTerm`.
* `fitCoef_spec`, `canonicalFit_mem_isMaxOn`, `aemeasurable_canonicalFit`,
  `canonicalFit_mem_isMaxOn`.
* `fitSum_eq_logLik`: on data with admissible covariates the criterion is `GLM.logLik`.
* `sampleMean_fitTerm_eq`: the criterion divided by `n` is a sample mean.

## References

* L. Fahrmeir and H. Kaufmann (1985), *Consistency and asymptotic normality of the maximum
  likelihood estimator in generalized linear models*, Annals of Statistics 13.
* P. McCullagh and J. A. Nelder (1989), *Generalized Linear Models*, 2nd edition.
-/

@[expose] public section

namespace CausalInference

namespace GLM

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix ExpDispersion

variable {κ : Type*} [Fintype κ]

/-! ### Admissible covariates -/

/-- The **admissible covariates** for a set `K` of coefficients: the `x` whose linear predictor
`x ⬝ β` lies in `Θ` for every `β ∈ K`. -/
def admissibleCovariates (K : Set (κ → ℝ)) (Θ : Set ℝ) : Set (κ → ℝ) :=
  {x | ∀ β ∈ K, x ⬝ᵥ β ∈ Θ}

theorem mem_admissibleCovariates {K : Set (κ → ℝ)} {Θ : Set ℝ} {x : κ → ℝ} :
    x ∈ admissibleCovariates K Θ ↔ ∀ β ∈ K, x ⬝ᵥ β ∈ Θ :=
  Iff.rfl

/-- **The admissible covariates form an open set** when `K` is compact and `Θ` is open. -/
theorem isOpen_admissibleCovariates {K : Set (κ → ℝ)} {Θ : Set ℝ} (hK : IsCompact K)
    (hΘ : IsOpen Θ) : IsOpen (admissibleCovariates K Θ) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hc : Continuous fun z : (κ → ℝ) × (κ → ℝ) => z.1 ⬝ᵥ z.2 :=
    continuous_fst.dotProduct continuous_snd
  refine hK.eventually_forall_of_forall_eventually fun β hβ => ?_
  exact hc.continuousAt.eventually (hΘ.mem_nhds (hx β hβ))

/-- Every covariate is admissible for every compact `K` when `Θ` is the whole line. -/
theorem admissibleCovariates_univ (K : Set (κ → ℝ)) : admissibleCovariates K univ = univ := by
  ext x
  simp [admissibleCovariates]

/-! ### The criterion -/

/-- The **contribution of one record** to the criterion: `y (x ⬝ β) - b(x ⬝ β)` when the
covariate `x` is admissible for `K`, and `0` otherwise. -/
noncomputable def fitTerm (b : ℝ → ℝ) (Θ : Set ℝ) (K : Set (κ → ℝ)) (q : (κ → ℝ) × ℝ)
    (β : κ → ℝ) : ℝ :=
  (Prod.fst ⁻¹' admissibleCovariates K Θ).indicator
    (fun q : (κ → ℝ) × ℝ => q.2 * (q.1 ⬝ᵥ β) - b (q.1 ⬝ᵥ β)) q

theorem fitTerm_of_mem {b : ℝ → ℝ} {Θ : Set ℝ} {K : Set (κ → ℝ)} {q : (κ → ℝ) × ℝ}
    (hq : q.1 ∈ admissibleCovariates K Θ) (β : κ → ℝ) :
    fitTerm b Θ K q β = q.2 * (q.1 ⬝ᵥ β) - b (q.1 ⬝ᵥ β) :=
  indicator_of_mem (s := Prod.fst ⁻¹' admissibleCovariates K Θ) hq _

theorem fitTerm_of_notMem {b : ℝ → ℝ} {Θ : Set ℝ} {K : Set (κ → ℝ)} {q : (κ → ℝ) × ℝ}
    (hq : q.1 ∉ admissibleCovariates K Θ) (β : κ → ℝ) : fitTerm b Θ K q β = 0 :=
  indicator_of_notMem (s := Prod.fst ⁻¹' admissibleCovariates K Θ) hq _

omit [Fintype κ] in
/-- **A function continuous on the records with covariates in an open set `S`, set to zero
elsewhere, is measurable.** -/
theorem measurable_indicator_fst [Finite κ] {S : Set (κ → ℝ)} (hS : IsOpen S) {f : (κ → ℝ) × ℝ → ℝ}
    (hf : ContinuousOn f (Prod.fst ⁻¹' S)) : Measurable ((Prod.fst ⁻¹' S).indicator f) := by
  classical
  rw [← piecewise_eq_indicator]
  exact hf.measurable_piecewise continuousOn_const (hS.preimage continuous_fst).measurableSet

/-- The linear predictor of an admissible covariate at a coefficient of `K` is in `Θ`, so `b`
composed with it is continuous on the records with admissible covariates. -/
theorem continuousOn_comp_dotProduct {K : Set (κ → ℝ)} {Θ : Set ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g Θ) {β : κ → ℝ} (hβ : β ∈ K) :
    ContinuousOn (fun q : (κ → ℝ) × ℝ => g (q.1 ⬝ᵥ β))
      (Prod.fst ⁻¹' admissibleCovariates K Θ) :=
  hg.comp (continuous_fst.dotProduct continuous_const).continuousOn fun _ hq => hq β hβ

variable {Θ : Set ℝ} {b : ℝ → ℝ}

/-- **The contribution of a record is measurable** in the record, for `β ∈ K`. -/
theorem measurable_fitTerm (hb : IsCumulantFunction Θ b) {K : Set (κ → ℝ)} (hK : IsCompact K)
    {β : κ → ℝ} (hβ : β ∈ K) : Measurable fun q => fitTerm b Θ K q β :=
  measurable_indicator_fst (isOpen_admissibleCovariates hK hb.isOpen)
    (((continuous_snd.mul (continuous_fst.dotProduct continuous_const)).continuousOn).sub
      (continuousOn_comp_dotProduct hb.continuousOn hβ))

/-- **The contribution of a record is continuous** in the coefficient on `K`. -/
theorem continuousOn_fitTerm (hb : IsCumulantFunction Θ b) (K : Set (κ → ℝ))
    (q : (κ → ℝ) × ℝ) : ContinuousOn (fitTerm b Θ K q) K := by
  by_cases hq : q.1 ∈ admissibleCovariates K Θ
  · have e : fitTerm b Θ K q = fun β => q.2 * (q.1 ⬝ᵥ β) - b (q.1 ⬝ᵥ β) :=
      funext (fitTerm_of_mem hq)
    rw [e]
    exact ((continuous_const.mul (continuous_const.dotProduct continuous_id)).continuousOn).sub
      (hb.continuousOn.comp (continuous_const.dotProduct continuous_id).continuousOn
        fun β hβ => hq β hβ)
  · have e : fitTerm b Θ K q = fun _ => 0 := funext (fitTerm_of_notMem hq)
    rw [e]
    exact continuousOn_const

/-- The **criterion** of a data vector of `n` records: `∑ᵢ` of the record contributions. -/
noncomputable def fitSum (b : ℝ → ℝ) (Θ : Set ℝ) (K : Set (κ → ℝ)) {n : ℕ}
    (x : Fin n → (κ → ℝ) × ℝ) (β : κ → ℝ) : ℝ :=
  ∑ i, fitTerm b Θ K (x i) β

/-- The **design matrix** of a data vector: row `i` is the covariate of record `i`. -/
def sampleDesign {n : ℕ} (x : Fin n → (κ → ℝ) × ℝ) : Matrix (Fin n) κ ℝ :=
  Matrix.of fun i j => (x i).1 j

/-- The **response vector** of a data vector. -/
def sampleResponse {n : ℕ} (x : Fin n → (κ → ℝ) × ℝ) : Fin n → ℝ := fun i => (x i).2

omit [Fintype κ] in
theorem sampleDesign_mulVec {n : ℕ} [Fintype κ] (x : Fin n → (κ → ℝ) × ℝ) (β : κ → ℝ)
    (i : Fin n) : (sampleDesign x *ᵥ β) i = (x i).1 ⬝ᵥ β :=
  rfl

/-- **On data with admissible covariates the criterion is the log likelihood** `GLM.logLik` of
the canonical model with design `sampleDesign x`, unit prior weights and unit dispersion. -/
theorem fitSum_eq_logLik {K : Set (κ → ℝ)} {n : ℕ} {x : Fin n → (κ → ℝ) × ℝ}
    (hx : ∀ i, (x i).1 ∈ admissibleCovariates K Θ) (β : κ → ℝ) :
    fitSum b Θ K x β = logLik b id (sampleDesign x) (fun _ => 1) (sampleResponse x) 1 β := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fitTerm_of_mem (hx i)]
  simp only [id, one_mul, div_one]
  rfl

/-- The linear predictors of data with admissible covariates at a coefficient of `K` lie in
`Θ`: the coefficient is in the admissible set `GLM.admissible` of the sample design. -/
theorem mem_admissible_sampleDesign {K : Set (κ → ℝ)} {n : ℕ} {x : Fin n → (κ → ℝ) × ℝ}
    (hx : ∀ i, (x i).1 ∈ admissibleCovariates K Θ) {β : κ → ℝ} (hβ : β ∈ K) :
    β ∈ admissible (sampleDesign x) Θ :=
  fun i => hx i β hβ

/-- The criterion is measurable in the data vector, for `β ∈ K`. -/
theorem measurable_fitSum (hb : IsCumulantFunction Θ b) {K : Set (κ → ℝ)} (hK : IsCompact K)
    (n : ℕ) {β : κ → ℝ} (hβ : β ∈ K) :
    Measurable fun x : Fin n → (κ → ℝ) × ℝ => fitSum b Θ K x β :=
  Finset.measurable_sum _ fun i _ => (measurable_fitTerm hb hK hβ).comp (measurable_pi_apply i)

theorem continuousOn_fitSum (hb : IsCumulantFunction Θ b) (K : Set (κ → ℝ)) {n : ℕ}
    (x : Fin n → (κ → ℝ) × ℝ) : ContinuousOn (fitSum b Θ K x) K :=
  continuousOn_finsetSum _ fun i _ => continuousOn_fitTerm hb K (x i)

/-! ### The measurable fit -/

/-- The **fitted coefficient** of data vectors of `n` records: a measurable function of the data
vector maximizing the criterion over `K` at every data vector when one exists
(`fitCoef_spec` gives one for a cumulant function and a compact nonempty `K`), and `0`
otherwise. -/
noncomputable def fitCoef (b : ℝ → ℝ) (Θ : Set ℝ) (K : Set (κ → ℝ)) (n : ℕ) :
    (Fin n → (κ → ℝ) × ℝ) → κ → ℝ :=
  open Classical in
  if h : ∃ g : (Fin n → (κ → ℝ) × ℝ) → κ → ℝ, Measurable g ∧
      ∀ x, g x ∈ K ∧ IsMaxOn (fitSum b Θ K x) K (g x) then h.choose else fun _ => 0

/-- **The fitted coefficient is measurable and maximizes the criterion over `K`** at every data
vector, for a cumulant function and a compact nonempty `K`. -/
theorem fitCoef_spec (hb : IsCumulantFunction Θ b) {K : Set (κ → ℝ)} (hK : IsCompact K)
    (hne : K.Nonempty) (n : ℕ) :
    Measurable (fitCoef b Θ K n) ∧
      ∀ x, fitCoef b Θ K n x ∈ K ∧ IsMaxOn (fitSum b Θ K x) K (fitCoef b Θ K n x) := by
  have h := exists_measurable_forall_isMaxOn (fun β hβ => measurable_fitSum hb hK n hβ) hK hne
    (continuousOn_fitSum hb K)
  have e : fitCoef b Θ K n = h.choose := by simp [fitCoef, h]
  rw [e]
  exact h.choose_spec

/-- The **canonical maximum likelihood fit** from the first `n` records of a sample `O`. -/
noncomputable def canonicalFit {Ω : Type*} (b : ℝ → ℝ) (Θ : Set ℝ) (K : Set (κ → ℝ))
    (O : ℕ → Ω → (κ → ℝ) × ℝ) (n : ℕ) (ω : Ω) : κ → ℝ :=
  fitCoef b Θ K n fun i : Fin n => O i ω

section Fit

variable {Ω : Type*} [MeasurableSpace Ω] {K : Set (κ → ℝ)}

omit [MeasurableSpace Ω] in
/-- **The fit lies in `K` and maximizes the criterion of the first `n` records over `K`**, at
every point of the sample space. -/
theorem canonicalFit_mem_isMaxOn (hb : IsCumulantFunction Θ b) (hK : IsCompact K)
    (hne : K.Nonempty) (O : ℕ → Ω → (κ → ℝ) × ℝ) (n : ℕ) (ω : Ω) :
    canonicalFit b Θ K O n ω ∈ K ∧
      IsMaxOn (fitSum b Θ K fun i : Fin n => O i ω) K (canonicalFit b Θ K O n ω) :=
  (fitCoef_spec hb hK hne n).2 _

/-- **The fit is almost everywhere measurable** when the records are. -/
theorem aemeasurable_canonicalFit (hb : IsCumulantFunction Θ b) (hK : IsCompact K)
    (hne : K.Nonempty) {P : Measure Ω} {O : ℕ → Ω → (κ → ℝ) × ℝ}
    (hO : ∀ i, AEMeasurable (O i) P) (n : ℕ) : AEMeasurable (canonicalFit b Θ K O n) P :=
  (fitCoef_spec hb hK hne n).1.comp_aemeasurable (AEMeasurable.of_eval fun i => hO i)

omit [MeasurableSpace Ω] in
/-- **The criterion divided by `n` is a sample mean** of the record contributions. -/
theorem sampleMean_fitTerm_eq (O : ℕ → Ω → (κ → ℝ) × ℝ) (n : ℕ) (ω : Ω) (β : κ → ℝ) :
    sampleMean (fun q => fitTerm b Θ K q β) O n ω =
      (n : ℝ)⁻¹ * fitSum b Θ K (fun i : Fin n => O i ω) β := by
  rw [sampleMean, fitSum, Fin.sum_univ_eq_sum_range (fun i => fitTerm b Θ K (O i ω) β)]

omit [MeasurableSpace Ω] in
/-- **The fit maximizes the sample mean criterion over `K`.** -/
theorem sampleMean_fitTerm_le (hb : IsCumulantFunction Θ b) (hK : IsCompact K)
    (hne : K.Nonempty) (O : ℕ → Ω → (κ → ℝ) × ℝ) (n : ℕ) (ω : Ω) {β : κ → ℝ} (hβ : β ∈ K) :
    sampleMean (fun q => fitTerm b Θ K q β) O n ω ≤
      sampleMean (fun q => fitTerm b Θ K q (canonicalFit b Θ K O n ω)) O n ω := by
  rw [sampleMean_fitTerm_eq, sampleMean_fitTerm_eq]
  exact mul_le_mul_of_nonneg_left ((canonicalFit_mem_isMaxOn hb hK hne O n ω).2 hβ)
    (inv_nonneg.2 (Nat.cast_nonneg n))

end Fit

/-! ### The population criterion and score -/

/-- The **population criterion** `∫ (y (x ⬝ β) - b(x ⬝ β)) dν(x, y)`: the expected log
likelihood of one record at unit dispersion. -/
noncomputable def popCrit (ν : Measure ((κ → ℝ) × ℝ)) (b : ℝ → ℝ) (β : κ → ℝ) : ℝ :=
  ∫ q, (q.2 * (q.1 ⬝ᵥ β) - b (q.1 ⬝ᵥ β)) ∂ν

/-- The **population score** `∫ x (y - b'(x ⬝ β)) dν(x, y)`. -/
noncomputable def popScore (ν : Measure ((κ → ℝ) × ℝ)) (b : ℝ → ℝ) (β : κ → ℝ) : κ → ℝ :=
  fun j => ∫ q, q.1 j * (q.2 - deriv b (q.1 ⬝ᵥ β)) ∂ν

/-- When almost every covariate is admissible, the population criterion is the expected record
contribution. -/
theorem popCrit_eq_integral_fitTerm {ν : Measure ((κ → ℝ) × ℝ)} {K : Set (κ → ℝ)}
    (hadm : ∀ᵐ q ∂ν, q.1 ∈ admissibleCovariates K Θ) (β : κ → ℝ) :
    popCrit ν b β = ∫ q, fitTerm b Θ K q β ∂ν :=
  integral_congr_ae (hadm.mono fun _ hq => (fitTerm_of_mem hq β).symm)

end GLM

end CausalInference
