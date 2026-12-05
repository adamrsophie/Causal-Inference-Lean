/-
Copyright (c) 2026 Adam R Sophie. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.
Authors: Adam R Sophie
-/
module

public import CausalInference.Estimation.StudentTMomentMatchMixture

/-!
# Matching Student t variance and kurtosis

## Main definitions

* `studentTMomentMatchDF` and `studentTMomentMatchScale`: the matched parameters.

## Main results

* `student_t_moment_match_iff`: characterization of the matching parameters.
* `existsUnique_student_t_moment_match_iff`: existence and uniqueness exactly above
  Gaussian kurtosis.

## References

* A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin (2013),
  *Bayesian Data Analysis*, third edition, CRC Press, Section 3.2.
-/

@[expose] public section

namespace CausalInference.Estimation

open ProbabilityTheory
open scoped ProbabilityTheory

/-- The degrees of freedom that give kurtosis `κ > 3`. -/
noncomputable def studentTMomentMatchDF (κ : ℝ) : ℝ :=
  4 + 6 / (κ - 3)

/-- The positive scale giving variance `v > 0` at the matched degrees of freedom. -/
noncomputable def studentTMomentMatchScale (v κ : ℝ) : ℝ :=
  √(v * (studentTMomentMatchDF κ - 2) / studentTMomentMatchDF κ)

/-- With positive target variance, the matching degrees of freedom and positive scale are
exactly the stated formulas, and require kurtosis strictly greater than three. -/
theorem student_t_moment_match_iff (m : ℝ) {v κ ν σ : ℝ} (hv : 0 < v) :
    (4 < ν ∧ 0 < σ ∧ Var[id; studentTLocationScaleLaw ν m σ] = v ∧
      lawKurtosis (studentTLocationScaleLaw ν m σ) = κ) ↔
      3 < κ ∧ ν = studentTMomentMatchDF κ ∧ σ = studentTMomentMatchScale v κ := by
  constructor
  · rintro ⟨hν, hσ, hV, hK⟩
    rw [kurtosis_studentTLocationScaleLaw hν hσ] at hK
    have hν₄ : 0 < ν - 4 := by linarith
    have hκ : 3 < κ := by linarith [div_pos (show (0 : ℝ) < 6 by norm_num) hν₄]
    have he : ν = studentTMomentMatchDF κ := by
      rw [studentTMomentMatchDF, ← hK, show 3 + 6 / (ν - 4) - 3 = 6 / (ν - 4) by ring]
      field_simp [hν₄.ne']
      ring
    refine ⟨hκ, he, ?_⟩
    have hν₂ : 0 < ν - 2 := by linarith
    have hν₀ : 0 < ν := by linarith
    rw [studentTMomentMatchScale, ← he]
    rw [variance_studentTLocationScaleLaw (by linarith) hσ] at hV
    have hs : v * (ν - 2) / ν = σ ^ 2 := by
      rw [← hV]
      field_simp [hν₂.ne', hν₀.ne']
    rw [hs, Real.sqrt_sq hσ.le]
  · rintro ⟨hκ, rfl, rfl⟩
    let ν := studentTMomentMatchDF κ
    let σ := studentTMomentMatchScale v κ
    have hκ₃ : 0 < κ - 3 := by linarith
    have hp : 0 < 6 / (κ - 3) := by positivity
    have hν : 4 < ν := by unfold ν studentTMomentMatchDF; linarith
    have hν₀ : 0 < ν := by linarith
    have hν₂ : 0 < ν - 2 := by linarith
    have hσ : 0 < σ := by change 0 < √(v * (ν - 2) / ν); positivity
    refine ⟨hν, hσ, ?_, ?_⟩
    · rw [variance_studentTLocationScaleLaw (by linarith) hσ]
      change √(v * (ν - 2) / ν) ^ 2 * ν / (ν - 2) = _
      rw [Real.sq_sqrt (by positivity)]
      field_simp [hν₀.ne', hν₂.ne']
    · rw [kurtosis_studentTLocationScaleLaw hν hσ]
      change 3 + 6 / (4 + 6 / (κ - 3) - 4) = _
      rw [show (4 : ℝ) + 6 / (κ - 3) - 4 = 6 / (κ - 3) by ring]
      field_simp [hκ₃.ne']
      ring

/-- There is exactly one pair with finite fourth moment, the given variance and the given
kurtosis if the kurtosis exceeds three. At or below three there is no such pair. -/
theorem existsUnique_student_t_moment_match_iff (m : ℝ) {v κ : ℝ} (hv : 0 < v) :
    (∃! p : ℝ × ℝ, 4 < p.1 ∧ 0 < p.2 ∧ Var[id; studentTLocationScaleLaw p.1 m p.2] = v ∧
      lawKurtosis (studentTLocationScaleLaw p.1 m p.2) = κ) ↔ 3 < κ := by
  constructor
  · rintro ⟨p, hp, _⟩
    exact ((student_t_moment_match_iff m hv).1 hp).1
  · intro hκ
    refine ⟨(studentTMomentMatchDF κ, studentTMomentMatchScale v κ),
      (student_t_moment_match_iff m hv).2 ⟨hκ, rfl, rfl⟩, ?_⟩
    intro p hp
    obtain ⟨_, hd, hs⟩ := (student_t_moment_match_iff m hv).1 hp
    exact Prod.ext hd hs

end CausalInference.Estimation
