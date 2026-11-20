import HilbertPolya.NativeRadialSymbol

/-!
The weak Casimir residual on the existing compact cubic radial carrier.
The projection-rank metric is the same `diag[1,2,3,4]` already used by
`NativeRadialSymbol`. Its calculated quadratic form is nonnegative. Hence
even scalar weak matching on a nonzero vector forces a real nonnegative
Casimir parameter. No arithmetic-zero or noncompact-carrier identification
is assumed or asserted.
-/

noncomputable section
namespace HilbertPolya.NativeCasimirQuadratic

open Matrix HilbertPolya.NativeRadialSymbol HilbertPolya.ResponseJet

def rankGram : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, 2, 3, 4]

def rankNorm (v : Fin 4 → ℂ) : ℝ :=
  ∑ i : Fin 4, (i.val + 1 : ℝ) * Complex.normSq (v i)

def quadratic (v : Fin 4 → ℂ) : ℂ :=
  ∑ i : Fin 4, star (v i) * (rankGram.mulVec (radialMatrix.mulVec v)) i

def weakResidual (μ : ℂ) (v : Fin 4 → ℂ) : ℂ :=
  quadratic v - μ * (rankNorm v : ℂ)

def differenceEnergy (v : Fin 4 → ℂ) : ℝ :=
  6 * Complex.normSq (v 0 - v 1) +
    12 * Complex.normSq (v 1 - v 2) + 12 * Complex.normSq (v 2 - v 3)

theorem rankNorm_formula (v : Fin 4 → ℂ) :
    rankNorm v = Complex.normSq (v 0) + 2 * Complex.normSq (v 1) +
      3 * Complex.normSq (v 2) + 4 * Complex.normSq (v 3) := by
  simp [rankNorm, Fin.sum_univ_succ]
  ring

theorem rankNorm_nonneg (v : Fin 4 → ℂ) : 0 ≤ rankNorm v := by
  rw [rankNorm_formula]
  nlinarith [Complex.normSq_nonneg (v 0), Complex.normSq_nonneg (v 1),
    Complex.normSq_nonneg (v 2), Complex.normSq_nonneg (v 3)]

theorem rankNorm_eq_zero_iff (v : Fin 4 → ℂ) : rankNorm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    rw [rankNorm_formula] at h
    have h0 := Complex.normSq_nonneg (v 0)
    have h1 := Complex.normSq_nonneg (v 1)
    have h2 := Complex.normSq_nonneg (v 2)
    have h3 := Complex.normSq_nonneg (v 3)
    have e0 : Complex.normSq (v 0) = 0 := by nlinarith
    have e1 : Complex.normSq (v 1) = 0 := by nlinarith
    have e2 : Complex.normSq (v 2) = 0 := by nlinarith
    have e3 : Complex.normSq (v 3) = 0 := by nlinarith
    ext i
    fin_cases i
    · exact Complex.normSq_eq_zero.mp e0
    · exact Complex.normSq_eq_zero.mp e1
    · exact Complex.normSq_eq_zero.mp e2
    · exact Complex.normSq_eq_zero.mp e3
  · rintro rfl
    simp [rankNorm]

theorem rankNorm_pos (v : Fin 4 → ℂ) (hv : v ≠ 0) : 0 < rankNorm v := by
  have hn := rankNorm_nonneg v
  by_contra h
  have hz : rankNorm v = 0 := le_antisymm (le_of_not_gt h) hn
  exact hv ((rankNorm_eq_zero_iff v).mp hz)

/-- Direct matrix calculation on the actual compact radial carrier. -/
theorem quadratic_eq_differenceEnergy (v : Fin 4 → ℂ) :
    quadratic v = (differenceEnergy v : ℂ) := by
  apply Complex.ext <;>
    simp [quadratic, differenceEnergy, rankGram, radialMatrix, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im] <;> ring

theorem differenceEnergy_nonneg (v : Fin 4 → ℂ) : 0 ≤ differenceEnergy v := by
  unfold differenceEnergy
  nlinarith [Complex.normSq_nonneg (v 0 - v 1),
    Complex.normSq_nonneg (v 1 - v 2), Complex.normSq_nonneg (v 2 - v 3)]

theorem weakResidual_im (μ : ℂ) (v : Fin 4 → ℂ) :
    (weakResidual μ v).im = -μ.im * rankNorm v := by
  rw [weakResidual, quadratic_eq_differenceEnergy]
  simp

theorem weakResidual_re (μ : ℂ) (v : Fin 4 → ℂ) :
    (weakResidual μ v).re = differenceEnergy v - μ.re * rankNorm v := by
  rw [weakResidual, quadratic_eq_differenceEnergy]
  simp

/-- Weak scalar matching already forces a real nonnegative compact Casimir. -/
theorem real_nonnegative_of_weak_match (μ : ℂ) (v : Fin 4 → ℂ)
    (hv : v ≠ 0) (hmatch : weakResidual μ v = 0) :
    μ.im = 0 ∧ 0 ≤ μ.re := by
  have hn := rankNorm_pos v hv
  have he := differenceEnergy_nonneg v
  have hi := congrArg Complex.im hmatch
  have hr := congrArg Complex.re hmatch
  rw [weakResidual_im] at hi
  rw [weakResidual_re] at hr
  simp only [Complex.zero_im, Complex.zero_re] at hi hr
  constructor <;> nlinarith

/-- The compact quadratic has no nonreal response parameter weak match. -/
theorem casimir_parameter_of_weak_match (s : ℂ) (v : Fin 4 → ℂ)
    (hv : v ≠ 0) (hmatch : weakResidual (casimir s) v = 0) :
    s.im = 0 ∧ (s.re ≤ 0 ∨ 1 ≤ s.re) := by
  obtain ⟨hi, hr⟩ := real_nonnegative_of_weak_match (casimir s) v hv hmatch
  norm_num [casimir, Complex.mul_im, Complex.mul_re] at hi hr
  have him : s.im = 0 := by
    by_contra hn
    have hp : (2 * s.re - 1) * s.im = 0 := by nlinarith [hi]
    have ha : s.re = 1 / 2 := by
      rcases mul_eq_zero.mp hp with h | h
      · linarith
      · exact False.elim (hn h)
    rw [ha] at hr
    nlinarith [sq_nonneg s.im]
  refine ⟨him, ?_⟩
  rw [him] at hr
  by_contra h
  push Not at h
  have hp := mul_pos h.1 (sub_pos.mpr h.2)
  nlinarith

theorem no_nonreal_casimir_weak_match (s : ℂ) (hs : s.im ≠ 0)
    (v : Fin 4 → ℂ) (hv : v ≠ 0) : weakResidual (casimir s) v ≠ 0 := by
  intro h
  exact hs (casimir_parameter_of_weak_match s v hv h).1

theorem no_critical_line_weak_match (s : ℂ) (hs : s.re = 1 / 2)
    (v : Fin 4 → ℂ) (hv : v ≠ 0) : weakResidual (casimir s) v ≠ 0 := by
  intro h
  obtain ⟨_, hleft | hright⟩ := casimir_parameter_of_weak_match s v hv h <;>
    linarith

private theorem rank_pairing (v : Fin 4 → ℂ) :
    (∑ i : Fin 4, star (v i) * (rankGram.mulVec v) i) = (rankNorm v : ℂ) := by
  rw [rankNorm_formula]
  apply Complex.ext <;>
    simp [rankGram, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

theorem weak_match_of_eigenvector (μ : ℂ) (v : Fin 4 → ℂ)
    (heigen : radialMatrix.mulVec v = μ • v) : weakResidual μ v = 0 := by
  unfold weakResidual quadratic
  rw [heigen, Matrix.mulVec_smul]
  have hfactor : (∑ i : Fin 4, star (v i) * ((μ • rankGram.mulVec v) i)) =
      μ * ∑ i : Fin 4, star (v i) * (rankGram.mulVec v) i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfactor, rank_pairing]
  ring

theorem real_nonnegative_of_eigenvector (μ : ℂ) (v : Fin 4 → ℂ)
    (hv : v ≠ 0) (heigen : radialMatrix.mulVec v = μ • v) :
    μ.im = 0 ∧ 0 ≤ μ.re :=
  real_nonnegative_of_weak_match μ v hv (weak_match_of_eigenvector μ v heigen)

end HilbertPolya.NativeCasimirQuadratic
