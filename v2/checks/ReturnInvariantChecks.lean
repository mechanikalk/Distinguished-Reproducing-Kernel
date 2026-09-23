import Drk.Papers.DistinguishedReproducingKernel.ReturnInvariant
import Mathlib.Tactic.NormNum

/-!
Test exact mixed returns, failure off the invariant, reverse quadratic closure,
and exclusion of distinct frequencies. These are Gram-transport tests, not
asserted full DRK realizations or dimension-selection counterexamples.
-/

noncomputable section
open Drk.DRK Drk.DRK.ReturnInvariant

section Kernel

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
    (hK : ∃ z w : X, RKHS.kernel H z w 1 ≠ 0)

-- Both real and imaginary components can be nonzero at exact return.
example : KernelTransport.ReturnsKernel
    (twoTerm (Complex.I • (1 : H →L[ℂ] H)) (3 / 5) (4 / 5)) := by
  apply (phase_return_iff hK _ _).mpr
  norm_num

-- i is a member of the preserving family, not its only non-real member.
example : KernelTransport.ReturnsKernel
    (twoTerm (Complex.I • (1 : H →L[ℂ] H)) 0 1) := by
  apply (phase_return_iff hK _ _).mpr
  norm_num

-- 1+i doubles the Gram kernel, so it fails exact return for a nonzero kernel.
example : ¬ KernelTransport.ReturnsKernel
    (twoTerm (Complex.I • (1 : H →L[ℂ] H)) 1 1) := by
  rw [phase_return_iff hK]
  norm_num

-- Two mixed returns compose to another exact return.
example : KernelTransport.ReturnsKernel
    (twoTerm (Complex.I • (1 : H →L[ℂ] H)) (3 / 5) (4 / 5) *
     twoTerm (Complex.I • (1 : H →L[ℂ] H)) (3 / 5) (4 / 5)) := by
  apply returns_mul <;> apply (phase_return_iff hK _ _).mpr <;> norm_num

-- Frequency normalization changes the coefficient ellipse, not K.
example (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    (hquad : Q * Q = (-4 : ℂ) • 1) :
    KernelTransport.ReturnsKernel (twoTerm Q (3 / 5) (2 / 5)) := by
  apply (ellipse_iff_return Q hQ (w := 2) (by norm_num at *; exact hquad) hK _ _).mpr
  norm_num

-- Derive the quadratic relation from a mixed return; do not supply it.
example (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    (hreturn : KernelTransport.ReturnsKernel (twoTerm Q (3 / 5) (4 / 5))) :
    Q * Q = -1 := by
  have h := quadratic_of_return Q hQ (by norm_num : (4 / 5 : ℝ) ≠ 0) hreturn
  norm_num at h
  exact h

-- Distinct squared frequencies produce an actual existential kernel witness.
example (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    {a b : ℝ} (hb : b ≠ 0)
    {v u : H} (hv : v ≠ 0) (hu : u ≠ 0)
    (hev : Q v = Complex.I • v) (heu : Q u = (2 * Complex.I) • u) :
    ∃ z w : X, kernelDefect (twoTerm Q a b) z w ≠ 0 := by
  apply (exists_defect_iff_quadratic_failure Q hQ hb).mpr
  intro hquad
  have hreturn := (twoTerm_returns_iff_quadratic Q hQ hb).mpr hquad
  have h₁ := eigenmode_invariant Q hQ hreturn hv (w := 1) (by simpa using hev)
  have h₂ := eigenmode_invariant Q hQ hreturn hu (w := 2) (by simpa using heu)
  have h := frequency_square_eq hb h₁ h₂
  norm_num at h

-- A nonzero vector annihilated by Q witnesses failure of the pure Q return.
-- This is a response-operator test, not a claim that failure of C7 supplies it.
example (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    {v : H} (hv : v ≠ 0) (hzero : Q v = 0) :
    ∃ z w : X, kernelDefect (twoTerm Q 0 1) z w ≠ 0 := by
  apply exists_defect_of_one_quadratic_failure Q hQ one_ne_zero (v := v)
  simpa [hzero] using (neg_ne_zero.mpr hv).symm

-- b=0 cannot impose quadratic closure: the identity returns for every Q.
example (Q : H →L[ℂ] H) : KernelTransport.ReturnsKernel (twoTerm Q 1 0) := by
  rw [returns_iff_gram]
  have hi : (1 : H →L[ℂ] H).adjoint = 1 := ContinuousLinearMap.adjoint_id
  simp [twoTerm, hi]

-- Read an actual defect coefficient, not just failure of the return predicate.
example (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    (hquad : Q * Q = (-4 : ℂ) • 1) (z w : X) :
    kernelDefect (twoTerm Q (3 / 5) (4 / 5)) z w =
      (48 / 25 : ℂ) * RKHS.kernel H z w 1 := by
  rw [kernelDefect_of_quadratic Q hQ (ω := 2) (by norm_num at *; exact hquad)]
  norm_num

-- A local nonzero witness rules out return without reconstructing all states.
example (T : H →L[ℂ] H) {z w : X} (hzw : RKHS.kernel H z w 1 ≠ 0)
    (hdefect : kernelDefect T z w = (48 / 25 : ℂ) * RKHS.kernel H z w 1) :
    ¬ KernelTransport.ReturnsKernel T := by
  apply not_returns_of_defect_ne_zero T (z := z) (w := w)
  rw [hdefect]
  exact mul_ne_zero (by norm_num) hzw

end Kernel

example : (returnMatrix 1 (3 / 5) (4 / 5)).det = 1 := by
  rw [det_returnMatrix]
  norm_num

example : (returnMatrix 1 1 1).det = 2 := by
  rw [det_returnMatrix]
  norm_num

example : (-7 / 25 : ℝ) ^ 2 + (24 / 25 : ℝ) ^ 2 = 1 := by norm_num

#print axioms gram_identity
#print axioms twoTerm_mul
#print axioms returns_iff_gram
#print axioms skew_of_kernel_flow
#print axioms twoTerm_returns_iff
#print axioms quadratic_of_return
#print axioms quadratic_of_kernel_flow
#print axioms negative_quadratic_of_return
#print axioms gram_of_quadratic
#print axioms ellipse_iff_return
#print axioms phase_return_iff
#print axioms eigenmode_invariant
#print axioms returns_mul
#print axioms ellipse_multiplicative
#print axioms frequency_square_eq
#print axioms det_returnMatrix
#print axioms kernelDefect_eq_gram
#print axioms returns_iff_defect_zero
#print axioms not_returns_of_defect_ne_zero
#print axioms nonzero_gram_has_defect
#print axioms twoTerm_returns_iff_quadratic
#print axioms exists_defect_iff_quadratic_failure
#print axioms exists_defect_of_one_quadratic_failure
#print axioms kernelDefect_twoTerm
#print axioms kernelDefect_of_quadratic
