import Drk.Papers.DistinguishedReproducingKernel.ReturnInvariant
import Mathlib.Tactic.NormNum

/-!
Test exact mixed returns, failure off the invariant, the derived quadratic
relation and the real-coefficient bound. These are Gram-transport tests, not
asserted full DRK realizations.
-/

noncomputable section
open Drk.DRK Drk.DRK.ReturnInvariant

section Kernel

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
    (hK : ∃ z w : X, RKHS.kernel H z w 1 ≠ 0)

private theorem phase_skew : (Complex.I • (1 : H →L[ℂ] H)).adjoint =
    -(Complex.I • (1 : H →L[ℂ] H)) := by
  change star (Complex.I • (1 : H →L[ℂ] H)) = _
  simp

omit [CompleteSpace H] in
private theorem phase_quad : (Complex.I • (1 : H →L[ℂ] H)) * (Complex.I • 1) =
    (-((1 : ℝ) ^ 2 : ℝ) : ℂ) • 1 := by
  simp [smul_smul, Complex.I_mul_I]

-- Both real and imaginary components can be nonzero at exact return.
example : KernelTransport.ReturnsKernel
    (twoTerm (Complex.I • (1 : H →L[ℂ] H)) (3 / 5) (4 / 5)) := by
  apply (ellipse_iff_return _ phase_skew (w := 1) phase_quad hK _ _).mpr
  norm_num

-- 1+i doubles the Gram kernel, so it fails exact return for a nonzero kernel.
example : ¬ KernelTransport.ReturnsKernel
    (twoTerm (Complex.I • (1 : H →L[ℂ] H)) 1 1) := by
  rw [ellipse_iff_return _ phase_skew (w := 1) phase_quad hK]
  norm_num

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

-- A nonzero response forces the real coefficient inside the unit interval.
example (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q) {a : ℝ}
    (hreturn : KernelTransport.ReturnsKernel (twoTerm Q a 1))
    {v : H} (hv : Q v ≠ 0) : a ^ 2 < 1 :=
  sq_lt_one_of_return Q hQ one_ne_zero hreturn hv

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

-- Exact return inverts the transport by a polynomial in itself.
example (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    (hreturn : KernelTransport.ReturnsKernel (twoTerm Q (3 / 5) (4 / 5))) (x : H) :
    (6 / 5 : ℂ) • twoTerm Q (3 / 5) (4 / 5) x -
      twoTerm Q (3 / 5) (4 / 5) (twoTerm Q (3 / 5) (4 / 5) x) = x := by
  have h := twoTerm_inverse_identity Q hQ (3 / 5) (4 / 5) hreturn x
  norm_num at h
  exact h

end Kernel

#print axioms gram_identity
#print axioms twoTerm_adjoint
#print axioms returns_iff_gram
#print axioms skew_of_kernel_flow
#print axioms twoTerm_returns_iff
#print axioms quadratic_of_return
#print axioms twoTerm_returns_iff_quadratic
#print axioms sq_lt_one_of_return
#print axioms gram_of_quadratic
#print axioms kernelDefect_eq_gram
#print axioms returns_iff_defect_zero
#print axioms not_returns_of_defect_ne_zero
#print axioms nonzero_gram_has_defect
#print axioms kernelDefect_of_quadratic
#print axioms ellipse_iff_return
#print axioms twoTerm_inverse_identity
