import Drk.Papers.DistinguishedReproducingKernel.ReturnInvariant
import Drk.Papers.DistinguishedReproducingKernel.KernelRealization

/-!
An alternative to the forward matrix selection route. No existing route is
changed or imported through this file.

For the SAME skew generator and mixed return, two unequal squared frequencies
force a kernel-pair defect. Uniform horizontal multiplicity and trace balance
give that mismatch in every complex dimension greater than two. Exact return
from an actual datum transition closes the contradiction.

The spectral equations and their dimension-dependent balance remain explicit
realization data. This file neither assumes C7 nor claims to construct these
equations from ClosureProposal alone. It does not constrain the whole produced
state to a channel, or identify a coordinate matrix with an RKHS operator.
-/

noncomputable section
namespace Drk.FPL.ContrapositiveSelection

open Drk.DRK Drk.DRK.ReturnInvariant
open scoped InnerProductSpace

/-- With nonzero horizontal rate, trace balance can give equal squared rates
only at horizontal multiplicity one. No operator quadratic is assumed. -/
-- Review role: SUPPORT | ContrapositiveSelection.squared_rates_ne_of_balance
theorem squared_rates_ne_of_balance {m : ℕ} (hm : m ≠ 1)
    {r s : ℝ} (hs : s ≠ 0) (hbalance : r + (m : ℝ) * s = 0) :
    r ^ 2 ≠ s ^ 2 := by
  intro heq
  have hr : r = -(m : ℝ) * s := by linarith
  have hprod : ((m : ℝ) ^ 2 - 1) * s ^ 2 = 0 := by
    rw [hr] at heq
    linear_combination heq
  have hm2 : (m : ℝ) ^ 2 = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (pow_ne_zero 2 hs))
  have hm1 : (m : ℝ) = 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact hm (by exact_mod_cast hm1)

section Kernel

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- The operator mismatch is detectable at some actual kernel pair. This
requires neither a uniform scalar defect nor a defect in every direction. -/
-- Review role: ALTERNATIVE | ContrapositiveSelection.kernel_defect_of_frequency_mismatch
theorem kernel_defect_of_frequency_mismatch
    (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    {a b r s : ℝ} (hb : b ≠ 0)
    {u v : H} (hu : u ≠ 0) (hv : v ≠ 0)
    (hr : Q u = ((r : ℂ) * Complex.I) • u)
    (hs : Q v = ((s : ℂ) * Complex.I) • v)
    (hmismatch : r ^ 2 ≠ s ^ 2) :
    ∃ z w : X, kernelDefect (twoTerm Q a b) z w ≠ 0 := by
  apply (exists_defect_iff_quadratic_failure Q hQ hb).mpr
  intro hquad
  have hreturn := (twoTerm_returns_iff_quadratic Q hQ hb).mpr hquad
  exact hmismatch (frequency_square_eq hb
    (eigenmode_invariant Q hQ hreturn hu hr)
    (eigenmode_invariant Q hQ hreturn hv hs))

/-- Within a candidate's specified spectral realization, every dimension
other than two (among n ≥ 2) has a nonzero kernel defect at a mixed return.
The dimension-dependent balance is used inside the exclusion argument. -/
-- Review role: ALTERNATIVE | ContrapositiveSelection.kernel_defect_of_dimension_ne_two
theorem kernel_defect_of_dimension_ne_two
    (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    {a b r s : ℝ} (hb : b ≠ 0)
    {u v : H} (hu : u ≠ 0) (hv : v ≠ 0)
    (hr : Q u = ((r : ℂ) * Complex.I) • u)
    (hs : Q v = ((s : ℂ) * Complex.I) • v)
    (hs0 : s ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (hbalance : r + ((n - 1 : ℕ) : ℝ) * s = 0) (hne : n ≠ 2) :
    ∃ z w : X, kernelDefect (twoTerm Q a b) z w ≠ 0 := by
  exact kernel_defect_of_frequency_mismatch Q hQ hb hu hv hr hs
    (squared_rates_ne_of_balance (m := n - 1) (by omega) hs0 hbalance)

/-- The exact same return rules out the defect. This is the short selection
corollary; its proof calls the exclusion theorem, not the forward matrix route. -/
-- Review role: ALTERNATIVE | ContrapositiveSelection.dimension_two_of_exact_return
theorem dimension_two_of_exact_return
    (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    {a b r s : ℝ} (hb : b ≠ 0)
    {u v : H} (hu : u ≠ 0) (hv : v ≠ 0)
    (hr : Q u = ((r : ℂ) * Complex.I) • u)
    (hs : Q v = ((s : ℂ) * Complex.I) • v)
    (hs0 : s ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (hbalance : r + ((n - 1 : ℕ) : ℝ) * s = 0)
    (hreturn : KernelTransport.ReturnsKernel (twoTerm Q a b)) : n = 2 := by
  by_contra hne
  obtain ⟨z, w, hdefect⟩ :=
    kernel_defect_of_dimension_ne_two Q hQ hb hu hv hr hs hs0 hn hbalance hne
  exact hdefect ((returns_iff_defect_zero _).mp hreturn z w)

section Datum

variable {Kernel State : Type*} [Zero Kernel]

/-- Read exact Gram return from the actual pair output, using the existing
kernel realization. State and successor may differ. No whole-state derivative,
state-space norm, or finite-dimensional state hypothesis is needed. -/
-- Review role: BRIDGE | ContrapositiveSelection.exact_return_of_transition
theorem exact_return_of_transition
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain)
    (R : KernelRealization P H X) (T : H →L[ℂ] H)
    {state next : State} {k : Kernel}
    (hout : P.action state = some (k, next))
    (htransition : D.Transition state next)
    (hgram : ∀ z w, R.evaluate k z w =
      inner ℂ (T (RKHS.kerFun H z 1)) (T (RKHS.kerFun H w 1))) :
    KernelTransport.ReturnsKernel T := by
  intro z w
  rw [← hgram z w, R.returned_value hout D htransition, R.value_eq]

/-- Connect the contradiction to one actual reproductive event. The exact
kernel return is obtained from the datum, not supplied as an extra assertion.
Only this event's spectral formula and Gram realization are consumed. -/
-- Review role: ALTERNATIVE | ContrapositiveSelection.dimension_two_of_transition
theorem dimension_two_of_transition
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain)
    (R : KernelRealization P H X)
    (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    {a b r s : ℝ} (hb : b ≠ 0)
    {u v : H} (hu : u ≠ 0) (hv : v ≠ 0)
    (hr : Q u = ((r : ℂ) * Complex.I) • u)
    (hs : Q v = ((s : ℂ) * Complex.I) • v)
    (hs0 : s ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (hbalance : r + ((n - 1 : ℕ) : ℝ) * s = 0)
    {state next : State} {k : Kernel}
    (hout : P.action state = some (k, next))
    (htransition : D.Transition state next)
    (hgram : ∀ z w, R.evaluate k z w =
      inner ℂ (twoTerm Q a b (RKHS.kerFun H z 1))
        (twoTerm Q a b (RKHS.kerFun H w 1))) : n = 2 := by
  exact dimension_two_of_exact_return Q hQ hb hu hv hr hs hs0 hn hbalance
    (exact_return_of_transition P D R _ hout htransition hgram)

end Datum
end Kernel
end Drk.FPL.ContrapositiveSelection
