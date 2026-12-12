import Drk.Papers.NoFreeParameters.OctonionicQuadraticReturnRigidity
import Drk.Papers.NoFreeParameters.ConjunctiveReturn

/-!
Connect the existing Euler formula to the octonionic exact-return obstruction.
The same real continuous-linear generator has a nonzero negative scalar
square. Its exponential at the calculated quarter period is its normalized
generator; this identity is proved using ConjunctiveReturn, not assumed.

Consequently exact return of the full endpoint kernel along this Euler flow
is impossible, even when exactness is tested only on interior source labels.
The negative scalar square is still a property to supply for this same full
label carrier. The complex-RKHS ScalarConclusions interface is not silently
identified with the real octonionic carrier or with its entire section space.
-/

noncomputable section
namespace Drk.FPL.OctonionicEulerReturnObstruction

open OctonionicBoundaryObstruction
open OctonionicCubicEndpoint (kernel normSq)

/-- The existing formula evaluates the actual exponential at its quarter
period in any real normed operator algebra. -/
-- Review role: BRIDGE | OctonionicEulerReturnObstruction.euler_quarter
theorem euler_quarter {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (Q : A) {w : ℝ} (hw : 0 < w)
    (hquad : Q * Q = (-(w ^ 2)) • (1 : A)) :
    NormedSpace.exp ((Real.pi / (2 * w)) • Q) =
      ConjunctiveReturn.normalized Q w := by
  rw [ConjunctiveReturn.exponential_formula Q hw hquad]
  have ht : Real.pi / (2 * w) * w = Real.pi / 2 := by
    field_simp
  rw [ht, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- The one calculated quarter event already excludes exact return. This
does not require a formula for the generator's matrix entries. -/
-- Review role: MAIN | OctonionicEulerReturnObstruction.no_quarter_kernel_return
theorem no_quarter_kernel_return (Q : Horizontal →L[ℝ] Horizontal)
    {w : ℝ} (hw : 0 < w)
    (hquad : Q * Q = (-(w ^ 2)) • (1 : Horizontal →L[ℝ] Horizontal)) :
    ¬ (∀ x y, normSq x < 1 → normSq y < 1 →
      kernel ((NormedSpace.exp ((Real.pi / (2 * w)) • Q)) x)
        ((NormedSpace.exp ((Real.pi / (2 * w)) • Q)) y) = kernel x y) := by
  intro hreturn
  let R := ConjunctiveReturn.normalized Q w
  have hR : R * R = -1 := ConjunctiveReturn.normalized_mul Q hw hquad
  have hK : ∀ x y, normSq x < 1 → normSq y < 1 →
      kernel (R x) (R y) = kernel x y := by
    simpa only [euler_quarter Q hw hquad] using hreturn
  apply OctonionicQuadraticReturnRigidity.no_local_kernel_return_square_at_one
    R.toLinearMap hK
  have h := congrArg (fun T : Horizontal →L[ℝ] Horizontal =>
    T OctonionicCubicEndpoint.one) hR
  exact h

/-- Full flow exactness supplies its own forbidden quarter event. -/
-- Review role: MAIN | OctonionicEulerReturnObstruction.no_exact_euler_flow
theorem no_exact_euler_flow (Q : Horizontal →L[ℝ] Horizontal)
    {w : ℝ} (hw : 0 < w)
    (hquad : Q * Q = (-(w ^ 2)) • (1 : Horizontal →L[ℝ] Horizontal)) :
    ¬ (∀ t : ℝ, ∀ x y, normSq x < 1 → normSq y < 1 →
      kernel ((NormedSpace.exp (t • Q)) x)
        ((NormedSpace.exp (t • Q)) y) = kernel x y) := by
  intro hreturn
  exact no_quarter_kernel_return Q hw hquad (hreturn (Real.pi / (2 * w)))

open Drk.DRK

/-- The actual carried-kernel transition supplies exactness for its own
exponential readout. A nonzero Euler generator on that same real carrier
cannot realize its quarter event. -/
-- Review role: MAIN | OctonionicEulerReturnObstruction.no_quarter_transition
theorem no_quarter_transition {State : Type*}
    (kernelIn : State → Horizontal → Horizontal → Horizontal)
    (extra : State → Prop) (Q : State → Horizontal →L[ℝ] Horizontal)
    (time : State → ℝ) (next : State → State)
    (D : (OctonionicQuadraticReturnRigidity.proposal kernelIn extra
      (fun s x => (NormedSpace.exp (time s • Q s) : Horizontal →L[ℝ] Horizontal) x)
      next).AdmittedDomain)
    {s t : State} {w : ℝ} (hw : 0 < w)
    (hquad : Q s * Q s = (-(w ^ 2)) • (1 : Horizontal →L[ℝ] Horizontal))
    (htime : time s = Real.pi / (2 * w)) : ¬ D.Transition s t := by
  intro h
  have hreturn := CarriedKernelReturn.exact_return_of_transition _ _ kernelIn extra
    (fun s x => (NormedSpace.exp (time s • Q s) : Horizontal →L[ℝ] Horizontal) x)
    next D h
  apply no_quarter_kernel_return (Q s) hw hquad
  intro x y _ _
  simpa only [htime] using hreturn x y

end Drk.FPL.OctonionicEulerReturnObstruction
