import Drk.Papers.NoFreeParameters.ActualGeneratedCarrier
import Drk.Papers.NoFreeParameters.ActualPresentationNaturality

/-!
The same actual complex return preserves both signed kernel faces.

For a nonzero determinant degree, exact matrix return of either explicit
signed kernel is equivalent to the same unitary equation. Thus returning one
face already forces return of both; no second return premise is supplied.
The generator of every implemented admitted state and every event of its
actual recursive history therefore preserves both canonical cubic kernels
and transports their kernel sections by the same matrix.

These are simultaneous kernel and section identities. They do not redefine
kernel preservation as joint admission, identify the two different kernels,
or transfer arbitrary carried content between their different section spaces.
-/

noncomputable section
namespace Drk.FPL.ConstructedDualReturn

open Matrix KernelJetCarrier KernelSectionTransport
open GlobalReturnSuccessor IntrinsicPhaseSuccessor

section MatrixReturn

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrices preserving the exact signed kernel, without rescaling its values. -/
-- Review role: SUPPORT | ConstructedDualReturn.matrixStabilizer
def matrixStabilizer (compact : Bool) (p : ℕ) : Set (Matrix n n ℂ) :=
  {R | ∀ z w, kernel compact p (R.mulVec z) (R.mulVec w) = kernel compact p z w}

/-- Each signed stabilizer is described by the identical unitary equation. -/
-- Review role: BRIDGE | ConstructedDualReturn.mem_matrixStabilizer_iff_unitary
theorem mem_matrixStabilizer_iff_unitary (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (R : Matrix n n ℂ) : R ∈ matrixStabilizer compact p ↔ R.conjTranspose * R = 1 :=
  KernelReturnRigidity.kernel_return_iff_unitary compact p hp R

/-- Compact and noncompact matrix stabilizers coincide for the same nonzero degree. -/
-- Review role: MAIN | ConstructedDualReturn.signed_matrixStabilizers_eq
theorem signed_matrixStabilizers_eq (p : ℕ) (hp : p ≠ 0) :
    (matrixStabilizer true p : Set (Matrix n n ℂ)) = matrixStabilizer false p := by
  ext R
  exact (mem_matrixStabilizer_iff_unitary true p hp R).trans
    (mem_matrixStabilizer_iff_unitary false p hp R).symm

/-- One exact signed return forces both kernel identities for that SAME matrix. -/
-- Review role: MAIN | ConstructedDualReturn.both_returns_of_one_return
theorem both_returns_of_one_return (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (R : Matrix n n ℂ)
    (hreturn : ∀ z w, kernel compact p (R.mulVec z) (R.mulVec w) = kernel compact p z w) :
    ∀ sign : Bool, ∀ z w,
      kernel sign p (R.mulVec z) (R.mulVec w) = kernel sign p z w := by
  have hR := KernelReturnRigidity.unitary_of_kernel_return compact p hp R hreturn
  exact fun sign => kernel_unitary_invariant sign p R hR

/-- The same matrix returning one face gives exact return and kernel-section
transport on both faces, with no separately chosen section operator. -/
-- Review role: MAIN | ConstructedDualReturn.both_kernel_sections_of_one_return
theorem both_kernel_sections_of_one_return (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (R : Matrix n n ℂ)
    (hreturn : ∀ z w, kernel compact p (R.mulVec z) (R.mulVec w) = kernel compact p z w) :
    R.conjTranspose * R = 1 ∧
      ∀ sign : Bool,
        (∀ z w, kernel sign p (R.mulVec z) (R.mulVec w) = kernel sign p z w) ∧
        ∀ w, pullback R (kernelSection sign p w) = kernelSection sign p (R.mulVec w) :=
  ⟨KernelReturnRigidity.unitary_of_kernel_return compact p hp R hreturn,
    fun sign => ⟨both_returns_of_one_return compact p hp R hreturn sign,
      pullback_section sign p R⟩⟩

end MatrixReturn

/-- The required predecessor of one admitted constructor state supplies the
actual return. Both signed kernels are then preserved by its same generator,
before any dimension, unit-anchor, or trace-balance condition is imposed. -/
-- Review role: MAIN | ConstructedDualReturn.admitted_constructor_returns_both
theorem admitted_constructor_returns_both
    (compact : Bool) (m : ℕ) {S : Type*}
    (u v : GlobalReturnSelection.Coordinate m)
    (kernelIn : S → GlobalReturnSelection.Kernel m)
    (extra : S → Prop) (next : S → S)
    (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain)
    {s : S} (hs : D.admitted s) :
    ∀ sign : Bool, ∀ z w,
      kernel sign (m + 1) ((CommutatorSelection.tangentGenerator u v).mulVec z)
          ((CommutatorSelection.tangentGenerator u v).mulVec w) =
        kernel sign (m + 1) z w := by
  obtain ⟨p, hp, hout⟩ := D.prior hs
  have hQ := ActualGeneratedCarrier.unitary_of_actual_output
    compact m u v kernelIn extra next (D.carries hp).1 hout
  exact fun sign => kernel_unitary_invariant sign (m + 1) _ hQ

/-- Every admitted implemented input supplies one unitary return preserving
both cubic kernels and transporting each face's kernel sections. The sign
index of its actual state is retained throughout. -/
-- Review role: MAIN | ConstructedDualReturn.admitted_dual_return
theorem admitted_dual_return {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    (stateGenerator s).conjTranspose * stateGenerator s = 1 ∧
      ∀ sign : Bool,
        (∀ z w, kernel sign 3 ((stateGenerator s).mulVec z) ((stateGenerator s).mulVec w) =
          kernel sign 3 z w) ∧
        ∀ w, pullback (stateGenerator s) (kernelSection sign 3 w) =
          kernelSection sign 3 ((stateGenerator s).mulVec w) := by
  have hQ : (stateGenerator s).conjTranspose * stateGenerator s = 1 :=
    sharedReturn_unitary s.phase s.direction hs.2.1 hs.2.2
  exact ⟨hQ, fun sign => ⟨kernel_unitary_invariant sign 3 _ hQ,
    pullback_section sign 3 _⟩⟩

/-- At every actual recursive event the regenerated matrix is the original
one, and it preserves both faces. Exact pair output and continued admission
concern the original signed state history; no opposite-face state is invented. -/
-- Review role: MAIN | ConstructedDualReturn.recursive_dual_return
theorem recursive_dual_return {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (r : ℕ) :
    let t := ((gluedProposal compact Index).successor^[r]) s
    GluedAdmitted compact Index t ∧
      (gluedProposal compact Index).action t =
        some (kernel compact 3, ((gluedProposal compact Index).successor^[r + 1]) s) ∧
      stateGenerator t = stateGenerator s ∧
      (stateGenerator t).conjTranspose * stateGenerator t = 1 ∧
      ∀ sign : Bool,
        (∀ z w, kernel sign 3 ((stateGenerator t).mulVec z) ((stateGenerator t).mulVec w) =
          kernel sign 3 z w) ∧
        ∀ w, pullback (stateGenerator t) (kernelSection sign 3 w) =
          kernelSection sign 3 ((stateGenerator t).mulVec w) := by
  dsimp only
  have ht := Drk.DRK.RecursiveResponse.orbit_admitted (gluedProposal compact Index)
    (gluedDomain compact Index) (glued_branch compact Index) hs r
  have hdual := admitted_dual_return ht
  exact ⟨ht, Drk.DRK.RecursiveResponse.orbit_output (gluedProposal compact Index)
    (gluedDomain compact Index) (glued_branch compact Index) hs r,
    ActualPresentationNaturality.generatorReadout_orbit hs r, hdual.1, hdual.2⟩

end Drk.FPL.ConstructedDualReturn
