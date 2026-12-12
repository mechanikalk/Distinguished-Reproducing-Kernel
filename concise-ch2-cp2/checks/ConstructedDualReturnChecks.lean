import Drk.Papers.NoFreeParameters.ConstructedDualReturn

open Drk.FPL ConstructedDualReturn
open GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier

#print axioms mem_matrixStabilizer_iff_unitary
#print axioms signed_matrixStabilizers_eq
#print axioms both_returns_of_one_return
#print axioms both_kernel_sections_of_one_return
#print axioms admitted_constructor_returns_both
#print axioms admitted_dual_return
#print axioms recursive_dual_return

-- The arbitrary-dimensional constructor supplies the shared symmetry before
-- the selection theorem fixes the dimension; no second-face return is assumed.
example (compact : Bool) (m : ℕ) {S : Type*}
    (u v : GlobalReturnSelection.Coordinate m)
    (kernelIn : S → GlobalReturnSelection.Kernel m)
    (extra : S → Prop) (next : S → S)
    (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain)
    {s : S} (hs : D.admitted s) :
    ∀ sign : Bool, ∀ z w,
      kernel sign (m + 1) ((CommutatorSelection.tangentGenerator u v).mulVec z)
        ((CommutatorSelection.tangentGenerator u v).mulVec w) =
      kernel sign (m + 1) z w :=
  admitted_constructor_returns_both compact m u v kernelIn extra next D hs

-- An actually admitted source needs no opposite-face state to obtain both
-- kernel and section transport identities for its generated matrix.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (sign : Bool) :
    ∀ z w, kernel sign 3 ((stateGenerator s).mulVec z) ((stateGenerator s).mulVec w) =
      kernel sign 3 z w :=
  ((admitted_dual_return hs).2 sign).1
