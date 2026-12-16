import Drk.Papers.NoFreeParameters.ConstructedKernelReturnConnections

noncomputable section
open Drk.FPL.ConstructedKernelReturnConnections
open Quaternion

#print axioms chn_is_carried_return
#print axioms quaternionic_kernel_nonzero
#print axioms quaternionic_quadratic_of_transition
#print axioms quaternionic_dimension_le_two_of_branch
#print axioms quaternionic_higher_dimension_no_branch
#print axioms octonionic_kernel_nonzero
#print axioms octonionic_no_transition
#print axioms octonionic_no_branch

-- Each actual transition, with its own state-dependent pair, supplies Q²=-I.
example (compact : Bool) (m : ℕ) {S : Type*}
    (ki : S → (Fin m → ℍ) → (Fin m → ℍ) → ℍ)
    (extra : S → Prop) (u v : S → Fin m → ℍ) (next : S → S)
    (D : (quaternionicProposal compact ki extra u v next).AdmittedDomain)
    (B : D.ReproductiveBranch) {s : S} (hs : D.admitted s) (x : Fin m → ℍ) :
    Drk.FPL.QuaternionicPairKernelReturn.generator (u s) (v s)
      (Drk.FPL.QuaternionicPairKernelReturn.generator (u s) (v s) x) = (-1 : ℝ) • x := by
  obtain ⟨t, ht⟩ := B.continues hs
  exact quaternionic_quadratic_of_transition compact ki extra u v next D ht x

-- Neither pure coefficient z nor the rest of the successor is frozen.
example {S : Type*}
    (ki : S → Drk.FPL.OctonionicBoundaryObstruction.Horizontal →
      Drk.FPL.OctonionicBoundaryObstruction.Horizontal →
      Drk.FPL.OctonionicBoundaryObstruction.Horizontal)
    (extra : S → Prop) (z : S → Drk.FPL.OctonionicBoundaryObstruction.Vertical)
    (next : S → S) (s : S) :
    (octonionicProposal ki extra z next).action s =
      some ((fun p q => ki s
        (Drk.FPL.OctonionicScalarJetTransport.rightGenerator (z s) p)
        (Drk.FPL.OctonionicScalarJetTransport.rightGenerator (z s) q)), next s) := rfl

-- Empty admission does not supply a branch. A single admitted event would
-- already contradict the required prior transition of this same action.
example {S : Type*}
    (ki : S → Drk.FPL.OctonionicBoundaryObstruction.Horizontal →
      Drk.FPL.OctonionicBoundaryObstruction.Horizontal →
      Drk.FPL.OctonionicBoundaryObstruction.Horizontal)
    (extra : S → Prop) (z : S → Drk.FPL.OctonionicBoundaryObstruction.Vertical)
    (next : S → S) (D : (octonionicProposal ki extra z next).AdmittedDomain)
    (s : S) : ¬ D.admitted s := by
  intro hs
  obtain ⟨p, hp, hout⟩ := D.prior hs
  exact octonionic_no_transition ki extra z next D p s ⟨hp, hout, hs⟩
