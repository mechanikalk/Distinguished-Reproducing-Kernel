import Drk.Papers.NoFreeParameters.CompactReproductiveClosure

open Drk.FPL.CompactReproductiveClosure

#print axioms compact_recursive_closure
#print axioms compact_recursive_response
#print axioms compact_recursive_section_return
#print axioms compact_dimension_selection

-- Acceptance supplies an actual compact witness; no noncompact branch occurs.
example : (Drk.FPL.IntrinsicPhaseSuccessor.gluedDomain true Unit).ReproductiveBranch :=
  (compact_recursive_closure Unit).1

-- Selection is tested over all dimensions, not encoded by a Fin 2 input.
example (m : ℕ) (hm : m ≠ 2) :
    ¬ ∃ (S : Type) (u v : Drk.FPL.GlobalReturnSelection.Coordinate m)
      (kernelIn : S → Drk.FPL.GlobalReturnSelection.Kernel m)
      (extra : S → Prop) (next : S → S)
      (D : (Drk.FPL.GlobalReturnSelection.proposal true m u v kernelIn extra next).AdmittedDomain),
        (∑ i, Complex.normSq (u i) = 1) ∧
        (Drk.FPL.CommutatorSelection.tangentGenerator u v).trace = 0 ∧
        D.ReproductiveBranch := by
  intro h
  exact hm ((compact_dimension_selection m).mp h)
