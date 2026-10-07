import Drk.Papers.NoFreeParameters.GeneratedSectionPresentations

open Drk.FPL.GeneratedSectionPresentations

#print axioms expansion_nonempty
#print axioms transported_expansion
#print axioms value_eq_actual_output
#print axioms presentations_realize
#print axioms recursive_value_exact
#print axioms presentation_witness
#print axioms value_covariant
#print axioms presentation_covariant
#print axioms phase_presentation_covariant
#print axioms presentation_witness_ne_zero

-- All input expansions, rather than one selected decomposition, compute
-- the same nonzero raw witness of the actual produced content.
example (compact : Bool)
    (p : Presentation (Drk.FPL.RecursivePhaseWitness.phaseSeed compact (-1)))
    (q : Presentation (Drk.FPL.RecursivePhaseWitness.phaseSeed compact 1)) :
    (((value _ p).2.content () : Drk.FPL.GlobalReturnSuccessor.Section) ![0, (1 / 2 : ℂ)] *
        ((value _ q).2.content () : Drk.FPL.GlobalReturnSuccessor.Section) 0 -
      ((value _ q).2.content () : Drk.FPL.GlobalReturnSuccessor.Section) ![0, (1 / 2 : ℂ)] *
        ((value _ p).2.content () : Drk.FPL.GlobalReturnSuccessor.Section) 0) ≠ 0 :=
  presentation_witness_ne_zero compact p q
