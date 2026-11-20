import Drk.Papers.Logicality

/-! Full-datum admission reflection and whole-witness evaluation. These audit
construction-side obligations, not an internal arithmetic or truth interpretation. -/

#print axioms Drk.Logicality.Datum.generator_direction
#print axioms Drk.Logicality.Datum.successor_direction_normSq
#print axioms Drk.Logicality.Datum.successor_validFrame_iff
#print axioms Drk.Logicality.Datum.successor_admissible_iff
#print axioms Drk.Logicality.Datum.orbit_admissible_iff
#print axioms Drk.Logicality.Datum.orbit_admissionFailure_iff
#print axioms Drk.Logicality.Datum.orbit_reproduces_iff

#print axioms Drk.Logicality.Datum.evaluateWitness_eq_generated
#print axioms Drk.Logicality.Datum.evaluateWitness_eq_actual
#print axioms Drk.Logicality.Datum.evaluateWitness_independent
#print axioms Drk.Logicality.Datum.evaluateWitness_admissible_iff
#print axioms Drk.Logicality.Datum.evaluateWitness_specification_iff
#print axioms Drk.Logicality.Datum.output_iff_admitted_evaluation
#print axioms Drk.Logicality.Datum.admitted_evaluation_internal_basis
#print axioms Drk.Logicality.Datum.distinct_basis_excludes_output
#print axioms Drk.Logicality.Datum.history_iff_evaluations
#print axioms Drk.Logicality.Datum.evaluated_history_identification
#print axioms Drk.Logicality.Datum.derivation_admission_iff
#print axioms Drk.Logicality.Datum.derivation_internal_basis

-- These signatures intentionally have no assumed source admission.
example (D : Drk.Logicality.Datum) (s : D.State) (n : ℕ) :
    D.Admissible (D.orbit n s) ↔ D.Admissible s :=
  D.orbit_admissible_iff s n

example (D : Drk.Logicality.Datum) (s : D.State)
    (p : Drk.FPL.GeneratedSectionPresentations.Presentation s) :
    D.Admissible (D.evaluateWitness s p).2 ↔ D.Admissible s :=
  D.evaluateWitness_admissible_iff s p
