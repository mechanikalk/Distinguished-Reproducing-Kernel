import Drk.Papers.Logicality

/-! Axiom audit of the complete current construction, not a weak closure API. -/

#print axioms Drk.Logicality.Datum.proposal_eq_evaluated
#print axioms Drk.Logicality.Datum.action_eq_evaluated
#print axioms Drk.Logicality.Datum.basis_ne_zero
#print axioms Drk.Logicality.Datum.admissible_iff
#print axioms Drk.Logicality.Datum.admissible_iff_carriage
#print axioms Drk.Logicality.Datum.output_iff_action
#print axioms Drk.Logicality.Datum.output_iff_evaluated_limit
#print axioms Drk.Logicality.Datum.output_basis
#print axioms Drk.Logicality.Datum.output_admissible
#print axioms Drk.Logicality.Datum.output_unique
#print axioms Drk.Logicality.Datum.exists_unique_output
#print axioms Drk.Logicality.Datum.nonempty
#print axioms Drk.Logicality.Datum.admissible_iff_reproduces
#print axioms Drk.Logicality.Datum.admissible_iff_prior_event
#print axioms Drk.Logicality.Datum.event_endpoints
#print axioms Drk.Logicality.Datum.event_iff_exact_action
#print axioms Drk.Logicality.Datum.event_output_unique
#print axioms Drk.Logicality.Datum.admitted_carries
#print axioms Drk.Logicality.Datum.admitted_internal_basis
#print axioms Drk.Logicality.Datum.reproductionFailure_impossible
#print axioms Drk.Logicality.Datum.admissionFailure_iff_not_reproduces

#print axioms Drk.Logicality.Datum.drk_branch
#print axioms Drk.Logicality.Datum.admissible_iff_drk
#print axioms Drk.Logicality.Datum.event_iff_drk
#print axioms Drk.Logicality.Datum.reproduces_iff_drk
#print axioms Drk.Logicality.Datum.admitted_image_eq

#print axioms Drk.Logicality.Datum.rule_endpoints
#print axioms Drk.Logicality.Datum.rule_serial
#print axioms Drk.Logicality.Datum.rule_predecessor
#print axioms Drk.Logicality.Datum.rule_functional
#print axioms Drk.Logicality.Datum.derivation_admissible
#print axioms Drk.Logicality.Datum.derivation_reproduces
#print axioms Drk.Logicality.Datum.formalClosure_iff_admissible

/-! Regression checks for the precise specification failure found in the audit.
The public datum cannot accept an independent action, basis or admission set.
The removed toy models and unrelated logic bridges must stay out of its API. -/
run_cmd do
  let env ← Lean.getEnv
  let fields := Lean.getStructureFields env `Drk.Logicality.Datum
  unless fields == #[`compact, `Index] do
    throwError "Logicality.Datum acquired independent fields: {fields}"
  for name in #[`Drk.Logicality.Data, `Drk.Logicality.setData,
      `Drk.Logicality.ofDRK, `Drk.Logicality.Data.StructuralSolution,
      `Drk.Logicality.Diagnostics.stationary,
      `Drk.Logicality.WitnessDiagnostics.payloadData,
      `Drk.Logicality.SemanticBridge.datum,
      `Drk.Logicality.ObjectLogic.no_fresh_authority] do
    if env.contains name then
      throwError "Superseded weak Logicality declaration is reachable: {name}"

-- A pair-valued action alone cannot supply this witness: the entire source
-- specification, including all indexed section presentations, is required.
example (D : Drk.Logicality.Datum) (s : D.State)
    (y : Drk.Logicality.Datum.Basis × D.State) :
    D.Output s y ↔ Drk.FPL.ReproductiveSpecificationSymmetry.Specification s y := Iff.rfl

-- Both compactness signs have an actual admitted whole-state cycle. This uses
-- the full evaluated construction, not a specially invented stationary action.
example (compact : Bool) (Index : Type*) :
    let D : Drk.Logicality.Datum := ⟨compact, Index⟩
    ∃ s, D.Admissible s ∧ D.orbit 4 s = s := by
  dsimp only
  let D : Drk.Logicality.Datum := ⟨compact, Index⟩
  obtain ⟨s, hs⟩ := D.nonempty
  exact ⟨s, hs, D.four_returns hs⟩
