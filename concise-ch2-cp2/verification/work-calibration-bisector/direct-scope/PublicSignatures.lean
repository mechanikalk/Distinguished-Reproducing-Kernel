import Concise.ConstructiveScopeCompleteness
import Concise.ConstructiveScopeLegacy
set_option pp.universes true
set_option format.width 120
#check @Concise.ConstructiveScope.Supported
#check @Concise.ConstructiveScope.supported_of_check
#check @Concise.ConstructiveScope.check_of_supported
#check @Concise.ConstructiveScope.remove_append
#check @Concise.ConstructiveScope.remove_absent
#check @Concise.ConstructiveScope.remove_idempotent
#check @Concise.ConstructiveScope.remove_commute
#check @Concise.ConstructiveScope.termRegisters_substitute
#check @Concise.ConstructiveScope.formulaRegisters_substitute
#check @Concise.ConstructiveScope.substituteA_of_not_mem
#check @Concise.ConstructiveScope.supported_substitute
#check @Concise.ConstructiveScope.formulaNodes
#check @Concise.ConstructiveScope.formulaNodes_substitute
#check @Concise.ConstructiveScope.closedValue_of_registers_nil
#check @Concise.ConstructiveScope.infer_closed_of_values
#check @Concise.ConstructiveScope.children_from_derivations
#check @Concise.ConstructiveScope.derivation
#check @Concise.ConstructiveScope.complete
#print axioms Concise.ConstructiveScope.supported_of_check
#print axioms Concise.ConstructiveScope.check_of_supported
#print axioms Concise.ConstructiveScope.remove_append
#print axioms Concise.ConstructiveScope.remove_absent
#print axioms Concise.ConstructiveScope.remove_idempotent
#print axioms Concise.ConstructiveScope.remove_commute
#print axioms Concise.ConstructiveScope.termRegisters_substitute
#print axioms Concise.ConstructiveScope.formulaRegisters_substitute
#print axioms Concise.ConstructiveScope.substituteA_of_not_mem
#print axioms Concise.ConstructiveScope.supported_substitute
#print axioms Concise.ConstructiveScope.formulaNodes_substitute
#print axioms Concise.ConstructiveScope.closedValue_of_registers_nil
#print axioms Concise.ConstructiveScope.infer_closed_of_values
#print axioms Concise.ConstructiveScope.children_from_derivations
#print axioms Concise.ConstructiveScope.derivation
#print axioms Concise.ConstructiveScope.complete
#check @Concise.ScopeCompletenessLegacy.supported_iff
#print axioms Concise.ScopeCompletenessLegacy.supported_iff
#check @Concise.ScopeCompletenessLegacy.input_iff
#print axioms Concise.ScopeCompletenessLegacy.input_iff
#check @Concise.ScopeCompletenessLegacy.complete_with_legacy_inputs
#print axioms Concise.ScopeCompletenessLegacy.complete_with_legacy_inputs
