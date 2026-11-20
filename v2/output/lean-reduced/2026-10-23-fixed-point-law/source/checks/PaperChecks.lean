import Drk

/-!
Focused axiom checks for the current fixed-point-law manuscript.
Every declaration below is an existing theorem; this file introduces no
new mathematical premise, implementation, or proof. See paper-claims.json
for claim correspondence and analytic-only coverage limits.
-/

-- Four-family selection certificate
#print axioms Drk.FPL.ConstructedCandidateExclusion.compact_four_family_certificate

-- Real homogeneous exclusion, all degrees p >= 2 and projective degree n+1
#print axioms Drk.FPL.RealHomogeneousPowerReturn.admitted_empty
#print axioms Drk.FPL.RealHomogeneousPowerReturn.dimension_degree_admitted_empty

-- Quaternionic homogeneous norm-cubic exact-return exclusion
#print axioms Drk.FPL.QuaternionicCandidateRuleExclusion.no_transition

-- Octonionic affine norm-cubic empty admission
#print axioms Drk.FPL.OctonionicConvolutionReturn.compact_admitted_empty

-- Generated carrier exhaustion, trace-balanced reduction, and dimension selection
#print axioms Drk.FPL.ActualGeneratedCarrier.pair_span_eq_top_of_actual_output
#print axioms Drk.FPL.CommutatorSelection.balanced_generator_eq_pairBlock
#print axioms Drk.FPL.ConstructedSelection.unit_trace_admission_iff_dimension_two

-- Recovery of phase and identification of the admitted return
#print axioms Drk.FPL.SelectedGeneratorIdentification.selected_admitted_identification

-- Unique history for the full generating specification
#print axioms Drk.FPL.ConstructedUniqueness.exists_unique_history

-- Independent compact recursive closure and ten-dimensional section return
#print axioms Drk.FPL.CompactReproductiveClosure.compact_recursive_closure
#print axioms Drk.FPL.CompactReproductiveClosure.compact_recursive_section_return

-- Directional phase-connection coefficient from the actual maintained kernel
#print axioms Drk.FPL.KernelPhaseConnection.actual_coefficient_eq

-- Finite evaluations equal the actual output, realize it, and transport covariantly
#print axioms Drk.FPL.GeneratedSectionPresentations.value_eq_actual_output
#print axioms Drk.FPL.GeneratedSectionPresentations.presentations_realize
#print axioms Drk.FPL.GeneratedSectionPresentations.value_covariant

-- Full specification, actual output, and presentation limit identify the same successor
#print axioms Drk.FPL.ReproductiveSpecificationSymmetry.specification_iff_actual_output
#print axioms Drk.FPL.ReproductiveSpecificationSymmetry.recursive_specification
#print axioms Drk.FPL.ReproductiveSpecificationSymmetry.specification_iff_presentation_limit

-- Two-event content and four-event recurrence
#print axioms Drk.FPL.SuccessiveReturnEvaluation.actual_two_content
#print axioms Drk.FPL.SuccessiveReturnEvaluation.actual_four_successors

-- Covariance of companion, generator, and actual successor under unitary chart transport
#print axioms Drk.FPL.ActualSuccessorCovariance.companion_unitary_covariance
#print axioms Drk.FPL.ActualSuccessorCovariance.sharedReturn_covariance
#print axioms Drk.FPL.ActualSuccessorCovariance.glued_successor_covariance

-- Rank ten, spanning kernel sections, reproducing Gram structure, and actual unitary content transport
#print axioms Drk.FPL.CompactCubicSections.sectionSpace_finrank
#print axioms Drk.FPL.CompactCubicSections.kernel_sections_span_eq
#print axioms Drk.FPL.CompactReproductiveHilbert.carrier_reproducing
#print axioms Drk.FPL.CompactReproductiveHilbert.carrier_kernel_gram
#print axioms Drk.FPL.CompactReproductiveHilbert.successor_content_unitary

-- Homogeneous compact return, section transport, and all-chart kernel transition
#print axioms Drk.FPL.CompactHomogeneousReturn.homogeneousKernel_return
#print axioms Drk.FPL.CompactHomogeneousReturn.homogeneous_section_transport
#print axioms Drk.FPL.CompactHomogeneousReturn.kernel_all_charts
#print axioms Drk.FPL.ProjectiveKernelTransport.kernel_covariance

-- Hermitian label Hamiltonian, Euler exponential, exact event, cycle, and regeneration
#print axioms Drk.FPL.HamiltonianReturn.hamiltonian_isHermitian
#print axioms Drk.FPL.HamiltonianReturn.actual_exponential_formula
#print axioms Drk.FPL.HamiltonianReturn.actual_exponential_return
#print axioms Drk.FPL.HamiltonianReturn.actual_exponential_cycle
#print axioms Drk.FPL.HamiltonianReturn.actual_hamiltonian_regenerated

