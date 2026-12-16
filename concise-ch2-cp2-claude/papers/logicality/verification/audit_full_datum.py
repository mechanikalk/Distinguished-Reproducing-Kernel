#!/usr/bin/env python3
"""Inventory the full-datum repair and verify its source/import boundaries.

Run after the Lean checks. This script audits source provenance and inventory;
it does not substitute for Lean or for the clause-by-clause review.
"""
from pathlib import Path
import hashlib
import json
import re
import tarfile

ROOT = Path(__file__).resolve().parents[3]
OUT = ROOT / 'papers/logicality/verification'
ENTRY = 'Drk.Papers.Logicality'
MODULES = ['Core', 'DRKBridge', 'Presentation', 'History', 'Symmetry', 'DomainSelection', 'AdmissionReflection', 'WitnessEvaluation',
           'NativeEquations', 'NativeCoding', 'InternalEquationPacket', 'NativeSubstitution',
           'NativeArithmetic', 'ArithmeticCoding', 'ArithmeticProofChecking', 'ArithmeticWitness',
           'NativeExecution', 'NativeQuantifiers', 'ArithmeticRelations', 'CheckerClauses',
           'TraceSequence', 'ClosedEvaluationTrace', 'SubstitutionTrace',
           'EquationSubstitutionTrace', 'ProofCheckTrace', 'UniformProofTrace',
           'FormulaCoding', 'FormulaDiagonal', 'FormulaWitness', 'FormulaScope',
           'QuantifiedProofChecking', 'FormulaSubstitutionTrace', 'UniformQuantifiedProofTrace',
           'GodelIncompleteness', 'GodelAuthorityWitness',
           'BoundedProofChecking', 'TraceScope', 'TraceProofCoding',
           'TraceFormulaDerivations', 'InternalRepresentation',
           'KernelOrbit', 'ReproductiveSatisfaction', 'TraceProofCanonical',
           'TraceConstructorGraphs', 'TraceProofRows', 'UniformTraceProof',
           'TraceSelfRepresentation', 'GodelTraceIncompleteness']
REMOVED = ['ConstructedBridge', 'Diagnostics', 'RepresentativeTransport',
           'SpecifiedConstruction', 'ObjectLogic', 'SemanticBridge', 'WitnessDiagnostics']
DECL = re.compile(r'^[ \t]*(?:(?:@\[[^\]]*\]|private|protected|noncomputable)\s+)*'
                  r'(def|abbrev|structure|inductive|theorem|lemma)\s+([^\s:(]+)', re.M)


def record(path):
    p = ROOT / path
    b = p.read_bytes()
    return {'path': str(path), 'sha256': hashlib.sha256(b).hexdigest(), 'bytes': len(b)}


def declarations(source, path):
    ns, contexts = [], {}
    for i, line in enumerate(source.splitlines(), 1):
        if m := re.match(r'^namespace (\S+)', line):
            ns.append(m[1])
        if m := re.match(r'^end (\S+)', line):
            if ns and m[1] == ns[-1]:
                ns.pop()
        contexts[i] = '.'.join(ns)
    result = []
    for m in DECL.finditer(source):
        # A multiline attribute belongs to the declaration on its last line.
        line = source.count('\n', 0, m.start(1)) + 1
        name = '.'.join(x for x in [contexts[line], m[2]] if x)
        result.append({'name': name, 'kind': m[1], 'path': path, 'line': line})
    return result


def imports(module):
    path = ROOT / (module.replace('.', '/') + '.lean')
    if not path.exists():
        return []
    return re.findall(r'^import\s+(\S+)', path.read_text(), re.M)


def closure(entry):
    seen, edges, pending = set(), [], [entry]
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        if not (ROOT / (module.replace('.', '/') + '.lean')).exists():
            continue
        seen.add(module)
        for imp in imports(module):
            if (ROOT / (imp.replace('.', '/') + '.lean')).exists():
                edges.append([module, imp])
                pending.append(imp)
    return sorted(seen), sorted(edges)


DISPOSITION = {
    'Core': 'Removed weak constructors and statements; replaced with complete constructed Output, derived admission, exact events and reproduction.',
    'DRKBridge': 'Removed arbitrary proposal/domain constructors and reverse conversion; replaced with readout of the same complete datum.',
    'Presentation': 'Removed independently selected domain/rules and compatibility assumptions; replaced with full-event derivations.',
    'ConstructedBridge': 'Removed weak-interface wrapper; evaluated identity is in Core and actual cyclic return is in History.',
    'SpecifiedConstruction': 'Removed weak-interface wrapper; valid full-specification results now enter Core, History and Symmetry directly.',
    'DomainSelection': 'Replaced with direct existing selection theorems and identification of the same implemented whole-state history.',
    'RepresentativeTransport': 'Removed arbitrary-equivalence transport; full unitary covariance is supplied by the existing specification proofs.',
    'Diagnostics': 'Removed. These weak or nonreproductive examples are not counterexamples to the full reproductive datum.',
    'ObjectLogic': 'Removed. Detached propositional statements do not interpret the paper logical-authority predicates.',
    'SemanticBridge': 'Removed. An independently chosen model or semantic domain is not derived from the full reproduction.',
    'WitnessDiagnostics': 'Removed. Identity payload/status examples provide no full-datum witness or consistency counterexample.',
}

# Each entry records direct proof suppliers or definitions used in the review.
# These are semantic audit annotations, not a generated kernel dependency trace.
SUPPLIERS = {

 'generator_direction': ['CarriedAnchorFrame.companion_orthogonal', 'CarriedAnchorFrame.tangentGenerator_eq_pairBlock', 'CommutatorSelection.pairBlock_mulVec; off-domain calculation, no unit-frame hypothesis'],
 'successor_direction_normSq': ['Datum.generator_direction', 'Actual companion formula and multiplicativity of complex norm square'],
 'successor_validFrame_iff': ['Datum.successor_direction_normSq', 'Actual unchanged phase', 'Cubic equation r^3 = 1 implies r = 1'],
 'successor_admissible_iff': ['Datum.successor_validFrame_iff', 'GlobalReturnSuccessor.sharedReturn_unitary', 'KernelSectionTransport.kernel_unitary_invariant', 'Recovery of input kernel by inverse of the same return', 'Datum.admissible_iff'],
 'orbit_admissible_iff': ['Datum.successor_admissible_iff', 'Induction on actual successor iteration; no initial admission premise'],
 'orbit_admissionFailure_iff': ['Datum.orbit_admissible_iff'],
 'orbit_reproduces_iff': ['Datum.orbit_admissible_iff', 'Datum.admissible_iff_reproduces'],
 'evaluateWitness': ['Datum.construction.evaluate with the same input internal kernel and all-section presentation'],
 'evaluateWitness_eq_generated': ['GeneratedConstructionIdentification.construction definition; state update with its own kernel is identical'],
 'evaluateWitness_eq_actual': ['Datum.evaluateWitness_eq_generated', 'GeneratedSectionPresentations.value_eq_actual_output'],
 'evaluateWitness_independent': ['Datum.evaluateWitness_eq_actual'],
 'evaluateWitness_admissible_iff': ['Datum.evaluateWitness_eq_actual', 'Datum.successor_admissible_iff'],
 'evaluateWitness_specification_iff': ['ReproductiveSpecificationSymmetry.presentation_satisfies_specification', 'Datum.admissible_iff'],
 'output_iff_admitted_evaluation': ['Datum.output_unique', 'Datum.output_admissible', 'Datum.evaluateWitness_specification_iff', 'Datum.evaluateWitness_admissible_iff'],
 'admitted_evaluation_internal_basis': ['Datum.evaluateWitness_admissible_iff', 'Datum.output_basis', 'Datum.admitted_internal_basis'],
 'distinct_basis_excludes_output': ['Datum.output_basis; does not assert theory strengthening is a distinct kernel'],
 'history_iff_evaluations': ['Datum.output_iff_admitted_evaluation', 'GeneratedSectionPresentations.expansion_nonempty', 'Inductively derived renewed admission for the actual evaluations'],
 'evaluated_history_identification': ['Datum.history_iff_evaluations', 'Datum.history_identification'],
 'derivation_admission_iff': ['Datum.rule_endpoints', 'Induction over the existing full-event derivations'],
 'derivation_internal_basis': ['Datum.derivation_admission_iff', 'Datum.admitted_internal_basis'],
 'Datum': ['Construction parameters only: compact : Bool; Index : Type u'],
 'State': ['Drk.FPL.GlobalReturnSuccessor.State'],
 'Basis': ['Drk.FPL.GlobalReturnSuccessor.Kernel'],
 'construction': ['Drk.FPL.GeneratedConstructionIdentification.construction'],
 'proposal': ['Drk.FPL.IntrinsicPhaseSuccessor.gluedProposal'],
 'basis': ['Datum.proposal.kernel'], 'action': ['Datum.proposal.action'],
 'successor': ['Datum.proposal.successor'],
 'Output': ['Drk.FPL.ReproductiveSpecificationSymmetry.Specification (definitionally equal)'],
 'Admissible': ['Existence of Datum.Output'], 'Event': ['Datum.Output with exact returned Datum.basis'],
 'Reproduces': ['Existence of Datum.Event'], 'AdmissionFailure': ['Negation of Datum.Admissible'],
 'ReproductionFailure': ['Datum.Admissible and negation of Datum.Reproduces; subsequently proved impossible'],
 'proposal_eq_evaluated': ['Drk.FPL.GeneratedConstructionIdentification.proposal_eq_actual'],
 'action_eq_evaluated': ['Datum.proposal_eq_evaluated'], 'basis_ne_zero': ['Datum.proposal.kernel_ne_zero'],
 'admissible_iff': ['Specification input clause', 'Drk.FPL.ReproductiveSpecificationSymmetry.actual_output_satisfies'],
 'admissible_iff_carriage': ['Datum.admissible_iff', 'Existing gluedProposal.properlyCarries definition'],
 'output_iff_action': ['Datum.admissible_iff', 'Drk.FPL.ReproductiveSpecificationSymmetry.specification_iff_actual_output'],
 'output_iff_evaluated_limit': ['Datum.admissible_iff', 'Drk.FPL.GeneratedConstructionIdentification.presentations_eq', 'Drk.FPL.ReproductiveSpecificationSymmetry.specification_iff_presentation_limit'],
 'output_basis': ['Drk.FPL.ReproductiveSpecificationSymmetry.exact_return_and_admission'],
 'output_admissible': ['Drk.FPL.ReproductiveSpecificationSymmetry.exact_return_and_admission', 'Datum.admissible_iff'],
 'output_unique': ['Drk.FPL.ReproductiveSpecificationSymmetry.output_unique'],
 'exists_unique_output': ['Drk.FPL.ReproductiveSpecificationSymmetry.recursive_specification', 'Datum.admissible_iff'],
 'nonempty': ['Drk.FPL.ReproductiveSpecificationSymmetry.recursive_specification', 'Datum.admissible_iff'],
 'admissible_iff_reproduces': ['Datum.output_basis', 'Datum.Output', 'Datum.Event'],
 'admissible_iff_prior_event': ['Drk.FPL.ReproductiveSpecificationSymmetry.recursive_specification', 'Datum.output_admissible'],
 'event_endpoints': ['Datum.Output', 'Datum.output_admissible'],
 'event_iff_exact_action': ['Datum.event_endpoints', 'Datum.output_iff_action'],
 'event_output_unique': ['Datum.output_unique'],
 'admitted_carries': ['Drk.FPL.IntrinsicPhaseSuccessor.gluedDomain.carries', 'Datum.admissible_iff'],
 'admitted_internal_basis': ['Datum.admissible_iff'],
 'reproductionFailure_impossible': ['Datum.admissible_iff_reproduces'],
 'admissionFailure_iff_not_reproduces': ['Datum.admissible_iff_reproduces'],
 'drkDomain': ['Drk.FPL.IntrinsicPhaseSuccessor.gluedDomain'],
 'drk_branch': ['Drk.FPL.IntrinsicPhaseSuccessor.glued_branch'],
 'admissible_iff_drk': ['Datum.admissible_iff'],
 'event_iff_drk': ['Datum.event_iff_exact_action', 'Datum.admissible_iff_drk'],
 'reproduces_iff_drk': ['Datum.event_iff_drk'],
 'admitted_image_eq': ['DRK.RecursiveResponse.admitted_image_eq', 'Datum.drk_branch'],
 'Rule': ['Datum.Event (definitionally equal)'], 'Derives': ['Relation.ReflTransGen Datum.Rule'],
 'FormalClosure': ['Derives from some Datum.Admissible state'],
 'rule_endpoints': ['Datum.event_endpoints'], 'rule_serial': ['Datum.admissible_iff_reproduces'],
 'rule_predecessor': ['Datum.admissible_iff_prior_event'], 'rule_functional': ['Datum.event_output_unique'],
 'derivation_admissible': ['Induction over event paths', 'Datum.rule_endpoints'],
 'derivation_reproduces': ['Datum.derivation_admissible', 'Datum.admissible_iff_reproduces'],
 'formalClosure_iff_admissible': ['Datum.derivation_admissible', 'Reflexive event path'],
 'orbit': ['Iterates of Datum.successor'], 'IsHistory': ['Datum.Output at every step, with returned kernels retained'],
 'successor_event': ['DRK.RecursiveResponse.produced_transition', 'Datum.drk_branch', 'Datum.event_iff_drk'],
 'orbit_admissible': ['DRK.RecursiveResponse.orbit_admitted', 'Datum.drk_branch'],
 'orbit_event': ['Datum.successor_event', 'Datum.orbit_admissible'],
 'exists_unique_history': ['Drk.FPL.ConstructedUniqueness.exists_unique_history'],
 'history_identification': ['Drk.FPL.ConstructedUniqueness.histories_unique', 'Datum.orbit_event'],
 'four_returns': ['Drk.FPL.IntrinsicPhaseSuccessor.own_sector', 'Drk.FPL.IntrinsicPhaseSuccessor.glued_orbit_eq_fixed', 'Drk.FPL.SuccessiveReturnEvaluation.actual_four_successors'],
 'transport': ['Drk.FPL.ActualSuccessorCovariance.transportState'],
 'output_transport': ['Drk.FPL.ReproductiveSpecificationSymmetry.specification_transport'],
 'admissible_transport': ['Datum.output_transport'],
 'event_transport': ['Datum.output_transport', 'Datum.output_basis'],
 'successor_transport': ['Drk.FPL.ReproductiveSpecificationSymmetry.successor_covariant_of_specification'],
 'orbit_transport': ['Drk.FPL.ReproductiveSpecificationSymmetry.history_covariant_of_specification'],
 'evaluated_presentations_transport': ['Drk.FPL.ReproductiveSpecificationSymmetry.presentation_values_transport'],
 'admission_iff_dimension_two': ['Drk.FPL.ConstructedSelection.unit_trace_admission_iff_dimension_two'],
 'branch_iff_dimension_two': ['Drk.FPL.ConstructedSelection.unit_trace_branch_iff_dimension_two'],
 'history_in_selected_family': ['Drk.FPL.ConstructedSelection.implemented_history_eq_selected_sector'],
}


# Reviewed suppliers for the native fragment; no new semantic-model premises.
SUPPLIERS.update({'datum': ['Existing Datum instantiated with both compactness signs and all countably indexed native '
           'sections; no new domain constraint'],
 'Term': ['Finite syntax for zero, indexed native sections, native addition and native negation'],
 'Sentence': ['Pair of native additive terms; no arithmetic quantifiers or truth predicates'],
 'coefficient': ['Structural recursion calculating integer coefficients'],
 'bound': ['Structural recursion calculating a finite bound on occurring indices'],
 'check': ['Finite List.range coefficient comparison using computable integer equality'],
 'coefficient_eq_zero_of_bound': ['Structural induction over native terms'],
 'check_iff_coefficients': ['Finite support bound and executable coefficient comparison'],
 'normal': ['Finite integer linear combination of the existing sections'],
 'normal_apply': ['Structural induction; finite-support coefficients agree with executable coefficient '
                  'function'],
 'denote': ['Native state.content, zero, addition and negation in GlobalReturnSuccessor.sectionSpan'],
 'Holds': ['Equality of two computed native sections in the same state'],
 'residual': ['Difference of the two computed native meanings'],
 'holds_iff_residual_zero': ['Native additive group equality'],
 'denote_normal': ['Native section additive structure and Finsupp.linearCombination'],
 'originSection': ['KernelJetCarrier.kernelSection at zero, in the same generated section span'],
 'originSection_apply': ['Actual selected kernel formula at zero, for both compactness signs'],
 'separatingState': ['Full GlobalReturnSuccessor.State with selected kernel, unit frame, and single native '
                     'origin section'],
 'separatingState_admissible': ['Datum.admissible_iff and actual kernel/unit-frame calculation'],
 'separatingState_reproduces': ['Datum.successor_event and separatingState_admissible; full Specification'],
 'denote_separatingState': ['denote_normal; single-index native linear combination'],
 'Valid': ['Quantification over every admitted full native state of datum compact'],
 'check_iff_valid': ['denote_normal; genuine fully reproductive separating states; native originSection '
                     'value recovers integer coefficient'],
 'sectionMap': ['The existing sectionTransport and KernelSectionTransport.pullback linear map'],
 'sectionMap_injective': ['Inverse of the same unitary matrix return; no semantic assumption'],
 'denote_successor': ['Structural induction using linearity of actual section transport'],
 'holds_successor_iff': ['Existing sharedReturn_unitary from full admission; sectionMap_injective; '
                         'denote_successor'],
 'residual_successor': ['denote_successor and actual map_sub'],
 'holds_orbit_iff': ['holds_successor_iff and existing orbit_admissible'],
 'encodeTerm': ['Computable tagged Nat.pair syntax encoding'],
 'decodeTerm': ['Well-founded computable decoding with strict recursive size decrease; invalid codes '
                'rejected'],
 'decode_encodeTerm': ['Structural induction; Nat.unpair_pair'],
 'encodeTerm_injective': ['decode_encodeTerm'],
 'encodeSentence': ['Nat.pair of the two effective term codes'],
 'decodeSentence': ['Nat.unpair and decodeTerm; failure propagated'],
 'decode_encodeSentence': ['decode_encodeTerm and Nat.unpair_pair'],
 'encodeSentence_injective': ['decode_encodeSentence'],
 'checkCode': ['Executable sentence decoder followed by native coefficient checker; not an arithmetic proof '
               'predicate'],
 'checkCode_encodeSentence': ['decode_encodeSentence'],
 'checkCode_iff_valid': ['check_iff_valid for every successfully decoded sentence; rejection of invalid '
                         'syntax'],
 'packetDatum': ['Existing full Datum with index type Nat sum Fin 4; no new State fields'],
 'erase': ['Retains the original kernel/frame and projects all original content sections'],
 'pack': ['Same complete State, all original content, code times native originSection, both computed '
          'meanings and residual'],
 'erase_pack': ['Full original state retained definitionally'],
 'pack_admissible_iff': ['The same exact GluedAdmitted predicate; no representation-image filter'],
 'pack_code': ['originSection_apply and actual scalar-section evaluation'],
 'pack_injective': ['erase_pack, pack_code, faithful Nat-to-complex cast, encodeSentence_injective'],
 'sectionMap_origin': ['Actual native origin section is constant one; existing pullback'],
 'successor_pack': ['Equality of all whole-state fields; actual native sectionMap linearity, '
                    'denote_successor, residual_successor'],
 'pack_event_iff': ['pack_admissible_iff, successor_pack and full-specification '
                    'event_output_unique/successor_event'],
 'orbit_pack': ['Induction over the actual successor; successor_pack'],
 'stored_truth_iff': ['Residual native-section slot and holds_iff_residual_zero'],
 'checkCode_iff_stored_truth': ['Native checker adequacy and stored_truth_iff over all full admitted native '
                                'states'],
 'orbit_code': ['orbit_pack and pack_code'],
 'orbit_stored_truth_iff': ['orbit_pack, stored_truth_iff, holds_orbit_iff'],
 'substitute': ['Executable structural substitution of one syntactic section reference'],
 'substituteSentence': ['Substitute both native equation terms'],
 'substituteCode': ['Executable decode, syntactic substitution and encode; no semantic oracle'],
 'substituteCode_encode': ['decode_encodeSentence and decode_encodeTerm'],
 'instantiate': ['Same native kernel/frame, one computed native section replacement; all other sections '
                 'retained'],
 'instantiate_admissible_iff': ['Datum.admissible_iff, same kernel/frame; no changed admission'],
 'denote_substitute': ['Structural induction and actual native content replacement'],
 'holds_substitute': ['denote_substitute on both sides'],
 'successor_instantiate': ['Equality of every full-state field; denote_successor for replaced section'],
 'check_substitute': ['check_iff_valid, holds_substitute, instantiate_admissible_iff'],
 'checkCode_substitute': ['substituteCode_encode, checkCode_encodeSentence, check_substitute']})


# Native arithmetic suppliers, reviewed against the same full state and event.
SUPPLIERS.update({'readOrigin': ['Evaluation of the actual native section at the existing chart origin'],
 'scalarSection': ['Scalar action on the selected kernel origin section'],
 'scalarSection_apply': ['NativeEquations.originSection_apply'],
 'readOrigin_scalarSection': ['scalarSection_apply at the origin'],
 'scalarSection_add': ['Existing section scalar action, add_smul'],
 'scalarSection_injective': ['readOrigin_scalarSection'],
 'naturalSection': ['Natural-number multiples of the actual native origin section; no new State or Datum '
                    'field'],
 'naturalSection_zero': ['Native zero scalar action'],
 'naturalSection_succ': ['Native scalar addition and the existing unit origin section'],
 'naturalSection_injective': ['scalarSection_injective and characteristic-zero complex scalar field'],
 'naturalSection_add': ['Native scalar addition; Nat.cast_add'],
 'constantPart': ['ReadOrigin then the native origin section; no restriction of full-state admission'],
 'sectionProduct': ['Actual native origin evaluation followed by scalar action on the second section'],
 'constantPart_scalarSection': ['readOrigin_scalarSection'],
 'sectionProduct_scalarSection': ['readOrigin_scalarSection and native scalar-action associativity'],
 'naturalSection_mul': ['sectionProduct_scalarSection; Nat.cast_mul'],
 'readOrigin_sectionMap': ['The actual pullback fixes the chart origin; Matrix.mulVec_zero'],
 'sectionMap_scalarSection': ['Actual linear sectionMap; NativeEquations.sectionMap_origin'],
 'sectionMap_constantPart': ['readOrigin_sectionMap; sectionMap_scalarSection'],
 'sectionMap_sectionProduct': ['readOrigin_sectionMap and actual linear scalar-action transport'],
 'ATerm': ['Finite natural-literal/reference/addition/multiplication syntax; no induction, truth or '
           'provability constructor'],
 'Equation': ['Pair of native arithmetic terms'],
 'closedValue': ['Executable structural evaluation of closed natural arithmetic; references rejected'],
 'substituteA': ['Executable structural replacement of one arithmetic reference'],
 'substituteEquation': ['substituteA applied to both equation terms'],
 'denoteA': ['Native naturalSection, constantPart of actual state.content, native addition and '
             'sectionProduct'],
 'ArithmeticHolds': ['Equality of the two computed native arithmetic sections'],
 'arithmeticResidual': ['Native difference of the two computed arithmetic sections'],
 'arithmeticHolds_iff_residual_zero': ['Existing native additive group identity'],
 'denoteA_constant': ['Structural induction using scalarSection_add and sectionProduct_scalarSection'],
 'denoteA_closedValue': ['Structural induction; naturalSection_add and naturalSection_mul identify '
                         'executable closed calculation with native meaning'],
 'denoteA_successor': ['Actual sectionMap operation compatibility; structural induction over native '
                       'arithmetic terms'],
 'arithmeticHolds_successor_iff': ['Existing full admission gives sharedReturn_unitary; denoteA_successor '
                                   'and sectionMap_injective'],
 'replaceArithmetic': ['Same full state kernel/frame; exactly one section replaced by a computed native '
                       'meaning'],
 'replaceArithmetic_admissible_iff': ['Original Datum.admissible_iff and same kernel/frame; no extra filter'],
 'denoteA_substitute': ['Structural induction; denoteA_constant for the replaced reference'],
 'arithmeticHolds_substitute': ['denoteA_substitute for both terms'],
 'successor_replaceArithmetic': ['Equality of all full state fields; denoteA_successor for replaced content'],
 'encodeATerm': ['Effective four-tag natural coding with Nat.pair'],
 'decodeATerm': ['Terminating recursive numerical decoding; proof of strict decrease'],
 'decode_encodeATerm': ['Structural induction and Nat.unpair_pair'],
 'encodeATerm_injective': ['decode_encodeATerm'],
 'encodeEquation': ['Nat.pair of effective arithmetic term codes'],
 'decodeEquation': ['Nat.unpair and decodeATerm'],
 'decode_encodeEquation': ['decode_encodeATerm and Nat.unpair_pair'],
 'encodeEquation_injective': ['decode_encodeEquation'],
 'numericalSubstitutionCode': ['Executable decode/replace-with-literal/encode; the inserted number is data, '
                               'not an oracle'],
 'numericalSubstitutionCode_encode': ['decode_encodeEquation'],
 'selfSubstitutionCode': ['Numerical substitution of the input code itself at reference zero; not a Godel '
                          'fixed point'],
 'selfInstance': ['The equation with its own syntax-code numeral inserted at reference zero'],
 'selfSubstitutionCode_encode': ['numericalSubstitutionCode_encode'],
 'decode_selfSubstitution': ['selfSubstitutionCode_encode and decode_encodeEquation'],
 'numericalSubstitution_meaning': ['arithmeticHolds_substitute, specialized to the actual native numeral '
                                   'literal'],
 'replaced_numeral': ['Actual replaceArithmetic.content and denoteA literal definition'],
 'selfInstance_meaning': ['numericalSubstitution_meaning with the same equation code'],
 'checkClosed': ['Executable closedValue results and natural-number equality'],
 'checkClosed_sound': ['denoteA_closedValue and equal computed natural results'],
 'AProof': ['Finite explicit proof syntax with no semantic or soundness fields; all constructors checked by '
            'inferAProof'],
 'inferAProof': ['Executable rule checking: equality, closed calculation, symmetry, transitivity with '
                 'matching middle, congruence, substitution and native addition commutativity'],
 'inferAProof_sound': ['Induction over actual checked proof objects; checkClosed_sound, native '
                       'equality/addition/product, arithmeticHolds_substitute; no external valuation'],
 'encodeAProof': ['Effective eight-tag numerical proof syntax encoding'],
 'decodeAProof': ['Well-founded numerical proof decoder; recursive subcodes strictly smaller'],
 'decode_encodeAProof': ['Structural induction and the same arithmetic term/equation roundtrip proofs'],
 'encodeAProof_injective': ['decode_encodeAProof'],
 'checkArithmeticProof': ['Executable decoding of proof and equation, and checked conclusion equality'],
 'checkArithmeticProof_encode': ['decode_encodeAProof and decode_encodeEquation'],
 'checkArithmeticProof_iff': ['Exact executable decoding/checking criterion; no assumed parser or checker '
                              'correspondence'],
 'checkArithmeticProof_sound': ['Actual successful decoding/inference and inferAProof_sound'],
 'inferAProof_numericalInstance': ['Actual inferAProof instantiation rule'],
 'checked_numericalInstance': ['checkArithmeticProof_encode and inferAProof_numericalInstance'],
 'checked_selfInstance': ['checked_numericalInstance with the equation code as inserted numeral'],
 'numericalProofCode': ['Explicit arithmetic formula from the actual proof grammar: 8*pair(i,pair(4*n,p))+6'],
 'numericalProofCode_encode': ['encodeAProof and encodeATerm definitions'],
 'decode_numericalProofCode': ['Actual decoder equation; pairing identities and decode_encodeATerm'],
 'checked_numericalCodes': ['checkArithmeticProof_iff; actual numerical proof decoder; '
                            'inferAProof_numericalInstance'],
 'checked_literals_equal': ['checkArithmeticProof_sound; faithful naturalSection; actual reproductive '
                            'separatingState false 0 from the existing native fragment'],
 'arithmeticDatum': ['Existing full Datum with content index Nat sum Fin 5; original Specification '
                     'unchanged'],
 'eraseArithmetic': ['Retains full original kernel/frame and all original section content'],
 'arithmeticPacket': ['Same full state; computed native equation/proof numerals, both arithmetic meanings '
                      'and native residual; no status bit'],
 'eraseArithmetic_packet': ['Original state retained definitionally'],
 'arithmeticPacket_admissible_iff': ['Same complete Datum.admissible_iff; same kernel/frame, no image '
                                     'filter'],
 'arithmeticPacket_equationCode': ['readOrigin_scalarSection'],
 'arithmeticPacket_proofCode': ['readOrigin_scalarSection'],
 'arithmeticPacket_injective': ['eraseArithmetic_packet, both native code readouts, encodeEquation_injective '
                                'and encodeAProof_injective'],
 'successor_arithmeticPacket': ['Equality of every full state field; native scalar sections and arithmetic '
                                'meanings transported by the same actual action'],
 'arithmeticPacket_event_iff': ['Full Specification event_output_unique and successor_event; same admission '
                                'and actual successor identity'],
 'orbit_arithmeticPacket': ['Induction over actual full-state successor iteration'],
 'arithmeticPacket_truth_iff': ['arithmeticHolds_iff_residual_zero; actual stored native residual'],
 'checked_arithmeticPacket_truth': ['Actual code acceptance yields inferAProof_sound and native zero '
                                    'residual'],
 'checked_arithmetic_reproduction': ['arithmeticPacket_event_iff, full Datum.successor_event, '
                                     'checked_arithmeticPacket_truth at both whole states'],
 'checkedCode_reproductiveWitness': ['checkArithmeticProof_iff obtains proof/equation from raw codes; '
                                     'checked_arithmetic_reproduction'],
 'checked_arithmetic_history': ['Full Datum.orbit_event, exact arithmeticPacket admission, '
                                'orbit_arithmeticPacket and checked native truth'],
 'checked_selfInstance_reproduction': ['checked_selfInstance and checked_arithmetic_reproduction; no Godel '
                                       'unprovability claim']})


# Native execution and arithmetic graph source correspondence.
SUPPLIERS.update({'executionDatum': ['Existing Datum; same compactness sign and disjoint source/register section '
                    'indices'],
 'Instruction': ['Finite register destination and existing native ATerm'],
 'evalNumber': ['Structural natural arithmetic specification; not the native interpreter '
                'definition'],
 'runNumbers': ['Executable finite instruction list with computed register updates'],
 'closedSyntax': ['Structural test for absence of native references'],
 'closedSyntax_iff': ['Structural induction and actual closedValue definition'],
 'evalNumber_closedValue': ['Structural induction over successful closedValue computation'],
 'sourceView': ['Original full kernel/frame and every source section'],
 'registerView': ['Same full kernel/frame and actual additional register sections'],
 'prepareRegisters': ['Full source retained; extra registers initialized by existing native '
                      'naturalSection'],
 'writeNative': ['Actual full state update of one register, preserving every source section and '
                 'other register'],
 'writeArithmetic': ['denoteA computed on registerView using native operations, then writeNative'],
 'runNative': ['Finite composition of native arithmetic writes, not encoded external interpreter '
               'results'],
 'sourceView_prepare': ['Full state definitional equality'],
 'sourceView_write': ['Full source view definitional equality'],
 'registerView_write': ['Definitional equality with the previously proved native '
                        'replaceArithmetic'],
 'prepareRegisters_admissible_iff': ['Existing Datum.admissible_iff; exact same kernel and valid '
                                     'frame'],
 'writeNative_admissible_iff': ['Existing Datum.admissible_iff; unchanged full kernel/frame'],
 'sourceView_runNative': ['Induction; sourceView_write preserves every original section'],
 'runNative_admissible_iff': ['Induction; writeNative_admissible_iff'],
 'denoteA_prepare': ['Native numeral operations naturalSection_add and naturalSection_mul; '
                     'structural induction'],
 'writeNative_prepare': ['Full state field equality and native register update'],
 'writeArithmetic_prepare': ['denoteA_prepare and writeNative_prepare; derived simulation'],
 'runNative_prepare': ['Induction over program and writeArithmetic_prepare; equality of complete '
                       'states'],
 'successor_prepareRegisters': ['Actual full successor; sectionMap_scalarSection fixes native '
                                'numerals'],
 'successor_writeNative': ['Equality of every complete successor field; same sectionMap at every '
                           'index'],
 'successor_writeArithmetic': ['successor_writeNative and existing denoteA_successor'],
 'successor_runNative': ['Induction and successor_writeArithmetic'],
 'runNative_event': ['Full Specification event_output_unique, successor_event, '
                     'runNative_admissible_iff, successor_runNative; commuting calculation is not '
                     'a reproductive step'],
 'closedCheckProgram': ['Two native writes computing the existing equation terms'],
 'NativeClosedAccept': ['Closed syntax and equality of actually computed native registers; no '
                        'checker-result field'],
 'checkClosed_iff_nativeExecution': ['closedSyntax_iff, evalNumber_closedValue, runNative_prepare, '
                                     'native numeral injectivity; all candidate source states'],
 'GeneratedNumeral': ['Least family of native sections generated by zero and addition of actual '
                      'kernel origin section; not admission'],
 'generatedNumeral_naturalSection': ['Native zero/successor equations and induction'],
 'generatedNumeral_iff': ['Induction on native generated family and '
                          'generatedNumeral_naturalSection'],
 'generatedNumeral_unique': ['generatedNumeral_iff and existing naturalSection_injective'],
 'NFormula': ['Finite equality/connective/quantifier syntax; no oracle predicate atoms'],
 'numberFormula': ['Numerical comparison specification; its native correspondence is subsequently '
                   'proved'],
 'NativeFormula': ['ArithmeticHolds of actual register sections; quantification over '
                   'GeneratedNumeral with native writes'],
 'nativeFormula_exists': ['Proved generatedNumeral_iff; exhaustiveness of native quantifier range'],
 'nativeFormula_prepare': ['Structural formula induction, denoteA_prepare, native numeral '
                           'injectivity, writeNative_prepare; no natural-valuedness assumption on '
                           'source content'],
 'nativeFormula_successor': ['Existing arithmeticHolds_successor_iff; native numeral '
                             'quantification and commuting full-state writes'],
 'nativeFormula_event': ['Full event uniqueness and nativeFormula_successor'],
 'preparedFormula_reproduction': ['Full successor_event, exact prepare admission, '
                                  'successor_prepareRegisters, nativeFormula_prepare'],
 'referenceBound': ['Computed finite bound on term reference indices'],
 'evalNumber_update_fresh': ['Structural induction with referenceBound; bound register does not '
                             'capture a term reference'],
 'lessFormula': ['Expanded existential arithmetic formula: a plus a generated numeral plus one '
                 'equals b'],
 'number_lessFormula': ['Freshness theorem; natural additive difference witnesses'],
 'pairFormula': ['Expanded two polynomial branches of the existing Nat.pair; only arithmetic '
                 'equality and native quantifiers'],
 'number_pairFormula': ['number_lessFormula and actual Nat.pair definition'],
 'quotientRemainderFormula': ['Expanded multiplication/addition equation and strict remainder '
                              'bound'],
 'number_quotientRemainderFormula': ['Natural division/remainder identities and proved arithmetic '
                                     'inequality formula; zero divisor excluded by formula itself'],
 'numericalProofFormula': ['Two existential pairing graphs and existing tag 8*u+6; no '
                           'instantiation predicate atom'],
 'number_numericalProofFormula': ['number_pairFormula and exact current numericalProofCode '
                                  'definition for all raw inputs'],
 'leafSubstitutionFormula': ['Expanded arithmetic equations and index equality for '
                             'literal/reference substitution clauses'],
 'number_leafSubstitutionFormula': ['Exact current encodeATerm and substituteA leaf definitions'],
 'native_pairFormula': ['nativeFormula_prepare and number_pairFormula'],
 'native_quotientRemainderFormula': ['nativeFormula_prepare and number_quotientRemainderFormula'],
 'native_numericalProofFormula': ['nativeFormula_prepare and number_numericalProofFormula'],
 'native_leafSubstitutionFormula': ['nativeFormula_prepare and number_leafSubstitutionFormula'],
 'native_numericalProof_preserves_check': ['native_numericalProofFormula and existing '
                                           'checked_numericalCodes; no new checker or soundness '
                                           'premise beyond actual input acceptance'],
 'encodeATerm_surjective': ['Strong induction over the existing four-tag natural coding and '
                            'Nat.unpair bounds'],
 'decodeATerm_total': ['encodeATerm_surjective and existing decode_encodeATerm'],
 'encode_decodeATerm': ['Derived surjectivity and existing decode_encodeATerm; no canonical-code '
                        'assumption'],
 'encodeEquation_surjective': ['encodeATerm_surjective and Nat.pair_unpair'],
 'encode_decodeEquation': ['Derived equation surjectivity and existing decode_encodeEquation'],
 'reflexivityFormula': ['Expanded arithmetic graph for actual proof tag zero and identical encoded '
                        'equation terms'],
 'number_reflexivityFormula': ['number_pairFormula and derived encodeATerm_surjective'],
 'reflexivityFormula_iff_check': ['Actual checkArithmeticProof_iff, decodeAProof zero-tag branch, '
                                  'canonical decoding, existing inferAProof reflexivity rule'],
 'native_reflexivity_iff_check': ['nativeFormula_prepare and reflexivityFormula_iff_check; exact '
                                  'clause on raw codes'],
 'native_reflexivity_witness': ['native_reflexivity_iff_check and existing '
                                'checkedCode_reproductiveWitness using complete Specification']})

# Reviewed recursive trace suppliers; arithmetic formulas contain no oracle atoms.
SUPPLIERS.update({'betaFormula': ['ArithmeticRelations.referenceBound chooses three fresh registers',
                 'ArithmeticRelations.pairFormula and quotientRemainderFormula expand the Nat.beta '
                 'graph in NFormula'],
 'number_betaFormula': ['number_pairFormula',
                        'number_quotientRemainderFormula',
                        'evalNumber_update_fresh',
                        'Nat.beta definition and Nat.pair_unpair'],
 'traceSequenceCode': ['Pinned Mathlib.Logic.Godel.GodelBetaFunction Nat.unbeta constructive '
                       'Chinese remainder encoder'],
 'traceSequenceCode_lookup': ['Nat.beta_unbeta_coe'],
 'traceSequence_exists': ['Concrete witness traceSequenceCode values', 'traceSequenceCode_lookup'],
 'number_betaFormula_traceSequence': ['number_betaFormula',
                                      'traceSequenceCode_lookup',
                                      'evalNumber literal evaluation'],
 'native_betaFormula': ['nativeFormula_prepare', 'number_betaFormula'],
 'traceSequence_reproduction': ['preparedFormula_reproduction',
                                'number_betaFormula_traceSequence with the actual encoded list '
                                'entry'],
 'closedResultCode': ['Option Nat constructor coding: none maps to zero, some n maps to n+1'],
 'closedCombine': ['Total arithmetic propagation of zero failure codes',
                   'Positive optional-result predecessors combined by addition or multiplication'],
 'closedCombineFormula': ['NFormula equality, disjunction, conjunction and existential syntax',
                          'referenceBound-fresh predecessor registers',
                          'Literal zero branch and explicit addition or multiplication branch'],
 'number_closedCombineFormula': ['evalNumber_update_fresh',
                                 'numberFormula and evalNumber definitions',
                                 'Case split on zero optional-result codes; predecessor arithmetic '
                                 'in Nat',
                                 'closedCombine definition'],
 'closedEvaluationCode': ['Existing decodeATerm',
                          'Existing closedValue via Option.bind',
                          'closedResultCode'],
 'closedEvaluationCode_encode': ['decode_encodeATerm',
                                 'Option.bind_some',
                                 'closedEvaluationCode definition'],
 'closedResultCode_plus': ['Cases on both actual closedValue results',
                           'closedValue plus clause',
                           'closedResultCode and closedCombine definitions'],
 'closedResultCode_times': ['Cases on both actual closedValue results',
                            'closedValue times clause',
                            'closedResultCode and closedCombine definitions'],
 'ClosedEvaluationRow': ['Existing four-tag encodeATerm equations',
                         'Nat.beta table reads',
                         'closedCombine for binary result propagation; specification only, never '
                         'an NFormula atom'],
 'closedEvaluationRowFormula': ['NFormula fixed register layout for all four code clauses',
                                'betaFormula',
                                'pairFormula',
                                'closedCombineFormula'],
 'number_closedEvaluationRowFormula': ['number_betaFormula',
                                       'number_pairFormula',
                                       'number_closedCombineFormula',
                                       'Function.update register evaluation and explicit '
                                       'existential witnesses',
                                       'ClosedEvaluationRow definition'],
 'closedEvaluationRow_lit': ['ClosedEvaluationRow and encodeATerm definitions',
                             'Natural-number arithmetic excludes the other three tags'],
 'closedEvaluationRow_ref': ['ClosedEvaluationRow and encodeATerm definitions',
                             'Natural-number arithmetic excludes the other three tags'],
 'closedEvaluationRow_plus': ['ClosedEvaluationRow and encodeATerm definitions',
                              'Nat.pair_eq_pair identifies both actual child codes',
                              'Natural-number arithmetic excludes tags 0,1,3'],
 'closedEvaluationRow_times': ['ClosedEvaluationRow and encodeATerm definitions',
                               'Nat.pair_eq_pair identifies both actual child codes',
                               'Natural-number arithmetic excludes tags 0,1,2'],
 'ClosedEvaluationTable': ['ClosedEvaluationRow required for every input code at most the supplied '
                           'bound; outputs remain unbounded'],
 'closedEvaluationFormula': ['Fixed NFormula existential beta table',
                             'betaFormula for requested result',
                             'lessFormula and negated existential expand bounded universal row '
                             'checking',
                             'closedEvaluationRowFormula'],
 'number_closedEvaluationFormula_table': ['number_betaFormula',
                                          'number_lessFormula',
                                          'number_closedEvaluationRowFormula',
                                          'Function.update register calculations',
                                          'Classical negation equivalences and Nat.not_lt',
                                          'ClosedEvaluationTable definition'],
 'closedEvaluationTable_correct': ['Structural induction on the actual ATerm',
                                   'closedEvaluationRow_lit/ref/plus/times',
                                   'Nat.left_le_pair and Nat.right_le_pair keep child indices '
                                   'inside the input prefix',
                                   'closedResultCode_plus and closedResultCode_times'],
 'closedEvaluationTable_correct_raw': ['encodeATerm_surjective',
                                       'closedEvaluationCode_encode',
                                       'closedEvaluationTable_correct'],
 'closedEvaluationTable_exists': ['List.ofFn of actual closedEvaluationCode results for codes '
                                  'through bound',
                                  'traceSequenceCode_lookup and List.getElem_ofFn',
                                  'encodeATerm_surjective',
                                  'closedEvaluationRow_lit/ref/plus/times',
                                  'Nat.left_le_pair and Nat.right_le_pair',
                                  'closedEvaluationCode_encode and closedResultCode_plus/times'],
 'number_closedEvaluationFormula': ['number_closedEvaluationFormula_table',
                                    'closedEvaluationTable_correct_raw',
                                    'closedEvaluationTable_exists; supplies the concrete table '
                                    'instead of assuming existence'],
 'closedEvaluationFormula_some': ['number_closedEvaluationFormula',
                                  'closedEvaluationCode_encode',
                                  'Case split on the existing closedValue result and injectivity '
                                  'of positive result coding'],
 'native_closedEvaluationFormula': ['nativeFormula_prepare', 'number_closedEvaluationFormula'],
 'closedEvaluationFormula_reproduction': ['preparedFormula_reproduction',
                                          'number_closedEvaluationFormula'],
 'termSubstitutionValue': ['Existing decodeATerm on replacement and input',
                           'Existing substituteA',
                           'Existing encodeATerm; unreachable decoder-failure branch returns zero'],
 'termSubstitutionValue_encode': ['termSubstitutionValue definition', 'decode_encodeATerm'],
 'SubstitutionStep': ['Existing four-tag term code equations',
                      'Literal preservation and exact variable-index replacement',
                      'Binary child table reads and actual Nat.pair recoding; specification only, '
                      'not a formula atom'],
 'substitutionNode': ['ATerm structural cases',
                      'Existing encodeATerm child indices',
                      'Actual replacement code, constructor tags and Nat.pair'],
 'substitutionStep_encode': ['SubstitutionStep, substitutionNode and encodeATerm definitions',
                             'Arithmetic disjointness of the four tags',
                             'Nat.pair_eq_pair identifies binary child codes'],
 'termSubstitutionValue_step': ['encodeATerm_surjective on both replacement and input',
                                'substitutionStep_encode',
                                'termSubstitutionValue_encode',
                                'Actual substituteA constructor equations'],
 'substitutionSteps_sound': ['Structural induction on the actual input ATerm',
                             'substitutionStep_encode',
                             'Nat.left_le_pair and Nat.right_le_pair prove child input bounds',
                             'Existing substituteA and encodeATerm definitions'],
 'substitutionStep_agrees': ['Case analysis of SubstitutionStep',
                             'Agreement at the current input',
                             'Nat.left_le_pair and Nat.right_le_pair bound every binary '
                             'dependency'],
 'SubstitutionTrace': ['SubstitutionStep for every input through the supplied bound using Nat.beta '
                       'table values'],
 'substitutionTrace_exists': ['List.ofFn of actual termSubstitutionValue outputs',
                              'traceSequence_exists',
                              'List.getElem_ofFn',
                              'termSubstitutionValue_step',
                              'substitutionStep_agrees transfers the finite input prefix to its '
                              'concrete beta code'],
 'substitutionTrace_iff_value': ['encodeATerm_surjective on replacement and input',
                                 'termSubstitutionValue_encode',
                                 'substitutionSteps_sound',
                                 'substitutionTrace_exists'],
 'binarySubstitutionFormula': ['Fixed existential register layout for child input/output and '
                               'pairing witnesses',
                               'pairFormula and betaFormula',
                               'Literal multiplication by four and constructor tag equations'],
 'number_binarySubstitutionFormula': ['number_pairFormula',
                                      'number_betaFormula',
                                      'numberFormula and evalNumber',
                                      'Bound-register update simplification'],
 'substitutionRowFormula': ['betaFormula for the current row',
                            'Explicit literal and reference cases using NFormula arithmetic '
                            'equality',
                            'binarySubstitutionFormula instantiated with tags 2 and 3'],
 'number_substitutionRowFormula': ['number_betaFormula',
                                   'number_binarySubstitutionFormula',
                                   'Function.update register evaluation',
                                   'SubstitutionStep definition and variable-index equality case '
                                   'split'],
 'substitutionTraceFormula': ['Fixed existential beta-table formula',
                              'betaFormula for the requested input/output',
                              'Negation and lessFormula expand the bounded universal over '
                              'substitutionRowFormula'],
 'number_substitutionTraceFormula': ['number_betaFormula',
                                     'number_lessFormula',
                                     'number_substitutionRowFormula',
                                     'Function.update evaluation and bounded-universal negation '
                                     'equivalences',
                                     'substitutionTrace_iff_value'],
 'native_substitutionTraceFormula': ['nativeFormula_prepare', 'number_substitutionTraceFormula'],
 'native_substitutionTrace_reproduction': ['preparedFormula_reproduction',
                                           'number_substitutionTraceFormula'],
 'equationSubstitutionValue': ['Nat.unpair reads the existing equation components',
                               'termSubstitutionValue on both sides',
                               'Nat.pair rebuilds the equation code'],
 'equationSubstitutionValue_encode': ['encodeEquation and substituteEquation definitions',
                                      'Nat.unpair_pair',
                                      'termSubstitutionValue_encode'],
 'equationLeftSubstitutionFormula': ['NFormula existential copies from surrounding registers 4 and '
                                     '6 into local registers 2 and 3',
                                     'substitutionTraceFormula with preserved free index and '
                                     'replacement registers'],
 'equationRightSubstitutionFormula': ['NFormula existential copies from surrounding registers 5 '
                                      'and 7 into local registers 2 and 3',
                                      'substitutionTraceFormula with preserved free index and '
                                      'replacement registers'],
 'number_equationLeftSubstitutionFormula': ['number_substitutionTraceFormula',
                                            'NFormula binder semantics and Function.update '
                                            'evaluation'],
 'number_equationRightSubstitutionFormula': ['number_substitutionTraceFormula',
                                             'NFormula binder semantics and Function.update '
                                             'evaluation'],
 'equationSubstitutionTraceFormula': ['Four local existential registers for the two input and two '
                                      'output components',
                                      'pairFormula for actual input/output equation codes',
                                      'equationLeftSubstitutionFormula and '
                                      'equationRightSubstitutionFormula in separate conjunction '
                                      'scopes'],
 'number_equationSubstitutionTraceFormula': ['number_pairFormula',
                                             'number_equationLeftSubstitutionFormula and '
                                             'number_equationRightSubstitutionFormula',
                                             'Function.update calculations',
                                             'equationSubstitutionValue definition, '
                                             'Nat.unpair_pair and Nat.pair_unpair'],
 'equationSubstitutionTraceFormula_iff_decoded': ['number_equationSubstitutionTraceFormula',
                                                  'encodeATerm_surjective and '
                                                  'encodeEquation_surjective',
                                                  'equationSubstitutionValue_encode',
                                                  'decode_encodeATerm and decode_encodeEquation'],
 'numericalSubstitutionCode_iff_traceValue': ['encodeEquation_surjective',
                                              'Existing numericalSubstitutionCode_encode',
                                              'equationSubstitutionValue_encode',
                                              'Option.some injectivity'],
 'numericalEquationSubstitutionFormula': ['NFormula arithmetic calculation of literal term code '
                                          '4*n',
                                          'Scoped replacement-register rebinding',
                                          'equationSubstitutionTraceFormula'],
 'number_numericalEquationSubstitutionFormula': ['numericalSubstitutionCode_iff_traceValue',
                                                 'number_equationSubstitutionTraceFormula',
                                                 'encodeATerm literal equation',
                                                 'NFormula binder semantics and Function.update '
                                                 'evaluation'],
 'native_equationSubstitutionTraceFormula': ['nativeFormula_prepare',
                                             'number_equationSubstitutionTraceFormula'],
 'native_numericalEquationSubstitutionFormula': ['nativeFormula_prepare',
                                                 'number_numericalEquationSubstitutionFormula'],
 'native_equationSubstitutionTrace_reproduction': ['preparedFormula_reproduction',
                                                   'number_equationSubstitutionTraceFormula'],
 'native_numericalEquationSubstitution_reproduction': ['preparedFormula_reproduction',
                                                       'number_numericalEquationSubstitutionFormula'],
 'ClosedValueTrace': ['Finite literal/addition/multiplication derivation constructors matching '
                      'existing closedValue; references have no success constructor'],
 'closedValueTrace_sound': ['Induction on ClosedValueTrace',
                            'Existing closedValue literal, plus and times computation equations'],
 'closedValueTrace_complete': ['Structural induction on ATerm',
                               'Case analysis of actual closedValue child results',
                               'ClosedValueTrace constructors; references rejected by existing '
                               'computation'],
 'closedValueTrace_iff': ['closedValueTrace_sound', 'closedValueTrace_complete'],
 'checkClosed_iff_trace': ['Existing checkClosed definition',
                           'closedValueTrace_complete',
                           'closedValueTrace_sound',
                           'Equality of actual successful arithmetic results'],
 'ProofInferenceTrace': ['All eight existing AProof rule shapes',
                         'ClosedValueTrace for closed calculations',
                         'Exact common transitivity middle term',
                         'Existing substituteEquation for instantiation; inductive trace relation, '
                         'not an NFormula atom'],
 'proofInferenceTrace_sound': ['Induction on ProofInferenceTrace',
                               'Existing inferAProof computation equations',
                               'checkClosed and closedValueTrace_sound',
                               'Exact syntactic middle-term equality in transitivity'],
 'proofInferenceTrace_complete': ['Structural induction on AProof',
                                  'Existing inferAProof child results and rejection conditions',
                                  'checkClosed_iff_trace',
                                  'ProofInferenceTrace constructors for all eight cases'],
 'proofInferenceTrace_iff': ['proofInferenceTrace_sound', 'proofInferenceTrace_complete'],
 'checkArithmeticProof_iff_trace': ['Existing checkArithmeticProof_iff', 'proofInferenceTrace_iff'],
 'proofInferenceTrace_unique': ['proofInferenceTrace_sound for both candidate outputs',
                                'Option.some injectivity'],
 'proofInferenceTrace_native': ['Existing inferAProof_sound in the actual native state',
                                'proofInferenceTrace_sound'],
 'proofInferenceTrace_reproduction': ['Existing checked_arithmetic_reproduction',
                                      'Existing checkArithmeticProof_encode',
                                      'proofInferenceTrace_sound'],
 'binaryProofRowFormula': ['pairFormula for the two actual child proof codes',
                           'NFormula equality for the existing eight-tag parent code'],
 'number_binaryProofRowFormula': ['number_pairFormula', 'numberFormula and evalNumber definitions'],
 'symmetryRowFormula': ['Existing symmetry proof-code tag 2',
                        'pairFormula for exact swapped input/output term codes'],
 'number_symmetryRowFormula': ['number_pairFormula', 'numberFormula and evalNumber definitions'],
 'transitivityRowFormula': ['binaryProofRowFormula with tag 3',
                            'pairFormula on both child equations and parent equation',
                            'One identical middle term-code register in both child equations'],
 'number_transitivityRowFormula': ['number_binaryProofRowFormula',
                                   'number_pairFormula',
                                   'numberFormula and evalNumber definitions'],
 'congruenceRowFormula': ['binaryProofRowFormula for the selected proof constructor',
                          'pairFormula for child equations and new endpoint pairings',
                          'Explicit term constructor tags and encoded output equation'],
 'number_congruenceRowFormula': ['number_binaryProofRowFormula',
                                 'number_pairFormula',
                                 'numberFormula and evalNumber definitions'],
 'addCommRowFormula': ['pairFormula for original and reversed operands',
                       'Existing addComm proof tag 7',
                       'Existing addition term tag 2 and output equation pairing'],
 'number_addCommRowFormula': ['number_pairFormula', 'numberFormula and evalNumber definitions'],
 'literalEvaluationRowFormula': ['NFormula equality for actual literal encoding 4*n'],
 'number_literalEvaluationRowFormula': ['Definitional equality of numberFormula, evalNumber and '
                                        'encodeATerm literal clause'],
 'binaryEvaluationRowFormula': ['pairFormula for actual child term codes',
                                'Existing plus/times constructor tags',
                                'Actual arithmetic result addition or multiplication; child '
                                'successes remain explicit obligations'],
 'number_binaryEvaluationRowFormula': ['Bool case split',
                                       'number_pairFormula',
                                       'numberFormula and evalNumber definitions'],
 'encodeAProof_surjective': ['Strong induction on raw code using all eight existing encodeAProof '
                             'tags',
                             'encodeATerm_surjective and encodeEquation_surjective',
                             'Nat.unpair_left_le and Nat.unpair_right_le prove strictly smaller '
                             'recursive proof codes',
                             'Nat.pair_unpair'],
 'encode_decodeAProof': ['encodeAProof_surjective',
                         'Existing decode_encodeAProof',
                         'Option.some injectivity'],
 'symmetryRow_checked': ['number_symmetryRowFormula',
                         'Existing checkArithmeticProof_iff and checkArithmeticProof_encode',
                         'encode_decodeAProof and encode_decodeEquation',
                         'Nat.pair_eq_pair recovers exact child endpoints',
                         'Existing inferAProof symmetry clause'],
 'transitivityRow_checked': ['number_transitivityRowFormula',
                             'Existing checkArithmeticProof_iff and checkArithmeticProof_encode',
                             'encode_decodeAProof and encode_decodeEquation',
                             'Nat.pair_eq_pair and encodeATerm_injective recover exact common '
                             'middle syntax',
                             'Existing inferAProof transitivity clause'],
 'congruenceRow_checked': ['number_congruenceRowFormula',
                           'Existing checkArithmeticProof_iff and checkArithmeticProof_encode',
                           'encode_decodeAProof, encode_decodeEquation and Nat.pair_eq_pair',
                           'Existing encodeATerm/encodeAProof plus and times clauses',
                           'Existing inferAProof congruence clauses'],
 'addCommRow_checked': ['number_addCommRowFormula',
                        'encodeATerm_surjective',
                        'Existing encodeAProof, encodeEquation and encodeATerm equations',
                        'Existing checkArithmeticProof_encode and inferAProof addComm clause'],
 'closedProofRowFormula': ['Existing closed-proof tag 1 and equation payload',
                           'pairFormula for term endpoints',
                           'Arithmetic equality of child calculation results; child trace '
                           'acceptance remains explicit'],
 'number_closedProofRowFormula': ['number_pairFormula', 'numberFormula and evalNumber definitions'],
 'instantiationRowFormula': ['Nested pairFormula for actual index/replacement/child proof payload',
                             'Existing instantiation proof tag 6',
                             'pairFormula for source and substituted target equations; '
                             'substitution successes remain explicit obligations'],
 'number_instantiationRowFormula': ['number_pairFormula',
                                    'numberFormula and evalNumber definitions'],
 'literalEvaluationRow_trace': ['number_literalEvaluationRowFormula',
                                'Existing decode_encodeATerm',
                                'ClosedValueTrace.lit'],
 'binaryEvaluationRow_trace': ['number_binaryEvaluationRowFormula',
                               'Existing encode_decodeATerm and decode_encodeATerm',
                               'Existing encodeATerm binary clauses',
                               'ClosedValueTrace.plus/times compose actual successful child '
                               'traces'],
 'closedProofRow_checked': ['number_closedProofRowFormula',
                            'Existing encode_decodeATerm and checkArithmeticProof_encode',
                            'Existing encodeEquation and encodeAProof closed clause',
                            'ProofInferenceTrace.closed with equal successful calculation results',
                            'proofInferenceTrace_sound'],
 'instantiationRow_checked': ['number_instantiationRowFormula',
                              'Existing checkArithmeticProof_iff and checkArithmeticProof_encode',
                              'encode_decodeAProof and encode_decodeEquation',
                              'encodeEquation_injective recovers exact source equation',
                              'Explicit existing substituteA output equalities and '
                              'substituteEquation definition',
                              'Existing inferAProof instantiation clause'],
 'checkArithmeticProof_iff_encodedTrace': ['checkArithmeticProof_iff_trace',
                                           'encode_decodeAProof and encode_decodeEquation',
                                           'Existing checkArithmeticProof_encode',
                                           'proofInferenceTrace_sound'],
 'native_transitivityRow_reproduction': ['nativeFormula_prepare',
                                         'transitivityRow_checked with both actual accepted '
                                         'children',
                                         'Existing checkedCode_reproductiveWitness preserving the '
                                         'complete reproductive event']})

# Complete uniform checker graph and full witness correspondence.
SUPPLIERS.update({'existsBelow': ['NativeQuantifiers.NFormula.existsReg; finite syntactic binding of initial '
                 'register block'],
 'number_existsBelow': ['existsBelow; NativeQuantifiers.numberFormula',
                        'Function.update; explicit agreement outside the quantified finite block'],
 'proofClosedCall': ['ClosedEvaluationTrace.closedEvaluationFormula',
                     'Argument-copying arithmetic equalities and existing quantifiers; no '
                     'evaluator atom'],
 'number_proofClosedCall': ['proofClosedCall',
                            'ClosedEvaluationTrace.number_closedEvaluationFormula; exact '
                            'argument-copy interpretation'],
 'proofSubstitutionCall': ['EquationSubstitutionTrace.equationSubstitutionTraceFormula',
                           'Argument-copying arithmetic equalities and existing quantifiers; no '
                           'substitution atom'],
 'number_proofSubstitutionCall': ['proofSubstitutionCall',
                                  'EquationSubstitutionTrace.number_equationSubstitutionTraceFormula; '
                                  'exact argument-copy interpretation'],
 'leftProofChildFormula': ['TraceSequence.betaFormula; child conclusion code plus one'],
 'rightProofChildFormula': ['TraceSequence.betaFormula; child conclusion code plus one'],
 'number_leftProofChildFormula': ['TraceSequence.number_betaFormula; exact positive child entry'],
 'number_rightProofChildFormula': ['TraceSequence.number_betaFormula; exact positive child entry'],
 'proofRuleFormula': ['ProofCheckTrace arithmetic local row formulas for all eight current rules',
                      'leftProofChildFormula; rightProofChildFormula',
                      'proofClosedCall; proofSubstitutionCall; positive calculation-result '
                      'requirement'],
 'binaryProofRow_children_lt': ['number_binaryProofRowFormula; actual encodeAProof shape',
                                'Nat.left_le_pair; Nat.right_le_pair; positive constructor tag'],
 'proofRuleFormula_checked': ['All current arithmetic row-checking theorems; '
                              'reflexivityFormula_iff_check',
                              'number_proofClosedCall; number_proofSubstitutionCall; actual '
                              'evaluation and substitution',
                              'Strictly smaller positive child entries; current raw-code checker'],
 'uniformProofRowFormula': ['existsBelow; proofRuleFormula; TraceSequence.betaFormula',
                            'Explicit disjunction: skipped zero row or positive checked-conclusion '
                            'row'],
 'uniformProofTraceFormula': ['uniformProofRowFormula; TraceSequence.betaFormula; lessFormula',
                              'Positive root entry and finite bounded universal expanded as '
                              'negation/existence'],
 'UniformProofTable': ['Literal numberFormula interpretation of uniformProofRowFormula for every '
                       'bounded row; never a formula atom'],
 'number_uniformProofTraceFormula_table': ['uniformProofTraceFormula; UniformProofTable',
                                           'TraceSequence.number_betaFormula; number_lessFormula; '
                                           'existing binder interpretation'],
 'uniformProofTable_checked': ['UniformProofTable; number_existsBelow; proofRuleFormula_checked',
                               'Strong induction on actual proof codes; zero rows cannot supply '
                               'positive child/root entries'],
 'uniformProofTraceFormula_sound': ['number_uniformProofTraceFormula_table; '
                                    'uniformProofTable_checked'],
 'proofCheckingCode': ['Actual decodeAProof followed by inferAProof; failure=zero and '
                       'success=encodeEquation+one',
                       'Computable table-witness supplier only; not an arithmetic atom'],
 'proofCheckingCode_encode': ['proofCheckingCode; decode_encodeAProof',
                              'encodeAProof_surjective; encodeEquation_surjective; '
                              'checkArithmeticProof_encode; encodeEquation injection'],
 'proofCheckingCode_eq_succ_iff': ['proofCheckingCode; decode_encodeAProof',
                                   'encodeAProof_surjective; encodeEquation_surjective; '
                                   'checkArithmeticProof_encode; encodeEquation injection'],
 'proofRowEnvironment': ['Explicit finite assignment to registers 0..14 retaining all other '
                         'environment entries'],
 'proofRowEnvironment_agrees': ['proofRowEnvironment; finite-bound arithmetic'],
 'proofRuleFormula_complete': ['Exact inferAProof case analysis over all eight constructors',
                               'Explicit Fin15 local witnesses; actual code constructors and '
                               'smaller accepted child entries',
                               'ClosedEvaluationTrace and EquationSubstitutionTrace graph '
                               'equivalences'],
 'uniformProofTable_exists': ['List.ofFn of actual proofCheckingCode results',
                              'TraceSequence.traceSequenceCode and traceSequenceCode_lookup; '
                              'pinned finite beta coding',
                              'proofRuleFormula_complete; actual inferAProof rejection and '
                              'acceptance cases'],
 'number_uniformProofTraceFormula': ['uniformProofTraceFormula_sound; uniformProofTable_exists',
                                     'proofCheckingCode_eq_succ_iff; exact positive root'],
 'native_uniformProofTraceFormula': ['NativeQuantifiers.nativeFormula_prepare; full prepared '
                                     'native state',
                                     'number_uniformProofTraceFormula'],
 'uniformProofTraceFormula_reproduction': ['NativeQuantifiers.preparedFormula_reproduction; '
                                           'unchanged full successor',
                                           'number_uniformProofTraceFormula'],
 'uniformProofTrace_checkedWitness': ['native_uniformProofTraceFormula',
                                      'ArithmeticWitness.checkedCode_reproductiveWitness; actual '
                                      'full proof/equation witness and residual']})

# Quantified formula coding, scoped semantic diagonalization and actual stored syntax.
SUPPLIERS.update({'encodeNFormula': ['Existing NativeQuantifiers.NFormula grammar, preserving all five constructors '
                    'and binder indices',
                    'Existing ArithmeticCoding.encodeEquation and Nat.pair'],
 'decodeNFormula': ['encodeNFormula five-tag convention',
                    'Existing ArithmeticCoding.decodeEquation; Nat.unpair',
                    'Recursive subcode bounds from division and unpair inequalities'],
 'decode_encodeNFormula': ['Structural induction on existing NFormula',
                           'ArithmeticCoding.decode_encodeEquation',
                           'Nat pairing inverse and exact tag arithmetic'],
 'encodeNFormula_injective': ['decode_encodeNFormula; equality reflected through the actual '
                              'decoder'],
 'encodeNFormula_surjective': ['Strong induction on raw natural formula codes; all five tags '
                               'occupied',
                               'CheckerClauses.encodeEquation_surjective',
                               'Nat.pair_unpair; strictly smaller actual recursive subcodes'],
 'decodeNFormula_total': ['encodeNFormula_surjective; decode_encodeNFormula'],
 'encode_decodeNFormula': ['encodeNFormula_surjective; decode_encodeNFormula; Option.some '
                           'injection'],
 'decodeNFormula_eq_some_iff': ['encode_decodeNFormula; decode_encodeNFormula'],
 'bindNumeral': ['NFormula.existsReg with native arithmetic equality fixing its bound register to '
                 'the actual literal',
                 'Original formula body retained with its own binder scopes'],
 'number_bindNumeral': ['numberFormula existential-register update semantics',
                        'evalNumber reference/literal clauses',
                        'Function.update_self'],
 'substZeroFormula': ['bindNumeral specialized to register zero'],
 'number_substZeroFormula': ['number_bindNumeral specialized to register zero'],
 'diagCode': ['Existing five-tag encodeNFormula layout for existsReg and conjunction',
              'Existing encodeEquation and encodeATerm literal/reference layouts',
              'Nat.pair composition for the fixed register-zero binding prefix'],
 'encode_substZeroFormula': ['Definitional equality of substZeroFormula/bindNumeral, '
                             'encodeNFormula, encodeEquation, encodeATerm and diagCode'],
 'selfDiagCode': ['diagCode applied to the same original formula code as numeral and body-code '
                  'input'],
 'encode_selfSubstZeroFormula': ['Definitional equality of selfDiagCode and '
                                 "encode_substZeroFormula's fixed binding-prefix code"],
 'decode_diagCode': ['encode_substZeroFormula', 'decode_encodeNFormula'],
 'diagCode_decodes': ['encodeNFormula_surjective on arbitrary raw body code',
                      'decode_encodeNFormula',
                      'decode_diagCode'],
 'diagFormula': ['Existing pairFormula expanded arithmetic graphs',
                 'Five-tag formula-code arithmetic constants',
                 'NFormula existential registers 20 through 24 for the binding-prefix '
                 'intermediates'],
 'number_diagFormula': ['number_pairFormula',
                        'numberFormula and evalNumber definitions',
                        'Function.update evaluation and existential equality elimination',
                        'diagCode definition'],
 'selfDiagFormula': ['Existing pairFormula expanded arithmetic graphs',
                     'Fixed binding-prefix arithmetic with the same input in both code positions',
                     'Scoped existential registers 20 through 24; the sibling target is outside '
                     'these scopes'],
 'number_selfDiagFormula': ['number_pairFormula',
                            'numberFormula and evalNumber definitions',
                            'Function.update evaluation and existential equality elimination',
                            'selfDiagCode and diagCode definitions'],
 'diagonalTemplate': ['NFormula existential binding of target register 1',
                      'Conjunction of selfDiagFormula with the unchanged target'],
 'number_diagonalTemplate': ['number_selfDiagFormula',
                             'numberFormula binder semantics',
                             'Function.update evaluation and existential equality elimination'],
 'diagonalFixedPoint': ['substZeroFormula applied to diagonalTemplate and its actual '
                        'encodeNFormula code'],
 'number_diagonalFixedPoint': ['number_substZeroFormula',
                               'number_diagonalTemplate',
                               'encode_selfSubstZeroFormula',
                               'Both explicit Function.update operations retained for arbitrary '
                               'targets; no free-register premise'],
 'native_bindNumeral': ['nativeFormula_prepare for source and updated register environments',
                        'number_bindNumeral'],
 'native_diagFormula': ['nativeFormula_prepare', 'number_diagFormula'],
 'native_selfDiagFormula': ['nativeFormula_prepare', 'number_selfDiagFormula'],
 'native_diagonalFixedPoint': ['nativeFormula_prepare at both exact environments',
                               'number_diagonalFixedPoint'],
 'diagonalFixedPoint_reproductive_iff': ['prepareRegisters_admissible_iff from the admitted '
                                         'original source',
                                         'successor_prepareRegisters',
                                         'Existing Datum.successor_event for the complete '
                                         'reproductive datum',
                                         'native_diagonalFixedPoint',
                                         'nativeFormula_event transfers the exact interpretation '
                                         'across the same full event'],
 'diagonalFixedPoint_reproduction': ['diagonalFixedPoint_reproductive_iff',
                                     'Explicit target-truth hypothesis at the stated two-register '
                                     'environment; no unconditional truth or unprovability claim'],
 'formulaPacket': ['NativeExecution.prepareRegisters; unchanged executionDatum full reproductive '
                   'State',
                   'FormulaCoding.encodeNFormula stored as native numeral at register0; valuation '
                   'shifted to n+1; complete original left content retained'],
 'formulaPacketView': ['Projection/reindexing of actual content of existing executionDatum.State; '
                       'kernel, phase, direction and complete source side retained'],
 'formulaPacketView_packet': ['formulaPacket; formulaPacketView; '
                              'NativeExecution.prepareRegisters/sourceView; exact recovery of '
                              'complete source and shifted valuation'],
 'sourceView_formulaPacket': ['formulaPacket; formulaPacketView; '
                              'NativeExecution.prepareRegisters/sourceView; exact recovery of '
                              'complete source and shifted valuation'],
 'sourceView_formulaPacketView': ['formulaPacket; formulaPacketView; '
                                  'NativeExecution.prepareRegisters/sourceView; exact recovery of '
                                  'complete source and shifted valuation'],
 'formulaPacket_code': ['formulaPacket; actual naturalSection values at the specified existing '
                        'content indices'],
 'formulaPacket_valuation': ['formulaPacket; actual naturalSection values at the specified '
                             'existing content indices'],
 'formulaPacket_code_readOrigin': ['formulaPacket actual stored sections',
                                   'NativeArithmetic.readOrigin_scalarSection'],
 'formulaPacket_valuation_readOrigin': ['formulaPacket actual stored sections',
                                        'NativeArithmetic.readOrigin_scalarSection'],
 'formulaPacket_injective': ['Actual complete source recovery via sourceView',
                             'NativeArithmetic.naturalSection_injective at every register',
                             'FormulaCoding.encodeNFormula_injective'],
 'formulaPacket_admissible_iff': ['NativeExecution.prepareRegisters_admissible_iff; unchanged full '
                                  'reproductive admission'],
 'formulaPacketView_admissible_iff': ['Datum.admissible_iff; actual unchanged complete admitted '
                                      'kernel/frame in shifted view'],
 'successor_formulaPacket': ['NativeExecution.successor_prepareRegisters; exact whole-state '
                             'equality under current successor'],
 'formulaPacketView_successor': ['Current full successor and its pointwise section transport',
                                 'State constructor congruence; extensionality over every source '
                                 'and shifted-register index'],
 'formulaPacket_event_iff': ['formulaPacket_admissible_iff; successor_formulaPacket; sourceView '
                             'recovery',
                             'Datum.event_output_unique; Datum.successor_event; full existing '
                             'Specification'],
 'orbit_formulaPacket': ['successor_formulaPacket; Datum.orbit; induction on actual successor '
                         'iteration'],
 'formulaPacket_orbit_admissible_iff': ['Datum.orbit_admissible_iff; formulaPacket_admissible_iff; '
                                        'full source-domain reflection'],
 'formulaPacket_four_returns': ['orbit_formulaPacket; Datum.four_returns from current complete '
                                'reproductive construction'],
 'StoredFormulaHolds': ['Actual stored code section equals native naturalSection',
                        'FormulaCoding.decodeNFormula; NativeQuantifiers.NativeFormula on actual '
                        'formulaPacketView',
                        'No stored truth/status bit or independent model field'],
 'storedFormulaHolds_packet_iff': ['Actual formulaPacket code; naturalSection_injective; '
                                   'FormulaCoding.decode_encodeNFormula',
                                   'formulaPacketView_packet; '
                                   'NativeQuantifiers.nativeFormula_prepare'],
 'formulaCode_successor_iff': ['Datum.admissible_iff and existing sharedReturn_unitary',
                               'Actual full section transport; '
                               'NativeEquations.sectionMap_injective',
                               'NativeArithmetic.sectionMap_scalarSection; exact native section '
                               'equality, not only origin readout'],
 'storedFormulaHolds_successor_iff': ['StoredFormulaHolds; formulaCode_successor_iff; '
                                      'formulaPacketView_successor',
                                      'formulaPacketView_admissible_iff; '
                                      'NativeQuantifiers.nativeFormula_successor'],
 'storedFormulaHolds_event_iff': ['Datum.event_output_unique; Datum.successor_event',
                                  'storedFormulaHolds_successor_iff for the actual admitted event'],
 'formulaPacket_reproduction': ['formulaPacket_event_iff; Datum.successor_event',
                                'storedFormulaHolds_packet_iff; actual native formula-code '
                                'sections at both complete endpoints'],
 'formulaPacket_history': ['Datum.orbit_event; formulaPacket_admissible_iff',
                           'orbit_formulaPacket; storedFormulaHolds_packet_iff; actual code '
                           'section retained'],
 'termRegisters': ['Actual finite syntax references; term recursion'],
 'formulaRegisters': ['Actual formula syntax; erase bound register and union free supports'],
 'evalNumber_congr_registers': ['Structural term induction; equality on actual reference set'],
 'numberFormula_congr_registers': ['Structural formula induction; binder updates agree on body '
                                   'support'],
 'numberFormula_update_not_free': ['numberFormula_congr_registers and Function.update_of_ne'],
 'numberFormula_closed': ['numberFormula_congr_registers with proved empty free support'],
 'nativeFormula_closed': ['nativeFormula_prepare and numberFormula_closed; arbitrary source states '
                          'retained'],
 'formulaRegisters_bindNumeral': ['Actual binding prefix syntax; finite-set erase identity'],
 'formulaRegisters_diagFormula': ['Kernel computation on the fixed expanded arithmetic AST'],
 'formulaRegisters_selfDiagFormula': ['Kernel computation on the fixed expanded arithmetic AST'],
 'formulaRegisters_diagonalFixedPoint': ['formulaRegisters_bindNumeral, '
                                         'formulaRegisters_selfDiagFormula and exact binder '
                                         'erasure'],
 'number_diagonalFixedPoint_fresh': ['number_diagonalFixedPoint; numberFormula_congr_registers '
                                     'removes update0 only with explicit syntactic nonoccurrence'],
 'diagonalFixedPoint_closed': ['Exact free-support formula and target free-support subset of its '
                               'code input'],
 'closed_diagonalFixedPoint': ['diagonalFixedPoint_closed and derived nonoccurrence of0 for '
                               'single-input target'],
 'native_closed_diagonalFixedPoint': ['closed_diagonalFixedPoint and existing '
                                      'nativeFormula_prepare'],
 'stored_diagonalFixedPoint_iff': ['storedFormulaHolds_packet_iff and closed_diagonalFixedPoint; '
                                   'no provability predicate stipulated'],
 'stored_diagonal_reproductive_iff': ['diagonalFixedPoint_closed, formulaPacket_event_iff, full '
                                      'source successor_event, actual formulaPacket_code and '
                                      'stored_diagonalFixedPoint_iff'],
 'stored_diagonal_history_iff': ['Full orbit_event from original admission, orbit_formulaPacket, '
                                 'actual stored code and stored_diagonalFixedPoint_iff']})

# Source-level review annotations for the quantified extension.
SUPPLIERS.update(json.loads((OUT / "quantified-suppliers.json").read_text()))
SUPPLIERS.update(json.loads((OUT / "representation-suppliers.json").read_text()))
SUPPLIERS.update(json.loads((OUT / "self-representation-suppliers.json").read_text()))

def main():
    manifest = json.loads((OUT / 'pre-full-datum-repair-manifest.json').read_text())
    archive = ROOT / manifest['archive']
    assert hashlib.sha256(archive.read_bytes()).hexdigest() == manifest['sha256']
    old_decls, old_checks = [], []
    with tarfile.open(archive) as arc:
        for item in manifest['sources']:
            raw = arc.extractfile(item['path']).read()
            assert hashlib.sha256(raw).hexdigest() == item['sha256']
            src, path = raw.decode(), item['path']
            if path.startswith('Drk/Papers/Logicality/') and path.endswith('.lean'):
                module = Path(path).stem
                for d in declarations(src, path):
                    d['disposition'] = DISPOSITION[module]
                    old_decls.append(d)
            elif path.startswith('checks/'):
                for name in re.findall(r'^#print axioms (\S+)', src, re.M):
                    old_checks.append({'name': name, 'check': path})
    old_by_name = {d['name']: d for d in old_decls}
    for old in old_checks:
        assert old['name'] in old_by_name, old
        old['disposition'] = old_by_name[old['name']]['disposition']
    assert len(old_checks) == 82
    current, checked = [], []
    for module in MODULES:
        path = f'Drk/Papers/Logicality/{module}.lean'
        for d in declarations((ROOT / path).read_text(), path):
            short = d['name'].split('.')[-1]
            d['reviewed_suppliers_or_definitions'] = SUPPLIERS[short]
            current.append(d)
    for p in sorted((ROOT / 'checks').glob('Logicality*Checks.lean')):
        checked += re.findall(r'^#print axioms (\S+)', p.read_text(), re.M)
    theorems = [d['name'] for d in current if d['kind'] in ('theorem', 'lemma')]
    assert len(theorems) == len(checked) == 599
    assert len(set(checked)) == len(checked)
    assert set(theorems) == set(checked)
    local, edges = closure(ENTRY)
    assert len(list((ROOT / 'Drk/Papers/Logicality').glob('*.lean'))) == 48
    for module in REMOVED:
        assert not (ROOT / f'Drk/Papers/Logicality/{module}.lean').exists()
        for base in ['.lake/build/lib/lean', '.lake/build/ir']:
            assert not list((ROOT / base / 'Drk/Papers/Logicality').glob(module + '.*'))
    assert not (ROOT / 'checks/LogicalityObligationsChecks.lean').exists()
    umbrellas = ['Drk', 'Drk.Papers.DistinguishedReproducingKernel', 'Drk.Papers.NoFreeParameters']
    boundaries = {}
    for umbrella in umbrellas:
        reachable, _ = closure(umbrella)
        hits = [m for m in reachable if m == ENTRY or m.startswith(ENTRY + '.')]
        assert not hits, (umbrella, hits)
        boundaries[umbrella] = {'logicality_reachable': False, 'local_modules': len(reachable)}
    assert not set(umbrellas) & set(local)
    old_names = set(old_by_name) - set(d['name'] for d in current)
    uses = []
    for folder in ['Drk', 'checks']:
        for p in (ROOT / folder).rglob('*.lean'):
            if p.name == 'LogicalityChecks.lean':
                continue  # Intentional negative API assertions, compiled by Lean.
            src = p.read_text()
            for name in old_names:
                if re.search(re.escape(name) + r'(?![\w.])', src):
                    uses.append({'path': str(p.relative_to(ROOT)), 'name': name})
    assert not uses, uses
    report = {
        'date': '2026-10-28', 'scope': 'Full reproductive datum with native additive and numeral arithmetic, effective numerical substitution, explicit checked arithmetic proofs, and complete reproductive witness correspondence; native register execution, generated-numeral quantifiers and concrete arithmetic code/checker-clause graphs; uniform recursive graphs for the complete existing checker and term/equation substitution; quantified formula coding, bound numeral instantiation, scoped native semantic diagonalization and actual stored formula witnesses; a sound seven-rule quantified calculus, uniform formula substitution/checker graphs, semantic incompleteness and actual stored code/truth/unprovability carriage; finite TraceProof certificate checking, reversible certificate coding and exact old-checker instance derivability in the extension; complete source/sentence/certificate/valuation carriage; exact own-checker arithmetic graph, same-checker instance self-representation and a new closed semantic diagonal witness for unchanged TraceProof; valid-frame kernel orbit transport and event-certified source satisfaction. Intended-theory correspondence, internal diagonal/derivability and authority, Godel II, recursive native execution and semantic basis change remain open',
        'archive_validated': manifest['archive'], 'module_dispositions': DISPOSITION,
        'superseded_declaration_count': len(old_decls), 'superseded_declarations': old_decls,
        'superseded_audited_theorems': old_checks,
        'current_declaration_count': len(current), 'current_theorem_count': len(theorems),
        'current_declarations': current, 'all_current_theorems_registered': True,
        'no_remaining_uses_of_removed_declarations': True, 'no_removed_compiled_modules': True,
        'umbrella_import_boundaries': boundaries,
        'local_import_modules': local, 'local_import_edges': edges,
        'current_import_sources': [record(m.replace('.', '/') + '.lean') for m in local],
        'checks': [record(str(p.relative_to(ROOT))) for p in sorted((ROOT / 'checks').glob('Logicality*Checks.lean'))],
        'scope_limits': [
            'Selection statements preserve the existing constructor, unit-anchor and same-generator trace certificates.',
            'Whole-state covariance uses only the existing proved unitary symmetry.',
            'Native additive and numeral arithmetic meaning, reversible syntax/proof codes, effective numerical substitution and explicit proof checking are proved with full-state/event correspondence. Native arithmetic register execution, generated-numeral quantifiers and arithmetic graphs for pairing, division, numerical proof instantiation, substitution leaves and checker reflexivity are proved. Uniform recursive graphs for closed evaluation, general term/equation substitution and the complete existing equational checker are proved on all raw codes with native/full-state correspondence. Quantified formula coding, numeral instantiation by binding, native semantic diagonalization with proved free-register scope and actual stored formula/valuation witnesses are proved. The seven-rule NProof calculus has proved soundness, total coding, a uniform checker graph and a closed true sentence with neither it nor its negation certifiable. Stored sentence code, native truth and unprovability have whole-state event/history/four-return correspondence and evaluator-specific no-promotion/basis exclusion. Recursive native algorithm execution, intended-theory identification, further internal strength and diagonal derivations, self-authority and semantic basis-change claims remain open, not refuted. The proposed atomic-only checker is not installed as a quantified calculus. Calculation is not identified with a reproductive step.',
            'The explicit TraceProof extension verifies finite bounded certificates; no semantic guard is used. Exact closed instances of the old NProof checker have coded derivations in this extension. Its own exact arithmetic checker graph and same-checker instance representation are now proved using actual list-chain reconstruction. A fresh own-checker closed semantic diagonal witness has full reproductive carriage. This does not supply general arithmetic completeness, extracted proof search, internal diagonal or derivability conditions, Godel II, or internal authority. Event-certified satisfaction is an explicit conjunction with original admission, not source-admission arithmetization. Kernel inequality transport retains the valid-frame condition.',
            'No growth, compulsory state change, monotonic content or artificial history-counter premise is introduced.',
            'Supplier annotations are reviewed source correspondence; Lean builds and axiom audits are recorded separately.'
        ]}
    (OUT / 'full-datum-audit.json').write_text(json.dumps(report, indent=2) + '\n')
    print(f'Audited {len(old_decls)} superseded declarations / {len(old_checks)} former theorem reports; '
          f'{len(current)} current declarations / {len(theorems)} registered theorems; '
          f'{len(local)} local source modules. Import and removal boundaries passed.')


if __name__ == '__main__':
    main()
