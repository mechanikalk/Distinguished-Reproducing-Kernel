"""Source-only datum inventory. Writes only this private analysis directory."""
from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
assert ROOT.name == 'concise-ch2-cp2'
NFP = 'Drk/Papers/NoFreeParameters/'
LOG = 'Drk/Papers/Logicality/'
CON = 'Concise/'
files = {}

def source(path):
    p = ROOT / path
    b = p.read_bytes()
    files[path] = hashlib.sha256(b).hexdigest()
    return b.decode()

def ref(path, name):
    t = source(path)
    pattern = r'^(?:private )?(?:def|abbrev|theorem|structure|inductive) ' + re.escape(name) + r'(?:\s|\{|\(|:)'
    found = [i for i, line in enumerate(t.splitlines(), 1) if re.search(pattern, line)]
    assert len(found) == 1, (path, name, found)
    return {'path': path, 'line': found[0], 'declaration': name}

def nref(stem, name): return ref(NFP + stem + '.lean', name)
def cref(stem, name): return ref(CON + stem + '.lean', name)

spec = NFP + 'ReproductiveSpecificationSymmetry.lean'
global_file = NFP + 'GlobalReturnSuccessor.lean'
intrinsic = NFP + 'IntrinsicPhaseSuccessor.lean'
actual = ref(spec, 'actual_output_satisfies')
whole = ref(spec, 'Specification')

clauses = [
    {
        'id': 'admission.internal_kernel',
        'statement': 's.kernelIn = KernelJetCarrier.kernel compact 3',
        'source': ref(intrinsic, 'GluedAdmitted'),
        'external_status': 'A domain condition on the input, not a theorem for arbitrary s. Nonempty admitted states and preservation are proved.',
        'external_evidence': [ref(spec, 'recursive_specification'), ref(intrinsic, 'glued_step_admitted')],
        'native_expression': 'Not literal: an arbitrary two-argument function field and its whole equality are outside the scalar grammar.',
        'native_checking': 'No native Specification formula or acceptance proof.',
        'blockers': ['function_terms_and_extensional_equality', 'domain_not_universal']
    },
    {
        'id': 'admission.phase_unit',
        'statement': 'norm(s.phase) = 1',
        'source': ref(global_file, 'ValidFrame'),
        'external_status': 'Input domain condition; renewed by the calculated successor and realized by a seed.',
        'external_evidence': [ref(spec, 'recursive_specification'), ref(intrinsic, 'glued_step_admitted')],
        'native_expression': 'Can encode the algebraic equivalent conjugate(delta)*delta=1; literal norm and real scalars are absent. An exact semantic equivalence is needed.',
        'native_checking': 'Equality is expressible, but an equality antecedent is rejected by nonzeroPremises; no claim that every delta is unit.',
        'blockers': ['equality_premises', 'norm_to_star_equivalence', 'domain_not_universal']
    },
    {
        'id': 'admission.direction_unit',
        'statement': 'sum i:Fin 2, Complex.normSq(s.direction i) = 1',
        'source': ref(global_file, 'ValidFrame'),
        'external_status': 'Input domain condition; renewed by the calculated successor and realized by a seed.',
        'external_evidence': [ref(spec, 'recursive_specification'), ref(intrinsic, 'glued_step_admitted')],
        'native_expression': 'The fixed two-coordinate equation conjugate(a)*a+conjugate(b)*b=1 is expressible. Need the exact bridge from the real normSq equation.',
        'native_checking': 'Cannot currently use this equality as a premise.',
        'blockers': ['equality_premises', 'norm_to_star_equivalence', 'domain_not_universal']
    },
    {
        'id': 'companion.orthogonality',
        'statement': 'sum i:Fin 2, star(s.direction i)*mu i = 0',
        'source': whole,
        'external_status': 'Proved for the explicit companion; used as one defining condition for uniqueness.',
        'external_evidence': [nref('CarriedAnchorFrame', 'companion_orthogonal'), nref('CarriedAnchorFrame', 'companion_unique'), actual],
        'native_expression': 'Exactly expressible after flattening the two coordinates and substituting mu=(-delta*star(b),delta*star(a)).',
        'native_checking': 'The substituted equation is an unconditional polynomial identity within the existing normalizer fragment. No new Lean acceptance theorem was built in this analysis.',
        'blockers': ['existential_witness_and_uniqueness_for_full_clause']
    },
    {
        'id': 'companion.determinant',
        'statement': 'det([[s.direction 0,mu 0],[s.direction 1,mu 1]]) = s.phase',
        'source': whole,
        'external_status': 'Proved for the explicit companion under the unit-direction premise; used in companion uniqueness.',
        'external_evidence': [nref('CarriedAnchorFrame', 'frame_det'), nref('CarriedAnchorFrame', 'companion_unique'), actual],
        'native_expression': 'The fixed 2x2 determinant is exactly a scalar polynomial; its unit-direction implication is expressible.',
        'native_checking': 'Rejected as an implication by current equality-premise policy. The unconditional identity det=delta*(star(a)*a+star(b)*b) is in the normalizer fragment.',
        'blockers': ['equality_premises', 'existential_witness_and_uniqueness_for_full_clause']
    },
    {
        'id': 'output.returned_kernel',
        'statement': 'y.1 = fun z w => s.kernelIn (Q*z) (Q*w), Q=tangentGenerator(s.direction,mu)',
        'source': whole,
        'external_status': 'The actual returned kernel is calculated by this expression, not stipulated to equal K. Exact return to K is separately proved from admission and matrix invariance.',
        'external_evidence': [actual, ref(global_file, 'exact_kernel_return'), nref('KernelSectionTransport', 'kernel_unitary_invariant')],
        'native_expression': 'Known kernel and fixed matrix recipes can be expanded at arbitrary scalar point coordinates. Arbitrary kernel fields and whole function equality cannot be expressed.',
        'native_checking': 'Equality premises are needed for unitary transport. Noncompact whole equality also needs inverse congruence valid at zero; simply adding denominator guards would weaken the actual specification.',
        'blockers': ['function_terms_and_extensional_equality', 'equality_premises', 'total_inverse_congruence']
    },
    {
        'id': 'output.internal_kernel',
        'statement': 'y.2.kernelIn = y.1',
        'source': whole,
        'external_status': 'Definitional for the calculated output; included in actual_output_satisfies and the evaluated-construction kernel-components theorem.',
        'external_evidence': [actual, nref('GeneratedConstructionIdentification', 'evaluated_kernel_components')],
        'native_expression': 'Arbitrary kernel fields and their equality are outside the scalar language.',
        'native_checking': 'No native state/kernel syntax; a reflexive scalar surrogate would not establish this whole clause.',
        'blockers': ['function_terms_and_extensional_equality', 'actual_state_field_interpretation']
    },
    {
        'id': 'output.phase',
        'statement': 'y.2.phase = s.phase',
        'source': whole,
        'external_status': 'Definitional for step/gluedStep; proved as part of the full output relation.',
        'external_evidence': [ref(global_file, 'step'), actual],
        'native_expression': 'Scalar equality is expressible. A binding of the variables to actual input/output phase fields is still needed.',
        'native_checking': 'After substituting the actual step, the equation becomes reflexive and checkable. Acceptance of an arbitrary two-register equality would not follow.',
        'blockers': ['actual_state_field_interpretation']
    },
    {
        'id': 'output.direction',
        'statement': 'y.2.direction = Q*s.direction, Q=tangentGenerator(s.direction,mu)',
        'source': whole,
        'external_status': 'Definitional for the actual step once mu is the calculated companion. Companion uniqueness makes the relation independent of witness choice.',
        'external_evidence': [ref(global_file, 'step'), actual, nref('CarriedAnchorFrame', 'companion_unique')],
        'native_expression': 'Both coordinate equations and the full finite matrix recipe are scalar polynomials. Vector/field bindings and the existential companion relation are not literal native syntax.',
        'native_checking': 'Can check a substituted polynomial identity; witness-independent full relation needs equality-premise reasoning and its exact state bridge.',
        'blockers': ['equality_premises', 'existential_witness_and_uniqueness_for_full_clause', 'actual_state_field_interpretation']
    },
    {
        'id': 'output.all_content_expansions',
        'statement': 'forall i:Index, forall p:Expansion compact (s.content i), y.2.content i = linearCombination (fun w => kernelSection compact 3 (Q*w)) p.val',
        'source': whole,
        'external_status': 'Proved for every expansion from pullback_section, linearity, and the expansion defining equality; no preferred expansion is assumed.',
        'external_evidence': [nref('GeneratedSectionPresentations', 'Expansion'), nref('GeneratedSectionPresentations', 'expansion_nonempty'), nref('GeneratedSectionPresentations', 'transported_expansion'), actual],
        'native_expression': 'Not literal: arbitrary Index, arbitrary finitely supported coefficient families, arbitrary sections, and the equality certifying Expansion are absent.',
        'native_checking': 'A fixed finite scalar sum can be unrolled, but this does not cover all finite support sizes, all presentations of one section, or all indexed content.',
        'blockers': ['section_terms_and_extensional_equality', 'all_finite_expansions', 'arbitrary_index_and_quantifier_sorts', 'equality_premises']
    }
]

# Independent arithmetic sanity check of proposed certificate witnesses only.
# This is deliberately not a Lean theorem or an audit of the running project.
def add(*ps):
    out = {}
    for p in ps:
        for m,c in p.items(): out[m] = out.get(m,0)+c
    return {m:c for m,c in out.items() if c}
def neg(p): return {m:-c for m,c in p.items()}
def mul(p,q):
    out={}
    for m,c in p.items():
        for n,d in q.items():
            k=tuple(sorted(m+n));out[k]=out.get(k,0)+c*d
    return {m:c for m,c in out.items() if c}
def var(v): return {(v,):1}
one={():1}
a,b,ca,cb,d,m,n=map(var,['a','b','star(a)','star(b)','delta','m0','m1'])
N=add(mul(ca,a),mul(cb,b))
P=add(N,neg(one))
O=add(mul(ca,m),mul(cb,n))
D=add(mul(a,n),neg(mul(m,b)),neg(d))
M0=neg(mul(d,cb));M1=mul(d,ca)
identities={
    'companion_orthogonal': (add(mul(ca,M0),mul(cb,M1)),{}),
    'companion_det_difference': (add(mul(a,M1),neg(mul(M0,b)),neg(d)),mul(d,P)),
    'unique_coordinate_0': (add(m,mul(d,cb)),add(mul(a,O),neg(mul(cb,D)),neg(mul(m,P)))),
    'unique_coordinate_1': (add(n,neg(mul(d,ca))),add(mul(b,O),mul(ca,D),neg(mul(n,P))))
}
assert all(lhs == rhs for lhs,rhs in identities.values())

data={
    'schema': 'datum-definition-native-inventory-v1',
    'status': 'source_inventory_complete',
    'scope': 'Read-only source analysis of the existing defining Specification and current native scalar language; private inventory only. No new Lean proof, build, axiom audit, source-ledger promotion, or main/frozen-package write.',
    'main_audits': 'Parent-owned full-main and standalone-foundation audits are not duplicated or represented as completed by this analysis.',
    'datum': {
        'parameters': ref(LOG+'Core.lean','Datum'),
        'parameters_exact': ['compact : Bool', 'Index : Type u'],
        'output_definition': ref(LOG+'Core.lean','Output'),
        'specification': whole,
        'native_full_specification_present': False,
        'native_quadrance_sentence_present': True,
        'progress_measure': 'No meaningful percentage: finite scalar checking and whole-state/all-expansion specification have different expression and proof requirements.',
        'existential_binding': 'Specification binds one mu:Fin 2 -> Complex after GluedAdmitted and shares that same witness across all seven following conjuncts.',
        'admission_scope': 'GluedAdmitted is an explicit domain condition, not asserted for every state. Nonemptiness and renewed admission are externally proved.',
        'uniqueness_scope': 'output_unique/exists_unique_output prove a unique complete output for each admitted input. They do not prove a single globally unique state, primitive datum, scalar field, or unrestricted fixed point.',
        'reproductive_results': [ref(spec,'actual_output_satisfies'),ref(spec,'output_unique'),ref(spec,'recursive_specification'),ref(LOG+'Core.lean','nonempty'),ref(LOG+'History.lean','four_returns')],
        'construction_boundary': nref('GeneratedConstructionIdentification','construction'),
        'construction_boundary_note': 'The existing constructor takes the explicit kernel, carriage, and finite evaluator from the implemented construction; its identification theorem is not a classification of all primitive datum realizations.'
    },
    'definitional_clauses': clauses,
    'current_native_capabilities': {
        'terms': cref('NativeGeometryCore','Term'),
        'term_constructors': ['var Nat','zero','one','neg','add','mul','inv','conj'],
        'formulas': cref('NativeGeometryCore','Formula'),
        'formula_constructors': ['scalar equality','scalar nonzero','conjunction','implication','forall one scalar variable'],
        'proof_language': cref('NativeGeometryCore','Proof'),
        'checker': cref('NativeGeometryCore','checkFormula'),
        'equality_premise_boundary': cref('NativeGeometryCore','nonzeroPremises'),
        'checker_fragment': 'Polynomial/rational/star normalization with syntactically supplied nonzero guards, conjunction, guarded implication, and capture-checked scalar forall. Equality antecedents are expressible but rejected. Nonzero conclusions must be present in the guard context.',
        'native_interpretation': cref('NativeGeometryInterpretation','NativeFormula'),
        'scalar_only_boundary': [cref('NativeGeometryInterpretation','evalNativeTerm'),cref('NativeGeometryInterpretation','term_is_scalar'),cref('NativeGeometryInterpretation','all_scalar_sections')],
        'scalar_only_note': 'Every interpreted term is an origin scalar section. The forall binder ranges over all scalar sections, not arbitrary sections; variables read constantPart, not the whole stored section.',
        'actual_packet_membership': [cref('NativeGeometryMembership','member_iff'),cref('NativeGeometryMembership','member_native'),cref('NativeGeometryMembership','member_history')],
        'membership_boundary': 'Accepted formulas genuinely inhabit an actual packet and reproduce, but member_iff still uses externally proved source admission. Current formula/proof codes do not encode the whole Specification.',
        'full_geometric_example': [cref('NativeQuadranceCore','sentence'),cref('NativeQuadranceCore','accepted'),cref('NativeQuadranceMeaning','sentence_iff'),cref('NativeQuadranceMembership','full_statement_of_member')],
        'example_scope': 'A full six-complex-coordinate guarded quadrance+spread=1 statement for both signs. It is a geometric consequence, not a native representation of all defining datum clauses.'
    },
    'minimal_blockers': {
        'equality_premises': 'Add a generic checked polynomial-consequence certificate and equality/congruence rules. Do not introduce a theorem-name or truth oracle. Scope/capture and star-equality handling must be sound.',
        'existential_witness_and_uniqueness_for_full_clause': 'The explicit companion supplies an actual candidate; native full existential/unique characterization still needs witness rules or a proved exact translation, not an assumed companion law.',
        'function_terms_and_extensional_equality': 'Represent or exactly translate arbitrary kernel fields, applications at all points, and whole equality. Evaluating finitely many samples is insufficient without a proved completeness theorem.',
        'total_inverse_congruence': 'Noncompact K=(1-overlap)^3 inverse is defined on all complex coordinates with total inverse. Whole Specification has no denominator exclusion. Generic equality congruence for inv preserves singular points; guarded field cancellation alone cannot.',
        'section_terms_and_extensional_equality': 'Represent whole sections and pointwise interpretation, with extensional equality proved; constantPart/scalarSection does not recover arbitrary content.',
        'all_finite_expansions': 'Represent arbitrary finite coefficient/label families and their equality to an input section; prove transport by structural induction/linearity and independence of every representation. Each support is finite, but no fixed support-size bound appears in the specification. This is not an infinite-series clause.',
        'arbitrary_index_and_quantifier_sorts': 'Specification ranges over arbitrary Index:Type u and all Expansion subtypes. Existing forall is only over Complex. A fixed-length scalar encoding or one selected index does not preserve that scope.',
        'actual_state_field_interpretation': 'Tie syntax to actual input/output kernel, phase, direction and content fields with proved interpretation equations, instead of supplying those equations as primitive realization assumptions.',
        'norm_to_star_equivalence': 'Prove the exact algebraic translations of phase norm and direction normSq constraints, including reverse implications where claiming full Specification equivalence.',
        'domain_not_universal': 'Preserve the admitted-input hypotheses and separately internalize an actual nonempty witness and closure; do not silently treat domain conditions as unconditional laws.',
        'foundations': 'Init syntax/Nat/Int/list recursion and Lean logic are used by the core; Complex, its field/star operations, and Mathlib are used by semantics and the datum. Empty declared axiom closure for core declarations does not derive these foundations from the datum or eliminate the semantic proof dependencies.'
    },
    'concrete_next_proof_target': {
        'name': 'Native companion characterization and uniqueness under polynomial equality premises',
        'external_source': nref('CarriedAnchorFrame','companion_unique'),
        'variables': ['a','b','delta','m0','m1'],
        'definitions': {'N':'star(a)*a+star(b)*b','P':'N-1','O':'star(a)*m0+star(b)*m1','D':'a*m1-m0*b-delta','companion':'(-delta*star(b),delta*star(a))'},
        'full_scalar_sentence': 'forall a b delta m0 m1, (N=1 and O=0 and D=0) -> (m0=-delta*star(b) and m1=delta*star(a))',
        'explicit_certificate_identities': {
            'existence_orthogonality': 'star(a)*(-delta*star(b))+star(b)*(delta*star(a)) = 0',
            'existence_determinant': 'a*(delta*star(a))-(-delta*star(b))*b-delta = delta*P',
            'unique_coordinate_0': 'm0+delta*star(b) = a*O-star(b)*D-m0*P',
            'unique_coordinate_1': 'm1-delta*star(a) = b*O+star(a)*D-m1*P'
        },
        'arithmetic_sanity_check': {'method':'Python sparse commutative polynomials over integer coefficients, with star(a),star(b) treated as independent variables','all_four_identities_verified':True,'lean_proof_claim':False},
        'minimal_checker_extension': 'A proof constructor supplies coefficient polynomials witnessing goalDifference=sum multiplier_i*premiseDifference_i; the checker normalizes and compares both sides. Generic semantic soundness transfers equality premises. These first certificates need no inverses, new nonzero assumption, Groebner search, or conjugation of assumptions.',
        'acceptance_criteria': ['Prove generic certificate soundness for arbitrary polynomial equalities, not just this target.','Kernel-check the explicit companion existence equations and uniqueness sentence; encode actual proof/formula codes and use generic packet membership.','Prove an exact bridge to the original normSq/determinant/companion declarations without invoking old companion_unique or whole Specification as the acceptance supplier.','Reject corrupted multiplier certificates and wrong companion signs.','Keep original sources and the currently integrated cohort untouched during exploration.'],
        'what_this_closes': 'The scalar companion-defining equations and uniqueness used by the actual Specification, after the exact unit-direction bridge.',
        'what_remains': 'Whole kernel and state-field equality, arbitrary indexed/all-expansion content, existential/state logic, source admission, and foundational elimination.'
    },
    'anti_circularity': [
        'Do not define a primitive realization record whose assumed fields are the Specification clauses and then call projection of those fields a derivation.',
        'Do not replace the existing Specification by a weaker coefficient identity, a fixed expansion, or a guarded subset of its all-point kernel equality.',
        'Do not accept an external theorem name, Specification truth bit, or pre-proved realization law as a native certificate.',
        'A field-generic checker soundness theorem may state its ambient field/star assumptions honestly; it does not discharge them from the datum.',
        'A unique output for each input and four-return reproduction are distinct from primitive global fixed-point uniqueness.'
    ],
    'source_sha256': files
}
# Rehash every input after review assembly; no moving proof-source cohort.
assert all(hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==h for p,h in files.items())
out=HERE/'inventory.json'
out.write_text(json.dumps(data,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'path':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'clauses':len(clauses),'source_files':len(files),'certificate_identities':len(identities)}))
