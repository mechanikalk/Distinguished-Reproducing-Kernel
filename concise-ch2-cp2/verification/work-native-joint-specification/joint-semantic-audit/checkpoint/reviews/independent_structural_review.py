"""Read-only independent source/cohort/graph review; writes only this review directory.

No Lean execution and no import or execution of the audited route-policy helper.
"""
from pathlib import Path
from collections import Counter
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
B = HERE.parent
A = B / 'audit-2'
J = B.parent
R = J.parents[1]
BUILD = J / 'joint-proof/specification-meaning-1'
OUT = HERE / 'structural-review-independent-semantic-review.json'
assert not OUT.exists()

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def read(p):
    return json.loads(Path(p).read_text())

def verify_map(files):
    for p, expected in files.items():
        assert Path(p).is_file() and sha(p) == expected, p
    return len(files)

prep = read(B / 'preparation.json')
result = read(A / 'result.json')
inputs = read(A / 'inputs.json')
strict = read(BUILD / 'result.json')
strict_inputs = read(BUILD / 'inputs.json')
assert prep['status'] == result['status'] == 'passed'
assert strict['exit_code'] == result['exit_code'] == 0
assert strict['bound_inputs_unchanged']
assert result['bound_sources_artifacts_unchanged']
assert result['all_actual_import_artifacts_bound']
assert result['probe_and_actual_import_sets_equal']
assert strict['inputs_sha256'] == sha(BUILD / 'inputs.json')
assert result['inputs_sha256'] == sha(A / 'inputs.json')
assert prep['strict_build_result_sha256'] == sha(BUILD / 'result.json')
counts = {
    'strict_build_pins_rehashed': verify_map(strict_inputs),
    'preparation_files_rehashed': verify_map(prep['files']),
    'audit_input_files_rehashed': verify_map(inputs['files']),
}
assert counts == {'strict_build_pins_rehashed': 194,
                  'preparation_files_rehashed': 11477,
                  'audit_input_files_rehashed': 11482}
for p in BUILD.iterdir():
    if p.is_file():
        assert sha(p) == sha(B / 'source-builds' / BUILD.name / p.name), p
assert sha(BUILD / 'helper.py') == strict_inputs[str(J / 'joint-proof/build_semantic.py')]
source = J / 'joint-proof/NativeJointSpecificationMeaning.lean'
artifact = source.with_suffix('.olean')
assert sha(source) == sha(BUILD / 'source.lean') == prep['source_sha256'] == strict['source_sha256']
assert sha(artifact) == prep['artifact_sha256'] == strict['artifact_sha256']
for dest, info in prep['origins'].items():
    assert sha(dest) == sha(info['origin']) == info['sha256'], dest
assert len(prep['origins']) == 208

actual = read(A / 'imported-modules.json')
probe = read(B / 'probe-imported-modules.json')
assert len(actual) == len(set(actual)) == 5626
assert set(actual) == set(probe)
resolved = read(A / 'resolved-import-artifacts.json')
assert not resolved['missing']
resolved_rows = {r['module']: r for r in resolved['rows']}
source_rows = {r['module']: r for r in read(B / 'resolved-probe-imports.json')}
assert set(resolved_rows) == set(source_rows) == set(actual)
roots = [Path(p) for p in inputs['LEAN_PATH'].split(':')]
assert inputs['LEAN_PATH'] == (B / 'LEAN_PATH').read_text().strip()
assert not any('/physics/fpl/v2' in str(p) for p in roots)
missing_sources = []
for name in actual:
    suffix = Path(name.replace('.', '/') + '.olean')
    actual_path = next(p / suffix for p in roots if (p / suffix).is_file())
    row, src_row = resolved_rows[name], source_rows[name]
    assert str(actual_path) == row['artifact'] == src_row['artifact']
    assert sha(actual_path) == row['sha256'] == src_row['artifact_sha256'] == inputs['files'][str(actual_path)]
    if 'source' in src_row:
        assert sha(src_row['source']) == src_row['source_sha256'] == inputs['files'][src_row['source']]
    else:
        missing_sources.append(name)
assert missing_sources == ['Lake.Util.Casing']

old_result = read(B / 'result.json')
assert old_result['status'] == 'failed' and old_result['exit_code'] == -6
assert old_result['inputs_sha256'] == sha(B / 'inputs.json')
assert old_result['bound_sources_artifacts_unchanged']
assert 'stack overflow' in (B / 'output.log').read_text().lower()
assert (B / 'Audit.lean').read_text().replace(str(B), str(A)) == (A / 'Audit.lean').read_text()
assert result['command'] == [old_result['command'][0], '-DwarningAsError=true', '-s', '262144', str(A / 'Audit.lean')]
retry = read(A / 'retry-provenance.json')
assert retry['failed_result_sha256'] == sha(B / 'result.json')
old_policy_result = read(A / 'failed-route-policy-1/result.json')
assert old_policy_result['exit_code'] == 1

raw = read(A / 'full-graph.json')
graph = {row['name']: row for row in raw}
assert len(graph) == len(raw) == 55720
assert all(row['kind'] != 'missing' for row in raw)
edges = {n: set(row['dependencies']) | set(row['type_references']) | set(row['body_references'])
         for n, row in graph.items()}
assert all(v <= graph.keys() for v in edges.values())
assert all(edges[n] == set(graph[n]['dependencies']) for n in graph)
assert sum(map(len, edges.values())) == 551332
assert sum(len(row['dependencies']) for row in raw) == 720659
axioms = {n for n, row in graph.items() if row['kind'] == 'axiom'}
assert axioms == {'propext', 'Classical.choice', 'Quot.sound'}

def closure(root):
    seen, pending = set(), [root]
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        pending.extend(edges[name] - seen)
    return seen

P = 'Concise.NativeJointSpecificationMeaning.'
C = 'Concise.NativeJointSpecificationCertificate.'
SA = 'Concise.NativeJointSpecificationStructuralAccepted.'
CC = 'Concise.NativeJointCompositionalCertificate.'
L = 'Concise.NativeJointSpecificationLiteral.'
theorems = ['raw_of_accepted', 'generic_of_accepted', 'generic', 'source_of_accepted', 'source']
owners = {P + n for n in theorems}
assert re.findall(r'^theorem\s+(\w+)', source.read_text(), re.M) == theorems
assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', source.read_text())
assert set(read(A / 'compiled-inventory.json')) == owners
assert {n for n, row in graph.items() if row['module'] == 'NativeJointSpecificationMeaning'} == owners
owned_report = read(A / 'owned-axioms.json')
owned = {row['name']: row for row in owned_report['rows']}
assert set(owned) == owners and owned_report['owned_count'] == 5
assert all(row['kind'] == 'theorem' for row in owned.values())

alias = L + 'RuleCode'
alias_body = {'Sum', 'Concise.NativeJointCombinedCore.RuleCode', 'Concise.NativeJointFiniteInference.RuleCode'}
assert graph[alias]['kind'] == 'definition'
assert not graph[alias]['type_references']
assert set(graph[alias]['body_references']) == alias_body
assert not (closure(alias) & axioms)
certificate_aliases = {C + 'P', C + 'RuleCode', C + 'inferRule'}
assert all(graph[n]['kind'] == 'definition' for n in certificate_aliases)
assert set(graph[C + 'RuleCode']['body_references']) == {alias}
assert set(graph[C + 'P']['body_references']) == {'Concise.NativeJointExtensible.Proof', C + 'RuleCode'}
assert set(graph[C + 'inferRule']['body_references']) == {
    'Concise.NativeJointRuleUnion.infer', 'Concise.NativeJointCombinedCore.RuleCode',
    'Concise.NativeJointFiniteInference.RuleCode', 'Concise.NativeJointCombinedCore.inferRule',
    'Concise.NativeJointFiniteInference.inferRule'}
assert not any('StructuralScalar' in n for n in graph[C + 'inferRule']['body_references'])

drk_inventory = read(A / 'imported-drk-theorem-inventory.json')
drk = {row['name'] for row in drk_inventory}
assert len(drk) == len(drk_inventory) == 1239
assert all(row['module'].startswith('Drk.') for row in drk_inventory)
spec_context = 'Drk.FPL.ReproductiveSpecificationSymmetry.Specification._proof_1'
assert graph[spec_context]['kind'] == 'theorem'
assert set(graph[spec_context]['body_references']) == {'Nat.instNeZeroSucc', 'OfNat.ofNat', 'Nat', 'instOfNatNat'}
independent = {P + n for n in ['raw_of_accepted', 'generic_of_accepted', 'source_of_accepted']}
fixed_modules = {'NativeJointSpecificationLiteral', 'NativeJointSpecificationStructuralAccepted'}
fixed_module_nodes = {n for n, row in graph.items()
                      if row['module'] in fixed_modules or row['module'].startswith('NativeJointCompositional')}
fixed_names = {C + 'certificate', C + 'accepted', SA + 'accepted', SA + 'boolean_accepted',
               CC + 'accepted', CC + 'emitted_root_accepted', CC + 'exact_raw_certificate', L + 'certificate'}
fixed_leafs = {n for n in graph if n.startswith('Concise.') and n.rsplit('.', 1)[-1] in
              {'accepted', 'certificate', 'code_accepted', 'full', 'complex_full', 'fields_unique', 'relation_unique'}}
nodechecks = {n for n in graph if re.fullmatch(re.escape(CC) + r'cAccepted\d+', n)}
assert nodechecks == {CC + 'cAccepted' + str(i) for i in range(569)}

required_direct = {
    P + 'raw_of_accepted': {'Concise.NativeJointBooleanChecker.check_sound', 'Concise.NativeJointFiniteAdjointCertificateMeaning.rules_sound'},
    P + 'generic_of_accepted': {P + 'raw_of_accepted', 'Concise.NativeJointSentenceStaged.elaborates', 'Concise.NativeJointGenericSentence.eval_sentence_iff'},
    P + 'generic': {P + 'generic_of_accepted', C + 'certificate', C + 'accepted'},
    P + 'source_of_accepted': {P + 'raw_of_accepted', 'Concise.NativeJointSentenceMeaning.rawHolds_sentence_iff_source', 'Concise.NativeJointComplexRules.interpretation'},
    P + 'source': {P + 'source_of_accepted', C + 'certificate', C + 'accepted'},
}
reported_gates = read(A / 'all-owned-route-gates.json')
owner_results = {}
for name in sorted(owners):
    reachable = closure(name)
    expected_drk = {spec_context} if name in {P + 'source', P + 'source_of_accepted'} else set()
    assert reachable & drk == expected_drk
    assert reachable & axioms == axioms
    row = owned[name]
    assert row['equal'] and set(row['builtin_axioms']) == set(row['memoized_axioms']) == reachable & axioms
    assert required_direct[name] <= set(graph[name]['body_references'])
    if name in independent:
        assert reachable & fixed_module_nodes == {alias}
        assert not (reachable & fixed_names)
        assert not (reachable & fixed_leafs)
        assert {n for n in reachable if graph[n]['module'] == 'NativeJointSpecificationCertificate'} == certificate_aliases
    else:
        assert fixed_names <= reachable
        assert nodechecks <= reachable
    if name in {P + 'raw_of_accepted', P + 'generic_of_accepted', P + 'generic'}:
        assert 'Concise.NativeJointScalarReflectionSemantics.ComplexInterpretation' in graph[name]['type_references']
    else:
        assert 'Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted' in graph[name]['type_references']
    gate = reported_gates[name]
    assert gate['dependency_count'] == len(reachable)
    assert gate['axioms'] == sorted(reachable & axioms)
    assert gate['old_drk_theorems_expected'] == sorted(expected_drk)
    assert gate['actual_compositional_node_checks'] == len(nodechecks & reachable)
    owner_results[name] = {
        'closure_size': len(reachable), 'axioms': sorted(reachable & axioms),
        'old_drk_theorems': sorted(expected_drk),
        'fixed_certificate_provider_independent': name in independent,
        'compositional_node_checks': len(reachable & nodechecks),
        'literal_module_names': sorted(n for n in reachable if graph[n]['module'] == 'NativeJointSpecificationLiteral'),
        'certificate_module_names': sorted(n for n in reachable if graph[n]['module'] == 'NativeJointSpecificationCertificate'),
        'direct_body_routes_verified': sorted(required_direct[name]),
    }

source_equiv = 'Concise.NativeJointSentenceMeaning.rawHolds_sentence_iff_source'
equiv_closure = closure(source_equiv)
assert equiv_closure & drk == {spec_context}
assert not (equiv_closure & (fixed_module_nodes - {alias}))
assert not (equiv_closure & fixed_names)
policy_provenance = read(A / 'context-policy-provenance.json')
verify_map(policy_provenance)
prior_sentence = read(J / 'elaboration/sentence-audit/all-owned-route-gates.json')
prior_membership = read(J / 'membership-audit/all-owned-route-gates.json')
assert prior_sentence[source_equiv]['diagnostic_expected_present'] == [spec_context]
assert prior_membership['Concise.NativeJointSpecificationMembership.source_of_accepted']['historical_suppliers_expected_present'] == [spec_context]

# Validate every published route edge against compiled TYPE/BODY references,
# independently of the helper's path search and asserted route endpoints.
paths = read(A / 'route-paths.json')
route_count = 0
for root, targets in paths.items():
    for target, steps in targets.items():
        cursor = root
        for step in steps:
            assert step['from'] == cursor
            field = {'TYPE': 'type_references', 'BODY': 'body_references', 'DECLARATION': 'dependencies'}[step['edge']]
            assert step['to'] in graph[cursor][field]
            cursor = step['to']
        assert cursor == target
        route_count += 1

summary = read(A / 'summary.json')
assert summary['status'] == 'passed'
assert summary['full_graph_nodes'] == len(graph)
assert summary['complete_union_edges'] == sum(map(len, edges.values()))
assert summary['axioms_retained'] == sorted(axioms)
assert summary['actual_imported_modules'] == len(actual)
assert summary['audit_result_sha256'] == sha(A / 'result.json')
assert summary['inputs_sha256'] == sha(A / 'inputs.json')
assert summary['prior_exact_context_policy_sources'] == policy_provenance

evidence_paths = [source, artifact, BUILD / 'result.json', BUILD / 'inputs.json', BUILD / 'source.lean',
                  BUILD / 'helper.py', BUILD / 'compile.log', B / 'preparation.json', B / 'prepare.py',
                  B / 'Audit.lean', B / 'run.py', B / 'inputs.json', B / 'result.json', B / 'output.log',
                  B / 'resolved-probe-imports.json', B / 'collector-provenance.json',
                  A / 'Audit.lean', A / 'run.py', A / 'inputs.json', A / 'result.json', A / 'output.log',
                  A / 'full-graph.json', A / 'owned-axioms.json', A / 'compiled-inventory.json',
                  A / 'owned-expression-fingerprints.json', A / 'imported-modules.json',
                  A / 'imported-drk-theorem-inventory.json', A / 'resolved-import-artifacts.json',
                  A / 'check_routes.py', A / 'route-paths.json', A / 'all-owned-route-gates.json',
                  A / 'summary.json', A / 'retry-provenance.json', A / 'context-policy-provenance.json',
                  A / 'failed-route-policy-1/check_routes.py', A / 'failed-route-policy-1/result.json',
                  Path(__file__)]
report = {
    'status': 'passed', 'reviewer': '/root/structural_review', 'unresolved': [],
    'method': 'Independent read-only source, helper, current-file rehash, compiled graph union and per-owner closure review; no Lean compile and no execution/import of supplied route checker.',
    'source_review': [
        'All five theorem statements and bodies inspected. Arbitrary raw proof uses generic Boolean soundness with explicit ComplexInterpretation and original finite rule soundness.',
        'Generic meaning uses exact staged elaboration and exact evaluation equivalence. Source meaning preserves arbitrary Index, both compact values and GluedAdmitted, then concludes unique full Specification.',
        'Fixed generic/source theorems instantiate the arbitrary-proof lemmas with actual certificate and accepted theorem. No target rule, new axiom, sorry, native_decide, or primitive-foundation claim introduced.',
        'The explicit interpreter and source admission remain assumptions. Lean standard axioms and Mathlib remain in the semantic layer.'
    ],
    'bindings': {**counts, 'private_source_artifact_pairs': len(prep['origins']) // 2,
                 'actual_primary_olean_imports_re_resolved_and_rehashed': len(actual),
                 'import_source_bindings': len(actual) - len(missing_sources),
                 'artifact_only_imports': missing_sources,
                 'strict_source_and_artifact_match_current_and_audit_copy': True,
                 'strict_helper_snapshot_matches_original_pin': True,
                 'no_original_v2_import_search_root': True},
    'collector_review': 'Every owned compiled declaration selected by exact module ownership. Complete TYPE/BODY constants retained, quotient primitive type references included, inductive constructor references retained. Standard collectAxioms independently agrees with memoized graph results for all five owners.',
    'graph': {'nodes': len(graph), 'unique_union_edges': sum(map(len, edges.values())),
              'raw_dependency_entries': sum(len(row['dependencies']) for row in raw),
              'missing_nodes': [], 'omitted_type_body_edges': [], 'owned_theorems': len(owned),
              'axioms': sorted(axioms), 'monitored_imported_drk_theorems': len(drk),
              'published_route_paths_independently_validated': route_count},
    'owners': owner_results,
    'exact_alias_exception': {'name': alias, 'kind': 'definition', 'type_references': [],
                              'body_references': sorted(alias_body), 'axioms': [],
                              'qualification': 'The arbitrary-proof theorems are fixed-certificate-provider independent, not independent of every declaration in the Literal module. Exactly this type alias and the inspected Certificate.P/RuleCode/inferRule generic aliases remain.'},
    'exact_old_source_context': {'name': spec_context, 'meaning': 'Original numeric-index nonzero helper, with Nat.instNeZeroSucc proof body.',
                                 'source_equivalence_closure_size': len(equiv_closure),
                                 'historical_policy_anchors_rehashed': policy_provenance},
    'preserved_failures': [
        {'attempt': str(B), 'exit_code': old_result['exit_code'], 'cause': 'Collector thread stack overflow.',
         'retry': 'Collector output directory only; documented Lean thread stack -s 262144; identical proof/import bytes.'},
        {'attempt': str(A / 'failed-route-policy-1'), 'exit_code': 1,
         'cause': 'Initial policy overclassified the pure RuleCode Sum type alias as a fixed certificate provider.',
         'retry': 'Permit exactly the inspected alias; actual literal certificate and every acceptance/compositional provider remain forbidden at arbitrary-proof boundaries.'}
    ],
    'binding_scope_limitation': 'This audit-2 review binds primary .olean artifacts and available sources, not all Lean artifact sidecars. Peer is preparing audit-3 with sidecars bound before and after its collector. This report does not replace that required stronger cohort review.',
    'scope': 'Full existing-model semantic proof closure for the actual complete raw joint certificate, conditional on ComplexInterpretation or original source admission as stated. This is not construction of the scalar field or datum from primitive geometry, not removal of Mathlib/standard axioms, and not proof that every mathematical proposition is internally generated.',
    'reviewed_file_sha256': {str(p): sha(p) for p in evidence_paths},
    'writes': 'Only this review helper and its JSON report in joint-semantic-audit/reviews; no proof, artifact, input, audit output, or original checkout changed.'
}
OUT.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': 'passed', 'report': str(OUT), 'sha256': sha(OUT),
                  'counts': counts, 'graph_nodes': len(graph), 'union_edges': sum(map(len, edges.values())),
                  'owner_closures': {n: v['closure_size'] for n, v in owner_results.items()},
                  'routes': route_count, 'unresolved': []}, indent=2))
