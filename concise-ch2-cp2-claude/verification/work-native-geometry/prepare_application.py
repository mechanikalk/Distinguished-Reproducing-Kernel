"""Pin the completed private130 proof/checker packages for bounded application."""
from pathlib import Path
import hashlib
import json

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
Q = Path(__file__).resolve().parent
B = R / 'verification/native-geometry-baseline'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
rel = lambda p: str(p.relative_to(R))
pin = lambda p: {'path': rel(p), 'sha256': sha(p)}

assert not (Q / 'application-inputs.json').exists()
cohort_path = Q / 'canonical-source-cohort.json'
cohort = read(cohort_path)
baseline = read(B / 'manifest.json')
review_path = Q / 'mapping/checker-review/final-independent-review.json'
review = read(review_path)
assert review['status'] == 'passed' and review['unresolved'] == []
checker = Q / 'checker/check_concise.py'
foundation = Q / 'checker/check_foundation_core.py'
assert sha(checker) == review['reviewed_checker_sha256']
assert sha(foundation) == review['reviewed_foundation_checker_sha256']
top = Q / 'mapping/integration-native-geometry-ready.json'
top_data = read(top)
assert top_data['ready'] is True and top_data['pending'] == []
packages = [R / 'verification' / (n + '/manifest.json') for n in [
    'native-geometry-core-checkpoint', 'native-geometry-codecs-checkpoint',
    'native-geometry-semantics-checkpoint', 'native-geometry-membership-checkpoint',
    'native-geometry-canonical-checkpoint', 'native-geometry-preservation-checkpoint',
    'native-geometry-checker-checkpoint']]
evidence = {}
for p in packages:
    evidence[rel(p)] = sha(p)
    for name, digest in read(p)['files'].items():
        f = p.parent / name
        assert f.resolve().is_relative_to(p.parent.resolve()) and not f.is_symlink()
        assert sha(f) == digest, f
        evidence[rel(f)] = digest
for p in [Path(__file__), Q / 'apply_candidate.py', Q / 'run_main_audit.py',
          Q / 'run_foundation_audit.py', cohort_path, Q / 'canonical-build/result.json',
          Q / 'root-source-review.json', review_path,
          Q / 'mapping/checker-review/seal-preflight-independent-supplement.json',
          checker, foundation, top]:
    evidence[rel(p)] = sha(p)
canonical = R / 'verification/native-geometry-canonical-checkpoint/summary.json'
preservation = R / 'verification/native-geometry-preservation-checkpoint/preservation.json'
checks = [
    {'path': rel(Q / 'canonical-build/result.json'), 'equals': {
        'status': 'passed-private-canonical130-strict-build',
        'all130sources_and_main119sources_unchanged': True}},
    {'path': rel(canonical), 'equals': {
        'status': 'passed', 'canonical_modules': 130,
        'canonical_owned_declarations': 5192, 'canonical_owned_theorems': 3629,
        'canonical_namespace_theorems': 3335, 'canonical_local_rows': 11835,
        'fresh_builtin_memo_queries': 853, 'old_owned_raw_preserved': 4339,
        'full_imported_enforced_routes': 51, 'full_imported_contextual_diagnostics': 2}},
    {'path': rel(preservation), 'equals': {
        'status': 'passed-with-explicit-new-generated-proof-reelaborations',
        'old_owned_raw_exact': 4339, 'old_local_graph_rows_exact': 10982,
        'new_unique_owners': 853, 'prototype_variant_rows': 868,
        'new_unique_exact_bodies_mod_private_prefix': 851,
        'new_generated_body_exception_names': [
            'Concise.NativeGeometrySemantics.evalFormula.eq_def',
            'Concise.NativeGeometrySemantics.evalTerm.eq_def'],
        'all_prototype_types_universes_kinds_metadata_preserved': True,
        'all_prototype_axiom_sets_preserved': True}},
    {'path': rel(review_path), 'equals': {
        'status': 'passed', 'unresolved': [], 'old_route_records_replayed': 715,
        'canonical_native_route_count': 51, 'canonical_native_diagnostic_count': 2,
        'ready_for_main_application': True}}]
for check in checks:
    value = read(R / check['path'])
    for key, expected in check['equals'].items():
        assert value[key] == expected, (check['path'], key)
scope = ('One complete guarded quadrance-plus-spread geometric formula schema, '
         'with both signs and six scalar quantifiers, is checked and stored as a '
         'reproducing solution member. Scalar/Mathlib/Lean foundations and remaining '
         'geometry stay open. All old4339 declarations are preserved exactly; '
         'two new generated eq_def proofs have explicit reviewed re-elaborations.')
inputs = {
    'ready': True, 'pending': [], 'baseline_manifest_sha256': sha(B / 'manifest.json'),
    'baseline_main_report_sha256': baseline['main_report_sha256'],
    'checker_before_sha256': sha(B / 'scripts/check_concise.py'),
    'foundation_checker_before_sha256': sha(B / 'scripts/check_foundation_core.py'),
    'umbrella_before_sha256': baseline['source_sha256']['Concise.lean'],
    'source_cohort': pin(cohort_path), 'sources': cohort['new_source_records'],
    'umbrella_candidate': pin(Q / 'canonical-candidate/Concise.lean'),
    'checker_candidate': pin(checker), 'foundation_checker_candidate': pin(foundation),
    'checker_review': rel(review_path), 'scope': scope,
    'top_manifest': {'source': rel(top), 'target': 'verification/integration-native-geometry.json',
                     'sha256': sha(top)},
    'candidate_audit': rel(canonical), 'package_manifests': [pin(p) for p in packages],
    'required_evidence_checks': checks, 'evidence': evidence,
    'goal_status': 'active', 'fresh_main_and_foundation_audits_required': True}
(Q / 'application-inputs.json').write_text(json.dumps(inputs, indent=2) + '\n')
print(json.dumps({'status': 'ready-for-application-dry-run',
                  'inputs_sha256': sha(Q / 'application-inputs.json'),
                  'evidence_files': len(evidence), 'sources': len(inputs['sources'])}))
