"""Pin the reviewed canonical140 candidate for bounded application to the separate copy."""
from pathlib import Path
import hashlib, json

N = Path(__file__).resolve().parent
R = N.parents[1]
B = R / 'verification/native-datum-clauses-baseline'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
rel = lambda p: str(p.relative_to(R))
pin = lambda p: {'path': rel(p), 'sha256': sha(p)}

assert not (N / 'application-inputs.json').exists()
cohort_path = N / 'canonical-source-cohort.json'
cohort = read(cohort_path)
baseline = read(B / 'manifest.json')
review_path = N / 'mapping/checker-review/final-independent-review.json'
review = read(review_path)
assert review['status'] == 'passed' and review['unresolved'] == []
assert review['ready_for_main_application'] is True
checker = N / 'checker/check_concise.py'
foundation = N / 'checker/check_foundation_core.py'
assert sha(checker) == review['reviewed_checker_sha256']
assert sha(foundation) == review['reviewed_foundation_checker_sha256']
top = N / 'mapping/integration-native-datum-clauses-ready.json'
assert read(top)['ready'] is True and read(top)['pending'] == []
package_names = ['native-ideal-checkpoint', 'native-unique-pair-checkpoint',
                 'native-unique-pair-codecs-checkpoint', 'native-companion-checkpoint',
                 'native-datum-clauses-canonical-checkpoint',
                 'native-datum-clauses-preservation-checkpoint',
                 'native-datum-clauses-checker-checkpoint']
packages = [R / 'verification' / name / 'manifest.json' for name in package_names]
evidence = {}
for p in packages:
    evidence[rel(p)] = sha(p)
    for name, digest in read(p)['files'].items():
        f = p.parent / name
        assert f.resolve().is_relative_to(p.parent.resolve()) and not f.is_symlink()
        assert sha(f) == digest, f
        evidence[rel(f)] = digest
for p in [Path(__file__), N / 'apply_candidate.py', N / 'run_main_audit.py',
          N / 'run_foundation_audit.py', cohort_path, N / 'canonical-build/result.json',
          N / 'root-source-review.json', review_path, checker, foundation, top]:
    evidence[rel(p)] = sha(p)
canonical_path = R / 'verification/native-datum-clauses-canonical-checkpoint/summary.json'
preservation_path = R / 'verification/native-datum-clauses-preservation-checkpoint/preservation.json'
canonical = read(canonical_path)
preservation = read(preservation_path)
assert canonical['status'] == 'passed'
assert canonical['canonical_modules'] == 140
assert canonical['old_owned_raw_preserved'] == 5192
assert preservation['old_owned_raw_exact'] == 5192
assert preservation['old_local_graph_rows_exact'] == 11835
assert preservation['all_prototype_types_universes_kinds_metadata_preserved'] is True
assert preservation['all_prototype_axiom_sets_preserved'] is True
assert review['old_route_records_replayed'] == 819
checks = [
    {'path': rel(N / 'canonical-build/result.json'), 'equals': {
        'status': 'passed-private-canonical140-strict-build',
        'all140sources_and_main130sources_unchanged': True}},
    {'path': rel(canonical_path), 'equals': {k: canonical[k] for k in [
        'status', 'canonical_modules', 'canonical_owned_declarations', 'canonical_owned_theorems',
        'canonical_namespace_theorems', 'canonical_local_rows', 'fresh_builtin_memo_queries',
        'old_owned_raw_preserved', 'full_imported_enforced_routes',
        'full_imported_contextual_diagnostics']}},
    {'path': rel(preservation_path), 'equals': {k: preservation[k] for k in [
        'status', 'old_owned_raw_exact', 'old_local_graph_rows_exact',
        'all_prototype_types_universes_kinds_metadata_preserved',
        'all_prototype_axiom_sets_preserved']}},
    {'path': rel(review_path), 'equals': {'status': 'passed', 'unresolved': [],
        'old_route_records_replayed': 819, 'ready_for_main_application': True}}]
for check in checks:
    d = read(R / check['path'])
    assert all(d[k] == v for k, v in check['equals'].items())
scope = ('The full conditional companion existence-and-uniqueness proposition is '
         'encoded, generically checked and carried as a reproducing solution member. '
         'Generic soundness and member-to-companion directions avoid old companion '
         'mathematical laws. Original admission and history retain construction '
         'dependencies; unit direction, complex/scalar/Lean foundations, whole '
         'Specification and primitive realization coverage remain open.')
inputs = {'ready': True, 'pending': [], 'baseline_manifest_sha256': sha(B / 'manifest.json'),
          'baseline_main_report_sha256': baseline['main_report_sha256'],
          'checker_before_sha256': sha(B / 'scripts/check_concise.py'),
          'foundation_checker_before_sha256': sha(B / 'scripts/check_foundation_core.py'),
          'umbrella_before_sha256': baseline['source_sha256']['Concise.lean'],
          'source_cohort': pin(cohort_path), 'sources': cohort['new_source_records'],
          'umbrella_candidate': pin(N / 'canonical-candidate/Concise.lean'),
          'checker_candidate': pin(checker), 'foundation_checker_candidate': pin(foundation),
          'checker_review': rel(review_path), 'scope': scope,
          'top_manifest': {'source': rel(top),
                           'target': 'verification/integration-native-datum-clauses.json',
                           'sha256': sha(top)},
          'candidate_audit': rel(canonical_path), 'package_manifests': [pin(p) for p in packages],
          'required_evidence_checks': checks, 'evidence': evidence,
          'goal_status': 'active', 'fresh_main_and_foundation_audits_required': True}
(N / 'application-inputs.json').write_text(json.dumps(inputs, indent=2) + '\n')
print(json.dumps({'status': 'ready-for-application-dry-run', 'sources': len(inputs['sources']),
                  'evidence_files': len(evidence),
                  'inputs_sha256': sha(N / 'application-inputs.json')}))
