"""Freeze the verified130 checkpoint before any native defining-datum-clause integration.

Writes only a new immutable native-datum-clauses-baseline and this mapping directory.
The prospective source cohort and integration counts deliberately remain unset.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
D = R / 'verification/work-native-datum-clauses/mapping'
B = R / 'verification/native-datum-clauses-baseline'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
pins = {'verification/concise-audit.json': 'cf38d99a074d690ee056979f8c187fcb2aae3efebc02779a2d41edab3af998a7', 'verification/source-ledger-audit.json': '8bf49a211f57f45b411bd4586327a3ddac74e1889a5e033878360a0b730c9edb', 'verification/integration-native-geometry-reconciliation.json': '58b4acfa916fb76727ed6908a8bb212848c4a4844c1caa579adbf8f59bd92c92', 'verification/integration-native-geometry-final-freshness.json': 'a9c68e30290626b59f03bf47706dd22196491a2e8327cec9db8744f6a8a13f06', 'verification/work-native-geometry/independent-final-state/final-state-review.json': 'b27ca97174db25bf69b8dd3c55fed9142c418a49f7b27ddb6c15a1125ac31c2b', 'provenance/compact-dual-source-ledger.json': '3266a3c39030a8f020ab279245e5018a6f156b7e6acbed5fe34a01c17e638c3e', 'verification/concise-dependencies-raw.json': '8d7e4db7cfa523edc0d2f8c0dc548a8d205a3c046ba3e9af7f894b6e764ab3cd', 'verification/work-native-geometry/completed-checkpoint.json': '6868246a475f5d403bbd79a73e182cde2c5664f5e776738ac332e2acaa837b1c'}
for p, h in pins.items():
    assert sha(R / p) == h, p
checkpoint = read(R / 'verification/work-native-geometry/completed-checkpoint.json')
assert checkpoint['status'] == 'main130-checkpoint-complete-goal-active'
for p, h in checkpoint['files_sha256'].items():
    assert sha(R / p) == h, p
for p, h in checkpoint['next_datum_inventory'].items():
    assert sha(R / p) == h, p
report = read(R / 'verification/concise-audit.json')
rec = read(R / 'verification/integration-native-geometry-reconciliation.json')
fresh = read(R / 'verification/integration-native-geometry-final-freshness.json')
review = read(R / 'verification/work-native-geometry/independent-final-state/final-state-review.json')
assert report['status'] == rec['status'] == fresh['status'] == 'passed'
assert review['status'] == 'passed-independent-final-state-review' and review['unresolved'] == []
for p, h in review['evidence_sha256'].items():
    assert sha(R / p) == h, p
assert rec['goal_status'] == fresh['goal_status'] == review['goal_status'] == 'active'
sources = {str(p.relative_to(R)): sha(p) for p in [R / 'Concise.lean', *sorted((R / 'Concise').rglob('*.lean'))]}
assert len(sources) == 130 and sources == report['source_sha256'] == checkpoint['source_sha256']
raw = read(R / 'verification/concise-dependencies-raw.json')
assert len({r['name'] for r in raw}) == len(raw) == 11835
own = [r for r in raw if r['module'] == 'Concise' or r['module'].startswith('Concise.')]
assert len(own) == 5192 and sum(r['kind'] == 'theorem' for r in own) == 3629
assert all(r['axioms_audited'] for r in own)
assert report['theorem_count'] == 3335 and report['core_theorem_count'] == 454 and report['core_axiom_union'] == []
assert set(report['axiom_union']) == {'Classical.choice', 'Quot.sound', 'propext'}
assert report['import_report']['zfc_modules'] == []
assert report['audit_script_sha256'] == sha(R / 'scripts/check_concise.py')
for p, h in report['audit_helpers_sha256'].items():
    assert sha(R / p) == h, p
foundation = read(R / 'verification/foundation-core-audit.json')
assert foundation['status'] == 'passed' and foundation['axiom_union'] == []
assert (len(foundation['module_counts']), foundation['declaration_count'], foundation['theorem_count']) == (14, 1041, 387)
assert all(sources[p] == h for p, h in foundation['source_sha256'].items())
def route_rows(value):
    if isinstance(value, dict):
        if 'local_dependency_count' in value and 'required_present' in value:
            yield value
        for child in value.values():
            yield from route_rows(child)
    elif isinstance(value, list):
        for child in value:
            yield from route_rows(child)
assert len(list(route_rows(report))) == review['all_current_route_records_rechecked'] == 819
ledger_report = read(R / 'verification/source-ledger-audit.json')
assert ledger_report['named_environment_count'] + ledger_report['unnumbered_item_count'] == 695
assert (ledger_report['whole_assertions_proved'], ledger_report['checked_component_records'], ledger_report['checked_correction_records']) == (35, 136, 3)
assert ledger_report['ledger_sha256'] == pins['provenance/compact-dual-source-ledger.json']
assert ledger_report['audit_script_sha256'] == sha(R / 'scripts/check_source_ledger.py')

def compare(root, expected):
    changed, missing, symlinks = [], [], []
    for p, h in expected.items():
        f = root / p
        if f.is_symlink():
            symlinks.append(p)
        elif not f.is_file():
            missing.append(p)
        elif sha(f) != h:
            changed.append(p)
    return {'files_checked': len(expected), 'changed': sorted(changed), 'missing': sorted(missing),
            'symlinks': sorted(symlinks), 'unchanged': not (changed or missing or symlinks)}

snapshot = read(R / 'provenance/source-snapshot.json')
metadata = {p: h for p, h in snapshot['files'].items() if Path(p).name == '.DS_Store'}
nonmetadata = {p: h for p, h in snapshot['files'].items() if p not in metadata}
copied = {p: h for p, h in snapshot['files'].items() if p == 'Drk.lean' or p.startswith('Drk/')}
assert (len(snapshot['files']), len(nonmetadata), len(metadata), len(copied)) == (1830, 1823, 7, 461)
assert compare(Path(snapshot['source']), snapshot['files']) == report['original_snapshot']
classification = report['original_snapshot_classification']
assert compare(Path(snapshot['source']), nonmetadata) == classification['non_metadata']
assert compare(Path(snapshot['source']), metadata) == classification['metadata']
assert sorted(metadata) == classification['metadata_paths']
assert classification['non_metadata']['unchanged']
assert compare(R, copied) == report['copied_drk_snapshot'] and report['copied_drk_snapshot']['unchanged']

stages = read(R / 'verification/staged-drafts.json')
assert len(stages) == 116
stage_sources = {s['path']: s['sha256'] for s in stages}
assert len(stage_sources) == 116
for row in stages:
    assert sha(R / row['path']) == row['sha256']
    assert row['integrated_successor']['report_sha256'] == pins['verification/concise-audit.json']
    for link in [row['integrated_successor'], *row.get('additional_integrated_successors', [])]:
        assert link['source_sha256'] == sources[link['path']]
        if 'report_sha256' in link:
            assert link['report_sha256'] == pins['verification/concise-audit.json']
links = {str(p.relative_to(R)): sha(p) for p in sorted((R / 'verification').glob('integration-*.json'))
         if isinstance(read(p), dict) and 'main_integration_audit' in read(p)}
assert len(links) == 42
for rel in links:
    link = read(R / rel)['main_integration_audit']
    assert link['report_sha256'] == pins['verification/concise-audit.json']
    assert all(sources[p] == h for p, h in link['source_sha256'].items())

selected = set(checkpoint['files_sha256']) | set(checkpoint['next_datum_inventory']) | set(sources) | set(stage_sources) | set(links) | set(pins) | set(review['evidence_sha256']) | set(report['audit_helpers_sha256']) | {
    'README.md', 'Makefile', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain',
    'provenance/source-snapshot.json', 'scripts/check_concise.py', 'scripts/check_source_ledger.py',
    'scripts/verification/ExportConciseDependencies.lean',
    'verification/concise-audit.log', 'verification/concise-completeness-type-axioms.json',
    'verification/concise-dependencies.json', 'verification/concise-imports.json',
    'verification/concise-memo-axioms.json', 'verification/concise-signatures.txt',
    'verification/foundation-core-audit.json', 'verification/foundation-core-audit.log',
    'verification/foundation-core-axioms.json', 'verification/staged-drafts.json',
    'verification/integration-incidence-validity-reconciliation.json',
    'verification/integration-incidence-validity-final-freshness.json',
    'verification/native-geometry-baseline/manifest.json',
    'verification/native-geometry-core-checkpoint/manifest.json',
    'verification/native-geometry-codecs-checkpoint/manifest.json',
    'verification/native-geometry-semantics-checkpoint/manifest.json',
    'verification/native-geometry-membership-checkpoint/manifest.json',
    'verification/native-geometry-canonical-checkpoint/manifest.json',
    'verification/native-geometry-preservation-checkpoint/manifest.json',
    'verification/native-geometry-checker-checkpoint/manifest.json',
    'verification/work-native-geometry/independent-final-state/review_final_state.py',
    'verification/work-native-geometry/independent-final-state/reviewer-inputs.json',
    'verification/work-native-geometry/independent-final-state/execution-result.json',
    'verification/work-native-geometry/canonical-source-cohort.json',
    'verification/work-native-geometry/application-inputs.json',
    'verification/work-native-geometry/application-result.json',
    'verification/work-native-geometry/application-review.json',
    'verification/work-native-geometry/apply_candidate.py',
    'verification/work-native-geometry/next-datum-inventory/inventory.json',
    'verification/work-native-geometry/next-datum-inventory/calibration-manifest.json',
    'verification/work-native-geometry/next-datum-inventory/manuscript-boundary.json',
    'verification/work-native-geometry/run_main_audit.py',
    'verification/work-native-geometry/run_foundation_audit.py',

}
selected |= {str(p.relative_to(R)) for p in (R / 'docs').rglob('*.md') if p.is_file()}
selected |= {str(p.relative_to(R)) for p in (R / 'scripts').glob('*foundation*') if p.is_file()}
selected |= {str(p.relative_to(R)) for p in (R / 'verification/work-native-geometry/mapping').glob('*')
             if p.is_file() and p.suffix in {'.py', '.json', '.txt'}}
selected |= {str(p.relative_to(R)) for p in (R / 'verification/work-native-geometry/mapping/workflow').glob('*') if p.is_file() and p.suffix in {'.py', '.json', '.txt', '.log'}}
selected.add(str(Path(__file__).relative_to(R)))
observed = {p: sha(R / p) for p in sorted(selected)}
for p in observed:
    assert (R / p).is_file() and not (R / p).is_symlink(), p
assert not B.exists(), 'Refusing to overwrite an existing immutable baseline'
B.mkdir(parents=True)
files, origins = {}, {}
for rel, h in observed.items():
    source = R / rel
    dest = B / rel
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(source.read_bytes())
    assert sha(dest) == sha(source) == h, rel
    files[rel] = h
    origins[rel] = rel
for target, origin in origins.items():
    assert sha(B / target) == sha(R / origin) == files[target]
assert {str(p.relative_to(R)): sha(p) for p in [R / 'Concise.lean', *sorted((R / 'Concise').rglob('*.lean'))]} == sources
manifest = {
    'status': 'frozen-pre-native-datum-clauses-integration-checkpoint',
    'time_utc': datetime.now(timezone.utc).isoformat(),
    'main_report_sha256': pins['verification/concise-audit.json'],
    'source_sha256': sources, 'source_count': 130,
    'full_local_reference_graph': {'path': 'verification/concise-dependencies-raw.json',
        'sha256': files['verification/concise-dependencies-raw.json'], 'declarations': 11835},
    'public_theorems': 3335, 'owned_declarations': 5192, 'owned_theorems': 3629,
    'core_theorems': 454, 'core_axiom_union': [],
    'route_records': 819, 'foundation_modules': 14, 'foundation_declarations': 1041, 'foundation_theorems': 387,
    'source_records': 695, 'whole_assertions': 35, 'components': 136, 'corrections': 3,
    'stages': 116, 'stage_source_sha256': stage_sources,
    'manifest_current_links': links, 'main_linked_manifests': 42,
    'final_state_pins': pins, 'foundation_report_sha256': files['verification/foundation-core-audit.json'],
    'original_snapshot': report['original_snapshot'],
    'original_snapshot_classification': classification,
    'copied_drk_snapshot': report['copied_drk_snapshot'],
    'snapshot_scope': 'All 1830 recorded originals independently rehashed; raw metadata drift retained. Strict 1823 nonmetadata and 461 copied Drk unchanged. This work did not edit the original development or any expected snapshot hash.',
    'source_origins': origins, 'files': files, 'file_count': len(files),
    'copied_bytes': sum((B / p).stat().st_size for p in files),
    'prospective_integration': {'ready': False, 'module_cohort': None, 'stage_count': None,
        'owned_count': None, 'scope': 'Freeze authoritative verified130 state only. Additional native defining-clause proofs, generic unique-pair checking and actual solution-packet membership are prospective; no final source cohort, proof claims or integration counts are adopted.'},
    'creation_helper': {'path': str(Path(__file__).relative_to(R)), 'sha256': sha(Path(__file__))},
    'predecessor_helper': {'path': 'verification/work-native-geometry/mapping/create_baseline.py',
        'sha256': sha(R / 'verification/work-native-geometry/mapping/create_baseline.py')},
    'goal_status': 'active', 'original_files_written': False, 'existing_main_files_written': False,
}
mp = B / 'manifest.json'
mp.write_text(json.dumps(manifest, indent=2) + '\n')
for p in B.rglob('*'):
    if p.is_file():
        p.chmod(0o444)
for p in sorted((p for p in B.rglob('*') if p.is_dir()), key=lambda p: len(p.parts), reverse=True):
    p.chmod(0o555)
B.chmod(0o555)
result = {'status': 'passed-new-immutable-baseline', 'manifest_path': str(mp.relative_to(R)),
    'manifest_sha256': sha(mp), 'files': len(files), 'sources': 130,
    'full_raw_declarations': 11835, 'stage_source_files': 116, 'current_top_manifests': 42,
    'copied_bytes': manifest['copied_bytes'], 'future_cohort_and_counts_unset': True,
    'all_originals_of_copies_stable': True, 'baseline_files_read_only': True,
    'existing_main_files_written': False, 'original_files_written': False}
(D / 'baseline-creation-result.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))
