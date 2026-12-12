"""Freeze the verified119 checkpoint before any native geometry integration.

Writes only a new immutable native-geometry-baseline and this mapping directory.
The prospective source cohort and integration counts deliberately remain unset.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
D = R / 'verification/work-native-geometry/mapping'
B = R / 'verification/native-geometry-baseline'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
pins = {
    'verification/concise-audit.json': 'baea0a04788142687ad778915184352087fd9f0e26af6b4888e3f45ed2db40e8',
    'verification/source-ledger-audit.json': '6a6539cbcff8ea32e5bf9fa9691f983b897a9c693d833400407891590c0c1dfe',
    'verification/integration-kernel-pairing-reconciliation.json': '31ccc42d64b1d35894157475668854a41a2f24c6f8e9dae4f3910dcbb505d189',
    'verification/integration-kernel-pairing-final-freshness.json': '817b82c1de4249ca9078fec370fc1b0bcdbc4890a233180f6ade3e483fe8ba3f',
    'verification/work-kernel-pairing/independent-final-state/final-state-review.json': 'f3df4f67e70f6076197f1b6480a17b3cfe1d7abfedace23baa52a940e84fe69a',
    'provenance/compact-dual-source-ledger.json': '976d5be0d79d2be50b80ba46cf87e3b3fb3ee44dd64f56fcbec3bf4e229bbe21',
    'verification/concise-dependencies-raw.json': '0dff07ccbce901cbcb3d913461a2ed13e2bd8341c648ad00881738e35486f37c',
}
for p, h in pins.items():
    assert sha(R / p) == h, p
report = read(R / 'verification/concise-audit.json')
rec = read(R / 'verification/integration-kernel-pairing-reconciliation.json')
fresh = read(R / 'verification/integration-kernel-pairing-final-freshness.json')
review = read(R / 'verification/work-kernel-pairing/independent-final-state/final-state-review.json')
assert report['status'] == rec['status'] == fresh['status'] == 'passed'
assert review['status'] == 'passed-independent-final-state-review' and review['unresolved'] == []
for p, h in review['evidence_sha256'].items():
    assert sha(R / p) == h, p
assert rec['goal_status'] == fresh['goal_status'] == review['goal_status'] == 'active'
sources = {str(p.relative_to(R)): sha(p) for p in [R / 'Concise.lean', *sorted((R / 'Concise').rglob('*.lean'))]}
assert len(sources) == 119 and sources == report['source_sha256']
raw = read(R / 'verification/concise-dependencies-raw.json')
assert len({r['name'] for r in raw}) == len(raw) == 10982
own = [r for r in raw if r['module'] == 'Concise' or r['module'].startswith('Concise.')]
assert len(own) == 4339 and sum(r['kind'] == 'theorem' for r in own) == 3132
assert all(r['axioms_audited'] for r in own)
assert report['theorem_count'] == 2925 and report['core_theorem_count'] == 259 and report['core_axiom_union'] == []
assert set(report['axiom_union']) == {'Classical.choice', 'Quot.sound', 'propext'}
assert report['import_report']['zfc_modules'] == []
assert report['audit_script_sha256'] == sha(R / 'scripts/check_concise.py')
for p, h in report['audit_helpers_sha256'].items():
    assert sha(R / p) == h, p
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
assert len(stages) == 105
stage_sources = {s['path']: s['sha256'] for s in stages}
assert len(stage_sources) == 105
for row in stages:
    assert sha(R / row['path']) == row['sha256']
    assert row['integrated_successor']['report_sha256'] == pins['verification/concise-audit.json']
    for link in [row['integrated_successor'], *row.get('additional_integrated_successors', [])]:
        assert link['source_sha256'] == sources[link['path']]
        if 'report_sha256' in link:
            assert link['report_sha256'] == pins['verification/concise-audit.json']
links = {str(p.relative_to(R)): sha(p) for p in sorted((R / 'verification').glob('integration-*.json'))
         if isinstance(read(p), dict) and 'main_integration_audit' in read(p)}
assert len(links) == 41
for rel in links:
    link = read(R / rel)['main_integration_audit']
    assert link['report_sha256'] == pins['verification/concise-audit.json']
    assert all(sources[p] == h for p, h in link['source_sha256'].items())

selected = set(sources) | set(stage_sources) | set(links) | set(pins) | set(review['evidence_sha256']) | set(report['audit_helpers_sha256']) | {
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
    'verification/kernel-pairing-baseline/manifest.json',
    'verification/kernel-pairing-canonical-checkpoint/manifest.json',
    'verification/kernel-phase-canonical-preservation-checkpoint/manifest.json',
    'verification/kernel-pairing-checker-checkpoint/manifest.json',
    'verification/work-kernel-pairing/independent-final-state/review_final_state.py',
    'verification/work-kernel-pairing/canonical-source-cohort.json',
    'verification/work-kernel-pairing/global-reference-comparison.json',
    'verification/work-kernel-pairing/application-inputs.json',
    'verification/work-kernel-pairing/application-result.json',
    'verification/work-kernel-pairing/application-review.json',
    'verification/work-kernel-pairing/apply_candidate.py',
}
selected |= {str(p.relative_to(R)) for p in (R / 'docs').rglob('*.md') if p.is_file()}
selected |= {str(p.relative_to(R)) for p in (R / 'scripts').glob('*foundation*') if p.is_file()}
selected |= {str(p.relative_to(R)) for p in (R / 'verification/work-kernel-pairing/mapping').glob('*')
             if p.is_file() and p.suffix in {'.py', '.json', '.txt'}}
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
    'status': 'frozen-pre-native-geometry-integration-checkpoint',
    'time_utc': datetime.now(timezone.utc).isoformat(),
    'main_report_sha256': pins['verification/concise-audit.json'],
    'source_sha256': sources, 'source_count': 119,
    'full_local_reference_graph': {'path': 'verification/concise-dependencies-raw.json',
        'sha256': files['verification/concise-dependencies-raw.json'], 'declarations': 10982},
    'public_theorems': 2925, 'owned_declarations': 4339, 'owned_theorems': 3132,
    'core_theorems': 259, 'core_axiom_union': [],
    'source_records': 695, 'whole_assertions': 35, 'components': 136, 'corrections': 3,
    'stages': 105, 'stage_source_sha256': stage_sources,
    'manifest_current_links': links, 'main_linked_manifests': 41,
    'final_state_pins': pins, 'foundation_report_sha256': files['verification/foundation-core-audit.json'],
    'original_snapshot': report['original_snapshot'],
    'original_snapshot_classification': classification,
    'copied_drk_snapshot': report['copied_drk_snapshot'],
    'snapshot_scope': 'All1830 recorded originals independently rehashed; raw metadata drift retained. Strict1823 nonmetadata and461 copiedDrk unchanged. No original or expected hash was edited.',
    'source_origins': origins, 'files': files, 'file_count': len(files),
    'copied_bytes': sum((B / p).stat().st_size for p in files),
    'prospective_integration': {'ready': False, 'module_cohort': None, 'stage_count': None,
        'owned_count': None, 'scope': 'Freeze verified119 state only. Native geometric syntax, quantified semantics, codecs, checker and actual solution-packet membership are prospective; no final source cohort, proof claims or integration counts are adopted.'},
    'creation_helper': {'path': str(Path(__file__).relative_to(R)), 'sha256': sha(Path(__file__))},
    'predecessor_helper': {'path': 'verification/work-kernel-pairing/mapping/create_baseline.py',
        'sha256': sha(R / 'verification/work-kernel-pairing/mapping/create_baseline.py')},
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
    'manifest_sha256': sha(mp), 'files': len(files), 'sources': 119,
    'full_raw_declarations': 10982, 'stage_source_files': 105, 'current_top_manifests': 41,
    'copied_bytes': manifest['copied_bytes'], 'future_cohort_and_counts_unset': True,
    'all_originals_of_copies_stable': True, 'baseline_files_read_only': True,
    'existing_main_files_written': False, 'original_files_written': False}
(D / 'baseline-creation-result.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))
