"""Read-only original/copy/source-preservation comparison against saved snapshots."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json
A = Path(__file__).resolve().parents[1]
I = A.parent
R = I.parents[1]
read = lambda p: json.loads(Path(p).read_text())
def sha(p):
    h = hashlib.sha256()
    with Path(p).open('rb') as f:
        for block in iter(lambda:f.read(1024*1024), b''):
            h.update(block)
    return h.hexdigest()
snapshot_path = R / 'provenance/source-snapshot.json'
snapshot = read(snapshot_path)
original = Path(snapshot['source'])
assert original == Path('/Users/socrates/projects/physics/fpl/v2')
changes, copied_changes = [], []
copy_count = 0
for rel, expected in snapshot['files'].items():
    p = original / rel
    actual = sha(p) if p.is_file() else None
    if actual != expected:
        changes.append({'relative_path':rel,'expected_sha256':expected,'actual_sha256':actual})
    if rel.startswith('Drk/') or rel == 'Drk.lean':
        copy_count += 1
        p = R / rel
        actual = sha(p) if p.is_file() else None
        if actual != expected:
            copied_changes.append({'relative_path':rel,'expected_sha256':expected,'actual_sha256':actual})
assert [r['relative_path'] for r in changes] == ['papers/no-free-parameters/.DS_Store']
assert not copied_changes
main_audit_path = R / 'verification/concise-audit.json'
assert sha(main_audit_path) == '992b2d32cc22bff0758d066bbf99e38de020b9809eb7efe420b697ade45c2f07'
main = read(main_audit_path)['source_sha256']
assert len(main) == 166
for rel, expected in main.items():
    assert sha(R / rel) == expected, rel
app_path = I / 'main-application-plan/plan.json'
app = read(app_path)
preserved = app['main166_preservation']['unchanged_source_and_checker_files']
for p, expected in preserved.items():
    assert sha(p) == expected, p
sources = {r['target']:r['source_sha256'] for r in app['install_sources']}
assert len(sources) == 121
for p, expected in sources.items():
    assert Path(p).resolve() == Path(p)
    assert sha(p) == expected, p
assert {str(p) for p in (R/'Joint').glob('*.lean')} == set(sources)
assert sha(R/'lakefile.lean') == app['lake_config']['after_sha256']
prior_checkpoint = R / 'verification/work-native-joint-specification/completed-halving-construction-checkpoint.json'
old = read(prior_checkpoint)['preservation']
assert old['known_metadata_changes'] == [r['relative_path'] for r in changes]
report = {
    'status':'independent-source-preservation-review-passed','unresolved':[],
    'time_utc':datetime.now(timezone.utc).isoformat(),
    'reviewed_files':{str(p):sha(p) for p in (snapshot_path,main_audit_path,app_path,prior_checkpoint,Path(__file__))},
    'original_root':str(original),'original_snapshot_files_compared':len(snapshot['files']),
    'original_nonmetadata_snapshot_files_unchanged':True,
    'known_preexisting_metadata_differences':changes,
    'copied_Drk_snapshot_files_compared':copy_count,'copied_Drk_snapshot_files_unchanged':True,
    'main166_Lean_sources_rehashed':len(main),'main166_source_and_checker_pins_rehashed':len(preserved),
    'installed_Joint_Lean_sources_rehashed':len(sources),'Joint_directory_exactly_installed_121_sources':True,
    'Lake_config_matches_reviewed_additive_installation':True,
    'scope':'Compares every file in the original saved 1830-file snapshot, copied Drk snapshot files, the frozen Concise166 source/checker contract, and all installed Joint121 source bytes. It does not inventory files outside the original saved snapshot, nor claim old copied-project build artifacts remained unchanged.',
    'original_or_source_writes_performed':False,
}
out = A/'reviews/foundation-status-source-preservation-review.json'
assert not out.exists()
out.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({'path':str(out),'sha256':sha(out),'original_snapshot_files':len(snapshot['files']),'copied_Drk_files':copy_count,'main_sources':len(main),'installed_sources':len(sources),'metadata_differences':[r['relative_path'] for r in changes]}))
