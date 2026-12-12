"""Apply five reviewed modules and one exact statement-preserving proof replacement."""
from pathlib import Path
import argparse
import hashlib
import json

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
Q = Path(__file__).resolve().parent
B = R / 'verification/calibration-bisector-baseline'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    pins = read(Q / 'application-inputs.json')
    assert pins['ready'] is True
    baseline = read(B / 'manifest.json')
    old = read(B / 'verification/concise-audit.json')
    current = {str(p.relative_to(R)): sha(p) for p in [R / 'Concise.lean', *sorted((R / 'Concise').rglob('*.lean'))]}
    assert len(current) == 106 and current == old['source_sha256']
    for path, digest in pins['files'].items():
        p = Path(path)
        assert p.is_file() and not p.is_symlink() and sha(p) == digest, path
    for p in ['verification/concise-audit.json', 'scripts/check_concise.py',
              'scripts/verification/ExportConciseDependencies.lean', 'verification/staged-drafts.json']:
        assert sha(R / p) == baseline['files'][p], p
    review = read(Path(pins['checker_review']))
    assert review['status'] == 'passed'
    assert review['reviewed_checker_sha256'] == sha(Q / 'check_concise.py')
    assert review['reviewed_exporter_sha256'] == sha(Q / 'ExportConciseDependencies.lean')
    sources, drafts = pins['sources'], pins['drafts']
    assert len(sources) == 5 and len(drafts) == 6
    assert {x['target'] for x in sources} == {
        'Concise/ProjectiveFrameCalibration.lean', 'Concise/BisectorReadouts.lean',
        'Concise/PairingPreservingMaps.lean', 'Concise/ConstructiveScopeCompleteness.lean',
        'Concise/ConstructiveScopeLegacy.lean'}
    assert {x['target'] for x in drafts} == {
        'staging/ProjectiveFrameCalibrationDraft.lean',
        'staging/BisectorReadoutsDraft.lean',
        'staging/PairingPreservingMapsDraft.lean',
        'staging/ConstructiveScopeCompletenessDraft.lean',
        'staging/ConstructiveScopeLegacyDraft.lean',
        'staging/CompletenessScopeRouteDraft.lean'}
    changes = {}
    for x in sources:
        assert x['target'] not in current and not (R / x['target']).exists()
        assert sha(Path(x['source'])) == x['sha256']
        changes[R / x['target']] = Path(x['source']).read_bytes()
    repl = pins['replacement']
    assert repl['target'] == 'Concise/ConstructiveCompleteness.lean'
    assert current[repl['target']] == repl['before_sha256']
    assert sha(Path(repl['source'])) == repl['sha256']
    changes[R / repl['target']] = Path(repl['source']).read_bytes()
    stages = read(R / 'verification/staged-drafts.json')
    assert len(stages) == 84 and all('integrated_successor' in e for e in stages)
    assert {x['intended_successor'] for x in drafts} == {x['target'] for x in sources} | {repl['target']}
    for x in drafts:
        assert not (R / x['target']).exists()
        assert sha(Path(x['source'])) == x['sha256']
        assert (R / x['verification_manifest']).is_file()
        assert sha(R / x['verification_manifest']) == x['verification_manifest_sha256']
        changes[R / x['target']] = Path(x['source']).read_bytes()
        stages.append({'path': x['target'], 'sha256': x['sha256'], 'source_copy': x['source'],
                       'status': 'checked-staging-only-main-integration-pending', 'scope': x['scope'],
                       'verification_manifest': x['verification_manifest'], 'intended_successor': x['intended_successor']})
    entry = (R / 'Concise.lean').read_text()
    marker = '\n/-! Concise checked interface'
    assert entry.count(marker) == 1
    imports = ''.join('\nimport ' + x['target'][:-5].replace('/', '.') for x in sources)
    changes[R / 'Concise.lean'] = entry.replace(marker, imports + '\n' + marker).encode()
    changes[R / 'scripts/check_concise.py'] = (Q / 'check_concise.py').read_bytes()
    changes[R / 'scripts/verification/ExportConciseDependencies.lean'] = (Q / 'ExportConciseDependencies.lean').read_bytes()
    changes[R / 'verification/staged-drafts.json'] = (json.dumps(stages, indent=2) + '\n').encode()
    assert len(pins['top_manifests']) == 3
    assert {x['target'] for x in pins['top_manifests']} == {
        'verification/integration-projective-frame-calibration.json',
        'verification/integration-bisector-readouts.json',
        'verification/integration-constructive-scope-completeness.json'}
    for x in pins['top_manifests']:
        assert not (R / x['target']).exists()
        assert sha(Path(x['source'])) == x['sha256']
        data = read(Path(x['source']))
        assert not x.get('additions') or (x['target'] == 'verification/integration-constructive-scope-completeness.json'
                                        and set(x['additions']) == {'proof_replacement'})
        for key, value in x.get('additions', {}).items():
            assert key not in data
            data[key] = value
        changes[R / x['target']] = (json.dumps(data, indent=2) + '\n').encode()
    for p in changes:
        assert p.resolve().is_relative_to(R.resolve()) and not p.is_symlink()
    plan = {'status': 'prepared', 'goal_status': 'active', 'before_sources': current,
            'changes': {str(p.relative_to(R)): hashlib.sha256(data).hexdigest() for p, data in changes.items()},
            'new_modules': 5, 'existing_proof_replacements': 1, 'stages': 90,
            'previous_stages': 84, 'new_top_manifests': 3,
            'application_inputs_sha256': sha(Q / 'application-inputs.json')}
    (Q / 'application-prepared.json').write_text(json.dumps(plan, indent=2) + '\n')
    if not args.apply:
        print(json.dumps({'status': 'prepared-dry-run', 'files': len(changes), 'stages': len(stages)}))
        return
    application_review = read(Q / 'application-review.json')
    assert application_review['status'] == 'passed'
    assert application_review['application_inputs_sha256'] == sha(Q / 'application-inputs.json')
    assert application_review['application_script_sha256'] == sha(Path(__file__))
    for p, data in changes.items():
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data)
    updated = {str(p.relative_to(R)): sha(p) for p in [R / 'Concise.lean', *sorted((R / 'Concise').rglob('*.lean'))]}
    assert len(updated) == 111 and len(stages) == 90
    assert {n for n, h in current.items() if updated[n] != h} == {'Concise.lean', repl['target']}
    result = {'status': 'applied-awaiting-fresh-main-audit', 'source_sha256': updated,
              'checker_sha256': sha(R / 'scripts/check_concise.py'),
              'exporter_sha256': sha(R / 'scripts/verification/ExportConciseDependencies.lean'),
              'stages': 90, 'previous_stages': 84, 'pending_stages': 6,
              'old_main_report_sha256': sha(R / 'verification/concise-audit.json'),
              'unchanged_old_modules': 104, 'new_modules': 5, 'existing_proof_replacements': 1,
              'replacement': repl, 'new_top_manifests': 3, 'goal_status': 'active'}
    (Q / 'application-result.json').write_text(json.dumps(result, indent=2) + '\n')
    print('Applied five modules and one statement-preserving proof replacement; fresh audit required.')


if __name__ == '__main__':
    main()
