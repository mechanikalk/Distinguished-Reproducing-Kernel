"""Apply the reviewed155-source candidate only to the separate concise copy.

Default is a dry run. Every existing mathematical source except the import
umbrella is preserved. Evidence, original sources, ledger and exporter stay intact.
"""
import argparse
import hashlib
import json
from pathlib import Path

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
Q = Path(__file__).resolve().parent
B = R / 'verification/native-kernel-return-baseline'
NAMES = ['NativeEqualityCore', 'NativeEqualitySemantics', 'NativeEqualityProblemCore', 'NativeEqualityProblemSemantics', 'NativeKernelReturnCore', 'NativeKernelReturnMeaning', 'NativeKernelReturnProblemCore', 'NativeKernelReturnProblemMeaning', 'NativeFrameKernelCore', 'NativeFrameKernelMeaning', 'NativeEqualityCodecs', 'NativeEqualityProblemInterpretation', 'NativeEqualityProblemMembership', 'NativeKernelReturnMembership', 'NativeFrameKernelMembership']


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def read(p):
    return json.loads(p.read_text())


def dump(d):
    return (json.dumps(d, indent=2) + '\n').encode()


def safe(path):
    p = R / path
    assert p.resolve().is_relative_to(R.resolve()) and not p.is_symlink(), path
    return p


def source_hashes():
    return {str(p.relative_to(R)): sha(p) for p in
            [R / 'Concise.lean', *sorted((R / 'Concise').rglob('*.lean'))]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    pins = read(Q / 'application-inputs.json')
    assert pins['ready'] is True and pins['pending'] == []
    assert sha(B / 'manifest.json') == pins['baseline_manifest_sha256']
    baseline = read(B / 'manifest.json')
    current = source_hashes()
    assert len(current) == 140 and current == baseline['source_sha256']
    assert set(baseline['files']) == set(baseline['source_origins'])
    for path, digest in baseline['files'].items():
        assert sha(B / path) == digest, path
        assert sha(safe(baseline['source_origins'][path])) == digest, path
    for path, digest in pins['evidence'].items():
        assert sha(safe(path)) == digest, path
    assert sha(R / 'verification/concise-audit.json') == pins['baseline_main_report_sha256']
    assert sha(R / 'scripts/check_concise.py') == pins['checker_before_sha256']
    assert sha(R / 'scripts/check_foundation_core.py') == pins['foundation_checker_before_sha256']
    assert sha(R / 'Concise.lean') == pins['umbrella_before_sha256']
    cohort = read(safe(pins['source_cohort']['path']))
    assert sha(safe(pins['source_cohort']['path'])) == pins['source_cohort']['sha256']
    assert cohort['source_count'] == 155 and len(cohort['sources']) == 155
    for check in pins['required_evidence_checks']:
        obj = read(safe(check['path']))
        for key, expected in check['equals'].items():
            assert obj[key] == expected, (check['path'], key)
    checker = pins['checker_candidate']
    foundation = pins['foundation_checker_candidate']
    review = read(safe(pins['checker_review']))
    assert review['status'] == 'passed' and review['unresolved'] == []
    assert review['reviewed_checker_sha256'] == checker['sha256']
    assert review['reviewed_foundation_checker_sha256'] == foundation['sha256']
    assert sha(safe(checker['path'])) == checker['sha256']
    assert sha(safe(foundation['path'])) == foundation['sha256']
    sources = pins['sources']
    expected = {f'Concise/{s}.lean' for s in NAMES}
    assert len(sources) == 15 and {x['target'] for x in sources} == expected
    assert len({x['stage'] for x in sources}) == 15
    stages = read(R / 'verification/staged-drafts.json')
    assert len(stages) == 126 and all('integrated_successor' in e for e in stages)
    changes = {}
    for x in sources:
        target, source, stage = safe(x['target']), safe(x['source']), safe(x['stage'])
        assert x['stage'] == 'staging/' + target.stem + 'Draft.lean'
        assert x['before_sha256'] is None and not target.exists() and not stage.exists()
        assert sha(source) == x['sha256'] == cohort['sources'][x['target']]
        changes[target] = source.read_bytes()
        changes[stage] = source.read_bytes()
        stages.append({'path': x['stage'], 'sha256': x['sha256'],
                       'source_copy': str(source),
                       'status': 'checked-staging-only-main-integration-pending',
                       'scope': pins['scope'],
                       'verification_manifest': pins['candidate_audit'],
                       'intended_successor': x['target']})
    umbrella = pins['umbrella_candidate']
    assert sha(safe(umbrella['path'])) == umbrella['sha256'] == cohort['sources']['Concise.lean']
    old_lines = (R / 'Concise.lean').read_text().splitlines()
    new_lines = safe(umbrella['path']).read_text().splitlines()
    inserted = [f'import Concise.{s}' for s in NAMES]
    assert all(new_lines.count(s) == 1 and s not in old_lines for s in inserted)
    insertion = old_lines.index('/-! Concise checked interface to the snapshotted CH²/CP² construction.')
    assert new_lines == old_lines[:insertion] + inserted + [''] + old_lines[insertion:]
    changes[R / 'Concise.lean'] = safe(umbrella['path']).read_bytes()
    changes[R / 'scripts/check_concise.py'] = safe(checker['path']).read_bytes()
    changes[R / 'scripts/check_foundation_core.py'] = safe(foundation['path']).read_bytes()
    changes[R / 'verification/staged-drafts.json'] = dump(stages)
    top = pins['top_manifest']
    assert top['target'] == 'verification/integration-native-kernel-return.json'
    assert not safe(top['target']).exists() and sha(safe(top['source'])) == top['sha256']
    top_value = read(safe(top['source']))
    assert top_value['ready'] is True and top_value['pending'] == []
    changes[safe(top['target'])] = safe(top['source']).read_bytes()
    assert len(changes) == 35 and len(stages) == 141
    for p in changes:
        safe(str(p.relative_to(R)))
    prospective = dict(current)
    prospective.update({x['target']: x['sha256'] for x in sources})
    prospective['Concise.lean'] = umbrella['sha256']
    assert prospective == cohort['sources']
    prepared = {'status': 'prepared-dry-run', 'goal_status': 'active',
                'application_inputs_sha256': sha(Q / 'application-inputs.json'),
                'application_script_sha256': sha(Path(__file__)),
                'before_sources': current,
                'changes': {str(p.relative_to(R)): hashlib.sha256(v).hexdigest()
                            for p, v in changes.items()},
                'source_count': 155, 'new_modules': 15, 'replaced_module_sources': 0,
                'changed_old_proof_bodies': 0, 'stages': 141,
                'scope': 'Private checks passed; fresh main and standalone foundation audits still required.'}
    (Q / 'application-prepared.json').write_bytes(dump(prepared))
    if not args.apply:
        print(json.dumps({'status': prepared['status'], 'writes': len(changes), 'stages': len(stages)}))
        return
    application_review = read(Q / 'application-review.json')
    assert application_review['status'] == 'passed' and application_review['unresolved'] == []
    assert application_review['application_inputs_sha256'] == sha(Q / 'application-inputs.json')
    assert application_review['application_script_sha256'] == sha(Path(__file__))
    assert application_review['changes'] == prepared['changes']
    for p, data in changes.items():
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data)
    updated = source_hashes()
    assert updated == prospective
    result = {**prepared, 'status': 'applied-awaiting-fresh-main-audit',
              'source_sha256': updated, 'checker_sha256': sha(R / 'scripts/check_concise.py'),
              'foundation_checker_sha256': sha(R / 'scripts/check_foundation_core.py'),
              'old_main_report_sha256': sha(R / 'verification/concise-audit.json')}
    (Q / 'application-result.json').write_bytes(dump(result))
    print(json.dumps({'status': result['status'], 'sources': len(updated), 'writes': len(changes)}))


if __name__ == '__main__':
    main()
