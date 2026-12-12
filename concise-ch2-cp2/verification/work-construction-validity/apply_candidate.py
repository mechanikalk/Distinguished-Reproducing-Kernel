"""Apply the separately checked incidence-validity proof replacement.

Default is a dry run. Only the separate concise checkout is writable here.
The original development, frozen evidence, exporter and ledger are untouched.
"""
import argparse
import hashlib
import json
from pathlib import Path

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
Q = Path(__file__).resolve().parent
B = R / 'verification/incidence-validity-baseline'


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def read(p):
    return json.loads(p.read_text())


def dump(d):
    return (json.dumps(d, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    pins = read(Q / 'application-inputs.json')
    assert pins['ready'] is True and not pins['pending']
    assert sha(B / 'manifest.json') == pins['baseline_manifest_sha256']
    baseline = read(B / 'manifest.json')
    current = {str(p.relative_to(R)): sha(p) for p in
               [R / 'Concise.lean', *sorted((R / 'Concise').rglob('*.lean'))]}
    assert len(current) == 111 and current == baseline['source_sha256']
    for path, digest in baseline['files'].items():
        assert sha(B / path) == digest and sha(R / path) == digest, path
    for path, digest in pins['evidence'].items():
        p = R / path
        assert p.is_file() and not p.is_symlink() and sha(p) == digest, path
    assert sha(R / 'verification/concise-audit.json') == pins['baseline_main_report_sha256']
    assert sha(R / 'scripts/check_concise.py') == pins['checker_before_sha256']
    assert sha(R / 'Concise.lean') == pins['umbrella_before_sha256']
    candidate_audit = read(R / pins['candidate_audit'])
    assert candidate_audit['status'] == 'passed-private-concise-validity-candidate-audit'
    assert candidate_audit['owned_declarations'] == 269
    assert candidate_audit['candidate_concise_owned'] == 4270
    assert candidate_audit['enforced_routes'] == 66
    review = read(R / pins['checker_review'])
    checker = pins['checker_candidate']
    assert review['status'] == 'passed' and review['unresolved'] == []
    assert review['reviewed_checker_sha256'] == checker['sha256']
    assert sha(R / checker['path']) == checker['sha256']
    assert read(R / pins['checker_package'])['status'] == pins['checker_package_status']
    assert read(R / pins['compiled_preservation']['path'])['status'] == pins['compiled_preservation_status']
    sources = pins['sources']
    expected = {'Concise/IncidenceValidity.lean', 'Concise/IncidenceSolution.lean',
                'Concise/SignedIncidenceSolution.lean', 'Concise/FieldIncidenceSolution.lean',
                'Concise/PowerCertificateSemantics.lean'}
    assert len(sources) == 5 and {x['target'] for x in sources} == expected
    assert len({x['stage'] for x in sources}) == 5
    stages = read(R / 'verification/staged-drafts.json')
    assert len(stages) == 90 and all('integrated_successor' in e for e in stages)
    changes = {}
    for x in sources:
        target, source = R / x['target'], R / x['source']
        if x['before_sha256'] is None:
            assert x['target'] == 'Concise/IncidenceValidity.lean' and not target.exists()
        else:
            assert current[x['target']] == x['before_sha256']
        assert sha(source) == x['sha256'] and not (R / x['stage']).exists()
        changes[target] = source.read_bytes()
        changes[R / x['stage']] = source.read_bytes()
        stages.append({'path': x['stage'], 'sha256': x['sha256'],
                       'source_copy': str(source),
                       'status': 'checked-staging-only-main-integration-pending',
                       'scope': pins['scope'],
                       'verification_manifest': pins['candidate_audit'],
                       'intended_successor': x['target']})
    umbrella = pins['umbrella_candidate']
    assert sha(R / umbrella['path']) == umbrella['sha256']
    old_imports = (R / 'Concise.lean').read_text().splitlines()
    new_imports = (R / umbrella['path']).read_text().splitlines()
    assert new_imports.count('import Concise.IncidenceValidity') == 1
    assert [s for s in new_imports if s != 'import Concise.IncidenceValidity'] == old_imports
    changes[R / 'Concise.lean'] = (R / umbrella['path']).read_bytes()
    changes[R / 'scripts/check_concise.py'] = (R / checker['path']).read_bytes()
    changes[R / 'verification/staged-drafts.json'] = dump(stages)
    top = pins['top_manifest']
    assert top['target'] == 'verification/integration-incidence-validity.json'
    assert not (R / top['target']).exists() and sha(R / top['source']) == top['sha256']
    changes[R / top['target']] = (R / top['source']).read_bytes()
    assert len(changes) == 14 and len(stages) == 95
    for p in changes:
        assert p.resolve().is_relative_to(R.resolve()) and not p.is_symlink()
    prepared = {'status': 'prepared-dry-run', 'goal_status': 'active',
                'application_inputs_sha256': sha(Q / 'application-inputs.json'),
                'application_script_sha256': sha(Path(__file__)),
                'before_sources': current,
                'changes': {str(p.relative_to(R)): hashlib.sha256(v).hexdigest()
                            for p, v in changes.items()},
                'source_count': 112, 'new_modules': 1, 'replaced_module_sources': 4,
                'changed_theorem_bodies': 5, 'stages': 95,
                'scope': 'Private proofs passed; fresh main build and full audit still required.'}
    (Q / 'application-prepared.json').write_bytes(dump(prepared))
    if not args.apply:
        print(json.dumps({'status': prepared['status'], 'writes': len(changes), 'stages': len(stages)}))
        return
    application_review = read(Q / 'application-review.json')
    assert application_review['status'] == 'passed'
    assert application_review['application_inputs_sha256'] == sha(Q / 'application-inputs.json')
    assert application_review['application_script_sha256'] == sha(Path(__file__))
    for p, data in changes.items():
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data)
    updated = {str(p.relative_to(R)): sha(p) for p in
               [R / 'Concise.lean', *sorted((R / 'Concise').rglob('*.lean'))]}
    assert len(updated) == 112
    assert {p for p, h in current.items() if updated[p] != h} == (
        expected - {'Concise/IncidenceValidity.lean'}) | {'Concise.lean'}
    result = {**prepared, 'status': 'applied-awaiting-fresh-main-audit',
              'source_sha256': updated, 'checker_sha256': sha(R / 'scripts/check_concise.py'),
              'old_main_report_sha256': sha(R / 'verification/concise-audit.json')}
    (Q / 'application-result.json').write_bytes(dump(result))
    print(json.dumps({'status': result['status'], 'sources': len(updated), 'writes': len(changes)}))


if __name__ == '__main__':
    main()
