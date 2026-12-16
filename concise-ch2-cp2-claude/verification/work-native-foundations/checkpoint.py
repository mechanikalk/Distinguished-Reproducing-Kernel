"""Bind the new proof routes, their limits, and preservation of the old copy."""
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json

F = Path(__file__).resolve().parent
R = F.parents[1]
I = R / 'verification/work-native-joint-integration'
J = R / 'verification/work-native-joint-specification'
read = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()


def rehash(files):
    for path, digest in files.items():
        assert Path(path).is_file() and sha(path) == digest, path


records = []
for row in read(F / 'scalar-semantics/joint-audit/source-cohort.json'):
    assert sha(row['strict_build']) == row['strict_build_sha256']
    records.append(row | {'build_result': row['strict_build']})
for row in read(F / 'nontriviality/source-cohort.json')['modules']:
    assert sha(row['build_result']) == row['build_result_sha256']
    records.append(row)

local = {
    'constructed-geometry/NativeJointConstructedGeometry': '0004',
    'constructed-geometry/NativeJointConstructedDualForms': '0002',
    'constructed-geometry/NativeJointConstructedReadouts': '0001',
    'constructed-geometry/NativeJointConstructedKernelBases': '0001',
    'constructed-geometry/NativeJointConstructedModels': '0002',
    'operator-incidence/NativeJointOperatorIncidence': '0006',
    'admission-boundary/NativeJointAdmissionBoundary': '0002',
    'NativeFoundations': '0001',
}
for name, attempt in local.items():
    source = F / (name + '.lean')
    result_path = source.parent / 'builds' / source.stem / attempt / 'result.json'
    result = read(result_path)
    assert result['source_sha256'] == sha(source)
    assert result['artifact_sha256'] == sha(source.with_suffix('.olean'))
    rehash(result['dependencies'])
    records.append({'module': source.stem, 'source': str(source), 'source_sha256': sha(source),
                    'artifact': str(source.with_suffix('.olean')),
                    'artifact_sha256': sha(source.with_suffix('.olean')),
                    'build_result': str(result_path)})

assert len(records) == len({r['module'] for r in records}) == 20
for row in records:
    rehash({row['source']: row['source_sha256'], row['artifact']: row['artifact_sha256']})
    result = read(row['build_result'])
    assert result['status'] == 'passed' and result['exit_code'] == 0, row['module']
    row['build_result_sha256'] = sha(row['build_result'])

inventories = [
    F / 'scalar-semantics/joint-audit/owned-axioms.json',
    F / 'nontriviality/inventory-1/owned-axioms.json',
    F / 'constructed-geometry/owned-axioms.json',
    F / 'constructed-geometry/kernel-bases-axioms.json',
    F / 'constructed-geometry/models-axioms.json',
    F / 'operator-incidence/owned-axioms.json',
    F / 'admission-boundary/owned-axioms.json',
]
owners = {}
for path in inventories:
    report = read(path)
    assert report['status'] == 'passed'
    for row in report['rows']:
        name = row['name']
        assert name not in owners, name
        axes = sorted(row.get('axioms', row.get('builtin_axioms', [])))
        assert set(axes) <= {'propext', 'Quot.sound', 'Classical.choice'}, (name, axes)
        owners[name] = {'axioms': axes, 'theorem': row.get('is_theorem', row.get('kind') == 'theorem')}
assert len(owners) == 841 and sum(r['theorem'] for r in owners.values()) == 614

reviews = [
    F / 'scalar-semantics/reviews/foundation-status-eight-module-extension-review.json',
    F / 'constructed-geometry/reviews/structural-independent-source-review.json',
    F / 'constructed-geometry/reviews/foundation-status-dual-readouts-review.json',
    F / 'constructed-geometry/reviews/foundation-status-kernel-bases-review.json',
    F / 'constructed-geometry/reviews/structural-models-source-review.json',
    F / 'reviews/root-operator-incidence-review.json',
    F / 'reviews/root-admission-boundary-review.json',
    F / 'reviews/root-nontriviality-review.json',
]
for path in reviews:
    review = read(path)
    assert review['unresolved'] == [], path
    assert 'pass' in review['status'], path
    rehash(review['reviewed_files'])

imports_path = F / 'entrypoint-imports.json'
imports = read(imports_path)
assert imports['status'] == 'passed'
assert not any(n.startswith(('Mathlib', 'Drk')) for n in imports['actual_imports'])
probe_result = F / 'builds/NativeFoundationsImports/0001/result.json'
assert read(probe_result)['status'] == 'passed'

scalar_manifest = F / 'scalar-semantics/checkpoint/manifest.json'
scalar_files = read(scalar_manifest)['files']
rehash({str(scalar_manifest.parent / path): digest for path, digest in scalar_files.items()})

main = read(I / 'main-application/main-proof-build-no-ilean/result.json')
rehash(main['source_files'])
rehash({r['artifact']: r['artifact_sha256'] for r in main['owned_artifacts']})
old = read(I / 'main-application/main-lake-build/inputs.json')
rehash(old['preserved_source_files'])
rehash(old['prior_Concise_primary_artifacts'])
snapshot_path = R / 'provenance/source-snapshot.json'
snapshot = read(snapshot_path)
original = Path(snapshot['source'])
changed = [p for p, h in snapshot['files'].items()
           if not (original / p).is_file() or sha(original / p) != h]
assert changed == ['papers/no-free-parameters/.DS_Store'], changed
copied = {str(R / p): h for p, h in snapshot['files'].items() if p.startswith('Drk/') or p == 'Drk.lean'}
rehash(copied)
prior = read(J / 'completed-halving-construction-checkpoint.json')
frozen_count = 0
for row in prior['packages'].values():
    path = R / row['manifest']
    assert sha(path) == row['sha256']
    files = read(path)['files']
    rehash({str(path.parent / p): h for p, h in files.items()})
    frozen_count += len(files)
old_readme = read(I / 'completed-integration-checkpoint.json')['evidence']['README.md']
assert sha(F / 'provenance/README-before-foundations.md') == old_readme

evidence = inventories + reviews + [
    F / 'scalar-semantics/joint-audit/summary.json', scalar_manifest,
    F / 'nontriviality/owned-inventory-supplement.json',
    F / 'full-joint-scalar-scan/scan.json', F / 'constructed-geometry/summary.json',
    F / 'operator-incidence/summary.json', F / 'admission-boundary/summary.json',
    imports_path, probe_result, F / 'check_entrypoint.py', F / 'run_lean.py',
    F / 'provenance/README-before-foundations.md', R / 'README.md',
    I / 'completed-integration-checkpoint.json', J / 'completed-halving-construction-checkpoint.json',
    Path(__file__),
]
report = {
    'status': 'mathlib-free-constructed-foundation-routes-verified-further-foundations-open',
    'time_utc': datetime.now(timezone.utc).isoformat(),
    'goal_complete': False,
    'modules': records,
    'mathematical_modules': 19,
    'additional_entrypoint_modules': 1,
    'owned_declarations': len(owners),
    'owned_theorems': sum(r['theorem'] for r in owners.values()),
    'axiom_distribution': dict(Counter(','.join(r['axioms']) or '[]' for r in owners.values())),
    'evidence': {str(p.relative_to(R)): sha(p) for p in evidence},
    'entrypoint': 'verification/work-native-foundations/NativeFoundations.lean',
    'entrypoint_Mathlib_Drk_imports_absent': True,
    'probe_import_count_including_Lean_audit_module': len(imports['actual_imports']),
    'proved': [
        'The unchanged full joint certificate has sound conditional semantics over the constructed operator ring without Mathlib or ComplexInterpretation.',
        'The point-action laws supply the scalar ring and reflection star laws. Empty arithmetic guard lists justify polynomial soundness; inverse congruence uses an arbitrary total function only.',
        'Literal existing incidence recipes compute addition, multiplication, negation and subtraction with nonzero-node validity and dot/cross incidence.',
        'Constructed coordinate geometry has a Hermitian nondegenerate pairing, unique representing poles, unit projections, normalized quadrance and both spread conventions.',
        'Both homogeneous signed forms are Hermitian and nondegenerate; an explicit argument exchange connects their affine bases to the exact native kernel expressions.',
        'Explicit states satisfy native Generated and Admitted and have unique outputs; their direction is nonzero given a nonzero original point.',
        'The existing native checker derives nonzero-point existence -> nonzero unit -> nonzero diagonal. Anisotropy plus nonzero-point existence -> halving is encoded as a solution member.',
        'An exact F5 admission/generation model has nonzero isotropic(1,2), even with nonzero diagonal and nonzero2.',
        'Identity and zero inverse-labelled functions both satisfy the full conditional native sentence and yield distinct hyperbolic kernels at the origin when the original point group is nontrivial.',
    ],
    'remaining': [
        'Primitive point-group, quarter-turn and reflection inputs have not all been derived independently from the intended datum.',
        'Constructed scalar and coordinate carriers are not yet identified with the original complex CH2/CP2 realization.',
        'Anisotropy/positivity, genuine scalar inversion and completion remain open; the admitted finite model is only a boundary of the encoded clauses.',
        'Conditional-halving semantic membership still uses the existing complex model; its guarded inverse-two leaves are outside the guard-free theorem.',
        'The legacy complex semantic library still depends on Mathlib. The new entrypoint excludes it, but whole-project removal is not claimed.',
        'Measured standard Lean axioms and Lean type/inference foundations remain. Primitive whole-datum uniqueness and reduction to one non-null existence premise are not proved.',
    ],
    'audit_scope': 'Every new mathematical module has a complete compiled-owner builtin-axiom inventory; the eight scalar-semantics modules additionally have complete graph/independent closure and provider-route audits. Other packages do not claim a new whole-project graph audit.',
    'preservation': {
        'original_snapshot_files_compared': len(snapshot['files']),
        'original_metadata_differences': changed,
        'original_nonmetadata_files_unchanged': True,
        'copied_Drk_snapshot_files_rehashed': len(copied),
        'existing_Concise_sources_and_primary_artifacts_unchanged': 166,
        'installed_Joint_sources_and_primary_artifacts_unchanged': 121,
        'previous_frozen_mathematical_packages_rehashed': len(prior['packages']),
        'previous_frozen_mathematical_files_rehashed': frozen_count,
        'new_scalar_package_frozen_files_rehashed': len(scalar_files),
        'old_README_archived_before_documentation_update': True,
        'original_written': False,
    },
}
with (F / 'checkpoint.json').open('x') as out:
    json.dump(report, out, indent=2, sort_keys=True)
    out.write('\n')
print(json.dumps({'checkpoint': str(F / 'checkpoint.json'), 'sha256': sha(F / 'checkpoint.json'),
                  'modules': len(records), 'owners': len(owners), 'theorems': report['owned_theorems']}))
