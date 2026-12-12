"""Record the completed separate-copy integration after its independent audit."""
from datetime import datetime, timezone
from pathlib import Path
import argparse
import hashlib
import json

I = Path(__file__).resolve().parent
R = I.parents[1]
J = R / 'verification/work-native-joint-specification'


def read(path):
    return json.loads(Path(path).read_text())


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def rehash(files):
    for path, expected in files.items():
        assert Path(path).is_file() and sha(path) == expected, path


def main(args):
    audit = args.audit_run.resolve()
    review_path = args.review.resolve()
    assert audit.is_relative_to(I / 'nativejoint-integration-audit-proof-only/runs')
    assert review_path.is_relative_to(I / 'nativejoint-integration-audit-proof-only/reviews')
    review = read(review_path)
    assert review['status'] == 'independent-integration-audit-review-passed'
    assert review['unresolved'] == []
    rehash(review['reviewed_files'])
    summary_path = audit / 'summary.json'
    assert review['reviewed_files'][str(summary_path)] == sha(summary_path)
    summary = read(summary_path)
    assert summary['status'] == 'passed' and summary['provenance_mismatches'] == []
    assert summary['owned_modules'] == 121
    assert summary['all_owned_builtin_memo_independent_axioms_equal']
    assert summary['raw_graph_Mathlib_Drk_free']

    build_path = I / 'main-application/main-proof-build-no-ilean/result.json'
    build = read(build_path)
    assert build['status'] == 'direct-proof-artifact-build-passed'
    assert build['build_mode'] == 'direct-lean-olean-only'
    assert build['exit_code'] == 0 and len(build['stages']) == 121
    assert not build['full_lake_build_success'] and not build['editor_info_requested']
    rehash(build['source_files'])
    rehash(build['dependency_sources'])
    for row in build['owned_artifacts']:
        assert sha(row['artifact']) == row['artifact_sha256']
    for row in build['import_sidecars']:
        path = Path(row['path'])
        assert path.exists() == row['exists']
        if row['exists']:
            assert sha(path) == row['sha256']

    entrypoints_path = I / 'entrypoint-checks/result.json'
    entrypoints = read(entrypoints_path)
    assert entrypoints['status'] == 'passed'
    assert entrypoints['build_receipt_sha256'] == sha(build_path)
    rehash(entrypoints['files'])
    assert len(entrypoints['commands']) == 2
    assert all(row['exit_code'] == 0 for row in entrypoints['commands'])

    historical = read(I / 'main-application/main-lake-build/inputs.json')
    assert len(historical['prior_Concise_primary_artifacts']) == 166
    rehash(historical['prior_Concise_primary_artifacts'])
    rehash(historical['preserved_source_files'])
    main_audit_path = R / 'verification/concise-audit.json'
    main_sources = read(main_audit_path)['source_sha256']
    assert len(main_sources) == 166
    rehash({str(R / path): digest for path, digest in main_sources.items()})

    snapshot_path = R / 'provenance/source-snapshot.json'
    snapshot = read(snapshot_path)
    original = Path(snapshot['source'])
    changed = [path for path, digest in snapshot['files'].items()
               if not (original / path).is_file() or sha(original / path) != digest]
    assert changed == ['papers/no-free-parameters/.DS_Store'], changed
    copied = {str(R / path): digest for path, digest in snapshot['files'].items()
              if path.startswith('Drk/') or path == 'Drk.lean'}
    assert len(copied) == 461
    rehash(copied)

    halving_path = J / 'completed-halving-construction-checkpoint.json'
    halving = read(halving_path)
    assert len(halving['packages']) == 20
    frozen_count = 0
    for row in halving['packages'].values():
        manifest_path = R / row['manifest']
        assert sha(manifest_path) == row['sha256']
        files = read(manifest_path)['files']
        rehash({str(manifest_path.parent / path): digest for path, digest in files.items()})
        frozen_count += len(files)

    evidence = [build_path, summary_path, audit / 'result.json', review_path,
                entrypoints_path, I / 'main-application/result.json',
                I / 'fresh-build-summary.json', snapshot_path, main_audit_path,
                I / 'main-proof-fallback-plan-v2/root-review.json',
                I / 'main-proof-fallback-plan-v2/adoption.json',
                I / 'main-proof-fallback-plan-v2/diagnosis-correction.json',
                I / 'main-proof-fallback-plan-v2/post-build-replay.json',
                I / 'nativejoint-integration-audit-proof-only/reviews/foundation-status-source-preservation-review.json',
                I / 'main-application/main-lake-build/result.json',
                I / 'main-application/main-proof-build/result.json',
                halving_path, J / 'checkpoint-reviews/halving-native-witness-scope.json',
                R / 'README.md', Path(__file__)]
    report = {
        'status': 'native-joint-proof-library-integrated-and-audited-foundations-open',
        'time_utc': datetime.now(timezone.utc).isoformat(),
        'goal_completion_proved': False,
        'evidence': {str(path.relative_to(R)): sha(path) for path in evidence},
        'installed_modules': 121,
        'fresh_isolated_project_build_stages': 230,
        'successful_existing_dependency_Lake_targets': 109,
        'successful_installed_primary_only_compiler_stages': 121,
        'successful_entrypoint_checks': 2,
        'audit': {key: summary[key] for key in [
            'owned_declarations', 'owned_theorems', 'full_graph_nodes',
            'complete_union_edges', 'axiom_distribution', 'actual_imported_modules',
            'sidecar_present_count', 'sidecar_absent_count', 'raw_owned_declarations',
            'raw_axiom_distribution', 'frozen_graph_covered_owners',
            'frozen_inventory_and_axiom_covered_owners',
            'frozen_expression_fingerprint_covered_owners', 'frozen_routes_rechecked']},
        'historical_comparison_coverage_gaps': review['coverage_gaps'],
        'preservation': {
            'original_snapshot_files_compared': len(snapshot['files']),
            'original_nonmetadata_files_unchanged': True,
            'preexisting_metadata_differences': changed,
            'copied_Drk_snapshot_files_rehashed': len(copied),
            'existing_Concise_sources_unchanged': 166,
            'existing_Concise_primary_artifacts_unchanged': 166,
            'frozen_mathematical_packages_rehashed': 20,
            'frozen_mathematical_files_rehashed': frozen_count,
            'original_written': False,
        },
        'build_scope': 'All121 installed Lean proof artifacts freshly compiled with -o only. The normal full-Lake/editor-reference build remains unfinished; both unsuccessful attempts are preserved.',
        'mathematical_scope': 'Initial eleven frozen packages are integrated. Nine subsequent bridge, geometric boundary and halving packages remain independently verified in the twenty-package halving checkpoint.',
        'raw_scope': 'The99-module raw project closure externally imports only Init and excludes Mathlib/Drk declaration suppliers. Its quotient constructions retain their measured Lean axioms.',
        'foundations_still_required': halving['foundations_still_required'],
        'native_halving_witness_scope': 'The native conditional certificate uses the existing inverse syntax. The literal incidence halving implementation is separately proved, not yet substituted by a native literal-incidence witness.',
    }
    output = I / 'completed-integration-checkpoint.json'
    with output.open('x') as stream:
        json.dump(report, stream, indent=2, sort_keys=True)
        stream.write('\n')
    print(json.dumps({'checkpoint': str(output), 'sha256': sha(output),
                      'status': report['status'], 'frozen_files': frozen_count}))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--audit-run', type=Path, required=True)
    parser.add_argument('--review', type=Path, required=True)
    main(parser.parse_args())
