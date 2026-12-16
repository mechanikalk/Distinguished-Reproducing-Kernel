"""Bind this mathematical continuation without changing earlier checkpoints."""
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json

E = Path(__file__).resolve().parent
R = E.parents[1]
L = Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
prior_path = R / 'verification/work-datum-foundations/checkpoint.json'
prior = read(prior_path)
prior_readme = prior['evidence'][str(R / 'README.md')]
archive = E / 'provenance/README-before-scalar-identification.md'
assert sha(archive) == prior_readme

def rehash(files):
    for path, digest in files.items():
        if path == str(R / 'README.md') and digest == prior_readme:
            path = archive
        assert Path(path).is_file() and sha(path) == digest, path

sources = list(E.glob('Native*.lean'))
for directory in ['companion-integers', 'field-universality', 'operator-field',
                  'compact-sections', 'full-phase-coverage']:
    sources.extend((E / directory).glob('Native*.lean'))
assert len(sources) == 18
records = []
for source in sorted(sources):
    artifact = source.with_suffix('.olean')
    hs, ha = sha(source), sha(artifact)
    candidates = []
    for path in (source.parent / 'builds').rglob('result.json'):
        result = read(path)
        if (result.get('status') == 'passed' and result.get('exit_code') == 0
                and result.get('source_sha256') == hs and result.get('artifact_sha256') == ha):
            if all(Path(p).is_file() and sha(p) == h for p, h in result.get('dependencies', {}).items()):
                candidates.append(path)
    assert candidates, source
    build = sorted(candidates)[-1]
    result = read(build)
    inputs_path = build.parent / 'inputs.json'
    assert sha(inputs_path) == result['inputs_sha256']
    assert '-DwarningAsError=true' in inputs_path.read_text(), build
    assert sha(build.parent / 'output.log') == result['output_log_sha256']
    assert result.get('inputs_unchanged', result.get('all_inputs_unchanged')), source
    records.append({'module': source.stem, 'source': str(source), 'source_sha256': hs,
                    'artifact': str(artifact), 'artifact_sha256': ha,
                    'build_result': str(build), 'build_result_sha256': sha(build),
                    'legacy_comparison': source.parent.name == 'full-phase-coverage'})

inventories = [E / p for p in [
    'companion-integers/owned-axioms.json', 'field-universality/audit/owned-axioms.json',
    'operator-field/owned-axioms.json', 'compact-sections/owned-axioms.json',
    'phase-history-axioms-and-imports.json', 'full-phase-coverage/owned-axioms.json',
    'full-phase-coverage/coverage-owned-axioms.json']]
owners, occurrences = {}, {}
for path in inventories:
    report = read(path)
    assert report['status'] == 'passed'
    for row in report['rows']:
        name = row['name']
        axes = sorted(row.get('axioms', row.get('builtin_axioms', [])))
        assert set(axes) <= {'Classical.choice', 'Quot.sound', 'propext'}, (name, axes)
        value = {'axioms': axes, 'theorem': row.get('is_theorem', row.get('kind') == 'theorem'),
                 'legacy_comparison': path.parent.name == 'full-phase-coverage'}
        occurrences.setdefault(name, []).append(str(path))
        if name in owners:
            assert owners[name]['axioms'] == axes and owners[name]['theorem'] == value['theorem'], name
            value['legacy_comparison'] = value['legacy_comparison'] and owners[name]['legacy_comparison']
        owners[name] = value

reviews = sorted(p for p in E.rglob('*.json') if p.parent.name == 'reviews' and 'checkpoint' not in p.parts)
assert E / 'reviews/preservation.json' in reviews
for path in reviews:
    report = read(path)
    assert report['unresolved'] == [] and 'pass' in report['status'], path
    rehash(report.get('reviewed_files', {}))

manifest = E / 'field-universality/checkpoint/manifest.json'
frozen = read(manifest)['files']
rehash({str(manifest.parent / p): h for p, h in frozen.items()})
imports_report = E / 'phase-history-axioms-and-imports.json'
imports = read(imports_report)['actual_imports']
assert not any(n.startswith(('Mathlib', 'Drk')) for n in imports)
probe = E / 'builds/ScalarIdentificationAxioms/0001/result.json'
assert read(probe)['status'] == 'passed'
rehash(read(probe)['dependencies'])
free = {n: r for n, r in owners.items() if not r['legacy_comparison']}
evidence = inventories + reviews + [
    E / 'companion-integers/summary.json', E / 'field-universality/audit/summary.json',
    E / 'compact-sections/summary.json', E / 'compact-sections/interpolation-handoff.json',
    E / 'full-phase-coverage/coverage-summary.json', E / 'inventory/foundation-obligations.json',
    E / 'inventory/phase-family-supplement.json', E / 'inventory/compact-reconstruction-supplement.json',
    manifest, imports_report, probe, E / 'run_lean.py', E / 'check_entrypoint.py', Path(__file__),
    E / 'README.md', R / 'README.md', archive, prior_path,
    R / 'verification/work-native-foundations/checkpoint.json']
report = {
    'status': 'native-scalar-identification-and-finite-compact-reconstruction-verified-full-goal-open',
    'time_utc': datetime.now(timezone.utc).isoformat(), 'goal_complete': False,
    'previous_goal_turn_classification': 'progress',
    'previous_progress_evidence': {'checkpoint': str(prior_path), 'sha256': sha(prior_path),
                                  'current_cached_entrypoint_rechecked': True},
    'compiler_sha256': sha(L / 'bin/lean'), 'modules': records,
    'mathematical_modules': 17, 'mathlib_free_mathematical_modules': 15,
    'legacy_comparison_modules': 2, 'additional_entrypoint_modules': 1,
    'owned_declarations': len(owners), 'owned_theorems': sum(r['theorem'] for r in owners.values()),
    'owned_declaration_inventory_records': sum(map(len, occurrences.values())),
    'repeated_generated_auxiliary_names': {n: ps for n, ps in occurrences.items() if len(ps) > 1},
    'count_scope': 'Distinct compiled declaration names across inventories, including private/generated helpers; not independent mathematical claim counts. Repeated names are deduplicated only after kind/axiom-set agreement.',
    'mathlib_free_owned_declarations': len(free),
    'mathlib_free_owned_theorems': sum(r['theorem'] for r in free.values()),
    'axiom_distribution': dict(Counter(','.join(r['axioms']) or '[]' for r in owners.values())),
    'entrypoint': str(E / 'NativeScalarIdentification.lean'),
    'entrypoint_Mathlib_Drk_imports_absent': True,
    'audit_import_count_including_Lean_module': len(imports),
    'evidence': {str(p): sha(p) for p in evidence},
    'new_frozen_package': {'manifest': str(manifest), 'sha256': sha(manifest), 'files_rehashed': len(frozen)},
    'proved': [
        'Generic Gaussian integer normal forms apply to all existing scalar words; the actual native companion action quotient is faithfully identified with the integer ring.',
        'The rational extension acts as genuine operators a Id+b J with composition, reflection star, norm scaling and proved two-sided inverses. Its finite action quotient has bijective scalar readout and least inverse-closure property.',
        'Maps out of the constructed rational field are determined by integer values and operation preservation. Its unital ring endomorphisms are exactly identity and conjugation.',
        'Coordinate scalar multiplication is recovered from two native phase companions, preserving the distinction between scalar i and the anti-linear phase-one J.',
        'Within the original complex realization, Cayley recovery proves that the complete unit-phase family generates every coordinate scalar operator, with actual inverse identities proved.',
        'The exact native compact kernel and finite rows have ten-coefficient expansions; the original ten interior probes and literal inverse table are checked.',
        'Finite rows modulo equal kernel response biject with ten coefficients. Every vector has ten interior kernel rows; addition, scaling and positive reproducing pairing with uniqueness are derived.',
        'The exact native Generated predicate is equivalent to global equality to the polynomial reconstructed from ten samples; it is not an arbitrary-function membership decision from samples alone.',
        'The native state relation preserves phase along every finite history. Explicit phase1 and phase-minus1 inputs have unique outputs but cannot lie on one such history.'
    ],
    'remaining': [
        'Primitive carrier and full phase-family selection still presuppose foundations in the original realization; coverage inside that realization does not construct those carriers independently.',
        'The rational compact reconstruction does not reconstruct the full noncompact analytic/RKHS completion or global projective chart gluing.',
        'New operator Generated is not the original execution-datum Member. Internal solution membership for all newly proved geometric foundations remains to be encoded and proved.',
        'Full-phase coverage ranges over the entire permitted phase family, not a single fixed source history. Gauge/global invariant primitive uniqueness remains unproved.',
        'The original complex comparison retains Mathlib. Whole-project dependency removal is not complete.',
        'Lean type theory, Init arithmetic and measured standard axioms remain; reduction to only non-null existence and axiom-free bootstrapping is not established.'
    ],
    'audit_scope': 'Every new mathematical module has a compiled-owner builtin-axiom inventory and peer source review. Universality additionally has an independently replayed graph/closure audit. No fresh whole-project build or combined full graph audit is claimed.',
    'preservation_report': str(E / 'reviews/preservation.json'), 'original_written': False,
}
with (E / 'checkpoint.json').open('x') as out:
    json.dump(report, out, indent=2, sort_keys=True)
    out.write('\n')
print(json.dumps({'checkpoint': str(E / 'checkpoint.json'), 'sha256': sha(E / 'checkpoint.json'),
                  'modules': len(records), 'owners': len(owners), 'theorems': report['owned_theorems'],
                  'mathlib_free_owners': len(free), 'mathlib_free_theorems': report['mathlib_free_owned_theorems']}))
