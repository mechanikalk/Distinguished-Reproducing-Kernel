"""Create the bounded checkpoint for the concrete datum-foundation milestone."""
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json

D = Path(__file__).resolve().parent
R = D.parents[1]
L = Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())

def rehash(files):
    for path, digest in files.items():
        if path == str(R / 'README.md') and digest == prior_readme:
            path = D / 'provenance/README-before-datum-foundations.md'
        assert Path(path).is_file() and sha(path) == digest, path

prior = read(R / 'verification/work-native-foundations/checkpoint.json')
prior_readme = prior['evidence']['README.md']
assert sha(D / 'provenance/README-before-datum-foundations.md') == prior_readme
sources = list(D.glob('Native*.lean'))
for directory in ['integer-presentation', 'scalar-field', 'point-geometry',
                  'field-semantics', 'field-inverse-semantics', 'full-datum-bridge']:
    sources.extend((D / directory).glob('Native*.lean'))
assert len(sources) == 20
records = []
for source in sorted(sources):
    source_hash = sha(source)
    artifact = source.with_suffix('.olean')
    artifact_hash = sha(artifact)
    matches = []
    for path in (source.parent / 'builds').rglob('result.json'):
        result = read(path)
        if (result.get('status') == 'passed' and result.get('exit_code') == 0
                and result.get('source_sha256') == source_hash
                and result.get('artifact_sha256') == artifact_hash):
            matches.append(path)
    assert matches, source
    build = sorted(matches)[-1]
    result = read(build)
    rehash(result.get('dependencies', {}))
    inputs = read(build.parent / 'inputs.json')
    assert sha(build.parent / 'inputs.json') == result['inputs_sha256']
    assert sha(build.parent / 'output.log') == result['output_log_sha256']
    assert result.get('inputs_unchanged', result.get('all_inputs_unchanged')), source
    records.append({'module': source.stem, 'source': str(source), 'source_sha256': source_hash,
                    'artifact': str(artifact), 'artifact_sha256': artifact_hash,
                    'build_result': str(build), 'build_result_sha256': sha(build),
                    'legacy_comparison': source.parent.name == 'full-datum-bridge'})

inventories = [D / p for p in [
    'integer-presentation/owned-axioms.json', 'scalar-field/audit/owned-axioms.json',
    'point-geometry/owned-axioms.json', 'point-geometry/kernel-owned-axioms.json',
    'field-semantics/owned-axioms.json', 'field-inverse-semantics/audit/owned-axioms.json',
    'halving-axioms-and-imports.json', 'full-datum-bridge/owned-axioms.json']]
owners = {}
owner_occurrences = {}
for path in inventories:
    report = read(path)
    assert report['status'] == 'passed'
    for row in report['rows']:
        name = row['name']
        axes = sorted(row.get('axioms', row.get('builtin_axioms', [])))
        assert set(axes) <= {'propext', 'Quot.sound', 'Classical.choice'}, (name, axes)
        value = {'axioms': axes, 'theorem': row.get('is_theorem', row.get('kind') == 'theorem'),
                 'legacy_comparison': path.parent.name == 'full-datum-bridge'}
        owner_occurrences.setdefault(name, []).append(str(path))
        if name in owners:
            assert owners[name]['axioms'] == value['axioms'], name
            assert owners[name]['theorem'] == value['theorem'], name
            assert name.endswith(('.congr_simp', '.eq_1', '.eq_2', '.eq_def')), name
            value['legacy_comparison'] = value['legacy_comparison'] and owners[name]['legacy_comparison']
        owners[name] = value

failed_review_attempt = D / 'field-inverse-semantics/reviews/replay-audit-attempt1-result.json'
reviews = sorted(p for p in D.rglob('*.json')
                 if p.parent.name == 'reviews' and 'checkpoint' not in p.parts
                 and p != failed_review_attempt)
for path in reviews:
    report = read(path)
    assert report['unresolved'] == [] and 'pass' in report['status'], path
    rehash(report.get('reviewed_files', {}))

frozen = {}
for directory in ['scalar-field', 'field-inverse-semantics']:
    path = D / directory / 'checkpoint/manifest.json'
    files = read(path)['files']
    rehash({str(path.parent / p): h for p, h in files.items()})
    frozen[directory] = {'manifest': str(path), 'sha256': sha(path), 'files_rehashed': len(files)}

imports = read(D / 'halving-axioms-and-imports.json')['actual_imports']
assert not any(n.startswith(('Mathlib', 'Drk')) for n in imports)
assert read(D / 'builds/DatumFoundationsAxioms/0001/result.json')['status'] == 'passed'
free = {n: r for n, r in owners.items() if not r['legacy_comparison']}
evidence = inventories + reviews + [failed_review_attempt,
    D / 'scalar-field/audit/summary.json', D / 'field-inverse-semantics/audit/summary.json',
    D / 'integer-presentation/summary.json', D / 'point-geometry/summary.json',
    D / 'point-geometry/kernel-summary.json', D / 'full-datum-bridge/summary.json',
    D / 'run_lean.py', D / 'check_entrypoint.py', D / 'README.md', Path(__file__),
    D / 'provenance/README-before-datum-foundations.md', R / 'README.md',
    D / 'builds/DatumFoundationsAxioms/0001/result.json',
    R / 'verification/work-native-foundations/checkpoint.json']
report = {
    'status': 'concrete-rational-datum-foundations-verified-full-datum-reconstruction-open',
    'time_utc': datetime.now(timezone.utc).isoformat(), 'goal_complete': False,
    'compiler_sha256': sha(L / 'bin/lean'), 'modules': records,
    'mathematical_modules': 19, 'mathlib_free_mathematical_modules': 18,
    'legacy_comparison_modules': 1, 'additional_entrypoint_modules': 1,
    'owned_declarations': len(owners), 'owned_theorems': sum(r['theorem'] for r in owners.values()),
    'owned_declaration_inventory_records': sum(map(len, owner_occurrences.values())),
    'repeated_generated_auxiliary_names': {n: ps for n, ps in owner_occurrences.items() if len(ps) > 1},
    'count_scope': 'Distinct declaration names across the independently compiled inventories. Repeated generated helper names are deduplicated after checking theorem-kind and axiom-set agreement; no new combined-environment graph audit is claimed.',
    'mathlib_free_owned_declarations': len(free),
    'mathlib_free_owned_theorems': sum(r['theorem'] for r in free.values()),
    'axiom_distribution': dict(Counter(','.join(r['axioms']) or '[]' for r in owners.values())),
    'entrypoint': str(D / 'NativeDatumFoundations.lean'),
    'entrypoint_Mathlib_Drk_imports_absent': True,
    'audit_import_count_including_Lean_module': len(imports),
    'evidence': {str(p): sha(p) for p in evidence}, 'new_frozen_packages': frozen,
    'proved': [
        'The canonical integer action quotient is exactly Gaussian integers, with no zero divisors and positive compact anisotropy.',
        'A faithful rational extension is constructed; every scalar is generated from the integer quotient and the actual reciprocal.',
        'Field, genuine inverse, characteristic-zero and conjugation laws are proved for that explicit carrier, not supplied as premises.',
        'The two-coordinate point group, anti-linear companion quarter-turn and reflection satisfy their laws; anisotropy and nontriviality are proved.',
        'Cauchy-Schwarz gives nonzero hyperbolic chart denominators on the norm-below-one ball; the native kernel cancels its cubic denominator.',
        'The unchanged full conditional native certificate has actual-field semantics, with explicit generated/admitted non-null states and unique outputs for both signs.',
        'The unchanged scalar checker is sound including guarded inverses, without a complex interpretation.',
        'The original conditional halving certificate and numeric code give semantic halving after their concrete antecedents are discharged.',
        'A separate legacy comparison embeds this rational subgeometry into the original complex realization and preserves both kernels and the actual companion.'
    ],
    'remaining': [
        'No theorem yet forces this constructed carrier from the full primitive CH2/CP2 datum or classifies all its realizations.',
        'The integer quotient identification uses its constructed point action; it does not classify arbitrary earlier G/J inputs.',
        'The complex comparison is injective, not surjective; complex completion and analytic/RKHS geometry remain to reconstruct.',
        'New semantic halving is not a new unconditional native certificate or execution-datum membership theorem.',
        'The legacy complex library and comparison retain Mathlib; whole-project dependency removal is unfinished.',
        'Lean type theory, Init rational infrastructure and measured standard axioms remain. Primitive uniqueness and reduction to only non-null existence are unproved.'
    ],
    'audit_scope': 'Every new mathematical module has a compiled-owner builtin-axiom inventory and source review. Field and guarded-rule packages additionally have independent graph/closure audits. No fresh whole-project rebuild is claimed.',
    'preservation_report': str(D / 'reviews/preservation.json'),
    'preserved_failed_review_attempt': 'An initial audit replay had a mistyped expected sidecar count. Its failure receipt is retained; the corrected independent final review passed. No mathematical source or artifact changed.',
    'original_written': False,
}
with (D / 'checkpoint.json').open('x') as out:
    json.dump(report, out, indent=2, sort_keys=True)
    out.write('\n')
print(json.dumps({'checkpoint': str(D / 'checkpoint.json'), 'sha256': sha(D / 'checkpoint.json'),
                  'modules': len(records), 'owners': len(owners), 'theorems': report['owned_theorems'],
                  'mathlib_free_owners': len(free), 'mathlib_free_theorems': report['mathlib_free_owned_theorems']}))
