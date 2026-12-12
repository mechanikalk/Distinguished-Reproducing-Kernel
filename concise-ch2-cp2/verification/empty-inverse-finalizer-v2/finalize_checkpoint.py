"""Prepare the completed empty-inverse/witness/radial checkpoint; write only with --apply.

Run only after the fresh full audit AND radial source mapping/ledger audit pass.
No Lean source, main cache, immutable evidence or source ledger is modified.
"""
import argparse
from copy import deepcopy
from pathlib import Path
from checkpoint_common import R, V, D, PINS, NEW_PATHS, RECONCILIATION, context, sha, read, dump, need, now


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    c = context()
    r, current, counts = c['report'], c['current'], c['counts']
    report_sha = c['report_sha256']
    need(sha(V / 'staged-drafts.json') == PINS['pre_finalization_stages_sha256'], 'Staging changed since finalizer review')
    for name, digest in PINS['documentation_sha256'].items():
        need(sha(R / name) == digest, 'Documentation changed since finalizer review: ' + name)
    for name, item in PINS['old_manifests'].items():
        need(sha(V / name) == item['sha256'], 'Predecessor top manifest changed: ' + name)
    for name, item in PINS['new_manifests'].items():
        need(sha(V / name) == item['sha256'], 'New top manifest changed: ' + name)
    inverse = read(V / 'integration-empty-formula-inverse.json')
    witness = read(V / 'integration-direct-witness.json')
    radial = read(V / 'integration-radial-moment.json')
    need(inverse['source']['sha256'] == current['Concise/ConstructiveFormulaRoundtrip.lean'], 'Inverse candidate source mismatch')
    need(inverse['owned_count'] == 60 and inverse['owned_axiom_union'] == [] and inverse['preservation']['old_public_types_universes_exact'] == 20, 'Inverse private preservation evidence mismatch')
    need(witness['source_sha256'] == current['Concise/ConstructiveWitness.lean'], 'Witness candidate source mismatch')
    need((witness['owned_declarations'], witness['empty_axiom_declarations'], witness['legacy_standard_three_declarations'], witness['public_types_and_universes_preserved']) == (12, 10, 2, 5), 'Witness private preservation evidence mismatch')
    need(radial['canonical_source_sha256'] == current['Concise/RadialMoment.lean'] and (radial['owned_declarations'], radial['owned_theorems']) == (75, 64), 'Radial private preservation evidence mismatch')
    changes = {}
    stages = deepcopy(c['stages'])
    pending = [e for e in stages if 'integrated_successor' not in e]
    expected_pending = {
        **{'staging/' + n + '.lean': 'Concise/ConstructiveFormulaRoundtrip.lean' for n in
           ['PointwiseSqrt', 'ConstructiveDivision', 'ConstructiveBounds', 'Amgm', 'ConstructiveSqrt', 'SqrtEntry', 'ConstructiveShift', 'ConstructiveLog2', 'PairingBounds', 'PairingInverse', 'FullRoundtrip']},
        'staging/ProofRoundtrip.lean': 'Concise/ConstructiveWitness.lean',
        'staging/TraceRoundtrip.lean': 'Concise/ConstructiveWitness.lean',
        **{'staging/' + n + '.lean': 'Concise/RadialMoment.lean' for n in ['RadialMomentDraft', 'RadialGeodesicDraft', 'RadialSourceDraft']},
    }
    need({e['path']: e['intended_successor'] for e in pending} == expected_pending, 'Pending staging targets differ from reviewed sixteen sources')
    for e in stages:
        previous = e.get('integrated_successor')
        successor = previous['path'] if previous else e['intended_successor']
        if previous and previous['source_sha256'] != current[successor]:
            need(successor in ('Concise/ConstructiveFormulaRoundtrip.lean', 'Concise/ConstructiveWitness.lean'), 'Unexpected previous stage source replacement')
            e.setdefault('historical_integrated_successors', []).append(deepcopy(previous))
            e['successor_proof_change_note'] = 'The canonical successor proof was replaced without changing the retained public interface. Historical draft bytes and earlier proof-body audit claims remain attached to their frozen predecessor evidence.'
        if not previous:
            need((R / e['verification_manifest']).is_file(), 'Missing staging verification manifest')
            e.setdefault('historical_check_status', e['status'])
            e.setdefault('historical_scope', e['scope'])
            e['status'] = 'historical-checked-draft-with-integrated-successor'
            e['scope'] = 'Historical separately checked draft with a fully audited canonical successor. Original bytes and direct-check scope remain preserved; this draft is not separately imported or counted twice.'
        e['integrated_successor'] = {'path': successor, 'source_sha256': current[successor],
            'verification_status': 'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed',
            'report': 'verification/concise-audit.json', 'report_sha256': report_sha}
        for other in e.get('additional_integrated_successors', []):
            if other['source_sha256'] != current[other['path']]:
                e.setdefault('historical_additional_integrated_successors', []).append(deepcopy(other))
            other['source_sha256'] = current[other['path']]
    changes[V / 'staged-drafts.json'] = dump(stages)
    linked = []
    evidence_for = {'Concise/ConstructiveFormulaRoundtrip.lean': 'verification/integration-empty-formula-inverse.json',
                    'Concise/ConstructiveWitness.lean': 'verification/integration-direct-witness.json'}
    expected_manifests = set(PINS['old_manifests']) | set(NEW_PATHS)
    actually_linked = {p.name for p in V.glob('integration-*.json') if isinstance(read(p), dict) and 'main_integration_audit' in read(p)}
    need(actually_linked == set(PINS['old_manifests']), 'Existing linked manifest census differs from reviewed twenty-four')
    for name in sorted(expected_manifests):
        p = V / name
        m = read(p)
        previous = m.get('main_integration_audit')
        if previous:
            paths = list(previous['source_sha256'])
            m.setdefault('historical_main_integration_audits', []).append(deepcopy(previous))
            changed = {q: h for q, h in previous['source_sha256'].items() if current[q] != h}
            need(set(changed) <= set(evidence_for), 'Unexpected source replacement in historical manifest: ' + name)
            if changed:
                superseders = [{'path': q, 'predecessor_source_sha256': h,
                    'successor_source_sha256': current[q], 'successor_evidence': evidence_for[q],
                    'preservation_scope': 'Existing public statement types and universes are preserved; proof bodies are intentionally replaced. Earlier type/body/axiom claims in this manifest describe the frozen predecessor only.'}
                    for q, h in changed.items()]
                m['proof_successors'] = superseders
                if name in ('integration-constructive-formula-roundtrip.json', 'integration-witness.json'):
                    need(len(superseders) == 1, 'Expected one primary proof successor')
                    m['proof_successor'] = superseders[0]
                m['historical_evidence_scope'] = 'This manifest retains its original source hashes, ownership counts and proof-body/axiom claims as immutable historical statements. The refreshed main_integration_audit concerns the current successor, not identity of its proof bodies with the predecessor.'
            m['preserved_predecessor_manifest'] = PINS['old_manifests'][name]
        else:
            paths = NEW_PATHS[name]
            m.setdefault('historical_direct_check_status', m['status'])
            m['status'] = 'full-main-integration-build-signature-and-exhaustive-module-owned-axiom-audit-passed'
        m['main_integration_audit'] = {'status': 'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed',
            'report': 'verification/concise-audit.json', 'report_sha256': report_sha,
            'source_sha256': {q: current[q] for q in paths}}
        if 'main_integration_status' in m:
            m['main_integration_status'] = 'Full combined main audit passed; see main_integration_audit. Historical proof-preservation claims retain their original scope.'
        if name == 'integration-soundness-consumers.json':
            m['dependency_refresh'] = {
                'unchanged_bridge_source_sha256': current['Concise/ConstructiveCertifiedSoundness.lean'],
                'dependency': 'Concise/ConstructiveFormulaRoundtrip.lean',
                'dependency_sha256': current['Concise/ConstructiveFormulaRoundtrip.lean'],
                'successor_evidence': 'verification/integration-empty-formula-inverse.json',
                'current_encoded_sound_axioms': [],
                'current_legacy_checked_sound_axioms': ['Classical.choice', 'Quot.sound', 'propext'],
                'scope': 'The unchanged bridge and twelve semantic consumers use the same public statements. The new inverse dependency reduces encoded_sound to an empty declared-axiom closure. Original bridge_axiom_sets and the 436-type preservation record remain historical evidence, not rewritten current claims.'}
            need(m['bridge_source_sha256'] == current['Concise/ConstructiveCertifiedSoundness.lean'], 'Bridge source changed, contrary to dependency-only refresh')
        changes[p] = dump(m)
        linked.append(str(p.relative_to(R)))
    need(len(linked) == 27, 'Expected twenty-seven linked manifests')

    def edit(name, replacements=(), append=''):
        p = R / name
        text = changes.get(p, p.read_text())
        for before, after in replacements:
            need(before in text, 'Documentation anchor missing: ' + name + ': ' + before[:100])
            text = text.replace(before, after)
        changes[p] = text + append

    old_numeric = '''`ConstructiveFormulaRoundtrip` proves the direct encoding inverse for every
term, equation and formula, including arbitrary bounded binders. Its 58 owned
theorems use only `propext` and `Quot.sound`; classical choice and legacy
inverse/soundness proofs are excluded. `ConstructiveCertifiedSoundness`
combines these results for the exact designated formula. Twelve semantic
consumers now use this chain, including actual `ProofMember` soundness.
All 436 existing owned types and universes in the eleven affected modules
are preserved. Public legacy-checker hypotheses retain an explicit comparison
adapter and its foundations; actual member soundness uses the structural check
directly. The combined audit checks five soundness, three inverse, two interface
and twelve consumer routes. Lean/Nat, Mathlib-using imports, geometric semantics,
completeness and full internal geometric certification remain separate.

All 57 historical staging records have integrated successors; drafts are never
counted as additional main declarations. Evidence is preserved in
`verification/integration-constructive-soundness.json`,
`verification/integration-constructive-formula-roundtrip.json` and
`verification/integration-soundness-consumers.json`.'''
    new_numeric = '''`ConstructiveFormulaRoundtrip` now has 60 owned declarations (58 theorems),
all with empty declared-axiom closures. The full term/equation/formula inverse
retains arbitrary binders and exactly the existing encodings and decoders.
All 20 previous public statement types and universes are preserved; proof
bodies are replaced, and historical proof-body evidence remains separately pinned.
The unchanged `ConstructiveCertifiedSoundness.encoded_sound` now also has an
empty axiom closure. Its legacy-checker adapter retains the three audited axioms.

`ConstructiveWitness` now proves full AProof, NProof, TraceProof and arbitrary
child-list encoding inverses directly, including invalid inference trees.
Ten of its twelve owned declarations have empty axiom closures. The two
preserved legacy interfaces retain the three audited axioms because their
types still mention the inherited inference/checker. All five previous public
statement types and universes and all computational code values are preserved.
Structural acceptance is a separate empty-axiom interface, without an added
truth, closedness, binder-distinctness or accepted-proof premise.

Twelve semantic consumers continue to use the direct soundness chain, including
actual `ProofMember` soundness. Their source files are unchanged in this
checkpoint; the earlier 436-type preservation result remains historical
evidence. The current numeric audit checks five soundness, seven inverse, two
interface and twelve consumer routes, alongside ten direct witness routes.
Lean/Nat, Mathlib-using imports, legacy compatibility, supported completeness,
geometric semantics and full internal geometric certification remain separate.

All 73 historical staging records have integrated successors; drafts are never
counted as additional main declarations. Current replacement evidence is in
`verification/integration-empty-formula-inverse.json` and
`verification/integration-direct-witness.json`. Prior formula, witness and
consumer manifests retain their original proof claims with explicit successor
or dependency-refresh notes; they do not claim unchanged replacement bodies.'''
    radial_text = '''\n`RadialMoment` maps the complete three-clause radial moment corollary at
CDI3510–3529. The actual central projective moment is expressed using the
Euclidean feature radius, the doubled compact angular distance and the actual
noncompact distance. Constructed isometric radial curves establish the sine
and hyperbolic-sine readouts, with the exact open-ball domain and zero included.
The doubled compact scale is explicit; it is not silently identified with the
undoubled local-distance convention. The earlier radial/log-kernel assertion,
independent Riemannian tensor/path-length comparison, Hamiltonian identity and
whole-geometric internal certification remain open. Evidence is preserved in
`verification/integration-radial-moment.json`.\n'''
    old_counts = [('2,514', f"{counts['public_theorems']:,}"),
                  ('3,752', f"{counts['owned_declarations']:,}"),
                  ('2,662', f"{counts['owned_theorems']:,}"),
                  ('5,836', f"{r['import_report']['module_count']:,}"),
                  ('4,129', f"{r['dependency_summary']['reachable_local_theorems']:,}"),
                  ('197 local modules', f"{r['dependency_summary']['reachable_local_modules']} local modules")]
    edit('README.md', old_counts + [
        ('122 certificate-route and 168 construction-route', f"{counts['certificate_routes']} certificate-route and {counts['construction_routes']} construction-route"),
        ('Twenty-nine of the 198', 'Thirty of the 198'),
        ('twenty-seven CDI assertions', 'twenty-eight CDI assertions'),
        ('29 whole mappings and 124 component records', '30 whole mappings and 127 component records'),
        (old_numeric, new_numeric), ('The 57 historical drafts', 'The 73 historical drafts'),
        ('All 57 historical staging records', 'All 73 historical staging records')], radial_text)
    edit('docs/foundations-audit.md', [
        ('5,836', f"{r['import_report']['module_count']:,}"), (old_numeric, new_numeric),
        ('Reducing the remaining encoding-inverse and external scalar foundations remains\na further obligation.',
         'Full encoding inverses now have empty declared-axiom closures. Legacy\ncompatibility, supported completeness and external scalar foundations remain\nfurther obligations.')], radial_text)
    edit('docs/concise-obligations.md', [
        ('twenty-nine full checked assertion mappings', 'thirty full checked assertion mappings'),
        ('''The full direct numeric soundness chain now has 19 owned theorems with empty
axiom sets. Direct formula encoding inverses retain `propext` and `Quot.sound`.
Twelve existing semantic consumers use the new soundness proof with unchanged
types. This does not discharge the Lean/Nat or geometric foundations.''',
         '''The full direct numeric soundness chain has 19 owned theorems with empty
axiom closures. All 60 owned direct formula-inverse declarations and designated
formula soundness now also have empty closures. Ten direct witness inverse/check
theorems have empty closures; the two unchanged legacy interfaces retain the
three audited axioms. Twelve semantic consumers keep their existing statements.
The remaining dependencies of supported completeness, Lean/Nat and geometric
semantics are not eliminated by these reductions.''')], radial_text)
    edit('docs/compact-dual-source-ledger.md', [
        ('Twenty-seven exact CDI assertions', 'Twenty-eight exact CDI assertions'),
        ('remaining 167 CDI assertions', 'remaining 166 CDI assertions'),
        ('Verification update: twenty-seven CDI assertions', 'Verification update: twenty-eight CDI assertions'),
        ('giving twenty-nine proved named assertions.', 'giving thirty proved named assertions.'),
        ('all 29 whole mappings, 124 component records', 'all 30 whole mappings, 127 component records')], radial_text)
    edit('docs/next-algebraic-mappings.md', [(old_numeric, new_numeric),
        ('All 57 historical staging records', 'All 73 historical staging records'),
        ('includes reduction of the remaining encoding-inverse axioms and scalar/module foundations;',
         'includes reduction of legacy compatibility, supported completeness and scalar/module foundations;')], radial_text)

    summary = {'status': 'passed', 'time_utc': now(), 'report_sha256': report_sha,
        'source_sha256': current, 'source_files': len(current), **counts,
        'foundation_modules': len(c['foundation']['module_counts']),
        'foundation_declarations': c['foundation']['declaration_count'],
        'foundation_theorems': c['foundation']['theorem_count'],
        'empty_axiom_soundness_declarations': 19, 'empty_axiom_inverse_declarations': 60,
        'empty_axiom_direct_witness_declarations': 10, 'legacy_witness_declarations': 2,
        'encoded_sound_axioms': [], 'radial_owned_declarations': 75, 'radial_owned_theorems': 64,
        'preserved_formula_public_types': 20, 'preserved_witness_public_types': 5,
        'historical_consumer_owned_type_preservation': 436,
        'ledger_whole': 30, 'ledger_components': 127, 'checked_corrections': 2,
        'staged_total': len(stages), 'staged_integrated': len(stages), 'pending_staged': 0,
        'main_linked_manifests': len(linked), 'linked_manifests': linked,
        'original_snapshot_unchanged': True, 'copied_Drk_unchanged': True,
        'preserved_artifacts_checked': c['preserved_artifacts_checked'],
        'source_ledger_report_sha256': sha(V / 'source-ledger-audit.json'),
        'foundation_report_sha256': sha(V / 'foundation-core-audit.json'),
        'finalizer_sha256': sha(Path(__file__)), 'common_guards_sha256': sha(D / 'checkpoint_common.py'),
        'input_pins_sha256': sha(D / 'checkpoint-inputs.json'),
        'goal_status': 'active',
        'scope': 'Complete direct numeric soundness, full formula/proof-tree/list inverses and the structural check interfaces have empty declared-axiom closures. Legacy interfaces retain their full types and measured axioms. Radial moment/geodesic source correspondence is checked with its normalization and physical domains; supported completeness, scalar/module foundations and whole-geometric internal certification remain open.'}
    changes[R / RECONCILIATION] = dump(summary)
    summary['documentation_sha256'] = {name: __import__('hashlib').sha256(changes[R / name].encode()).hexdigest() for name in PINS['documentation_sha256']}
    changes[R / RECONCILIATION] = dump(summary)
    # Every guard and every intended document replacement has completed before writing.
    for path, text in changes.items():
        if args.apply:
            path.write_text(text)
    print(dump({'applied': args.apply, 'files': len(changes), 'summary': summary}))


if __name__ == '__main__':
    main()
