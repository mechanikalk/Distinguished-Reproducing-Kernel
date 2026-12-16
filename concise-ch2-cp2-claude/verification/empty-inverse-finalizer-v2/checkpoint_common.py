"""Read-only guards shared by the empty-inverse/witness/radial finalizers.

These guards validate a fresh main audit; they do not replace Lean compilation,
the exhaustive axiom collector, or mathematical source-correspondence review.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
V = R / 'verification'
D = Path(__file__).resolve().parent
PINS = json.loads((D / 'checkpoint-inputs.json').read_text())
RECONCILIATION = 'verification/integration-empty-inverse-witness-radial-reconciliation.json'
FRESHNESS = 'verification/integration-empty-inverse-witness-radial-final-freshness.json'
STANDARD = {'propext', 'Quot.sound', 'Classical.choice'}
NEW_PATHS = {
    'integration-empty-formula-inverse.json': ['Concise/ConstructiveFormulaRoundtrip.lean'],
    'integration-direct-witness.json': ['Concise/ConstructiveWitness.lean'],
    'integration-radial-moment.json': ['Concise/RadialMoment.lean'],
}


def need(condition, label):
    if not condition:
        raise RuntimeError(label)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def read(path):
    return json.loads(Path(path).read_text())


def dump(value):
    return json.dumps(value, indent=2) + '\n'


def now():
    return datetime.now(timezone.utc).isoformat()


def rooted(path):
    p = R / path
    need(p.resolve().is_relative_to(R.resolve()), 'Evidence path escapes separate copy: ' + str(path))
    return p


def immutable_evidence():
    """Verify the new relocation inventories and earlier preservation manifests."""
    checked = set()
    for name, digest in PINS['immutable_relocations'].items():
        p = rooted(name)
        need(sha(p) == digest, 'Changed relocation manifest: ' + name)
        data = read(p)
        if isinstance(data, list):
            entries = data
        elif isinstance(data, dict) and 'files' in data:
            need(isinstance(data['files'], list), 'Malformed files relocation inventory: ' + name)
            entries = data['files']
        else:
            need(name == 'verification/roundtrip-reduction-checkpoint/relocation.json',
                 'Unknown relocation inventory schema: ' + name)
            need(isinstance(data, dict) and bool(data), 'Malformed legacy relocation dictionary')
            need(all(isinstance(source, str) and Path(source).is_absolute()
                     and isinstance(entry, dict) and set(entry) == {'path', 'sha256'}
                     for source, entry in data.items()), 'Malformed legacy relocation entry')
            entries = list(data.values())
        for e in entries:
            need(isinstance(e, dict) and isinstance(e.get('path'), str)
                 and isinstance(e.get('sha256'), str), 'Malformed relocation file record: ' + name)
            need(sha(rooted(e['path'])) == e['sha256'], 'Changed immutable evidence: ' + e['path'])
            checked.add(e['path'])
    for p in V.glob('*-preserved-artifacts.json'):
        data = read(p)
        if not isinstance(data, dict):
            continue
        for e in data.values():
            if isinstance(e, dict) and 'path' in e and 'sha256' in e:
                need(sha(rooted(e['path'])) == e['sha256'], 'Changed historical evidence: ' + e['path'])
                checked.add(e['path'])
    return len(checked)


def context():
    """Require the completed new audit, unchanged inputs and completed radial mapping."""
    rp = V / 'concise-audit.json'
    report, foundation = read(rp), read(V / 'foundation-core-audit.json')
    need(report['status'] == foundation['status'] == 'passed', 'Main/core audit is not passed')
    current = {str(p.relative_to(R)): sha(p) for p in
               [R / 'Concise.lean', *sorted((R / 'Concise').rglob('*.lean'))]}
    need(len(current) == 97 and current == report['source_sha256'], 'Main source inventory is stale or not the 97-file checkpoint')
    need(sha(rp) != PINS['baseline_main_report_sha256'], 'Predecessor report cannot finalize this checkpoint')
    need(sha(R / 'scripts/check_concise.py') == report['audit_script_sha256'] == PINS['checker_sha256'], 'Audit checker differs from reviewed checkpoint')
    need(all(sha(rooted(p)) == h for p, h in report['audit_helpers_sha256'].items()), 'Stale audit helper')
    need(all(current[p] == h for p, h in PINS['source_pins'].items()), 'Canonical source differs from reviewed candidate')
    need(report['original_snapshot']['unchanged'] and report['copied_drk_snapshot']['unchanged'], 'Snapshot report failed')
    snap = read(R / 'provenance/source-snapshot.json')
    orig = Path(snap['source'])
    for name, digest in snap['files'].items():
        p = orig / name
        need(p.is_file() and not p.is_symlink() and sha(p) == digest, 'Original snapshot changed: ' + name)
    copied = {p: h for p, h in snap['files'].items() if p == 'Drk.lean' or p.startswith('Drk/')}
    for name, digest in copied.items():
        p = rooted(name)
        need(not p.is_symlink() and sha(p) == digest, 'Copied Drk changed: ' + name)
    deps = read(V / 'concise-dependencies.json')
    need(all(sha(rooted(p)) == h for p, h in deps['reachable_source_sha256'].items()), 'Reachable source dependency changed')
    need((foundation['declaration_count'], foundation['theorem_count'], len(foundation['module_counts'])) == (549, 186, 11), 'Independent core census changed')
    need(not foundation['axiom_union'], 'Core contains an axiom')
    need(all(current[p] == h for p, h in foundation['source_sha256'].items()), 'Core source audit stale')
    raw = read(V / 'concise-dependencies-raw.json')
    need(len({x['name'] for x in raw}) == len(raw), 'Duplicate dependency declarations')
    by_name = {x['name']: x for x in raw}
    owned = [x for x in raw if x['module'].startswith('Concise.') or x['module'] == 'Concise']
    need(len(owned) == report['owned_declaration_audit']['declaration_count'] and sum(x['kind'] == 'theorem' for x in owned) == report['owned_declaration_audit']['theorem_count'], 'Main report/raw ownership mismatch')
    need(all(x['axioms_audited'] for x in owned), 'A main owned declaration lacks an axiom audit')
    need(deps['summary'] == report['dependency_summary'] and set(deps['roots']) == {x['name'] for x in owned}, 'Dependency report/raw/root census mismatch')
    main_core = {x['name']: x for x in raw if x['module'] in foundation['module_counts']}
    independent_core = {x['name']: x for x in read(V / 'foundation-core-axioms.json')}
    need(main_core.keys() == independent_core.keys() and len(main_core) == 549, 'Independent/main core census mismatch')
    need(all(main_core[n]['kind'] == independent_core[n]['kind'] and main_core[n]['axioms'] == independent_core[n]['axioms'] == [] for n in main_core), 'Independent/main core axiom mismatch')
    expected = {'Concise.ConstructiveSoundness': (19, 19),
                'Concise.ConstructiveFormulaRoundtrip': (60, 58),
                'Concise.ConstructiveWitness': (12, 12),
                'Concise.ConstructiveCertifiedSoundness': (2, 2),
                'Concise.RadialMoment': (75, 64)}
    modules = {}
    for module, counts in expected.items():
        rows = [x for x in raw if x['module'] == module]
        need((len(rows), sum(x['kind'] == 'theorem' for x in rows)) == counts, 'Unexpected ownership census: ' + module)
        need(all(x['axioms_audited'] for x in rows), 'Unaudited owned declaration: ' + module)
        modules[module] = rows
    for module in ('Concise.ConstructiveSoundness', 'Concise.ConstructiveFormulaRoundtrip'):
        need(all(x['axioms'] == [] for x in modules[module]), 'Nonempty direct soundness/inverse axiom closure')
    legacy = {'Concise.ConstructiveWitness.accepted_encoded', 'Concise.ConstructiveWitness.legacy_accepts_encoded'}
    for x in modules['Concise.ConstructiveWitness']:
        need((set(x['axioms']) == STANDARD if x['name'] in legacy else x['axioms'] == []), 'Wrong witness axiom boundary: ' + x['name'])
    need(by_name['Concise.ConstructiveCertifiedSoundness.encoded_sound']['axioms'] == [], 'Designated-formula soundness is not empty-axiom')
    need(set(by_name['Concise.ConstructiveCertifiedSoundness.legacy_checked_sound']['axioms']) == STANDARD, 'Legacy soundness interface closure changed')
    radial_frozen = {x['name']: x for x in read(V / 'radial-moment-checkpoint/owned-axioms.json')}
    need(set(radial_frozen) == {x['name'] for x in modules['Concise.RadialMoment']}, 'Radial ownership differs from preserved audit')
    need(all(x['kind'] == radial_frozen[x['name']]['kind'] and set(x['axioms']) == set(radial_frozen[x['name']]['axioms']) for x in modules['Concise.RadialMoment']), 'Radial per-declaration axioms differ from preserved audit')
    need(set().union(*(set(x['axioms']) for x in modules['Concise.RadialMoment'])) == STANDARD, 'Radial aggregate axiom scope changed')
    numeric = report['numeric_soundness_audit']
    need((numeric['soundness_routes'], numeric['formula_inverse_routes'], numeric['interface_routes'], numeric['consumer_routes']) == (5, 7, 2, 12), 'Numeric route scope incomplete')
    need(len(numeric['routes']) == sum(numeric[k] for k in ('soundness_routes', 'formula_inverse_routes', 'interface_routes', 'consumer_routes')), 'Numeric route census mismatch')
    for module in ('Concise.ConstructiveSoundness', 'Concise.ConstructiveFormulaRoundtrip'):
        need(numeric['owned_modules'][module]['declaration_count'] == len(modules[module]) and numeric['owned_modules'][module]['axiom_union'] == [], 'Numeric exhaustive owned gate mismatch')
    witness = report['witness_implementation_audit']
    need(witness['owned_declaration_count'] == 12 and len(witness['direct_proofs']) == 10, 'Direct witness scope incomplete')
    need(set(witness['direct_proofs']) == {x['name'] for x in modules['Concise.ConstructiveWitness']} - legacy, 'Direct witness roots incomplete')
    need(all(x['axioms'] == [] for x in witness['direct_proofs'].values()), 'Direct witness gate contains axioms')
    need(set(witness['legacy_interface_axioms']) == legacy and all(set(a) == STANDARD for a in witness['legacy_interface_axioms'].values()), 'Legacy witness gate mismatch')
    need(all(x['axioms'] == [] for x in witness['code_definitions'].values()), 'Witness code generator has axioms')
    need(all(x['axioms'] == [] for x in report['checker_replacement_audit']['executables'].values()), 'Executable checker has axioms')
    ledger_path = R / 'provenance/compact-dual-source-ledger.json'
    ledger, sa = read(ledger_path), read(V / 'source-ledger-audit.json')
    need(sa['status'] == 'passed' and sa['ledger_sha256'] == sha(ledger_path) and sa['concise_audit_sha256'] == sha(rp), 'Source-ledger audit is stale or incomplete')
    need(sa['audit_script_sha256'] == sha(R / 'scripts/check_source_ledger.py'), 'Source-ledger checker changed')
    need((sa['whole_assertions_proved'], sa['checked_component_records'], sa['checked_correction_records']) == (30, 127, 2), 'Expected radial whole/component/correction count missing')
    whole = [e for e in ledger['environments'] if e['concise_status'] == 'proved-in-concise']
    components = sum(c.get('status') == 'proved-in-concise' for e in ledger['environments'] for c in e['covered_components'])
    need(len(whole) == 30 and components == 127, 'Ledger census mismatch')
    by_id = {e['id']: e for e in ledger['environments']}
    radial = by_id['CDI:signed-moment-map-packets:corollary:radial-moment-forms']
    need(radial['concise_status'] == 'proved-in-concise' and len(radial['covered_components']) == 3, 'Radial mapping does not contain the exact three components')
    need(radial['correspondence']['internal_solution_membership']['status'] == 'not-certified', 'Radial whole was wrongly internally certified')
    ham = by_id['CDI:signed-moment-map-packets:proposition:hamiltonian-identity']
    need(ham['concise_status'] == 'open-to-map' and ham['covered_components'] == [], 'Hamiltonian correction silently promoted whole assertion')
    stages = read(V / 'staged-drafts.json')
    need(len(stages) == 73 and len({e['path'] for e in stages}) == 73, 'Staging census mismatch')
    need(all(sha(rooted(e['path'])) == e['sha256'] for e in stages), 'Frozen staging source changed')
    preserved_count = immutable_evidence()
    counts = {'public_theorems': report['theorem_count'],
              'owned_declarations': report['owned_declaration_audit']['declaration_count'],
              'owned_theorems': report['owned_declaration_audit']['theorem_count'],
              'certificate_routes': len(report['certificate_route_audit']),
              'construction_routes': len(report['geometric_construction_audit']['routes']),
              'checker_executables': len(report['checker_replacement_audit']['executables']),
              'checker_equivalences': len(report['checker_replacement_audit']['equivalences']),
              'membership_definitions': len(report['membership_implementation_audit']['definitions']),
              'membership_equivalences': len(report['membership_implementation_audit']['equivalences']),
              'witness_codes': len(witness['code_definitions']),
              'witness_equivalences': len(witness['equivalences']),
              'witness_consumers': len(witness['witness_consumers']),
              'direct_witness_routes': len(witness['direct_proofs']),
              'numeric_soundness_routes': len(numeric['routes'])}
    return {'report': report, 'report_sha256': sha(rp), 'current': current,
            'foundation': foundation, 'source_ledger_audit': sa, 'stages': stages,
            'counts': counts, 'preserved_artifacts_checked': preserved_count,
            'original_snapshot_files': len(snap['files']), 'copied_Drk_files': len(copied)}
