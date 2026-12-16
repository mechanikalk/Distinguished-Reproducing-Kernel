"""Read-only freshness and scope guards for this exact integration checkpoint."""
from pathlib import Path
from datetime import datetime, timezone
from collections import Counter
import hashlib
import importlib.util
import json
from copy import deepcopy
from metadata_snapshot import check_original_snapshot, check_metadata_review, check_metadata_adjustment

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
V = R / 'verification'
D = Path(__file__).resolve().parent
B = V / 'calibration-bisector-baseline'
RECONCILIATION = 'verification/integration-calibration-bisector-reconciliation.json'
FRESHNESS = 'verification/integration-calibration-bisector-final-freshness.json'
STANDARD = {'Classical.choice', 'Quot.sound', 'propext'}
NEW_PATHS = {
    'integration-projective-frame-calibration.json': ['Concise/ProjectiveFrameCalibration.lean'],
    'integration-bisector-readouts.json': ['Concise/BisectorReadouts.lean', 'Concise/PairingPreservingMaps.lean'],
    'integration-constructive-scope-completeness.json': ['Concise/ConstructiveScopeCompleteness.lean',
        'Concise/ConstructiveScopeLegacy.lean', 'Concise/ConstructiveCompleteness.lean'],
}
NEW_SOURCES = {p for paths in NEW_PATHS.values() for p in paths} - {'Concise/ConstructiveCompleteness.lean'}
CHANGED_MODULE = 'Concise/ConstructiveCompleteness.lean'
CHANGED_ENDPOINT = 'Concise.ConstructiveCompleteness.traceSupported_complete'
CHANGED_TOPS = {'integration-empty-completeness-children.json', 'integration-structural-completeness.json'}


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
    need(p.resolve().is_relative_to(R.resolve()), 'Path escapes separate copy: ' + str(path))
    return p


def get_field(data, keys):
    for key in keys:
        data = data[key]
    return data


def without_refresh(value):
    if isinstance(value, dict):
        return {k: without_refresh(v) for k, v in value.items()
                if k not in {'verification_report_sha256', 'verification_audit_started_utc'}}
    if isinstance(value, list):
        return [without_refresh(v) for v in value]
    return value


def immutable_evidence(pins):
    checked = set()
    for name, digest in pins['immutable_relocations'].items():
        p = rooted(name)
        need(sha(p) == digest, 'Relocation changed: ' + name)
        data = read(p)
        entries = data if isinstance(data, list) else data['files']
        need(isinstance(entries, list), 'Unexpected relocation schema')
        for row in entries:
            need(sha(rooted(row['path'])) == row['sha256'], 'Preserved artifact changed: ' + row['path'])
            checked.add(row['path'])
    for record in pins['extra_immutable_files']:
        need(sha(rooted(record['path'])) == record['sha256'], 'Extra immutable evidence changed')
        checked.add(record['path'])
    return len(checked)


def context():
    pins = read(D / 'checkpoint-inputs.json')
    need(pins.get('ready') is True and pins.get('pending') == [], 'Finalization inputs not frozen')
    need(sha(B / 'manifest.json') == pins['baseline_manifest_sha256'] ==
         '34e40a88b262119cd767033d69539ce783ddca9ef922ddd39b3970795c80db18', 'Baseline manifest changed')
    baseline_manifest = read(B / 'manifest.json')
    for p, digest in baseline_manifest['files'].items():
        need(sha(B / p) == digest, 'Immutable baseline file changed: ' + p)
    baseline = read(B / 'verification/concise-audit.json')
    rp = V / 'concise-audit.json'
    report = read(rp)
    report_hash = sha(rp)
    need(report_hash == pins['main_report_sha256'] and report_hash != baseline_manifest['main_report_sha256'],
         'Main report is stale or differs from final pins')
    need(report['status'] == 'passed' and report['root'] == str(R), 'Full main audit not passed')
    need(set(report['axiom_union']) == STANDARD and
         set(report['owned_declaration_audit']['axiom_union']) == STANDARD, 'Main axiom boundary changed')
    need(report['import_report']['zfc_modules'] == [], 'No-ZFC-module inventory changed')
    current = {str(p.relative_to(R)): sha(p)
        for p in [R / 'Concise.lean', *sorted((R / 'Concise').rglob('*.lean'))]}
    need(len(current) == 111 and current == report['source_sha256'], 'Main111 source set stale')
    old_sources = baseline['source_sha256']
    need(set(current) - set(old_sources) == NEW_SOURCES and set(old_sources) <= set(current), 'Wrong new source cohort')
    need({p for p, h in old_sources.items() if current[p] != h} == {'Concise.lean', CHANGED_MODULE},
         'Unexpected predecessor source edit')
    need(all(current[p] == h for p, h in pins['source_pins'].items()), 'Reviewed candidate source changed')
    need(set(pins['source_pins']) == NEW_SOURCES | {CHANGED_MODULE}, 'Candidate source pins incomplete')
    need(sha(R / 'scripts/check_concise.py') == report['audit_script_sha256'] == pins['checker_sha256'],
         'Main checker changed')
    need(report['audit_helpers_sha256'] == pins['audit_helpers_sha256'], 'Reviewed audit-helper set changed')
    for p, digest in report['audit_helpers_sha256'].items():
        need(sha(rooted(p)) == digest, 'Main audit helper changed: ' + p)
    # The helper is intentionally newer than the baseline: its unchanged full
    # collector now additionally checks two statement-only axiom closures.
    snapshot_observation = check_original_snapshot(report, R)
    check_metadata_review(R, D, pins['metadata_aware_review'])
    metadata_record = check_metadata_adjustment(report, R, pins['snapshot_metadata_adjustment'], current)
    foundation_path = V / 'foundation-core-audit.json'
    need(sha(foundation_path) == baseline_manifest['files']['verification/foundation-core-audit.json'],
         'Independent foundation report changed')
    foundation = read(foundation_path)
    need(foundation['status'] == 'passed' and not foundation['axiom_union'] and
         (foundation['declaration_count'], foundation['theorem_count'], len(foundation['module_counts'])) == (549, 186, 11),
         'Independent foundation boundary differs')
    need(all(current[p] == h for p, h in foundation['source_sha256'].items()), 'Foundation source audit stale')
    application_pin = pins['application_result']
    need(sha(rooted(application_pin['path'])) == application_pin['sha256'], 'Reviewed application result changed')
    application = read(rooted(application_pin['path']))
    need(application['source_sha256'] == current and application['stages'] == 90,
         'Application result does not describe this source/stage cohort')
    need(application['checker_sha256'] == metadata_record['old_checker_sha256'],
         'Historical application checker does not precede the metadata-only adjustment')
    dependencies = read(R / report['dependency_report'])
    need(all(sha(rooted(p)) == h for p, h in dependencies['reachable_source_sha256'].items()),
         'Reachable source dependency changed')
    raw = read(V / 'concise-dependencies-raw.json')
    by_name = {row['name']: row for row in raw}
    need(len(by_name) == len(raw), 'Duplicate raw declaration')
    own = lambda row: row['module'] == 'Concise' or row['module'].startswith('Concise.')
    owned = {n: row for n, row in by_name.items() if own(row)}
    need(all(row['axioms_audited'] for row in owned.values()), 'Owned declaration missing axiom audit')
    need(len(owned) == report['owned_declaration_audit']['declaration_count'] and
         sum(row['kind'] == 'theorem' for row in owned.values()) == report['owned_declaration_audit']['theorem_count'],
         'Raw/main ownership totals disagree')
    old_raw = read(B / 'verification/concise-dependencies-raw.json')
    old_owned = {row['name']: row for row in old_raw if own(row)}
    for name, old in old_owned.items():
        need(name in owned, 'Predecessor owned declaration disappeared: ' + name)
        if name == CHANGED_ENDPOINT:
            for key in old:
                if key != 'body_references':
                    need(owned[name][key] == old[key], 'Changed public endpoint contract outside body: ' + key)
        else:
            need(owned[name] == old, 'Unexpected old compiled declaration change: ' + name)
    new_owned = {}
    matches = {}
    for module, contract in pins['new_owned_contracts'].items():
        actual = {n: row for n, row in owned.items() if row['module'] == module}
        need(actual.keys() == contract.keys(), 'New module ownership differs: ' + module)
        for n, expected in contract.items():
            need(actual[n]['kind'] == expected['kind'] and sorted(actual[n]['axioms']) == expected['axioms'],
                 'New owned kind/axioms differ: ' + n)
        new_owned.update(actual)
        matches[module] = {'declaration_count': len(actual),
            'theorem_count': sum(row['kind'] == 'theorem' for row in actual.values())}
    need(set(owned) == set(old_owned) | set(new_owned) and not set(old_owned) & set(new_owned), 'Unexpected owned delta')
    need(len(new_owned) == 152, 'Expected five-module152 declaration delta differs')
    replacement = pins['proof_replacement']
    need(sha(rooted(replacement['path'])) == replacement['sha256'], 'Proof replacement evidence changed')
    replacement_data = read(rooted(replacement['path']))
    need(replacement_data['status'] == 'passed-public-completeness-route-replacement-candidate',
         'Replacement candidate audit not passed')
    need(replacement_data['source'] == {'path': CHANGED_MODULE, 'sha256': current[CHANGED_MODULE],
         'baseline_sha256': old_sources[CHANGED_MODULE]}, 'Replacement exact source pins differ')
    need(replacement_data['preservation'] == {
        'declarations': 28, 'completeness_owned': 10, 'membership_owned': 18,
        'all_raw_types_universes_kinds_metadata': True,
        'only_changed_body': CHANGED_ENDPOINT, 'other27_bodies_normalized_equal': True},
         'Replacement preservation of all28 declarations incomplete')
    need(replacement_data['axioms'] == {'all28_builtin_memo_equal': True,
         'all28_original_axiom_sets_preserved': True}, 'Replacement axiom evidence incomplete')
    need(replacement_data['full_routes'] == {'count': 7, 'canonical_roots': 4,
         'replacement_and_actual_membership_roots': 3, 'file': 'routes.json'},
         'Replacement actual-membership route scope differs')
    replacement_dir = rooted(replacement['path']).parent
    for path, digest in replacement_data['files'].items():
        need(sha(replacement_dir / path) == digest, 'Replacement artifact changed: ' + path)
    expected_preserved = {name: row for name, row in old_owned.items()
        if row['module'] in {'Concise.ConstructiveCompleteness', 'Concise.SolutionMembership'}}
    need(len(expected_preserved) == 28, 'Baseline completeness/membership owned inventory differs')
    preservation = read(replacement_dir / 'preservation.json')
    preserved_rows = {row['name']: row for row in preservation['rows']}
    need(preservation['status'] == 'passed' and preservation['owned_count'] == 28 and
         len(preservation['rows']) == len(preserved_rows) == 28 and preserved_rows.keys() == expected_preserved.keys(),
         'Exact28 declaration preservation rows incomplete')
    for name, row in preserved_rows.items():
        need(all(row[key] is True for key in ['universes_equal', 'raw_type_equal', 'metadata_equal', 'kind_equal']),
             'Raw statement/universe/kind/metadata preservation failed: ' + name)
        need(row['intentional_body_change'] == (name == CHANGED_ENDPOINT) and
             row['normalized_body_equal'] == (name != CHANGED_ENDPOINT), 'Unexpected replaced/preserved body: ' + name)
    replacement_axioms = read(replacement_dir / 'owned-audit.json')
    axiom_rows = {row['name']: row for row in replacement_axioms['rows']}
    need(replacement_axioms['status'] == 'passed' and replacement_axioms['owned_count'] == 28 and
         replacement_axioms['all_original_axiom_sets_preserved'] is True and
         replacement_axioms['all_builtin_memo_equal'] is True and
         len(replacement_axioms['rows']) == len(axiom_rows) == 28 and axiom_rows.keys() == expected_preserved.keys(),
         'Exact28 builtin/memo declaration axiom audit incomplete')
    for name, row in axiom_rows.items():
        before = expected_preserved[name]
        need(row['module'] == before['module'] and row['kind'] == before['kind'] and
             sorted(row['axioms']) == sorted(before['axioms']) == sorted(owned[name]['axioms']),
             'Preserved declaration axioms or owner/kind differ: ' + name)
    for rule in replacement.get('field_checks', []):
        need(get_field(replacement_data, rule['keys']) == rule['value'], 'Proof replacement field differs')
    # Re-evaluate the actual reviewed audit gates on the exact fresh raw graph.
    # No invented axiom flags or surrogate declaration kinds are inserted.
    script = R / 'scripts/check_concise.py'
    spec = importlib.util.spec_from_file_location('current_concise_finalization', script)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    results = {}
    for key in ['certificate_route_audit', 'geometric_construction_audit', 'checker_replacement_audit',
                'membership_implementation_audit', 'witness_implementation_audit', 'numeric_soundness_audit',
                'structural_solution_audit']:
        results[key] = getattr(module, key)(raw)
        need(results[key] == report[key], 'Fresh audit graph result differs: ' + key)
    construction = results['geometric_construction_audit']
    for key in ['domain_frame_audit', 'scope_frame_bisector_audit']:
        results[key] = getattr(module, key)(raw, construction)
        need(results[key] == report[key], 'Fresh audit graph result differs: ' + key)
    type_boundary = read(V / 'concise-completeness-type-axioms.json')
    need(sha(V / 'concise-completeness-type-axioms.json') == pins['type_boundary_sha256'],
         'Statement-only axiom evidence changed')
    new_audit = module.calibration_bisector_audit(raw, construction, type_boundary)
    need(new_audit == report['calibration_bisector_audit'], 'New audited scope differs')
    need(new_audit['route_counts'] == pins['new_route_counts'], 'New route partition differs')
    need(new_audit['direct_completeness_owned_exclusions']['declarations_checked'] == 93,
         'Direct completeness exclusion scope incomplete')
    need({row['name']: sorted(row['builtin_axioms']) for row in type_boundary['rows']} == {
        'Concise.ConstructiveScope.complete': [],
        CHANGED_ENDPOINT: ['Classical.choice', 'Quot.sound', 'propext']}, 'Statement-only axiom boundary differs')
    # Stronger route now uses the new proof and excludes the replaced derivation.
    selected = results['structural_solution_audit']['routes'][CHANGED_ENDPOINT]
    need('Concise.ConstructiveScope.complete' in selected['required_present'] and
         'Concise.ConstructiveCompleteness.traceSupported_derivation' in selected['forbidden_absent'],
         'Existing completeness endpoint did not switch to the direct proof')
    for key in ['checker_replacement_audit', 'membership_implementation_audit',
                'domain_frame_audit', 'scope_frame_bisector_audit']:
        need(report[key] == baseline[key], 'Unchanged audit contract/result changed: ' + key)
    need(len(results['certificate_route_audit']) == 122 and len(construction['routes']) == 231,
         'Certificate/construction route scope differs')
    need(len(results['structural_solution_audit']['routes']) == 17, 'Structural route count changed')
    lp = R / 'provenance/compact-dual-source-ledger.json'
    ledger = read(lp)
    source_audit = read(V / 'source-ledger-audit.json')
    need(source_audit['status'] == 'passed' and source_audit['ledger_sha256'] == sha(lp) and
         source_audit['concise_audit_sha256'] == report_hash, 'Source-ledger audit stale')
    need(source_audit['audit_script_sha256'] == sha(R / 'scripts/check_source_ledger.py') ==
         baseline_manifest['files']['scripts/check_source_ledger.py'], 'Source checker changed')
    need((source_audit['whole_assertions_proved'], source_audit['checked_component_records'],
          source_audit['checked_correction_records']) == (35, 136, 3), 'Expected source mapping totals missing')
    need(source_audit['whole_assertions_proved_by_source'] == {'CDI': 33, 'FPL': 2}, 'Per-source totals differ')
    by_id = {e['id']: e for e in ledger['environments']}
    previous_ledger = read(B / 'provenance/compact-dual-source-ledger.json')
    previous_rows = {e['id']: e for e in previous_ledger['environments']}
    restored_ledger = deepcopy(ledger)
    for suffix, endpoint in [('bisector-as-equal-pair-modulus', 'polynomial_zero_iff_pairEta'),
                             ('unitary-covariance', 'bisector_pairing_preserving_image')]:
        source_id = 'CDI:signed-polarity-and-bisectors:proposition:' + suffix
        row = by_id[source_id]
        need(row['concise_status'] == 'proved-in-concise' and len(row['covered_components']) == 1,
             'New whole mapping incomplete')
        need(row['correspondence']['declaration'] == 'Concise.BisectorReadouts.' + endpoint,
             'Wrong whole-source endpoint')
        for item in [row['correspondence'], *row['covered_components']]:
            internal = item['internal_solution_membership']
            need(internal['status'] == 'not-certified' and internal['formula'] is None and internal['certificate'] is None,
                 'Whole internal certification overstated')
        restored_ledger['environments'][next(i for i, e in enumerate(ledger['environments'])
                                            if e['id'] == source_id)] = deepcopy(previous_rows[source_id])
    need(without_refresh(restored_ledger) == without_refresh(previous_ledger),
         'Ledger semantic/status change outside two new correspondences and report-only refresh')
    need(len(ledger['environments']) == 305 and len(ledger['unnumbered_assertions']) == 390, 'Manuscript inventory changed')
    for source, asserted, proved in [('CDI', 194, 33), ('FPL', 4, 2)]:
        rows = [e for e in ledger['environments'] if e['source'] == source and e['kind'] != 'definition']
        need(len(rows) == asserted and sum(e['concise_status'] == 'proved-in-concise' for e in rows) == proved,
             'Per-manuscript asserted-environment scope differs')
    stages = read(V / 'staged-drafts.json')
    need(len(stages) == len({e['path'] for e in stages}) == application['stages'], 'Staging scope differs')
    for row in stages:
        need(sha(rooted(row['path'])) == row['sha256'], 'Frozen staged source changed')
    old_stages = read(B / 'verification/staged-drafts.json')
    current_stages = {e['path']: e for e in stages}
    need(len(old_stages) == 84 and all(e['path'] in current_stages for e in old_stages), 'Predecessor stage missing')
    preserved_count = immutable_evidence(pins)
    counts = {'public_theorems': report['theorem_count'],
        'owned_declarations': report['owned_declaration_audit']['declaration_count'],
        'owned_theorems': report['owned_declaration_audit']['theorem_count'],
        'certificate_routes': len(results['certificate_route_audit']),
        'construction_routes': len(construction['routes']),
        'checker_executables': len(results['checker_replacement_audit']['executables']),
        'checker_equivalences': len(results['checker_replacement_audit']['equivalences']),
        'membership_definitions': len(results['membership_implementation_audit']['definitions']),
        'membership_equivalences': len(results['membership_implementation_audit']['equivalences']),
        'witness_codes': len(results['witness_implementation_audit']['code_definitions']),
        'witness_equivalences': len(results['witness_implementation_audit']['equivalences']),
        'witness_consumers': len(results['witness_implementation_audit']['witness_consumers']),
        'direct_witness_routes': len(results['witness_implementation_audit']['direct_proofs']),
        'numeric_soundness_routes': len(results['numeric_soundness_audit']['routes']),
        'structural_membership_routes': len(results['structural_solution_audit']['routes']),
        'domain_frame_routes': len(results['domain_frame_audit']['routes']),
        'scope_frame_bisector_routes': len(results['scope_frame_bisector_audit']['routes']),
        'calibration_bisector_routes': len(new_audit['routes'])}
    need(sha(rp) == report_hash and all(sha(rooted(p)) == h for p, h in current.items()),
         'Source/report changed during finalization review')
    return {'pins': pins, 'report': report, 'baseline_report': baseline, 'baseline_manifest': baseline_manifest,
        'report_sha256': report_hash, 'current': current, 'foundation': foundation,
        'source_ledger_audit': source_audit, 'stages': stages, 'old_stages': old_stages,
        'staged_count': len(stages), 'counts': counts, 'private_owned_matches': matches, 'application': application,
        'preserved_artifacts_checked': preserved_count, 'type_boundary': type_boundary,
        'original_snapshot': snapshot_observation['raw'],
        'original_snapshot_classification': snapshot_observation['classification'],
        'snapshot_metadata_adjustment': pins['snapshot_metadata_adjustment']}
