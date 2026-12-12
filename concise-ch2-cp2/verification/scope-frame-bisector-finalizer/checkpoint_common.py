"""Read-only guards shared by the scope/frame-extension/bisector finalizers.

These guards validate a fresh main audit; they do not replace Lean compilation,
the exhaustive axiom collector, or mathematical source-correspondence review.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
from collections import Counter

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
V = R / 'verification'
D = Path(__file__).resolve().parent
PINS = json.loads((D / 'checkpoint-inputs.json').read_text())
RECONCILIATION = 'verification/integration-scope-frame-bisector-reconciliation.json'
FRESHNESS = 'verification/integration-scope-frame-bisector-final-freshness.json'
STANDARD = {'propext', 'Quot.sound', 'Classical.choice'}
NEW_PATHS = {'integration-constructive-scope.json': ['Concise/ConstructiveScope.lean', 'Concise/ConstructiveScopeBridge.lean'], 'integration-frame-completion-extension.json': ['Concise/FrameCompletionExtension.lean'], 'integration-bisector-descent.json': ['Concise/BisectorDescent.lean']}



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
    """Require the completed new audit, unchanged inputs and completed one-whole/one-component bisector mapping."""
    need(PINS.get('ready') is True, 'Final checker and preservation pins are not frozen')
    need(sha(rooted(PINS['baseline_manifest_path'])) == PINS['baseline_manifest_sha256'], 'Preserved baseline manifest changed')
    rp = V / 'concise-audit.json'
    report, foundation = read(rp), read(V / 'foundation-core-audit.json')
    need(report['status'] == foundation['status'] == 'passed' and report['root'] == str(R), 'Main/core audit is not passed in this copy')
    need(set(report['axiom_union']) <= STANDARD and set(report['owned_declaration_audit']['axiom_union']) <= STANDARD, 'Unexpected main axiom')
    need(report['import_report']['zfc_modules'] == [], 'Documentation no-ZFC-import scope changed')
    current = {str(p.relative_to(R)): sha(p) for p in
               [R / 'Concise.lean', *sorted((R / 'Concise').rglob('*.lean'))]}
    need(len(current) == 106 and current == report['source_sha256'], 'Main source inventory is stale or not the 106-file checkpoint')
    need(sha(rp) != PINS['baseline_main_report_sha256'], 'Predecessor report cannot finalize this checkpoint')
    need(sha(R / 'scripts/check_concise.py') == report['audit_script_sha256'] == PINS['checker_sha256'], 'Audit checker differs from reviewed checkpoint')
    need(all(sha(rooted(p)) == h for p, h in report['audit_helpers_sha256'].items()), 'Stale audit helper')
    need(all(current[p] == h for p, h in PINS['source_pins'].items()), 'Canonical source differs from reviewed candidate')
    baseline = PINS['baseline_source_sha256']
    need(set(baseline) <= set(current), 'A predecessor source disappeared')
    need(set(current) - set(baseline) == {'Concise/ConstructiveScope.lean', 'Concise/ConstructiveScopeBridge.lean', 'Concise/FrameCompletionExtension.lean', 'Concise/BisectorDescent.lean'}, 'Unexpected new source cohort')
    changed = {p for p, h in baseline.items() if current[p] != h}
    need(changed == {'Concise.lean'}, 'Unexpected predecessor source edits')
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
    need((len(snap['files']), len(copied)) == (1830, 461), 'Original/copied snapshot inventory changed')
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
    need(sa['audit_script_sha256'] == sha(R / 'scripts/check_source_ledger.py') == PINS['source_checker_sha256'], 'Source-ledger checker changed')
    need((sa['whole_assertions_proved'], sa['checked_component_records'], sa['checked_correction_records']) == (33, 134, 3), 'Expected bisector whole/component count missing')
    whole = [e for e in ledger['environments'] if e['concise_status'] == 'proved-in-concise']
    components = sum(c.get('status') == 'proved-in-concise' for e in ledger['environments'] for c in e['covered_components'])
    need(len(whole) == 33 and components == 134, 'Ledger census mismatch')
    by_id = {e['id']: e for e in ledger['environments']}
    bisector = by_id['CDI:signed-polarity-and-bisectors:proposition:projective-descent-of-bisectors']
    need(bisector['concise_status'] == 'proved-in-concise' and len(bisector['covered_components']) == 1,
         'Exact bisector whole/component mapping missing')
    need(bisector['correspondence']['declaration'] == 'Concise.BisectorDescent.projective_descent'
         and bisector['correspondence']['internal_solution_membership']['status'] == 'not-certified'
         and bisector['covered_components'][0]['declaration'] == 'Concise.BisectorDescent.projective_descent'
         and bisector['covered_components'][0]['internal_solution_membership']['status'] == 'not-certified',
         'Bisector correspondence or whole/internal boundary changed')
    radial = by_id['CDI:signed-moment-map-packets:corollary:radial-moment-forms']
    need(radial['concise_status'] == 'proved-in-concise' and len(radial['covered_components']) == 3, 'Radial mapping does not contain the exact three components')
    need(radial['correspondence']['internal_solution_membership']['status'] == 'not-certified', 'Radial whole was wrongly internally certified')
    ham = by_id['CDI:signed-moment-map-packets:proposition:hamiltonian-identity']
    need(ham['concise_status'] == 'open-to-map' and ham['covered_components'] == [], 'Hamiltonian correction silently promoted whole assertion')
    for key in ('CDI:normalized-kernel-contrasts:corollary:radial-contrast-pair',
                'CDI:normalized-kernel-contrasts:proposition:radial-geodesic-readouts'):
        row = by_id[key]
        need(row['concise_status'] == 'proved-in-concise' and len(row['covered_components']) == 2,
             'Radial log row does not have its exact two components: ' + key)
        need(row['correspondence']['internal_solution_membership']['status'] == 'not-certified',
             'Whole radial log theorem wrongly internally certified')
    all_pairs = by_id['CDI:normalized-kernel-contrasts:proposition:kernel-modulus-from-pair-modulus']
    need(all_pairs['concise_status'] == 'open-to-map' and len(all_pairs['covered_components']) == 2,
         'All-pairs whole status or exact non-log component count changed')
    need({c['conjunction_clause'] for c in all_pairs['covered_components']} == {'first', 'second'} and
         all(c['declaration'] == 'Concise.KernelModulus.source_modulus_pair' and
             c['internal_solution_membership']['status'] == 'not-certified'
             for c in all_pairs['covered_components']), 'Non-log component scope changed')
    issue_rows = [x for x in ledger['unnumbered_inventory_scope']['CDI']['source_issues']
                  if x['id'] == 'CDI:issue:ordinary-logarithm-off-diagonal-domain']
    need(len(issue_rows) == 1, 'Missing or duplicate ordinary-log domain clarification')
    issue = issue_rows[0]; correction = issue['corrected_source_evidence']
    need(issue['classification'] == 'domain-clarification' and issue['source_status_transfer'] is False
         and issue['affected_named_assertion_status_preserved'] == 'open-to-map'
         and correction['source_status_transfer'] is False
         and correction['status'] == 'ordinary-finite-log-domain-clarification-proved-in-concise'
         and correction['internal_solution_membership']['status'] == 'not-certified',
         'Domain clarification wrongly transfers whole/internal proof status')
    need(len(ledger['environments']) == 305 and len(ledger['unnumbered_assertions']) == 390,
         'Original source census changed')
    stages = read(V / 'staged-drafts.json')
    need(len(stages) == 84 and len({e['path'] for e in stages}) == 84, 'Staging census mismatch')
    need(all(sha(rooted(e['path'])) == e['sha256'] for e in stages), 'Frozen staging source changed')
    # Keep all old independent empty-axiom gates, then verify the exact new
    # module scope against frozen private rows, including exact generated ownership.
    # Any future ownership difference requires separately reviewed evidence.
    private_matches = {}
    for path, digest in PINS['owned_contract_evidence_sha256'].items():
        need(sha(rooted(path)) == digest, 'Preserved owned contract evidence changed: ' + path)
    for module, contract in PINS['owned_contracts'].items():
        actual = {x['name']: x for x in raw if x['module'] == module}
        need(actual.keys() == contract.keys(), 'Canonical/private owned census differs: ' + module)
        for n, expected in contract.items():
            x = actual[n]
            need(x['axioms_audited'] and x['kind'] == expected['kind'] and
                 sorted(x['axioms']) == expected['axioms'], 'Private/main kind or axiom disagreement: ' + n)
        private_matches[module] = {'private_declarations': len(contract), 'main_owned_declarations': len(actual),
            'main_owned_theorems': sum(x['kind'] == 'theorem' for x in actual.values()), 'shared_generated_owners': {}}
    cc = PINS['owned_contracts']['Concise.ConstructiveCompleteness']
    need(Counter(tuple(v['axioms']) for v in cc.values()) ==
         Counter({(): 2, ('Quot.sound','propext'): 5, ('Classical.choice','Quot.sound','propext'): 3}),
         'Completeness measured axiom histogram changed')
    need(by_name['Concise.ConstructiveCompleteness.children_from_derivations']['axioms'] == [],
         'Finite-child helper is not empty-axiom')
    structural = report[PINS['structural_audit_key']]
    need((structural['completeness_routes'], structural['membership_routes']) == (4, 13), 'Structural route partition changed')
    for module in ('Concise.ConstructiveCompleteness', 'Concise.SolutionMembership'):
        need(structural['owned_modules'][module]['declarations'] == PINS['owned_contracts'][module],
             'Structural report owned contract differs: ' + module)
    need(set(structural['routes']) == set(PINS['structural_route_roots']) and len(structural['routes']) == 17,
         'Structural route scope differs from the exact reviewed seventeen roots')
    need(len(report['certificate_route_audit']) == 122 and len(report['geometric_construction_audit']['routes']) == 210,
         'Certificate/construction route count differs from reviewed checkpoint')
    need((len(report['checker_replacement_audit']['executables']), len(report['checker_replacement_audit']['equivalences'])) == (27, 26), 'Old checker route gates changed')
    need((len(report['membership_implementation_audit']['definitions']), len(report['membership_implementation_audit']['equivalences'])) == (3, 5), 'Old membership implementation gate changed')
    need((len(witness['code_definitions']), len(witness['equivalences']), len(witness['witness_consumers'])) == (10, 10, 7), 'Old witness route gates changed')
    domain = report['domain_frame_audit']
    new_modules = {'Concise.FrameCompletion': 22, 'Concise.LogarithmDomain': 24, 'Concise.KernelModulus': 6}
    need(set(domain['owned_modules']) == set(new_modules), 'Domain/frame module census changed')
    for module, count in new_modules.items():
        q = domain['owned_modules'][module]
        need(q['declaration_count'] == count and q['declarations'] == PINS['owned_contracts'][module],
             'Domain/frame owned report differs from exact private contract: ' + module)
    need((domain['logarithm_domain_routes'],domain['kernel_modulus_routes'],domain['frame_completion_routes']) == (6,4,5),
         'Domain/frame route partition changed')
    need(set(domain['routes']) == {x['root'] for x in PINS['domain_frame_routes']}, 'Domain/frame routes changed')
    for spec in PINS['domain_frame_routes']:
        pending, seen = [spec['root']], set()
        while pending:
            name = pending.pop()
            if name in seen: continue
            seen.add(name)
            need(name in by_name, 'Missing local dependency: ' + name)
            pending.extend(by_name[name]['type_references']); pending.extend(by_name[name]['body_references'])
        required = {n for n in spec['required'] if n.startswith(('Drk.', 'Concise.'))}
        forbidden = {n for n in spec['forbidden'] if n.startswith(('Drk.', 'Concise.'))}
        need(required <= seen and not forbidden.intersection(seen), 'Domain/frame local route failed: ' + spec['root'])
        need(not any(any(n.startswith(p) for p in spec['forbidden_prefixes']) or
                     any(f in n for f in spec['forbidden_name_fragments']) for n in seen), 'Forbidden route shortcut')
    cohort = report['scope_frame_bisector_audit']
    expected_cohort = {'Concise.ConstructiveScope':35, 'Concise.ConstructiveScopeBridge':68,
                       'Concise.FrameCompletionExtension':52, 'Concise.BisectorDescent':20}
    need(set(cohort['owned_modules']) == set(expected_cohort), 'New cohort module census differs')
    for module, count in expected_cohort.items():
        q = cohort['owned_modules'][module]
        need(q['declaration_count'] == count and q['declarations'] == PINS['owned_contracts'][module],
             'New cohort exact private/main contract differs: ' + module)
    need(cohort['route_counts'] == {'constructive_scope':6,'frame_extension':7,'bisector_descent':5}
         and set(cohort['routes']) == {x['root'] for x in PINS['scope_frame_bisector_routes']},
         'New cohort eighteen-route partition differs')
    closure_cache = {}
    def closure(root):
        if root in closure_cache: return closure_cache[root]
        pending, seen = [root], set()
        while pending:
            name = pending.pop()
            if name in seen: continue
            seen.add(name); need(name in by_name, 'Missing new local dependency: ' + name)
            pending.extend(by_name[name]['type_references']); pending.extend(by_name[name]['body_references'])
        closure_cache[root] = seen
        return seen
    for spec in PINS['scope_frame_bisector_routes']:
        seen = closure(spec['root'])
        required = {n for n in spec['required'] if n.startswith(('Drk.','Concise.'))}
        forbidden = {n for n in spec['forbidden'] if n.startswith(('Drk.','Concise.'))}
        need(required <= seen and not forbidden.intersection(seen), 'New local route failed: ' + spec['root'])
        need(not any(any(n.startswith(p) for p in spec['forbidden_prefixes']) or
                     any(f in n for f in spec['forbidden_name_fragments']) for n in seen), 'Forbidden new shortcut')
        need(cohort['routes'][spec['root']]['group'] == spec['group'], 'New route group differs')
    core = PINS['owned_contracts']['Concise.ConstructiveScope']; gates = PINS['scope_gates']
    need(len(core) == 35 and all(v['axioms'] == [] for v in core.values()), 'Constructive scope core is not all-empty')
    need(set(core) == set(gates['empty_owned_declarations']), 'Constructive scope empty census differs')
    exclusions = cohort['constructive_scope_owned_exclusions']
    need((exclusions['declarations_checked'],exclusions['empty_owned_declarations']) == (103,35)
         and exclusions['source_executables'] == gates['source_executables'] and len(gates['source_executables']) == 7,
         'Constructive scope executable/all-owned exclusion scope differs')
    all_forbidden = {n for n in gates['all_owned_forbidden'] if n.startswith(('Concise.','Drk.'))}
    core_forbidden = {n for n in gates['core_additional_forbidden'] if n.startswith(('Concise.','Drk.'))}
    need(set(exclusions['all_owned_forbidden_local']) == all_forbidden and
         set(exclusions['core_forbidden_local']) == core_forbidden, 'Constructive scope ban sets differ')
    for module in ('Concise.ConstructiveScope','Concise.ConstructiveScopeBridge'):
        for name in PINS['owned_contracts'][module]:
            forbidden = all_forbidden | (core_forbidden if module == 'Concise.ConstructiveScope' else set())
            need(not forbidden.intersection(closure(name)), 'Old implementation in new scope declaration: ' + name)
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
              'numeric_soundness_routes': len(numeric['routes']),
              'structural_membership_routes': len(structural['routes']),
              'domain_frame_routes': len(domain['routes']), 'scope_frame_bisector_routes': len(cohort['routes'])}
    return {'report': report, 'report_sha256': sha(rp), 'current': current,
            'foundation': foundation, 'source_ledger_audit': sa, 'stages': stages,
            'counts': counts, 'private_owned_matches': private_matches, 'preserved_artifacts_checked': preserved_count,
            'original_snapshot_files': len(snap['files']), 'copied_Drk_files': len(copied)}
