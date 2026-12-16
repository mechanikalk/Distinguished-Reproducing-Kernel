#!/usr/bin/env python3
"""Read-only, post-finalization review. Never invokes Lean, Lake, or a finalizer.
Run only after the parent announces finalization, with its exact fresh report SHA.
Only the requested private JSON output is written.
"""
from __future__ import annotations
import argparse
import ast
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
PRIVATE = Path('/private/tmp/CH2EmptyInverseIntegration')
PREFIX = 'integration-empty-inverse-witness-radial'
STANDARD = {'Classical.choice', 'Quot.sound', 'propext'}
FORMULA_SHA = 'c474bd360fa1116652dbfdd5ed1cc71ca183e0bad9a307d78ad2843f67850b18'
WITNESS_SHA = '00384c474edd57c7a64460d2bc5199684c3d7df003830ce252530fc91e5d5ef8'
OLD_FORMULA_SHA = 'db091b0df44a65e2e51a280d21f7de1ea68a62bdd2d62cc4f9ec4939884147af'
OLD_WITNESS_SHA = '52dbfc31eec1210d470eace783dc91974b8a71bf605eba1d68cce82fc4ea3844'
BASELINE_REPORT_SHA = '416af3bf0d7ad9aea115bb21b15a3c21a2002dc772331cb88b3cd038a7d7d76f'


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path: str | Path):
    p = Path(path)
    return json.loads((p if p.is_absolute() else ROOT / p).read_text())


def require(ok, message):
    if not ok:
        raise ValueError(message)


def walk(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from walk(child)
    elif isinstance(value, list):
        for child in value:
            yield from walk(child)



def relocation_entries(value, name):
    """Accept the three recorded layouts; never skip unrecognized records."""
    if isinstance(value, list):
        entries = value
    elif isinstance(value, dict) and 'files' in value:
        require(isinstance(value['files'], list), 'Relocation files must be a list')
        entries = value['files']
    elif isinstance(value, dict):
        require(name == 'verification/roundtrip-reduction-checkpoint/relocation.json',
                'Unrecognized legacy relocation map')
        require(all(isinstance(source, str) and Path(source).is_absolute() and
                    isinstance(entry, dict) and set(entry) == {'path', 'sha256'}
                    for source, entry in value.items()), 'Invalid legacy relocation source/entry')
        entries = list(value.values())
    else:
        raise ValueError('Unrecognized relocation container')
    require(bool(entries), 'Empty relocation inventory')
    for entry in entries:
        require(isinstance(entry, dict) and isinstance(entry.get('path'), str) and
                isinstance(entry.get('sha256'), str) and re.fullmatch(r'[0-9a-f]{64}', entry['sha256']),
                'Invalid relocation record')
        require(not Path(entry['path']).is_absolute() and
                (ROOT / entry['path']).resolve().is_relative_to(ROOT.resolve()),
                'Relocated evidence escapes the separate copy')
    return entries


def check_digests(mapping, base=ROOT):
    for name, expected in mapping.items():
        require(sha(base / name) == expected, f'Stale byte hash: {base / name}')


def main(report_sha):
    checks = []
    pins_path = PRIVATE / 'checkpoint-inputs.json'
    pins, pins_sha = read(pins_path), sha(pins_path)
    def passed(label):
        checks.append(label)
    report_path = ROOT / 'verification/concise-audit.json'
    ledger_path = ROOT / 'provenance/compact-dual-source-ledger.json'
    report = read(report_path)
    require(sha(report_path) == report_sha and report_sha != BASELINE_REPORT_SHA,
            'Expected the explicitly pinned fresh report, not the predecessor')
    require(report['status'] == 'passed', 'Main audit did not pass')
    current_sources = {str(p.relative_to(ROOT)): sha(p)
                       for p in [ROOT / 'Concise.lean', *sorted((ROOT / 'Concise').rglob('*.lean'))]}
    require(len(current_sources) == 97 and current_sources == report['source_sha256'],
            'The fresh report must cover exactly all 97 current canonical sources')
    require(sha(ROOT / 'scripts/check_concise.py') == report['audit_script_sha256'], 'Stale main checker')
    check_digests(report['audit_helpers_sha256'])
    require(current_sources['Concise/ConstructiveFormulaRoundtrip.lean'] == FORMULA_SHA, 'Formula source changed')
    require(current_sources['Concise/ConstructiveWitness.lean'] == WITNESS_SHA, 'Witness source changed')
    passed('Fresh passed report, all 97 canonical source hashes, checker and helpers')

    graph = read(report['dependency_report'])
    check_digests(graph['reachable_source_sha256'])
    rows = graph['declarations']
    by_name = {r['name']: r for r in rows}
    require(len(by_name) == len(rows), 'Duplicate compiled names')
    owned = [r for r in rows if r['module'] == 'Concise' or r['module'].startswith('Concise.')]
    require(len(owned) == report['owned_declaration_audit']['declaration_count'], 'Owned census mismatch')
    require(sum(r['kind'] == 'theorem' for r in owned) == report['owned_declaration_audit']['theorem_count'],
            'Owned theorem census mismatch')
    require(all(r['axioms_audited'] and set(r['axioms']) <= STANDARD for r in owned), 'Unaudited/custom owned axioms')
    require(len(report['theorems']) == report['theorem_count'] == len(report['axiom_reports']), 'Public census mismatch')
    require(set(report['theorems']) == set(report['axiom_reports']), 'Public inventory mismatch')
    for name, axes in report['axiom_reports'].items():
        require(name in by_name and by_name[name]['kind'] == 'theorem' and
                set(axes) == set(by_name[name]['axioms']), f'Public/owned axiom mismatch: {name}')
    modules = {}
    for module, count in [('Concise.ConstructiveFormulaRoundtrip', 60),
                          ('Concise.ConstructiveSoundness', 19),
                          ('Concise.ConstructiveWitness', 12), ('Concise.RadialMoment', 75)]:
        part = [r for r in owned if r['module'] == module]
        require(len(part) == count, f'Wrong module-owned count: {module}')
        modules[module] = {'declarations': count, 'theorems': sum(r['kind'] == 'theorem' for r in part),
                           'axiom_union': sorted({a for r in part for a in r['axioms']})}
        if module.endswith(('FormulaRoundtrip', 'Soundness')):
            require(all(not r['axioms'] for r in part), f'Nonempty foundational module: {module}')
        if module.endswith('Witness'):
            legacy = {'Concise.ConstructiveWitness.accepted_encoded', 'Concise.ConstructiveWitness.legacy_accepts_encoded'}
            require(sum(not r['axioms'] for r in part) == 10, 'Expected ten empty witness declarations')
            for row in part:
                require(set(row['axioms']) == (STANDARD if row['name'] in legacy else set()),
                        f'Wrong direct/legacy witness split: {row["name"]}')
    radial_manifest = read('verification/integration-radial-moment.json')
    require(radial_manifest['canonical_source_sha256'] == current_sources['Concise/RadialMoment.lean'] and
            (radial_manifest['owned_declarations'],radial_manifest['owned_theorems']) == (75,64) and
            modules['Concise.RadialMoment']['theorems'] == 64, 'Radial canonical source/census evidence differs')
    radial_frozen = {r['name']:r for r in read('verification/radial-moment-checkpoint/owned-axioms.json')}
    radial_rows = {r['name']:r for r in owned if r['module'] == 'Concise.RadialMoment'}
    require(radial_rows.keys() == radial_frozen.keys(), 'Radial ownership differs from frozen candidate')
    for name, row in radial_rows.items():
        require(row['kind'] == radial_frozen[name]['kind'] and set(row['axioms']) == set(radial_frozen[name]['axioms']),
                f'Radial per-declaration foundation scope differs: {name}')
    require(Counter(tuple(sorted(r['axioms'])) for r in radial_rows.values()) ==
            Counter({tuple(sorted(STANDARD)):67, ('propext',):8}), 'Radial axiom census differs')
    encoded = 'Concise.ConstructiveCertifiedSoundness.encoded_sound'
    require(not by_name[encoded]['axioms'] and report['axiom_reports'][encoded] == [], 'Encoded soundness not empty')
    require(report['numeric_soundness_audit']['owned_modules']['Concise.ConstructiveFormulaRoundtrip']['declaration_count'] == 60,
            'Numeric gate missing the full new inverse ownership')
    witness = report['witness_implementation_audit']
    require(len(witness['direct_proofs']) == 10 and witness['owned_declaration_count'] == 12, 'New witness gate missing')
    require(all(v['axioms'] == [] for v in witness['direct_proofs'].values()), 'Witness direct gate not empty')
    require(len([n for n in report['geometric_construction_audit']['routes'] if n.startswith('Concise.RadialMoment.')]) == 8,
            'Missing radial construction routes')
    passed('Compiled ownership, public axioms, Formula60[], Soundness19[], Witness10[]+2legacy, Radial75 and encoded_sound[]')

    snapshot = read('provenance/source-snapshot.json')
    original = Path(snapshot['source'])
    require(original.resolve() != ROOT.resolve(), 'Original and copy coincide')
    check_digests(snapshot['files'], original)
    copied = {n: h for n, h in snapshot['files'].items() if n == 'Drk.lean' or n.startswith('Drk/')}
    check_digests(copied)
    require(report['original_snapshot']['unchanged'] and report['copied_drk_snapshot']['unchanged'], 'Snapshot gate failed')
    passed('Independently rehashed original snapshot and copied Drk sources')
    foundation = read('verification/foundation-core-audit.json')
    independent = read('verification/foundation-core-axioms.json')
    require(foundation['status'] == 'passed' and foundation['axiom_union'] == [] and
            (foundation['declaration_count'],foundation['theorem_count'],len(foundation['module_counts'])) == (549,186,11),
            'Independent foundational core scope changed')
    check_digests(foundation['source_sha256'])
    core_rows = {r['name']:r for r in rows if r['module'] in foundation['module_counts']}
    require(set(core_rows) == {r['name'] for r in independent} and len(core_rows) == 549,
            'Main/independent foundation census differs')
    for row in independent:
        require(core_rows[row['name']]['kind'] == row['kind'] and core_rows[row['name']]['axioms'] == row['axioms'] == [],
                'Main/independent foundation axioms differ')
    passed('Independent foundation 11/549/186 empty-axiom census reconciles with main')

    preservation = read('verification/empty-formula-inverse-checkpoint/preservation.json')
    require(preservation['status'] == 'passed' and preservation['all_source_types_preserved'] == 60 and
            preservation['exact_source_bodies'] == 58 and preservation['old_public_types_preserved'] == 20,
            'Missing complete formula statement/body preservation')
    require(preservation['caller_guard']['outside_calls_to_removed'] == 0 and
            preservation['caller_guard']['imported_local_declarations_scanned'] == 10395,
            'Removed helpers had outside callers')
    oldtypes = read('verification/direct-witness-checkpoint/public-type-preservation.json')
    require(oldtypes['status'] == 'passed' and oldtypes['count'] == len(oldtypes['rows']) == 5 and
            all(r['raw_type_expression_exact'] and r['universe_parameters_exact'] for r in oldtypes['rows']),
            'Five legacy witness statements not reconciled')
    # Candidate manifest records the exact raw-type comparison method and outcome.
    wm = read('verification/direct-witness-checkpoint/manifest.json')
    require(wm['public_types_and_universes_preserved'] == 5 and wm['source_sha256'] == WITNESS_SHA,
            'Witness preservation manifest not bound to current candidate')
    require(sha(ROOT / 'verification/empty-formula-inverse-checkpoint/Concise/ConstructiveFormulaRoundtrip.lean') == FORMULA_SHA and
            sha(ROOT / 'verification/direct-witness-checkpoint/Concise/ConstructiveWitness.lean') == WITNESS_SHA,
            'Preserved candidate bytes differ')
    immutable_files = set()
    for path, digest in pins['immutable_relocations'].items():
        require(sha(ROOT / path) == digest, f'Changed immutable relocation: {path}')
        relocation = read(path)
        entries = relocation_entries(relocation, path)
        for entry in entries:
            require(sha(ROOT / entry['path']) == entry['sha256'], f'Changed immutable evidence: {entry["path"]}')
            immutable_files.add(entry['path'])
    passed('Preserved candidate sources, full old public statements, and immutable relocated evidence')

    ledger = read(ledger_path)
    ledger_sha = sha(ledger_path)
    audit = read('verification/source-ledger-audit.json')
    require(audit['status'] == 'passed' and audit['concise_audit_sha256'] == report_sha and
            audit['ledger_sha256'] == ledger_sha and
            audit['audit_script_sha256'] == sha(ROOT / 'scripts/check_source_ledger.py'), 'Stale source ledger audit')
    all_records = ledger['environments'] + ledger['unnumbered_assertions']
    require(len(all_records) == 695, 'Source inventory size changed')
    for source in ledger['sources']:
        require(sha(ROOT / source['path']) == source['sha256'], f'Manuscript changed: {source["path"]}')
    for record in all_records:
        lines = (ROOT / record['path']).read_text().splitlines()
        exact = '\n'.join(lines[record['line_start']-1:record['line_end']])
        textkey = 'statement_tex' if 'statement_tex' in record else 'source_tex'
        hashkey = 'statement_sha256' if textkey == 'statement_tex' else 'source_sha256'
        require(exact == record[textkey] and hashlib.sha256(exact.encode()).hexdigest() == record[hashkey],
                f'Source span changed: {record["id"]}')
    def locator(loc):
        name, path, line = loc['declaration'], loc['path'], loc['line']
        require(name in by_name and by_name[name]['module'].replace('.', '/')+'.lean' == path, f'Wrong declaration owner: {name}')
        source = (ROOT / path).read_text().splitlines()
        pattern = r'\b(?:theorem|def|abbrev|structure|inductive)\s+' + re.escape(name.rsplit('.',1)[-1]) + r'(?:\s|[:({]|$)'
        require(1 <= line <= len(source) and re.search(pattern, source[line-1]), f'Stale source locator: {name}')
    wholes = [r for r in ledger['environments'] if r['concise_status'] == 'proved-in-concise']
    components = [c for r in ledger['environments'] for c in r['covered_components'] if c.get('status') == 'proved-in-concise']
    corrections = [i['corrected_source_evidence'] for i in ledger['unnumbered_inventory_scope']['CDI']['source_issues']
                   if i.get('corrected_source_evidence', {}).get('verification_status') == 'full-build-and-axiom-audit-passed']
    require((len(wholes),len(components),len(corrections)) == (30,127,2), 'Wrong whole/component/correction scope')
    require((audit['whole_assertions_proved'],audit['checked_component_records'],audit['checked_correction_records']) == (30,127,2),
            'Source audit totals disagree')
    for whole in wholes:
        cor = whole['correspondence']
        require(cor['coverage'] == 'full-named-assertion' and not cor['unmatched_source_clauses'], 'Partial whole mapping')
        require(cor['verification_report_sha256'] == report_sha and cor['verification_audit_started_utc'] == report['time_utc'], 'Stale whole proof evidence')
        check_digests(cor['verification_source_sha256'])
        for loc in walk(whole):
            if 'declaration' in loc and loc.get('path','').startswith('Concise/'):
                locator(loc)
        for n, axs in cor['axiom_dependencies'].items():
            require(set(axs) == set(report['axiom_reports'][n]), f'Whole axioms differ: {n}')
    for component in components:
        locator(component)
        require(component['verification_report_sha256'] == report_sha and
                component['verification_source_sha256'] == sha(ROOT / component['path']) and
                set(component['axioms']) == set(report['axiom_reports'][component['declaration']]), 'Stale component evidence')
    for correction in corrections:
        require(correction['source_status_transfer'] is False and correction['verification_report_sha256'] == report_sha,
                'Correction incorrectly transfers proof status or is stale')
        check_digests(correction['verification_source_sha256'])
        for loc in correction['declarations']:
            locator(loc)
            require(set(correction['axiom_dependencies'][loc['declaration']]) == set(report['axiom_reports'][loc['declaration']]), 'Stale correction axioms')
    passed('All 695 exact spans and fresh evidence: 30 whole assertions, 127 components, two separate corrections')

    by_id = {r['id']:r for r in all_records}
    ham = by_id['CDI:signed-moment-map-packets:proposition:hamiltonian-identity']
    require(ham['concise_status'] == 'open-to-map' and not ham['covered_components'], 'Whole Hamiltonian scope was promoted')
    for key in ['CDI:trace-projector-packets:proposition:projector-descent',
                'CDI:signed-moment-map-packets:proposition:affine-stabilizer-moment-readout',
                'CDI:signed-moment-map-packets:corollary:radial-moment-forms']:
        internal = by_id[key]['correspondence']['internal_solution_membership']
        require(internal['status'] == 'not-certified' and internal['formula'] is None and internal['certificate'] is None,
                f'Whole internal membership overclaimed: {key}')
    require(len(wholes) < len(ledger['environments']), 'Whole source goal incorrectly closed')
    passed('Hamiltonian remains open; whole geometric internal membership remains not-certified')

    stages = read('verification/staged-drafts.json')
    require(len(stages) == 73 and len({s['path'] for s in stages}) == 73, 'Stage inventory must be exactly 73 unique records')
    for stage in stages:
        require(sha(ROOT / stage['path']) == stage['sha256'], f'Staged bytes changed: {stage["path"]}')
        successor = stage.get('integrated_successor')
        require(isinstance(successor,dict), f'Stage still pending: {stage["path"]}')
        require(successor['verification_status'] == 'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed' and
                successor['report_sha256'] == report_sha and successor['report'] == 'verification/concise-audit.json' and
                successor['source_sha256'] == current_sources[successor['path']], f'Stale stage successor: {stage["path"]}')
    manifests = {}
    for path in sorted((ROOT / 'verification').glob('integration-*.json')):
        value = read(path)
        if isinstance(value,dict) and 'main_integration_audit' in value:
            link = value['main_integration_audit']
            require(link['status'] == 'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed' and
                    bool(link['source_sha256']) and link['report_sha256'] == report_sha and link['report'] == 'verification/concise-audit.json', f'Stale manifest link: {path.name}')
            check_digests(link['source_sha256'])
            manifests[str(path.relative_to(ROOT))] = sha(path)
    require(len(manifests) == 27 and set(manifests) == {'verification/'+n for n in set(pins['old_manifests']) | set(pins['new_manifests'])},
            f'Expected exactly the 27 pinned current manifest links, got {len(manifests)}')
    for stage in stages:
        if stage['path'] in ['staging/PairingRoundtripDraft.lean','staging/FormulaRoundtripDraft.lean']:
            history = stage.get('historical_integrated_successors', [])
            require(any(x.get('source_sha256') == OLD_FORMULA_SHA and x.get('report_sha256') == BASELINE_REPORT_SHA
                        for x in history), f'Missing historical inverse stage successor: {stage["path"]}')
    require(len(pins['old_manifests']) == 24 and len(pins['new_manifests']) == 3, 'Wrong finalizer manifest input census')
    for name, entry in pins['old_manifests'].items():
        require(sha(ROOT / entry['path']) == entry['sha256'], f'Immutable predecessor manifest changed: {name}')
        predecessor, successor = read(entry['path']), read('verification/'+name)
        for key, value in predecessor.items():
            if key not in ['main_integration_audit', 'main_integration_status']:
                require(successor.get(key) == value, f'Historical top-level field changed: {name}:{key}')
        require(predecessor['main_integration_audit'] in successor['historical_main_integration_audits'],
                f'Prior report link lost: {name}')
    for stage in stages:
        for additional in stage.get('additional_integrated_successors', []):
            require(additional['source_sha256'] == current_sources[additional['path']], 'Stale additional stage successor')
    passed('All 73 staged hashes/current successors, 27 current manifest links, and 24 preserved predecessor records')

    # Finalizer-specific historical successor fields are checked below; unlike
    # current links, immutable predecessor proof counts are not treated as current.
    histories = {}
    for name, old_sha, new_sha in [('integration-constructive-formula-roundtrip.json',OLD_FORMULA_SHA,FORMULA_SHA),
                                  ('integration-witness.json',OLD_WITNESS_SHA,WITNESS_SHA)]:
        item = read('verification/'+name)
        require(item.get('historical_main_integration_audits'), f'Missing preserved predecessor links: {name}')
        successor = item.get('proof_successor')
        require(isinstance(successor,dict), f'Missing proof-successor distinction: {name}')
        encoded = json.dumps(successor, sort_keys=True)
        require(successor['predecessor_source_sha256'] == old_sha and successor['successor_source_sha256'] == new_sha,
                f'Proof successor lacks exact old/new sources: {name}')
        require(any(word in encoded.lower() for word in ['historical','predecessor']), f'Historical proof-body scope missing: {name}')
        histories[name] = successor
    refresh = read('verification/integration-soundness-consumers.json')['dependency_refresh']
    require(refresh['unchanged_bridge_source_sha256'] == current_sources['Concise/ConstructiveCertifiedSoundness.lean'] and
            refresh['dependency_sha256'] == FORMULA_SHA and refresh['current_encoded_sound_axioms'] == [] and
            set(refresh['current_legacy_checked_sound_axioms']) == STANDARD, 'Wrong unchanged-bridge dependency refresh')
    passed('Historical formula/witness claims and unchanged bridge source are distinguished from current proof dependencies')

    freshness = read(f'verification/{PREFIX}-final-freshness.json')
    reconciliation = read(f'verification/{PREFIX}-reconciliation.json')
    require(freshness['status'] == 'passed' and freshness['main_report_sha256'] == report_sha, 'Stale final freshness')
    require(freshness['goal_status'] == 'active', 'Overall goal is no longer explicitly open')
    require(reconciliation['status'] == 'passed' and reconciliation['report_sha256'] == report_sha and
            reconciliation['source_sha256'] == current_sources and reconciliation['goal_status'] == 'active', 'Stale reconciliation')
    require(freshness['reconciliation_sha256'] == sha(ROOT/f'verification/{PREFIX}-reconciliation.json') and
            freshness['source_ledger_report_sha256'] == sha(ROOT/'verification/source-ledger-audit.json') and
            freshness['foundation_report_sha256'] == sha(ROOT/'verification/foundation-core-audit.json'),
            'Stale final dependent-report hashes')
    require(set(freshness['linked_manifests']) == set(manifests), 'Final freshness manifest list differs')
    require(set(reconciliation['documentation_sha256']) == set(pins['documentation_sha256']), 'Incomplete current documentation map')
    check_digests(reconciliation['documentation_sha256'])
    require(reconciliation['finalizer_sha256'] == sha(PRIVATE/'finalize_checkpoint.py') and
            reconciliation['common_guards_sha256'] == sha(PRIVATE/'checkpoint_common.py') and
            reconciliation['input_pins_sha256'] == pins_sha and
            freshness['helper_sha256'] == sha(PRIVATE/'check_final_freshness.py'), 'Finalization helper evidence changed')
    require(sha(report_path) == report_sha and sha(ledger_path) == ledger_sha and sha(pins_path) == pins_sha,
            'Reports or finalizer input pins changed during review')
    require(current_sources == {p:sha(ROOT/p) for p in current_sources}, 'Canonical sources changed during review')
    passed('Current finalization links, active goal, and end-of-review no-drift guard')
    return {'status':'independent-read-only-final-state-review-passed','time_utc':datetime.now(timezone.utc).isoformat(),
            'root':str(ROOT),'main_report_sha256':report_sha,'ledger_sha256':ledger_sha,'checks_passed':checks,
            'counts':{'canonical_sources':97,'public_theorems':report['theorem_count'],
                      'owned_declarations':len(owned),'owned_theorems':sum(r['kind']=='theorem' for r in owned),
                      'source_records':695,'whole_assertions':30,'components':127,'separate_corrections':2,
                      'integrated_stages':73,'current_manifest_links':27},'module_counts':modules,
            'immutable_evidence_files_checked':len(immutable_files),'finalizer_inputs_sha256':pins_sha,
            'historical_successors':histories,'review_scope':'Read-only rehash/schema/source/evidence review. No Lean, Lake, checker or finalizer execution. Only this private review output is written.',
            'review_script_sha256':sha(Path(__file__)),'manifest_current_links':manifests,
            'evidence_sha256':{str(p.relative_to(ROOT)):sha(p) for p in [report_path,ledger_path,
                ROOT/'verification/concise-dependencies.json',ROOT/'verification/source-ledger-audit.json',
                ROOT/'verification/staged-drafts.json',ROOT/f'verification/{PREFIX}-final-freshness.json',
                ROOT/f'verification/{PREFIX}-reconciliation.json']}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report-sha256', required=True, help='Exact report SHA supplied after finalization')
    parser.add_argument('--output', type=Path, default=PRIVATE/'final-state-review.json')
    args = parser.parse_args()
    require(args.output.resolve().is_relative_to(Path('/private/tmp')), 'Review output must stay private')
    try:
        result = main(args.report_sha256)
    except Exception as error:
        result = {'status':'failed','error':str(error),'time_utc':datetime.now(timezone.utc).isoformat(),
                  'review_script_sha256':sha(Path(__file__))}
        args.output.write_text(json.dumps(result,indent=2)+'\n')
        print(json.dumps(result));sys.exit(1)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'checks':len(result['checks_passed']),'output':str(args.output),'sha256':sha(args.output)}))
