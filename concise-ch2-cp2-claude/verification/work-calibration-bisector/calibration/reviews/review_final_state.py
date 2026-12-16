"""Independent read-only review of the completed calibration/bisector checkpoint.

Requires sealed ready inputs after main audit, source mapping and finalization.
The only output is a new review file inside this review directory.
"""
from pathlib import Path
from datetime import datetime, timezone
from collections import Counter
from copy import deepcopy
import argparse
import hashlib
import json

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
V = R/'verification'
B = V/'calibration-bisector-baseline'
W = V/'work-calibration-bisector'
D = Path(__file__).resolve().parent
BASE_SHA = '34e40a88b262119cd767033d69539ce783ddca9ef922ddd39b3970795c80db18'
CHANGED_SOURCE = 'Concise/ConstructiveCompleteness.lean'
CHANGED = 'Concise.ConstructiveCompleteness.traceSupported_complete'
NEW_SOURCES = {'Concise/ProjectiveFrameCalibration.lean','Concise/BisectorReadouts.lean',
    'Concise/PairingPreservingMaps.lean','Concise/ConstructiveScopeCompleteness.lean',
    'Concise/ConstructiveScopeLegacy.lean'}
NEW_TOPS = {'integration-projective-frame-calibration.json':'projective-frame-calibration-checkpoint',
    'integration-bisector-readouts.json':'bisector-readouts-checkpoint',
    'integration-constructive-scope-completeness.json':'constructive-scope-completeness-checkpoint'}
CHANGED_TOPS = {'integration-empty-completeness-children.json','integration-structural-completeness.json'}
CHANGED_STAGES = {'staging/ConstructiveCompletenessDraft.lean','staging/CompletenessChildrenDraft.lean'}
STANDARD = ['Classical.choice','Quot.sound','propext']
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())

def need(test, message):
    if not test:
        raise RuntimeError(message)

def bound(record):
    p = R/record['path']
    need(p.resolve().is_relative_to(R.resolve()), 'Evidence outside working copy')
    need(sha(p) == record['sha256'], 'Pinned evidence changed: '+str(p))
    return p

def strip_refresh(value):
    if isinstance(value,dict):
        return {k:strip_refresh(v) for k,v in value.items()
                if k not in {'verification_report_sha256','verification_audit_started_utc'}}
    if isinstance(value,list):
        return [strip_refresh(v) for v in value]
    return value

def get(data,path):
    for part in path:
        data = data[part]
    return data

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs',type=Path,default=D/'final-state-review-inputs.json')
    parser.add_argument('--output',type=Path,default=D/'final-state-review.json')
    args = parser.parse_args()
    need(args.output.resolve().is_relative_to(D.resolve()) and not args.output.exists(),
         'Output must be a new file inside this review directory')
    pins = read(args.inputs)
    need(pins['ready'] is True and pins['pending'] == [], 'Final review inputs not sealed')
    checks = []
    need(sha(B/'manifest.json') == pins['baseline_manifest_sha256'] == BASE_SHA, 'Baseline manifest changed')
    baseline = read(B/'manifest.json')
    for path,h in baseline['files'].items():
        need(sha(B/path) == h, 'Immutable baseline changed: '+path)
    evidence = {key:bound(record) for key,record in pins['evidence'].items()}
    application = read(evidence['application_result'])
    app_inputs = read(evidence['application_inputs'])
    need(app_inputs['ready'] is True, 'Application was unready')
    for path,h in app_inputs['files'].items():
        need(sha(Path(path)) == h, 'Frozen applied evidence changed: '+path)
    report_path = V/'concise-audit.json'
    need(sha(report_path) == pins['main_report_sha256'], 'Main report changed')
    report = read(report_path)
    old = read(B/'verification/concise-audit.json')
    need(report['status'] == 'passed' and report['root'] == str(R), 'Main audit failed or wrong root')
    sources = {str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
    need(len(sources) == 111 and sources == report['source_sha256'] == application['source_sha256'],
         'Main/application exact source cohort differs')
    need(set(sources)-set(old['source_sha256']) == NEW_SOURCES, 'Wrong source additions')
    need({p for p,h in old['source_sha256'].items() if sources[p] != h} == {'Concise.lean',CHANGED_SOURCE},
         'Unexpected predecessor source changes')
    for item in [*app_inputs['sources'],app_inputs['replacement']]:
        need(sources[item['target']] == item['sha256'] == sha(Path(item['source'])), 'Applied source differs from frozen proof')
    new_imports = {'import '+p[:-5].replace('/','.') for p in NEW_SOURCES}
    entry = (R/'Concise.lean').read_text().splitlines()
    old_entry = (B/'Concise.lean').read_text().splitlines()
    need([s for s in entry if s and s not in new_imports] == [s for s in old_entry if s], 'Umbrella changed beyond imports')
    need(all(entry.count(s) == 1 for s in new_imports), 'Missing/duplicate new import')
    original_complete = (B/CHANGED_SOURCE).read_text()
    old_body = '  traceSupported_derivation φ (traceSupported_sound φ hsupported) hclosed ρ htrue'
    new_body = '  ScopeCompletenessLegacy.complete_with_legacy_inputs φ hclosed hsupported ρ htrue'
    need(original_complete.count(old_body) == 1, 'Old public completeness body not unique')
    need((R/CHANGED_SOURCE).read_text() == 'import Concise.ConstructiveScopeLegacy\n'+original_complete.replace(old_body,new_body),
         'Public completeness changed beyond one import and body')
    adjustment = read(evidence['metadata_adjustment'])
    metadata_review = read(evidence['metadata_review'])
    need(adjustment['status'] == 'applied-reviewed-metadata-only-audit-adjustment' and
         adjustment['old_application_result_sha256'] == sha(evidence['application_result']) and
         adjustment['old_checker_sha256'] == application['checker_sha256'] == metadata_review['old_checker_sha256'],
         'Historical application/checker lineage changed')
    need(sha(R/'scripts/check_concise.py') == report['audit_script_sha256'] == adjustment['new_checker_sha256'] ==
         metadata_review['reviewed_checker_sha256'] and metadata_review['status'] == 'passed', 'Reviewed checker stale')
    need(adjustment['current_source_sha256'] == sources and adjustment['original_files_modified'] is False and
         adjustment['review'] == {'path':str(evidence['metadata_review'].relative_to(R)),
                                  'sha256':sha(evidence['metadata_review'])}, 'Metadata adjustment binding differs')
    need(metadata_review['regression_count'] == len(metadata_review['regression_cases']) == 25 and
         all(row['passed'] for row in metadata_review['regression_cases']) and not metadata_review['findings'],
         'Metadata classifier independent regressions did not pass')
    for path,h in report['audit_helpers_sha256'].items():
        need(sha(R/path) == h, 'Audit helper stale: '+path)
    need(sha(R/'scripts/verification/ExportConciseDependencies.lean') == application['exporter_sha256'], 'Exporter differs')
    checks.append('Fresh111-source audit; five frozen additions,104 old proof modules unchanged, and one exact completeness body/import replacement')

    raw = read(V/'concise-dependencies-raw.json')
    by = {row['name']:row for row in raw}
    need(len(by) == len(raw), 'Duplicate raw declaration')
    own = lambda row: row['module'] == 'Concise' or row['module'].startswith('Concise.')
    owned = {n:r for n,r in by.items() if own(r)}
    oldraw = read(B/'verification/concise-dependencies-raw.json')
    oldby = {row['name']:row for row in oldraw}
    oldowned = {n:r for n,r in oldby.items() if own(r)}
    need(len(oldowned) == 4103 and len(owned) == 4255, 'Owned declaration census differs')
    for name,row in oldowned.items():
        need(name in owned, 'Old owned declaration lost: '+name)
        if name == CHANGED:
            need({k:v for k,v in owned[name].items() if k != 'body_references'} ==
                 {k:v for k,v in row.items() if k != 'body_references'}, 'Old endpoint changed outside body references')
            need(owned[name]['body_references'] != row['body_references'], 'Completeness proof route did not change')
        else:
            need(owned[name] == row, 'Other old compiled reference/kind/axiom record changed: '+name)
    contract = read(evidence['owned_contract'])
    need({m:len(c) for m,c in contract.items()} == {
        'Concise.ProjectiveFrameCalibration':29,'Concise.BisectorReadouts':10,'Concise.PairingPreservingMaps':17,
        'Concise.ConstructiveScopeCompleteness':93,'Concise.ConstructiveScopeLegacy':3}, 'Wrong new module ownership contracts')
    newnames = set()
    for module,expected in contract.items():
        actual = {n:{'kind':row['kind'],'axioms':sorted(row['axioms'])} for n,row in owned.items() if row['module'] == module}
        need(actual == expected, 'New owned kind/axiom contract differs: '+module)
        newnames.update(actual)
    need(len(newnames) == 152 and not newnames & oldowned.keys() and set(owned) == set(oldowned)|newnames,
         'Owned delta differs from exactly152 additions')
    need(all(row['axioms_audited'] for row in owned.values()), 'Incomplete full-owned axiom audit')
    need(report['owned_declaration_audit']['declaration_count'] == len(owned) and
         report['owned_declaration_audit']['theorem_count'] == sum(r['kind']=='theorem' for r in owned.values()),
         'Owned report totals differ')
    need(report['axiom_union'] == report['owned_declaration_audit']['axiom_union'] == STANDARD, 'Axiom union differs')
    need(report['import_report']['zfc_modules'] == [], 'ZFC module import inventory differs')

    types = read(evidence['all_old_types'])
    need(types['status'] == 'passed' and types['old_owned_count'] == 4103 and types['new_owned_count'] == 4255,
         'All-predecessor compiled type comparison missing')
    type_rows = {r['name']:r for r in types['rows']}
    need(len(types['rows']) == len(type_rows) == 4103 and type_rows.keys() == oldowned.keys(), 'All-old type row inventory differs')
    need(all(all(r[k] for k in ['normalized_type_equal','universes_equal','kind_equal','owner_equal']) for r in type_rows.values()),
         'Predecessor full compiled statement contract changed')
    need(all(r['module'] == oldowned[n]['module'] and r['new_module'] == owned[n]['module']
             for n,r in type_rows.items()), 'Type-comparison ownership differs from old/new audited inventory')
    need(types['normalized_equal_type_count'] == 4103 and
         types['raw_exact_type_count'] == sum(r['raw_type_equal'] for r in type_rows.values()), 'Full type comparison counts differ')
    type_result = read(evidence['all_old_types_result'])
    type_inputs = read(evidence['all_old_types_inputs'])
    need(type_result['returncode'] == 0 and type_result['source_and_artifact_hashes_unchanged'] is True and
         type_result['inputs_sha256'] == sha(evidence['all_old_types_inputs']) and type_inputs['source_sha256'] == sources,
         'All-old type proof is not bound to current sources')
    need(type_result['source_sha256'] == sha(evidence['all_old_types_source']) == type_inputs['comparison_source_sha256'],
         'All-old type comparator changed')
    for path,h in {**type_inputs['old_physical_artifacts'],**type_inputs['main_artifacts']}.items():
        need(sha(Path(path)) == h, 'Compared compiled artifact changed: '+path)
    replacement = read(evidence['proof_replacement'])
    need(replacement['status'] == 'passed-public-completeness-route-replacement-candidate', 'Replacement evidence not passed')
    need(replacement['source']['sha256'] == sources[CHANGED_SOURCE] and
         replacement['source']['baseline_sha256'] == old['source_sha256'][CHANGED_SOURCE], 'Replacement source binding differs')
    for path,h in replacement['files'].items():
        need(sha(evidence['proof_replacement'].parent/path) == h, 'Replacement proof artifact changed: '+path)
    preserved = read(evidence['proof_replacement'].parent/'preservation.json')
    prows = {r['name']:r for r in preserved['rows']}
    expected28 = {n for n,r in oldowned.items() if r['module'] in {'Concise.ConstructiveCompleteness','Concise.SolutionMembership'}}
    need(preserved['status'] == 'passed' and len(prows) == len(preserved['rows']) == len(expected28) == 28 and
         set(prows) == expected28, 'Replacement28-declaration preservation differs')
    for n,row in prows.items():
        need(all(row[k] for k in ['raw_type_equal','universes_equal','kind_equal','metadata_equal']) and
             row['intentional_body_change'] == (n == CHANGED) and row['normalized_body_equal'] == (n != CHANGED),
             'Replacement statement/body preservation failed: '+n)
    checks.append('All4103 predecessor compiled types/universes/kinds/owners preserved; old axiom/reference records unchanged except one body route;28 exact replacement/caller statements and27 bodies preserved')

    def closure(root, graph=by):
        reached,pending = set(),[root]
        while pending:
            name = pending.pop()
            if name in reached:
                continue
            need(name in graph, 'Missing local graph declaration: '+name)
            reached.add(name)
            pending.extend(graph[name]['type_references']);pending.extend(graph[name]['body_references'])
        return reached
    affected = read(evidence['affected_old_routes'])['affected']
    expected_affected = {
        ('witness_implementation_audit','witness_consumers','Concise.SolutionMembership.supported_source_iff'),
        ('structural_solution_audit','routes',CHANGED),
        ('structural_solution_audit','routes','Concise.SolutionMembership.checker_solution_iff'),
        ('structural_solution_audit','routes','Concise.SolutionMembership.supported_solution_iff'),
        ('structural_solution_audit','routes','Concise.SolutionMembership.supported_source_iff')}
    need({tuple(row['path']) for row in affected} == expected_affected and len(affected) == 5, 'Wrong affected old-route set')
    restored_reports = {key:deepcopy(report[key]) for key in ['certificate_route_audit','checker_replacement_audit',
        'membership_implementation_audit','witness_implementation_audit','numeric_soundness_audit',
        'structural_solution_audit','domain_frame_audit','scope_frame_bisector_audit']}
    for item in affected:
        previous,now = get(old,item['path']),get(report,item['path'])
        need(previous['local_dependency_count'] == item['old_local_dependency_count'] == len(closure(item['root'],oldby)),
             'Baseline affected count differs')
        need(CHANGED in closure(item['root'],oldby), 'Count exception was not causally affected')
        need(now['local_dependency_count'] == len(closure(item['root'])) and
             now['local_dependency_count'] != previous['local_dependency_count'], 'Affected dependency count not freshly measured')
        get(restored_reports,item['path'])['local_dependency_count'] = previous['local_dependency_count']
    gate = read(evidence['replacement_gate'])
    need(gate['root'] == CHANGED and gate['old_forbidden_checks_removed'] == [], 'Replacement gate relaxed old exclusions')
    new_gate_report = report['structural_solution_audit']['routes'][CHANGED]
    for key,field in [('required','required_present'),('forbidden','forbidden_absent'),('direct_body','direct_body_required_present')]:
        need(new_gate_report[field] == sorted(gate['after'][key]), 'Replacement gate report differs: '+field)
        restored_reports['structural_solution_audit']['routes'][CHANGED][field] = old['structural_solution_audit']['routes'][CHANGED][field]
    need(set(gate['before']['forbidden']) <= set(gate['after']['forbidden']), 'Old forbidden route removed')
    for key,value in restored_reports.items():
        need(value == old[key], 'Unexpected old audit-result change: '+key)
    old_geometry = old['geometric_construction_audit']
    geometry = report['geometric_construction_audit']
    need(geometry['scope'] == old_geometry['scope'] and len(geometry['routes']) == 231 and
         all(geometry['routes'][n] == v for n,v in old_geometry['routes'].items()), 'Old210 geometry routes changed')
    newaudit = report['calibration_bisector_audit']
    expected_groups = {'frame_calibration':9,'bisector_readouts':6,'pairing_maps':6,'direct_scope':1,'scope_legacy':3,'scope_membership':3}
    need(newaudit['route_counts'] == expected_groups and len(newaudit['routes']) == 28, 'New route group census differs')
    need(Counter(row['group'] for row in newaudit['routes'].values()) == expected_groups, 'New route rows not partitioned')
    geometric_new = set()
    for root,item in newaudit['routes'].items():
        reached = closure(root)
        need(item['local_dependency_count'] == len(reached) and set(item['required_present']) <= reached and
             not set(item['forbidden_absent']) & reached and
             set(item['direct_body_required_present']) <= set(by[root]['body_references']), 'New dependency gate failed: '+root)
        need(item['kind'] == by[root]['kind'] and item['axioms'] == by[root]['axioms'], 'New route owner facts differ')
        if item['group'] in {'frame_calibration','bisector_readouts','pairing_maps'}:
            geometric_new.add(root)
            need(geometry['routes'][root] == {k:item[k] for k in ['local_dependency_count','required_present','forbidden_absent']},
                 'New geometry route not reconciled')
    need(set(geometry['routes']) == set(old_geometry['routes'])|geometric_new and len(geometric_new) == 21,
         'Geometry delta differs from21 routes')
    exclusions = newaudit['direct_completeness_owned_exclusions']
    need(exclusions['declarations_checked'] == 93, 'Direct-scope exclusions incomplete')
    for n in contract['Concise.ConstructiveScopeCompleteness']:
        need(not set(exclusions['forbidden_local']) & closure(n), 'Old implementation reachable from direct-scope owner')
    type_boundary = read(evidence['type_boundary'])
    need(newaudit['statement_type_audit'] == type_boundary and type_boundary['status'] == 'passed', 'Statement-type report differs')
    need(len(type_boundary['rows']) == 2 and {r['name']:sorted(r['builtin_axioms']) for r in type_boundary['rows']} == {
        'Concise.ConstructiveScope.complete':[],CHANGED:STANDARD}, 'Statement-type foundation boundary differs')
    need(all(r['equal'] and r['builtin_axioms'] == r['memoized_axioms'] for r in type_boundary['rows']), 'Type collectors disagree')
    need(sorted(by['Concise.ConstructiveScope.complete']['axioms']) == STANDARD, 'Full direct completeness axiom scope misreported')
    checks.append('All old verification results retained except exactly five measured dependency counts and the strengthened completeness gate;28 new routes and21 construction routes pass')

    ledger_path = R/'provenance/compact-dual-source-ledger.json'
    need(sha(ledger_path) == pins['source_ledger_sha256'], 'Final ledger changed')
    ledger,previous = read(ledger_path),read(B/'provenance/compact-dual-source-ledger.json')
    need(len(ledger['environments']) == 305 and len(ledger['unnumbered_assertions']) == 390, 'Ledger inventory changed')
    restored = deepcopy(ledger)
    for suffix,endpoint in [('bisector-as-equal-pair-modulus','polynomial_zero_iff_pairEta'),('unitary-covariance','bisector_pairing_preserving_image')]:
        target = 'CDI:signed-polarity-and-bisectors:proposition:'+suffix
        oldrows = [e for e in previous['environments'] if e['id'] == target]
        rows = [(i,e) for i,e in enumerate(ledger['environments']) if e['id'] == target]
        need(len(oldrows) == len(rows) == 1 and oldrows[0]['concise_status'] == 'open-to-map', 'Target baseline differs')
        idx,row = rows[0]
        need(row['concise_status'] == 'proved-in-concise' and len(row['covered_components']) == 1, 'New assertion not fully mapped')
        cor = row['correspondence']
        need(cor['coverage'] == 'full-named-assertion' and not cor['unmatched_source_clauses'] and
             cor['declaration'] == 'Concise.BisectorReadouts.'+endpoint, 'Wrong source endpoint/coverage')
        for item in [cor,*row['covered_components']]:
            internal = item['internal_solution_membership']
            need(internal['status'] == 'not-certified' and internal['formula'] is None and internal['certificate'] is None,
                 'Whole geometric internal certification overstated')
        restored['environments'][idx] = deepcopy(oldrows[0])
    need(strip_refresh(restored) == strip_refresh(previous), 'Ledger changed outside two rows and report-only metadata')
    lreport = read(evidence['source_ledger_report'])
    need(lreport['status'] == 'passed' and lreport['ledger_sha256'] == sha(ledger_path) and
         lreport['concise_audit_sha256'] == sha(report_path), 'Source-ledger audit stale')
    need(lreport['audit_script_sha256'] == sha(R/'scripts/check_source_ledger.py') == baseline['files']['scripts/check_source_ledger.py'],
         'Source checker changed')
    need((lreport['whole_assertions_proved'],lreport['checked_component_records'],lreport['checked_correction_records']) == (35,136,3),
         'Source counts differ')
    need(lreport['whole_assertions_proved_by_source'] == {'CDI':33,'FPL':2}, 'Per-source totals differ')
    checks.append('Exactly two whole manuscript assertions and two components added;35whole/136components/3corrections, with internal geometric certification still absent')

    finalizer = R/pins['finalizer_directory']
    finalpins = read(evidence['finalizer_inputs'])
    need(finalpins['ready'] is True and finalpins['pending'] == [], 'Finalization pins unready')
    proof_note = finalpins['proof_replacement']
    need((R/proof_note['path']).resolve() == evidence['proof_replacement'].resolve() and
         proof_note['sha256'] == sha(evidence['proof_replacement']), 'Successor proof evidence differs')
    def check_note(note):
        need(note['source'] == CHANGED_SOURCE and note['changed_declaration'] == CHANGED and
             note['old_source_sha256'] == old['source_sha256'][CHANGED_SOURCE] and
             note['source_sha256'] == sources[CHANGED_SOURCE] and note['preservation_evidence'] == proof_note,
             'Changed-proof successor note incomplete')
    old_stages = read(B/'verification/staged-drafts.json')
    stages = read(V/'staged-drafts.json')
    oldstage = {e['path']:e for e in old_stages};newstage = {e['path']:e for e in stages}
    drafts = {e['target']:e for e in app_inputs['drafts']}
    need(len(oldstage) == 84 and len(stages) == len(newstage) == 90 and len(drafts) == 6 and
         set(newstage) == set(oldstage)|set(drafts), 'Stage cohort differs')
    changed_stages = set()
    for path,e in newstage.items():
        need(sha(R/path) == e['sha256'], 'Historical stage source changed')
        link = e['integrated_successor']
        need(link['report'] == 'verification/concise-audit.json' and link['report_sha256'] == sha(report_path) and
             link['source_sha256'] == sources[link['path']], 'Stage successor stale')
        restored = deepcopy(e)
        if path in oldstage:
            before = oldstage[path];restored['integrated_successor'] = deepcopy(before['integrated_successor'])
            if path in CHANGED_STAGES:
                changed_stages.add(path)
                check_note(restored.pop('calibration_bisector_successor_note'))
                need(restored['historical_integrated_successors'] == before.get('historical_integrated_successors',[])+[before['integrated_successor']],
                     'Stage successor history not append-only')
                if 'historical_integrated_successors' in before:
                    restored['historical_integrated_successors'] = deepcopy(before['historical_integrated_successors'])
                else:
                    restored.pop('historical_integrated_successors')
            need(restored == before, 'Old stage changed outside reviewed successor fields')
        else:
            draft = drafts[path]
            need(e['historical_check_status'] == 'checked-staging-only-main-integration-pending' and
                 e['historical_scope'] == draft['scope'] and e['status'] == 'historical-checked-draft-with-integrated-successor' and
                 link['path'] == draft['intended_successor'], 'New stage lost original checked status/scope')
            need(e['sha256'] == draft['sha256'] and e['source_copy'] == draft['source'] and
                 e['verification_manifest'] == draft['verification_manifest'], 'New stage source/proof evidence differs')
    need(changed_stages == CHANGED_STAGES, 'Wrong old-stage proof replacement set')
    actual = {p.name:read(p) for p in V.glob('integration-*.json')
              if isinstance(read(p),dict) and 'main_integration_audit' in read(p)}
    oldtop = {Path(p).name:read(B/p) for p in baseline['manifest_current_links']}
    need(len(actual) == 39 and set(actual) == set(oldtop)|set(NEW_TOPS), 'Linked manifest cohort differs')
    changed_tops = set()
    for name,data in actual.items():
        link = data['main_integration_audit']
        need(link['report'] == 'verification/concise-audit.json' and link['report_sha256'] == sha(report_path) and
             all(sources[p] == h for p,h in link['source_sha256'].items()), 'Top manifest current link stale')
        if name in oldtop:
            before = oldtop[name];restored = deepcopy(data)
            need(data['historical_main_integration_audits'] == before.get('historical_main_integration_audits',[])+[before['main_integration_audit']],
                 'Top audit history not append-only')
            frozen_ref = restored.pop('pre_calibration_bisector_manifest')
            need(sha(R/frozen_ref['path']) == frozen_ref['sha256'] == baseline['manifest_current_links']['verification/'+name],
                 'Historical top snapshot changed')
            checkpoint = restored.pop('calibration_bisector_checkpoint')
            need(checkpoint['report_sha256'] == sha(report_path), 'Historical top checkpoint link stale')
            changed_paths = {p for p,h in before['main_integration_audit']['source_sha256'].items() if link['source_sha256'][p] != h}
            need(set(link['source_sha256']) == set(before['main_integration_audit']['source_sha256']), 'Old top source scope changed')
            if name in CHANGED_TOPS:
                changed_tops.add(name);need(changed_paths == {CHANGED_SOURCE}, 'Wrong changed top source')
                check_note(restored.pop('calibration_bisector_proof_successor'))
            else:
                need(changed_paths == set(), 'Unexpected old top source replacement')
            restored['main_integration_audit'] = deepcopy(before['main_integration_audit'])
            if 'historical_main_integration_audits' in before:
                restored['historical_main_integration_audits'] = deepcopy(before['historical_main_integration_audits'])
            else:
                restored.pop('historical_main_integration_audits')
            need(restored == before, 'Old historical claims changed: '+name)
        else:
            frozen = read(V/NEW_TOPS[name]/'manifest.json')
            restored = deepcopy(data)
            restored.pop('main_integration_audit')
            need(restored.pop('historical_direct_check_status') == frozen['status'], 'Original new-package status lost')
            restored['status'] = frozen['status']
            if name == 'integration-constructive-scope-completeness.json':
                need(restored.pop('proof_replacement') == proof_note and frozen['replacement_included'] is False,
                     'Canonical scope package silently absorbs later proof replacement')
            need(restored == frozen, 'Frozen new proof package claims overwritten')
    need(changed_tops == CHANGED_TOPS, 'Wrong old manifest proof-successor set')
    checks.append('All90 historical stages and39 manifest links reconcile;36 predecessor manifests retain their claims and exactly two old links/stages record the proved successor')

    snapshot_path = R/'provenance/source-snapshot.json'
    snapshot = read(snapshot_path)
    need(sha(snapshot_path) == baseline['files']['provenance/source-snapshot.json'] ==
         adjustment['provenance_snapshot_sha256'] == metadata_review['provenance_snapshot_sha256'],
         'Historical source snapshot was rewritten')
    need(len(snapshot['files']) == 1830, 'Original snapshot census changed')
    metadata = {p for p in snapshot['files'] if Path(p).name == '.DS_Store'}
    need(len(metadata) == 7 and sorted(metadata) == adjustment['recorded_metadata_paths'] ==
         metadata_review['exact_recorded_metadata_paths'], 'Metadata scope changed')
    def observe(base, expected):
        parts = {'changed':[],'missing':[],'symlinks':[]}
        for relative,h in expected.items():
            path = base/relative
            if not path.is_file():
                parts['missing'].append(relative)
            elif path.is_symlink():
                parts['symlinks'].append(relative)
            elif sha(path) != h:
                parts['changed'].append(relative)
        return {'files_checked':len(expected),**parts,'unchanged':not any(parts.values())}
    raw_original = observe(Path(snapshot['source']),snapshot['files'])
    need(raw_original == report['original_snapshot'], 'Raw original-source observations changed after audit')
    classified = report['original_snapshot_classification']
    for key,paths in [('metadata',metadata),('non_metadata',set(snapshot['files'])-metadata)]:
        parts = {k:[p for p in raw_original[k] if p in paths] for k in ['changed','missing','symlinks']}
        expected = {'files_checked':len(paths),**parts,'unchanged':not any(parts.values())}
        need(classified[key] == expected, 'Original snapshot classification differs from raw observations')
    need(classified['metadata_paths'] == sorted(metadata) and
         classified['non_metadata']['files_checked'] == 1823 and classified['non_metadata']['unchanged'],
         'Nonmetadata original source changed')
    drk = {p:h for p,h in snapshot['files'].items() if p == 'Drk.lean' or p.startswith('Drk/')}
    copied = observe(R,drk)
    need(len(drk) == 461 and copied == report['copied_drk_snapshot'] and copied['unchanged'],
         'Copied Drk changed, including metadata')
    need(sha(V/'foundation-core-audit.json') == baseline['files']['verification/foundation-core-audit.json'], 'Independent foundation changed')
    foundation = read(V/'foundation-core-audit.json')
    need(foundation['status'] == 'passed' and foundation['axiom_union'] == [] and
         (foundation['declaration_count'],foundation['theorem_count'],len(foundation['module_counts'])) == (549,186,11),
         'Independent foundation scope differs')
    need(all(sources[p] == h for p,h in foundation['source_sha256'].items()), 'Foundation sources stale')
    rec,fresh = read(evidence['reconciliation']),read(evidence['freshness'])
    need(rec['status'] == fresh['status'] == 'passed' and rec['goal_status'] == fresh['goal_status'] == 'active', 'Finalization status differs')
    need(rec['report_sha256'] == fresh['main_report_sha256'] == sha(report_path) and rec['source_sha256'] == sources and
         fresh['reconciliation_sha256'] == sha(evidence['reconciliation']), 'Finalization source/report bindings stale')
    counts = {'public_theorems':report['theorem_count'],'owned_declarations':len(owned),
        'owned_theorems':sum(r['kind']=='theorem' for r in owned.values()),
        'certificate_routes':len(report['certificate_route_audit']),'construction_routes':len(geometry['routes']),
        'checker_executables':len(report['checker_replacement_audit']['executables']),
        'checker_equivalences':len(report['checker_replacement_audit']['equivalences']),
        'membership_definitions':len(report['membership_implementation_audit']['definitions']),
        'membership_equivalences':len(report['membership_implementation_audit']['equivalences']),
        'witness_codes':len(report['witness_implementation_audit']['code_definitions']),
        'witness_equivalences':len(report['witness_implementation_audit']['equivalences']),
        'witness_consumers':len(report['witness_implementation_audit']['witness_consumers']),
        'direct_witness_routes':len(report['witness_implementation_audit']['direct_proofs']),
        'numeric_soundness_routes':len(report['numeric_soundness_audit']['routes']),
        'structural_membership_routes':len(report['structural_solution_audit']['routes']),
        'domain_frame_routes':len(report['domain_frame_audit']['routes']),
        'scope_frame_bisector_routes':len(report['scope_frame_bisector_audit']['routes']),
        'calibration_bisector_routes':len(newaudit['routes'])}
    need(all(rec[k] == v and fresh[k] == v for k,v in counts.items()), 'Finalization dynamic counts differ')
    need((rec['source_files'],rec['staged_total'],rec['staged_integrated'],rec['pending_staged'],rec['main_linked_manifests'],
          rec['ledger_whole'],rec['ledger_components'],rec['checked_corrections']) == (111,90,90,0,39,35,136,3), 'Reconciliation totals differ')
    need((fresh['source_files'],fresh['staged_records'],fresh['staged_integrated'],fresh['pending_staged'],fresh['main_linked_manifests'],
          fresh['source_whole'],fresh['source_components'],fresh['separate_corrections']) == (111,90,90,0,39,35,136,3), 'Freshness totals differ')
    need(rec['copied_Drk_unchanged'] is True, 'Reconciliation copied Drk fact differs')
    for record in [rec,fresh]:
        need(record['original_snapshot'] == raw_original and
             record['original_snapshot_unchanged'] == raw_original['unchanged'] and
             record['original_snapshot_classification'] == classified and
             record['original_nonmetadata_unchanged'] is True and
             record['original_metadata_changes'] == classified['metadata']['changed'] and
             record['snapshot_metadata_adjustment'] == finalpins['snapshot_metadata_adjustment'] ==
                 {'path':str(evidence['metadata_adjustment'].relative_to(R)),
                  'sha256':sha(evidence['metadata_adjustment'])}, 'Final metadata facts or adjustment lineage differ')
        need(record['snapshot_helper_sha256'] == sha(finalizer/'metadata_snapshot.py') and
             record['metadata_aware_review'] == finalpins['metadata_aware_review'], 'Metadata-aware helper binding differs')
        review_pin = record['metadata_aware_review']
        need(sha(R/review_pin['path']) == review_pin['sha256'], 'Metadata-aware finalizer review changed')
        need(record['source_ledger_report_sha256'] == sha(evidence['source_ledger_report']) and
             record['foundation_report_sha256'] == sha(V/'foundation-core-audit.json') and
             record['type_boundary_sha256'] == sha(evidence['type_boundary']), 'Finalization evidence references stale')
        need(set(record['linked_manifests']) == {'verification/'+name for name in actual}, 'Final linked inventory differs')
    for key,name in [('finalizer_sha256','finalize_checkpoint.py'),('common_guards_sha256','checkpoint_common.py'),
                     ('documentation_helper_sha256','documentation.py'),('input_pins_sha256','checkpoint-inputs.json')]:
        need(rec[key] == sha(finalizer/name), 'Finalizer helper changed: '+name)
    need(fresh['helper_sha256'] == sha(finalizer/'check_final_freshness.py') and
         fresh['input_pins_sha256'] == sha(evidence['finalizer_inputs']), 'Freshness helper/pins changed')
    need(set(rec['documentation_sha256']) == {'README.md','docs/foundations-audit.md','docs/concise-obligations.md',
        'docs/compact-dual-source-ledger.md','docs/next-algebraic-mappings.md'}, 'Final documentation cohort differs')
    for path,h in rec['documentation_sha256'].items():
        need(sha(R/path) == h, 'Final documentation changed')
    need(sha(report_path) == pins['main_report_sha256'] and all(sha(R/p) == h for p,h in sources.items()), 'End-of-review source/report drift')
    checks.append('Historical1830-file hash manifest preserved;1823 original nonmetadata files and all461 copied Drk files unchanged; seven metadata files separately and factually reported;11-module foundation unchanged and goal active')
    result = {'status':'independent-read-only-final-state-review-passed','time_utc':datetime.now(timezone.utc).isoformat(),
        'main_report_sha256':sha(report_path),'checks_passed':checks,'source_files':111,'old_owned_compiled_types_compared':4103,
        'old_raw_exact_type_count':types['raw_exact_type_count'],'new_owned_declarations':152,'owned_declarations':len(owned),
        'public_theorems':report['theorem_count'],'source_whole':35,'source_components':136,'checked_corrections':3,
        'staged_integrated':90,'linked_manifests':39,'review_script_sha256':sha(Path(__file__)),
        'review_inputs_sha256':sha(args.inputs),'goal_status':'active',
        'original_snapshot':raw_original,'original_snapshot_classification':classified,
        'copied_drk_snapshot':copied,
        'scope':'Current111-source checkpoint only; no separately developed future Nat-order package is promoted or counted.',
        'evidence_sha256':{str(p.relative_to(R)):sha(p) for p in [report_path,ledger_path,*evidence.values()]}}
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'output':str(args.output),'sha256':sha(args.output),'checks':len(checks)},indent=2))

if __name__ == '__main__':
    main()
