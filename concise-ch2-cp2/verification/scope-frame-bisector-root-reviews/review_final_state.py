"""Independent read-only review of the completed additive checkpoint."""
from pathlib import Path
from datetime import datetime, timezone
import argparse
import copy
import hashlib
import json

R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
V=R/'verification'
B=V/'scope-frame-bisector-baseline'
Q=Path(__file__).parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())

def need(test,message):
    if not test: raise RuntimeError(message)

def strip_refresh(value):
    if isinstance(value,dict):
        return {k:strip_refresh(v) for k,v in value.items()
                if k not in ('verification_report_sha256','verification_audit_started_utc')}
    if isinstance(value,list): return [strip_refresh(v) for v in value]
    return value

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--report-sha256',required=True)
    parser.add_argument('--output',required=True,type=Path)
    args=parser.parse_args()
    need(not args.output.resolve().is_relative_to(R),'Review output must be private')
    checks=[]
    def passed(message): checks.append(message)
    need(sha(B/'manifest.json')=='6f7a0696a44a37a2a1b0345edae50c8b642abd830d814e70bc4bf3a0c4451f61','Changed baseline manifest')
    baseline=read(B/'manifest.json')
    for p,h in baseline['files'].items(): need(sha(B/p)==h,'Changed immutable baseline: '+p)
    old=read(B/'verification/concise-audit.json')
    rp=V/'concise-audit.json'; report=read(rp)
    need(sha(rp)==args.report_sha256 and report['status']=='passed','Fresh report hash/status differs')
    need(report['audit_script_sha256']==sha(R/'scripts/check_concise.py')==
         'a002ab958d6cab3d35bed03d7787b49c95c69a01be37833171d63ee299924680','Checker changed')
    for p,h in report['audit_helpers_sha256'].items(): need(sha(R/p)==h,'Audit helper changed')
    current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
    need(current==report['source_sha256'] and len(current)==106,'Full source cohort differs')
    expected_new={'Concise/FrameCompletionExtension.lean','Concise/BisectorDescent.lean',
                  'Concise/ConstructiveScope.lean','Concise/ConstructiveScopeBridge.lean'}
    need(set(current)-set(old['source_sha256'])==expected_new,'Wrong source additions')
    candidate_sources={
        'Concise/FrameCompletionExtension.lean':'frame-completion-extension-checkpoint',
        'Concise/BisectorDescent.lean':'bisector-descent-checkpoint',
        'Concise/ConstructiveScope.lean':'constructive-scope-checkpoint',
        'Concise/ConstructiveScopeBridge.lean':'constructive-scope-checkpoint'}
    application=read(V/'scope-frame-bisector-root-reviews/application-inputs.json')
    need(application['ready'] is True,'Application pins were not approved by the checker review')
    pinned_sources={e['target']:e['sha256'] for e in application['sources']}
    need(set(pinned_sources)==expected_new,'Wrong pinned candidate cohort')
    for p,folder in candidate_sources.items():
        need(current[p]==pinned_sources[p]==sha(V/folder/p),'Canonical source differs from frozen candidate: '+p)
    need({p for p,h in old['source_sha256'].items() if current[p]!=h}=={'Concise.lean'},'Old proof source changed')
    old_entry=(B/'Concise.lean').read_text().splitlines()
    entry=(R/'Concise.lean').read_text().splitlines()
    imports={'import '+p[:-5].replace('/','.') for p in expected_new}
    need([s for s in entry if s and s not in imports]==[s for s in old_entry if s],'Umbrella changed beyond imports/spacing')
    for p in expected_new:
        need(entry.count('import '+p[:-5].replace('/','.'))==1,'Missing or duplicate new import')
    passed('Fresh exact106-source audit; all101 old proof modules unchanged and only four imports added')

    dep=read(R/report['dependency_report']); rows={r['name']:r for r in dep['declarations']}
    need(len(rows)==len(dep['declarations']),'Duplicate declaration inventory')
    for p,h in dep['reachable_source_sha256'].items(): need(sha(R/p)==h,'Dependency source changed')
    olddep=read(B/'verification/concise-dependencies.json')
    own=lambda row: row['module']=='Concise' or row['module'].startswith('Concise.')
    oldowned={r['name']:r for r in olddep['declarations'] if own(r)}
    for n,r in oldowned.items(): need(rows.get(n)==r,'Old compiled declaration contract or references changed: '+n)
    contracts=read(V/'scope-frame-bisector-root-reviews/expected-owned-contract.json')
    additions={n:{**v,'module':mod} for mod,defs in contracts.items() for n,v in defs.items()}
    owned={n:r for n,r in rows.items() if own(r)}
    need(set(owned)==set(oldowned)|set(additions) and not set(oldowned)&set(additions),'Owned census delta differs')
    for module,expected in contracts.items():
        actual={n:{'kind':r['kind'],'axioms':sorted(r['axioms'])} for n,r in owned.items() if r['module']==module}
        need(actual==expected and all(owned[n]['axioms_audited'] for n in expected),'New owned contract differs: '+module)
    g=report['scope_frame_bisector_audit']
    need(g['route_counts']=={'constructive_scope':6,'frame_extension':7,'bisector_descent':5},'New route counts differ')
    need(len(g['routes'])==18 and g['constructive_scope_owned_exclusions']['declarations_checked']==103,'Missing routes or all-owned exclusions')
    need(g['constructive_scope_owned_exclusions']['empty_owned_declarations']==35 and
         len(g['constructive_scope_owned_exclusions']['source_executables'])==7,'Constructive scope gates incomplete')
    need(rows['Concise.FrameCompletion.numberLine.eq_1']['module']=='Concise.FrameCompletionExtension','Wrong generated foreign owner')
    for key in ['certificate_route_audit','checker_replacement_audit','membership_implementation_audit',
                'witness_implementation_audit','numeric_soundness_audit','structural_solution_audit','domain_frame_audit']:
        need(report[key]==old[key],'Existing audit result changed: '+key)
    oldroutes=old['geometric_construction_audit']['routes']; newroutes=report['geometric_construction_audit']['routes']
    need(all(newroutes[n]==v for n,v in oldroutes.items()) and len(newroutes)==len(oldroutes)+12,'Old construction routes changed or additions incomplete')
    for n,v in g['routes'].items():
        if v['group']!='constructive_scope':
            need(newroutes[n]=={k:v[k] for k in ['local_dependency_count','required_present','forbidden_absent']},'New geometry result differs')
    need(report['import_report']['zfc_modules']==[],'ZFC import inventory changed')
    need(set(report['axiom_union'])=={'propext','Quot.sound','Classical.choice'},'Main axiom union differs')
    passed('Exact175 owned additions,18 routes,103 scope exclusions; all old owned contracts and verification gates preserved')

    for name in ['frame-completion-extension-checkpoint','bisector-descent-checkpoint','constructive-scope-checkpoint',
                 'scope-frame-bisector-root-reviews','bisector-descent-mapping']:
        relocation=read(V/name/'relocation.json')
        for e in relocation['files']: need(sha(R/e['path'])==e['sha256'],'Preserved evidence changed: '+e['path'])
    snapshot=read(R/'provenance/source-snapshot.json')
    for p,h in snapshot['files'].items(): need(sha(Path(snapshot['source'])/p)==h,'Original snapshot changed')
    for p,h in snapshot['files'].items():
        if p=='Drk.lean' or p.startswith('Drk/'): need(sha(R/p)==h,'Copied Drk changed')
    need(sha(V/'foundation-core-audit.json')==baseline['files']['verification/foundation-core-audit.json'],'Independent foundation changed')
    passed('Preserved proof artifacts, original snapshot, copied Drk and independent foundation are unchanged')

    ledger=read(R/'provenance/compact-dual-source-ledger.json'); previous=read(B/'provenance/compact-dual-source-ledger.json')
    target='CDI:signed-polarity-and-bisectors:proposition:projective-descent-of-bisectors'
    before=[e for e in previous['environments'] if e['id']==target]
    after=[e for e in ledger['environments'] if e['id']==target]
    need(len(before)==len(after)==1 and before[0]['concise_status']=='open-to-map','Baseline bisector row differs')
    row=after[0]; need(row['concise_status']=='proved-in-concise','Bisector whole not mapped')
    need(len(row['covered_components'])==1,'Wrong bisector component delta')
    cor=row['correspondence']; need(cor['coverage']=='full-named-assertion' and not cor['unmatched_source_clauses'],'Incomplete bisector coverage')
    for item in [cor,*row['covered_components']]:
        internal=item['internal_solution_membership']
        need(internal['status']=='not-certified' and internal['formula'] is None and
             internal['certificate'] is None,'Whole bisector internal membership overstated')
    restored=copy.deepcopy(ledger)
    restored['environments'][next(i for i,e in enumerate(restored['environments']) if e['id']==target)]=before[0]
    need(strip_refresh(restored)==strip_refresh(previous),'Ledger changed beyond one bisector row and proof-report metadata')
    lreport=read(V/'source-ledger-audit.json')
    need(lreport['status']=='passed','Source ledger audit failed')
    need(lreport['ledger_sha256']==sha(R/'provenance/compact-dual-source-ledger.json') and
         lreport['concise_audit_sha256']==args.report_sha256 and
         lreport['audit_script_sha256']==sha(R/'scripts/check_source_ledger.py')==
           baseline['files']['scripts/check_source_ledger.py'],'Source-ledger report is stale')
    need((lreport['named_environment_count'],lreport['unnumbered_item_count'],
          lreport['whole_assertions_proved'],lreport['checked_component_records'],
          lreport['checked_correction_records'])==(305,390,33,134,3),'Source-ledger totals differ')
    need(sum(e['concise_status']=='proved-in-concise' for e in ledger['environments'])==33,'Whole count differs')
    need(sum(len(e['covered_components']) for e in ledger['environments'])==134,'Component count differs')
    passed('One exact bisector proposition added; all other source meanings/statuses and three correction records preserved')

    oldlinks=read(B/'verification/integration-domain-frame-final-state-review.json')['manifest_current_links']
    actual={p.name:read(p) for p in V.glob('integration-*.json') if isinstance(read(p),dict) and 'main_integration_audit' in read(p)}
    newtops={'integration-frame-completion-extension.json':'frame-completion-extension-checkpoint',
             'integration-bisector-descent.json':'bisector-descent-checkpoint',
             'integration-constructive-scope.json':'constructive-scope-checkpoint'}
    need(set(actual)=={Path(p).name for p in oldlinks}|set(newtops) and len(actual)==36,'Top manifest census differs')
    for p in oldlinks:
        prior=read(B/p); now=actual[Path(p).name]
        for k,v in prior.items():
            if k not in ('main_integration_audit','historical_main_integration_audits'): need(now[k]==v,'Historical claim changed: '+p+':'+k)
        need(now['historical_main_integration_audits']==prior.get('historical_main_integration_audits',[])+[prior['main_integration_audit']],'Integration history not append-only')
        need(now['main_integration_audit']['source_sha256']==prior['main_integration_audit']['source_sha256'],'Old source linkage changed')
        need(set(now)==set(prior)|{'historical_main_integration_audits','pre_scope_frame_bisector_manifest','scope_frame_bisector_checkpoint'},'Unexpected old manifest fields')
    for name,folder in newtops.items():
        prior=read(V/folder/'manifest.json'); now=actual[name]
        need(now['historical_direct_check_status']==prior['status'],'Original private status lost')
        need(all(now[k]==v for k,v in prior.items() if k!='status'),'Private proof evidence overwritten')
    for name,now in actual.items():
        link=now['main_integration_audit']
        need(link['report']=='verification/concise-audit.json' and link['report_sha256']==args.report_sha256,'Stale integration link')
        need(all(current[p]==h for p,h in link['source_sha256'].items()),'Stale integration source')
    stages=read(V/'staged-drafts.json'); oldstages=read(B/'verification/staged-drafts.json')
    need(len(stages)==84 and len(oldstages)==80,'Staged count differs')
    for e in stages:
        need(sha(R/e['path'])==e['sha256'],'Stage bytes changed')
        link=e['integrated_successor']; need(link['report_sha256']==args.report_sha256 and current[link['path']]==link['source_sha256'],'Stale stage successor')
    oldby={e['path']:e for e in oldstages}; newby={e['path']:e for e in stages}
    for p,e in oldby.items():
        n=copy.deepcopy(newby[p]); n['integrated_successor']=e['integrated_successor']
        need(n==e,'Old stage metadata changed beyond current report link')
    passed('All84 staged files and36 current manifest links reconcile; all33 historical manifests retain original claims')

    rec=read(V/'integration-scope-frame-bisector-reconciliation.json')
    fresh=read(V/'integration-scope-frame-bisector-final-freshness.json')
    need(rec['status']=='passed' and fresh['status']=='passed','Finalization reports failed')
    need(rec['goal_status']==fresh['goal_status']=='active','Goal scope overstated')
    need(rec['report_sha256']==fresh['main_report_sha256']==args.report_sha256 and
         rec['source_sha256']==current,'Finalization report/source references stale')
    need(fresh['reconciliation_sha256']==sha(V/'integration-scope-frame-bisector-reconciliation.json'),
         'Freshness reconciliation link stale')
    for output in [rec,fresh]:
        need(output['source_ledger_report_sha256']==sha(V/'source-ledger-audit.json') and
             output['foundation_report_sha256']==sha(V/'foundation-core-audit.json'),'Finalization audit references stale')
    counts={
        'public_theorems':report['theorem_count'],
        'owned_declarations':report['owned_declaration_audit']['declaration_count'],
        'owned_theorems':report['owned_declaration_audit']['theorem_count'],
        'certificate_routes':len(report['certificate_route_audit']),
        'construction_routes':len(report['geometric_construction_audit']['routes']),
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
        'scope_frame_bisector_routes':len(g['routes'])}
    need(all(rec[k]==v and fresh[k]==v for k,v in counts.items()),'Finalization dynamic totals differ')
    need((rec['source_files'],rec['staged_total'],rec['staged_integrated'],rec['pending_staged'],
          rec['main_linked_manifests'],rec['ledger_whole'],rec['ledger_components'],rec['checked_corrections'])==
         (106,84,84,0,36,33,134,3),'Reconciliation fixed scope differs')
    need((fresh['source_files'],fresh['staged_records'],fresh['staged_integrated'],fresh['pending_staged'],
          fresh['source_whole'],fresh['source_components'],fresh['separate_corrections'])==
         (106,84,84,0,33,134,3),'Freshness fixed scope differs')
    need(set(fresh['linked_manifests'])=={'verification/'+n for n in actual},'Freshness linked inventory differs')
    need(set(rec['linked_manifests'])==set(fresh['linked_manifests']),'Reconciliation linked inventory differs')
    D=V/'scope-frame-bisector-finalizer'
    for key,name in [('finalizer_sha256','finalize_checkpoint.py'),('common_guards_sha256','checkpoint_common.py'),
                     ('documentation_helper_sha256','documentation.py'),('input_pins_sha256','checkpoint-inputs.json')]:
        need(rec[key]==sha(D/name),'Finalization helper changed: '+name)
    need(fresh['helper_sha256']==sha(D/'check_final_freshness.py'),'Freshness helper changed')
    need(set(rec['documentation_sha256'])=={'README.md','docs/foundations-audit.md','docs/concise-obligations.md',
         'docs/compact-dual-source-ledger.md','docs/next-algebraic-mappings.md'},'Documentation inventory differs')
    for p,h in rec['documentation_sha256'].items(): need(sha(R/p)==h,'Finalized documentation changed')
    need(sha(rp)==args.report_sha256,'Main report changed during review')
    need(all(sha(R/p)==h for p,h in current.items()),'Source changed during review')
    passed('Final documentation hashes, active goal and end-of-review source/report freshness verified')
    result={'status':'independent-read-only-final-state-review-passed','time_utc':datetime.now(timezone.utc).isoformat(),
        'main_report_sha256':args.report_sha256,'checks_passed':checks,'source_files':106,
        'new_owned_declarations':len(additions),'owned_declarations':len(owned),'public_theorems':report['theorem_count'],
        'source_whole':33,'source_components':134,'checked_corrections':3,'staged_integrated':84,'linked_manifests':36,
        'review_script_sha256':sha(Path(__file__)),'goal_status':'active',
        'evidence_sha256':{str(p.relative_to(R)):sha(p) for p in [rp,R/'provenance/compact-dual-source-ledger.json',
            V/'source-ledger-audit.json',V/'integration-scope-frame-bisector-reconciliation.json',V/'integration-scope-frame-bisector-final-freshness.json']}}
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'output':str(args.output),'sha256':sha(args.output),'checks':len(checks)},indent=2))

if __name__=='__main__': main()
