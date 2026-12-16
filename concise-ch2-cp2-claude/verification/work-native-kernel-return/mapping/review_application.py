"""Independent concrete35-write reconstruction; writes private approval only."""
from pathlib import Path
import hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');N=R/'verification/work-native-kernel-return';B=R/'verification/native-kernel-return-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());dump=lambda v:(json.dumps(v,indent=2)+'\n').encode();digest=lambda v:hashlib.sha256(v).hexdigest()
i=read(N/'application-inputs.json');p=read(N/'application-prepared.json');b=read(B/'manifest.json')
assert i['ready'] and i['pending']==[] and sha(B/'manifest.json')==i['baseline_manifest_sha256']
assert set(b['files'])==set(b['source_origins'])
for path,h in b['files'].items():assert sha(B/path)==sha(R/b['source_origins'][path])==h,path
for path,h in i['evidence'].items():assert sha(R/path)==h,path
assert p['status']=='prepared-dry-run' and p['application_inputs_sha256']==sha(N/'application-inputs.json') and p['application_script_sha256']==sha(N/'apply_candidate.py')
cohort=read(R/i['source_cohort']['path']);assert sha(R/i['source_cohort']['path'])==i['source_cohort']['sha256'] and len(cohort['sources'])==155
assert p['before_sources']==b['source_sha256'] and len(p['before_sources'])==140
assert {k for k,v in b['source_sha256'].items() if cohort['sources'][k]!=v}=={'Concise.lean'}
review=read(R/i['checker_review']);assert review['status']=='passed' and review['unresolved']==[] and review['ready_for_main_application'] and review['old_route_records_replayed']==930
assert review['reviewed_checker_sha256']==i['checker_candidate']['sha256'] and review['reviewed_foundation_checker_sha256']==i['foundation_checker_candidate']['sha256']
assert p['source_count']==155 and p['new_modules']==15 and p['replaced_module_sources']==p['changed_old_proof_bodies']==0 and p['stages']==141
stages=read(B/'verification/staged-drafts.json');assert len(stages)==126;changes={};names=[]
assert i['sources']==cohort['new_source_records'] and len(i['sources'])==15
for s in i['sources']:
 target=s['target'];stage=s['stage'];name=Path(target).stem;names.append(name)
 assert target=='Concise/'+name+'.lean' and stage=='staging/'+name+'Draft.lean'
 assert s['before_sha256'] is None and not (R/target).exists() and not (R/stage).exists()
 assert sha(R/s['source'])==s['sha256']==cohort['sources'][target]
 changes[target]=changes[stage]=s['sha256']
 stages.append({'path':stage,'sha256':s['sha256'],'source_copy':str(R/s['source']),'status':'checked-staging-only-main-integration-pending','scope':i['scope'],'verification_manifest':i['candidate_audit'],'intended_successor':target})
assert len(set(names))==15
old=(B/'Concise.lean').read_text().splitlines();new=(R/i['umbrella_candidate']['path']).read_text().splitlines();at=old.index('/-! Concise checked interface to the snapshotted CH²/CP² construction.')
assert new==old[:at]+['import Concise.'+n for n in names]+['']+old[at:]
assert sha(R/i['umbrella_candidate']['path'])==i['umbrella_candidate']['sha256']==cohort['sources']['Concise.lean']
changes['Concise.lean']=i['umbrella_candidate']['sha256']
for key,target in [('checker_candidate','scripts/check_concise.py'),('foundation_checker_candidate','scripts/check_foundation_core.py')]:
 assert sha(R/i[key]['path'])==i[key]['sha256'];changes[target]=i[key]['sha256']
changes['verification/staged-drafts.json']=digest(dump(stages))
t=i['top_manifest'];assert t['target']=='verification/integration-native-kernel-return.json' and not (R/t['target']).exists();top=read(R/t['source'])
assert sha(R/t['source'])==t['sha256'] and top['ready'] and top['pending']==[]
assert top['source_sha256']=={s['target']:s['sha256'] for s in i['sources']}
changes[t['target']]=t['sha256'];assert len(changes)==35 and changes==p['changes'] and len(stages)==141
assert {k for k in changes if k.endswith('.lean') and not k.startswith('staging/')}=={'Concise.lean'}|set(top['source_sha256'])
for check in i['required_evidence_checks']:
 v=read(R/check['path']);assert all(v[k]==expected for k,expected in check['equals'].items())
for package in i['package_manifests']:
 mp=R/package['path'];assert sha(mp)==package['sha256']
 for rel,h in read(mp)['files'].items():assert sha(mp.parent/rel)==h
out={'status':'passed','unresolved':[],'application_inputs_sha256':sha(N/'application-inputs.json'),'application_script_sha256':sha(N/'apply_candidate.py'),'application_prepared_sha256':sha(N/'application-prepared.json'),'review_helper_sha256':sha(Path(__file__)),'changes':changes,'reviewed_write_count':35,'old_source_count':140,'new_source_count':155,'preserved_old_mathematical_sources':139,'old_source_changes':['Concise.lean'],'old_proof_body_changes':0,'stages':141,'old_stages_preserved_exactly':126,'top_links_after_application':44,'baseline_files_and_live_origins_rehashed':415,'source_ledger_changed':False,'main_audit_execution_claimed':False,'foundation_audit_execution_claimed':False,'scope':'Independent read-only reconstruction of every concrete target byte/hash, complete current baseline/evidence binding, exact fifteen source/stage pairs plus umbrella/checkers/stages/newtop. Root may apply these35 writes; fresh main and foundation audits remain mandatory.','main_files_written':False,'original_files_written':False}
target=N/'application-review.json';assert not target.exists();target.write_text(json.dumps(out,indent=2)+'\n');print(sha(target))
