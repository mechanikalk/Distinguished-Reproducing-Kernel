"""Freeze authoritative completed140 state; no main/original mutation or prospective census."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Y=R/'verification/work-native-kernel-return';D=Y/'mapping';N=R/'verification/work-native-datum-clauses';B=R/'verification/native-kernel-return-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());rel=lambda p:str(p.relative_to(R))
checkpoint_path=N/'completed-checkpoint.json';private_path=Y/'completed-private-checkpoint.json'
assert sha(checkpoint_path)=='1fd4133adec75d47226cbf51b2cf497eefc22bf3874f9c68f6f1d639b57b7f2e'
assert sha(private_path)=='9a27eb6560d07ba95af656997f457d7a7936762af111c3af7f378f02347bd5ad'
checkpoint=read(checkpoint_path);private=read(private_path)
assert checkpoint['status']=='main140-checkpoint-complete-goal-active' and private['status']=='private-kernel-return-checkpoint-complete-goal-active'
for c in [checkpoint,private]:
 for p,h in c['files_sha256'].items():assert sha(R/p)==h,p
for item in ['next_datum_inventory','next_native_proof_target']:
 r=checkpoint[item];assert sha(R/r['path'])==r['sha256']
report_path=R/'verification/concise-audit.json';report=read(report_path)
assert sha(report_path)=='080969340e6d7afbc9c23825f3ab3fb613d562bb1696b21992324c0a4537411b'
rec_path=R/'verification/integration-native-datum-clauses-reconciliation.json';fresh_path=R/'verification/integration-native-datum-clauses-final-freshness.json';review_path=N/'independent-final-state/final-state-review.json'
rec,fresh,review=map(read,[rec_path,fresh_path,review_path]);assert report['status']==rec['status']==fresh['status']=='passed' and review['status']=='passed-independent-final-state-review' and review['unresolved']==[]
for p,h in review['evidence_sha256'].items():assert sha(R/p)==h,p
assert rec['goal_status']==fresh['goal_status']==review['goal_status']=='active'
sources={rel(p):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]};assert len(sources)==140 and sources==report['source_sha256']==checkpoint['source_sha256']
raw_path=R/'verification/concise-dependencies-raw.json';raw=read(raw_path);assert sha(raw_path)=='bcbaa11a7a2874356f54731fc84b5988eb91488b4983088976e4eb56787308ba'
assert len(raw)==len({r['name'] for r in raw})==12162
owned=[r for r in raw if r['module']=='Concise' or r['module'].startswith('Concise.')];assert len(owned)==5519 and sum(r['kind']=='theorem' for r in owned)==3790 and all(r['axioms_audited'] for r in owned)
assert report['theorem_count']==3480 and report['core_theorem_count']==497 and report['core_axiom_union']==[] and set(report['axiom_union'])=={'Classical.choice','Quot.sound','propext'} and report['import_report']['zfc_modules']==[]
assert report['audit_script_sha256']==sha(R/'scripts/check_concise.py')
for p,h in report['audit_helpers_sha256'].items():assert sha(R/p)==h
foundation=read(R/'verification/foundation-core-audit.json');assert foundation['status']=='passed' and foundation['axiom_union']==[] and (len(foundation['module_counts']),foundation['declaration_count'],foundation['theorem_count'])==(18,1215,430)
assert all(sources[p]==h for p,h in foundation['source_sha256'].items())
def route_rows(v):
 if isinstance(v,dict):
  if 'local_dependency_count' in v and 'required_present' in v:yield v
  for child in v.values():yield from route_rows(child)
 elif isinstance(v,list):
  for child in v:yield from route_rows(child)
assert len(list(route_rows(report)))==review['all_current_route_records_rechecked']==930
assert len(report['native_datum_audit']['all_owned_routes'])==327
lr=read(R/'verification/source-ledger-audit.json');assert lr['named_environment_count']+lr['unnumbered_item_count']==695 and (lr['whole_assertions_proved'],lr['checked_component_records'],lr['checked_correction_records'])==(35,136,3)
assert lr['ledger_sha256']==sha(R/'provenance/compact-dual-source-ledger.json') and lr['concise_audit_sha256']==sha(report_path) and lr['audit_script_sha256']==sha(R/'scripts/check_source_ledger.py')
def compare(root,expected):
 changed=[];missing=[];symlinks=[]
 for p,h in expected.items():
  f=root/p
  if f.is_symlink():symlinks.append(p)
  elif not f.is_file():missing.append(p)
  elif sha(f)!=h:changed.append(p)
 return {'files_checked':len(expected),'changed':sorted(changed),'missing':sorted(missing),'symlinks':sorted(symlinks),'unchanged':not(changed or missing or symlinks)}
snapshot=read(R/'provenance/source-snapshot.json');metadata={p:h for p,h in snapshot['files'].items() if Path(p).name=='.DS_Store'};nonmeta={p:h for p,h in snapshot['files'].items() if p not in metadata};copied={p:h for p,h in snapshot['files'].items() if p=='Drk.lean' or p.startswith('Drk/')}
assert (len(snapshot['files']),len(nonmeta),len(metadata),len(copied))==(1830,1823,7,461)
assert compare(Path(snapshot['source']),snapshot['files'])==report['original_snapshot']
classification=report['original_snapshot_classification'];assert compare(Path(snapshot['source']),nonmeta)==classification['non_metadata'] and compare(Path(snapshot['source']),metadata)==classification['metadata'] and sorted(metadata)==classification['metadata_paths'] and classification['non_metadata']['unchanged']
assert compare(R,copied)==report['copied_drk_snapshot'] and report['copied_drk_snapshot']['unchanged']
stages=read(R/'verification/staged-drafts.json');stage_sources={s['path']:s['sha256'] for s in stages};assert len(stages)==len(stage_sources)==126
for s in stages:
 assert sha(R/s['path'])==s['sha256']
 for link in [s['integrated_successor'],*s.get('additional_integrated_successors',[])]:
  assert link['source_sha256']==sources[link['path']]
  if 'report_sha256' in link:assert link['report_sha256']==sha(report_path)
links={rel(p):sha(p) for p in sorted((R/'verification').glob('integration-*.json')) if isinstance(read(p),dict) and 'main_integration_audit' in read(p)};assert len(links)==43
for p in links:
 v=read(R/p)['main_integration_audit'];assert v['report_sha256']==sha(report_path) and all(sources[n]==h for n,h in v['source_sha256'].items())
pins={rel(p):sha(p) for p in [checkpoint_path,private_path,report_path,rec_path,fresh_path,review_path,raw_path,R/'verification/source-ledger-audit.json',R/'provenance/compact-dual-source-ledger.json']}
selected=set(checkpoint['files_sha256'])|set(private['files_sha256'])|set(sources)|set(stage_sources)|set(links)|set(pins)|set(review['evidence_sha256'])|set(report['audit_helpers_sha256'])
selected|={checkpoint[x]['path'] for x in ['next_datum_inventory','next_native_proof_target']}
selected|={'README.md','Makefile','lakefile.lean','lake-manifest.json','lean-toolchain','provenance/source-snapshot.json','scripts/check_concise.py','scripts/check_source_ledger.py','scripts/check_foundation_core.py','scripts/verification/ExportConciseDependencies.lean','verification/concise-audit.log','verification/concise-completeness-type-axioms.json','verification/concise-dependencies.json','verification/concise-imports.json','verification/concise-memo-axioms.json','verification/concise-signatures.txt','verification/foundation-core-audit.json','verification/foundation-core-audit.log','verification/foundation-core-axioms.json','verification/staged-drafts.json','verification/native-datum-clauses-baseline/manifest.json'}
selected|={rel(p) for p in (R/'docs').rglob('*.md') if p.is_file()}
selected|={rel(p) for p in (R/'scripts').glob('*foundation*') if p.is_file()}
for name in ['native-ideal','native-unique-pair','native-unique-pair-codecs','native-companion','native-datum-clauses-canonical','native-datum-clauses-preservation','native-datum-clauses-checker']:selected.add('verification/'+name+'-checkpoint/manifest.json')
for name in ['review_final_state.py','reviewer-inputs.json','execution-result.json']:selected.add(rel(N/'independent-final-state'/name))
for name in ['canonical-source-cohort.json','application-inputs.json','application-result.json','application-review.json','apply_candidate.py','run_main_audit.py','run_foundation_audit.py','run_finalization.py']:selected.add(rel(N/name))
for parent in [N/'mapping',N/'mapping/workflow']:
 selected|={rel(p) for p in parent.iterdir() if p.is_file() and p.suffix in {'.py','.json','.txt','.log'}}
selected.add(rel(Path(__file__)))
observed={p:sha(R/p) for p in sorted(selected)}
assert all((R/p).is_file() and not (R/p).is_symlink() for p in observed)
assert not B.exists(),'Never overwrite an immutable baseline';B.mkdir(parents=True)
for p,h in observed.items():
 target=B/p;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes((R/p).read_bytes());assert sha(target)==sha(R/p)==h,p
assert {rel(p):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}==sources
manifest={'status':'frozen-pre-native-kernel-return-integration-checkpoint','time_utc':datetime.now(timezone.utc).isoformat(),'main_report_sha256':sha(report_path),'source_sha256':sources,'source_count':140,'full_local_reference_graph':{'path':rel(raw_path),'sha256':sha(raw_path),'declarations':12162},'public_theorems':3480,'owned_declarations':5519,'owned_theorems':3790,'core_theorems':497,'core_axiom_union':[],'route_records':930,'additional_native_datum_owned_route_gates':327,'foundation_modules':18,'foundation_declarations':1215,'foundation_theorems':430,'source_records':695,'whole_assertions':35,'components':136,'corrections':3,'stages':126,'stage_source_sha256':stage_sources,'manifest_current_links':links,'main_linked_manifests':43,'final_state_pins':pins,'foundation_report_sha256':sha(R/'verification/foundation-core-audit.json'),'original_snapshot':report['original_snapshot'],'original_snapshot_classification':classification,'copied_drk_snapshot':report['copied_drk_snapshot'],'snapshot_scope':'All1830 recorded originals rehashed with raw metadata drift retained; strict1823 nonmetadata and461 copiedDrk unchanged. No original file or expected snapshot hash is edited by this work.','source_origins':{p:p for p in observed},'files':observed,'file_count':len(observed),'copied_bytes':sum((B/p).stat().st_size for p in observed),'prospective_integration':{'ready':False,'module_cohort':None,'stage_count':None,'owned_count':None,'scope':'Authoritative completed140 baseline only. The separately audited fifteen-module prototype remains prospective; canonical cohort/census and integration claims are not adopted by this baseline.'},'creation_helper':{'path':rel(Path(__file__)),'sha256':sha(Path(__file__))},'predecessor_helper':{'path':rel(N/'mapping/create_baseline.py'),'sha256':sha(N/'mapping/create_baseline.py')},'goal_status':'active','original_files_written':False,'existing_main_files_written':False}
mp=B/'manifest.json';mp.write_text(json.dumps(manifest,indent=2)+'\n')
for p in B.rglob('*'):
 if p.is_file():p.chmod(0o444)
for p in sorted((p for p in B.rglob('*') if p.is_dir()),key=lambda p:len(p.parts),reverse=True):p.chmod(0o555)
B.chmod(0o555)
result={'status':'passed-new-immutable-baseline','manifest_path':rel(mp),'manifest_sha256':sha(mp),'files':len(observed),'sources':140,'full_raw_declarations':12162,'stage_source_files':126,'current_top_manifests':43,'copied_bytes':manifest['copied_bytes'],'future_cohort_and_counts_unset':True,'all_originals_of_copies_stable':True,'baseline_files_read_only':True,'existing_main_files_written':False,'original_files_written':False}
(D/'baseline-creation-result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
