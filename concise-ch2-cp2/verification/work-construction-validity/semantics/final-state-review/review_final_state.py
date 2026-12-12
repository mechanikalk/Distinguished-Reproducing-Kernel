"""Independent read-only review of the completed112 checkpoint; writes only its own result."""
from pathlib import Path
from copy import deepcopy
from collections import Counter, deque
import hashlib,json,re
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Q=R/'verification/work-construction-validity'
D=Path(__file__).resolve().parent;M=Q/'mapping';B=R/'verification/incidence-validity-baseline';V=R/'verification'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
REPORT_SHA='3dc75d4478927736c304b06b256caf1ff4a537375ac85b776a5aeead648cf30b'
STANDARD={'Classical.choice','Quot.sound','propext'}
changed_sources={'Concise/IncidenceSolution.lean','Concise/SignedIncidenceSolution.lean','Concise/FieldIncidenceSolution.lean','Concise/PowerCertificateSemantics.lean'}
new_source='Concise/IncidenceValidity.lean'
assert sha(B/'manifest.json')=='ba23feb508214677e6cd3ac08f90775694cf21da4ff561028032852234f92ea3'
baseline=read(B/'manifest.json')
for rel,h in baseline['files'].items():assert sha(B/rel)==h,rel
report_path=V/'concise-audit.json';assert sha(report_path)==REPORT_SHA
report=read(report_path);assert report['status']=='passed' and report['root']==str(R)
current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
assert len(current)==112 and current==report['source_sha256']
assert set(current)-baseline['source_sha256'].keys()=={new_source}
assert not baseline['source_sha256'].keys()-current.keys()
assert {p for p,h in baseline['source_sha256'].items() if current[p]!=h}==changed_sources|{'Concise.lean'}
assert report['theorem_count']==len(report['theorems'])==2862
assert set(report['axiom_union'])==STANDARD and report['import_report']['zfc_modules']==[]
assert report['core_theorem_count']==259 and report['core_axiom_union']==[]
assert sha(R/'scripts/check_concise.py')==report['audit_script_sha256']=='f1eb1d6f3d3ea0a9ccd8332767c18bd5408a9d9c3b3dd2ffe68c74b89b6ca0ff'
for p,h in report['audit_helpers_sha256'].items():assert sha(R/p)==h
rec_path=V/'integration-incidence-validity-reconciliation.json';fresh_path=V/'integration-incidence-validity-final-freshness.json'
rec,fresh=read(rec_path),read(fresh_path)
assert rec['status']==fresh['status']=='passed' and rec['goal_status']==fresh['goal_status']=='active'
assert rec['report_sha256']==fresh['main_report_sha256']==REPORT_SHA
assert fresh['reconciliation_sha256']==sha(rec_path)
assert rec['source_sha256']==current
for k,n in {'source_files':112,'public_theorems':2862,'owned_declarations':4270,'owned_theorems':3069,'certificate_routes':122,'construction_routes':245,'incidence_validity_routes':39}.items():assert rec[k]==fresh[k]==n,(k,rec[k],fresh[k])
assert (rec['staged_total'],rec['staged_integrated'],rec['pending_staged'],rec['main_linked_manifests'],rec['ledger_whole'],rec['ledger_components'],rec['checked_corrections'])==(95,95,0,40,35,136,3)
assert (fresh['staged_records'],fresh['staged_integrated'],fresh['pending_staged'],fresh['main_linked_manifests'],fresh['source_whole'],fresh['source_components'],fresh['separate_corrections'])==(95,95,0,40,35,136,3)
assert fresh['exact_replayed_metadata_files']==47
pins=read(M/'inputs.json');assert pins['ready'] and not pins['pending']
assert rec['input_pins_sha256']==fresh['input_pins_sha256']==sha(M/'inputs.json')
workflow=read(M/'independent-review.json');assert sha(M/'independent-review.json')=='3e1a36a9e4108ed64c2d3fc4ae688f5102e99292a8b9ba8b043b4a9ef23abfd0'
assert workflow['status']=='passed' and not workflow['unresolved']
assert rec['helper_sha256']==workflow['reviewed_helpers']
for p,h in workflow['reviewed_helpers'].items():assert sha(M/p)==h
for p,h in pins['immutable_files'].items():assert sha(R/p)==h
for rel in pins['package_manifests']:
 package=read(R/rel)
 for p,h in package['files'].items():assert sha((R/rel).parent/p)==h
# Independently remeasure original files; do not rely on a reported pass boolean.
snapshot_path=R/'provenance/source-snapshot.json';assert sha(snapshot_path)=='ffa192908278f143ebfcf524a26bc8a89fa5c6a505dd9c3db7f472734b52512c'
snapshot=read(snapshot_path);expected=snapshot['files'];assert len(expected)==1830
metadata={p:h for p,h in expected.items() if Path(p).name=='.DS_Store'}
nonmetadata={p:h for p,h in expected.items() if Path(p).name!='.DS_Store'}
assert len(metadata)==7 and len(nonmetadata)==1823
assert sorted(metadata)==['Drk/.DS_Store','Drk/Papers/.DS_Store','papers/.DS_Store','papers/no-free-parameters/.DS_Store','papers/no-free-parameters/notes/.DS_Store','papers/no-free-parameters/notes/2026-10-27-selection-explained/.DS_Store','papers/particles-compact-dual/.DS_Store']
def compare(root,expected):
 changed=[];missing=[];symlinks=[]
 for rel,digest in expected.items():
  p=root/rel
  if not p.is_file():missing.append(rel)
  elif p.is_symlink():symlinks.append(rel)
  elif sha(p)!=digest:changed.append(rel)
 return {'files_checked':len(expected),'changed':changed,'missing':missing,'symlinks':symlinks,'unchanged':not(changed or missing or symlinks)}
original=Path(snapshot['source']);assert original.resolve()!=R.resolve()
raw=compare(original,expected);nonmeta=compare(original,nonmetadata);meta=compare(original,metadata)
assert nonmeta['unchanged']
assert raw==report['original_snapshot']==rec['original_snapshot']==fresh['original_snapshot']
for r in [report,rec,fresh]:
 c=r['original_snapshot_classification'];assert c['non_metadata']==nonmeta and c['metadata']==meta and c['metadata_paths']==sorted(metadata)
for r in [rec,fresh]:assert r['original_snapshot_unchanged']==raw['unchanged'] and r['original_nonmetadata_unchanged'] is True and r['original_metadata_changes']==meta['changed']
copied={p:h for p,h in expected.items() if p=='Drk.lean' or p.startswith('Drk/')};assert len(copied)==461
copied_check=compare(R,copied);assert copied_check['unchanged'] and copied_check==report['copied_drk_snapshot'] and rec['copied_Drk_unchanged'] and fresh['copied_Drk_unchanged']
# Every old historical top is recovered exactly by reversing only the permitted linkage changes.
actual_tops={str(p.relative_to(R)):read(p) for p in V.glob('integration-*.json') if isinstance(read(p),dict) and 'main_integration_audit' in read(p)}
assert len(actual_tops)==40 and actual_tops.keys()==set(baseline['manifest_current_links'])|{'verification/integration-incidence-validity.json'}
assert set(rec['linked_manifests'])==actual_tops.keys()
affected_tops={}
for rel in baseline['manifest_current_links']:
 old=read(B/rel);new=actual_tops[rel];link=new['main_integration_audit'];oldlink=old['main_integration_audit']
 assert link['report']=='verification/concise-audit.json' and link['report_sha256']==REPORT_SHA
 assert link['source_sha256'].keys()==oldlink['source_sha256'].keys()
 assert all(current[p]==h for p,h in link['source_sha256'].items())
 affected={p for p,h in oldlink['source_sha256'].items() if current[p]!=h};assert affected<=changed_sources
 restored=deepcopy(new);restored['main_integration_audit']=oldlink
 assert restored.pop('pre_incidence_validity_manifest')=={'path':str((B/rel).relative_to(R)),'sha256':sha(B/rel)}
 checkpoint=restored.pop('incidence_validity_checkpoint');assert checkpoint['report_sha256']==REPORT_SHA
 history=restored.pop('historical_main_integration_audits');assert history==old.get('historical_main_integration_audits',[])+[oldlink]
 if 'historical_main_integration_audits' in old:restored['historical_main_integration_audits']=old['historical_main_integration_audits']
 if affected:
  note=restored.pop('incidence_validity_proof_successor');assert set(note['sources'])==affected
  for p,v in note['sources'].items():assert v=={'old_source_sha256':baseline['source_sha256'][p],'source_sha256':current[p]}
  affected_tops[Path(rel).name]=sorted(affected)
 assert restored==old,rel
assert len(affected_tops)==12 and affected_tops==rec['old_manifests_with_new_proof_successor']
newtop=deepcopy(actual_tops['verification/integration-incidence-validity.json']);original_top=read(Q/'integration-incidence-validity-candidate.json');link=newtop.pop('main_integration_audit')
assert set(link['source_sha256'])==changed_sources|{new_source} and link['report_sha256']==REPORT_SHA
assert newtop.pop('historical_direct_check_status')==original_top['status'];newtop['status']=original_top['status'];assert newtop==original_top
stages=read(V/'staged-drafts.json');oldstages=read(B/'verification/staged-drafts.json');oldby={s['path']:s for s in oldstages};newby={s['path']:s for s in stages}
assert len(newby)==len(stages)==95 and len(oldby)==90
assert newby.keys()-oldby.keys()==pins['pending_stages'].keys()
affected_stages=[]
for name,s in newby.items():
 assert sha(R/name)==s['sha256'];link=s['integrated_successor'];assert link['source_sha256']==current[link['path']] and link['report_sha256']==REPORT_SHA
 if name in oldby:
  old=oldby[name];restored=deepcopy(s);restored['integrated_successor']=old['integrated_successor']
  if old['integrated_successor']['source_sha256']!=link['source_sha256']:
   affected_stages.append(name);note=restored.pop('incidence_validity_successor_note');assert set(note['sources'])=={link['path']}
   hist=restored.pop('historical_integrated_successors');assert hist==old.get('historical_integrated_successors',[])+[old['integrated_successor']]
   if 'historical_integrated_successors' in old:restored['historical_integrated_successors']=old['historical_integrated_successors']
  for oldextra,newextra in zip(old.get('additional_integrated_successors',[]),restored.get('additional_integrated_successors',[])):
   if 'report' in newextra:newextra['report_sha256']=oldextra['report_sha256']
  assert restored==old,name
 else:
  assert s['status']=='historical-checked-draft-with-integrated-successor' and s['historical_check_status']=='checked-staging-only-main-integration-pending'
  assert link['path']==pins['pending_stages'][name]
assert affected_stages==rec['old_stages_with_new_proof_successor']==['staging/PowerCertificateSemanticsDraft.lean']
# Compare ledger independently; every changed leaf belongs to existing evidence metadata.
ledger_path=R/'provenance/compact-dual-source-ledger.json';ledger=read(ledger_path);oldledger=read(B/'provenance/compact-dual-source-ledger.json')
source_report=read(V/'source-ledger-audit.json');assert source_report['status']=='passed' and source_report['ledger_sha256']==sha(ledger_path) and source_report['concise_audit_sha256']==REPORT_SHA
assert rec['source_ledger_report_sha256']==fresh['source_ledger_report_sha256']==sha(V/'source-ledger-audit.json')
assert (source_report['whole_assertions_proved'],source_report['checked_component_records'],source_report['checked_correction_records'])==(35,136,3)
rawrows=read(V/'concise-dependencies-raw.json');rows={x['name']:x for x in rawrows};assert len(rows)==len(rawrows)==10913
owned={n:r for n,r in rows.items() if r['module']=='Concise' or r['module'].startswith('Concise.')};assert len(owned)==4270 and sum(r['kind']=='theorem' for r in owned.values())==3069
assert all(r['axioms_audited'] and set(r['axioms'])<=STANDARD for r in owned.values())
deps=read(R/report['dependency_report']);source_hashes={**deps['reachable_source_sha256'],**current};diffs=[]
allowed={'path','line','verification_report_sha256','verification_audit_started_utc','verification_source_sha256','axiom_dependencies','axioms'}
def validate_change(key,old,new,parent,path):
 assert key in allowed,(path,key)
 if key=='verification_report_sha256':assert new==REPORT_SHA
 elif key=='verification_audit_started_utc':assert new==report['time_utc']
 elif key in {'path','line'}:
  n=parent['declaration'];owner=rows[n]['module'].replace('.','/')+'.lean';assert owner in current
  if key=='path':assert new==owner
  else:
   short=re.escape(n.rsplit('.',1)[-1]);pattern=r'\b(?:theorem|def|abbrev|structure|inductive)\s+'+short+r'(?:\s|[:({]|$)'
   matches=[i for i,line in enumerate((R/owner).read_text().splitlines(),1) if re.search(pattern,line)];assert matches==[new]
 elif key=='verification_source_sha256':
  if isinstance(new,dict):assert old.keys()==new.keys() and all(source_hashes[p]==h for p,h in new.items())
  else:assert new==source_hashes[parent['path']]
 elif key=='axiom_dependencies':assert old.keys()==new.keys() and all(v==report['axiom_reports'][n] for n,v in new.items())
 elif key=='axioms':assert new==report['axiom_reports'][parent['declaration']]
 diffs.append({'path':list(path+(key,)),'field':key})
def walk(a,b,path=()):
 if isinstance(a,dict):
  assert isinstance(b,dict) and a.keys()==b.keys(),path
  for k in a:
   if a[k]==b[k]:continue
   if k in allowed:validate_change(k,a[k],b[k],b,path)
   else:walk(a[k],b[k],path+(k,))
 elif isinstance(a,list):
  assert isinstance(b,list) and len(a)==len(b),path
  for i,(x,y) in enumerate(zip(a,b)):walk(x,y,path+(i,))
 else:assert a==b,path
walk(oldledger,ledger)
assert len(ledger['environments'])==305 and len(ledger['unnumbered_assertions'])==390
# Use our own graph traversal, including TYPE edges, for actual and retained routes.
cache={}
def closure(root):
 if root in cache:return cache[root]
 seen=set();todo=[root]
 while todo:
  n=todo.pop()
  if n in seen:continue
  assert n in rows,n
  seen.add(n);todo+=rows[n]['type_references']+rows[n]['body_references']
 cache[root]=seen;return seen
specs=read(V/'incidence-validity-checker-checkpoint/checker-inputs-candidate.json')['specs']
assert len(specs)==39
for root,s in specs.items():
 reached=closure(root);assert set(s['required'])<=reached and not(set(s['forbidden'])&reached)
 assert set(s['direct_body'])<=set(rows[root]['body_references'])
 assert not any(any(n.startswith(p) for p in s['forbidden_prefixes']) for n in reached)
old4={'Concise.ProjectiveArithmetic.'+op+'_valid' for op in ['add','neg','sub','mul']}
for short in ['checked_pointPower','power_member_data']:
 root='Concise.PowerCertificateSolution.'+short;assert closure(root)&old4==old4
 assert report['incidence_validity_audit']['unchanged_power_data_wrapper_diagnostics'][root]['old_validity_suppliers_reached']==sorted(old4)
for rel,h in rec['documentation_sha256'].items():
 assert sha(R/rel)==h;text=(R/rel).read_text();assert not re.search(r'\b90 historical',text)
 assert '## Incidence validity from checked coefficients' in text and '95\nhistorical drafts' in text and 'global removal is not claimed' in text
 assert 'This work did not edit the original development' in text
assert all(current[p]==sha(R/p) for p in current) and sha(report_path)==REPORT_SHA
output={'status':'passed-independent-final-state-review','unresolved':[],
 'scope':'Independent read-only actual final-state checks; no main output was written by this review. Counts, snapshot files, preserved history, permitted ledger changes and full TYPE/BODY route closure were checked directly rather than trusting the finalizer status.',
 'main_report_sha256':REPORT_SHA,'sources':112,'public_theorems':2862,'owned_declarations':4270,'owned_theorems':3069,
 'stages':95,'links':40,'changed_old_stage_count':1,'changed_old_top_count':12,
 'source_coverage':{'whole':35,'components':136,'corrections':3},'ledger_metadata_changes':len(diffs),'ledger_changes_by_field':dict(Counter(x['field'] for x in diffs)),
 'ledger_semantic_structure_preserved':True,'all_original_top_claims_and_histories_preserved':True,
 'original_snapshot_unchanged':raw['unchanged'],'original_nonmetadata_unchanged':nonmeta['unchanged'],
 'original_file_count':1830,'strict_nonmetadata_count':1823,'metadata_count':7,'metadata_changes':meta['changed'],'copied_drk_unchanged':copied_check['unchanged'],'copied_drk_count':461,
 'new_actual_routes_rechecked':39,'retained_power_data_old_validity_suppliers':sorted(old4),
 'goal_status':'active','reviewer_sha256':sha(Path(__file__)),
 'evidence_sha256':{str(p.relative_to(R)):sha(p) for p in [report_path,rec_path,fresh_path,ledger_path,V/'source-ledger-audit.json',M/'inputs.json',M/'independent-review.json',V/'concise-dependencies-raw.json']},
 'main_files_written':False,'original_files_written':False}
out=D/'final-state-review.json';assert not out.exists();out.write_text(json.dumps(output,indent=2)+'\n')
print(json.dumps({'status':output['status'],'review_sha256':sha(out),'ledger_metadata_changes':len(diffs),'original_snapshot_unchanged':raw['unchanged']},indent=2))
