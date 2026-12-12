"""Independent read-only review of the completed119 checkpoint; writes only its own result."""
from pathlib import Path
from copy import deepcopy
from collections import Counter, deque
import argparse,hashlib,json,re
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Q=R/'verification/work-kernel-pairing'
D=Path(__file__).resolve().parent;M=Q/'mapping';B=R/'verification/kernel-pairing-baseline';V=R/'verification'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--main-report-sha256',required=True)
REPORT_SHA=parser.parse_args().main_report_sha256
assert re.fullmatch('[0-9a-f]{64}',REPORT_SHA)
STANDARD={'Classical.choice','Quot.sound','propext'}
changed_sources={'Concise/IncidenceValidity.lean','Concise/ProjectiveArithmetic.lean','Concise/CarriedArithmetic.lean'}
new_sources={'Concise/'+n+'.lean' for n in ['IncidenceValidityBase','PairingRecovery','PairingMember','NoncompactPairing','NoncompactPairingMember','PhaseRecovery','PhasePairingMember']}
BASE_SOURCE='Concise/IncidenceValidityBase.lean'
HIGH_SOURCE='Concise/IncidenceValidity.lean'
assert sha(B/'manifest.json')=='eb448bccfc3e977b76e52856480382a0da948bd7c1011fd120be1a3bcfa9b79e'
baseline=read(B/'manifest.json')
for rel,h in baseline['files'].items():assert sha(B/rel)==h,rel
report_path=V/'concise-audit.json';assert sha(report_path)==REPORT_SHA
report=read(report_path);assert report['status']=='passed' and report['root']==str(R)
current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
assert len(current)==119 and current==report['source_sha256']
assert set(current)-baseline['source_sha256'].keys()==new_sources
assert not baseline['source_sha256'].keys()-current.keys()
assert {p for p,h in baseline['source_sha256'].items() if current[p]!=h}==changed_sources|{'Concise.lean'}
assert report['theorem_count']==len(report['theorems'])==2925
assert set(report['axiom_union'])==STANDARD and report['import_report']['zfc_modules']==[]
assert report['core_theorem_count']==259 and report['core_axiom_union']==[]
assert sha(R/'scripts/check_concise.py')==report['audit_script_sha256']=='b64582014739d446ad155a07a6196af3213ee0a7c0ae9dfbe65e3d664d351d18'
for p,h in report['audit_helpers_sha256'].items():assert sha(R/p)==h
rec_path=V/'integration-kernel-pairing-reconciliation.json';fresh_path=V/'integration-kernel-pairing-final-freshness.json'
rec,fresh=read(rec_path),read(fresh_path)
assert rec['status']==fresh['status']=='passed' and rec['goal_status']==fresh['goal_status']=='active'
assert rec['report_sha256']==fresh['main_report_sha256']==REPORT_SHA
assert fresh['reconciliation_sha256']==sha(rec_path)
assert rec['source_sha256']==current
application=read(Q/'application-result.json');approved=read(Q/'application-review.json');inputs=read(Q/'application-inputs.json')
assert sha(Q/'application-review.json')=='b0ed4ad55bf8597d315a1107f93881e0c502ecd554a8ad9df3dbe447615e0b42'
assert sha(Q/'application-result.json')=='48598fa37822b362067ddd662e4cdc7e96086ece75657684ae91a1e99084d2c0'
assert approved['application_inputs_sha256']==sha(Q/'application-inputs.json')==application['application_inputs_sha256']
assert approved['application_script_sha256']==sha(Q/'apply_candidate.py')==application['application_script_sha256']
assert approved['changes']==application['changes'] and len(application['changes'])==24
assert current==application['source_sha256']
for k,n in {'source_files':119,'public_theorems':2925,'owned_declarations':4339,'owned_theorems':3132,'new_math_owned_declarations':69,'certificate_routes':122,'construction_routes':295,'incidence_validity_routes':45,'kernel_pairing_routes':50,'kernel_pairing_diagnostics':1}.items():assert rec[k]==fresh[k]==n,(k,rec[k],fresh[k])
assert (rec['staged_total'],rec['staged_integrated'],rec['pending_staged'],rec['main_linked_manifests'],rec['ledger_whole'],rec['ledger_components'],rec['checked_corrections'])==(105,105,0,41,35,136,3)
assert (fresh['staged_records'],fresh['staged_integrated'],fresh['pending_staged'],fresh['main_linked_manifests'],fresh['source_whole'],fresh['source_components'],fresh['separate_corrections'])==(105,105,0,41,35,136,3)
assert fresh['exact_replayed_metadata_files']==48
pins=read(M/'inputs.json');assert pins['ready'] and not pins['pending']
assert rec['input_pins_sha256']==fresh['input_pins_sha256']==sha(M/'inputs.json')
assert pins['main_report_sha256']==REPORT_SHA
workflow=read(M/'independent-review.json');assert sha(M/'independent-review.json')=='56027e2d4b7c386bb706fd344177e4a7e651b6367c6e4e8ad3e84fac8b0994e3'
assert workflow['status']=='passed' and not workflow['unresolved']
assert rec['helper_sha256']==workflow['reviewed_helpers']
for p,h in workflow['reviewed_helpers'].items():assert sha(M/p)==h
for p,h in pins['immutable_files'].items():assert sha(R/p)==h
assert sha(M/'workflow-contract.json')==workflow['workflow_contract_sha256']=='9b278427d14e8b263212e3dcc97c5008987aa8fcd5d409a2762a77e71322d812'
contract=read(M/'workflow-contract.json')
for manifest_spec in contract['package_manifests']:
 rel=manifest_spec['path'];assert sha(R/rel)==manifest_spec['sha256']
 package=read(R/rel)
 for p,h in package['files'].items():assert sha((R/rel).parent/p)==h
foundation_path=V/'foundation-core-audit.json';foundation=read(foundation_path)
assert sha(foundation_path)==baseline['foundation_report_sha256']==rec['foundation_report_sha256']==pins['foundation_report_sha256']
assert foundation['axiom_union']==[] and all(current[p]==h for p,h in foundation['source_sha256'].items())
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
# Reverse only the approved metadata deltas and require every old top byte-value intact.
actual_tops={str(p.relative_to(R)):read(p) for p in V.glob('integration-*.json') if isinstance(read(p),dict) and 'main_integration_audit' in read(p)}
assert len(actual_tops)==41 and actual_tops.keys()==set(baseline['manifest_current_links'])|{'verification/integration-kernel-pairing.json'}
assert set(rec['linked_manifests'])==actual_tops.keys()
lower_manifest_path=R/contract['lower_preservation_manifest']['path']
assert sha(lower_manifest_path)==contract['lower_preservation_manifest']['sha256']
lower_manifest=read(lower_manifest_path)
for rel,h in lower_manifest['files'].items():assert sha(lower_manifest_path.parent/rel)==h
lower=read(lower_manifest_path.parent/'contracts.json')
changed_public=set(lower['allowed_changed_bodies']);transfers=lower['transferred_old_names']
def check_note(note,affected):
 assert set(note['sources'])==affected
 for p,v in note['sources'].items():assert v=={'old_source_sha256':baseline['source_sha256'][p],'source_sha256':current[p]}
 expected={n for n in changed_public if any(n.startswith(p[:-5].replace('/','.')+'.') for p in affected)}
 assert set(note['changed_public_proof_declarations'])==expected
 assert note['preservation_evidence']==contract['lower_preservation_manifest']
 if HIGH_SOURCE in affected:
  split=note['module_split'];assert split['old_owned_declarations']==16
  assert split['current_owner_partition']=={'Concise.IncidenceValidity':5,'Concise.IncidenceValidityBase':11}
  assert split['additional_current_source']=={'path':BASE_SOURCE,'source_sha256':current[BASE_SOURCE]}
  assert split['public_ownership_transfers']==[n for n in transfers if not n.startswith('_private.')]
  assert split['private_helper_rename']==lower['private_rename']
  assert split['private_helper_reelaboration']==lower['private_helper_reelaboration']
  assert split['generic_helper_reference_change']==lower['generic_helper_reference_change']
 else:assert 'module_split' not in note

affected_tops={}
for rel in baseline['manifest_current_links']:
 old=read(B/rel);new=actual_tops[rel];link=new['main_integration_audit'];oldlink=old['main_integration_audit']
 assert link['report']=='verification/concise-audit.json' and link['report_sha256']==REPORT_SHA
 extra={BASE_SOURCE} if rel=='verification/integration-incidence-validity.json' else set()
 assert link['source_sha256'].keys()==oldlink['source_sha256'].keys()|extra
 assert all(current[p]==h for p,h in link['source_sha256'].items())
 affected={p for p,h in oldlink['source_sha256'].items() if current[p]!=h};assert affected<=changed_sources
 restored=deepcopy(new);restored['main_integration_audit']=oldlink
 assert restored.pop('pre_kernel_pairing_manifest')=={'path':str((B/rel).relative_to(R)),'sha256':sha(B/rel)}
 checkpoint=restored.pop('kernel_pairing_checkpoint');assert checkpoint['report_sha256']==REPORT_SHA
 history=restored.pop('historical_main_integration_audits');assert history==old.get('historical_main_integration_audits',[])+[oldlink]
 if 'historical_main_integration_audits' in old:restored['historical_main_integration_audits']=old['historical_main_integration_audits']
 if affected:
  check_note(restored.pop('kernel_pairing_proof_successor'),affected)
  affected_tops[Path(rel).name]=sorted(affected)
 assert restored==old,rel
assert set(affected_tops)=={'integration-compact-projection-optimality.json','integration-compatible-certificate.json','integration-signed-incidence.json','integration-incidence-validity.json'}
assert affected_tops==rec['old_manifests_with_new_proof_successor']
newtop=deepcopy(actual_tops['verification/integration-kernel-pairing.json']);original_top=read(Q/'mapping/integration-kernel-pairing-ready.json');link=newtop.pop('main_integration_audit')
assert link['source_sha256']==original_top['source_sha256']=={p:current[p] for p in changed_sources|new_sources}
assert link['report_sha256']==REPORT_SHA
assert newtop.pop('historical_direct_check_status')==original_top['status'];newtop['status']=original_top['status'];assert newtop==original_top
stages=read(V/'staged-drafts.json');oldstages=read(B/'verification/staged-drafts.json');oldby={s['path']:s for s in oldstages};newby={s['path']:s for s in stages}
assert len(newby)==len(stages)==105 and len(oldby)==95
assert newby.keys()-oldby.keys()==pins['pending_stages'].keys()
prestage={s['path']:s for s in read(M/'pre-finalization-staged-drafts.json')}
assert sha(M/'pre-finalization-staged-drafts.json')==pins['pre_finalization_stages_sha256']
affected_stages=[]
for name,s in newby.items():
 assert sha(R/name)==s['sha256'];link=s['integrated_successor'];assert link['source_sha256']==current[link['path']] and link['report_sha256']==REPORT_SHA
 if name in oldby:
  old=oldby[name];restored=deepcopy(s);restored['integrated_successor']=old['integrated_successor']
  if old['integrated_successor']['source_sha256']!=link['source_sha256']:
   affected_stages.append(name);check_note(restored.pop('kernel_pairing_successor_note'),{link['path']})
   hist=restored.pop('historical_integrated_successors');assert hist==old.get('historical_integrated_successors',[])+[old['integrated_successor']]
   if 'historical_integrated_successors' in old:restored['historical_integrated_successors']=old['historical_integrated_successors']
  if name=='staging/IncidenceValidityDraft.lean':
   added=restored['additional_integrated_successors'].pop();assert added['path']==BASE_SOURCE and added['source_sha256']==current[BASE_SOURCE]
   assert added['report']=='verification/concise-audit.json' and added['report_sha256']==REPORT_SHA
   if 'additional_integrated_successors' not in old:assert restored.pop('additional_integrated_successors')==[]
  oldextras=old.get('additional_integrated_successors',[]);newextras=restored.get('additional_integrated_successors',[])
  assert len(oldextras)==len(newextras)
  for oldextra,newextra in zip(oldextras,newextras):
   assert newextra['source_sha256']==current[newextra['path']]
   if 'report' in newextra:
    assert newextra['report_sha256']==REPORT_SHA;newextra['report_sha256']=oldextra['report_sha256']
  assert restored==old,name
 else:
  assert s['status']=='historical-checked-draft-with-integrated-successor' and s['historical_check_status']=='checked-staging-only-main-integration-pending'
  assert link['path']==pins['pending_stages'][name]
  restored=deepcopy(s);restored.pop('integrated_successor');restored['status']=restored.pop('historical_check_status');restored['scope']=restored.pop('historical_scope')
  assert restored==prestage[name]
assert set(affected_stages)=={'staging/CarriedArithmetic.lean','staging/IncidenceValidityDraft.lean'}
assert affected_stages==rec['old_stages_with_new_proof_successor']
# Compare ledger independently; every changed leaf belongs to existing evidence metadata.
ledger_path=R/'provenance/compact-dual-source-ledger.json';ledger=read(ledger_path);oldledger=read(B/'provenance/compact-dual-source-ledger.json')
source_report=read(V/'source-ledger-audit.json');assert source_report['status']=='passed' and source_report['ledger_sha256']==sha(ledger_path) and source_report['concise_audit_sha256']==REPORT_SHA
assert rec['source_ledger_report_sha256']==fresh['source_ledger_report_sha256']==sha(V/'source-ledger-audit.json')
assert (source_report['whole_assertions_proved'],source_report['checked_component_records'],source_report['checked_correction_records'])==(35,136,3)
rawrows=read(V/'concise-dependencies-raw.json');rows={x['name']:x for x in rawrows};assert len(rows)==len(rawrows)==10982
owned={n:r for n,r in rows.items() if r['module']=='Concise' or r['module'].startswith('Concise.')};assert len(owned)==4339 and sum(r['kind']=='theorem' for r in owned.values())==3132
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
# Independently enforce actual canonical route contracts, including the one exact diagnostic.
canonical=V/'kernel-pairing-canonical-checkpoint'
specs=read(canonical/'route-specs.json')['rows'];assert len(specs)==73
for spec in specs:
 root=spec['root'];reached=closure(root)
 assert set(spec['required'])<=reached and set(spec['direct_body'])<=set(rows[root]['body_references'])
 hits=set(spec['forbidden'])&reached
 if spec['diagnostic_only']:assert hits=={'Drk.FPL.CompactCubicSections.kernelSection_eq_synthesis'}
 else:assert not hits
 assert not any(any(n.startswith(p) for p in spec['forbidden_prefixes']) for n in reached)
# Replay all route records in the report with our own traversal, not checker functions.
route_records=[]
def scan_routes(value,path=()):
 if isinstance(value,dict):
  if {'required_present','forbidden_absent','local_dependency_count'}<=value.keys():
   root=path[-1];assert root in rows,path;reached=closure(root)
   assert len(reached)==value['local_dependency_count']
   assert set(value['required_present'])<=reached and not(set(value['forbidden_absent'])&reached)
   for key, names in value.items():
    if key.startswith('direct_body_') and key.endswith('_present'):assert set(names)<=set(rows[root]['body_references'])
   assert not any(any(n.startswith(p) for p in value.get('forbidden_prefixes',[])) for n in reached)
   if 'diagnostic_suppliers_reached' in value:assert set(value['diagnostic_suppliers_reached'])=={'Drk.FPL.CompactCubicSections.kernelSection_eq_synthesis'}<=reached
   route_records.append({'path':list(path),'root':root})
  for k,v in value.items():scan_routes(v,path+(k,))
 elif isinstance(value,list):
  for i,v in enumerate(value):scan_routes(v,path+(i,))
scan_routes(report);assert len(route_records)==715,len(route_records)
# Current main graph and all91 fresh focused AX agree with the frozen private audit.
local=read(canonical/'local-references-raw.json');assert len(local)==10982
for previous in local:
 row=rows[previous['name']]
 for k,v in previous.items():assert (sorted(row[k])==sorted(v) if k.endswith('_references') else row[k]==v)
focused=read(canonical/'owned-axioms.json')['rows'];assert len(focused)==91
for item in focused:
 row=rows[item['name']];assert row['axioms_audited'] and sorted(row['axioms'])==sorted(item['builtin_axioms'])==sorted(item['memoized_axioms'])
# Independently check old ownership/AX/type preservation with precisely one private rename.
oldraw=read(B/'verification/concise-dependencies-raw.json');oldrows={r['name']:r for r in oldraw};rename=lower['private_rename']
math={n:r for n,r in owned.items() if r['module'] in {'Concise.'+n for n in ['PairingRecovery','PairingMember','NoncompactPairing','NoncompactPairingMember','PhaseRecovery','PhasePairingMember']}}
assert len(math)==69 and len(rename)==1
assert oldrows.keys()-rows.keys()==rename.keys() and rows.keys()-oldrows.keys()==math.keys()|set(rename.values())
bodychanges=set()
for n,old in oldrows.items():
 new=rows[rename.get(n,n)];assert new['module']==('Concise.IncidenceValidityBase' if n in transfers else old['module'])
 for k in ['kind','body_available','axioms_audited']:assert old[k]==new[k]
 assert sorted(old['axioms'])==sorted(new['axioms'])
 mapped=lambda refs:sorted(rename.get(x,x) for x in refs)
 assert mapped(old['type_references'])==sorted(new['type_references'])
 if mapped(old['body_references'])!=sorted(new['body_references']):bodychanges.add(n)
assert bodychanges==changed_public and len(bodychanges)==6
# These two old wrappers now use the lower arithmetic route; old validators are absent.
old4={'Concise.ProjectiveArithmetic.'+op+'_valid' for op in ['add','neg','sub','mul']}
for short in ['checked_pointPower','power_member_data']:
 root='Concise.PowerCertificateSolution.'+short;assert not closure(root)&old4
 assert report['incidence_validity_audit']['unchanged_power_data_wrapper_diagnostics'][root]['old_validity_suppliers_reached']==[]
for rel,h in rec['documentation_sha256'].items():
 assert sha(R/rel)==h;text=(R/rel).read_text()
 assert '119' in text and ('105' in text or 'Kernel' in text or 'kernel' in text)
 assert 'This work did not edit the original development' in text
assert all(current[p]==sha(R/p) for p in current) and sha(report_path)==REPORT_SHA
output={'status':'passed-independent-final-state-review','unresolved':[],
 'scope':'Independent read-only actual final-state checks; no main output was written by this review. Counts, snapshot files, preserved history, permitted ledger changes and full TYPE/BODY route closure were checked directly rather than trusting the finalizer status.',
 'main_report_sha256':REPORT_SHA,'sources':119,'public_theorems':2925,'owned_declarations':4339,'owned_theorems':3132,
 'stages':105,'links':41,'changed_old_stage_count':2,'changed_old_top_count':4,
 'source_coverage':{'whole':35,'components':136,'corrections':3},'ledger_metadata_changes':len(diffs),'ledger_changes_by_field':dict(Counter(x['field'] for x in diffs)),
 'ledger_semantic_structure_preserved':True,'all_original_top_claims_and_histories_preserved':True,
 'original_snapshot_unchanged':raw['unchanged'],'original_nonmetadata_unchanged':nonmeta['unchanged'],
 'original_file_count':1830,'strict_nonmetadata_count':1823,'metadata_count':7,'metadata_changes':meta['changed'],'copied_drk_unchanged':copied_check['unchanged'],'copied_drk_count':461,
 'canonical_routes_rechecked':73,'all_current_route_records_rechecked':len(route_records),'retained_power_data_old_validity_suppliers':[],'compact_history_diagnostic_suppliers':['Drk.FPL.CompactCubicSections.kernelSection_eq_synthesis'],
 'goal_status':'active','reviewer_sha256':sha(Path(__file__)),
 'evidence_sha256':{str(p.relative_to(R)):sha(p) for p in [report_path,rec_path,fresh_path,ledger_path,V/'source-ledger-audit.json',M/'inputs.json',M/'independent-review.json',V/'concise-dependencies-raw.json']},
 'main_files_written':False,'original_files_written':False}
out=D/'final-state-review.json';assert not out.exists();out.write_text(json.dumps(output,indent=2)+'\n')
print(json.dumps({'status':output['status'],'review_sha256':sha(out),'ledger_metadata_changes':len(diffs),'original_snapshot_unchanged':raw['unchanged']},indent=2))
