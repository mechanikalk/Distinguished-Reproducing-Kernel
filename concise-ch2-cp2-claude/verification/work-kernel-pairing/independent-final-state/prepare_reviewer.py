from pathlib import Path
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
old=R/'verification/work-construction-validity/semantics/final-state-review/review_final_state.py'
s=old.read_text()
s=s.replace('completed112','completed119').replace('import hashlib,json,re','import argparse,hashlib,json,re')
s=s.replace("Q=R/'verification/work-construction-validity'","Q=R/'verification/work-kernel-pairing'").replace("B=R/'verification/incidence-validity-baseline'","B=R/'verification/kernel-pairing-baseline'")
s=s.replace("REPORT_SHA='3dc75d4478927736c304b06b256caf1ff4a537375ac85b776a5aeead648cf30b'", "parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--main-report-sha256',required=True)\nREPORT_SHA=parser.parse_args().main_report_sha256\nassert re.fullmatch('[0-9a-f]{64}',REPORT_SHA)")
s=s.replace("changed_sources={'Concise/IncidenceSolution.lean','Concise/SignedIncidenceSolution.lean','Concise/FieldIncidenceSolution.lean','Concise/PowerCertificateSemantics.lean'}\nnew_source='Concise/IncidenceValidity.lean'", "changed_sources={'Concise/IncidenceValidity.lean','Concise/ProjectiveArithmetic.lean','Concise/CarriedArithmetic.lean'}\nnew_sources={'Concise/'+n+'.lean' for n in ['IncidenceValidityBase','PairingRecovery','PairingMember','NoncompactPairing','NoncompactPairingMember','PhaseRecovery','PhasePairingMember']}\nBASE_SOURCE='Concise/IncidenceValidityBase.lean'\nHIGH_SOURCE='Concise/IncidenceValidity.lean'")
s=s.replace('ba23feb508214677e6cd3ac08f90775694cf21da4ff561028032852234f92ea3','eb448bccfc3e977b76e52856480382a0da948bd7c1011fd120be1a3bcfa9b79e')
s=s.replace('len(current)==112','len(current)==119').replace('=={new_source}','==new_sources').replace('==2862','==2925').replace('f1eb1d6f3d3ea0a9ccd8332767c18bd5408a9d9c3b3dd2ffe68c74b89b6ca0ff','b64582014739d446ad155a07a6196af3213ee0a7c0ae9dfbe65e3d664d351d18')
s=s.replace('integration-incidence-validity-reconciliation','integration-kernel-pairing-reconciliation').replace('integration-incidence-validity-final-freshness','integration-kernel-pairing-final-freshness')
s=s.replace("{'source_files':112,'public_theorems':2862,'owned_declarations':4270,'owned_theorems':3069,'certificate_routes':122,'construction_routes':245,'incidence_validity_routes':39}","{'source_files':119,'public_theorems':2925,'owned_declarations':4339,'owned_theorems':3132,'new_math_owned_declarations':69,'certificate_routes':122,'construction_routes':295,'incidence_validity_routes':45,'kernel_pairing_routes':50,'kernel_pairing_diagnostics':1}")
s=s.replace('(95,95,0,40,35,136,3)','(105,105,0,41,35,136,3)').replace("fresh['exact_replayed_metadata_files']==47","fresh['exact_replayed_metadata_files']==48")
s=s.replace('3e1a36a9e4108ed64c2d3fc4ae688f5102e99292a8b9ba8b043b4a9ef23abfd0','56027e2d4b7c386bb706fd344177e4a7e651b6367c6e4e8ad3e84fac8b0994e3')
s=s.replace("for rel in pins['package_manifests']:","assert sha(M/'workflow-contract.json')==workflow['workflow_contract_sha256']=='9b278427d14e8b263212e3dcc97c5008987aa8fcd5d409a2762a77e71322d812'\ncontract=read(M/'workflow-contract.json')\nfor manifest_spec in contract['package_manifests']:\n rel=manifest_spec['path'];assert sha(R/rel)==manifest_spec['sha256']")
start=s.index('# Every old historical top')
end=s.index('# Compare ledger independently')
s=s[:start]+'''# Reverse only the approved metadata deltas and require every old top byte-value intact.
actual_tops={str(p.relative_to(R)):read(p) for p in V.glob('integration-*.json') if isinstance(read(p),dict) and 'main_integration_audit' in read(p)}
assert len(actual_tops)==41 and actual_tops.keys()==set(baseline['manifest_current_links'])|{'verification/integration-kernel-pairing.json'}
assert set(rec['linked_manifests'])==actual_tops.keys()
lower=read(Q/'checker/lower-checker-contract.json')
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
assert set(link['source_sha256'])==changed_sources|new_sources and link['report_sha256']==REPORT_SHA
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
''' + s[end:]
s=s.replace('==10913','==10982').replace('==4270','==4339').replace('==3069','==3132')
start=s.index("specs=read(V/'incidence-validity-checker")
end=s.index("assert all(current[p]", start)
s=s[:start]+'''# Independently enforce actual canonical route contracts, including the one exact diagnostic.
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
 row=rows[previous['name']];assert all(row[k]==v for k,v in previous.items())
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
''' + s[end:]
s=s.replace("'sources':112,'public_theorems':2862,'owned_declarations':4270,'owned_theorems':3069", "'sources':119,'public_theorems':2925,'owned_declarations':4339,'owned_theorems':3132")
s=s.replace("'stages':95,'links':40,'changed_old_stage_count':1,'changed_old_top_count':12", "'stages':105,'links':41,'changed_old_stage_count':2,'changed_old_top_count':4")
s=s.replace("'new_actual_routes_rechecked':39,'retained_power_data_old_validity_suppliers':sorted(old4)", "'canonical_routes_rechecked':73,'all_current_route_records_rechecked':len(route_records),'retained_power_data_old_validity_suppliers':[],'compact_history_diagnostic_suppliers':['Drk.FPL.CompactCubicSections.kernelSection_eq_synthesis']")
out=Path(__file__).parent/'review_final_state.py';assert not out.exists();out.write_text(s);compile(s,str(out),'exec')
print(out)
