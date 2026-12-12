from pathlib import Path
import json,hashlib,re
R=Path(__file__).resolve().parents[3];N=R/'verification/work-native-datum-clauses';D=Path(__file__).resolve().parent/'workflow';P=R/'verification/work-native-geometry/mapping/workflow';D.mkdir(exist_ok=True);sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
names=['NativeIdealCore','NativeIdealSemantics','NativeUniquePairCore','NativeUniquePairSemantics','NativeUniquePairCodecs','NativeCompanionCore','NativeCompanionMeaning','NativeUniquePairInterpretation','NativeUniquePairMembership','NativeCompanionMembership']
for name in ['common.py','seal_inputs.py','refresh_source_evidence.py','finalize_checkpoint.py','check_final_freshness.py']:
 s=(P/name).read_text()
 s=s.replace('work-native-geometry','work-native-datum-clauses').replace('native-geometry-baseline','native-datum-clauses-baseline').replace('integration-native-geometry','integration-native-datum-clauses')
 s=s.replace('fa5b999bbed09ff81bc3f214a850a5b2581cfd8e8a7ac3440434abcc1a74f0f2','c0663b9d85185e63e8e54b6370d0847686ce908c0e2c88eae758a60a45f353ba')
 s=re.sub(r'\b(130|119|116|105|42|41|4339|10982|355|27|49)\b',lambda m:{'130':'140','119':'130','116':'126','105':'116','42':'43','41':'42','4339':'5192','10982':'11835','355':'403','27':'25','49':'50'}[m[0]],s)
 for a,b in [('Prepared130','Prepared140'),('frozen119','frozen130'),('reviewed130','reviewed140'),('current130','current140'),('Old119','Old130'),('Reviewed27','Reviewed25'),('reviewed27','reviewed25'),('Exact130','Exact140'),('all49','all50'),('Expected42','Expected43'),('Eleven pending','Ten pending'),('eleven-source','ten-source'),('native-geometric integration','native defining-clause integration'),('native-geometry metadata','native defining-clause metadata')]:s=s.replace(a,b)
 if name=='common.py':
  s=re.sub(r'^NAMES=.+$', 'NAMES='+repr(names),s,flags=re.M)
  s=re.sub(r'^CORE_MODULES=.+$',"CORE_MODULES={'Concise.NativeIdealCore','Concise.NativeUniquePairCore','Concise.NativeUniquePairCodecs','Concise.NativeCompanionCore'}",s,flags=re.M)
  s=s.replace("==(140,126,11,0)","==(140,126,10,0)").replace("len(app_inputs['sources'])==11","len(app_inputs['sources'])==10")
  s=s.replace("['incidence_validity_audit','kernel_pairing_audit',contract['native_audit_key']]","['incidence_validity_audit','kernel_pairing_audit','native_geometry_audit',contract['native_audit_key']]")
  s=s.replace("'native_geometry_routes'","'native_unique_pair_routes'").replace("'native_geometry_diagnostics'","'native_unique_pair_diagnostics'")
  old=" foundation=read(V/'foundation-core-audit.json');oldfoundation=read(B/'verification/foundation-core-audit.json')"
  new=""" def route_rows(value,path=()):
  if isinstance(value,dict):
   if 'local_dependency_count' in value and 'required_present' in value:yield path,value
   for key,child in value.items():yield from route_rows(child,path+(key,))
  elif isinstance(value,list):
   for key,child in enumerate(value):yield from route_rows(child,path+(key,))
 oldroutes=dict(route_rows(baseline));newroutes=dict(route_rows(report))
 need(len(oldroutes)==819 and not oldroutes.keys()-newroutes.keys(),'Old route inventory differs')
 for path,row in oldroutes.items():need(newroutes[path]==row,'Old819 route contract changed: '+str(path))
 foundation=read(V/'foundation-core-audit.json');oldfoundation=read(B/'verification/foundation-core-audit.json')"""
  assert old in s;s=s.replace(old,new)
 if name=='finalize_checkpoint.py':
  a=s.index('NOTE_SCOPE=');b=s.index('\ndef prepared',a)
  s=s[:a]+'''NOTE_SCOPE=('The complete companion proposition is an encoded generic unique-pair problem: for every '
 'complex delta and unit direction in C^2 there exists exactly one orthogonal companion with '
 'the specified determinant. Generic checked equality-consequence certificates prove existence '
 'and uniqueness without a theorem-name opcode or target truth field. Exact problem/certificate '
 'numerals are decoded, stored as actual sections and reproduced in the existing execution datum. '
 'Quantifiers range over actual scalar sections; every source section and arbitrary valuation '
 'register remains carried through events and four-return history. Empty-axiom core proofs do '
 'not eliminate the explicit complex scalar/section/logical foundations. Full reproductive '
 'Specification and primitive realization coverage/uniqueness remain open. No old mathematical '
 'module source, statement or proof is replaced.')
''' +s[b:]
  s=s.replace("'pre_native_geometry_manifest'","'pre_native_datum_clauses_manifest'").replace("'native_geometry_checkpoint'","'native_datum_clauses_checkpoint'")
  s=s.replace("'internal_geometric_formula_schemas':1,'formula_faces':[False,True]","'new_internal_unique_pair_problem_schemas':1,'preserved_internal_geometric_formula_schemas':1,'execution_faces':[False,True]")
  s=s.replace("'native_geometry_context_diagnostics'","'native_unique_pair_context_diagnostics'")
 if name=='check_final_freshness.py':
  s=s.replace('One complete guarded quadrance/spread geometric formula schema is natively encoded, checked, stored and reproduced; other geometry and scalar foundations remain open.','The complete companion existence-and-uniqueness problem is natively encoded, generically checked, stored and reproduced. Full Specification, primitive coverage and scalar foundations remain open.')
 assert not (D/name).exists();(D/name).write_text(s)
cohort=json.loads((N/'canonical-source-cohort.json').read_text());plan=N/'mapping/metadata-finalization-plan-source-fixed.json';base=json.loads((P/'workflow-contract.json').read_text())
c={'ready':False,'pending':['Canonical140 audit/census and all5192 raw preservation','Independent exact checker/foundation checker review','Preserved canonical packages and ready top','Reviewed applied25-write application result'],'baseline_manifest_sha256':'c0663b9d85185e63e8e54b6370d0847686ce908c0e2c88eae758a60a45f353ba','source_cohort':{'path':str((N/'canonical-source-cohort.json').relative_to(R)),'sha256':sha(N/'canonical-source-cohort.json')},'source_plan':{'path':str(plan.relative_to(R)),'sha256':sha(plan)},'application_inputs_sha256':None,'application_review_sha256':None,'application_result':None,'package_manifests':[],'canonical_graph':None,'canonical_axioms':None,'canonical_census':None,'canonical_audit_run':None,'canonical_audit_inputs':None,'old_preservation':None,'old_raw_comparison':None,'old_raw_comparison_run':None,'old_raw_comparison_inputs':None,'checker_contract':None,'ready_top':None,'historical_metadata_report':base['historical_metadata_report'],'snapshot_metadata_adjustment':base['snapshot_metadata_adjustment'],'new_stage_targets':{r['stage']:r['target'] for r in cohort['new_source_records']},'baseline_workflow_helpers':{str(p.relative_to(R)):sha(p) for p in P.glob('*.py')},'expected_source_count':140,'expected_stage_count':126,'expected_current_links':43,'expected_application_writes':25,'native_audit_key':'native_datum_clauses_audit','canonical_run_expectations':[],'preservation_expectations':[],'preservation_claims':{k:True for k in ['raw_types','raw_bodies','universes','kinds','owners','axioms']},'main_writes':False,'execution_boundary':'Unready private preparation only. Root alone may apply after exact application, package, checker and independent workflow pins are sealed; metadata execution additionally requires fresh complete main and standalone foundation audit success.'}
(D/'workflow-contract-source-fixed.json').write_text(json.dumps(c,indent=2)+'\n')
print('Prepared five mechanical helpers and unready source-fixed workflow contract')
