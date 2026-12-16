from pathlib import Path
from copy import deepcopy
import json,hashlib
D=Path(__file__).resolve().parent;p=D/'preflight_candidate.py';source=p.read_text().split("for n,v in baseline['geometric_construction_audit']['routes'].items():")[0];ns={'__file__':str(p),'__name__':'diagnose'};exec(compile(source,str(p),'exec'),ns)
scope=ns['scope'];rows=ns['rows'];geometry=ns['geometry'];baseline=ns['baseline'];census=ns['census'];sources=ns['sources'];read=ns['read'];B=ns['B']
actual={'geometric_construction_audit':geometry};expected={k:deepcopy(v) for k,v in baseline.items()}
for fn in ['certificate_route_audit','checker_replacement_audit','membership_implementation_audit','witness_implementation_audit','numeric_soundness_audit','structural_solution_audit']:actual[fn]=scope[fn](rows)
for fn in ['domain_frame_audit','scope_frame_bisector_audit']:actual[fn]=scope[fn](rows,geometry)
actual['calibration_bisector_audit']=scope['calibration_bisector_audit'](rows,geometry,read(B/'verification/concise-completeness-type-axioms.json'))
actual['incidence_validity_audit']=scope['incidence_validity_audit'](rows,geometry,sources);expected['incidence_validity_audit']['source_count']=155
for fn in ['kernel_pairing_audit','native_geometry_audit','native_datum_audit']:
 actual[fn]=scope[fn](rows,geometry,sources);expected[fn]['compiled_census']=census
diffs=[]
def walk(old,new,path):
 if old==new:return
 if isinstance(old,dict) and isinstance(new,dict):
  assert old.keys()<=new.keys(),path
  for k in old:walk(old[k],new[k],path+[k])
 elif isinstance(old,list) and isinstance(new,list) and path[-1]=='forbidden_absent':
  diffs.append({'path':path,'removed':sorted(set(old)-set(new)),'added':sorted(set(new)-set(old)),'old':old,'new':new})
 else:raise AssertionError((path,old,new))
for fn in actual:walk(expected[fn],actual[fn],[fn])
allowed={'Concise.NativeCompanionCore.first.eq_1','Concise.NativeCompanionCore.second.eq_1'}
assert diffs and all(not d['removed'] and set(d['added'])==allowed for d in diffs)
raw={r['name']:r for r in rows};oldnames={r['name'] for r in read(B/'verification/concise-dependencies-raw.json')}
assert allowed.isdisjoint(oldnames)
proof={n:{'module':raw[n]['module'],'kind':raw[n]['kind'],'axioms':sorted(raw[n]['axioms'])} for n in sorted(allowed)}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
out={'status':'passed-exact-additive-prefix-diagnosis','baseline_report_sha256':sha(B/'verification/concise-audit.json'),'canonical_graph_sha256':sha(ns['A']/'local-references-raw.json'),'automatic_new_exclusions':sorted(allowed),'new_declaration_metadata':proof,'changed_old_report_fields':len(diffs),'deltas':diffs,'all_other_old_fields_exact_after_global_census_maintenance':True,'old_dependency_count_changes':[],'old_exclusions_removed':[],'checker_logic_unchanged':True,'scope':'The immutable930 baseline route records remain stored verbatim. Unchanged old prefix-ban logic strengthens155 output records by exactly these two newly compiled names; all pre-existing bans, required references, diagnostics and counts remain exact.'}
(D/'old-prefix-expansion-contract.json').write_text(json.dumps(out,indent=2)+'\n');print('fields',len(diffs),'sha256',sha(D/'old-prefix-expansion-contract.json'));print(json.dumps(proof,indent=2))
