from pathlib import Path
from collections import Counter
import hashlib,json
E=Path(__file__).resolve().parent;J=E.parent.parent;A=J/'membership-audit';M=J/'membership'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
r=read(A/'result.json');inputs=read(A/'inputs.json');summary=read(A/'summary.json')
assert r['status']=='passed' and r['exit_code']==0 and r['bound_sources_artifacts_unchanged'] and r['all_actual_import_artifacts_bound']
assert r['inputs_sha256']==sha(A/'inputs.json') and r['command']==inputs['command'] and '-DwarningAsError=true' in r['command']
assert summary['status']=='passed' and summary['audit_result_sha256']==sha(A/'result.json')
assert summary['source_cohort_sha256']==sha(M/'arbitrary-source-cohort.json')
for p,h in inputs['files'].items():assert sha(Path(p))==h,p
resolved=read(A/'resolved-import-artifacts.json');assert not resolved['missing']
assert len(resolved['rows'])==r['actual_imported_modules']==5615
for v in resolved['rows']:
 rel=Path(v['module'].replace('.','/')+'.olean')
 actual=next(Path(home)/rel for home in inputs['LEAN_PATH'].split(':') if (Path(home)/rel).is_file())
 assert str(actual)==v['artifact'] and inputs['files'][str(actual)]==v['sha256']
rows=read(A/'full-graph.json');g={v['name']:v for v in rows};assert len(g)==len(rows)==22271
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()}
assert all(v<=g.keys() for v in edges.values()) and all(v['kind']!='missing' for v in g.values())
cache={}
def reach(n):
 if n not in cache:
  seen=set();todo=[n]
  while todo:
   x=todo.pop()
   if x not in seen:seen.add(x);todo.extend(edges[x])
  cache[n]=seen
 return cache[n]
owned={v['name']:v for v in read(A/'owned-axioms.json')['rows']};mods=set(read(M/'arbitrary-source-cohort.json')['modules'])
assert set(owned)==set(read(A/'compiled-inventory.json'))=={n for n,v in g.items() if v['module'] in mods}
assert len(owned)==50 and sum(v['kind']=='theorem' for v in owned.values())==35
axioms={n for n,v in g.items() if v['kind']=='axiom'};assert axioms<={'propext','Quot.sound','Classical.choice'}
H={v['name'] for v in read(A/'imported-drk-theorem-inventory.json')};assert len(H)==2037
contexts={k:set(v) for k,v in read(A/'context-sets.json').items()};anchors=read(A/'context-anchors.json')
for k,ns in anchors.items():assert contexts[k]==set().union(*(reach(n)&H for n in ns))
assert len(contexts['source_state_type'])==13
for k,parent,extra in [('orbit_admission','admission_reproduction',['Drk.Logicality.Datum.orbit_admissible']),('four_return','admission_reproduction',['Concise.NativeGeometryPacket.packet_four_returns']),('full_history','orbit_admission',['Drk.Logicality.Datum.orbit_event','Concise.NativeGeometryPacket.orbit_packet'])]:
 assert contexts[k]==contexts[parent]|set().union(*(reach(n)&H for n in extra))
assert contexts['state_and_scalar_readout']==contexts['source_state_type']|contexts['scalar_readout']
assert contexts['source_sections']==(reach('Concise.NativeGeometryPacket.packet_source_history')&H)|contexts['source_specification_type']
gates=read(A/'all-owned-route-gates.json');assert set(gates)==set(owned)
suffixes=('.accepted','.certificate','.code_accepted','.full','.complex_full','.source','.fields_unique','.relation_unique')
prefixes=('Concise.NativeJointSpecificationCertificate.','Concise.NativeJointSpecificationCode.','Concise.NativeJointSpecificationMeaning.')
for n,v in owned.items():
 c=reach(n);ax=c&axioms;gate=gates[n]
 assert v['equal'] and ax==set(v['builtin_axioms'])==set(v['memoized_axioms'])==set(gate['axioms'])
 assert v['module']==g[n]['module']==gate['module'] and v['kind']==g[n]['kind']==gate['kind']
 assert c&H==contexts[gate['context_group']]==set(gate['historical_suppliers_expected_present'])
 assert H-(c&H)==set(gate['historical_suppliers_forbidden_absent']) and len(c)==gate['full_dependency_count']
 assert not {'Concise.NativeJointExtensible.check','Concise.NativeJointExtensible.checkTyped'}&c
 assert not any(k.startswith('Concise.') and (k.endswith(suffixes) or k.startswith(prefixes)) for k in c)
paths=read(A/'context-paths.json');assert set(paths)==set(owned)
for n,targets in paths.items():
 assert set(targets)==reach(n)&H
 for target,branches in targets.items():
  assert branches['TYPE'] or branches['BODY']
  for kind,path in branches.items():
   if path:
    assert path[0]==n and path[-1]==target and path[1] in g[n]['type_references' if kind=='TYPE' else 'body_references']
    assert all(b in edges[a] for a,b in zip(path,path[1:]))
spec=read(A/'route-specs.json');routes=read(A/'routes.json');assert len(spec)==len(routes)==28 and set(spec)==set(routes)
for n,s in spec.items():
 assert set(s['required'])<=reach(n) and set(s['direct_body'])<=set(g[n]['body_references'])
 assert routes[n]=={**s,**gates[n]}
assert dict(Counter(','.join(sorted(v['builtin_axioms'])) or '[]' for v in owned.values()))==summary['axiom_distribution']
assert summary['contextual_owner_count']==sum(bool(reach(n)&H) for n in owned)==43
source_review=E/'generic-native-membership-source-review.json'
assert sha(source_review)=='e4ac2cbddecec5040973afa1a12d1988aab20f503431a7de0181accd2787e545'
names=['Audit.lean','run.py','prepare.py','collector-provenance.json','inputs.json','result.json','resolved-import-artifacts.json','compiled-inventory.json','owned-axioms.json','full-graph.json','imported-drk-theorem-inventory.json','check_routes.py','context-anchors.json','context-sets.json','context-paths.json','all-owned-route-gates.json','route-specs.json','routes.json','summary.json','freeze.py']
pins={str(A/n):sha(A/n) for n in names};pins[str(source_review)]=sha(source_review);pins[str(M/'arbitrary-source-cohort.json')]=sha(M/'arbitrary-source-cohort.json')
out={'status':'passed','unresolved':[],'reviewed_files':pins,'review_helper_sha256':sha(Path(__file__)),
 'owned_count':50,'owned_theorems':35,'selected_routes':28,'full_graph_nodes':22271,'actual_imported_artifacts_rehashed':5615,
 'independent_complete_graph_replay':True,'new_lean_run':False,'findings':[
 'Actual module-owned census includes every generated helper; all50 builtin and memo axiom sets agree with an independent full TYPE/BODY/dependency union replay.',
 'All28 selected routes and50 owner exclusions pass; every declared historical hit and its first TYPE/BODY path is exact. All fixed native certificate providers and the old proof-building checker are absent.',
 'Source-derived anchor contexts and the explicit13 source-state type support names remain visible. Arbitrary numeric decoding has no source-law context; native semantic truth has six scalar-readout supports; arbitrary source truth has one numeric type helper.',
 'Admission, stored packet and history contexts retain their original basis/transport/specification laws. The report explicitly avoids global old-law independence and retains complex/Mathlib/Lean foundations.',
 'The freeze helper binds successful strict inputs and copies only the three audited source modules as the actual cohort; historical uncompiled fixed draft and imported certificate-free Soundness snapshot are distinctly outside the owned audit.'
 ],'scope':'Bounded independent source-auditor/evidence supplement to e4ac2cbd source review. No accepted full joint witness, primitive uniqueness or foundation-elimination claim.','main_written':False,'original_written':False}
p=E/'generic-native-membership-audit-review.json';p.write_text(json.dumps(out,indent=2)+'\n');print(p,sha(p))
