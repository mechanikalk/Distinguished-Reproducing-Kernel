from pathlib import Path
from collections import Counter
import json,hashlib
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');J=R/'verification/work-native-joint-specification';D=J/'semantic-audit-v2';O=R/'verification/work-native-expansion-integration/mapping/next-joint-logic-review';A=R/'verification/native-finite-expansion-canonical-checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
run=read(D/'result.json');inp=read(D/'inputs.json');assert run['status']=='passed' and run['exit_code']==0 and run['inputs_sha256']==sha(D/'inputs.json');assert run['bound_sources_artifacts_unchanged'] and run['all_imported_primary_artifacts_bound'];assert run['command']==inp['command'] and '-DwarningAsError=true' in run['command']
for p,h in inp['files'].items():assert sha(Path(p))==h,p
resolved=read(D/'resolved-import-artifacts.json');assert not resolved['missing'];assert len(resolved['rows'])==run['actual_imported_modules']==5550
for x in resolved['rows']:
 p=next((Path(d)/(x['module'].replace('.','/')+'.olean') for d in inp['LEAN_PATH'].split(':') if (Path(d)/(x['module'].replace('.','/')+'.olean')).is_file()),None)
 assert p is not None and str(p)==x['artifact'] and sha(p)==x['sha256']==inp['files'][str(p)]
raw=read(D/'full-graph.json');g={x['name']:x for x in raw};assert len(g)==len(raw)==17616
assert all(x['kind']!='missing' and set(x['dependencies'])<=g.keys() for x in raw)
owned=read(D/'owned-axioms.json')['rows'];inventory=read(D/'compiled-inventory.json');assert len(owned)==len(inventory)==95 and {x['name'] for x in owned}==set(inventory)
assert {x['name'] for x in read(D/'owned-expressions.json')}==set(inventory)
modules={'NativeSectionRows','NativeJointSourceModel','NativeJointRelationModel','NativeJointExternalAssembly'};assert {x['module'] for x in owned}==modules
H={x['name'] for x in read(A/'historical-supplier-inventory.json')}|{x['name'] for x in read(D/'historical-supplier-inventory.json')};F=set(read(A/'fixed-supplier-inventory.json'));assert len(H)==323 and len(F)==27
prefix='Concise.NativeJointRelationModel.';num='Drk.FPL.ReproductiveSpecificationSymmetry.Specification._proof_1';ext='Concise.NativeJointExternalAssembly.sentence_of_accepted'
expected={prefix+n:{num} for n in ['relation_iff','relation_sourceOutput_iff','relation_toRaw_iff','sentence_iff','uniqueOutput_iff']};expected[ext]={num,'Drk.FPL.GeneratedSectionPresentations.expansion_nonempty','Drk.FPL.KernelSectionTransport.pullback._proof_1','Drk.FPL.KernelSectionTransport.pullback._proof_2'}
routes=read(D/'routes.json');policy=read(D/'all-owned-route-gates.json');specs=read(D/'route-specs.json');paths=read(D/'context-paths.json');assert set(policy)==set(inventory)==set(routes['all_owned_routes'])
closures={}
for row in owned:
 n=row['name'];seen=set();todo=[n]
 while todo:
  k=todo.pop()
  if k not in seen:seen.add(k);todo.extend(g[k]['dependencies'])
 closures[n]=seen;axes={k for k in seen if g[k]['kind']=='axiom'}
 assert axes==set(row['builtin_axioms'])==set(row['memoized_axioms']) and row['equal'];assert axes<={'propext','Quot.sound','Classical.choice'}
 assert seen&H==expected.get(n,set()) and not seen&F
 p=policy[n];q=routes['all_owned_routes'][n];assert set(p['forbidden'])==H|F and set(p['diagnostic_expected_present'])==expected.get(n,set());assert p['fixed_certificate_independence'] and p['fixed_suppliers_expected_present']==[]
 assert q['full_dependency_count']==len(seen) and set(q['forbidden_absent'])==(H|F)-expected.get(n,set()) and set(q['diagnostic_suppliers_reached'])==expected.get(n,set()) and q['fixed_suppliers_reached']==[]
 assert q['axioms']==sorted(axes)
for n,p in specs.items():
 assert set(p['required'])<=closures[n] and set(p['direct_body'])<=set(g[n]['body_references']);assert p['diagnostic_only']==(n in expected)
 assert routes['routes'][n]['required_present']==p['required'] and routes['routes'][n]['direct_body_required_present']==p['direct_body']
 assert all(routes['routes'][n][k]==v for k,v in routes['all_owned_routes'][n].items())
for n,targets in paths.items():
 assert set(targets)==expected[n]
 for target,steps in targets.items():
  cur=n
  for step in steps:
   assert step['from']==cur;key={'TYPE':'type_references','BODY':'body_references','DECLARATION':'dependencies'}[step['edge']];assert step['to'] in g[cur][key];cur=step['to']
  assert cur==target
assert len(specs)==22 and sum(n not in expected for n in specs)==16 and len(expected)==6
for n in routes['old_target_laws_absent']:assert n in H and all(n not in c for c in closures.values())
assert set(routes['routes'])==set(specs);assert routes['all_fixed_providers_absent']
files=['Audit.lean','run.py','check_routes.py','inputs.json','result.json','compiled-inventory.json','owned-axioms.json','owned-expressions.json','full-graph.json','historical-supplier-inventory.json','all-owned-route-gates.json','route-specs.json','context-paths.json','routes.json','resolved-import-artifacts.json']
report={'status':'passed-independent-auditor-and-policy-review','unresolved':[],'scope':'Static Lean collector/runner/policy inspection plus independent Python evidence replay. No duplicate Lean run, no main changes. This package is ordinary semantic fidelity and external accepted-clause assembly, not native numeric joint proof acceptance.','reviewed_sha256':{str((D/f).relative_to(R)):sha(D/f) for f in files},'review_helper_sha256':sha(Path(__file__)),'bound_input_files_rehashed':len(inp['files']),'actual_imported_primary_artifacts_bound':5550,'owned_count':95,'full_graph_nodes':17616,'selected_routes':22,'ordinary_selected_routes':16,'contextual_selected_routes':6,'all_owned_axioms_recomputed_from_complete_graph':True,'all_builtin_memoized_equal':True,'all_fixed_provider_count':27,'all_fixed_providers_absent':True,'exact_contexts':{k:sorted(v) for k,v in expected.items()},'collector_review':['Actual four module ownership, including generated names, determines complete roots.','Checked expression TYPE/BODY dependencies, constructor and inductive/recursor dependencies are traversed; no missing node.','Fresh builtin collectAxioms agrees with reverse memo propagation for all95; independent Python closure agrees again.','Every resolved imported primary artifact and strict source build is hash-bound before/after.','Context allowlist is explicit six-root policy; no observed-supplier auto-waiver.','Substantive finite-presentation existence remains explicit external support; numeric and linear-map field helpers are separately characterized.'],'historical_failed_attempt_preserved':str((J/'semantic-audit').relative_to(R)),'source_fidelity_review':{'path':str((J/'semantic-review/source-fidelity-review.json').relative_to(R)),'sha256':sha(J/'semantic-review/source-fidelity-review.json')},'module_counts':dict(Counter(x['module'] for x in owned))}
p=O/'semantic-audit-independent-review.json';p.write_text(json.dumps(report,indent=2)+'\n');print(p,sha(p))
