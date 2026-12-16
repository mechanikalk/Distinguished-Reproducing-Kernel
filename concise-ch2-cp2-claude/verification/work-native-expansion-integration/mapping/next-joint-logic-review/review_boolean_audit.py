from pathlib import Path
from collections import Counter
import hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');J=R/'verification/work-native-joint-specification';D=J/'boolean-checker/audit';O=Path(__file__).resolve().parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
r=read(D/'result.json');i=read(D/'inputs.json');assert r['status']=='passed' and r['exit_code']==0 and r['inputs_sha256']==sha(D/'inputs.json') and r['command']==i['command'] and '-DwarningAsError=true' in r['command'];assert r['bound_sources_artifacts_unchanged'] and r['all_actual_import_artifacts_bound'] and r['forbidden_module_imports']==[]
for p,h in i['files'].items():assert sha(Path(p))==h,p
z=read(D/'resolved-import-artifacts.json');assert not z['missing'] and len(z['rows'])==2059
for x in z['rows']:assert sha(Path(x['artifact']))==x['sha256']==i['files'][x['artifact']]
g={x['name']:x for x in read(D/'full-graph.json')};owned=read(D/'owned-axioms.json')['rows'];names={x['name'] for x in owned};assert len(g)==1191 and len(names)==len(owned)==141 and names==set(read(D/'compiled-inventory.json'));gates=read(D/'all-owned-route-gates.json');specs=read(D/'route-specs.json');routes=read(D/'routes.json');assert names==set(gates) and set(specs)==set(routes) and len(specs)==8
prefixes=['Drk.','_private.Drk.','Concise.NativeJointSentence.','Concise.NativeJointCompanionCertificate','Concise.NativeJointAdjointCertificate','Concise.NativeJointFiniteAdjointCertificate','Concise.NativeJointScalarReflection','Concise.NativeJointSourceModel.','Concise.NativeJointRelationModel.','Concise.NativeJointExternalAssembly.'];E='Concise.NativeJointExtensible.';algorithms={E+n for n in ['check','checkTyped','castProof','lookupHyp']};oldsem={E+'check_sound'};cl={}
for x in owned:
 n=x['name'];seen=set();todo=[n]
 while todo:
  k=todo.pop()
  if k not in seen:seen.add(k);todo.extend(set(g[k]['dependencies'])|set(g[k]['type_references'])|set(g[k]['body_references']))
 cl[n]=seen;ax={k for k in seen if g[k]['kind']=='axiom'};assert ax==set(x['builtin_axioms'])==set(x['memoized_axioms']) and x['equal'];assert ax<={'propext','Quot.sound'}
 assert not seen&oldsem and not any(g[k]['module'].startswith(('Mathlib','Drk')) or any(k.startswith(p) for p in prefixes) for k in seen)
 ban=algorithms if x['module'] in {'NativeJointBooleanChecker','NativeJointBooleanCheckerSoundness'} else set();assert not seen&ban
 if x['module']=='NativeJointBooleanChecker':assert not ax and E+'Derivation' not in seen
 p=gates[n];assert p['full_dependency_count']==len(seen) and set(p['axioms'])==ax and set(p['forbidden'])==ban|oldsem and p['forbidden_prefixes']==prefixes and p['contextual_exceptions']==[]
for n,p in specs.items():assert set(p['required'])<=cl[n] and set(p.get('direct_body',[]))<=set(g[n]['body_references']) and routes[n]['full_dependency_count']==len(cl[n])
assert Counter(','.join(sorted(x['builtin_axioms']))or'none' for x in owned)=={'none':108,'propext':31,'Quot.sound,propext':2}
files=['Audit.lean','run.py','check_routes.py','inputs.json','result.json','owned-axioms.json','full-graph.json','all-owned-route-gates.json','route-specs.json','routes.json','summary.json','resolved-import-artifacts.json','private-import-bindings.json']
out={'status':'passed-independent-auditor-policy-review','unresolved':[],'review_helper_sha256':sha(Path(__file__)),'source_review_sha256':sha(J/'elaboration/reviews/boolean-checker-source-review.json'),'reviewed_sha256':{str((D/p).relative_to(R)):sha(D/p) for p in files},'owned_count':141,'all_owned_routes':141,'selected_routes':8,'old_new_kernel_examples':36,'imported_modules':2059,'axiom_distribution':{'empty':108,'propext':31,'propext_Quot':2},'boolean_core21_empty_axioms_no_Derivation_construction':True,'new_core_and_derivation_soundness_avoid_old_check_algorithm':True,'scope':'Independent collector/runner and lineage inspection plus full exported TYPE/BODY/dependency replay. No duplicate Lean audit. Exact fixed3 Boolean evaluator, successful-check-to-existing-Derivation proof and36 agreement/empty-index probes only; no claim these probes establish global checker equivalence. Optional separate equivalence module is excluded. Semantic soundness retains explicit RuleSound and propext/Quot.sound.'}
p=O/'boolean-audit-independent-review.json';p.write_text(json.dumps(out,indent=2)+'\n');print(sha(p))
