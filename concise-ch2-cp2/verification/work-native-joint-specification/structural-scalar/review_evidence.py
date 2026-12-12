from pathlib import Path
import collections,hashlib,json,re
D=Path(__file__).resolve().parent;J=D.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
cohort=read(D/'benchmark-source-cohort.json')['modules']
for n,row in cohort.items():
 b=D/row['build'];r=read(b/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['bound_inputs_unchanged'];assert sha(D/(n+'.lean'))==r['source_sha256']==row['source_sha256'];assert sha(D/(n+'.olean'))==r['artifact_sha256']==row['artifact_sha256'];assert sha(b/'result.json')==row['build_result_sha256'];assert sha(b/'inputs.json')==r['inputs_sha256'];assert sha(b/'source.lean')==sha(D/(n+'.lean'))
 for p,h in read(b/'inputs.json')['files'].items():assert sha(Path(p))==h,p
 assert not re.search(r'\b(sorry|axiom|native_decide|admit)\b',(D/(n+'.lean')).read_text())
for area in ['audit','benchmark-audit']:
 a=D/area;r=read(a/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['bound_sources_artifacts_unchanged'] and r['all_actual_import_artifacts_bound'] and not r['forbidden_module_imports'];assert sha(a/'inputs.json')==r['inputs_sha256']
 for p,h in read(a/'inputs.json')['files'].items():assert sha(Path(p))==h,p
 resolved=read(a/'resolved-import-artifacts.json');assert not resolved['missing'];assert len(resolved['rows'])==r['imported_modules']
 for row in resolved['rows']:assert sha(Path(row['artifact']))==row['sha256']
old=(J/'algebra/NativeJointScalarReflectionCore.lean').read_text()
expected=old[old.index('def atomIndex'):old.index('def formulaAt')].replace('if t = a then','if NativeJointStructuralEquality.termEq (eraseTerm t) (eraseTerm a) then')
expected+=old[old.index('def equation'):old.index('def selected')]
expected+=old[old.index('def inferTyped'):old.index('end Concise')]
new=(D/'NativeJointStructuralScalarCore.lean').read_text()
assert new[new.index('def atomIndex'):new.index('end Concise')]==expected
assert new.count('NativeJointStructuralEquality.termEq')==1
assert 'open NativeJointScalarReflectionCore (ScalarTerm ArithmeticTerm Equation RuleCode selected scalar atomTerms)' in new
old_checks=(J/'algebra/NativeJointScalarReflectionChecks.lean').read_text()
ported=old_checks[old_checks.index('theorem polynomial_accepted'):old_checks.index('end Concise')].replace('inferRule','NativeJointStructuralScalarCore.inferRule')
assert ported in (D/'NativeJointStructuralScalarChecks.lean').read_text()
a=D/'benchmark-audit';owned=read(a/'owned-axioms.json');raw_graph=read(a/'full-graph.json');inventory=read(a/'compiled-inventory.json')
omitted=[];graph=[]
for row in raw_graph:
 complete=set(row['dependencies'])|set(row['type_references'])|set(row['body_references'])
 for name in sorted(complete-set(row['dependencies'])):omitted.append({'source':row['name'],'dependency':name})
 graph.append({**row,'dependencies':sorted(complete)})
nodes={r['name']:r for r in graph}
assert omitted==[{'source':'Quot.lift','dependency':'Eq'},{'source':'Quot.lift','dependency':'Quot'},{'source':'Quot.mk','dependency':'Quot'}] or sorted((r['source'],r['dependency']) for r in omitted)==[('Quot.lift','Eq'),('Quot.lift','Quot'),('Quot.mk','Quot')]
(a/'completed-graph.json').write_text(json.dumps(graph,indent=2)+'\n')
(a/'graph-completion.json').write_text(json.dumps({'status':'completed-exported-type-body-edges','raw_graph_sha256':sha(a/'full-graph.json'),'completed_graph_sha256':sha(a/'completed-graph.json'),'raw_duplicate_edge_count':owned['graph_edges'],'completed_unique_edge_count':sum(len(r['dependencies']) for r in graph),'omitted_raw_dependencies':omitted,'method':'Union raw dependencies with exported type and body references; preserve raw audit unchanged.'},indent=2)+'\n')
assert len(nodes)==len(graph)==owned['graph_nodes']
assert sorted(inventory)==sorted(r['name'] for r in owned['rows'])
assert len(set(inventory))==len(inventory)==owned['owned_count']
assert all(r['kind']!='missing' and all(d in nodes for d in r['dependencies']) for r in graph)
assert all(not r['module'].startswith(('Mathlib','Drk')) for r in graph)
def closure(n):
 todo=[n];seen=set()
 while todo:
  name=todo.pop()
  if name in seen:continue
  seen.add(name);todo.extend(nodes[name]['dependencies'])
 return seen
for row in owned['rows']:
 axes=sorted(n for n in closure(row['name']) if nodes[n]['kind']=='axiom')
 assert axes==sorted(row['builtin_axioms'])==sorted(row['memoized_axioms'])
 assert set(axes)<={'propext','Quot.sound'}
rows={r['name']:r for r in owned['rows']}
benchmarks=[]
for n,b in [('Concise.NativeJointStructuralScalarFiniteAdjoint.accepted','finite-adjoint-build-1'),('Concise.NativeJointStructuralScalarFiniteAdjointBaseline.accepted','finite-adjoint-baseline-build-1')]:
 seen=closure(n);assert rows[n]['builtin_axioms']==[]
 assert [p for p in seen if p.endswith('.accepted')]==[n]
 assert all(not nodes[p]['module'].endswith(('Correct','Soundness','Semantics','Meaning','Equivalence')) for p in seen)
 benchmarks.append({'name':n,'seconds':read(D/b/'result.json')['seconds'],'axioms':[],'closure_count':len(seen),'other_acceptance_theorem_dependencies':[]})
core=[r for r in owned['rows'] if r['module']=='NativeJointStructuralScalarCore'];assert len(core)==17 and all(not r['builtin_axioms'] for r in core)
checks=[r for r in owned['rows'] if r['module']=='NativeJointStructuralScalarChecks'];assert len(checks)==22 and all(not r['builtin_axioms'] for r in checks)
combined=[r for r in owned['rows'] if r['module']=='NativeJointStructuralScalarCombined' and r['kind']=='definition'];assert len(combined)==4 and all(not r['builtin_axioms'] for r in combined)
routes=[]
for r in owned['rows']:
 if r['name'].startswith('Concise.NativeJointStructuralScalar') and r['name'].count('.')==2:
  seen=closure(r['name']);routes.append({'name':r['name'],'kind':r['kind'],'axioms':r['builtin_axioms'],'closure_count':len(seen),'modules':sorted({nodes[p]['module'] for p in seen})})
(a/'selected-routes.json').write_text(json.dumps(routes,indent=2)+'\n')
summary={'status':'passed-mechanical-source-and-closure-review','modules':6,'owned_declarations':len(inventory),'owned_theorems':sum(r['kind']=='theorem' for r in owned['rows']),'graph_nodes':len(graph),'raw_duplicate_graph_edges':owned['graph_edges'],'completed_unique_graph_edges':sum(len(r['dependencies']) for r in graph),'completed_quotient_type_edges':omitted,'actual_imports':read(a/'result.json')['imported_modules'],'selected_routes':len(routes),'computational_core_empty_axiom_declarations':17,'combined_empty_axiom_definitions':4,'direct_kernel_tests':22,'axiom_histogram':{','.join(k) or '[]':v for k,v in collections.Counter(tuple(r['builtin_axioms']) for r in owned['rows']).items()},'matched_benchmarks':benchmarks,'checks':['Only one first-match atom comparison replaced by raw structural equality after typed erasure.','Every other copied reifier/extractor/inference definition is byte-identical; original code type, scalar elaboration, premise selection and arithmetic checker reused.','Universal inferRule equality has arbitrary context, hypotheses and original rule code; no geometric target premise.','All nineteen prior rule tests ported unchanged except the inference implementation name; three additional atom-index precedence/rejection tests.','Direct finite-adjoint benchmarks use the same original certificate data and target; no prior acceptance theorem appears in either dependency closure.','All closure checks use dependencies union exported type references union exported body references, completing three primitive quotient type edges omitted by the raw collector; raw exports preserved.'],'limits':['Equality and checker-transfer theorems depend on propext and Quot.sound.','The timing difference is a single-run observation; no robust performance speedup or full-datum acceptance claimed.','Generated equation declarations may be owned by the importing module; no imported generated proof-body preservation claim.'],'unresolved':[],'original_written':False,'main_written':False}
(D/'evidence-review.json').write_text(json.dumps(summary,indent=2)+'\n');(a/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps({'status':summary['status'],'review_sha256':sha(D/'evidence-review.json'),'owned':len(inventory),'routes':len(routes),'benchmarks':benchmarks},indent=2))
