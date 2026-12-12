from pathlib import Path
from collections import Counter
import hashlib,json,re
V=Path(__file__).resolve().parent;D=V.parent;A=D/'audit';J=D.parent;L=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
reviewed={}
def pin(p):reviewed[str(p)]=sha(p)
B=D/'build-1';r=read(B/'result.json');assert r['exit_code']==0 and r['bound_inputs_unchanged'];assert sha(B/'inputs.json')==r['inputs_sha256'];assert sha(D/'NativeJointOperatorCubic.lean')==r['source_sha256']==sha(B/'source.lean');assert sha(D/'NativeJointOperatorCubic.olean')==r['artifact_sha256'];assert sha(B/'helper.py')==sha(D/'build.py')
for p,h in read(B/'inputs.json')['files'].items():assert sha(Path(p))==h,p
ar=read(A/'result.json');assert ar['status']=='passed' and ar['exit_code']==0 and ar['bound_files_unchanged'] and ar['origin_files_unchanged'] and ar['sidecars_unchanged'] and ar['all_imports_bound'] and not ar['Mathlib_Drk_imports'];assert sha(A/'inputs.json')==ar['inputs_sha256']
apins=read(A/'inputs.json')['files']
for p,h in apins.items():assert sha(Path(p))==h,p
origins=read(A/'origins.json');assert len(origins)==10
for p,row in origins.items():assert sha(Path(p))==row['sha256']==sha(Path(row['source']));pin(Path(row['source']));pin(Path(p))
for row in read(A/'sidecars.json'):
 p=Path(row['path']);assert p.is_file()==row['exists']
 if row['exists']:assert sha(p)==row['sha256']==apins[str(p)]
imports=read(A/'imported-modules.json');resolved=read(A/'resolved-imports.json');assert not resolved['missing'];assert {v['module'] for v in resolved['rows']}==set(imports);assert len(imports)==2053
for row in resolved['rows']:
 n=row['module'];rel=Path(n.replace('.','/')+'.olean');p=next((q/rel for q in [A/'imports',L/'lib/lean'] if (q/rel).is_file()),None)
 assert str(p)==row['artifact'] and sha(p)==row['sha256']==apins[str(p)]
assert not any(n.startswith(('Mathlib','Drk')) for n in imports)
grows=read(A/'full-graph.json');g={v['name']:v for v in grows};assert len(g)==len(grows)==263
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()};assert all(es<=g.keys() and es==set(g[n]['dependencies']) for n,es in edges.items());assert all(v['kind']!='missing' for v in g.values());assert sum(map(len,edges.values()))==1667
owned={v['name']:v for v in read(A/'owned-axioms.json')['rows']};assert set(owned)==set(read(A/'compiled-inventory.json'))=={n for n,v in g.items() if v['module']=='NativeJointOperatorCubic'};assert len(owned)==14
axes={n for n,v in g.items() if v['kind']=='axiom'};assert axes=={'Quot.sound'}
def cl(n):
 s=set();todo=[n]
 while todo:
  q=todo.pop()
  if q not in s:s.add(q);todo.extend(edges[q])
 return s
for n,row in owned.items():
 c=cl(n);assert row['equal'] and set(row['builtin_axioms'])==set(row['memoized_axioms'])==c&axes
 assert not any(g[q]['module'].startswith(('Mathlib','Drk')) or g[q]['module'].endswith('Meaning') for q in c)
 assert not any('ComplexInterpretation' in q or q.startswith(('Concise.NativeJointSpecification','Concise.NativeJointCompositional')) for q in c)
for n,row in read(A/'routes.json').items():assert set(row['required_present'])<=cl(n) and set(row['axioms'])==axes&cl(n) and row['closure_nodes']==len(cl(n))
assert len(read(A/'routes.json'))==5
P='Concise.NativeJointOperatorCubic.'
expected_laws={f'Concise.NativeJointOperatorScalarsQuotient.{n}' for n in ['add_assoc','add_comm','add_zero','mul_assoc','mul_comm','mul_one','mul_zero','mul_add']}
assert expected_laws<=set(g[P+'interpretation']['body_references'])
assert {'Concise.CompactCubicCore.multiplication_normalizes','Concise.PolynomialSemanticsCore.evaluate_perm','Concise.PolynomialSemanticsCore.evaluate_inflate'}<=cl(P+'compact_cubic')
src=(D/'NativeJointOperatorCubic.lean').read_text();headers=re.findall(r'^theorem (\w+)',src,re.M);assert len(headers)==8 and all(P+n in owned and owned[P+n]['kind']=='theorem' for n in headers)
assert {x['name'] for x in read(A/'owned-expression-fingerprints.json')}==set(owned)
for p in [D/'NativeJointOperatorCubic.lean',D/'NativeJointOperatorCubic.olean',D/'build.py',*B.iterdir(),*A.glob('*.json'),A/'Audit.lean',A/'run.py',A/'check_routes.py',J/'scalar-reconstruction/checkpoint/manifest.json',Path(__file__).resolve()]:
 if p.is_file():pin(p)
summary={'status':'passed','reviewer':'/root/foundation_status','unresolved':[],'scope':'Independent source/math and current strict-build/import/type-body/axiom/route review. No Lean compile or proof mutation.','verified':{'strict_input_pins':len(read(B/'inputs.json')['files']),'audit_input_pins':len(apins),'copied_source_artifact_origins':len(origins),'actual_imports':len(imports),'owned_count':len(owned),'owned_theorems':8,'graph_nodes':263,'complete_union_edges':1667,'selected_routes':5,'axiom_distribution':dict(Counter(','.join(v['builtin_axioms']) or '[]' for v in owned.values()))},'source_findings':['Every PolynomialSemanticsCore.Interpretation operation/law is supplied by the previously derived operator quotient operations and proved ring equations; no scalar arithmetic law or complex readout is newly assumed.','power is finite Nat recursion over derived multiplication. action_mul descends by quotient induction, and power_action proves repeated point composition for every exponent and point.','imag_power_two uses the actual derived quotient imaginary generator and its square theorem.','compact_cubic uses the unchanged existing distributive multiplication/permutation certificate; its closure contains multiplication_normalizes, evaluate_perm and evaluate_inflate. The action theorem transports that exact scalar identity through the faithful generated-operator action.','PointGroup and QuarterTurn remain explicit input hypotheses; Nat induction and Quot.sound remain foundational mechanisms. No field inversion, complex-scalar characterization, original CH²/CP² kernel identification, or internal proof-membership encoding is claimed.'],'audit_findings':['Exact source/olean/strict source snapshot/helper and all current strict input pins match. Five-module copied import forest matches its original source/artifact files.','All audit inputs and module sidecar presence/hash records rechecked; all actual imports independently re-resolved from isolated forest plus fixed Lean toolchain only. No Mathlib or Drk module imported.','Raw dependencies equal the complete type/body union (including quotient primitive types), with no missing graph nodes. Actual compiled ownership and structural-fingerprint inventory agree.','All fourteen builtin/memo/independent closure axiom sets agree: ten Quot.sound only, four empty. No semantic Meaning, ComplexInterpretation, or complete joint certificate supplier reaches an owned declaration.','All five published required-dependency routes independently reproduced; interpretation body directly reaches all eight derived ring-law providers.'],'reviewed_files':reviewed}
p=V/'foundation-status-independent-review.json';assert not p.exists();p.write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps({'path':str(p),'sha256':sha(p),'verified':summary['verified']}),flush=True)
