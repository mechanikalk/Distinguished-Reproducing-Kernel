from pathlib import Path
import hashlib,json,collections
D=Path(__file__).resolve().parent.parent;A=D/'audit'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
cohort=read(D/'source-cohort.json');files=[D/'source-cohort.json',D/'scope.json',Path(__file__)]
for n,v in cohort['modules'].items():
 s=D/(n+'.lean');o=s.with_suffix('.olean');b=D/v['build'];r=read(b/'result.json')
 assert sha(s)==v['source_sha256']==r['source_sha256'];assert sha(o)==v['artifact_sha256']==r['artifact_sha256']
 assert sha(b/'result.json')==v['build_result_sha256'] and sha(b/'inputs.json')==r['inputs_sha256']
 assert r['exit_code']==0 and r['bound_inputs_unchanged']
 for p,h in read(b/'inputs.json')['files'].items():assert sha(p)==h,p
 files.extend([s,o,b/'result.json',b/'inputs.json'])
r=read(A/'result.json');assert r['status']=='passed' and r['inputs_sha256']==sha(A/'inputs.json')
assert r['all_bound_files_unchanged'] and r['sidecar_hashes_and_absences_unchanged'] and r['import_sets_equal']
inp=read(A/'inputs.json')
for p,h in inp['files'].items():assert sha(p)==h,p
sc=read(A/'import-sidecars.json')
for row in sc:
 p=Path(row['path']);assert p.exists()==row['exists'];assert not row['exists'] or sha(p)==row['sha256']
resolved=read(A/'resolved-imports.json');imports=read(A/'imported-modules.json')
assert {v['module'] for v in resolved}==set(imports)==set(read(A/'probe-imports.json'))
assert all(inp['files'][v['artifact']]==v['sha256'] for v in resolved)
rows=read(A/'full-graph.json');g={v['name']:v for v in rows};assert len(g)==len(rows)
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()}
assert all(e<=g.keys() and e==set(g[n]['dependencies']) for n,e in edges.items())
assert all(v['kind']!='missing' for v in rows)
owned={v['name']:v for v in read(A/'owned-axioms.json')['rows']}
assert set(owned)==set(read(A/'compiled-inventory.json'))=={n for n,v in g.items() if v['module'] in cohort['modules']}
axes={n for n,v in g.items() if v['kind']=='axiom'};assert axes=={'propext','Quot.sound','Classical.choice'}
H={v['name'] for v in read(A/'imported-drk-theorem-inventory.json')}
allowed={'Drk.FPL.CarriedAnchorFrame.companion_orthogonal','Drk.FPL.CarriedAnchorFrame.companion._proof_1'}
assert H&g.keys()==allowed
for name in ['actual_two_ne_zero','no_word_inverse_of_two','integerEmbedding']:
 assert 'Concise.NativeJointActualOperatorNonfield.'+name not in g
assert 'Concise.NativeJointOperatorScalarsCounterexample.two_has_no_generated_inverse' not in g
def closure(n):
 s=set();todo=[n]
 while todo:
  x=todo.pop()
  if x not in s:s.add(x);todo.extend(edges[x])
 return s
routes=read(A/'routes.json')
for n,v in owned.items():
 c=closure(n);assert v['equal'] and set(v['builtin_axioms'])==set(v['memoized_axioms'])==axes&c
 assert H&c<=allowed
 assert not any(g[x]['module'].startswith(('NativeJointSpecificationCertificate','NativeJointSpecificationMeaning','NativeJointCompositional')) for x in c)
 if v['module']=='NativeJointFixedPointFreeCore':
  assert not axes&c and not any(g[x]['module'].startswith(('Mathlib','Drk')) for x in c)
 if v['module']=='NativeJointFixedPointFreeQuotient':
  assert axes&c=={'propext'} and not any(g[x]['module'].startswith(('Mathlib','Drk')) for x in c)
 if n in routes:
  z=routes[n];assert set(z['required_present'])<=c and set(z['axioms'])==axes&c
  assert z['dependency_count']==len(c) and set(z['permitted_source_theorems'])==H&c
assert len(routes)==12 and len(g)==15816 and sum(map(len,edges.values()))==248835
files.extend(A/n for n in ['Audit.lean','Probe.lean','run.py','check_routes.py','result.json','inputs.json','summary.json','routes.json',
 'full-graph.json','owned-axioms.json','owned-expression-fingerprints.json','compiled-inventory.json','resolved-imports.json',
 'imported-modules.json','import-sidecars.json','imported-drk-theorem-inventory.json'])
for rel in ['scalar-reconstruction/NativeJointOperatorScalarsCore.lean','scalar-reconstruction/NativeJointOperatorScalarsQuotient.lean',
 'operator-field-analysis/NativeJointActualOperatorNonfield.lean']:files.append(D.parent/rel)
files.append(D.parents[2]/'Drk/Papers/NoFreeParameters/CarriedAnchorFrame.lean')
report={'status':'passed','unresolved':[],'reviewer':'structural_review','independent':True,
 'scope':'Independent source/math and exported audit verification; no new Lean compilation or source changes.',
 'source_findings':[
  'The generic fixed-point-free condition means J(x)=x implies x=0 for individual points. It is distinct from uniqueness of a whole-datum fixed-point solution, as scope.json explicitly states.',
  'For a two-torsion point, neg x=x. Additivity and J squared=-Id make Jx+x fixed. Fixed-point-freeness then yields Jx=-x=x and finally x=0. The converse applies the no-two-torsion condition to a fixed point using J squared=-Id.',
  'The generated two-nonzero theorem requires both this explicit hypothesis and a nonzero witness. The quotient proof uses Quotient.exact; it constructs neither division nor a scalar field.',
  'The abstract pairing implication needs only orthogonality and anisotropy of the supplied pairing, with no hidden field/order hypothesis in that theorem.',
  'The concrete bridge uses exactly the existing canonical phase-one companion and its existing orthogonality theorem. Pairing anisotropy follows from nonnegative complex normSq on two coordinates. This is the positive C-squared point-pair form, not indefinite CH-squared homogeneous anisotropy.',
  'Actual generated and quotient nonzero-two statements follow this geometric route and the existing nonzero point witness; prior lattice/nonzero-two theorem suppliers are excluded by the graph.'
 ],
 'audit_findings':{'owned':len(owned),'theorems':sum(v['kind']=='theorem' for v in owned.values()),'graph_nodes':len(g),
  'complete_union_edges':sum(map(len,edges.values())),'modules':{m:{'owners':sum(v['module']==m for v in owned.values()),
   'axioms':dict(collections.Counter(','.join(v['builtin_axioms']) or '[]' for v in owned.values() if v['module']==m))} for m in cohort['modules']},
  'routes_checked':len(routes),'actual_imports':len(imports),'sidecars_present':sum(v['exists'] for v in sc),'sidecars_absent':sum(not v['exists'] for v in sc),
  'all_current_selected_build_and_audit_input_hashes_match':True,'no_missing_type_or_body_edges':True,'exact_old_Drk_suppliers':sorted(allowed)},
 'foundational_limits':'The generic premise remains explicit; the actual model route retains complex arithmetic and standard Lean axioms. This is not a closed native certificate, a field construction, or whole-datum uniqueness/foundational closure.',
 'reviewed_files':{str(p):sha(p) for p in files}}
out=D/'reviews/structural-independent-review.json';assert not out.exists();out.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(sha(out));print(json.dumps(report['audit_findings']))
