from pathlib import Path
import hashlib,json,collections
D=Path(__file__).resolve().parent.parent;A=D/'audit';J=D.parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();read=lambda p:json.loads(Path(p).read_text())
review=D/'reviews/membership-independent-source-review.json'
assert sha(review)=='ff456fb71f5a9ec22631e178303e2b7f4689de175fc69d3647cd81597a9f3aa3'
for p,h in read(review)['reviewed_files'].items():assert sha(p)==h,p
cohort=read(D/'source-cohort.json');files=[review,D/'source-cohort.json',Path(__file__)]
for n,v in cohort['modules'].items():
 s=D/(n+'.lean');o=s.with_suffix('.olean');b=D/v['build'];r=read(b/'result.json')
 assert sha(s)==sha(b/'source.lean')==v['source_sha256']==r['source_sha256']
 assert sha(o)==v['artifact_sha256']==r['artifact_sha256']
 assert sha(b/'result.json')==v['build_result_sha256'] and sha(b/'inputs.json')==r['inputs_sha256']==v['build_inputs_sha256']
 assert r['exit_code']==0 and r['bound_inputs_unchanged']
 for p,h in read(b/'inputs.json')['files'].items():assert sha(p)==h,p
 files.extend([s,o,b/'result.json',b/'inputs.json'])
r=read(A/'result.json');assert r['status']=='passed' and r['inputs_sha256']==sha(A/'inputs.json')
assert r['all_bound_files_unchanged'] and r['sidecar_hashes_and_absences_unchanged'] and r['import_sets_equal']
inp=read(A/'inputs.json')
for p,h in inp['files'].items():assert sha(p)==h,p
roots=[Path(p) for p in inp['LEAN_PATH'].split(':')]+[Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/lib/lean')]
resolved=read(A/'resolved-imports.json');imports=read(A/'imported-modules.json')
assert {v['module'] for v in resolved}==set(imports)==set(read(A/'probe-imports.json'))
for v in resolved:
 rel=Path(*v['module'].split('.')).with_suffix('.olean');p=next(root/rel for root in roots if (root/rel).is_file())
 assert str(p)==v['artifact'] and sha(p)==v['sha256']==inp['files'][str(p)]
sc=read(A/'import-sidecars.json');assert len(sc)==4*len(imports)
for v in sc:
 p=Path(v['path']);assert p.exists()==v['exists'];assert not v['exists'] or sha(p)==v['sha256']==inp['files'][str(p)]
rows=read(A/'full-graph.json');g={v['name']:v for v in rows};assert len(g)==len(rows)
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()}
assert all(e<=g.keys() and e==set(g[n]['dependencies']) for n,e in edges.items()) and all(v['kind']!='missing' for v in rows)
owned={v['name']:v for v in read(A/'owned-axioms.json')['rows']}
assert set(owned)==set(read(A/'compiled-inventory.json'))=={n for n,v in g.items() if v['module'] in cohort['modules']}
axes={n for n,v in g.items() if v['kind']=='axiom'};assert axes=={'propext','Quot.sound','Classical.choice'}
H={v['name'] for v in read(A/'imported-drk-theorem-inventory.json')}
allowed={'Drk.FPL.CarriedAnchorFrame.companion._proof_1','Drk.FPL.CarriedAnchorFrame.companion_normSq',
 'Drk.FPL.CarriedAnchorFrame.companion_orthogonal','Drk.FPL.CarriedAnchorFrame.frame_unitary',
 'Drk.FPL.CompactHomogeneousReturn.lift._proof_1','Drk.FPL.CompactHomogeneousReturn.lift_inverse',
 'Drk.FPL.CompactHomogeneousReturn.lift_smul','Drk.FPL.CompactHomogeneousReturn.toCarrier._proof_1',
 '_private.Drk.Papers.NoFreeParameters.CarriedAnchorFrame.0.Drk.FPL.CarriedAnchorFrame.coordinate_unit',
 '_private.Drk.Papers.NoFreeParameters.CompactHomogeneousReturn.0.Drk.FPL.CompactHomogeneousReturn.lift_tail'}
assert H&g.keys()==allowed
accepted={n for n in g if n.endswith('.accepted') or n.endswith('.code_accepted')}
quarter='Concise.NativeJointQuarterTurnCertificate.accepted';assert accepted=={quarter}
assert not any(v['module'].startswith(('NativeJointSpecification','NativeJointCompositional','NativeJointMemberScalarBridge',
 'NativeJointReflectionMembership','NativeJointOperatorMembership','NativeJointHalvingGuardDiagnostic')) for v in rows)
def closure(n):
 s=set();todo=[n]
 while todo:
  x=todo.pop()
  if x not in s:s.add(x);todo.extend(edges[x])
 return s
routes=read(A/'routes.json');assert set(routes)==set(owned)
M='Concise.NativeJointIncidenceOperatorMeaning.';I='Concise.NativeJointIncidenceHalvingMeaning.'
direct_count=0
for n,v in owned.items():
 c=closure(n);actual=axes&c;z=routes[n]
 assert v['equal'] and set(v['builtin_axioms'])==set(v['memoized_axioms'])==actual==set(z['axioms'])
 assert z['closure_count']==len(c) and set(z['direct_body_required'])<=set(g[n]['body_references'])
 if z['direct_body_required']:direct_count+=1
 assert set(z['historical_suppliers_expected_present'])==H&c and set(z['historical_suppliers_forbidden_absent'])==H-(H&c)
 assert set(z['exact_inherited_accepted_suppliers'])==accepted&c
 if v['module']=='NativeJointIncidenceOperatorCore':assert not actual
 elif v['module']=='NativeJointIncidenceOperatorQuotient':
  tail=n.split('.')[-1]
  expect=set() if tail in ['Scalar','ofWord','zero','one','imag','half'] else ({'propext'} if tail in ['zero_ne_one','imag_ne_zero'] else {'Quot.sound'})
  assert actual==expect
 else:
  assert actual==axes and H&c==allowed and accepted&c=={quarter}
  assert 'Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted' in g[n]['type_references']
  required={I+'halving',I+'halving_commutes_actual_turn'}
  if n!=M+'incidenceHalf._proof_1':required|={I+'halving_additive',I+'halving_doubles_to_identity'}
  assert required<=c
 if v['module']!='NativeJointIncidenceOperatorMeaning':
  assert not H&c and not accepted&c
  assert not any(g[x]['module'].startswith(('Mathlib','Drk')) for x in c)
assert len(owned)==164 and sum(v['kind']=='theorem' for v in owned.values())==94
assert len(g)==21373 and sum(map(len,edges.values()))==356424 and direct_count==44
upstreams=read(A/'summary.json')['upstream_checkpoints']
for mp,v in upstreams.items():
 p=Path(mp);assert sha(p)==v['sha256'];mf=read(p);assert len(mf['files'])==v['files']
 for name,h in mf['files'].items():assert sha(p.parent/name)==h
 files.append(p)
files.extend(A/n for n in ['Audit.lean','Probe.lean','run.py','collector-provenance.json','check_routes.py','result.json','inputs.json',
 'summary.json','routes.json','full-graph.json','owned-axioms.json','owned-expression-fingerprints.json','compiled-inventory.json',
 'resolved-imports.json','imported-modules.json','import-sidecars.json','imported-drk-theorem-inventory.json'])
for folder in ['failed-route-policy-1','failed-route-policy-2']:files.extend(p for p in (A/folder).iterdir() if p.is_file())
report={'status':'passed','unresolved':[],'reviewer':'structural_review','independent':True,
 'scope':'Independent audit-helper/policy review plus current source/build/audit/sidecar/input verification and full exported graph recomputation; incorporates the separately pinned independent mathematical source review. No compile or source change.',
 'findings':[
  'All three current source/artifact pairs match their selected first successful strict builds and the pinned peer source review. Every selected current build and fresh audit input rehashes exactly.',
  'The collector owns exactly the three extension modules, includes quotient type references, and compares builtin with independently propagated axiom closures. The exported complete type/body graph has no missing nodes or edges.',
  'All 164 owned routes and 44 direct-body gates match independently computed closures. Abstract core and quotient closures contain no Mathlib/Drk or model-level halving suppliers.',
  'Every model-level owner retains the explicit GluedAdmitted input and the exact ten inherited frame/lift source-theorem suppliers. The Halving record body uses literal incidence halving and its additive/doubling laws; its generated commutation helper requires the commutation theorem.',
  'The one accepted-provider dependency is precisely the inherited QuarterTurnCertificate.accepted through the existing actual-turn construction. It is not a new halving or full-joint accepted provider. The preserved first policy failure was an overbroad exclusion of this existing dependency; the second concerned the generated commutation helper scope.',
  'Embedding, inverse-two, and proper-enlargement proofs follow their intended direct bodies. The abstract Halving laws remain parameters; the model instantiates them from literal carried incidence with retained admission and complex interpretation.',
 ],
 'audit_findings':{'owned':164,'theorems':94,'graph_nodes':len(g),'complete_union_edges':sum(map(len,edges.values())),
  'axiom_distribution':dict(collections.Counter(','.join(sorted(v['builtin_axioms'])) or '[]' for v in owned.values())),
  'routes':len(routes),'direct_body_routes':direct_count,'actual_imports':len(imports),
  'sidecars_present':sum(v['exists'] for v in sc),'sidecars_absent':sum(not v['exists'] for v in sc),
  'exact_historical_suppliers':sorted(allowed),'exact_inherited_accepted_provider':quarter},
 'limits':'This enlarges the generated operator ring by an incidence-instantiated halving generator. It proves a proper embedding and a nonzero inverse-two element in the model; it neither constructs a general field nor supplies a closed native halving certificate or removes source admission/interpretation premises.',
 'reviewed_files':{str(p):sha(p) for p in files}}
out=D/'reviews/structural-independent-audit-review.json';assert not out.exists();out.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(sha(out));print(json.dumps(report['audit_findings']))
