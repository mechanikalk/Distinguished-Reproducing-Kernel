from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent;R=D.parents[3];J=R/'verification/work-native-joint-specification';B=J/'boolean-checker';A=B/'combined-audit';read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
reviewed={}
for area in ['audit','equivalence-audit','combined-audit']:
 H=B/area;r=read(H/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['bound_sources_artifacts_unchanged'] and r['all_actual_import_artifacts_bound'];assert r['inputs_sha256']==sha(H/'inputs.json') and '-DwarningAsError=true' in r['command']
 for f,h in read(H/'inputs.json')['files'].items():assert sha(Path(f))==h
 for v in read(H/'resolved-import-artifacts.json')['rows']:assert sha(Path(v['artifact']))==v['sha256']
 for f in ['Audit.lean','run.py','inputs.json','result.json','owned-axioms.json','owned-expression-fingerprints.json','full-graph.json']:reviewed[str(H/f)]=sha(H/f)
g={r['name']:r for r in read(A/'full-graph.json')};owners={r['name']:r for r in read(A/'owned-axioms.json')['rows']};assert len(g)==1414 and len(owners)==352
edges={n:set(r['dependencies'])|set(r['type_references'])|set(r['body_references']) for n,r in g.items()};assert all(v<=g.keys() for v in edges.values())
def closure(n):
 seen=set();todo=[n]
 while todo:
  x=todo.pop()
  if x not in seen:seen.add(x);todo.extend(edges[x])
 return seen
ax={n for n,v in g.items() if v['kind']=='axiom'};assert ax=={'propext','Quot.sound'}
gates=read(A/'all-owned-route-gates.json');oldg=read(B/'audit/all-owned-route-gates.json');assert set(gates)==set(owners)==set(read(A/'compiled-inventory.json'))
for n,r in owners.items():
 c=closure(n);gate=gates[n];assert ax&c==set(r['builtin_axioms'])==set(r['memoized_axioms']);assert r['equal']
 assert not set(gate['forbidden'])&c and not any(k.startswith(p) for k in c for p in gate['forbidden_prefixes']);assert not any(g[k]['module'].startswith(('Mathlib','Drk')) for k in c)
 if n in oldg:
  for k,v in oldg[n].items():
   if k!='full_dependency_count':assert gate[k]==v,(n,k)
 if gate['empty_axioms_required']:assert not ax&c and 'Concise.NativeJointExtensible.Derivation' not in c
spec=read(A/'route-specs.json');assert len(spec)==15
for n,s in spec.items():assert set(s['required'])<=closure(n) and set(s['direct_body'])<=set(g[n]['body_references'])
maps=[]
for area in ['audit','equivalence-audit','combined-audit']:
 H=B/area;maps.append([{r['name']:r for r in read(H/'owned-axioms.json')['rows']},{r['name']:r for r in read(H/'owned-expression-fingerprints.json')},{r['name']:r for r in read(H/'full-graph.json')}])
old,eq,now=maps;shared=set(old[0])&set(eq[0]);assert len(shared)==35 and set(now[0])==set(old[0])|set(eq[0]);changed=[];nonshared=0
for n in now[0]:
 if n not in shared:
  base=old if n in old[0] else eq;assert all(now[i][n]==base[i][n] for i in range(3));nonshared+=1;continue
 assert now[0][n]==old[0][n];assert {k:v for k,v in eq[0][n].items() if k!='module'}=={k:v for k,v in now[0][n].items() if k!='module'}
 for k in ['type_expr_structural_hash','universe_parameters']:assert old[1][n][k]==eq[1][n][k]==now[1][n][k]
 def normalized_graph(m):return {k:v for k,v in m[2][n].items() if k!='module'}
 first=now[1][n]==old[1][n] and normalized_graph(now)==normalized_graph(old);second=now[1][n]==eq[1][n] and normalized_graph(now)==normalized_graph(eq)
 assert first or second
 if not first:changed.append(n)
assert nonshared==317 and len(changed)==13;resolution=read(A/'generated-variant-resolution.json');assert sorted(changed)==resolution['shared_body_variant_changed_from_first_names']
v=read(A/'variant-verification.json');assert v['status']=='passed' and v['first_body_variant_changed_count']==13
for p,h in v['inputs_sha256'].items():assert sha(Path(p))==h
for f in ['check_routes.py','verify_variants.py','variant-verification.json','generated-variant-resolution.json','summary.json','route-specs.json','all-owned-route-gates.json','routes.json']:reviewed[str(A/f)]=sha(A/f)
for p in [B/'freeze.py',B/'combined-source-cohort.json',J/'elaboration/reviews/boolean-equivalence-source-review.json',J/'elaboration/reviews/boolean-checker-source-review.json']:reviewed[str(p)]=sha(p)
out={'status':'passed','unresolved':[],'owned_count':352,'selected_routes':15,'reviewed_sha256':reviewed,'review_helper_sha256':sha(Path(__file__)),'independent_closure_and_variant_replay':True,'new_lean_run':False,'findings':['Actual combined module ownership is352 distinct declarations, not141+246.','All317 nonshared rows match their prior fingerprints, direct references, module, kind and measured axiom sets.','All35 overlapping generated names preserve type fingerprints, universes, kind and AX;13 actual proof bodies/direct references select the recorded Equivalence variant. This is explicitly not raw expression preservation.','All141 previous owner predicates remain enforced; all211 unique Equivalence owners additionally exclude model-soundness and target suppliers.','Full TYPE/BODY/dependency union independently reproduces all352 builtin/memo axiom sets and15 positive route requirements.','Physically restricted12-private-module forest plus pinned standard library binds2060 imported modules, without Mathlib or Drk.','Unconditional all-context computational acceptance equivalence is proved separately from soundness; explicit RuleSound remains required for mathematical truth.'],'scope':'Read-only independent collector, policy, build lineage, measured owner/variant and complete exported-graph review; no duplicate Lean query or source edits.'}
p=D/'boolean-combined-independent-review.json';p.write_text(json.dumps(out,indent=2)+'\n');print(str(p),sha(p))
