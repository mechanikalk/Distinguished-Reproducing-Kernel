from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent;R=D.parents[3];J=R/'verification/work-native-joint-specification';Q=J/'boolean-proof-codecs';A=Q/'audit';read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
r=read(A/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['inputs_sha256']==sha(A/'inputs.json')
assert all(r[k] for k in ['bound_files_unchanged','original_sources_artifacts_unchanged','all_imported_primary_artifacts_bound']);assert '-DwarningAsError=true' in r['command']
pins=read(A/'inputs.json')['files'];assert all(sha(Path(p))==h for p,h in pins.items())
for row in read(A/'resolved-import-artifacts.json')['rows']:assert sha(Path(row['artifact']))==row['sha256']
prep=read(A/'preparation.json');assert all(sha(Path(v['path']))==v['sha256'] for v in prep['source_origins'].values())
raw=read(A/'full-graph.json');g={v['name']:v for v in raw};assert len(g)==len(raw)==1170
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()};assert all(v<=g.keys() for v in edges.values())
def closure(n):
 seen=set();todo=[n]
 while todo:
  x=todo.pop()
  if x not in seen:seen.add(x);todo.extend(edges[x])
 return seen
rows=read(A/'owned-axioms.json')['rows'];owners={v['name']:v for v in rows};assert len(owners)==15
mods={'NativeJointBooleanProofCodecs','NativeJointBooleanProofCodecChecks'};assert set(owners)=={n for n,v in g.items() if v['module'] in mods}
axioms={n for n,v in g.items() if v['kind']=='axiom'};assert axioms<={'propext','Quot.sound'}
for n,v in owners.items():
 c=closure(n);assert set(v['builtin_axioms'])==set(v['memoized_axioms'])==axioms&c and v['equal']
 assert not {'Concise.NativeJointExtensible.check','Concise.NativeJointExtensible.checkTyped','Concise.NativeJointExtendedCodecs.rawCheck'}&c
 assert not any(g[m]['module'].startswith(('Mathlib','Drk')) or any(k in g[m]['module'] for k in ['Certificate','ComplexRules','ScalarReflection','Countermodel','NativeJointSentence']) for m in c)
spec=read(A/'route-specs.json');assert len(spec)==13
for n,v in spec.items():
 assert set(v['required'])<=closure(n);assert set(v.get('direct_body',[]))<=set(g[n]['body_references'])
 if v.get('empty_axioms_required'):assert not owners[n]['builtin_axioms']
for m in read(Q/'source-cohort.json')['modules']:
 for ext,k in [('.lean','source_sha256'),('.olean','artifact_sha256')]:assert sha(Q/(m['module']+ext))==m[k]
 br=read(Q/m['build']/'result.json');assert br['exit_code']==0 and br['bound_inputs_unchanged']
files=[Q/'NativeJointBooleanProofCodecs.lean',Q/'NativeJointBooleanProofCodecChecks.lean',Q/'source-cohort.json',Q/'freeze.py']+[A/f for f in ['Audit.lean','run.py','inputs.json','result.json','full-graph.json','owned-axioms.json','compiled-inventory.json','resolved-import-artifacts.json','check_routes.py','route-specs.json','routes.json','summary.json']]
out={'status':'passed','unresolved':[],'owned_count':15,'selected_routes':13,'fresh_lean_rerun':False,'independent_full_closure_replay':True,'imported_artifacts_rehashed':2069,'reviewed_sha256':{str(p):sha(p) for p in files},'review_helper_sha256':sha(Path(__file__)),'source_findings':['Both exact raw decoders must succeed before the actual Boolean checker runs.','Decoded syntax and checked truth are related by actual match branches; malformed numeral branches return false.','Soundness uses the Boolean derivation theorem with explicit arbitrary RuleSound; no target theorem or truth payload is assumed.','Existing generic extended serialization and exact encode/decode roundtrips are reused unchanged.'],'audit_findings':['Exact compiled module-owned inventory covers all15 owners, including generated declarations.','Builtin axiom results equal memoized full graph results; independent TYPE/BODY/dependency union replay agrees for all15.','Eight concrete kernel acceptance/rejection cases and one generic encoded-acceptance transfer are distinguished.','Full closures exclude old proof-building check/checkTyped, Mathlib, Drk and target suppliers.'],'scope':'Read-only independent source, audit-method, lineage and exported evidence review. No new Lean audit; no complete joint certificate, reproductive member, foundation elimination or large numeral materialization claimed.'}
p=D/'boolean-numeric-independent-review.json';p.write_text(json.dumps(out,indent=2)+'\n');print(str(p),sha(p))
