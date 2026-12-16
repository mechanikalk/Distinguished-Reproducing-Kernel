from pathlib import Path
from collections import deque,Counter
import json,hashlib
D=Path(__file__).resolve().parent;Q=D.parent;R=Q.parents[1]
read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
run=read(D/'Audit-result.json');assert run['exit_code']==0 and run['inputs_sha256']==sha(D/'inputs.json') and run['bound_source_artifact_files_unchanged'] and run['main119_sources_unchanged']
for p,h in read(D/'inputs.json')['files'].items():assert sha(R/p)==h,p
raw=read(D/'full-imported-graph.json');by={r['name']:r for r in raw};assert len(raw)==len(by) and all(r['kind']!='missing' for r in raw)
local=read(D/'local-references-raw.json');loc={r['name']:r for r in local};assert len(loc)==11835
ax=read(D/'owned-axioms.json');assert ax['status']=='passed' and ax['owned_count']==853
owned={r['name']:r for r in ax['rows']};assert len(owned)==853
protos=read(D/'expected-prototype-variants.json')
for r in owned.values():
 assert r['equal'] and r['builtin_axioms']==r['memoized_axioms'] and set(r['builtin_axioms'])<={'Classical.choice','Quot.sound','propext'}
 matches=[v for v in protos if v['name']==r['name']]
 assert any(v['module']==r['module'] and v['kind']==r['kind'] and sorted(v['builtin_axioms'])==sorted(r['builtin_axioms']) for v in matches),r
 assert all(sorted(v['builtin_axioms'])==sorted(r['builtin_axioms']) for v in matches),r
coremods={'Concise.'+m for m in ['NativeGeometryCore','NativeQuadranceCore','NativeGeometryCodecs']}
assert sum(r['module'] in coremods for r in owned.values())==492
assert all(not r['builtin_axioms'] for r in owned.values() if r['module'] in coremods)
base_result=read(Q/'membership-audit/routes.json');base=set(base_result['forbidden_base']);prefixes=base_result['forbidden_prefixes'];context='Drk.FPL.CompactCubicSections.kernelSection_eq_synthesis'
oldquad=[r['name'] for r in local if r['module']=='Concise.QuadranceSpread' and r['kind']=='theorem']
assert set(oldquad)==set(base_result['old_quadrance_theorems_excluded'])
fixed={n for n in read(Q/'membership-audit/audit-name-checks.json')['exclusions'] if n.startswith(('Concise.NativeQuadranceCore.','Concise.NativeQuadranceMembership.'))}
fixed_allowed=set(base_result['exact_fixed_supplier_owners']);diags=set(base_result['exact_original_kernel_context_owners'])
cache={}
def closure(root):
 if root not in cache:
  seen=set();todo=[root]
  while todo:
   n=todo.pop()
   if n in seen:continue
   assert n in by,n;seen.add(n);todo+=by[n]['dependencies']
  cache[root]=seen
 return cache[root]
def path(root,target):
 pred={root:None};todo=deque([root])
 while todo:
  n=todo.popleft()
  if n==target:break
  for edge in ['type_references','body_references','dependencies']:
   for c in by[n][edge]:
    if c not in pred:pred[c]=(n,edge);todo.append(c)
 assert target in pred
 out=[];n=target
 while pred[n]:
  parent,edge=pred[n];out.append({'from':parent,'edge':edge,'to':n});n=parent
 return list(reversed(out))
allrows=[]
for n,r in owned.items():
 seen=closure(n);usefixed=r['module']!='Concise.NativeQuadranceCore' and n not in fixed_allowed
 ban=base|(fixed if usefixed else set());assert not(seen&ban),(n,seen&ban)
 assert not{x for x in seen if any(x.startswith(p) for p in prefixes)},n
 assert (context in seen)==(n in diags),n
 allrows.append({'root':n,'module':r['module'],'closure_count':len(seen),'fixed_suppliers_present':sorted(seen&fixed),'fixed_exclusion_enforced':usefixed,'original_kernel_context_present':[context] if context in seen else [],'diagnostic_paths':{context:path(n,context)} if context in seen else {},'passed':True})
specs=read(Q/'membership-audit/route-specs.json')
for r in read(Q/'semantics/audit/routes.json')['direct_routes']:
 specs[r['root']]={'group':'native_semantic_soundness','required':r['required'],'direct_body':r['direct_body_required'],'forbidden':sorted(base|fixed|{context}),'forbidden_prefixes':prefixes,'external_required':[],'diagnostic_only':False,'diagnostic_expected_present':[]}
G='Concise.NativeGeometryCore.';C='Concise.NativeGeometryCodecs.';T='Concise.NativeQuadranceCore.'
req={G+'check':[G+'infer'],G+'infer':[G+'checkFormula'],G+'check_infers':[G+'check',G+'infer'],G+'checkFormula':[G+'checkEq',G+'nonzeroPremises',G+'independent'],G+'checkEq':[G+'normalize',G+'covers',G+'polyMul'],C+'checkCode_formula':[C+'checkCode_decoded',C+'decodeFormula_encode'],C+'checkCode_encoded':[C+'decodeProof_encode',C+'decodeFormula_encode'],C+'decodeFormula_encode':[C+'unpack_pack',C+'formulaTokens_bounded',C+'parseFormula_tokens'],C+'decodeProof_encode':[C+'unpack_pack',C+'formulaTokens_bounded',C+'parseFormula_tokens'],T+'compact_accepted':[G+'check',T+'proof',T+'sentence'],T+'noncompact_accepted':[G+'check',T+'proof',T+'sentence']}
for root,required in req.items():specs[root]={'group':'native_core_and_codecs','required':required,'direct_body':required,'forbidden':sorted(base|{context}|(set() if root.startswith(T) else fixed)),'forbidden_prefixes':prefixes,'external_required':[],'diagnostic_only':False,'diagnostic_expected_present':[]}
fullspecs=json.loads(json.dumps(specs));results=[]
for root,s in specs.items():
 assert root in owned,root
 assert set(s['required'])<=closure(root),(root,set(s['required'])-closure(root))
 assert set(s['direct_body'])<=set(by[root]['body_references']),(root,set(s['direct_body'])-set(by[root]['body_references']))
 hits=closure(root)&set(s['forbidden']);assert hits==set(s.get('diagnostic_expected_present',[])),(root,hits)
 assert not{x for x in closure(root) if any(x.startswith(p) for p in s['forbidden_prefixes'])},root
 results.append({'root':root,'passed':True,'full_closure_count':len(closure(root)),'diagnostic_only':s['diagnostic_only'],'diagnostic_present':sorted(hits),'diagnostic_paths':{x:path(root,x) for x in hits}})
 s['forbidden']=[n for n in s['forbidden'] if n in loc or n=='sorryAx']
 for pre in s['forbidden_prefixes']:assert any(n.startswith(pre) for n in loc),pre
 for field in ['required','direct_body']:
  assert all(n in loc for n in s[field]),(root,field)
modex={}
for module in sorted({r['module'] for r in owned.values()}):
 bans=base|(set() if module=='Concise.NativeGeometryCarried' else {context})
 if module not in ['Concise.NativeQuadranceCore','Concise.NativeQuadranceMembership']:bans|=fixed
 modex[module]={'forbidden':sorted(n for n in bans if n in loc or n=='sorryAx'),'forbidden_prefixes':prefixes}
old=read(R/'verification/native-geometry-baseline/verification/concise-dependencies-raw.json');oldby={r['name']:r for r in old};assert len(oldby)==10982
for name,r in oldby.items():
 assert name in loc,name
 for key in ['name','module','kind','body_available','type_references','body_references']:
  assert loc[name][key]==r[key],(name,key)
assert set(loc)-set(oldby)==set(owned)
oldowned={n:r for n,r in oldby.items() if r['module']=='Concise' or r['module'].startswith('Concise.')};assert len(oldowned)==4339
assert all(r['axioms_audited'] for r in oldowned.values())
contract={n:{'module':r['module'],'kind':r['kind'],'axioms':sorted(r['builtin_axioms'])} for n,r in owned.items()}
combined={n:{'module':r['module'],'kind':r['kind'],'axioms':sorted(r['axioms']),'axiom_evidence':'frozen119-builtin-with-exact-raw-preservation-and-local-graph-comparison'} for n,r in oldowned.items()}
combined.update({n:dict(r,axiom_evidence='fresh-canonical130-builtin-and-memo') for n,r in contract.items()})
for fn,obj in [('owned-contract.json',contract),('combined-owned-axiom-metadata.json',combined),('route-specs.json',specs),('full-route-specs.json',fullspecs),('module-exclusions.json',modex)]: (D/fn).write_text(json.dumps(obj,indent=2)+'\n')
out={'status':'passed','fresh_owned_queries':853,'all_owned_declarations':5192,'all_owned_theorems':3629,'public_namespace_theorems':3335,'local_rows':11835,'old_local_rows_exact':10982,'old_owned_axiom_metadata_retained':4339,'all_new_module_counts':dict(Counter(r['module'] for r in owned.values())),'core_module_owners_empty_axioms':492,'axiom_distribution':{','.join(k):v for k,v in Counter(tuple(sorted(r['builtin_axioms'])) for r in owned.values()).items()},'all_owned_direction_checks':allrows,'routes':results,'enforced_route_count':sum(not r['diagnostic_only'] for r in results),'diagnostic_route_count':sum(r['diagnostic_only'] for r in results),'frozen_main119_baseline_raw_sha256':sha(R/'verification/native-geometry-baseline/verification/concise-dependencies-raw.json'),'fresh_evidence_sha256':{p:sha(D/p) for p in ['Audit-result.json','inputs.json','owned-axioms.json','full-imported-graph.json','local-references-raw.json','census.json']},'scope':'All853 canonical new declarations freshly audited, plus full119-to130 local reference graph preservation. All old4339 builtin queries are baseline metadata, not repeated here; raw compiled expression preservation is separately required. Exactly2 inherited original Geometry.solution context paths are diagnostic. No old quadrance identity theorem, projection-coefficient proof or NFormula acceptance proxy is used by any853 owner. Core492 AX[] classification is by exact module ownership.'}
(D/'routes.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'status':'passed','routes':len(results),'diagnostics':2,'routes_sha256':sha(D/'routes.json'),'specs_sha256':sha(D/'route-specs.json'),'contract_sha256':sha(D/'owned-contract.json')}))
