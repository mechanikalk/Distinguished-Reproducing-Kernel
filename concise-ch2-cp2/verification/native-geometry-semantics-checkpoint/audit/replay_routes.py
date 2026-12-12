from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent;R=D.parents[3]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
run=read(D/'Audit-result.json');assert run['exit_code']==0 and run['bound_source_artifact_files_unchanged']
assert run['inputs_sha256']==sha(D/'inputs.json')
for p,h in read(D/'inputs.json')['files'].items():assert sha(R/p)==h,p
raw=read(D/'full-graph.json');by={r['name']:r for r in raw};assert len(raw)==len(by)
assert not any(r['kind']=='missing' for r in raw)
ax=read(D/'owned-axioms.json');names=read(D/'compiled-inventory.json')
assert ax['status']=='passed' and ax['owned_count']==len(ax['rows'])==len(names)
assert {r['name'] for r in ax['rows']}==set(names)
for r in ax['rows']:
 assert r['equal'] and r['builtin_axioms']==r['memoized_axioms']
 assert set(r['builtin_axioms'])<={'Classical.choice','Quot.sound','propext'}
cache={}
def closure(root):
 if root not in cache:
  seen=set();todo=[root]
  while todo:
   n=todo.pop()
   if n in seen:continue
   assert n in by,n;seen.add(n);todo.extend(by[n]['dependencies'])
  cache[root]=seen
 return cache[root]
old=read(D/'old-quadrance-theorems.json');assert len(old)>20
forbidden=set(read(D/'audit-name-checks.json')['exclusions'])
prefixes=['Concise.ProjectionCoefficientSemantics.','Concise.ProjectionCoefficientCore.']
all_rows=[]
for root in names:
 reached=closure(root)
 hits=forbidden&reached;prefixhits={n for n in reached if any(n.startswith(p) for p in prefixes)}
 assert not hits and not prefixhits,(root,hits,prefixhits)
 all_rows.append({'root':root,'closure_count':len(reached),'forbidden_found':[],'prefix_forbidden_found':[]})
S='Concise.NativeGeometrySemantics.';Q='Concise.NativeQuadranceMeaning.'
required={
 S+'normalize_sound':[S+'eval_polyAdd',S+'eval_polyMul',S+'eval_polyNeg',S+'eval_polyConj'],
 S+'checkEq_sound':[S+'normalize_sound',S+'covers_sound'],
 S+'checkFormula_sound':[S+'checkEq_sound',S+'independent_sound',S+'nonzeroPremises_sound'],
 S+'check_sound':[S+'checkFormula_sound'],
 Q+'sentence_iff':[Q+'holds_all_iff',Q+'domain_meaning',Q+'conclusion_meaning',Q+'valuation_x',Q+'valuation_p'],
 Q+'quadrance_spread_of_accepted':[S+'check_sound',Q+'sentence_iff'],
 Q+'quadrance_meaning':[Q+'pairing_meaning',Q+'retained_meaning','Concise.QuadranceSpread.quadrance'],
 Q+'spread_meaning':[Q+'pairing_meaning',Q+'discarded_meaning','Concise.QuadranceSpread.pointLineSpread']}
route_rows=[]
for root,req in required.items():
 direct_req=list(req)
 if root==Q+'sentence_iff':
  direct_req.remove(Q+'holds_all_iff');direct_req.append(Q+'sentence_iff._simp_1_3')
 direct=set(by[root]['body_references']);assert set(direct_req)<=direct,(root,set(direct_req)-direct)
 assert set(req)<=closure(root),(root,set(req)-closure(root))
 route_rows.append({'root':root,'required':req,'direct_body_required':direct_req,'full_closure_count':len(closure(root))})
from collections import Counter
counts=dict(Counter(r['module'] for r in ax['rows']))
r={'status':'passed','owned_count':len(names),'module_owned_counts':counts,'owned_theorem_count':sum(r['kind']=='theorem' for r in ax['rows']),'fresh_builtin_memo_queries':len(names),'axiom_union':sorted(set().union(*(set(r['builtin_axioms']) for r in ax['rows']))),'full_imported_graph_nodes':len(raw),'all_owned_direction_checks':all_rows,'direct_routes':route_rows,'old_quadrance_theorems_excluded':old,'forbidden':sorted(forbidden),'forbidden_prefixes':prefixes,'fresh_evidence_sha256':{p:sha(D/p) for p in ['Audit-result.json','inputs.json','owned-axioms.json','full-graph.json','compiled-inventory.json']},'scope':'Every actual module-owned semantic declaration was queried with builtin and graph-memo axiom collectors, and all its full TYPE/BODY/constructor dependencies exclude every old QuadranceSpread theorem, both old projection coefficient namespaces, and the fixed new target proof/acceptance suppliers. The arbitrary accepted-code endpoint depends directly on generic soundness and exact whole-statement interpretation. Existing QuadranceSpread definitions, complex scalar/field/conjugation laws and standard Lean axioms remain; no foundation elimination claim.','main_files_written':False}
p=D/'routes.json';assert not p.exists();p.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({'status':r['status'],'counts':counts,'owners':len(names),'routes_sha256':sha(p)},indent=2))
