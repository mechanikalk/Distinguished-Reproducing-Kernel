from pathlib import Path
from collections import Counter
import json,hashlib
D=Path(__file__).resolve().parent;N=D.parents[1];R=N.parents[1];read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
run=read(D/'Audit-result.json');assert run['exit_code']==0 and run['bound_source_artifact_files_unchanged'] and run['main130_sources_unchanged'] and run['inputs_sha256']==sha(D/'inputs.json')
for p,h in read(D/'inputs.json')['files'].items():assert sha(R/p)==h,p
ax=read(D/'owned-axioms.json');assert ax['status']=='passed' and ax['owned_count']==54
owned={r['name']:r for r in ax['rows']};assert len(owned)==54 and all(r['module']=='NativeUniquePairSemantics' for r in owned.values())
for r in owned.values():assert r['equal'] and r['builtin_axioms']==r['memoized_axioms'] and set(r['builtin_axioms'])<={'Classical.choice','Quot.sound','propext'}
raw=read(D/'full-graph.json');by={r['name']:r for r in raw};assert len(raw)==len(by)==14542 and all(r['kind']!='missing' for r in raw)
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
allowed=['Concise.'+x+'.' for x in ['NativeGeometryCore','NativeGeometrySemantics','NativeIdealCore','NativeIdealSemantics','NativeUniquePairCore','NativeUniquePairSemantics']]
forbidden_prefixes=['Drk.','Concise.NativeCompanionCore.','Concise.NativeCompanionSemantics.','Concise.NativeUniquePairCodecs.']
all_rows=[]
for n in owned:
 reached=closure(n)
 assert 'sorryAx' not in reached
 assert not any(any(x.startswith(p) for p in forbidden_prefixes) for x in reached)
 assert all(not x.startswith('Concise.') or any(x.startswith(p) for p in allowed) for x in reached)
 all_rows.append({'root':n,'closure_count':len(reached),'passed':True})
S='Concise.NativeUniquePairSemantics.';G='Concise.NativeGeometrySemantics.';I='Concise.NativeIdealSemantics.'
required={S+'check_sound':[S+'allParameters_of_forall',S+'check_matrix_sound'],S+'check_matrix_sound':[S+'checkExistence_sound',I+'check_sound',S+'eval_assign_of_free',S+'independent_not_occurs',I+'eqHolds_append','ExistsUnique'],S+'checkExistence_sound':[I+'check_sound',S+'eval_substitute'],S+'eval_substitute':['Concise.NativeGeometryCore.Term.rec','Concise.NativeUniquePairCore.substitute',S+'assignPair'],S+'eval_assign_of_free':[G+'evalTerm_update_of_not_occurs'],S+'evalProblem':[S+'allParameters',S+'evalMatrix'],S+'evalMatrix':[G+'ContextHolds',I+'EqHolds','ExistsUnique',S+'assignPair'],S+'HoldsProblem':[S+'evalProblem']}
routes=[]
for root,req in required.items():
 assert set(req)<=closure(root)
 assert set(req)<=set(by[root]['body_references']),(root,set(req)-set(by[root]['body_references']))
 routes.append({'root':root,'required':req,'direct_body':req,'local_required':[n for n in req if n.startswith(('Concise.','Drk.'))],'external_required':[n for n in req if not n.startswith(('Concise.','Drk.'))],'full_closure_count':len(closure(root)),'passed':True})
result={'status':'passed','owned_count':54,'owned_theorems':41,'fresh_builtin_memo_queries':54,'axiom_distribution':{','.join(k):v for k,v in Counter(tuple(sorted(r['builtin_axioms'])) for r in owned.values()).items()},'full_imported_graph_nodes':14542,'all_owned_direction_checks':all_rows,'routes':routes,'forbidden':['sorryAx'],'forbidden_prefixes':forbidden_prefixes,'only_allowed_Concise_prefixes':allowed,'scope':'Every actual semantic-owned declaration has fresh builtin/memo AX and full TYPE/BODY/constructor closure checks. Generic soundness reaches actual ExistsUnique semantics, exact substitution and both ideal consequences. No Drk datum/geometric theorem, fixed companion certificate or codec is imported through the proof closure. Scalar complex/field and standard Lean axioms remain. Namespace-shared generated core equations are semantic-owned and are not included in a core AX[] claim.','fresh_evidence_sha256':{p:sha(D/p) for p in ['Audit-result.json','inputs.json','owned-axioms.json','full-graph.json']}}
(D/'routes.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({'status':'passed','routes':len(routes),'sha256':sha(D/'routes.json')}))
