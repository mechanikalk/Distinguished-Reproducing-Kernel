from pathlib import Path
from collections import Counter,deque
import json,hashlib
D=Path(__file__).resolve().parent;Y=D.parent;R=Y.parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
run=read(D/'audit-1/result.json');assert run['exit_code']==0 and run['bound_sources_artifacts_unchanged']
assert run['inputs_sha256']==sha(D/'audit-1/inputs.json') and '-DwarningAsError=true' in run['command']
for rel,h in read(D/'audit-1/inputs.json').items():assert sha(R/rel)==h,rel
G={r['name']:r for r in read(D/'full-graph.json')};ax=read(D/'owned-axioms.json');owners={r['name']:r for r in ax['rows']}
assert ax['status']=='passed' and len(owners)==ax['owned_count']==67 and len(G)==15495
assert all(r['equal'] and r['builtin_axioms']==r['memoized_axioms'] and set(r['builtin_axioms'])<={'propext','Quot.sound','Classical.choice'} for r in owners.values())
helper='Drk.FPL.CarriedAnchorFrame.companion._proof_1'
assert {n for n,r in G.items() if 'Drk.' in n and r['kind']=='theorem'}=={helper}
fixed=['Concise.NativeFrameKernelCore.certificate','Concise.NativeFrameKernelCore.accepted','Concise.NativeFrameKernelCore.overlap_accepted','Concise.NativeKernelReturnCore.certificate','Concise.NativeKernelReturnCore.kernel_accepted','Concise.NativeKernelReturnMeaning.whole_kernel','Concise.NativeCompanionCore.certificate','Concise.NativeCompanionCore.accepted','Concise.NativeCompanionMeaning.full_of_accepted']
assert not set(fixed)&G.keys()
def closure(n):
 seen=set();todo=[n]
 while todo:
  x=todo.pop()
  if x in seen:continue
  seen.add(x);todo+=G[x]['dependencies']
 return seen
def path(root,target):
 seen={root};q=deque([(root,[])])
 while q:
  n,p=q.popleft()
  if n==target:return p
  for dep in G[n]['dependencies']:
   if dep in seen:continue
   seen.add(dep);edge='TYPE' if dep in G[n]['type_references'] else 'BODY' if dep in G[n]['body_references'] else 'CONSTRUCTOR'
   q.append((dep,p+[{'from':n,'edge':edge,'to':dep}]))
 return None
P='Concise.NativeFrameKernelMeaning.'
req={P+'eval_returned':[P+'eval_u00',P+'eval_u01',P+'eval_u10',P+'eval_u11','Drk.FPL.CommutatorSelection.tangentGenerator','Drk.FPL.CarriedAnchorFrame.companion'],P+'premises_iff':[P+'phase_unit_iff','Concise.NativeCompanionMeaning.coordinate_unit_iff'],P+'matrix_at_valuation_iff':[P+'premises_iff',P+'eval_returned',P+'eval_original','Concise.NativeEqualitySemantics.eval_kernel'],P+'problem_iff_full':[P+'holds_iff_matrices',P+'matrix_realized',P+'matrix_at_valuation_iff'],P+'full_of_accepted':[P+'problem_iff_full','Concise.NativeEqualityProblemSemantics.check_sound','Concise.NativeEqualitySemantics.check_sound','Concise.NativeIdealSemantics.check_sound']}
rows=[]
for n,required in req.items():
 reached=closure(n);assert set(required)<=reached,(n,set(required)-reached)
 rows.append({'root':n,'required':required,'all_required_reached':True,'full_dependency_count':len(reached),'fixed_proof_suppliers_absent':fixed,'old_Drk_theorem_diagnostics':sorted({helper}&reached),'numeric_helper_path':path(n,helper)})
out={'status':'passed','actual_owned_count':67,'owned_theorems':59,'all_owned_builtin_memo_equal':True,'axiom_distribution':{'empty':33,'propext_only':1,'standard_three':33},'full_graph_nodes':15495,'routes':rows,
 'all_owned_old_mathematical_Drk_theorems_absent':True,'sole_old_Drk_theorem_reachable':{'name':helper,'type':'NeZero (1 + 1)','body':'Nat.instNeZeroSucc','scope':'Numeric index helper only, required by the existing companion definition; not an old geometric law.'},
 'source_sha256':sha(D/'NativeFrameKernelMeaning.lean'),'artifact_sha256':sha(D/'NativeFrameKernelMeaning.olean'),'audit_result_sha256':sha(D/'audit-1/result.json'),'owned_axioms_sha256':sha(D/'owned-axioms.json'),'full_graph_sha256':sha(D/'full-graph.json'),
 'scope':'Exact two-way interpretation of the encoded frame problem as whole kernel function equality, using only unit phase and unit direction. Arbitrary accepted-proof soundness reaches the generic checker and excludes all measured old Drk mathematical theorems and fixed target certificates. Complex scalar/norm/field and Lean foundations remain. Both faces include all points under total complex inversion, including poles.'}
(D/'routes.json').write_text(json.dumps(out,indent=2)+'\n');print(sha(D/'routes.json'))
