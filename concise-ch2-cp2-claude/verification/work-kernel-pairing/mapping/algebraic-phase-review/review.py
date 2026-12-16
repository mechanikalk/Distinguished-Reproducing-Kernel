"""Independent finite-sample identity and full dependency/path review."""
from pathlib import Path
from collections import defaultdict
import hashlib,json

D=Path(__file__).resolve().parent
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
A=R/'verification/work-kernel-pairing/algebraic-phase'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
files=['AlgebraicPhase.lean','AlgebraicPhase.olean','compile-4-result.json','compile-4.log',
       'Audit-result.json','Audit.log','Audit.lean','audit-head.txt','audit-tail.txt','audit.py',
       'audit-inputs.json','focused-audit.json','full-imported-graph.json',
       'retained-filter-paths.json','validate_scope.py','scope-validation.json',
       'audit-attempt-2/Audit-result.json','audit-attempt-2/Audit.log']
pins={n:sha(A/n) for n in files}
assert pins['AlgebraicPhase.lean']=='17b65454e6c73afa8754e94c55c56f5af7d096ba1f5c2fad65154e30c50f43a5'
assert pins['scope-validation.json']=='01477bbd2ca4c388d27d944a318f884c3359f47a044903b47e5c24fe630a36b7'
build,run,audit,scope=(read(A/n) for n in ['compile-4-result.json','Audit-result.json','focused-audit.json','scope-validation.json'])
assert build['exit_code']==0 and '-DwarningAsError=true' in build['command']
assert build['source_sha256']==pins['AlgebraicPhase.lean']
assert run['exit_code']==1 and run['inputs_sha256']==pins['audit-inputs.json']
assert run['bound_sources_and_artifacts_unchanged'] and build['fixed119_sources_and_artifacts_unchanged']
for p,h in read(A/'audit-inputs.json').items():assert sha(Path(p))==h,p
assert scope['stronger_exclusion']['status']=='failed-and-preserved'
assert scope['stronger_exclusion']['run_exit_code']==1
assert 'Continuity-name exclusion failed: [Filter.Eventually.filter_mono]' in (A/'Audit.log').read_text()

# Exact integer polynomial arithmetic independently checks the two coefficient
# extraction identities; it does not use Lean's linear_combination implementation.
zero=(0,0,0,0,0)
def add(*ps):
 out=defaultdict(int)
 for p in ps:
  for m,c in p.items():out[m]+=c
 return {m:c for m,c in out.items() if c}
def scale(c,p):return {m:c*v for m,v in p.items() if c*v}
def mul(p,q):
 out=defaultdict(int)
 for m,a in p.items():
  for n,b in q.items():out[tuple(x+y for x,y in zip(m,n))]+=a*b
 return {m:c for m,c in out.items() if c}
def var(i):
 m=list(zero);m[i]=1;return {tuple(m):1}
def cube(p):return mul(mul(p,p),p)
c,a,b,d,e=(var(i) for i in range(5))
def difference(k,substitute_a=False):
 left=add(c,scale(k,a),scale(k*k,b))
 right=add(c,scale(k,a if substitute_a else d),scale(k*k,e))
 return add(cube(left),scale(-1,cube(right)))
odd=add(*(scale(weight,add(difference(k),scale(-1,difference(-k))))
          for k,weight in [(1,45),(2,-9),(3,1)]))
even=add(*(scale(weight,add(difference(k,True),difference(-k,True)))
           for k,weight in [(1,270),(2,-27),(3,2)]))
assert odd==scale(180,mul(mul(c,c),add(a,scale(-1,d))))
assert even==scale(1080,mul(mul(c,c),add(b,scale(-1,e))))

raw=read(A/'full-imported-graph.json');graph={r['name']:r for r in raw}
assert len(graph)==len(raw)
old='Concise.PhaseRecovery.form_eq_of_anchor_ball_cubes'
new='Concise.AlgebraicPhase.form_eq_of_anchor_ball_cubes'
sample='Concise.AlgebraicPhase.quadratic_of_six_cube_samples'
def closure(root,entry=None):
 seen={root};todo=list(graph[root][entry+'_references'] if entry else graph[root]['dependencies'])
 while todo:
  name=todo.pop()
  if name in seen:continue
  seen.add(name);todo.extend(graph[name]['dependencies'])
 return seen
oldset,newset=closure(old),closure(new)
assert len(oldset)==15391 and len(newset)==14530
absent={old,'ContinuousAt.eventually_ne','Metric.eventually_nhds_iff','Continuous.continuousAt'}
assert not absent&newset and absent<=oldset
required={sample,'Concise.NoncompactPairing.opposite_scales_in_ball',
          'Concise.NoncompactPairing.affine_diagonal_expand','Concise.PairingRecovery.form_eq_of_affine_diagonal'}
assert required<=newset and sample in graph[new]['body_references']
retained='Filter.Eventually.filter_mono'
assert retained in newset and retained in closure(new,'type') and retained in closure(new,'body')
paths=read(A/'retained-filter-paths.json')
assert paths['focused_audit_sha256']==pins['focused-audit.json'] and paths['full_graph_sha256']==pins['full-imported-graph.json']
for kind,edges in paths['paths'].items():
 assert edges[0]['source']==new and edges[-1]['target']==retained
 if kind!='full':assert edges[0]['target'] in graph[new][kind+'_references']
 current=new
 for edge in edges:
  assert edge['source']==current and edge['target'] in graph[current]['dependencies']
  actual=[k for k in ['type','body'] if edge['target'] in graph[current][k+'_references']]
  assert edge['edge']=='+'.join(actual)
  current=edge['target']
assert paths['paths']['type'][0]['target']=='instCommCStarAlgebraComplex'
assert paths['paths']['body'][0]['target']=='Real.instStarOrderedRing'
assert audit['same_raw_type'] and audit['same_universes_and_kind'] and audit['different_proof_body']
assert audit['old_new_axiom_sets_equal']
owners={new,sample,new+'._simp_1_1'}
assert set(audit['owned_names'])==owners and audit['owned_count']==3
ax={r['name']:r for r in audit['axiom_rows']};assert ax.keys()==owners|{old}
for n,row in ax.items():
 assert row['kind']=='theorem' and row['equal'] and row['builtin_axioms']==row['memoized_axioms']
 assert set(row['builtin_axioms'])==(set() if n.endswith('._simp_1_1') else {'propext','Classical.choice','Quot.sound'})
assert pins=={n:sha(A/n) for n in files}
result={'status':'passed-independent-source-and-scoped-evidence-review','unresolved':[],
 'reviewed_source_sha256':pins['AlgebraicPhase.lean'],'reviewed_artifact_sha256':pins['AlgebraicPhase.olean'],
 'reviewed_files':pins,'review_helper_sha256':sha(Path(__file__)),
 'independent_integer_polynomial_checks':{
  'odd_samples':'45*(Delta1-DeltaMinus1)-9*(Delta2-DeltaMinus2)+(Delta3-DeltaMinus3) = 180*c^2*(a-d)',
  'even_samples_after_a_equals_d':'270*(Delta1+DeltaMinus1)-27*(Delta2+DeltaMinus2)+2*(Delta3+DeltaMinus3) = 1080*c^2*(b-e)',
  'both_identities_exact':True},
 'mathematical_scope':['The common nonzero anchor permits cancellation of c^2 after exact coefficient extraction; no unproved choice of a cubic root is used.',
  'A nonzero t0 from the existing algebraic physical-ball bound is divided by3. k^2<=9 makes all six k*t samples lie in the original ball. The premises ha,hc and universal Ball cube equality are unchanged.',
  'The recovered scaled linear/quadratic coefficients are cancelled using t!=0, then affine diagonal equality and the existing sesquilinear polarization lemma give B=C.',
  'The Lean audit compares exact raw theorem type, universes and kind to the previous PhaseRecovery theorem, while the strict source compilation passes. This is a separate theorem, not a replacement in fixed119.'],
 'observed_dependency_scope':{'old_full_closure':15391,'new_full_closure':14530,
  'absent_from_full_new_closure':sorted(absent),'retained_generic_filter':retained,
  'retained_from_both_type_and_body':True,'three_experimental_owners_fresh_builtin_memo':True,
  'main_two_theorems_axioms':['Classical.choice','Quot.sound','propext'],'generated_helper_axioms':[]},
 'failed_stronger_guard':{'status':'failed-and-preserved','audit_exit_code':1,
  'scope':'The original five-name absence guard is not relabeled a successful Lean audit. Four names are absent; Filter.Eventually.filter_mono remains, with independently checked paths.'},
 'foundational_boundary':'The new proof argument uses finite algebraic interpolation instead of the old local continuity branch. The imported scalar/module/norm/order structures still reach topological facts, including through the unchanged theorem TYPE. No topology-free imported closure, axiom-free scalar derivation, or primitive fixed-point conclusion is proved.',
 'fixed119_modified':False,'main_files_written':False,'original_files_written':False}
out=D/'source-scope-review.json';out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'sha256':sha(out)},indent=2))
