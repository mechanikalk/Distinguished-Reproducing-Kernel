"""Seal the current positive-foundation continuation; never overwrite prior evidence."""
from pathlib import Path
from datetime import datetime,timezone
from collections import Counter
import json,hashlib
T=Path(__file__).resolve().parent;R=T.parents[1]
L=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def rehash(files):
 for p,h in files.items():assert sha(p)==h,p
sources=[T/'NativePositiveFoundations.lean']
for sub in ['positive-rules','inverse-certificates','hyperbolic-series','noncompact-sections','membership']:
 sources.extend((T/sub).glob('Native*.lean'))
assert len(sources)==24,len(sources)
records=[];build_evidence=[]
for source in sorted(sources):
 hs=sha(source);ha=sha(source.with_suffix('.olean'));candidates=[]
 for p in (source.parent/'builds').rglob('result.json'):
  d=read(p)
  if d.get('status')!='passed' or d.get('exit_code')!=0 or d.get('source_sha256')!=hs or d.get('artifact_sha256')!=ha:continue
  inputs=read(p.parent/'inputs.json')
  bound=d.get('dependencies',inputs.get('files',{}))
  if all(Path(k).is_file() and sha(k)==v for k,v in bound.items()):candidates.append(p)
 assert candidates,source
 p=sorted(candidates)[-1];d=read(p);ip=p.parent/'inputs.json';inputs=read(ip)
 assert sha(ip)==d['inputs_sha256'] and sha(p.parent/'output.log')==d['output_log_sha256']
 assert '-DwarningAsError=true' in inputs['command'] and d.get('inputs_unchanged',d.get('all_inputs_unchanged'))
 snapshot=Path(inputs['source_snapshot']);assert sha(snapshot)==hs
 artifact=source.with_suffix('.olean')
 records.append({'module':source.stem,'source':str(source),'source_sha256':hs,'artifact':str(artifact),'artifact_sha256':ha,
  'build_result':str(p),'build_result_sha256':sha(p),'legacy_comparison':source.parent.name=='membership'})
 build_evidence.extend([ip,p.parent/'output.log',snapshot])

inventories=sorted(T.glob('*/*owned-axioms.json'))
assert len(inventories)==7
owners={};occurrences={}
for p in inventories:
 d=read(p);assert d['status']=='passed'
 for row in d['rows']:
  n=row['name'];axes=sorted(row.get('axioms',row.get('builtin_axioms',[])))
  assert set(axes)<={'propext','Quot.sound','Classical.choice'},(n,axes)
  v={'axioms':axes,'theorem':row.get('is_theorem',row.get('kind')=='theorem'),'legacy_comparison':p.parent.name=='membership'}
  occurrences.setdefault(n,[]).append(str(p))
  if n in owners:
   assert owners[n]['axioms']==axes and owners[n]['theorem']==v['theorem'],n
   v['legacy_comparison']=v['legacy_comparison'] and owners[n]['legacy_comparison']
  owners[n]=v
summaries=sorted(T.glob('*/*summary.json'))
reviews=sorted(T.glob('*/reviews/*.json'))+[T/'reviews/preservation.json']
required=['positive-rules/reviews/foundation-status-independent-review.json',
 'inverse-certificates/reviews/foundation-status-independent-review.json',
 'hyperbolic-series/reviews/foundation-status-series-source-review.json',
 'hyperbolic-series/reviews/membership-convergence-independent-review.json',
 'noncompact-sections/reviews/membership-independent-review.json',
 'noncompact-sections/reviews/membership-exact-positive-independent-review.json',
 'membership/reviews/structural-independent-review.json']
for rel in required:assert T/rel in reviews,rel
for p in summaries+reviews:
 d=read(p);assert 'pass' in d['status'] and not d.get('unresolved',[]),p
 rehash(d.get('reviewed_files',{}))
imports=read(T/'entrypoint-imports.json');assert imports['Mathlib_Drk_imports_absent']
assert not any(n.startswith(('Mathlib','Drk')) for n in imports['actual_imports'])
probe=T/'builds/PositiveFoundationImports/0001/result.json';assert read(probe)['status']=='passed';rehash(read(probe)['dependencies'])
prior=R/'verification/work-native-scalar-identification/checkpoint.json'
assert sha(T/'provenance/README-before-positive-foundations.md')==read(prior)['evidence'][str(R/'README.md')]
free={n:v for n,v in owners.items() if not v['legacy_comparison']}
evidence=inventories+summaries+reviews+build_evidence+[prior,T/'entrypoint-imports.json',probe,T/'README.md',R/'README.md',
 T/'provenance/README-before-positive-foundations.md',T/'check_entrypoint.py',T/'check_preservation.py',T/'run_lean.py',T/'build_core.py',Path(__file__),T/'foundation-progress.json']
report={'status':'native-positive-inverse-members-and-exact-hyperbolic-positivity-verified-full-goal-open',
 'time_utc':datetime.now(timezone.utc).isoformat(),'goal_complete':False,'original_written':False,
 'previous_goal_turn_classification':'progress','previous_progress_evidence':{'checkpoint':str(prior),'sha256':sha(prior),'current_cached_entrypoint_rechecked':True},
 'compiler_sha256':sha(L/'bin/lean'),'modules':records,'mathematical_modules':23,'mathlib_free_mathematical_modules':18,
 'legacy_comparison_modules':5,'additional_entrypoint_modules':1,'entrypoint':str(T/'NativePositiveFoundations.lean'),
 'entrypoint_Mathlib_Drk_imports_absent':True,'audit_import_count_including_Lean_module':len(imports['actual_imports']),
 'owned_declarations':len(owners),'owned_theorems':sum(v['theorem'] for v in owners.values()),
 'mathlib_free_owned_declarations':len(free),'mathlib_free_owned_theorems':sum(v['theorem'] for v in free.values()),
 'owned_declaration_inventory_records':sum(map(len,occurrences.values())),
 'repeated_generated_auxiliary_names':{n:ps for n,ps in occurrences.items() if len(ps)>1},
 'count_scope':'Distinct compiled declaration names including private/generated helpers, not independent mathematical claims; duplicates require identical kind and axiom set.',
 'axiom_distribution':dict(Counter(','.join(v['axioms']) or '[]' for v in owners.values())),
 'evidence':{str(p):sha(p) for p in evidence},'proved':read(T/'foundation-progress.json')['proved'],
 'remaining':read(T/'foundation-progress.json')['remaining'],
 'audit_scope':'Strict local builds for all 23 mathematical modules plus entrypoint, all-owned builtin-axiom inventories, independent source reviews, exact core import inspection and bounded preservation hashes. No new whole-project build or complete declaration dependency-graph replay.'}
with (T/'checkpoint.json').open('x') as out:json.dump(report,out,indent=2,sort_keys=True);out.write('\n')
print(json.dumps({'checkpoint':str(T/'checkpoint.json'),'sha256':sha(T/'checkpoint.json'),'modules':len(records),'owners':len(owners),'theorems':report['owned_theorems'],'mathlib_free_owners':len(free)}))
