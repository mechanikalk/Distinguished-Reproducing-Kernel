from pathlib import Path
import hashlib,json
E=Path(__file__).resolve().parent;J=E.parent.parent;D=J/'structural-checker'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
builds={'NativeJointStructuralEquality':'equality-core-build-1','NativeJointStructuralEqualityCorrect':'equality-correct-build-2','NativeJointStructuralChecker':'checker-core-build-1','NativeJointStructuralCheckerCorrect':'checker-correct-build-2'}
pins={};inputs={};historical=[]
for n,b in builds.items():
 source=D/(n+'.lean');artifact=D/(n+'.olean');r=read(D/b/'result.json');i=read(D/b/'inputs.json')
 assert r['status']=='passed' and r['exit_code']==0 and r['bound_inputs_unchanged']
 assert r['inputs_sha256']==sha(D/b/'inputs.json') and '-DwarningAsError=true' in i['command']
 assert r['source_sha256']==sha(source) and r['artifact_sha256']==sha(artifact)
 for p,h in i['files'].items():
  if b=='equality-core-build-1' and p==str(D/'NativeJointStructuralEqualityCorrect.lean'):
   snapshot=D/'equality-correct-build-1/source.lean'
   assert h=='7c7dfbbad31e2835d0fae644899c0c1eb9fbc8ac5e12119f6a29f9cf350840a2' and sha(snapshot)==h
   assert 'NativeJointStructuralEqualityCorrect' not in source.read_text()
   historical.append({'path':p,'old_sha256':h,'snapshot':str(snapshot),'scope':'Unimported future correctness source captured before its proof correction; not an input module artifact of the earlier Equality core build.'})
   pins[str(snapshot)]=sha(snapshot)
  else:
   assert p not in inputs or inputs[p]==h;inputs[p]=h
 for p in [source,artifact,D/b/'result.json',D/b/'inputs.json']:pins[str(p)]=sha(p)
for p,h in inputs.items():assert sha(Path(p))==h,p
old=J/'boolean-checker/NativeJointBooleanChecker.lean';new=D/'NativeJointStructuralChecker.lean';tr=read(D/'checker-transformation.json')
assert sha(old)==tr['old_source_sha256'] and sha(new)==tr['new_source_sha256'] and len(tr['changes'])==9
extract=lambda s:s[s.index('def checkTyped '):s.index('\nend Concise.')].strip()
modified=extract(old.read_text())
for row in tr['changes']:
 assert row['before'] in modified;modified=modified.replace(row['before'],row['after'],1)
assert modified==extract(new.read_text())
for p in [old,D/'checker-transformation.json',J/'boolean-checker/NativeJointBooleanCheckerEquivalence.lean']:pins[str(p)]=sha(p)
out={'status':'passed','unresolved':[],'reviewed_files':pins,'review_helper_sha256':sha(Path(__file__)),
 'bound_inputs_rehashed':len(inputs),'explicit_historical_source_snapshot':historical,'new_lean_run':False,'all_owned_axiom_audit_claimed':False,
 'findings':[
 'The raw structural comparisons recurse over every raw term/formula constructor, preserve type annotations and binder indices, reject constructor mismatch and preserve exact ordered fields.',
 'Reverse elaboration is proved for every intrinsically typed term and formula; lookup roundtrip is exact even under binders. Consequently equal erasures imply typed formula equality without a default inhabitant or empty-index assumption.',
 'Raw comparator correctness and typedFormulaEq_eq_decide are universal equalities, not target-specific tests.',
 'Independent text reconstruction confirms exactly nine typed-formula decide comparisons were replaced; all remaining checkTyped/check definitions are byte-identical to the fixed Boolean checker.',
 'checkTyped_eq_boolean treats all22 raw proof constructors for arbitrary inferRule, binder/hypothesis contexts, goal and proof. check_eq_old is unconditional through the separately proved Boolean equivalence.',
 'Semantic soundness is transferred through exact checker equality and retains explicit RuleSound, arbitrary ScalarOps and Index. No new logical or geometric acceptance rule is introduced.'
 ],'scope':'Four fixed strict-compiled source modules and their universal equivalence/soundness proofs. Separate checks and all-owned AX/dependency audit are not claimed by this review.','main_written':False,'original_written':False}
p=E/'structural-checker-source-review.json';p.write_text(json.dumps(out,indent=2)+'\n');print(p,sha(p))
