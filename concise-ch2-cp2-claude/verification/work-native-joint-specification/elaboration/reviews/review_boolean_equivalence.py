from pathlib import Path
import hashlib,json,re
D=Path(__file__).resolve().parent;J=D.parent.parent;F=J/'boolean-checker'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
s=F/'NativeJointBooleanCheckerEquivalence.lean';o=s.with_suffix('.olean');b=F/'equivalence-build-5'
assert sha(s)=='3a814ac18ed779afc907ba4691424ce2668731afe6eb029fdfd0d4773ad7d102'
r=read(b/'result.json');inp=read(b/'inputs.json')
assert r['exit_code']==0 and r['bound_inputs_unchanged'] and '-DwarningAsError=true' in inp['command']
assert sha(b/'inputs.json')==r['inputs_sha256'] and sha(s)==r['source_sha256'] and sha(o)==r['artifact_sha256']
files=[s,o,b/'result.json',b/'inputs.json',F/'NativeJointBooleanChecker.lean',F/'NativeJointBooleanChecker.olean',J/'extensions/NativeJointExtensibleChecker.lean',D/'boolean-checker-source-review.json']
assert sha(files[-1])=='aa5548235dc62baa1ca207828313bc135bde3d577574a57770c1bf415693a957'
body=s.read_text().split('theorem checkTyped_eq_old')[1].split('theorem check_eq_old')[0]
branches=re.findall(r'^  \| (\w+)',body,re.M);assert len(set(branches))==len(branches)==22
report={'status':'passed-independent-checker-equivalence-source-review','unresolved':[],
 'review_helper_sha256':sha(Path(__file__)),'reviewed_files':{str(p):sha(p) for p in files},
 'checks':[
 'checkTyped_eq_old is unconditional for every RuleInference, binder context, typed hypothesis context, typed goal and all22 raw Proof constructors. It equates old Option.isSome with the new Boolean evaluator; no RuleSound or target-specific assumption is needed for evaluator correspondence.',
 'bind_isSome and provided_const erase only Option success structure; castProof_isSome retains the exact q=p comparison. lookupHyp_formula preserves the selected formula through each weakening, including missing hypotheses.',
 'Every logical constructor is handled by induction over the actual proof. Context shifts, typed argument elaboration, capture-avoiding substitutions, extensionality and exact conclusion comparisons remain those of both fixed evaluators.',
 'The dependent rule branch splits its actual inference result and uses castProof_isSome; this avoids changing or dropping the stored inference equality proof. It covers arbitrary successful and failed inference procedures.',
 'check_eq_old handles failed/successful whole-formula elaboration and applies the typed theorem, proving exact top-level Boolean equality for arbitrary raw proof and formula.',
 'The local unusedSimpArgs suppression affects only lint for exhaustive case simplification. All declarations remain kernel checked under the strict warning-as-error build. Fixed checker/core/soundness modules were not edited.',
 ],
 'scope':'Independent source/equivalence review with exact successful strict build pins; this now strengthens the earlier source review to a formal all-input acceptance equality. It adds no proof rule, no accepted target proof, and no semantic model law. Focused fresh AX/dependency audit is separately owned by the author.'}
out=D/'boolean-equivalence-source-review.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'review':str(out),'sha256':sha(out)}))
