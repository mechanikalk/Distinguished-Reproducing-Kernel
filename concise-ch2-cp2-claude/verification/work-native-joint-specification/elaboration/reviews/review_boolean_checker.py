from pathlib import Path
import hashlib,json,re
D=Path(__file__).resolve().parent;J=D.parent.parent;F=J/'boolean-checker'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
configs=[('NativeJointBooleanChecker','core-build-1'),('NativeJointBooleanCheckerSoundness','soundness-build-2'),('NativeJointBooleanCheckerChecks','checks-build-2')]
reviewed={}
for m,b in configs:
    s=F/(m+'.lean');o=s.with_suffix('.olean');r=read(F/b/'result.json')
    assert r['exit_code']==0 and r['bound_inputs_unchanged'] and '-DwarningAsError=true' in read(F/b/'inputs.json')['command']
    assert sha(s)==r['source_sha256'] and sha(o)==r['artifact_sha256']
    assert sha(F/b/'inputs.json')==r['inputs_sha256']
    for p in [s,o,F/b/'inputs.json',F/b/'result.json']:reviewed[str(p)]=sha(p)
old=J/'extensions/NativeJointExtensibleChecker.lean';reviewed[str(old)]=sha(old)
oldbranches=set(re.findall(r'^  \| \.(\w+)',old.read_text().split('def checkTyped')[1].split('\ndef check ')[0],re.M))
new=(F/'NativeJointBooleanChecker.lean').read_text()
newbranches=set(re.findall(r'^  \| \.(\w+)',new.split('def checkTyped')[1].split('\ndef check ')[0],re.M))
assert oldbranches==newbranches and len(newbranches)==22
tests=(F/'NativeJointBooleanCheckerChecks.lean').read_text();labels=re.findall(r'^  \("([^"]+)"',tests,re.M);assert len(labels)==36
report={'status':'passed-independent-boolean-checker-source-review','unresolved':[],
 'review_helper_sha256':sha(Path(__file__)),'reviewed_files':reviewed,'matched_existing_constructors':sorted(newbranches),'kernel_agreement_cases':labels,
 'checks':[
 'All22 existing raw proof constructors are represented. Source comparison retains typed goal elaboration, actual inference context, exact formula comparison and recursive proof checks; no target or new inference rule is added.',
 'The Boolean value replaces only construction of Type-valued Derivation objects during evaluation. provided propagates missing elaborations/inference as false, and lookupFormula preserves zero/newest hypothesis indexing.',
 'Universal/existential/funExt branches use exactly the existing shifted hypothesis contexts, capture-avoiding substitution and renamed outer goal. Existential elimination cannot leak its witness. Equality substitution checks both equality and substituted premise before exact target comparison.',
 'Scalar and non-scalar types are checked by the same elaborate/expect functions. Beta, product projections and extensionality retain their exact typed constructor shapes; no syntactically different conclusion is accepted merely by being well formed.',
 'checkTyped_derivation proves every successful Boolean check yields Nonempty of the original Derivation, by induction over the actual proof. It does not postulate equivalence or truth and does not choose a derivation outside Prop.',
 'check_sound uses the original closed_sound and retains precisely its explicit RuleSound premise for the same operations and arbitrary Index. No Inhabited Index, field law or geometric certificate is inserted.',
 'The36 kernel examples compare both checkers against explicit expected results, covering every constructor plus binder capture, escaping existential, type and conclusion failures. The separate arbitrary-proof theorem rules out a closed index witness by specializing soundness to PEmpty.',
 ],
 'scope':'Independent source/soundness and strict-lineage review of three fixed modules, with branch/case inventories. No duplicate build/AX audit and no formal global equality claim between old/new checker outputs; only the stated successful-check-to-existing-derivation soundness is proved. Initial failed soundness/tests attempts remain with the author.'}
out=D/'boolean-checker-source-review.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'review':str(out),'sha256':sha(out)}))
