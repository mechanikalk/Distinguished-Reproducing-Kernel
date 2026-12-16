from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent;J=D.parent.parent;F=J/'joint-proof'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
s=F/'NativeJointUniquenessMeaning.lean';o=s.with_suffix('.olean');b=F/'meaning-build-1'
assert sha(s)=='fb7bd6b9958edc47d62602587b43c9d6d06236a582f554f218c070b48bd16a21'
r=read(b/'result.json');assert r['exit_code']==0 and r['bound_inputs_unchanged']
assert '-DwarningAsError=true' in r['command'] and sha(b/'inputs.json')==r['inputs_sha256']
assert r['source_sha256']==sha(s) and r['artifact_sha256']==sha(o)
files=[s,o,b/'result.json',b/'inputs.json',J/'elaboration/NativeJointGenericSentence.lean',F/'NativeJointOutputUniquenessCertificate.lean',F/'NativeJointRelationUniquenessCertificate.lean',D/'output-uniqueness-source-review.json',D/'relation-uniqueness-source-review.json']
for p in files[4:7]:assert read(b/'inputs.json')[str(p)]==sha(p)
report={'status':'passed-independent-uniqueness-meaning-source-review','unresolved':[],
 'review_helper_sha256':sha(Path(__file__)),'reviewed_files':{str(p):sha(p) for p in files},
 'checks':[
 'FullFieldsUnique preserves the exact input generation and two entire output-fields premises with one shared companion. FullRelationUnique preserves generation, the universal companion uniqueness premise and both whole original relations.',
 'Both cached intrinsic formulas have exact elaboration theorems. Their RawHolds equivalences identify evaluation definitionally with the corresponding complete ordinary predicates; getD falsity is unreachable.',
 'The model is parameterized by arbitrary ScalarOps and arbitrary Scalar/Index types of the same universe, with ULift Bool faces. No complex interpretation, scalar laws, choice of presentations or inhabited Index is required.',
 'rules_sound eliminates the Empty rule-code type, so semantic correctness uses only the previously proved generic logical calculus. fields_of_accepted and relation_of_accepted retain arbitrary proofs and actual acceptance hypotheses.',
 'Only the final fields_unique/relation_unique endpoints supply their fixed constructed raw certificates and proved acceptance. These remain conditional uniqueness statements about each input, not output existence or uniqueness of a primitive realization.',
 ],
 'scope':'Independent source/semantic-scope review with exact strict build pins. No duplicate compile or all-owned AX/dependency assertion. Complete joint acceptance and numeric membership remain separate.'}
out=D/'uniqueness-meaning-source-review.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'review':str(out),'sha256':sha(out)}))
