from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent;J=D.parent.parent;F=J/'joint-proof'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
s=F/'NativeJointRelationUniquenessCertificate.lean';o=s.with_suffix('.olean');b=F/'relation-uniqueness-build-1'
assert sha(s)=='d60b3bda8c5bd9f6f4990804dfa58f3a916f71840b65fdaef312f066b031afe0'
assert sha(o)=='028bfd5ddc63c6a80c22d4f7b6aaa63cebbe184bec0bedcdaa3f1512c0e35eeb'
r=read(b/'result.json');assert r['exit_code']==0 and r['bound_inputs_unchanged']
assert '-DwarningAsError=true' in r['command'] and sha(b/'inputs.json')==r['inputs_sha256']
assert r['source_sha256']==sha(s) and r['artifact_sha256']==sha(o)
files=[s,o,b/'result.json',b/'inputs.json',J/'NativeJointSentence.lean',J/'certificates/NativeJointCertificateBuilders.lean',F/'NativeJointOutputUniquenessCertificate.lean',F/'NativeJointOutputUniquenessCertificate.olean',D/'output-uniqueness-source-review.json']
assert sha(files[-1])=='89d464788d855c2b895171aa2e3aa9d48b529d228cab743d997d7fd4258c8e6f'
for p in files[4:8]:assert read(b/'inputs.json')[str(p)]==sha(p)
report={'status':'passed-independent-relation-uniqueness-source-review','unresolved':[],
 'review_helper_sha256':sha(Path(__file__)),'reviewed_files':{str(p):sha(p) for p in files},
 'checks':[
 'The closed conditional sentence assumes input Generated, a specified shared companion to which every valid companion equals, and the original whole Relation for both outputs. It concludes equality of those entire outputs; no clause of Relation is replaced or weakened.',
 'Proof Empty and its impossible inferRule are inherited from OutputUniqueness. No scalar, geometry, target truth or extra inference opcode is introduced.',
 'field2 extracts each Relation existential after its generated-output and admitted-input conjuncts. Each companion is eliminated locally, with the exact corresponding pair of companion equations and outputFields kept together.',
 'withCompanions has term context [right companion,left companion,right,left,shared,state,face] and hypothesis context [right pair,left pair,right relation,left relation,unique,generation]. All term/hypothesis indices match those contexts.',
 'toShared specializes the universal companion-uniqueness premise to the particular companion, obtains witness=shared from its defining equations, and uses ordinary typed equality substitution to transfer all outputFields to that same shared variable.',
 'The actual closed OutputUniqueness raw proof is specialized and rechecked in the expanded context. Generation plus both transferred whole outputFields discharge its exact premises. No opaque old output-uniqueness theorem is supplied to the checker.',
 'builder_succeeded and exact-sentence acceptance are proved by the authoritative ordinary kernel build. The getD truth fallback does not discharge a different target. Runtime diagnostic and alternative performance build are not used as evidence by this review.',
 'This is uniqueness given generated input and companion uniqueness. It does not itself establish relation existence, existence/uniqueness of the companion, or global uniqueness of a primitive datum.',
 ],
 'scope':'Independent source/scope review with exact authoritative strict build lineages. Whole-output equality and local existential elimination preserved. No repeated build/AX sweep or claim of a completed joint certificate/membership/foundational closure.'}
out=D/'relation-uniqueness-source-review.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'review':str(out),'sha256':sha(out)}))
