from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent;J=D.parent.parent;C=J/'certificates'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
s=C/'NativeJointOutputExistenceCertificate.lean';o=s.with_suffix('.olean');b=C/'output-existence-build-1'
assert sha(s)=='3ff6a50b05057da69bd4a4a29f1ea29e1358d446b2731033c6c952c7976358b9'
r=read(b/'result.json');assert r['exit_code']==0 and r['bound_inputs_unchanged']
assert '-DwarningAsError=true' in r['command'] and sha(b/'inputs.json')==r['inputs_sha256']
assert r['source_sha256']==sha(s) and r['artifact_sha256']==sha(o)
files=[s,o,b/'result.json',b/'inputs.json',J/'NativeJointSentence.lean',C/'NativeJointFiniteAdjointCertificate.lean',C/'NativeJointCertificateBuilders.lean',D/'adjoint-finite-certificate-source-review.json']
assert sha(files[-1])=='6e6635a57c8b7d23c9d8718feadce5ada6098fa0543fecc296eadccd858b8907'
for p in files[4:7]:assert read(b/'inputs.json')[str(p)]==sha(p)
report={'status':'passed-independent-output-existence-source-review','unresolved':[],
 'review_helper_sha256':sha(Path(__file__)),'reviewed_files':{str(p):sha(p) for p in files},
 'checks':[
 'The exact closed sentence assumes the original input generation, original admitted clause and defining companion equations for a supplied shared mu. It concludes the full unchanged relation for an explicit entire outputWitness; none of those premises is imported as a realization law.',
 'The witness contains the actual returned whole kernel twice in the required output/state fields, unchanged phase, direction transformed by the same trace-adjusted return, and the actual adjoint pullback of every input section. All components use the same mu.',
 'The four matrix entries q00/q01/q10/q11 match pairBlock plus trace on the two diagonal entries of the original applyReturn definition. The adjointReturn applies the conjugate transpose through the already checked arbitrary-matrix certificate.',
 'rowIdentity specializes the actual closed finite raw certificate to those four entries and the same rows/point/face. Its mapped-list side supplies output generation; a separately checked sumMap fusion supplies the original movedRowsSection expression used by every presentation clause.',
 'presentedPullback derives a whole function equality by funExt from that exact pointwise identity. shift uses generic abstraction only to shift existing bound variables under a fresh point binder. Generic normalization checks both original and desired literal syntax rather than assuming algebraic equality.',
 'presentationProof uses the actual input section=rowSection hypothesis by typed equality substitution. It does not manufacture a finite presentation. generatedAtIndex eliminates the given existential rows separately at each index and uses mapRows as the explicit output presentation witness.',
 'allPresentations introduces arbitrary index, arbitrary rows and their actual equality premise. Consequently the constructed content satisfies every finite presentation, not merely the row witness selected for output generation.',
 'The four non-content output fields follow by computational normalization of the explicit witness. The remaining relation conjunction retains the admitted premise and stores the supplied companion equations with the fields. No output-admission or old source Specification theorem is smuggled in.',
 'The exact context [rows,index,mu,state,face] and hypotheses [presentation,companion,admission,generation] are consistent in both generation and universal-presentation branches. Local elimination works for empty Index and introduces no simultaneous presentation choice.',
 'The authoritative original strict build proves builder_succeeded, wellFormed and complete accepted by ordinary kernel checking. Runtime probes are not used as the acceptance evidence in this review.',
 ],
 'scope':'Independent source/math review with exact authoritative strict build/source/artifact pins. This is full output existence conditional on the original input and a supplied shared companion. The full joint wrapper, numeric membership and foundational closure are separate; no all-owned audit or duplicate build is claimed here.'}
out=D/'output-existence-source-review.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'review':str(out),'sha256':sha(out)}))
