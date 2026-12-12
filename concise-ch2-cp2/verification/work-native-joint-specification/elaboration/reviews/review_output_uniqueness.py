from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent;J=D.parent.parent;F=J/'joint-proof'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
s=F/'NativeJointOutputUniquenessCertificate.lean';o=s.with_suffix('.olean');b=F/'uniqueness-build-2'
assert sha(s)=='86f6a873010d8a02fbc7628ed2ed72c12100b883fadc392f441151d1d870b036'
assert sha(o)=='545ad3ff4480e4d91a66654d32ef8364251141d1ea3b2b27cbf5d1a18abb5fa1'
r=read(b/'result.json');assert r['exit_code']==0 and r['bound_inputs_unchanged']
assert '-DwarningAsError=true' in r['command'] and sha(b/'inputs.json')==r['inputs_sha256']
assert r['source_sha256']==sha(s) and r['artifact_sha256']==sha(o)
files=[s,o,b/'result.json',b/'inputs.json',J/'NativeJointSentence.lean',J/'certificates/NativeJointCertificateBuilders.lean']
for p in files[4:]:assert read(b/'inputs.json')[str(p)]==sha(p)
old=F/'uniqueness-build-1/result.json';assert read(old)['exit_code']!=0
files.append(old)
report={'status':'passed-independent-output-uniqueness-source-review','unresolved':[],
 'review_helper_sha256':sha(Path(__file__)),'reviewed_files':{str(p):sha(p) for p in files},
 'checks':[
 'The exact closed sentence assumes Generated input and outputFields for both entire outputs with the same companion. It concludes equality of the whole kernel-plus-state output, universally over both face values, input, companion and outputs.',
 'The proof type is Proof Empty; inferRule eliminates an impossible payload. There is no scalar, geometric, target-specific or imported theorem inference rule.',
 'field only builds conjunction projections, commonField only transitivity/symmetry. Every synthesized formula is checked in the final actual binder/hypothesis context; a malformed projection cannot confer acceptance.',
 'The two returned kernels agree through their common full function expression. Their stored state kernels agree through the two exact kernel fields. Phase and direction use the same input/shared companion expressions.',
 'For each index, Generated is specialized and its finite presentation is eliminated locally. Both output content equalities use that same row witness and the original input-presentation hypothesis. No simultaneous choice of presentations, nonempty Index, or canonical expansion is used.',
 'Product extensionality reconstructs every component of the output; function extensionality handles the indexed content function. Content equality is of whole sections, already supplied by outputFields, and is not weakened to a selected point.',
 'The generic specialize builder elaborates each argument in Gamma, performs typed capture-avoiding substitution and emits allElim proof nodes. It introduces no new proof rule.',
 'builder_succeeded, sentence_well_formed and complete accepted are kernel-computed. The getD truth fallback is unreachable by the first check and cannot bypass final exact-sentence checking.',
 'The first failed compile is retained; the final strict successor passes with pinned source and artifact. No declaration/body-preservation or all-owned AX claim is made by this source review.',
 ],
 'scope':'A checked pure-logical conditional output-uniqueness certificate, not existence of an output, not an accepted proof of the entire joint Specification, and not elimination of the scalar/Lean model foundations. Fresh AX/dependency evidence remains a separate audit.'}
out=D/'output-uniqueness-source-review.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'review':str(out),'sha256':sha(out)}))
