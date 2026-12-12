from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent;J=D.parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
files=[J/'joint-proof/NativeJointSpecificationCertificate.lean',J/'joint-proof/NativeJointRelationUniquenessCertificate.lean',J/'joint-proof/NativeJointOutputUniquenessCertificate.lean',J/'certificates/NativeJointOutputExistenceCertificate.lean',J/'certificates/NativeJointCompanionCertificate.lean',J/'certificates/NativeJointCertificateBuilders.lean',J/'NativeJointSentence.lean']
report={
 'status':'passed-draft-source-scope-review','unresolved_source_findings':[],
 'strict_wrapper_acceptance_verified':False,'ready_for_checkpoint':False,
 'review_helper_sha256':sha(Path(__file__)),'reviewed_sources':{str(p):sha(p) for p in files},
 'checks':[
 'The accepted theorem targets the unchanged NativeJointSentence.sentence directly; the wrapper defines no weakened replacement sentence. Its outer allIntro/allIntro/impIntro matches face, state and precisely Generated(face,state) conjunction Admitted(face,state).',
 'Norm extraction first selects admitted from the exact input conjunction, then drops kernel equality and phase-unit equality to obtain the direction-unit scalar equation. No separate axiom, stronger norm condition, nonempty Index or chosen presentation is inserted.',
 'The closed companion certificate is specialized to direction(state) and phase(state). Its existential body is precisely companionRelation(state,mu) conjunction universal uniqueness against that same mu. The scalar rule payload is embedded into combined then finite unions as inl(inl(code)).',
 'The existential companion is eliminated once. Under that binder the context is [mu,state,face] and hypotheses are [shared companion data,input]. OutputWitness uses that same mu, and constructedRelation consumes generation/admission from input plus the equations from shared data.',
 'Under the candidate output binder and implication, the context is [candidate,mu,state,face] and hypotheses are [candidate relation,shared companion data,input]. Thus hypothesis indices0/1/2 and term indices0/1/2/3 are consistent.',
 'RelationUniqueness is specialized to [face,state,mu,candidate,outputWitness state mu]. This establishes candidate=witness, exactly the direction in the original uniqueOutput formula. Its generation, companion uniqueness and two relation premises are all explicitly supplied.',
 'The rule-free RelationUniqueness proof is embedded by mapRule of Empty.elim, introducing no rule opcode. Both uses of the output-existence certificate retain its original generated/admitted/companion premises and use the same actual outputWitness syntax.',
 'Local existentials are eliminated within the actual logical proof; no selection of one presentation for every index or global choice is used by the wrapper. Whole-output equality and every-presentation semantics remain those of the unchanged relation and previously reviewed uniqueness certificate.',
 'body.getD truth is a construction fallback. builder_succeeded and the complete target check are still required; this review does not infer their success from source appearance or a native diagnostic.',
 ],
 'scope':'Independent source-only review of a draft complete joint wrapper and its source API alignment. Dependent strict builds and final kernel acceptance are pending; no accepted whole-joint certificate, numeric solution membership, foundational closure or globally unique primitive datum is claimed. Intended uniqueness is one entire output for each generated admitted input.'}
out=D/'joint-wrapper-draft-source-review.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'review':str(out),'sha256':sha(out),'wrapper_source_sha256':sha(files[0])}))
