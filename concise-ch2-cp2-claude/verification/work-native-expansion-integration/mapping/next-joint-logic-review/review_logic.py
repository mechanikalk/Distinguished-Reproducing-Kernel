from pathlib import Path
import hashlib,json,re
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');J=R/'verification/work-native-joint-specification';L=J/'logic';D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());rel=lambda p:str(p.relative_to(R))
modules={'NativeJointSubstitution':'substitution-build-4','NativeJointDerivation':'derivation-build-1','NativeJointDecidable':'decidable-build-1','NativeJointProofChecker':'checker-build-5'}
builds={};evidence={}
for n,a in modules.items():
 src=L/(n+'.lean');out=src.with_suffix('.olean');p=L/a;run=read(p/'result.json')
 assert run['exit_code']==0 and run['bound_inputs_unchanged'] and '-DwarningAsError=true' in run['command']
 assert run['source_sha256']==sha(src) and run['artifact_sha256']==sha(out) and run['inputs_sha256']==sha(p/'inputs.json')
 for path,h in read(p/'inputs.json').items():assert sha(Path(path))==h,path
 builds[n]={'source_sha256':sha(src),'artifact_sha256':sha(out),'result_sha256':sha(p/'result.json'),'inputs_sha256':sha(p/'inputs.json')}
 for f in [src,out,p/'result.json',p/'inputs.json',p/'compile.log']:evidence[rel(f)]=sha(f)
 assert not re.search(r'(?m)^\s*(axiom|sorry|admit)\b',src.read_text())
deriv=(L/'NativeJointDerivation.lean').read_text();rules=re.findall(r'^  \| (\w+)',deriv[deriv.index('inductive Derivation'):deriv.index('\ndef ContextHolds')],re.M);assert len(rules)==22
checker=(L/'NativeJointProofChecker.lean').read_text();tags=re.findall(r'^  \| (\w+)',checker[checker.index('inductive Proof'):checker.index('\ndef castProof')],re.M);assert len(tags)==21
for f in [J/'NativeJointSentence.lean',J/'elaboration/NativeJointElaboration.lean',J/'elaboration/NativeJointTypedMeaning.lean',J/'countermodels/NativeJointBooleanCountermodel.lean',J/'countermodels/build-1/result.json']:evidence[rel(f)]=sha(f)
r={'status':'passed-independent-generic-logic-source-scope-review','unresolved':[],'modules':builds,'intrinsic_derivation_rules':rules,'raw_proof_tags':tags,
 'capture_and_freshness_review':[
 {'source':'logic/NativeJointSubstitution.lean','lines':[13,15],'finding':'liftRenaming keeps the new zero variable fixed and shifts every outer renamed variable.'},
 {'source':'logic/NativeJointSubstitution.lean','lines':[49,51],'finding':'liftSubstitution keeps zero bound and weakens each outer replacement term before descending under a binder; nested free occurrences cannot be captured.'},
 {'source':'logic/NativeJointSubstitution.lean','lines':[17,81],'finding':'Lambda, forall, exists, map-body and sum-body all lift; map/sum input lists stay in the outer context. Every intrinsic term/formula constructor is covered.'},
 {'source':'logic/NativeJointSubstitution.lean','lines':[83,85],'finding':'single replaces the innermost variable and removes one outer context level exactly; its semantic lemmas compare the corresponding extended environment.'},
 {'source':'logic/NativeJointDerivation.lean','lines':[26,33],'finding':'allIntro shifts every undischarged hypothesis; exElim checks the branch under p plus shifted old hypotheses and requires shifted old-context conclusion. The witness cannot escape into conclusion or old assumptions.'},
 {'source':'logic/NativeJointDerivation.lean','lines':[46,50],'finding':'funExt evaluates both weakened functions at the same fresh bound variable under only shifted old hypotheses. Empty argument carriers remain legal.'}],
 'checker_review':[
 'lookupHyp bounds-checks the Nat index, constructs weaken/hyp derivations, and exact castProof prevents a differently shaped conclusion.',
 'All auxiliary raw formulas/terms are elaborated in the precise outer or extended binder context before checking. Ill-typed terms and escaped raw free variables fail.',
 'Every recursive success returns an intrinsic Derivation of the exact requested typed conclusion. Arbitrary proof tags carry syntax only, never a Lean truth field or a target theorem-name opcode.',
 'allElim/exIntro and equality substitution compute the same capture-avoiding single substitution whose semantic law was proved. exElim enforces the eigenvariable condition intrinsically.',
 'Closed check first elaborates the exact raw formula in empty context, then checks with no hypotheses. check_sound extracts only the returned derivation and generic closed_sound.',
 'DecidableEq compares finite intrinsic syntax, not semantic functions or truth. Numeric Proof encoding/decoding is not present in these four modules.'],
 'semantics_boundary':{'scalar_ops':'Arbitrary seven-operation ScalarOps data, with no field, involution, inverse, associativity or distributivity laws assumed.','index':'Arbitrary Index at the common carrier universe, including empty Index.','logic':'Intuitionistic conjunction/implication/forall/exists plus equality, product/function extensionality, beta and pair projections. No excluded-middle rule is introduced.','axiom_scope':'No Mathlib/Drk source import appears in the local syntax/elaboration/logic forest. Strict build success is verified; a complete all-owned axiom/dependency audit of the new four modules is not claimed by this review.'},
 'missing_for_full_sentence':[
 {'rule_family':'Generic list elimination/induction and computation','reason':'The current Derivation has no list induction, map nil/cons or sum nil/cons equations. Full all-finite-presentations reasoning needs these or an equivalent independently sound generic finite-sum proof rule.'},
 {'rule_family':'Boolean elimination and ite computation','reason':'The sentence quantifies its Bool face, but the current proof calculus lacks two-case Bool elimination and true/false ite reductions. These can be proved for arbitrary ScalarOps.'},
 {'rule_family':'Model-scoped scalar reflection','reason':'Ring/star/inverse identities cannot follow from arbitrary uninterpreted operations. Use generically checked algebraic certificates with explicit model laws and prove their semantic interpretation; do not insert a target-specific datum axiom.'},
 {'rule_family':'Numeral proof codec and actual reproductive member','reason':'The new raw Proof still needs complete total numerical codecs and exact roundtrip/checkCode semantics, followed by the full joint proof and actual packet membership.'}],
 'countermodel_scope':{'path':rel(J/'countermodels/NativeJointBooleanCountermodel.lean'),'sha256':sha(J/'countermodels/NativeJointBooleanCountermodel.lean'),'strict_build_result_sha256':sha(J/'countermodels/build-1/result.json'),'finding':'A separately authored and strictly compiled Bool model refutes both companion fragment and the actual elaborated NativeJointSentence.sentence, hence no current generic Proof checks the full sentence. This confirms need for model laws; it is not a counterexample to the complex datum or primitive fixed-point target.','independent_countermodel_review':'Pending; this reviewer authored that separate source and does not label its own countermodel independently reviewed.'},
 'evidence_sha256':evidence,'review_helper_sha256':sha(Path(__file__)),'no_duplicate_Lean_run':True,'main_or_original_files_written':False,'fixed_logic_sources_edited':False}
p=D/'source-scope-review.json';p.write_text(json.dumps(r,indent=2)+'\n');print(sha(p))
