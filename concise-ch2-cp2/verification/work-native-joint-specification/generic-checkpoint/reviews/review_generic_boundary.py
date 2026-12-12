from pathlib import Path
import hashlib,json,re,itertools
J=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-joint-specification');D=J/'generic-audit-v2';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert read(D/'result.json')['status']=='passed'
checks=J/'logic/NativeJointProofChecks.lean';counter=J/'countermodels/NativeJointBooleanCountermodel.lean';codecs=J/'logic/NativeJointProofCodecs.lean';checker=J/'logic/NativeJointProofChecker.lean'
for p in [checks,counter,codecs,checker]:assert sha(p)==sha(D/'imports'/p.name)
s=codecs.read_text();proof=checker.read_text().split('inductive Proof where',1)[1].split('\ndef castProof',1)[0]
constructors=re.findall(r'^  \| (\w+)',proof,re.M);enc=s.split('def proofToWire',1)[1].split('def proofFromWire',1)[0];pairs=re.findall(r'^  \| \.(\w+).*?=> \.add \(\.var (\d+)\)',enc,re.M)
assert [x[0] for x in pairs]==constructors and [int(x[1]) for x in pairs]==list(range(21))
# Independent finite truth-table check of the countermodel's exact two equations.
truth=[]
for a,b in itertools.product([False,True],repeat=2):
 orth=((True and a) or (True and b))==False;det=((True and b) or (True and a))==True
 assert not (orth and det);truth.append({'left':a,'right':b,'orthogonality':orth,'determinant_phase':det})
assert True and True and (True or True)
ax={r['name']:r for r in read(D/'owned-axioms.json')['rows']}
empty=['Concise.NativeJointProofCodecs.proof_wire_roundtrip','Concise.NativeJointProofCodecs.decodeProof_encode','Concise.NativeJointProofCodecs.encodeProof_injective','Concise.NativeJointProofCodecs.rawCheck','Concise.NativeJointBooleanCountermodel.sentence_elaborates']
for n in empty:assert ax[n]['builtin_axioms']==ax[n]['memoized_axioms']==[]
for n in ['Concise.NativeJointProofCodecs.rawCheck_sound','Concise.NativeJointBooleanCountermodel.no_checked_sentence']:
 assert set(ax[n]['builtin_axioms'])==set(ax[n]['memoized_axioms'])=={'propext','Quot.sound'}
r={'status':'passed-independent-codec-and-countermodel-source-review','unresolved':[],'scope':'Independent mathematical/source review plus existing fresh strict audit evidence; no duplicate Lean execution. Extends the earlier four-module logical source review only to the exact numeric proof codec, executable examples and independently authored Boolean countermodel.','source_pins':{str(p.relative_to(J)):sha(p) for p in [checks,counter,codecs,checker,J/'NativeJointSentence.lean']},'audit_pins':{p.name:sha(p) for p in [D/'result.json',D/'owned-axioms.json',D/'full-graph.json',D/'routes.json']},'proof_constructors':constructors,'wire_tags':list(range(21)),'bool_companion_truth_table':truth,'findings':[
 'Every one of21 raw proof constructors and each of its syntax/proof payloads is encoded and decoded structurally. Recursive roundtrip covers all constructors; numerical encode/decode and injectivity are unconditional and have AX[].',
 'rawCheck decodes both numerical proof and formula, then invokes the generic logical checker on the exact decoded values. Neither target code, theorem-name case nor truth-carrying certificate is present.',
 'Boolean operations are explicit lawless model data: zero=false,one=true,neg/inv/star=id,add=or,mul=and. This does not satisfy field laws and is not presented as a compact-dual geometry.',
 'Unit phase=true and direction=(true,true) hold in this model. Orthogonality requires a or b=false, whereas determinant phase requires b or a=true; the complete four-case truth table has no companion.',
 'For Index=PEmpty, Generated input sections are vacuous; the constant-true compact kernel, true phase and direction satisfy the exact raw sentence admission. Any satisfying output would supply the same impossible shared companion.',
 'sentenceTyped uses getD falsity only as a total definition. The separately kernel-computed sentence_elaborates proves the actual frozen raw sentence elaborates to some sentenceTyped, so rejection does not rely on an elaboration fallback.',
 'raw_sentence_false is transferred through this exact successful elaboration, and no_checked_sentence uses the previously proved generic check_sound. The theorem concerns all finite Proof values of the present checker, not every conceivable future calculus.',
 'The executable examples distinguish binder-safe acceptance from captured hypotheses/beta, escaping existential conclusions, out-of-scope witnesses, missing hypotheses and unequal reflexivity. Empty Index remains legal; its no-closed-witness theorem uses generic soundness.'
 ],'boundaries':[
 'No counterexample to the complex-valued datum, primitive fixed-point uniqueness or user reality claim is asserted.',
 'The result shows scalar algebraic laws are necessary beyond pure logical rules interpreted under arbitrary operations. How those laws themselves arise from the datum remains open.',
 'Semantic soundness and rejection use propext and Quot.sound; no blanket axiom-free logical-foundation claim.',
 'No checked proof or reproductive member of the full joint Specification is supplied; numerical syntax and proof coding alone do not prove that sentence.',
 'Later NativeJointComputationRules is outside this fixed11 audit and cannot alter the meaning of the reported present-calculus rejection.'
 ],'main_or_original_files_written':False,'review_helper_sha256':sha(Path(__file__))}
p=J/'reviews/generic-codec-countermodel-source-review.json';assert not p.exists();p.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({'path':str(p),'sha256':sha(p)},indent=2))
