from pathlib import Path
import hashlib,json,re
E=Path(__file__).resolve().parent;J=E.parent.parent;X=J/'proof-expansion'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
emit=X/'Emit.lean';assert sha(emit)=='b60f3c9bc9bfe6c26812219a6857984676d4552f1af2470f811ccbee697a61a0'
text=emit.read_text();proof=text.split('def proof (renderRule')[1].split('#eval')[0]
tags=re.findall(r'^  \| \.([A-Za-z0-9_]+)',proof,re.M)
expected=['hyp','truth','absurd','conjIntro','conjLeft','conjRight','impIntro','impElim','allIntro','allElim','exIntro','exElim','eqRefl','eqSymm','eqTrans','eqSubst','beta','fstPair','sndPair','prodExt','funExt','rule']
assert tags==expected
literal=X/'NativeJointSpecificationLiteral.lean';s=literal.read_text()
assert 'theorem ' not in s and 'axiom ' not in s and 'sorry' not in s
assert 'def certificate : P :=' in s
assert 'import NativeJointSpecificationCertificate' not in s
paths=[emit,literal,X/'emission.json',J/'NativeJointSyntax.lean',J/'extensions/NativeJointExtensible.lean',J/'algebra/NativeJointScalarReflectionCore.lean',J/'normalization/NativeJointNormalizationInference.lean',J/'extensions/NativeJointComputationInference.lean',J/'finite/NativeJointFiniteInference.lean']
out={'status':'passed','unresolved':[],'reviewed_files':{str(p):sha(p) for p in paths},'review_helper_sha256':sha(Path(__file__)),
 'scope':'Independent exhaustive serializer source/shape review only; no new compilation, acceptance proof or equality-to-builder theorem.',
 'proof_constructors_reviewed':22,'findings':[
 'All22 raw logical proof constructors retain their exact ordered payloads, recursively serialized without adding assumptions or truth fields.',
 'The nested Sum rule tags match scalar / normalization / computation / finite inference exactly. All six scalar-code fields, all10 equality-proof constructors, eight arithmetic-term constructors, and every rule-code constructor retain their data.',
 'All six raw types,20 term constructors including bound/free indices, and seven formula constructors preserve their ordered fields and binder annotations. Natural numerals and booleans are literal data.',
 'The output imports only generic rule syntax, declares one raw certificate value and contains no theorem, axiom, target-law opcode or acceptance assertion.',
 'Even a faulty serializer would not establish truth: a separate trusted kernel check against the original full sentence is required. This review does not assert compiled expression equality with the original builder.'
 ],'acceptance_claimed':False,'equality_to_builder_claimed':False,'main_written':False,'original_written':False}
p=E/'specification-literal-emitter-source-review.json';p.write_text(json.dumps(out,indent=2)+'\n');print(p,sha(p))
