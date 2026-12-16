from pathlib import Path
import json,hashlib,re
D=Path(__file__).resolve().parent;J=D.parent.parent;A=J/'normalization';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());reviewed={}
mods=[('NativeJointReduction','reduction-build-1'),('NativeJointNormalization','normalization-build-1'),('NativeJointNormalizationInference','inference-build-1'),('NativeJointRuleUnion','union-build-1'),('NativeJointNormalizationChecks','checks-build-2')]
for name,build in mods:
 s=A/(name+'.lean');o=A/(name+'.olean');r=A/build/'result.json';i=A/build/'inputs.json';v=read(r)
 assert sha(s)==v['source_sha256'] and sha(o)==v['artifact_sha256'];assert v['exit_code']==0 and v['bound_inputs_unchanged'] and '-DwarningAsError=true' in v['command'];assert sha(i)==v['inputs_sha256']
 assert not re.search(r'^import (Mathlib|Drk)',s.read_text(),re.M)
 for p in [s,o,r,i]:reviewed[str(p)]=sha(p)
checks=re.findall(r'^theorem (\w+)',(A/'NativeJointNormalizationChecks.lean').read_text(),re.M);assert len(checks)==12
report={'status':'passed','unresolved':[],'reviewed_files':reviewed,'reviewer_helper_sha256':sha(Path(__file__)),'kernel_computed_checks':checks,'findings':[
'Head reduction implements only product projections, beta substitution, literal Bool branching, and exact map/fold cons/nil equations. Finite sums preserve the original foldr order, without associativity or scalar simplification.',
'Polymorphic mapChildren retains the actual type and context of every child, including extended contexts under lam/map/sum. The preservation premise covers every such environment, including arbitrary/empty Index.',
'normalize performs a finite bottom-up pass then one head step; normalizeIter repeats finite passes. Each returned term preserves meaning at every fuel. No completeness or normal-form guarantee is asserted.',
'Formula normalization preserves equality, conjunction, implication and both quantifiers, using the exact extended environment. Restore/normalize inference rules are implications between equivalent formulas, not assertions that a formula is true.',
'Every raw payload is elaborated in the actual binder context before creating a CheckedRule. Term equality is original=normalized; no user-supplied semantic premise or untyped fallback enters the inference.',
'Rule union uses tagged Sum dispatch and requires both component RuleSound proofs for the same scalar model. It cannot silently mix model assumptions or bypass either checker.',
'The twelve strict kernel-computed checks cover binder capture, zero fuel, created beta redexes, literal folds, quantifier contexts, restoration, rejection of an algebraic identity without a rule and an unbound payload.'
],'scope':'Independent five-module source/soundness review and strict source/artifact/result checks. No duplicate compilation, all-owned AX audit, normalization completeness, scalar-law derivation, joint target acceptance or foundation-elimination claim. Direct imports contain no Mathlib/Drk modules; actual transitive closure remains for the separately owned audit.'}
p=D/'normalization-source-review.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(sha(p))
