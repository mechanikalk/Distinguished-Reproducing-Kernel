from pathlib import Path
import json,hashlib,re
D=Path(__file__).resolve().parent;J=D.parent.parent;A=J/'algebra';H=A/'pre-structural-reifier';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
oldc=(H/'NativeJointScalarReflectionCore.lean').read_text();newc=(A/'NativeJointScalarReflectionCore.lean').read_text();olds=(H/'NativeJointScalarReflectionSemantics.lean').read_text();news=(A/'NativeJointScalarReflectionSemantics.lean').read_text()
assert oldc[:oldc.index('def reify ')]==newc[:newc.index('def atomTerm ')]
assert oldc[oldc.index('def formulaAt '):]==newc[newc.index('def formulaAt '):]
assert olds[:olds.index('theorem reify_sound ')]==news[:news.index('theorem reifyAux_sound ')]
assert olds[olds.index('theorem formulaAt_sound '):]==news[news.index('theorem formulaAt_sound '):]
assert olds[olds.index('theorem reify_sound '):].split(':=',1)[0]==news[news.index('theorem reify_sound '):].split(':=',1)[0]
reviewed={}
for n,b in [('NativeJointScalarReflectionCore','core-build-3'),('NativeJointScalarReflectionSemantics','semantics-build-8'),('NativeJointScalarReflectionChecks','checks-build-3')]:
 s=A/(n+'.lean');o=A/(n+'.olean');r=A/b/'result.json';i=A/b/'inputs.json';v=read(r)
 assert sha(s)==v['source_sha256'] and sha(o)==v['artifact_sha256'];assert v['exit_code']==0 and v['bound_inputs_unchanged'] and '-DwarningAsError=true' in v['command'];assert sha(i)==v['inputs_sha256']
 for p in [s,o,r,i]:reviewed[str(p)]=sha(p)
checks=re.findall(r'^theorem (\w+)',(A/'NativeJointScalarReflectionChecks.lean').read_text(),re.M);assert len(checks)==19
report={'status':'passed','unresolved':[],'reviewed_files':reviewed,'reviewer_helper_sha256':sha(Path(__file__)),'prior_source_review_sha256':sha(D/'scalar-reflection-source-review.json'),'prior_snapshot_manifest_sha256':sha(H/'manifest.json'),'exact_unchanged_source_regions':['Core prefix through atomIndex','Core entire tail from formulaAt, including all extraction and inference','Semantics prefix through atomIndex_sound','Semantics entire tail from formulaAt_sound, including all extraction/inference/rule soundness','reify_sound public statement text'],'checks':[
'New reifyAux is structurally recursive on arbitrary indexed TypedTerm, and the public reify wrapper remains restricted to ScalarTerm.',
'atomTerm returns an atom only after checked type equality a=scalar; its dependent cast is justified by that equality, and every non-scalar fallback returns none.',
'The generalized semantic theorem carries explicit ty=scalar and interprets the correspondingly cast term. Each recursive arithmetic child has scalar type; fallback eliminates the equality before applying the existing exact atom-index theorem.',
'No extra model law, target-specific operation, hypothesis-index relaxation or default term interpretation was introduced. Existing guard/equation extraction and inference soundness are byte-identical.',
'All nineteen supplied runtime checks are kernel decide/rfl theorems and strictly compile against the new structural reifier. They cover arbitrary application/sum atoms, exact atom matching, binder escape, non-scalar rejection, guarded cancellation, checked equation indices, guard mismatches and altered conclusions.'
],'kernel_computed_checks':checks,'scope':'Bounded successor source/soundness review and exact strict build/source/artifact bindings. Earlier source review and failed kernel-computation attempts remain historical. No duplicate build, raw compiled-body preservation assertion or fresh AX/full-closure claim; those belong to the separately owned final audit.'}
p=D/'scalar-reflection-structural-source-review.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(sha(p))
