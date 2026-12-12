from pathlib import Path
import json,hashlib
D=Path(__file__).resolve().parent;E=D.parent;J=E.parent;A=J/'algebra'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
expected={'NativeJointScalarReflectionCore':'54841f0696373f46517f53d8c032d5b099bae804faa2ba8e9c1021ff5b1fab2b','NativeJointScalarReflectionSemantics':'e46618f911f21facc9bce2f32db128a95b70bfe6736f6f0248cbd0aa4d9e9d2c'};reviewed={}
for name,build in [('NativeJointScalarReflectionCore','core-build-1'),('NativeJointScalarReflectionSemantics','semantics-build-6')]:
 s=A/(name+'.lean');o=A/(name+'.olean');r=A/build/'result.json';i=A/build/'inputs.json';v=read(r)
 assert sha(s)==expected[name]==v['source_sha256'];assert sha(o)==v['artifact_sha256'];assert v['exit_code']==0 and v['bound_inputs_unchanged'];assert '-DwarningAsError=true' in v['command'];assert sha(i)==v['inputs_sha256']
 for p in [s,o,r,i]:reviewed[str(p)]=sha(p)
report={'status':'passed','unresolved':[],'reviewed_files':reviewed,'reviewer_helper_sha256':sha(Path(__file__)),'checks':[
'Every reified scalar atom is an exact intrinsically typed term from the supplied atom list; unsupported heads fail unless exactly selected as an atom.',
'Structural zero/one/neg/add/mul/inv/star reification commutes with the explicit complex readout. Total valuation outside the atom list is zero, while all atoms in reified conclusions and selected premises have checked in-range indices.',
'Only scalar equalities are extracted as equations. Guards require the exact typed implication (t = zero) -> falsity; injectivity and map_zero justify nonzero readout.',
'Equation and guard indices are checked against the actual local hypothesis list, then transported using ContextHolds; duplicate indices are harmless and malformed/out-of-range indices fail.',
'NativeEqualityCore.check receives exactly the extracted equations/guards and reified endpoints. Its generic semantic soundness and readout injectivity justify the returned typed equality.',
'All raw atom/end terms must elaborate in the actual context and pass scalar type expectation; no default interpretation is supplied for ill-typed terms.',
'ComplexInterpretation openly assumes injective readout and seven operation-preservation laws. These are model restrictions, not conclusions of the native checker or imported primitive realization laws.',
'No geometric theorem opcode, distinguished target, fixed certificate or nonempty Index assumption occurs in the two reviewed modules.'
],'scope':'Independent source/soundness review plus exact strict result/source/artifact binding checks only. No duplicate build or new AX/full-closure claim. Broad build-input files include unrelated mutable elaboration drafts; this review does not claim all historical build-input paths still match. The separately owned final full-import audit must bind actual resolved dependencies.'}
p=D/'scalar-reflection-source-review.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(sha(p))
