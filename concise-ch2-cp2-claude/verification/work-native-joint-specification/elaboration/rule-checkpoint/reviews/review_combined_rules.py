from pathlib import Path
import json,hashlib
D=Path(__file__).resolve().parent;J=D.parent.parent;A=J/'rules';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());reviewed={}
for name,build in [('NativeJointCombinedCore','combined-build-1'),('NativeJointComplexRules','model-build-1')]:
 s=A/(name+'.lean');o=A/(name+'.olean');r=A/build/'result.json';i=A/build/'inputs.json';v=read(r)
 assert sha(s)==v['source_sha256'] and sha(o)==v['artifact_sha256'];assert v['exit_code']==0 and v['bound_inputs_unchanged'] and '-DwarningAsError=true' in v['command'];assert sha(i)==v['inputs_sha256']
 for p in [s,o,r,i]:reviewed[str(p)]=sha(p)
report={'status':'passed','unresolved':[],'reviewed_files':reviewed,'reviewer_helper_sha256':sha(Path(__file__)),'checks':[
'CombinedCore is exactly a tagged union of scalar reflection, normalization and computation rule payloads, routed through the generic checker. It imports no concrete complex/source model.',
'The concrete interpretation has readout ULift.down, proves injectivity structurally, and proves all seven operation-preservation obligations by reflexivity from defined complexOps. No extra field law is assumed in this concrete instance.',
'rules_sound combines the three existing soundness proofs for the same operations and Index. Normalization/computation stay generic; only scalar reflection specializes the explicit complex interpretation.',
'checked_sound is conditional on actual acceptance of an arbitrary proof and arbitrary formula; no fixed certificate is used.',
'checked_sentence_implies_source uses the exact rawHolds_sentence_iff_source equivalence and retains actual check=true as a premise. It neither supplies such a certificate nor claims the scalar foundations are derived from the datum.'
],'scope':'Independent two-module source/soundness review and exact strict build/source/artifact bindings only. Fresh seven-module AX/dependency audit is prepared separately; no joint target acceptance/membership claim.'}
p=D/'combined-rule-source-review.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(sha(p))
