from pathlib import Path
import hashlib,json
E=Path(__file__).resolve().parent;J=E.parent.parent;D=J/'membership'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
co=D/'arbitrary-source-cohort.json'
assert sha(co)=='7eb5b6db79692306b25e1bcd349d0ab27d3f34a0256ac516514247722bd14d24'
pins={str(co):sha(co)};bound={}
for name,row in read(co)['modules'].items():
 for ext,key in [('lean','source_sha256'),('olean','artifact_sha256')]:
  p=D/(name+'.'+ext);assert sha(p)==row[key];pins[str(p)]=sha(p)
 b=D/row['build'];r=read(b/'result.json');i=read(b/'inputs.json')
 assert sha(b/'result.json')==row['result_sha256'] and sha(b/'inputs.json')==row['inputs_sha256']
 assert r['exit_code']==0 and r['bound_inputs_unchanged'] and r['inputs_sha256']==sha(b/'inputs.json')
 assert '-DwarningAsError=true' in i['command'] and i['command']==r['command']
 for p,h in i['files'].items():
  assert p not in bound or bound[p]==h,p
  bound[p]=h
 for p in [b/'result.json',b/'inputs.json']:pins[str(p)]=sha(p)
for p,h in bound.items():assert sha(Path(p))==h,p
sound=J/'joint-proof/NativeJointSpecificationSoundness.lean';pins[str(sound)]=sha(sound)
for f in D.glob('NativeJoint*.lean'):
 if f.name in [n+'.lean' for n in read(co)['modules']]:
  assert 'import NativeJointSpecificationCertificate' not in f.read_text()
out={'status':'passed','unresolved':[],'reviewed_files':pins,'review_helper_sha256':sha(Path(__file__)),
 'bound_input_files_rehashed':len(bound),'new_lean_run':False,'all_owned_audit_claimed':False,
 'review_scope':'Independent source and strict-build-lineage review of the exact three compiled arbitrary-code membership modules, not their separately running all-owned audit.',
 'findings':[
 'Scalar is the subtype of actual ScalarSection elements of sectionSpan. Readout has a proved inverse; scalar equality is full section equality and the scalar binder covers every such section with its witness.',
 'The seven scalar operations are explicitly transported from existing complex operations, and ComplexInterpretation is proved. This does not derive the scalar foundation from compact-dual data.',
 'Both actual packet numeral headers are decoded by the Boolean numeric checker. Stored packet equivalence uses naturalSection injectivity and exact formula roundtrip; malformed or mismatched headers cannot satisfy the check by asserting truth.',
 'accepted_sound, member_native and source consequences derive truth from the actual decoded proof and generic soundness, not from the StoredFormulaHolds truth conjunct. Member iff is precisely original source admission and the checked proof code.',
 'Original source content, scalar registers, headers and orbit membership are retained. History and four-return facts use explicitly inherited source-admission/return machinery; no global historical-supplier independence is asserted.',
 'The target specialization decodes the exact unchanged joint sentence and reuses certificate-free SpecificationSoundness for every source face and Index. Its source conclusion keeps GluedAdmitted and proves unique entire output, including all Specification clauses.',
 'No fixed joint proof, accepted target witness or unconditional source-admission witness is imported or supplied. Actual section membership uses Index Nat; arbitrary source consequence is separately quantified over Index:Type.'
 ],'scope_boundaries':['No full joint accepted certificate or unconditional fixed member is claimed.','No primitive-realization uniqueness or elimination of complex/source foundations is claimed.','Full dependency/axiom findings await the separate owner audit.'],'main_written':False,'original_written':False}
p=E/'generic-native-membership-source-review.json';p.write_text(json.dumps(out,indent=2)+'\n');print(p,sha(p))
