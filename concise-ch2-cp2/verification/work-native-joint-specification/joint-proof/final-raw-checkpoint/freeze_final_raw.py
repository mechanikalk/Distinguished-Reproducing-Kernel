"""Freeze only the reviewed four-module final raw Code3 cohort and its evidence.

No proof build, module edit, or recursive copy of the joint-proof workspace.
"""
from pathlib import Path
import hashlib,json,shutil,time

D=Path(__file__).resolve().parent;J=D.parent
Q=D/'final-raw-checkpoint';A1=D/'final-raw-audit';A2=D/'final-raw-audit-2';A3=D/'final-raw-audit-3'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())

def check_map(files):
    for name,h in files.items():assert Path(name).is_file() and sha(name)==h,name

def verify_build(name, expected_exit, module=None, artifact=None, current_pins=False):
    B=D/name;r=read(B/'result.json')
    assert r['exit_code']==expected_exit and r['bound_inputs_unchanged']
    assert r['inputs_sha256']==sha(B/'inputs.json')
    assert r['source_sha256']==sha(B/'source.lean')
    pins=read(B/'inputs.json');pins=pins.get('files',pins)
    if current_pins:check_map(pins)
    if module:assert sha(D/(module+'.lean'))==r['source_sha256']
    if artifact:assert sha(artifact)==r['artifact_sha256']
    return {'result_sha256':sha(B/'result.json'),'source_sha256':r['source_sha256'],
            'artifact_sha256':r.get('artifact_sha256'),'exit_code':r['exit_code'],
            'bound_input_count':len(pins),'original_input_manifest_intact':True,
            'all_inputs_currently_rehashed':current_pins}

started=time.monotonic();assert not Q.exists()
reviews=[(A2/'reviews/structural-review.json','4d9fc6c87617900047978a2c03964db19b880cc1d35288643d51bba028f2d1b8'),
         (A3/'reviews/structural-review-sidecar-supplement.json','531271df35d6477fb73bbacf11220361fd895ee2897ad2a19ed4b546298b43b0')]
for p,h in reviews:
    assert sha(p)==h
    review=read(p);assert review['status']=='passed' and not review['unresolved']
    check_map(review['reviewed_sha256'])
summary=read(A3/'summary.json');result=read(A3/'result.json');inputs=read(A3/'inputs.json')
assert summary['status']==result['status']=='passed' and result['exit_code']==0
assert summary['owned_count']==26 and summary['owned_theorems']==11
assert summary['direct_raw_and_numeric_acceptance_axioms']==[]
assert summary['audit_result_sha256']==sha(A3/'result.json')
assert result['inputs_sha256']==sha(A3/'inputs.json')
for flag in ['bound_files_unchanged','original_sources_artifacts_unchanged','all_imported_primary_artifacts_bound',
             'all_import_sidecars_presence_and_hashes_unchanged','audit2_exports_byte_identical']:assert result[flag]
assert not result['mathlib_or_drk_modules']
check_map(inputs['files'])
for r in read(A3/'import-sidecars.json'):
    p=Path(r['path']);assert p.is_file()==r['exists']
    if r['exists']:assert sha(p)==r['sha256']
for n,r in read(A3/'audit2-comparison.json').items():
    assert sha(A2/n)==sha(A3/n)==r['previous_sha256']==r['current_sha256']
assert sha(A2/'routes.json')==sha(A3/'routes.json')
assert sha(A3/'check_routes.py')==inputs['files'][str(A3/'check_routes.py')]==sha(A2/'check_routes.py')
assert read(A3/'policy-recovery.json')['status']=='policy-helper-restored-to-audit-input'

# Audit1 really compiled successfully; its desired empty-axiom policy failed.
# Preserve that distinction and its exact historical Code2 source/artifact.
ar=read(A1/'result.json');assert ar['status']=='passed' and ar['exit_code']==0
assert ar['inputs_sha256']==sha(A1/'inputs.json');check_map(read(A1/'inputs.json')['files'])
failure=read(A1/'policy-failure.json');assert failure['status']=='axiom-policy-failed'
old_code=D/'specification-code-2/compiled.olean'
assert sha(old_code)==failure['preserved_code2_artifact_sha256']==sha(A1/'imports/NativeJointSpecificationCode.olean')
assert sha(D/'specification-code-2/source.lean')==sha(A1/'imports/NativeJointSpecificationCode.lean')

builds={}
builds['specification-composed-acceptance-1']=verify_build('specification-composed-acceptance-1',1)
builds['specification-composed-acceptance-2']=verify_build('specification-composed-acceptance-2',0,
    'NativeJointSpecificationStructuralAccepted',D/'NativeJointSpecificationStructuralAccepted.olean',True)
builds['specification-final-wrapper-1']=verify_build('specification-final-wrapper-1',0,
    'NativeJointSpecificationCertificate',D/'NativeJointSpecificationCertificate.olean',True)
builds['specification-code-1']=verify_build('specification-code-1',1)
builds['specification-code-2']=verify_build('specification-code-2',0,artifact=old_code)
builds['specification-code-3']=verify_build('specification-code-3',0,
    'NativeJointSpecificationCode',D/'NativeJointSpecificationCode.olean',True)
assert 'unknown module prefix' in (D/'specification-composed-acceptance-1/compile.log').read_text()
assert 'deep recursion detected' in (D/'specification-code-1/compile.log').read_text()

U=J/'compositional-accepted/checkpoint';upstream_manifest=read(U/'manifest.json')
assert sha(U/'manifest.json')=='4705591f0ebc89cdac2866b97bc96160449442b020dbc3ffce5d89ad6510167a'
for name,h in upstream_manifest['files'].items():assert sha(U/name)==h,name
cohort_path=J/'compositional-accepted/cohort.json'
assert sha(cohort_path)=='68d42a61aa97e479fcb9efc806a119c368ac71f8da01891e96d64e00229b42e9'
cohort=read(cohort_path);assert cohort['generated_module_count']==38 and len(cohort['audit_modules'])==39
assert upstream_manifest['node_acceptance_verification_theorems']==569
assert upstream_manifest['all_owned_axiom_sets_empty']
literal=Path(cohort['original_literal']['source'])
assert sha(literal)==cohort['original_literal']['source_sha256']
assert sha(literal.with_suffix('.olean'))==cohort['original_literal']['artifact_sha256']
raw_cohort=read(A3/'source-cohort.json')
owned_sources={'NativeJointSpecificationLiteral':literal,
               'NativeJointSpecificationStructuralAccepted':D/'NativeJointSpecificationStructuralAccepted.lean',
               'NativeJointSpecificationCertificate':D/'NativeJointSpecificationCertificate.lean',
               'NativeJointSpecificationCode':D/'NativeJointSpecificationCode.lean'}
assert set(raw_cohort)==set(owned_sources)
for name,src in owned_sources.items():
    assert sha(src)==raw_cohort[name]['.lean']
    assert sha(src.with_suffix('.olean'))==raw_cohort[name]['.olean']
literal_build=J/'proof-expansion/literal-data-build-1'
lr=read(literal_build/'result.json');assert lr['exit_code']==0 and lr['bound_inputs_unchanged']
assert lr['inputs_sha256']==sha(literal_build/'inputs.json')
assert lr['source_sha256']==sha(literal) and lr['artifact_sha256']==sha(literal.with_suffix('.olean'))

# All destinations are explicitly selected. Historical private forests are kept
# intact with their audit; toolchain/package library trees remain hash references.
selected={}
def select_tree(src,dest):
    for p in sorted(src.rglob('*')):
        if p.is_file():
            key=str(Path(dest)/p.relative_to(src));assert key not in selected
            selected[key]=p
for A in [A1,A2,A3]:select_tree(A,Path('audits')/A.name)
for name in builds:select_tree(D/name,Path('strict-builds')/name)
select_tree(literal_build,Path('strict-builds')/'literal-data-build-1')
for name in ['specification-structural-build-1','specification-structural-build-2','specification-literal-build-1']:
    select_tree(D/name,Path('superseded-monolithic-attempts')/name)
for name,src in owned_sources.items():
    for ext in ['.lean','.olean']:selected[str(Path('candidate')/(name+ext))]=src.with_suffix(ext)
for name in ['manifest.json','summary.json']:
    selected[str(Path('upstream-compositional')/name)]=U/name
selected['upstream-compositional/cohort.json']=cohort_path
selected['freeze_final_raw.py']=Path(__file__)
selected['interruption-recovery-1.json']=D/'interruption-recovery-1.json'
selected['source-cohort.json']=A3/'source-cohort.json'
expected={name:sha(src) for name,src in selected.items()}
Q.mkdir();origins={}
for name,src in selected.items():
    dest=Q/name;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,dest)
    assert sha(dest)==expected[name]==sha(src),name
    origins[name]={'path':str(src),'sha256':expected[name]}
frozen={**summary,
    'status':'passed','package_status':'frozen-private-final-raw-code3',
    'owned_modules':list(owned_sources),'strict_builds':builds,
    'independent_reviews':{str(p):h for p,h in reviews},
    'authoritative_audit':'audits/final-raw-audit-3',
    'artifact_binding_scope':'All actual primary imports plus present/absent .olean.private/.olean.server/.ilean/.ir sidecars bound before and after the authoritative collector. Private audit import forests retained; external toolchain artifacts referenced by hashes, not copied.',
    'upstream_compositional':{'manifest_path':str(U/'manifest.json'),'manifest_sha256':sha(U/'manifest.json'),
        'manifest_files_rehashed':len(upstream_manifest['files']),'generated_modules':38,
        'original_literal_modules':1,'node_checks':569,'root':cohort['root'],
        'identity_and_root_stages':'Independently checked literal-proof identity and exact closed-sentence acceptance are retained in and referenced through this verified frozen upstream manifest.'},
    'preserved_attempts':{
        'specification-composed-acceptance-1':'Failed missing import search path; exact failed source/log/result retained; successful retry 2 unchanged source.',
        'specification-code-1':'Kernel deep recursion failure. Successful retry first established a generic codec roundtrip before instantiating codes.',
        'specification-code-2':'Strict compile passed, historical source and compiled.olean retained. Desired AX[] numeric policy failed due to generated sparse matcher reaching propext.',
        'final-raw-audit':'Collector passed on Code2; axiom policy failed, with exact policy-failure.json. It is not treated as an AX[] acceptance checkpoint.',
        'specification-code-3':'Compiler matcher/injectivity options changed; exact statements/codecs retained. Strict build and empty-axiom direct structural acceptance passed.',
        'final-raw-audit-2':'Successful Code3 graph/axiom/route audit, initially primary-artifact scoped.',
        'final-raw-audit-3':'Fresh sidecar-complete collector, six exact prior exports. A pinned policy-helper edit was rejected; exact helper restored and separate enhanced policy passed. Recovery recorded.',
        'superseded-monolithic-attempts':'Earlier missing-result attempts remain missing-result evidence. Structural attempt 2 was intentionally terminated only after the exact compositional replacement passed; exit -15 is not treated as a proof success.'},
    'foundation_limit':'Raw computational acceptance and exact numeral-code membership in the checker are proved. Arithmetic/logical primitives and semantic source/complex foundations are not derived or discharged by this package.',
    'semantic_model_or_primitive_foundation_discharge_claimed':False,
    'current_compiled_inputs_modified':False,'main_written':False,'original_written':False}
(Q/'summary.json').write_text(json.dumps(frozen,indent=2)+'\n')
files={str(p.relative_to(Q)):sha(p) for p in sorted(Q.rglob('*')) if p.is_file()}
manifest={'status':'frozen-private-complete-joint-raw-code3','files':files,'source_origins':origins,
    'owned_modules':list(owned_sources),'owned_declarations':26,'owned_theorems':11,
    'raw_and_structural_numeric_acceptance_axioms':[],
    'equivalence_transfer_axioms':['propext','Quot.sound'],'authoritative_audit':'audits/final-raw-audit-3',
    'scope':frozen['scope'],'upstream_compositional_manifest_sha256':sha(U/'manifest.json'),
    'main_written':False,'original_written':False}
(Q/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
for name,h in files.items():assert sha(Q/name)==h,name
assert set(files)=={str(p.relative_to(Q)) for p in Q.rglob('*') if p.is_file() and p.name!='manifest.json'}|{n for n in files if Path(n).name=='manifest.json'}
print(json.dumps({'status':'passed','manifest':str(Q/'manifest.json'),'manifest_sha256':sha(Q/'manifest.json'),
    'summary_sha256':sha(Q/'summary.json'),'files':len(files),'bytes':sum((Q/n).stat().st_size for n in files),
    'terminal_all_manifest_files_verified':True,'seconds':time.monotonic()-started},indent=2),flush=True)
