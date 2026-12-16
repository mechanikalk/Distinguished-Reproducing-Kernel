from pathlib import Path
import hashlib,json,shutil
D=Path(__file__).resolve().parent;J=D.parent;A=D/'audit';X=J/'extended-codecs/checkpoint/audit'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert not A.exists()
mods=['NativeJointBooleanProofCodecs','NativeJointBooleanProofCodecChecks'];builds=['build-1','checks-build-1']
co=[]
for m,b in zip(mods,builds):
    r=read(D/b/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['bound_inputs_unchanged']
    assert sha(D/(m+'.lean'))==r['source_sha256'] and sha(D/(m+'.olean'))==r['artifact_sha256']
    co.append({'module':m,'source_sha256':r['source_sha256'],'artifact_sha256':r['artifact_sha256'],'build':b,'build_result_sha256':sha(D/b/'result.json')})
(D/'source-cohort.json').write_text(json.dumps({'scope':'Two generic Boolean-checker numeric adapter/check modules using unchanged extended-proof serialization.','modules':co},indent=2)+'\n')
A.mkdir();shutil.copytree(D/'imports',A/'imports');origins={}
for p in sorted((D/'imports').rglob('*')):
    if p.is_file():origins[str(p.relative_to(D/'imports'))]={'path':str(p),'sha256':sha(p)}
for m in mods:
    for ext in ['.lean','.olean']:
        p=D/(m+ext);shutil.copy2(p,A/'imports'/p.name);origins[p.name]={'path':str(p),'sha256':sha(p)}
for b in builds:shutil.copytree(D/b,A/'source-builds'/b)
text=(X/'Audit.lean').read_text();text=''.join('import '+m+'\n' for m in mods)+text[text.index('import Lean'):]
text=text.replace('NativeJointExtendedCodecAudit','NativeJointBooleanProofCodecAudit').replace(str(J/'extended-codecs/audit'),str(A))
old='#[ `NativeJointExtendedCodecs, `NativeJointExtendedCodecChecks ]';assert old in text
text=text.replace(old,'#[ '+', '.join('`'+m for m in mods)+' ]').replace('generic extended-codec owners','generic Boolean numeric-adapter owners')
(A/'Audit.lean').write_text(text)
runner=(X/'run.py').read_text().replace('exactly two fixed extended-codec modules','exactly two fixed Boolean numeric-adapter modules')
(A/'run.py').write_text(runner)
prep={'scope':'Generic Boolean numeric proof checking with exact unchanged numeral codecs; no target truth fields','modules':mods,'source_origins':origins,'source_cohort_path':str(D/'source-cohort.json'),'source_cohort_sha256':sha(D/'source-cohort.json'),'template_audit_sha256':sha(X/'Audit.lean'),'template_runner_sha256':sha(X/'run.py'),'preparation_helper_sha256':sha(Path(__file__))}
(A/'preparation.json').write_text(json.dumps(prep,indent=2)+'\n')
print(json.dumps({'audit':str(A),'cohort_sha256':sha(D/'source-cohort.json')}))
