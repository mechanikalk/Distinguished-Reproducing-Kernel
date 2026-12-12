from pathlib import Path
import hashlib,json,shutil
D=Path(__file__).resolve().parent;J=D.parent;A=D/'audit';X=J/'finite/checkpoint/audit'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert not A.exists()
mods=['NativeJointExtendedCodecs','NativeJointExtendedCodecChecks'];builds=['build-1','checks-build-2']
co=[]
for m,b in zip(mods,builds):
    r=read(D/b/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['bound_inputs_unchanged']
    assert sha(D/(m+'.lean'))==r['source_sha256'] and sha(D/(m+'.olean'))==r['artifact_sha256']
    co.append({'module':m,'source_sha256':r['source_sha256'],'artifact_sha256':r['artifact_sha256'],'build':b,'build_result_sha256':sha(D/b/'result.json')})
(D/'source-cohort.json').write_text(json.dumps({'scope':'Two generic extended-proof codec/check modules; no concrete rule payload codec or target certificate.','modules':co},indent=2)+'\n')
A.mkdir();shutil.copytree(X/'imports',A/'imports');origins={}
for p in sorted((X/'imports').rglob('*')):
    if p.is_file():origins[str(p.relative_to(X/'imports'))]={'path':str(p),'sha256':sha(p)}
for m in mods:
    for ext in ['.lean','.olean']:
        p=D/(m+ext);shutil.copy2(p,A/'imports'/p.name);origins[p.name]={'path':str(p),'sha256':sha(p)}
for b in builds:shutil.copytree(D/b,A/'source-builds'/b)
text=(X/'Audit.lean').read_text();text=''.join('import '+m+'\n' for m in mods)+text[text.index('import Lean'):]
text=text.replace('NativeJointFiniteAudit','NativeJointExtendedCodecAudit').replace(str(J/'finite/audit'),str(A))
old='#[ `NativeJointFiniteRules, `NativeJointFiniteInference, `NativeJointFiniteChecks ]';assert old in text
text=text.replace(old,'#[ '+', '.join('`'+m for m in mods)+' ]').replace('generic finite-rule owners','generic extended-codec owners')
(A/'Audit.lean').write_text(text)
runner=(X/'run.py').read_text().replace('exactly three fixed finite-sum modules','exactly two fixed extended-codec modules')
(A/'run.py').write_text(runner)
prep={'scope':'Generic exact extended proof numeral codec; no target truth fields','modules':mods,'source_origins':origins,'source_cohort_path':str(D/'source-cohort.json'),'source_cohort_sha256':sha(D/'source-cohort.json'),'template_audit_sha256':sha(X/'Audit.lean'),'template_runner_sha256':sha(X/'run.py'),'preparation_helper_sha256':sha(Path(__file__))}
(A/'preparation.json').write_text(json.dumps(prep,indent=2)+'\n')
print(json.dumps({'audit':str(A),'cohort_sha256':sha(D/'source-cohort.json')}))
