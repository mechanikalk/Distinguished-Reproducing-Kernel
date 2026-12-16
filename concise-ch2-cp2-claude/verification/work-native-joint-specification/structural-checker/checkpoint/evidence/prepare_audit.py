from pathlib import Path
import hashlib,json,shutil
D=Path(__file__).resolve().parent;J=D.parent;A=D/'audit';assert not A.exists();A.mkdir();F=A/'imports';F.mkdir();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
mods={'NativeJointStructuralEquality':'equality-core-build-1','NativeJointStructuralEqualityCorrect':'equality-correct-build-2','NativeJointStructuralChecker':'checker-core-build-1','NativeJointStructuralCheckerCorrect':'checker-correct-build-2','NativeJointStructuralCheckerChecks':'checks-build-3'}
cohort={}
for n,b in mods.items():
 r=read(D/b/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['bound_inputs_unchanged'];assert sha(D/(n+'.lean'))==r['source_sha256'] and sha(D/(n+'.olean'))==r['artifact_sha256'];cohort[n]={'source_sha256':r['source_sha256'],'artifact_sha256':r['artifact_sha256'],'build':b,'build_result_sha256':sha(D/b/'result.json')}
(D/'source-cohort.json').write_text(json.dumps({'status':'fixed-five-strict-modules','modules':cohort},indent=2)+'\n')
old=J/'boolean-checker/combined-audit';bindings={}
for n,row in read(old/'private-import-bindings.json').items():
 bindings[n]={}
 for ext,v in row.items():
  src=Path(v['origin']);assert sha(src)==v['sha256'];dst=F/(n+ext);shutil.copy2(src,dst);bindings[n][ext]={'origin':str(src),'copy':str(dst),'sha256':sha(src)}
for n in mods:
 bindings[n]={}
 for ext in ['.lean','.olean']:
  src=D/(n+ext);dst=F/(n+ext);shutil.copy2(src,dst);bindings[n][ext]={'origin':str(src),'copy':str(dst),'sha256':sha(src)}
(A/'private-import-bindings.json').write_text(json.dumps(bindings,indent=2)+'\n')
s=(old/'Audit.lean').read_text();s=s.replace('import NativeJointBooleanCheckerChecks\nimport NativeJointBooleanCheckerEquivalence','import NativeJointStructuralCheckerChecks');s=s.replace('NativeJointBooleanCombinedAudit','NativeJointStructuralAudit').replace(str(old),str(A));s=s.replace('#[ `NativeJointBooleanChecker, `NativeJointBooleanCheckerSoundness, `NativeJointBooleanCheckerChecks, `NativeJointBooleanCheckerEquivalence ]','#[ '+', '.join('`'+n for n in mods)+' ]');s=s.replace('combined Boolean checker owners','structural checker owners');(A/'Audit.lean').write_text(s)
s=(old/'run.py').read_text().replace("B/'combined-source-cohort.json'","B/'source-cohort.json'").replace('Exact combined four Boolean checker module owners; physically restricted12-module forest','Exact five structural checker module owners; physically restricted17-module forest');(A/'run.py').write_text(s)
print(json.dumps({'modules':len(mods),'private_imports':len(bindings),'cohort_sha256':sha(D/'source-cohort.json')}))
