from pathlib import Path
import hashlib,json,shutil
D=Path(__file__).resolve().parent; J=D.parent; A=D/'audit'; assert not A.exists(); A.mkdir(); F=A/'imports'; F.mkdir()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest(); read=lambda p:json.loads(p.read_text())
mods={'NativeJointStructuralScalarCore':'core-build-1','NativeJointStructuralScalarCorrect':'correct-build-1','NativeJointStructuralScalarChecks':'checks-build-1','NativeJointStructuralScalarCombined':'combined-build-1'}
cohort={}
for n,b in mods.items():
 r=read(D/b/'result.json'); assert r['status']=='passed' and r['exit_code']==0 and r['bound_inputs_unchanged']
 assert sha(D/(n+'.lean'))==r['source_sha256'] and sha(D/(n+'.olean'))==r['artifact_sha256']
 cohort[n]={'source_sha256':r['source_sha256'],'artifact_sha256':r['artifact_sha256'],'build':b,'build_result_sha256':sha(D/b/'result.json')}
(D/'source-cohort.json').write_text(json.dumps({'status':'fixed-four-strict-modules','modules':cohort},indent=2)+'\n')
bindings={}
def bind(p,rel):
 q=F/rel; q.parent.mkdir(parents=True,exist_ok=True)
 if q.exists():
  assert sha(q)==sha(p),(q,p)
  return
 shutil.copy2(p,q); n=str(rel.with_suffix('')).replace('/','.'); bindings.setdefault(n,{})[p.suffix]={'origin':str(p),'copy':str(q),'sha256':sha(p)}
for directory in [J/'rule-codecs/audit/imports',J/'structural-checker/audit/imports']:
 for p in sorted(directory.rglob('*')):
  if p.is_file() and p.suffix in {'.lean','.olean'}: bind(p,p.relative_to(directory))
for n in mods:
 for ext in ['.lean','.olean']:bind(D/(n+ext),Path(n+ext))
for ext in ['.lean','.olean']:
 p=J/'algebra'/('NativeJointScalarReflectionChecks'+ext);bind(p,Path(p.name))
(A/'private-import-bindings.json').write_text(json.dumps(bindings,indent=2)+'\n')
old=J/'structural-checker/audit';s=(old/'Audit.lean').read_text()
s=s.replace('import NativeJointStructuralCheckerChecks','import NativeJointStructuralScalarChecks\nimport NativeJointStructuralScalarCombined')
s=s.replace('NativeJointStructuralAudit','NativeJointStructuralScalarAudit').replace(str(old),str(A))
s=s.replace('#[ `NativeJointStructuralEquality, `NativeJointStructuralEqualityCorrect, `NativeJointStructuralChecker, `NativeJointStructuralCheckerCorrect, `NativeJointStructuralCheckerChecks ]','#[ '+', '.join('`'+n for n in mods)+' ]')
s=s.replace('structural checker owners','structural scalar owners');(A/'Audit.lean').write_text(s)
s=(old/'run.py').read_text().replace('Exact five structural checker module owners; physically restricted17-module forest','Exact four structural scalar module owners; physically restricted private forest')
(A/'run.py').write_text(s)
print(json.dumps({'modules':len(mods),'private_imports':len(bindings),'cohort_sha256':sha(D/'source-cohort.json')}))
