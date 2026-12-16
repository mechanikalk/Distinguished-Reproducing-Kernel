from pathlib import Path
import hashlib,json,shutil
D=Path(__file__).resolve().parent; J=D.parent; A=D/'benchmark-audit'; assert not A.exists(); A.mkdir(); F=A/'imports'; F.mkdir()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest(); read=lambda p:json.loads(p.read_text())
cohort=read(D/'source-cohort.json')['modules']
for n,b in {'NativeJointStructuralScalarFiniteAdjoint':'finite-adjoint-build-1','NativeJointStructuralScalarFiniteAdjointBaseline':'finite-adjoint-baseline-build-1'}.items():
 r=read(D/b/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['bound_inputs_unchanged'];assert sha(D/(n+'.lean'))==r['source_sha256'] and sha(D/(n+'.olean'))==r['artifact_sha256'];cohort[n]={'source_sha256':r['source_sha256'],'artifact_sha256':r['artifact_sha256'],'build':b,'build_result_sha256':sha(D/b/'result.json')}
(D/'benchmark-source-cohort.json').write_text(json.dumps({'status':'fixed-six-strict-modules','modules':cohort},indent=2)+'\n')
bindings={}
def bind(p,rel):
 q=F/rel;q.parent.mkdir(parents=True,exist_ok=True)
 if q.exists():assert sha(q)==sha(p);return
 shutil.copy2(p,q); n=str(rel.with_suffix('')).replace('/','.');bindings.setdefault(n,{})[p.suffix]={'origin':str(p),'copy':str(q),'sha256':sha(p)}
for p in (D/'audit/imports').rglob('*'):
 if p.is_file() and p.suffix in {'.lean','.olean'}:bind(p,p.relative_to(D/'audit/imports'))
for n in ['NativeJointStructuralScalarFiniteAdjoint','NativeJointStructuralScalarFiniteAdjointBaseline']:
 for ext in ['.lean','.olean']:bind(D/(n+ext),Path(n+ext))
for n in ['NativeJointCertificateBuilders','NativeJointAdjointCertificate','NativeJointFiniteAdjointCertificate']:
 for ext in ['.lean','.olean']:bind(J/'certificates'/(n+ext),Path(n+ext))
(A/'private-import-bindings.json').write_text(json.dumps(bindings,indent=2)+'\n')
old=D/'audit';s=(old/'Audit.lean').read_text();s=s.replace('import NativeJointStructuralScalarCombined','import NativeJointStructuralScalarCombined\nimport NativeJointStructuralScalarFiniteAdjoint\nimport NativeJointStructuralScalarFiniteAdjointBaseline');s=s.replace('NativeJointStructuralScalarAudit','NativeJointStructuralScalarBenchmarkAudit').replace(str(old),str(A));s=s.replace('#[ `NativeJointStructuralScalarCore, `NativeJointStructuralScalarCorrect, `NativeJointStructuralScalarChecks, `NativeJointStructuralScalarCombined ]','#[ '+', '.join('`'+n for n in cohort)+' ]');(A/'Audit.lean').write_text(s)
s=(old/'run.py').read_text().replace("B/'source-cohort.json'","B/'benchmark-source-cohort.json'").replace('Exact four structural scalar module owners','Exact six structural scalar and fixed finite benchmark module owners');(A/'run.py').write_text(s)
print(json.dumps({'modules':len(cohort),'private_imports':len(bindings)}))
