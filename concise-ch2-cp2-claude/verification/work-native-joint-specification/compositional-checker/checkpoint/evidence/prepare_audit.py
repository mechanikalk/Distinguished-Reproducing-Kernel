from pathlib import Path
import hashlib,json,shutil
D=Path(__file__).resolve().parent;J=D.parent;A=D/'audit';assert not A.exists();A.mkdir();F=A/'imports';F.mkdir()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
mods={'NativeJointStructuralComposition':'core-build-1','NativeJointStructuralCompositionDemo':'demo-build-1','NativeJointStructuralCompositionMore':'more-build-1'}
cohort={}
for n,b in mods.items():
 r=read(D/b/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['bound_inputs_unchanged'];assert sha(D/(n+'.lean'))==r['source_sha256'] and sha(D/(n+'.olean'))==r['artifact_sha256'];cohort[n]={'source_sha256':r['source_sha256'],'artifact_sha256':r['artifact_sha256'],'build':b,'build_result_sha256':sha(D/b/'result.json')}
(D/'source-cohort.json').write_text(json.dumps({'status':'fixed-three-strict-modules','modules':cohort},indent=2)+'\n')
bindings={}
for n,row in read(J/'structural-checker/audit/private-import-bindings.json').items():
 bindings[n]={}
 for ext,v in row.items():
  p=Path(v['copy']);assert sha(p)==v['sha256'];q=F/(n+ext);shutil.copy2(p,q);bindings[n][ext]={'origin':str(p),'copy':str(q),'sha256':sha(p)}
for n in mods:
 bindings[n]={}
 for ext in ['.lean','.olean']:
  p=D/(n+ext);q=F/(n+ext);shutil.copy2(p,q);bindings[n][ext]={'origin':str(p),'copy':str(q),'sha256':sha(p)}
(A/'private-import-bindings.json').write_text(json.dumps(bindings,indent=2)+'\n')
old=J/'structural-checker/audit';s=(old/'Audit.lean').read_text().replace('import NativeJointStructuralCheckerChecks','import NativeJointStructuralCompositionMore\nimport NativeJointStructuralCompositionDemo')
s=s.replace('NativeJointStructuralAudit','NativeJointStructuralCompositionAudit').replace(str(old),str(A));s=s.replace('#[ `NativeJointStructuralEquality, `NativeJointStructuralEqualityCorrect, `NativeJointStructuralChecker, `NativeJointStructuralCheckerCorrect, `NativeJointStructuralCheckerChecks ]','#[ '+', '.join('`'+n for n in mods)+' ]')
s=s.replace('| some (.quotInfo _) => ⟨#[], false, "quotient"⟩','| some (.quotInfo v) => ⟨v.type.getUsedConstants, false, "quotient"⟩')
s=s.replace('unless axes.all (fun a => #[`propext, `Quot.sound, `Classical.choice].contains a) do','unless axes.isEmpty do').replace('structural checker owners','compositional checker owners')
(A/'Audit.lean').write_text(s);s=(old/'run.py').read_text().replace('Exact five structural checker module owners; physically restricted17-module forest','Exact three compositional checker modules; physically restricted20-module forest');(A/'run.py').write_text(s)
print(json.dumps({'modules':len(mods),'private_imports':len(bindings)}))
