from pathlib import Path
import hashlib,json,shutil
D=Path(__file__).resolve().parent;J=D.parent;A=D/'audit';F=A/'imports';A.mkdir();F.mkdir();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());co=read(D/'source-cohort.json')
origins={}
for p in (J/'generic-audit-v2/imports').rglob('*'):
 if p.is_file():
  q=F/p.relative_to(J/'generic-audit-v2/imports');q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q);origins[str(q.relative_to(F))]={'path':str(p),'sha256':sha(p)}
for m,row in co['modules'].items():
 for field in ['source','artifact']:
  p=Path(row[field]);assert sha(p)==row[field+'_sha256'];q=F/p.name;assert not q.exists();shutil.copyfile(p,q);origins[q.name]={'path':str(p),'sha256':sha(p)}
 q=A/'source-builds'/m;q.mkdir(parents=True);b=Path(row['strict_result']).parent
 for n in ['inputs.json','result.json','source.lean','compile.log']:shutil.copyfile(b/n,q/n)
prep={'scope':'Six extension modules only, bound to fixed generic11 prerequisite forest; no main changes or target conclusions.','modules':list(co['modules']),'source_origins':origins,'source_cohort_sha256':sha(D/'source-cohort.json'),'source_cohort_path':str(D/'source-cohort.json')};(A/'preparation.json').write_text(json.dumps(prep,indent=2)+'\n')
s=(J/'generic-audit-v2/Audit.lean').read_text();start=s.index('import Lean');s=''.join('import '+m+'\n' for m in co['modules'])+s[start:];s=s.replace('NativeJointGenericAudit','NativeJointExtensionAudit').replace(str(J/'generic-audit-v2'),str(A));a=s.index('    if #[');b=s.index(' ].contains',a)+2;s=s[:a]+'    if #[ '+', '.join('`'+m for m in co['modules'])+' ]'+s[b:];s=s.replace('generic logical layer owners','generic extension owners');(A/'Audit.lean').write_text(s)
s=(J/'generic-audit-v2/run.py').read_text();s=s.replace('exactly11 fixed generic modules','exactly six fixed extension modules');s=s.replace("pins={str(p):sha(p) for p in files};", "files += [Path(prep['source_cohort_path'])]\npins={str(p):sha(p) for p in files};");(A/'run.py').write_text(s)
print(A)
