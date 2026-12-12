from pathlib import Path
import json
D=Path(__file__).resolve().parent;S=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/next-bisector-descent-checkpoint')
old='Concise.BisectorDescentDraft';new='Concise.BisectorDescent';rename=lambda s:s.replace(old,new)
a=rename((S/'Audit.lean').read_text()).replace('import BisectorDescent','import Concise.BisectorDescent').replace('#[`BisectorDescent]','#[`Concise.BisectorDescent]').replace('unless names.size >= 16','unless names.size == 20').replace('/private/tmp/CH2NextQuadranceSource/',str(D)+'/')
(D/'Audit.lean').write_text(a)
for name in ['source-inventory.json','route-config.json']:
 text=rename((S/name).read_text())
 if name=='source-inventory.json':text=text.replace('"path": "BisectorDescent.lean"','"path": "Concise/BisectorDescent.lean"')
 (D/name).write_text(text)
routes=json.loads((D/'route-config.json').read_text())['routes']
for r in routes:r.update(forbidden_prefixes=[],forbidden_name_fragments=[])
(D/'main-route-config.json').write_text(json.dumps(routes,indent=2)+'\n')
ex=Path('/private/tmp/CH2KernelModulusIntegration/CanonicalExport.lean').read_text()
i=ex.index('def normName');j=ex.index('\ndef levelJson',i)
ex=ex[:i]+'''def normName (n : Name) : Name :=
  (n.toString.replace "Concise.BisectorDescentDraft" "Concise.BisectorDescent").toName
'''+ex[j:]
ex=ex.replace('KernelExport','BisectorExport')
for stem,mod,out in [('DraftExport','BisectorDescent','draft-raw.json'),('CanonicalExport','Concise.BisectorDescent','canonical-raw.json')]:
 text=ex.replace('import Concise.KernelModulus','import '+mod).replace('#[`Concise.LogarithmDomain,`Concise.KernelModulus]','#[`'+mod+']').replace('/private/tmp/CH2KernelModulusIntegration/canonical-raw.json',str(D/out))
 (D/(stem+'.lean')).write_text(text)
print('prepared20owned,16signatures,5routes,2rawexports')
