from pathlib import Path
import json,hashlib,shutil
D=Path(__file__).resolve().parent;N=D.parent;R=N.parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
I=D/'imports';I.mkdir(exist_ok=True);(I/'Concise').mkdir(exist_ok=True)
origins={}
for srcbase,rel in [(R/'verification/work-native-geometry/canonical-candidate/Concise/NativeGeometryCore','Concise/NativeGeometryCore'),(R/'verification/work-native-geometry/canonical-candidate/Concise/NativeGeometryCodecs','Concise/NativeGeometryCodecs'),(N/'ideal/NativeIdealCore','NativeIdealCore'),(N/'unique/NativeUniquePairCore','NativeUniquePairCore')]:
 for suffix in ['.lean','.olean']:
  src=Path(str(srcbase)+suffix);dst=I/(rel+suffix)
  if dst.exists():assert sha(dst)==sha(src)
  else:shutil.copyfile(src,dst)
  origins[str(dst.relative_to(D))]={'origin':str(src.relative_to(R)),'sha256':sha(src)}
(D/'import-origins.json').write_text(json.dumps(origins,indent=2)+'\n')
head=(R/'verification/work-native-geometry/codecs/audit-head.txt').read_text().replace('import NativeGeometryCodecs','import NativeUniquePairCodecs').replace('NativeGeometryCodecsAudit','NativeUniquePairCodecsAudit')
(D/'audit-head.txt').write_text(head)
(D/'Audit.lean').write_text(head+(D/'audit-tail.txt').read_text())
