from pathlib import Path
import json,hashlib,shutil
T=Path(__file__).resolve().parent;R=T.parents[1];D=T/'actual-main155-preservation';D.mkdir(exist_ok=True);M=D/'frozen-main155';M.mkdir(exist_ok=True);C=T/'candidate';F=R/'verification/native-kernel-return-canonical-checkpoint/candidate';B=R/'.lake/build/lib/lean'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());co=read(T/'canonical-source-cohort.json');old=[p for p in co['sources'] if p.removesuffix('.lean').replace('/','.') not in co['new_modules']];assert len(old)==155
origins={};diff=[]
for rel in old:
 assert sha(R/rel)==co['sources'][rel],rel
 for src in B.joinpath(*rel.removesuffix('.lean').split('/')).parent.glob(Path(rel).stem+'.olean*'):
  if src.name.endswith('.hash'):continue
  dest=M/src.relative_to(B);dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,dest);assert sha(src)==sha(dest)
  origins[str(dest.relative_to(M))]={'source':str(src),'sha256':sha(src),'frozen_canonical155_sha256':sha(F/src.relative_to(B)) if (F/src.relative_to(B)).exists() else None}
  if origins[str(dest.relative_to(M))]['sha256']!=origins[str(dest.relative_to(M))]['frozen_canonical155_sha256']:diff.append(str(dest.relative_to(M)))
(D/'snapshot.json').write_text(json.dumps({'files':origins,'source_hashes':{p:co['sources'][p] for p in old},'different_from_private_canonical155_artifacts':diff,'main_audit':{'path':str(R/'verification/concise-audit.json'),'sha256':sha(R/'verification/concise-audit.json')},'scope':'Current completed155 proof build and main audit; metadata finalization is not asserted by this artifact snapshot.'},indent=2)+'\n')
shutil.copy2(R/'verification/concise-audit.json',D/'main-audit.json');shutil.copy2(R/'verification/concise-dependencies-raw.json',D/'main-local-references-raw.json')
external=[p for p in (T/'LEAN_PATH').read_text().strip().split(':') if not Path(p).is_relative_to(R/'verification')]
(D/'MAIN_LEAN_PATH').write_text(':'.join(map(str,[M,*external]))+'\n');(D/'NEW_LEAN_PATH').write_text((T/'canonical-preservation/NEW_LEAN_PATH').read_text())
s=(T/'canonical-preservation/old-frozen155-Compare.lean').read_text().replace('old-frozen155-comparison.json','old-main-comparison.json').replace('Frozen private canonical155','Current built main155')
(D/'old-main-Compare.lean').write_text(s)
print(json.dumps({'snapshot_artifacts':len(origins),'different_artifacts':len(diff),'sources':len(old),'snapshot_sha256':sha(D/'snapshot.json')}))
