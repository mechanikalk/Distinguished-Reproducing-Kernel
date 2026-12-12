from pathlib import Path
import json,hashlib,shutil
D=Path(__file__).resolve().parent;R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');S=R/'verification/next-bisector-descent-checkpoint';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
report=R/'verification/concise-audit.json';h=sha(report);assert h=='3e88dbaa483d5fc76d3a123441aa0f1bf46e45a907bcfa3b2fc7f45638f03379'
r=json.loads(report.read_text());assert r['status']=='passed' and len(r['source_sha256'])==102
for f,v in r['source_sha256'].items():assert sha(R/f)==v,f
assert sha(S/'manifest.json')=='97d28494a52605a42ffe26009fb7fae7f538be75e159a10a6b38302493e5bf30'
(D/'Concise').mkdir(exist_ok=True);snapshot={}
for src in r['source_sha256']:
 for ext in ['.olean','.ilean']:
  rel=Path(src).with_suffix(ext);p=R/'.lake/build/lib/lean'/rel
  assert p.exists(),p
  dst=D/'deps'/rel;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,dst);digest=sha(p);assert sha(dst)==digest;snapshot[str(rel)]=digest
  link=D/rel;link.parent.mkdir(parents=True,exist_ok=True)
  if not link.exists():link.symlink_to(dst)
(D/'Drk').symlink_to('/private/tmp/CH2RadialMoment/deps/Drk')
old=Path('/private/tmp/CH2KernelModulusIntegration/LEAN_PATH').read_text();(D/'LEAN_PATH').write_text(str(D)+':'+old.split(':',1)[1]);(D/'run.py').write_text(Path('/private/tmp/CH2KernelModulusIntegration/run.py').read_text())
src=S/'BisectorDescent.lean';dst=D/'Concise/BisectorDescent.lean';old='Concise.BisectorDescentDraft';new='Concise.BisectorDescent';dst.write_text(src.read_text().replace(old,new))
shutil.copy2(S/'BisectorDescent.olean',D/'BisectorDescent.olean')
shutil.copy2(S/'manifest.json',D/'scratch-manifest.json');shutil.copy2(S/'owned-axioms.json',D/'scratch-owned-axioms.json');shutil.copy2(S/'independent-source-review.json',D/'scratch-independent-source-review.json')
(D/'dependency-snapshot.json').write_text(json.dumps({'baseline_report_sha256':h,'source_sha256':r['source_sha256'],'compiled':snapshot,'source_baseline_manifest':'/private/tmp/CH2BisectorFrameBaseline/manifest.json','source_baseline_manifest_sha256':sha(Path('/private/tmp/CH2BisectorFrameBaseline/manifest.json')),'Drk_physical_snapshot':'/private/tmp/CH2RadialMoment/deps/Drk','Drk_snapshot_record_sha256':sha(Path('/private/tmp/CH2RadialMoment/pinned-local-artifacts.json'))},indent=2)+'\n')
(D/'preservation-map.json').write_text(json.dumps({'status':'exact-source-rewrite-checked','sources':[{'scratch_path':str(src),'scratch_sha256':sha(src),'canonical_path':str(dst),'canonical_sha256':sha(dst),'replacements':[[old,new]]}],'other_changes':[]},indent=2)+'\n')
print('Copied',len(snapshot),'compiled files; canonical SHA',sha(dst))
