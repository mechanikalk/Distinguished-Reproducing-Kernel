"""Recheck these theorems and the prior replay without writing any Lean objects."""
from pathlib import Path
import os,hashlib,subprocess,re,json
root=Path(__file__).resolve().parent
prev=root.parent/'work-intrinsic-script-limits'
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
if sha(prev/'checkpoint.json')!='9b67397c2ff62939ef64102ae8564c3427a657a417e0014e969cebd8e7f501fa':
    raise RuntimeError('predecessor')
if sha(prev/'TurnAdjoint.olean')!='c69e99434ac0eb7bf6afc2d90494ff1ca1f4b1abc0493ec0d521d6c70a4692ac':
    raise RuntimeError('compiled import')
for p,d in json.loads((prev/'checkpoint.json').read_text())['local_files'].items():
    if sha(prev/p)!=d:raise RuntimeError(p)
mods=(root/'modules.txt').read_text().splitlines()
parts=['import TurnAdjoint\nimport Lean\n']
for m in mods:
    src=(root/(m+'.lean')).read_text()
    parts.append(re.sub(r'^(?:import [^\n]*\n)+','',src))
parts.append((root/'MemoryReplay.txt').read_text())
ret=subprocess.run(['sh','lean.sh','--stdin'],input='\n'.join(parts),text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,cwd=prev)
print(ret.stdout,end='')
if ret.returncode or 'Corrupted proof rejected' not in ret.stdout or 'depends on axioms:' in ret.stdout or ret.stdout.count('does not depend on any axioms')!=37:
    raise SystemExit(1)
