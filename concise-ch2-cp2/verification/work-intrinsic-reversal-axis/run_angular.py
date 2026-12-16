"""Recheck these theorems and the prior replay without writing any Lean objects."""
from pathlib import Path
import sys,hashlib,subprocess,re,json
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
model=prev.parent/'work-intrinsic-phase-growth'/'GrowthModel.olean'
if sha(model)!='a6066d55e461e571a511da5bc1b6de5fb29aeee59419f8629af700d1992cecc8':
    raise RuntimeError('signed countermodel import')
extra='FibreReversal FibreMatch FibreRadius FibreThermal FibreEscape FibreScaleSelection FibreModels AngularReadMoments AngularReadQuartic AngularReadTest AngularReadAll AngularReadLogic AngularReadAdjoint AngularReadPair AngularReadCases'.split()
def source(k):
    return data[k] if 'data' in globals() else (root/k).read_text()
mods=source("growth-modules.txt").splitlines()+extra
if len(mods)!=34 or len(set(mods))!=34:
    raise RuntimeError("module inventory")
headers=[]
state="Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnFibre"
names=set()
parts=['import TurnAdjoint\nimport GrowthModel\nimport Lean\n']
for m in mods:
    src=source(m+'.lean')
    th=re.findall(r'^theorem (\w+)',src,re.M)
    owned=re.findall(r'^(?:theorem|def) (\w+)',src,re.M)
    if owned!=re.findall(r'^#print axioms (\w+)',src,re.M) or names.intersection(th):
        raise RuntimeError('audit list mismatch for '+m)
    if re.search(r'\b(sorry|admit|axiom|unsafe|partial)\b',src):
        raise RuntimeError('unsupported source declaration in '+m)
    names.update(th)
    if m in extra:
        ns=re.search(r'^namespace (\S+)',src,re.M)[1]
        members=', '.join('`'+ns+'.'+t for t in owned)
        headers.append('      if ['+members+'].any (fun u => u.isPrefixOf n) then some `'+m+' else')
        if '--inventory' in sys.argv:
            print(m)
            print('\n\n'.join(re.findall(r'^theorem \w+.*?(?= :=(?: by)?\n)',src,re.M|re.S)))
    parts.append(re.sub(r'^(?:import [^\n]*\n)+','',src))
audit=source('GrowthReplay.txt')
audit=audit.replace('    | _ =>\n      if [','    | _ =>\n'+'\n'.join(headers)+'\n      if [',1)
audit=re.sub(r'let mods : Array Name := #\[.*\]','let mods : Array Name := #['+', '.join('`'+m for m in mods)+']',audit)
old=state.rsplit('.',1)[0]+'.OrbitGrowth'
for x,y in [('cycle_global','recovered_cycle'),('split_iff','selected_scale')]:
    a='\n  `'+old+'.'+x
    if audit.count(a)!=1: raise RuntimeError(x)
    audit=audit.replace(a,'\n  `'+state+'.'+y)
audit=audit.replace('One closed path to full invariance and growth uses','Recovery from persistent visibility uses').replace('the two-step criterion uses','the scale theorem uses')
audit=audit.replace('  for m in env.header.moduleNames do', '  for m in env.header.moduleNames do\n    if mods.contains m then throwError "Name collision {m}"')
audit=audit.replace('  let previous :=', '  unless proofs.size == 121 do throwError "Wrong theorem count {proofs.size}"\n  let previous :=')
parts.append(audit)
if len(names)!=121: raise RuntimeError('theorem inventory')
if '--inventory' in sys.argv: raise SystemExit(0)
print('Replay input',hashlib.sha256('\n'.join(parts).encode()).hexdigest(),flush=True)
ret=subprocess.run(['sh','lean.sh','--stdin'],input='\n'.join(parts),text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,cwd=prev)
print('\n'.join(q for q in ret.stdout.splitlines() if 'does not depend on any axioms' not in q))
if 'including 121 theorem roots' not in ret.stdout or ret.returncode or 'Corrupted proof rejected' not in ret.stdout or 'depends on axioms:' in ret.stdout or ret.stdout.count('does not depend on any axioms')!=122:
    raise SystemExit(1)
