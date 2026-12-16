"""Source replay for the orthogonality and finite recording supplements. Run from the same
verification layout as run_joint.py. No local .olean files are read."""
from pathlib import Path
import sys,hashlib,subprocess,re,json
here=Path(__file__).resolve().parent
root=here.parent
prev=root.parent/'work-intrinsic-script-limits'
state='Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.'
ns=state+'Joint.'
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
pins={prev/'checkpoint.json':'9b67397c2ff62939ef64102ae8564c3427a657a417e0014e969cebd8e7f501fa',
      prev/'TurnAdjoint.olean':'c69e99434ac0eb7bf6afc2d90494ff1ca1f4b1abc0493ec0d521d6c70a4692ac',
      prev.parent/'work-intrinsic-phase-growth'/'GrowthModel.olean':'a6066d55e461e571a511da5bc1b6de5fb29aeee59419f8629af700d1992cecc8'}
for p,d in pins.items():
    if sha(p)!=d: raise RuntimeError(p)
for p,d in json.loads((prev/'checkpoint.json').read_text())['local_files'].items():
    if sha(prev/p)!=d: raise RuntimeError(p)
if sha(root/'forbidden.txt')!=sha(prev/'forbidden.txt'): raise ValueError('changed exclusions')
runner=(root/'run_joint.py').read_text()
mods=(root/'growth-modules.txt').read_text().splitlines()
mods+=re.search(r"^extra='([^']+)'\.split\(\)",runner,re.M)[1].split()
if len(mods)!=404 or set(mods)!={p.stem for p in root.glob('*.lean')}: raise ValueError('sources')
src=(here/'JointFold.lean').read_text()
if re.findall(r'^import (.+)',src,re.M)!=['JointEntry']: raise ValueError('header')
decls=[ns+x for x in re.findall(r'^(?:def|theorem) (fold_\w+)',src,re.M)]
ortho=(here/'JointOrthogonal.lean').read_text()
if re.findall(r'^import (.+)',ortho,re.M)!=['JointEntry','AxisReal']: raise ValueError('orthogonal header')
other=[ns+x for x in re.findall(r'^theorem (joint_\w+)',ortho,re.M)]
if len(set(decls))!=9 or len(set(other))!=10: raise ValueError('declarations')
parts=['import TurnAdjoint\nimport GrowthModel\nimport Lean\n']
for m in mods+['fold/JointFold','fold/JointOrthogonal']:
    parts.append(re.sub(r'^(?:import [^\n]*\n)+','',(root/(m+'.lean')).read_text()))
audit=(root/'GrowthReplay.txt').read_text()
def splice(a,b,body):
    global audit
    i=audit.index(a)
    j=audit.index(b,i)
    audit=audit[:i]+body+'\n'+audit[j:]
def names(xs):
    return ', '.join('`'+x for x in xs)
splice('private def source?', 'private def forbidden ', '''
private def source? (env : Environment) (n : Name) : Option Name := do
  let some i := env.getModuleIdxFor? n |
    if ['''+names(decls)+'''].any (fun u => u.isPrefixOf n)
      then some `JointFold else
    if ['''+names(other)+'''].any (fun u => u.isPrefixOf n)
      then some `JointOrthogonal else some `PriorJointSources
  return env.header.moduleNames[i]!
''')
splice('private def mixedRoot :=','private def forbiddenDirect',
    'private def mixedRoot := `'+ns+'fold_selection\nprivate def directRoot := `'+ns+'fold_source\n')
splice('  let mods : Array Name', '  let blocked ←', '  let mods : Array Name := #[`JointFold, `JointOrthogonal]')
extra=['Concise.FieldModel.'+x for x in ('early_constructed','verify_proof','early_complex','record_temperature')]
extra+=[state+'Range.record_early',state+'Release.record']
splice('  -- The motion theorem', '  let proofNames :=', '''
  unless proofs.size == 18 && names.size == 19 do throwError "Incomplete fold"
  let (input, owners) ← collectChecked env (types.keys ++ ['''+names(extra)+''']) blocked false
  let (core, _) ← collectChecked env [directRoot] blocked true
  let (mixed, _) ← collectChecked env [mixedRoot] blocked true
  let examples : List Name := ['''+names([ns+x for x in ('fold_exists','joint_complex_witness','joint_real_separation')])+''']
  let general := types.keys.filter fun n => !examples.contains n
  unless general.length == 16 do throwError "General proof count"
  let (_, _) ← collectChecked env general blocked true''')
audit=audit.replace('  unless report.compress.length > 0 do throwError "Bad inventory"',
                    '  IO.println ("FOLD_REPORT " ++ report.compress)')
audit=audit.replace('One closed path to full invariance and growth uses','Original component recovery uses')
audit=audit.replace('the two-step criterion uses','the six-test criterion uses')
parts.append(audit)
source='\n'.join(parts)
digest=hashlib.sha256(source.encode()).hexdigest()
print('Supplement input',digest,flush=True)
ret=subprocess.run(['sh','lean.sh','-s','65536','--stdin'],input=source,text=True,
                   stdout=subprocess.PIPE,stderr=subprocess.STDOUT,cwd=prev)
out=[]
reports=[]
for line in ret.stdout.splitlines():
    if line.startswith('FOLD_REPORT '):
        reports.append(json.loads(line[len('FOLD_REPORT '):]))
    elif 'does not depend on any axioms' not in line:
        print(line)
        out.append(line)
ret.check_returncode()
r,=reports
if r['trust'] or r['imports'] or r['theorems']!=18 or set(decls+other)!={t['name'] for t in r['rows']}:
    raise ValueError('root mismatch')
if any(t['axioms'] for t in r['rows']) or 'Corrupted proof rejected' not in out:
    raise ValueError('kernel checks')
for stage in ('verified-bit','first-step and all radial fixed-state'):
    if f"Verified {r['proofs']} {stage} memberships" not in ret.stdout: raise RuntimeError(stage)
r.update(replay_input=digest,control_rejected=True,memberships=[s for s in out if ' memberships each on ' in s],
         sources={f:sha(root/f) for f in [m+'.lean' for m in mods]+[
             'fold/JointFold.lean','fold/JointOrthogonal.lean','fold/replay.py','GrowthReplay.txt','growth-modules.txt','run_joint.py','forbidden.txt']})
if '--save' in sys.argv:
    (here/'audit.json').write_text(json.dumps(r,indent=2,ensure_ascii=False)+'\n')
    (here/'replay.log').write_text('Supplement input '+digest+'\n'+'\n'.join(out)+'\n')
elif json.loads((here/'audit.json').read_text())!=r:
    raise ValueError('saved replay differs')
