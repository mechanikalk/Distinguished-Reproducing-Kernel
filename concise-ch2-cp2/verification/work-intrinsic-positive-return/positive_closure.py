"""List every declaration submitted for replay, including upstream theorem statements.
Uses only the pinned public imports for upstream types. Local types came from the replay.
"""
from pathlib import Path
from collections import Counter
import hashlib, json, subprocess, sys

root = Path(__file__).resolve().parent
source = root / 'positive-audit.json'
r = json.loads(source.read_text())
names = set(r['terms'])
local = {row['name']: row for row in r['rows']}
assert len(names)==len(r['terms']) and set(local) <= names
assert r['imports']==0 and r['trust']==0 and r['control_rejected']
assert all(hashlib.sha256((root/k).read_bytes()).hexdigest()==v for k,v in r['sources'].items())

script = r"""import TurnAdjoint
import GrowthModel
import Lean
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let src ← IO.FS.readFile AUDITFILE
  let j ← IO.ofExcept <| Json.parse src
  let terms ← IO.ofExcept <| j.getObjValAs? (Array String) "terms"
  let wanted := Std.HashSet.ofArray terms
  let mut count := 0
  for (n,c) in env.constants.toList do
    unless wanted.contains n.toString do continue
    let some idx := env.getModuleIdxFor? n | throwError "Module missing for {n}"
    let m := env.header.moduleNames[idx]!
    let k ← match c with
      | .thmInfo _ => pure "theorem"
      | .defnInfo _ => pure "definition"
      | .inductInfo _ => pure "inductive"
      | .recInfo _ => pure "recursor"
      | .ctorInfo _ => pure "constructor"
      | .opaqueInfo _ => pure "opaque"
      | _ => throwError "Unsupported declaration {n}"
    let ty ← liftTermElabM do
      withOptions (fun opt => opt.setBool `pp.proofs true) do
        return (← Meta.ppExpr c.type).pretty 110
    IO.println ("TERM " ++ (toJson #[n.toString,m.toString,k,ty]).compress)
    count := count + 1
  IO.println s!"Read {count} upstream types"
""".replace('AUDITFILE',json.dumps(str(source)))
check = subprocess.run(['sh','lean.sh','--stdin'],input=script,text=True,
                       cwd=root.parent/'work-intrinsic-script-limits',stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
lines=check.stdout.splitlines()
print('\n'.join(l for l in lines if not l.startswith('TERM ')))
check.check_returncode()
data={}
for line in lines:
    if not line.startswith('TERM '): continue
    name,module,kind,ty=json.loads(line[5:])
    assert name not in data and name not in local and name in names
    data[name]=[module,kind,ty]
for name,row in local.items():
    assert not row['axioms'] and name not in data
    data[name]=[row['module'],row['kind'],row['type']]
assert names==set(data), sorted(names-set(data))[:10]
assert len(data)+r['generated']==r['checked']
assert Counter(t[1] for t in data.values())['theorem']==r['proofs']
assert not {'propext','Classical.choice','Quot.sound','sorryAx'}.intersection(data)
result=dict(replay_input=r['replay_input'],columns=['module','kind','type'],terms=dict(sorted(data.items())))
dest=root/'positive-closure.json'
if '--save' in sys.argv:
    dest.write_text(json.dumps(result,ensure_ascii=False,indent=1)+'\n')
else:
    assert result==json.loads(dest.read_text())
print('Indexed',len(data),'submitted declarations including',r['proofs'],'theorem statements.')
