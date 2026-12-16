"""Generate the separate energy audit and submit it to Lean by standard input.

Run in the original verification layout. No local compiled files are produced.
Only this supplement allows the designated thermal and Energy modules.
"""
from pathlib import Path
import argparse, hashlib, json, subprocess, zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
VER = ROOT.parent
PREV = VER/'work-intrinsic-script-limits'
SIGNED = '701ebbd63b6b45cf12a2908cbb7da25b12b7fd2aeba99410395d249e5cf1b041'
JOINT = 'a9d0a7882258bf6f629c3e771e80e4b779ba1af2c56c7d47db42572f69beb374'
SCOPE = '97e8ce90a29fad6f9ec9ba79b52c1b0435ba486bf83274583a0d8cf68ece97dc'
STATE = 'Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.'
NS = STATE+'Joint.'
SPECIAL = ['EnergyFlow','EnergyScale','EnergySplit','EnergyModel','thermal.ReturnBudget','thermal.ThermalUnit']
PINS = {
    "work-intrinsic-script-limits/lean.sh": "77aba6508bb35f2f748f15dada79164d7d6692422d1fda054a2106bd8ecd78b2",
    "work-intrinsic-script-limits/lean_path.txt": "19100010cdbbfafb0336661d5cfd1e7e9efc9e591c77a8f3327e8d5d4b59890a",
    "work-intrinsic-script-limits/forbidden.txt": "48feff653cf899ee88f57e4e95bd6133026f4b8f981ad415f8875f0ef20a643e",
    "work-intrinsic-script-limits/TurnAdjoint.lean": "0286a95c985d0878ac658a2676a0109c6885b63a1a09bda629f629dfb4e59a46",
    "work-intrinsic-script-limits/TurnAdjoint.olean": "c69e99434ac0eb7bf6afc2d90494ff1ca1f4b1abc0493ec0d521d6c70a4692ac",
    "work-intrinsic-phase-growth/GrowthModel.lean": "cc14460abf20c95fbaf204b08339475a625b1127b08935a6421efebeea9a129f",
    "work-intrinsic-phase-growth/GrowthModel.olean": "a6066d55e461e571a511da5bc1b6de5fb29aeee59419f8629af700d1992cecc8",
    "work-intrinsic-contact-recovery/thermal/ReturnBudget.lean": "86bdeed757d492a580b2e7b97aa6b25e3da764869bcca824f07d2294c0857a1c",
    "work-intrinsic-contact-recovery/thermal/ReturnBudget.olean": "c20caf725df5c7c5bda81a74f0a0dfe1db8e0ec4a7d0b07e6f63d70a42826098",
    "work-intrinsic-contact-recovery/thermal/ThermalUnit.lean": "7febdff8e99c42cf7c795971ec4e2e746cc94e942c2b3dcbff8199a1d1cebe01",
    "work-intrinsic-contact-recovery/thermal/ThermalUnit.olean": "54cbdc740b576605d0bf0b810d3662b252dc538d2e32d207949099d6e28971fa",
    "work-intrinsic-return-energy/EnergyFlow.lean": "2f6a9d54056cec3b7b99a4424c8ea1525c31b2977e4878d1136aa6c22e2a48a5",
    "work-intrinsic-return-energy/EnergyFlow.olean": "786bb2feb96942c06940e0bc43b2c1d9fdd70688a9edf4d7f04bbc45ee559f26",
    "work-intrinsic-return-energy/EnergyScale.lean": "711be23463dd644b30e04d3ab04e6b2c2d4eaff0dec8b6d61846493c4e89dcbd",
    "work-intrinsic-return-energy/EnergyScale.olean": "fc38e8cf4c5bd934df162ddd94d00e72a510b22868313d6d8bce8e847750fe5a",
    "work-intrinsic-return-energy/EnergyModel.lean": "23e741826e395221fd657d8b2ddb50c09a91effd033f640bdb0bc20389388ef9",
    "work-intrinsic-return-energy/EnergyModel.olean": "ab7d6ea3d8b0fd285016f12e65bac677d0605e4921e7299fa187a490930644c2",
    "work-intrinsic-return-energy/EnergySplit.lean": "c899895cf46f927533b64f0d13e33ac562d5c515cee322844c3e54a9c1610638",
    "work-intrinsic-return-energy/EnergySplit.olean": "183cf82e4d27474e61373dd073294f8958eefc8847267b9bcd3570961e5f2264",
    "work-intrinsic-return-energy/ReleaseThreshold.lean": "f811c48949996fc3ed16aafd674518ff5b39b5911fbe828080e557d823c01db6",
    "work-intrinsic-return-energy/ReleaseThreshold.olean": "a2e8ca935e438b2d876147eb0bf9b25c222111ec57cc66ef886f1a15a6e68309"
}

def require(ok,msg):
    if not ok:
        raise ValueError(msg)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def get_history():
    with zipfile.ZipFile(ROOT/'JointAdjoints.zip') as z:
        require(sha((ROOT/'JointAdjoints.zip').read_bytes())==JOINT,'joint archive')
        basis=json.loads(z.read('work-intrinsic-joint-adjoints/joint-basis.json'))
    rows=json.loads((ROOT/'candidates.json').read_bytes())['residual']
    chosen={n:r for n,r in rows.items() if r['report']==33 or r['reason']=='excluded_owner'}
    require(sha(json.dumps(chosen,sort_keys=True,ensure_ascii=False).encode())==SCOPE,'root selection')
    expected={}
    for i in [2,33]:
        meta=basis['reports'][i]
        path=VER/meta['path']
        require(sha(path.read_bytes())==meta['sha256'],'earlier report '+str(i))
        for r in json.loads(path.read_bytes())['rows']:
            n=r['name']
            if n not in chosen:
                continue
            old=basis['entries'][n]
            require(i==old['report']==chosen[n]['report'] and not old['axioms'] and
                    not r['axioms'] and r['kind']=='theorem' and
                    r['type'].strip()==old['statement'].strip()==chosen[n]['statement'].strip(),n)
            expected[n]=dict(report=i,module=r['module'],statement=old['statement'])
    require(expected.keys()==chosen.keys() and len(expected)==36,'history')
    return dict(selected=chosen,expected=expected,reports=[basis['reports'][i] for i in [2,33]])

def code(history):
    archive=ROOT/'SignedDiagonal.zip'
    require(sha(archive.read_bytes())==SIGNED,'signed archive')
    with zipfile.ZipFile(archive) as z:
        def load(name):
            return z.read('work-intrinsic-signed-diagonal/'+name).decode()
        template=load('GrowthReplay.txt')
        fold=load('fold/JointFold.lean')
        register=load('ContactSelectionEntry.lean')
        script=load('replay_signed.py')
        require(sha(load('forbidden.txt').encode())==PINS['work-intrinsic-script-limits/forbidden.txt'],'exclusions')
    def between(text,a,b):
        start=text.index(a)
        return text[start:text.index(b,start)]
    def names(ns):
        return ', '.join('`'+n for n in ns)
    selected=sorted(history['expected'])
    rules=['Concise.FieldModel.'+s for s in ('early_constructed','verify_proof','early_complex','record_temperature')]
    rules.extend([STATE+'Range.record_early',STATE+'Release.record',NS+'contact_register'])
    header=('import EnergyModel\nimport TurnAdjoint\nimport GrowthModel\nimport Lean\n\n'
            'set_option autoImplicit false\nset_option genInjectivity false\n'
            'set_option maxHeartbeats 0\nset_option maxRecDepth 16000\nnamespace '+NS[:-1]+'\n'
            'variable {X : Type} {K : X → X → X → Prop} {e f o : X}\n\n')
    header+=between(fold,'def fold_record ','/-- Read back')
    header+=between(fold,'theorem fold_write ','theorem fold_iff ')
    header+=between(register,'theorem contact_register ','theorem contact_record ')
    header+='end '+NS[:-1]+'\n\n'
    audit=template[:template.index('private def source?')]
    audit+='''private def source? (env : Environment) (n : Name) : Option Name := do
  let some i := env.getModuleIdxFor? n |
    if ['''+names([NS+'fold_record',NS+'fold_write',NS+'contact_register'])+'''].contains n then some `Recording else none
  return env.header.moduleNames[i]!

private def allowedEnergy : List Name := ['''+names(SPECIAL)+''']

'''
    audit+=between(template,'private def forbidden ','private def mixedRoot')
    audit+='private def directRoot := `'+selected[0]+'\n\n'
    audit+=between(template,'private def forbiddenDirect','  let mods : Array Name')
    audit=audit.replace('if [`thermal.ReturnBudget, `thermal.ThermalUnit].contains m || m.toString.startsWith "Energy" then',
                        'if m.toString.startsWith "Energy" && !allowedEnergy.contains m then')
    audit+='''  let blocked ← moduleList "forbidden.txt"
  for m in env.header.moduleNames do
    if forbidden m || (m.toString.startsWith "Energy" && !allowedEnergy.contains m) then
      throwError "Unexpected import {m}"
  let names : Array Name := #['''+names(selected)+''']
  let mods : Array Name := #['''+names(sorted({r['module'] for r in history['expected'].values()}))+''']
'''
    audit+=between(template,'  let mut rows :=','  -- The motion theorem')
    audit+='''  unless proofs.size == 36 && types.size == 36 do throwError "Wrong root inventory"
  let (input, owners) ← collectChecked env (types.keys ++ ['''+names(rules)+''']) blocked false
'''
    audit+=between(template,'  let proofNames :=','  let mut traces :=')
    audit+='''  let mut entries := #[]
  for n in input.keys.toArray.qsort Name.lt do
    let some m := source? env n | throwError "Unknown owner {n}"
    let c := input[n]!
    entries := entries.push (toJson #[n.toString, m.toString, kindOf c])
  let report := Json.mkObj [("rows", Json.arr rows), ("entries", Json.arr entries),
    ("imports",toJson checked.header.moduleNames.size),("trust",toJson checked.header.trustLevel.toNat),
    ("theorems",toJson proofs.size),("declarations",toJson input.size),
    ("checked",toJson checked.constants.toList.length),("generated",named generated),
    ("proofs",toJson proofNames.length),("owners",named owners.toList),
    ("excluded",toJson (blocked.map Name.toString)),("source_imports",named env.header.moduleNames.toList)]
  IO.println ("ENERGY_REPORT " ++ report.compress)
  IO.println s!"Replayed {input.size} submitted declarations with {proofNames.length} proofs and {generated.length} additional recursors"
  IO.println s!"Checked {checked.constants.toList.length} declarations at trust level zero."
'''
    audit+=template[template.index('  let roots := proofs'):]
    finite=between(script,'  -- Check a universal finite-depth',"\n'''")
    audit+='\n'+finite.replace("'''+state+'''",STATE).replace("'''+ns+'''",NS)+'\n'
    return header+audit

def run():
    for path,digest in PINS.items():
        require(sha((VER/path).read_bytes())==digest,'dependency '+path)
    history=get_history()
    source=code(history)
    digest=sha(source.encode())
    print('Separate energy input',digest,flush=True)
    ret=subprocess.run(['sh','lean.sh','-s','131072','--stdin'],cwd=PREV,input=source,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    rows=[]
    log=[]
    for line in ret.stdout.splitlines():
        if line.startswith('ENERGY_REPORT '):
            rows.append(json.loads(line[14:]))
        elif line.strip():
            log.append(line)
            print(line,flush=True)
    ret.check_returncode()
    audit,=rows
    require(len(audit['rows'])==36 and not audit['trust'] and not audit['imports'],'replay')
    for r in audit['rows']:
        h=history['expected'][r['name']]
        require(r['type'].strip()==h['statement'].strip() and r['module']==h['module']
                and not r['axioms'] and r['is_theorem'],'historical mismatch '+r['name'])
    for label in ('verified-bit','first-step and all radial fixed-state','finite-depth'):
        require(any(l.startswith(f"Verified {audit['proofs']} {label} memberships each") for l in log),label)
    require('Corrupted proof rejected' in log,'invalid proof control')
    audit.update(input_sha256=digest,script_sha256=sha(Path(__file__).read_bytes()),
                 baseline_sha256=SIGNED,joint_sha256=JOINT,control_rejected=True,pins=PINS,
                 memberships=[s for s in log if ' memberships each ' in s],
                 terms=[e[0] for e in audit['entries']])
    dump=lambda r:json.dumps(r,indent=1,ensure_ascii=False)+'\n'
    return {'energy-audit.json':dump(audit),'energy-history.json':dump(history),
            'energy-input.txt':source,'energy-replay.log':'Separate energy input '+digest+'\n'+'\n'.join(log)+'\n'}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save',action='store_true')
    args=parser.parse_args()
    for name,body in run().items():
        if args.save:
            (HERE/name).write_text(body)
        else:
            require((HERE/name).read_text()==body,'saved result differs '+name)
