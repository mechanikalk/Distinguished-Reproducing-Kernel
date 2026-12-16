"""Isolated legacy audit. Source elaboration imports Concise, including Mathlib and Drk.
The proof dependency set is resubmitted to a new trust-zero kernel environment.
"""
from scan import *
import re,sys,argparse

def make_source(roots):
    text=(R/'energy'/'energy-input.txt').read_text()
    text=text.replace('import EnergyModel','import Concise')
    text=text.replace('set_option autoImplicit false','set_option linter.all false\nset_option autoImplicit false')
    aliases='\n'.join(f'private def LegacyCapture.a{i} := @{n}' for i,n in enumerate(sorted(roots)))
    text=text.replace('/-! Construct a new',aliases+'\n\n/-! Construct a new')
    text=text.replace('then some `Recording else none','then some `Recording else some `LegacyGenerated')
    text=re.sub(r'private def allowedEnergy .*','private def allowedEnergy : List Name := []',text)
    text=text.replace('n.toString.startsWith "Mathlib" || n.toString.startsWith "Drk" || n == `sorryAx','n.toString.contains "LegacyCapture" || n == `sorryAx')
    text=text.replace('`Concise.FieldModel.Euclid.all_thresholds','`'+sorted(roots)[0])
    names=', '.join('`'+n for n in sorted(roots))
    text=re.sub(r'  let names : Array Name := #.*','  let names : Array Name := #['+names+']',text)
    text=re.sub(r'  let mods : Array Name := #.*','  let mods := (names.filterMap (source? env)).toList.eraseDups.toArray',text)
    text=text.replace('== 36','== 320')
    text=text.replace('  let mut entries := #[]','''  let mut entries := #[]
  let mut external := #[]
  let (legacy, legacyOwners) ← collectChecked env types.keys blocked false''')
    text=text.replace('    entries := entries.push','''    if m.toString.startsWith "Drk" || m.toString.startsWith "Mathlib" then
      let signature ← liftTermElabM do
        withOptions (fun opt => opt.setBool `pp.proofs true) do
          return (← Meta.ppExpr c.type).pretty 110
      external := external.push (toJson #[n.toString, m.toString, kindOf c,signature])
    entries := entries.push''')
    text=text.replace('("rows", Json.arr rows)','("rows", Json.arr rows), ("external",Json.arr external), ("legacy",named legacy.keys), ("legacyOwners",named legacyOwners.toList)')
    text=text.replace('ENERGY_REPORT','LEGACY_REPORT')
    return text

def dump(v):
    return json.dumps(v,ensure_ascii=False,indent=1)+'\n'

def external_index(a):
    out=['# External declarations in the legacy proof dependencies','',
         'These entries are owned by Mathlib and Drk modules. Each type appears in the external array in [the saved replay](legacy-audit.json). The separate kernel replay accepted their transitive dependencies without axioms. The primary replay excludes both libraries.', '',
         '| Owner module | Kind | Lean constant |','|---|---|---|']
    for n,m,k,t in sorted(a['external'],key=lambda e:(e[1],e[2],e[0])):
        out.append(f'| `{m}` | {k} | `{n}` |')
    return '\n'.join(out)+'\n'

def results():
    roots=roots_for_replay()
    history=signatures(roots)
    text=make_source(roots)
    require(sha(text.encode())=='51ab17a0a2f7032b0d15e2bfebad7504b2b3f701425d8ca998e482f20daeee86','audit input')
    print('Legacy input',sha(text.encode()),flush=True)
    out=run(text)
    reports=[]
    log=[]
    for line in out.splitlines():
        if line.startswith('LEGACY_REPORT '):
            reports.append(json.loads(line[len('LEGACY_REPORT '):]))
        elif line.strip():
            print(line,flush=True)
            log.append(line)
    a,=reports
    require(not a['imports'] and not a['trust'] and 'Corrupted proof rejected' in log,'kernel')
    require({r['name'] for r in a['rows']}==roots.keys() and len(a['rows'])==320,'selected roots')
    require(all(r['is_theorem'] and not r['axioms'] for r in a['rows']),'axioms or non-theorems')
    require(all(any(l.startswith(f"Verified {a['proofs']} {tag} memberships each") for l in log)
                for tag in ['verified-bit','first-step and all radial fixed-state','finite-depth']),'recording')
    a.update(terms=[e[0] for e in a['entries']],control_rejected=True,input_sha256=sha(text.encode()),
             history_sha256=sha(dump(history).encode()),memberships=[l for l in log if ' memberships each ' in l],
             sources={f:sha((H/f).read_bytes()) for f in ('legacy-pins.json','replay_legacy.py','scan.py')})
    return {'legacy-input.txt':text,'legacy-replay.log':'\n'.join(log)+'\n',
            'legacy-audit.json':dump(a),'legacy-history.json':dump(history),
            'legacy-external.md':external_index(a)}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save',action='store_true')
    args=parser.parse_args()
    for f,body in results().items():
        if args.save:
            (H/f).write_text(body)
        else:
            require((H/f).read_text()==body,'saved results differ '+f)
