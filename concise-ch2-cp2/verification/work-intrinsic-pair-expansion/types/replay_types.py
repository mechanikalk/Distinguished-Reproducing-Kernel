"""Recheck the exact historical type repairs in a fresh zero-trust kernel."""
import argparse
from graph_types import HERE, PIN, baseline, dump, json, re, require, run, sha, Counter

PROMISES=('verified-bit','first-step and all radial fixed-state','finite-depth')
FILES=('Repair.lean',)
NS='Concise.TypeRepair.'
TRACE=tuple('Drk.Logicality.NativeArithmetic.'+group+'TraceProof._mutual._proof_'+str(i)
            for group in ('infer','encode') for i in range(1,9))
CORE=('Nat.div_lt_self','Nat.succ_ne_zero','SubtractionMonoid.toSubNegZeroMonoid._proof_1')+TRACE


def sources(p):
    text=(HERE/'Repair.lean').read_text()
    require(not re.search(r'\b(sorry|axiom|admit|unsafe|partial|native_decide|implemented_by|extern)\b',text),'source')
    names={}
    replacements={}
    inspect={}
    for i,line in enumerate(text.splitlines(),1):
        if line.startswith(('theorem ','def ')):
            n=NS+line.split()[1]
            require(n not in names,n)
            names[n]=i
            if 'formerType%' in line:
                old=line.split('formerType% ')[1].split()[0]
                require(old not in replacements and old not in inspect,old)
                (replacements if line.startswith('theorem ') else inspect)[old]=n
    pro={n for n in p['names'] if p['old'][n]['type']==['propext']}
    unchanged=sorted(pro-replacements.keys()-inspect.keys())
    require(len(pro)==24 and len(names)==68 and len(inspect)==27 and len(replacements)==30 and
            set(replacements)-pro==set(CORE) and len(unchanged)==4 and
            sum('._simp_' in n for n in inspect)==9 and set(inspect)<=set(p['names']),'selection')
    return dict(names=names,replacements=replacements,inspect=inspect,unchanged=unchanged,
                historical=sorted(pro|inspect.keys()),body=re.sub(r'^import .*\n','',text,flags=re.M))


def lean_names(names):
    return ', '.join(chr(96)+n for n in sorted(names))


def make_source(prior):
    src=sources(prior)
    template=prior['replay']
    header=template[:template.index('private def LegacyCapture.')]
    audit=template[template.index('/-! Construct a new'):]
    checks='\n'.join('#check @'+n for n in src['historical'])
    original='section\nset_option format.width 120\nset_option pp.universes true\n'+checks+'\nend\n'
    owner='    if '+chr(96)+NS[:-1]+'.isPrefixOf n then some '+chr(96)+'Repair else\n'
    owner=owner.replace(chr(96)+NS[:-1],'('+chr(96)+NS[:-1]+')')
    audit=audit.replace('    if ['+chr(96)+'Concise.NativeIncidenceDiagram.',owner+'    if ['+chr(96)+'Concise.NativeIncidenceDiagram.',1)
    audit=re.sub(r'private def directRoot := .*','private def directRoot := '+chr(96)+NS+'division',audit)
    allnames=sorted(set(src['names'])|set(src['replacements'])|set(src['unchanged']))
    audit=re.sub(r'  let names : Array Name := #\[[^\n]+','  let names : Array Name := #['+lean_names(allnames)+']',audit)
    def pairs(table):
        return ', '.join('('+chr(96)+n+', '+chr(96)+m+')' for n,m in sorted(table.items()))
    new='private def repairs : List (Name × Name) := ['+pairs(src['replacements'])+']\n'
    new+='private def inspectPairs : List (Name × Name) := ['+pairs(src['inspect'])+']\n'
    new+='private def intact : List Name := ['+lean_names(src['unchanged'])+']\n'
    new+="""
private def repaired (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.checked.get.find? n | throw (IO.userError s!"Missing {n}")
  -- New statement probes carry the original type expression verbatim, including
  -- all auxiliary metadata, rather than a re-elaborated presentation.
  for (old,m) in inspectPairs do
    if m == n then
      let .defnInfo v := c | throw (IO.userError s!"Expected probe {m}")
      let some (.thmInfo u) := env.checked.get.find? old | throw (IO.userError s!"No historical proof {old}")
      return .defnInfo {v with value := u.type, levelParams := u.levelParams}
  let some m := repairs.lookup n | return c
  let .thmInfo u := c | throw (IO.userError s!"Expected theorem {n}")
  let some (.thmInfo v) := env.checked.get.find? m | throw (IO.userError s!"Missing proof {m}")
  unless u.levelParams == v.levelParams && u.type == v.type do
    throw (IO.userError s!"Type or parameters changed {n}")
  return .thmInfo {u with value := mkConst m (u.levelParams.map Level.param)}

"""
    audit=audit.replace('private def collectChecked',new+'private def collectChecked')
    head=audit.index('  let mut closure :')
    tail=audit.index('    let some m := source? env n',head)
    audit=audit[:head]+"""
  let mut input : Std.HashMap Name ConstantInfo := {}
  let mut owners : NameSet := {}
  let mut pending := roots.toArray
  let mut i := 0
  while i < pending.size do
    let n := pending[i]!
    i := i + 1
    if input.contains n then continue
    let c ← repaired env n
    pending := pending ++ c.getUsedConstantsAsSet.toList.toArray
    if let .inductInfo v := c then
      pending := pending ++ v.all.toArray ++ v.ctors.toArray
"""+audit[tail:]
    audit=audit.replace('    let axes ← collectAxioms n\n    unless axes.isEmpty do throwError "Axioms in {n}: {axes}"',
                        '')
    audit=audit.replace(', ("axioms", named axes.toList)','')
    audit=audit.replace('("rows", Json.arr rows)','("rows", Json.arr rows), ("axes", Json.arr axisAudit)')
    audit=audit.replace('proofs.size == 320 && types.size == 320','proofs.size == 75 && types.size == 102')
    audit=audit.replace('  let (legacy, legacyOwners) ← collectChecked env types.keys blocked false',
                        '  let (legacy, legacyOwners) ← collectChecked env types.keys blocked true')
    begin='  let mut entries := #[]'
    audit=audit.replace(begin,"""
  -- A second axiom audit runs on the checked environment, after replay.
  let mut axisAudit := #[]
  for n in names do
    let (_,scan) := ((CollectAxioms.collect n).run checked).run {}
    unless scan.axioms.isEmpty do throwError "Axioms in {n}: {scan.axioms}"
    axisAudit := axisAudit.push (toJson #[toJson n.toString,named scan.axioms.toList])
  for (n,m) in repairs do
    let some (.thmInfo v) := checked.checked.get.find? n | throwError "Not restored {n}"
    let some (.thmInfo u) := env.checked.get.find? n | throwError "No historical declaration {n}"
    unless v.type == u.type && v.levelParams == u.levelParams &&
        v.value == mkConst m (u.levelParams.map Level.param) do
      throwError "Replacement changed target {n}"
  for n in intact do
    let some (.thmInfo v) := checked.checked.get.find? n | throwError "No theorem {n}"
    let some (.thmInfo u) := env.checked.get.find? n | throwError "No historical declaration {n}"
    unless v.type == u.type && v.levelParams == u.levelParams && v.value == u.value do
      throwError "Unchanged term differs {n}"
  for (n,m) in inspectPairs do
    let some (.defnInfo v) := checked.checked.get.find? m | throwError "No statement {m}"
    let some (.thmInfo u) := env.checked.get.find? n | throwError "No historical declaration {n}"
    unless v.value == u.type && v.levelParams == u.levelParams && v.type == mkSort .zero do
      throwError "Statement changed {m}"
    unless (checked.checked.get.find? n).isNone do throwError "Unexpected proof {n}"
    if n.toString.contains "._simp_" then liftTermElabM do
      Meta.forallTelescope u.type fun _ result => do
        let some (ty,l,r) := result.eq? | throwError "Expected equality in {n}"
        unless ty == mkSort .zero do throwError "Expected equality at Prop in {n}"
        if ← Meta.isDefEq l r then throwError "Try reflexivity for {n}"
  IO.println s!"Checked {repairs.length} exact proof replacements, {intact.length} unchanged historical proofs and {inspectPairs.length} statement-only declarations"
  IO.println s!"All {names.size} roots have empty axiom lists after replay"
  let mut entries := #[]
  let mut statements := #[]
  let mut paths := #[]
  for n in names.qsort Name.lt do
    let (deps,_) ← collectChecked env [n] blocked true
    paths := paths.push (Json.mkObj [("root",toJson n.toString),("deps",named deps.keys)])""")
    audit=audit.replace('    if m.toString.startsWith "Drk" || m.toString.startsWith "Mathlib" then',
                       '    if ["Drk","Mathlib","Batteries"].any (fun lib => m.toString.startsWith lib) then')
    audit=audit.replace('    entries := entries.push','''    let ty ← liftTermElabM do
      withOptions (fun opt => opt.setBool `pp.proofs true) do
        return (← Meta.ppExpr c.type).pretty 110
    statements := statements.push (toJson #[n.toString,ty])
    entries := entries.push''')
    audit=audit.replace('("entries", Json.arr entries)', '("entries", Json.arr entries), ("types",Json.arr statements), ("paths",Json.arr paths)')
    audit=audit.replace('LEGACY_REPORT','TYPE_REPORT')
    return header+original+src['body']+'\n'+audit

def external_index(a):
    out=['# External dependencies of the 102 replay roots','',
         'The [kernel report](types-audit.json) includes each complete declaration type in '
         '`types`, including the library entries listed here. Each source declaration has '
         'an individual dependency set in `paths`.', '',
         '| Library | Definitions | Theorems | Inductives | Constructors | Recursors | Total |',
         '|---|---:|---:|---:|---:|---:|---:|']
    for lib in ('Batteries','Drk','Mathlib'):
        counts=Counter(k for _,m,k,_ in a['external'] if m.startswith(lib+'.'))
        kinds=['definition','theorem','inductive','constructor','recursor']
        out.append('| '+lib+' | '+' | '.join(str(counts[k]) for k in kinds)+' | '+str(sum(counts.values()))+' |')
    out.extend(['','| Module | Kind | Constant |','|---|---|---|'])
    for n,m,k,ty in sorted(a['external'],key=lambda row:(row[1],row[2],row[0])):
        out.append(f'| `{m}` | {k} | `{n}` |')
    return '\n'.join(out)+'\n'



def parse(prior,text,out):
    src=sources(prior)
    signatures={}
    reports=[]
    log=[]
    for line in out.splitlines():
        if line.startswith(('Concise.','@Concise.')):
            name=line.split()[0].lstrip('@').split('.{')[0]
            require(name not in signatures,'duplicate signature '+name)
            signatures[name]=[line]
        elif line.startswith(' '):
            signatures[name].append(line)
        elif line.startswith('TYPE_REPORT '):
            reports.append(json.loads(line[len('TYPE_REPORT '):]))
        elif line.strip():
            log.append(line)
    require(set(signatures)==set(src['historical']),'historical signatures')
    actual={n:'\n'.join(lines).strip() for n,lines in signatures.items()}
    changed=[n for n,v in actual.items() if v!=prior['rows'][n]['statement'].strip()]
    require(not changed,'historical printer mismatch '+str(changed[:8]))
    a,=reports
    require(a['imports']==a['trust']==0 and 'Corrupted proof rejected' in log,'kernel checks')
    require(len(a['axes'])==102 and all(not axes for _,axes in a['axes']),'root axiom reports')
    memberships=[l for l in log if ' memberships each ' in l]
    require(len(memberships)==3 and all(any(l.startswith(f"Verified {a['proofs']} {tag} memberships each")
            for l in memberships) for tag in PROMISES),'recording scope')
    src.pop('body')
    a.update(control_rejected=True,input_sha256=sha(text.encode()),memberships=memberships,
             reproduced=actual,selection=src,prior=PIN,
             sources={f:sha((HERE/f).read_bytes()) for f in (*FILES,'replay_types.py','graph_types.py')})
    return {'types-input.txt':text,'types-replay.log':'\n'.join(log)+'\n',
            'types-audit.json':dump(a),'types-external.md':external_index(a)}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save',action='store_true')
    parser.add_argument('--graph',action='store_true',help='Recompute all 2,416 historical type closures')
    args=parser.parse_args()
    p=baseline()
    if args.graph:
        import gzip
        from graph_types import graph_source,analyze
        raw=run(graph_source(p),p)
        rows=analyze(p,raw,CORE,sources(p)['historical'])
        if args.save:
            (HERE/'types-graph.gz').write_bytes(gzip.compress(raw.encode(),compresslevel=5,mtime=0))
            (HERE/'types-blockers.json').write_text(dump(rows))
        else:
            require(gzip.decompress((HERE/'types-graph.gz').read_bytes())==raw.encode(),'changed graph')
            require((HERE/'types-blockers.json').read_text()==dump(rows),'changed blockers')
        print('Verified',len(rows),'historical type closures.',flush=True)
    text=make_source(p)
    print('Replay input',sha(text.encode()),flush=True)
    results=parse(p,text,run(text,p))
    print(results['types-replay.log'],end='')
    for f,body in results.items():
        if args.save:
            (HERE/f).write_text(body)
        else:
            require((HERE/f).read_text()==body,'changed saved evidence '+f)

