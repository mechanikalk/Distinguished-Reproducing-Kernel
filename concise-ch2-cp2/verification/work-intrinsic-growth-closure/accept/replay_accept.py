"""Recheck the exact historical type repairs in a fresh zero-trust kernel."""
import argparse
from archive import previous, HERE, PIN, baseline, dump, json, re, require, run, sha, Counter

PROMISES=('verified-bit','first-step and all radial fixed-state','finite-depth')
FILES=('Tree.lean','Accept.lean')
NS='Concise.Accept.'
CORE=('Nat.div_lt_self','Nat.succ_ne_zero')
TRACE=tuple('Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_'+str(i) for i in range(1,9))
DEC=tuple('Drk.Logicality.NativeArithmetic.decode'+k+'._proof_'+str(i)
          for k,num in [('AProof',8),('ATerm',4),('NFormula',6),('NProof',6),('TraceProof._mutual',8)]
          for i in range(1,num+1))
SUPPORT=set(CORE+TRACE+DEC)

def sources(p):
    names={}
    replacements={}
    parts=[]
    for file,text in [('previous',previous(p))]+[(f,(HERE/f).read_text()) for f in FILES]:
        require(not re.search(r'\b(sorry|axiom|admit|unsafe|partial|native_decide|implemented_by|extern)\b',text),'source '+file)
        namespace=''
        for i,line in enumerate(text.splitlines(),1):
            if line.startswith('namespace '):
                require(not namespace,'nested source namespace')
                namespace=line.split()[1]
            elif line.startswith('end '):
                require(line=='end '+namespace,'closing namespace')
                namespace=''
            elif line.startswith(('theorem ','def ')):
                n=namespace+'.'+line.split()[1]
                require(n not in names and namespace,n)
                names[n]=dict(file=file,line=i,theorem=line.startswith('theorem '))
                if 'formerType%' in line:
                    old=line.split('formerType% ')[1].split()[0]
                    if old in SUPPORT or file=='Accept.lean':
                        require(old not in replacements and names[n]['theorem'],old)
                        replacements[old]=n
        require(not namespace,'open namespace')
        parts.append(re.sub(r'^import .*\n','',text,flags=re.M))
    require(set(replacements)==set(p['targets'])|SUPPORT and len(replacements)==63,'historical selection')
    require(all(replacements[n].startswith(NS) for n in p['targets']),'ambiguous attribution')
    return dict(names=names,replacements=replacements,historical=p['targets'],body='\n'.join(parts))


def lean_names(names):
    return ', '.join(chr(96)+n for n in sorted(names))


def make_source(prior):
    src=sources(prior)
    template=prior['replay']
    header=template[:template.index('private def LegacyCapture.')]
    audit=template[template.index('/-! Construct a new'):]
    checks='\n'.join('#check @'+n for n in src['historical'])
    original='section\nset_option format.width 120\nset_option pp.universes true\n'+checks+'\nend\n'
    owner=''
    for file,label in [('previous','AcceptPrior'),('Tree.lean','AcceptTree'),('Accept.lean','Accept')]:
        names=lean_names(n for n,v in src['names'].items() if v['file']==file)
        owner+='    if ['+names+'].any (fun p => p.isPrefixOf n) then some '+chr(96)+label+' else\n'
    audit=audit.replace('    if ['+chr(96)+'Concise.NativeIncidenceDiagram.',owner+'    if ['+chr(96)+'Concise.NativeIncidenceDiagram.',1)
    audit=re.sub(r'private def directRoot := .*','private def directRoot := '+chr(96)+NS+'checkAll',audit)
    allnames=sorted(set(src['names'])|set(src['replacements']))
    audit=re.sub(r'  let names : Array Name := #\[[^\n]+','  let names : Array Name := #['+lean_names(allnames)+']',audit)
    def pairs(table):
        return ', '.join('('+chr(96)+n+', '+chr(96)+m+')' for n,m in sorted(table.items()))
    new='private def repairs : List (Name × Name) := ['+pairs(src['replacements'])+']\n'
    new+="""
private def repaired (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.checked.get.find? n | throw (IO.userError s!"Missing {n}")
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
    num=sum(v['theorem'] for v in src['names'].values())+len(src['replacements'])
    audit=audit.replace('proofs.size == 320 && types.size == 320',f'proofs.size == {num} && types.size == {len(allnames)}')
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
  IO.println s!"Checked {repairs.length} proof replacements with exact types, universe parameters and original names"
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
    out=['# External dependencies of the replayed acceptance theorems','',
         'The [kernel report](accept-audit.json) includes each complete declaration type in '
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
    direct=[]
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
        elif line.startswith("'Concise."):
            match=re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
            require(match,line[:120])
            direct.append(match[1])
        elif line.strip():
            log.append(line)
    require(not direct,'unexpected output')
    require(set(signatures)==set(src['historical']),'historical signatures')
    actual={n:'\n'.join(lines).strip() for n,lines in signatures.items()}
    changed=[n for n,v in actual.items() if v!=prior['rows'][n]['statement'].strip()]
    require(not changed,'historical printer mismatch '+str(changed[:8]))
    a,=reports
    require(a['imports']==a['trust']==0 and 'Corrupted proof rejected' in log,'kernel checks')
    require(len(a['axes'])==len(src['names'])+63 and all(not axes for _,axes in a['axes']),'root axiom reports')
    memberships=[l for l in log if ' memberships each ' in l]
    require(len(memberships)==3 and all(any(l.startswith(f"Verified {a['proofs']} {tag} memberships each")
            for l in memberships) for tag in PROMISES),'recording scope')
    src.pop('body')
    a.update(control_rejected=True,input_sha256=sha(text.encode()),memberships=memberships,
             newly_proved=src['historical'],reproduced=actual,selection=src,prior=PIN,
             sources={f:sha((HERE/f).read_bytes()) for f in (*FILES,'replay_accept.py','archive.py')})
    return {'accept-input.txt':text,'accept-replay.log':'\n'.join(log)+'\n',
            'accept-audit.json':dump(a),'accept-external.md':external_index(a)}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save',action='store_true')
    args=parser.parse_args()
    p=baseline()
    text=make_source(p)
    print('Replay input',sha(text.encode()),flush=True)
    results=parse(p,text,run(text,p))
    print(results['accept-replay.log'],end='')
    for f,body in results.items():
        if args.save:
            (HERE/f).write_text(body)
        else:
            require((HERE/f).read_text()==body,'changed saved evidence '+f)

