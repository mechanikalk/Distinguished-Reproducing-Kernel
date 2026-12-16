"""Check logical counterparts, public uses, and exact extensionality boundaries."""
import argparse, json, re, io, zipfile, os, subprocess, hashlib
from pathlib import Path
from collections import Counter
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
VERIFICATION=ROOT.parent
BASE=VERIFICATION.parent
UP=VERIFICATION/'work-intrinsic-script-limits'
LEAN=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
PIN='5fa1c19a584ae02d6d2ec02314d6dc8d1965d9c5ac36766aec9fa622108ad87b'
PAIR='41882d44274fba619c3ca3753d7ee88e9573ba3c204c9c594d6ff3efc1cdcab6'
LOCAL='5c1cbe3b61832c5c291318587832b7eb61ccadf34a9638a6096b4351aafbb44d'
MOTION='83e88c6764fad687130ceaec9ab4936bb33ac20f6234b7acd53fe7d4a84b9714'
PAIRED='2d3661bd9a689651d0e9026d1630a5b4c9b879f705cb280d2e6b4d082b1f8e41'

def sha(data): return hashlib.sha256(data).hexdigest()
def require(ok,message):
    if not ok: raise ValueError(message)
def dump(data): return json.dumps(data,ensure_ascii=False,indent=1)+'\n'

def baseline():
    arch=(ROOT/'GrowthClosure.zip').read_bytes()
    require(sha(arch)==PIN,'growth closure archive')
    with zipfile.ZipFile(io.BytesIO(arch)) as z:
        src=z.read('work-intrinsic-growth-closure/PairExpansion.zip')
        groups=json.loads(z.read('work-intrinsic-growth-closure/closure-history.json'))['classes']
    require(sha(src)==PAIR,'pair expansion archive')
    with zipfile.ZipFile(io.BytesIO(src)) as z:
        def read(path): return z.read('work-intrinsic-pair-expansion/'+path)
        current=read('LocalReturn.zip')
        types=json.loads(read('types/types-audit.json'))
        repair=read('types/Repair.lean').decode()
        template=read('types/types-input.txt').decode()
        require(sha(template.encode())==types['input_sha256'] and
                sha(repair.encode())==types['sources']['Repair.lean'],'archived type evidence')
    require(sha(current)==LOCAL,'local return archive')
    with zipfile.ZipFile(io.BytesIO(current)) as z:
        m=z.read('work-intrinsic-local-return/MotionFrame.zip')
    require(sha(m)==MOTION,'motion frame archive')
    with zipfile.ZipFile(io.BytesIO(m)) as z:
        paired=z.read('work-intrinsic-motion-frame/PairedRecovery.zip')
        compat=z.read('work-intrinsic-motion-frame/replace/Native.lean').decode().split('namespace Concise.CompatibleCertificate')[1]
        compat='namespace Concise.CompatibleCertificate'+re.sub(r'^#print .*\n','',compat,flags=re.M)
    require(sha(paired)==PAIRED,'paired recovery archive')
    with zipfile.ZipFile(io.BytesIO(paired)) as z:
        def read(path): return z.read('work-intrinsic-paired-recovery/'+path)
        pins=json.loads(read('legacy/legacy-pins.json'))
        require(sha(read('energy/energy-input.txt'))==pins.pop('../energy/energy-input.txt'),'prior input')
        graph=read('remaining-template.txt').decode()
        old=json.loads(read('remaining-axioms.json'))['rows']
        rows=json.loads(read('candidates.json'))['residual']
        excluded=read('forbidden.txt').decode().split()
    names=sorted(n for n,r in old.items() if r['type'])
    require(len(old)==2718 and len(names)==2416,'prior count')
    require(all(sorted(old[n]['full'])==rows[n]['axioms'] for n in names),'historical rows')
    targets=sorted(n for n,t in groups.items() if t in ('open_repaired','open_filtered'))
    require(len(targets)==162 and all(('._simp_' in n or n.endswith('.injEq')) for n in targets),'helper population')
    forms={}
    for n in targets:
        signature=' '.join(rows[n]['statement'].replace(n,'').replace('@','').strip().split())
        forms.setdefault(signature,[]).append(n)
    require(len(forms)==36,'forms')
    return dict(groups=groups,targets=targets,forms=list(forms.values()),compat=compat,graph=graph,template=template,repair=repair,types=types,pins=pins,names=names,old=old,rows=rows,excluded=excluded)

def run(src,prior):
    for path,digest in prior['pins'].items():
        require(sha((HERE/path).read_bytes())==digest,'historical pin '+path)
    old=json.loads((VERIFICATION/'concise-audit.json').read_bytes())
    for path,digest in old['source_sha256'].items():
        require(sha((BASE/path).read_bytes())==digest,'prior source '+path)
    env=os.environ.copy()
    env.pop('LEAN_SRC_PATH',None)
    libs=[BASE/'.lake/build/lib/lean']
    libs+=[d/'.lake/build/lib/lean' for d in sorted((BASE/'.lake/packages').iterdir())
           if (d/'.lake/build/lib/lean').is_dir()]
    paths=[str(p) for p in libs]+[str(UP),(UP/'lean_path.txt').read_text().strip()]
    env.update(LEAN_SYSROOT=str(LEAN),LEAN_NUM_THREADS='1',LEAN_PATH=':'.join(paths))
    ret=subprocess.run([str(LEAN/'bin/lean'),'-s','131072','-DwarningAsError=true','--stdin'],
                       input=src,cwd=UP,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if ret.returncode:
        print('\n'.join(x for x in ret.stdout.splitlines() if 'error' in x)[:2100])
        print(ret.stdout[-2000:])
    ret.check_returncode()
    return ret.stdout




def graph_source(p):
    names=sorted(p['old'])
    template=p['graph'].split('  let result := collectAll graph')[0]
    probes='\n'.join('private abbrev ResidualName.probe'+str(i)+' := @'+n
                     for i,n in enumerate(names) if re.search(r'\.(eq_\w+|congr_simp)$',n))
    template=template.replace('NAMES',' '.join(names)).replace('CAPPERS',probes)
    body="""
  let helpers := ("HELPERS".splitOn " ").toArray.map String.toName
  for n in roots do
    unless (env.checked.get.find? n).any (fun c => c matches .thmInfo _) do throwError "Expected theorem {n}"
  let mut keep : NameHashSet := {}
  let mut queue := helpers
  let mut index := 0
  while index < queue.size do
    let n := queue[index]!
    index := index+1
    if keep.contains n then continue
    keep := keep.insert n
    queue := queue ++ (graph.reverse.find? n).getD #[]
  for n in graph.names.qsort Name.lt do
    if !keep.contains n then continue
    let some c := env.checked.get.find? n | throwError "Missing declaration {n}"
    let node := direct env n
    let ty := c.type.getUsedConstants
    let edges := (node.dependencies.filter (fun d => keep.contains d)).toList.eraseDups.toArray.qsort Name.lt
    IO.println ("CALL " ++ (toJson #[toJson n.toString, toJson node.kind,
      toJson (edges.map fun d => toJson #[toJson d.toString, toJson (ty.contains d)])]).compress)
  IO.println s!"Scanned {roots.size} historical theorem roots and {graph.names.size} dependencies"

  -- Rebuild the entire consumer slice under fresh names in the historical
  -- imported environment. This is a dependence test, separate from the
  -- empty-environment replay of the logical results.
  let mut kernel := env.toKernelEnv
  let mut todo := graph.names.filter (fun n => keep.contains n)
  let mut bodies : Std.HashMap Name Expr := {}
  let mut renamed : NameHashSet := {}
  let mut copied := 0
  let rewrite (memo : Std.HashMap Name Expr) (e : Expr) : Expr := e.replace fun t => Id.run do
    let .const n ls := t | return none
    if !keep.contains n then return none
    if helpers.contains n then
      let some (.thmInfo v) := env.checked.get.find? n | return none
      return some (memo[n]!.instantiateLevelParams v.levelParams ls)
    return some (mkConst (`WithoutGenerated ++ n) ls)
  while !todo.isEmpty do
    let mut later := #[]
    for n in todo do
      let some c := env.checked.get.find? n | throwError "Missing {n}"
      let ready := c.getUsedConstantsAsSet.toList.all fun d =>
        !keep.contains d || renamed.contains d
      if !ready then
        later := later.push n
        continue
      let name := `WithoutGenerated ++ n
      let t := rewrite bodies c.type
      let some orig := c.value? true | throwError "No value for {n}"
      let v := rewrite bodies orig
      for e in [t,v] do
        if e.getUsedConstants.any (fun dep => keep.contains dep) then
          throwError "Generated helper or consumer reference retained at {n}"
      if helpers.contains n then
        bodies := bodies.insert n v
        renamed := renamed.insert n
        continue
      let decl ← match c with
      | .thmInfo th => pure (Declaration.thmDecl {th with name,type:=t,value:=v})
      | .defnInfo df => pure (Declaration.defnDecl {df with name,type:=t,value:=v})
      | _ => throwError "Unexpected kind {n}"
      match kernel.addDeclCore 0 decl none with
      | .error err => throwError s!"Inlining failed at {n}: {← err.toMessageData {} |>.toString}"
      | .ok newK => kernel := newK
      let confirm := `HistoricalType ++ n
      let wrapper ← match c with
      | .thmInfo th => pure (Declaration.thmDecl {th with name:=confirm,value:=mkConst name (th.levelParams.map Level.param)})
      | .defnInfo df => pure (Declaration.defnDecl {df with name:=confirm,value:=mkConst name (df.levelParams.map Level.param)})
      | _ => throwError "Unexpected kind {n}"
      match kernel.addDeclCore 0 wrapper none with
      | .error err => throwError s!"Original type failed at {n}: {← err.toMessageData {} |>.toString}"
      | .ok _ => pure ()
      IO.println ("INLINE " ++ (toJson #[toJson n.toString,toJson (t == c.type)]).compress)
      renamed := renamed.insert n
      copied := copied+1
    if later.size == todo.size then throwError "Cycle"
    todo := later
  IO.println s!"Verified {copied} rewritten consumers against original types in the imported kernel"
"""
    return template+body.replace('HELPERS',' '.join(p['targets']))

NS='Concise.HelperLogic.'
PROMISES=('verified-bit','first-step and all radial fixed-state','finite-depth')

def sources(p):
    text=(HERE/'Logic.lean').read_text()
    require(not re.search(r'\b(sorry|axiom|admit|unsafe|partial|native_decide|implemented_by|extern|import)\b',text),'source')
    source=text.split('namespace Concise.HelperLogic\n')[1]
    names={}
    links={}
    for i,line in enumerate(text.splitlines(),1):
        if line.startswith(('theorem ','def ')) and line in source:
            n=NS+line.split()[1]
            require(n not in names,n)
            names[n]=dict(line=i,kind='theorem' if line.startswith('theorem ') else 'definition')
            if line.startswith(('theorem result','def pending')):
                old=line.split('helperIff% ')[1].split()[0]
                require(old not in links,old)
                links[old]=n
    require(list(links)==p['targets'] and len(names)==215,'all 162 signatures')
    rebuilt={n:m for n,m in links.items() if names[m]['kind']=='theorem'}
    blocked={n:m for n,m in links.items() if n not in rebuilt}
    require(len(rebuilt)==153 and set(blocked)==set(p['forms'][22]+p['forms'][34]+p['forms'][35]),'partial groups')
    repairs=p['types']['selection']['replacements']
    prior={n:repairs[n] for n in ['Nat.succ_ne_zero','SubtractionMonoid.toSubNegZeroMonoid._proof_1']}
    return dict(iff=rebuilt,blocked=blocked,earlier=prior,names=names)
def make_source(p):
    src=sources(p)
    earlier=src['earlier']
    repairs=earlier
    roots=sorted(set(src['names'])|repairs.keys())
    proofs=sum(v['kind']=='theorem' for v in src['names'].values())+len(repairs)
    template=p['template']
    header=template[:template.index('section\nset_option format.width')]
    original='section\nset_option format.width 120\nset_option pp.universes true\n'
    original+='\n'.join('#check @'+n for n in p['targets'])+'\nend\n'
    body=re.sub(r'^import .*\n','',p['repair'],flags=re.M)
    body=body.split('open Drk.Logicality.NativeArithmetic')[0]+'end Concise.TypeRepair\n'+p['compat']
    body+='\n'+(HERE/'Logic.lean').read_text()+'\n'
    audit=template[template.index('/-! Construct a new'):]
    owner='    if ('+chr(96)+NS[:-1]+').isPrefixOf n then some '+chr(96)+'Logic else\n'
    mark='    if ('+chr(96)+'Concise.TypeRepair).isPrefixOf n'
    audit=audit.replace(mark,owner+mark)
    audit=re.sub(r'private def directRoot := .*','private def directRoot := '+chr(96)+NS+'logic06',audit)
    names=', '.join(chr(96)+n for n in roots)
    audit=re.sub(r'  let names : Array Name := #\[[^\n]+','  let names : Array Name := #['+names+']',audit)
    pairs=', '.join('('+chr(96)+n+', '+chr(96)+m+')' for n,m in sorted(repairs.items()))
    audit=re.sub(r'private def repairs : .*','private def repairs : List (Name × Name) := ['+pairs+']',audit)
    audit=re.sub(r'private def inspectPairs : .*','private def inspectPairs : List (Name × Name) := []',audit)
    audit=re.sub(r'private def intact : .*','private def intact : List Name := []',audit)
    audit=audit.replace('proofs.size == 75 && types.size == 102',
                        f'proofs.size == {proofs} && types.size == {len(roots)}')

    links={**src['iff'],**src['blocked']}
    pairs=', '.join('('+chr(96)+n+', '+chr(96)+m+')' for n,m in sorted(links.items()))
    compare="""
  let comparisons : List (Name × Name) := [PAIRS]
  let mut exactChecks := #[]
  for (old,n) in comparisons do
    let some (.thmInfo prior) := env.checked.get.find? old | throwError "Missing historical helper {old}"
    let some v := env.checked.get.find? n | throwError "Missing logical counterpart {n}"
    unless prior.levelParams.length == v.levelParams.length do throwError "Different universes {n}"
    let base := prior.type.instantiateLevelParams prior.levelParams (v.levelParams.map Level.param)
    let expected := HelperSyntax.asIff base
    let actual := if (kindOf v == "theorem") then v.type else (v.value? true).get!
    unless expected == actual do throwError "Changed expression in {n}"
    liftTermElabM do
      Meta.forallTelescope prior.type fun _ result => do
        let some (ty,l,r) := result.eq? | throwError "Expected equality in {old}"
        unless ty == mkSort .zero do throwError "Expected equality at Prop in {old}"
        if ← Meta.isDefEq l r then throwError "Reflexivity works for {old}"
    exactChecks := exactChecks.push (toJson #[toJson old.toString,toJson n.toString,toJson (kindOf v == "theorem")])
  IO.println s!"Checked {comparisons.length} proposition equalities and exact logical counterparts"
""".replace('PAIRS',pairs)
    audit=audit.replace('  let mods := (names.filterMap',compare+'  let mods := (names.filterMap')
    audit=audit.replace('("axes", Json.arr axisAudit)','("axes", Json.arr axisAudit), ("iffChecks", Json.arr exactChecks)')
    audit=audit.replace('TYPE_REPORT','HELPER_REPORT')
    return header+original+body+audit


def uses(p,text,out):
    edges={}
    inline={}
    log=[]
    for l in out.splitlines():
        if l.startswith('CALL '):
            n,k,deps=json.loads(l[5:])
            require(n not in edges and k in ('theorem','definition'),'graph kinds')
            edges[n]=dict(kind=k,deps=deps)
        elif l.startswith('INLINE '):
            n,same=json.loads(l[7:])
            require(n not in inline,'duplicate copy')
            inline[n]=same
        elif l.strip():log.append(l)
    targets=set(p['targets'])
    require(set(inline)==edges.keys()-targets and len(inline)==169 and len(edges)==331,'copy coverage')
    require(log==['Scanned 2718 historical theorem roots and 51416 dependencies',
                  'Verified 169 rewritten consumers against original types in the imported kernel'],'graph log')
    require(set(p['old'])=={n for n,t in p['groups'].items() if t not in ('primary','legacy','energy')},'original proof classes')
    require(all('propext' in p['old'][n]['full'] for n in targets),'generated dependencies')
    calls={n:set() for n in edges}
    for n,node in edges.items():
        for m,in_type in node['deps']:
            calls[m].add(n)
            if m in targets: require(not in_type,'direct use in type')
    rows={}
    for n in sorted(targets):
        seen=set()
        todo=[n]
        while todo:
            x=todo.pop()
            if x in seen:continue
            seen.add(x)
            todo.extend(calls[x])
        others=sorted(seen-targets)
        rows[n]=dict(direct=sorted(calls[n]-targets),all_users=others,
                     theorem_users=[v for v in others if edges[v]['kind']=='theorem'])
    live=[n for n,r in rows.items() if r['all_users']]
    direct=sorted(set().union(*(set(r['direct']) for r in rows.values())))
    require(len(live)==29 and len(direct)==21 and sum(inline.values())==161,'consumer totals')
    require(set().union(*(set(r['all_users']) for r in rows.values()))==inline.keys(),'graph reachability')
    summary=dict(old_roots=len(p['old']),prior_clean_roots=len(p['groups'])-len(p['old']),
                 used=len(live),unused=len(targets)-len(live),direct_users=len(direct),
                 theorem_users=sum(edges[n]['kind']=='theorem' for n in inline),copied=len(inline),
                 same_expression=sum(inline.values()),original_types_accepted=len(inline))
    result=dict(edges=edges,rows=rows,direct=direct,summary=summary,inline=inline,
                historical_classes={n:p['groups'].get(n,'support') for n in sorted(edges)},
                input_sha256=sha(text.encode()),prior=PIN,log=log)
    return {'consumers-input.txt':text,'consumers.log':out.strip()+'\n','consumers.json':dump(result)}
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
        elif line.startswith('HELPER_REPORT '):
            reports.append(json.loads(line[len('HELPER_REPORT '):]))
        elif line.strip():
            log.append(line)
    require(set(signatures)==set(prior['targets']),'historical signatures')
    actual={n:'\n'.join(lines).strip() for n,lines in signatures.items()}
    changed=[n for n,v in actual.items() if v!=prior['rows'][n]['statement'].strip()]
    require(not changed,'historical printer mismatch '+str(changed[:8]))
    a,=reports
    require(a['imports']==a['trust']==0 and 'Corrupted proof rejected' in log,'kernel checks')
    require(len(a['axes'])==217 and all(not axes for _,axes in a['axes']),'root axiom reports')
    memberships=[l for l in log if ' memberships each ' in l]
    require(len(memberships)==3 and all(any(l.startswith(f"Verified {a['proofs']} {tag} memberships each")
            for l in memberships) for tag in PROMISES),'recording scope')
    require(set(a['legacy']).isdisjoint(prior['old'].keys()),'unsupported old proof use')
    a.update(control_rejected=True,input_sha256=sha(text.encode()),memberships=memberships,
             newly_proved=[],proved_iff=sorted(src['iff']),reproduced=actual,selection=src,prior=PIN,
             sources={f:sha((HERE/f).read_bytes()) for f in ('Logic.lean','replay_helpers.py')})
    return {'helpers-input.txt':text,'helpers-replay.log':'\n'.join(log)+'\n',
            'helpers-audit.json':dump(a)}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save',action='store_true')
    parser.add_argument('--consumers',action='store_true',help='Check imported consumer inlining separately')
    args=parser.parse_args()
    p=baseline()
    text=graph_source(p) if args.consumers else make_source(p)
    print('Replay input',sha(text.encode()),flush=True)
    results=(uses if args.consumers else parse)(p,text,run(text,p))
    if args.consumers:
        print(json.loads(results['consumers.json'])['summary'])
    else:
        print(results['helpers-replay.log'],end='')
    for f,body in results.items():
        if args.save:
            (HERE/f).write_text(body)
        else:
            require((HERE/f).read_text()==body,'changed saved evidence '+f)
